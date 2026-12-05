module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabee Grewal, Meghal Gupta, William He,
   Aniruddha Sen, Mihir Singhal, "Nearly Time-Optimal Pure State Tomography with Pauli
   Measurements", arXiv:2601.04444, https://arxiv.org/abs/2601.04444. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04444.RademacherNorm
public import Papers.arxiv_2601_04444.PauliStates
import Papers.arxiv_2601_04444.Concentration
import CslibFrontier.Foundations.Data.Finset.Median
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonadaptive Pauli Frobenius Distance Estimation

Formalizes Definition `def:nonadaptive` and Theorem `thm:main-frobenius` (Section 5 of
`arXiv:2601.04444`): estimating the Frobenius distance `‖ρ - σ‖_F` between two `n`-qubit quantum
states up to additive error `γ` with failure probability at most `(γ / 2^n)^10 * δ` using
`Õ(2^n log(1 / δ) / γ²)` nonadaptive Pauli observable measurements, together with the classical-`σ`
simultaneous multi-candidate evaluation corollary used in algorithmic gluing (`lem:find coeffs`).

## Main definitions
- `NonadaptivePauliScheme`: Definition `def:nonadaptive` for single-state Pauli observable schemes.
- `TwoStateNonadaptivePauliScheme`: two-state nonadaptive Pauli observable distance estimator.
- `NonadaptivePauliBasisScheme`: nonadaptive Pauli product basis measurement scheme (`{X, Y, Z}^n`).
- `TwoStateNonadaptivePauliScheme.classicalMultiOutcomeDist`: one-shot nonadaptive measurement of
  `ρ` paired with classical simulation of a finite family of candidate states `σ_u`.

## Main results
- `rademacher_diff_simulation`: exact 1-copy Rademacher simulation of `v_P = (1 / 2) Tr((ρ - σ) P)`.
- `frobenius_distance_estimation`: Theorem `thm:main-frobenius`.
- `frobenius_classical_sigma_simultaneous`: simultaneous classical-`σ` reuse bound via union bound.
-/

public section

namespace Papers.arxiv_2601_04444

open Cslib.Quantum Cslib.Probability.PMF
open scoped BigOperators ENNReal Matrix.Norms.Frobenius

section MeasurementSchemes

/-- Definition `def:nonadaptive` (Section 5 of `arXiv:2601.04444`):
A (possibly randomized) nonadaptive Pauli observable measurement scheme with `M` measurements
chooses `P_1, ..., P_M ∈ {I, X, Y, Z}^{⊗ n}` before any measurement is performed, measures each
`P_i` on an independent copy of `ρ` via `pauliObsPOVM`, and classically post-processes the
outcomes into `Out`. -/
structure NonadaptivePauliScheme (n M : ℕ) (Out : Type*) where
  /-- Finite internal randomness space of the scheme. -/
  Seed : Type
  /-- Finiteness of the internal randomness space. -/
  [fintypeSeed : Fintype Seed]
  /-- Nonadaptive distribution over `(seed, Pauli observables)` independent of `ρ`. -/
  queryDist : PMF (Seed × (Fin M → PauliObs n))
  /-- Classical post-processing map producing the output in `Out`. -/
  postProcess : Seed → (Fin M → PauliObs n) → (Fin M → Bool) → Out

instance instFintypeNonadaptivePauliSchemeSeed {n M : ℕ} {Out : Type*}
    (S : NonadaptivePauliScheme n M Out) : Fintype S.Seed :=
  S.fintypeSeed

/-- Joint distribution of `(seed, queries, outcomes)` when running `NonadaptivePauliScheme` on an
`n`-qubit density matrix `ρ`. -/
@[expose] noncomputable def NonadaptivePauliScheme.outcomeDist {n M : ℕ} {Out : Type*}
    (S : NonadaptivePauliScheme n M Out) (ρ : QubitMatrix n) (hρ : IsDensityMatrix ρ) :
    PMF ((S.Seed × (Fin M → PauliObs n)) × (Fin M → Bool)) :=
  S.queryDist.bind fun sq ↦
    (Cslib.Probability.PMF.pi (fun i : Fin M ↦
      (pauliObsPOVM (sq.2 i)).measureDensity ρ hρ)).map (sq, ·)

/-- A nonadaptive Pauli observable scheme taking `M` measurements on `ρ` and `M` matching
measurements on `σ` (total `2 M` Pauli observable measurements) to output an estimate `D̂ ∈ ℝ` of
`‖ρ - σ‖_F`. -/
structure TwoStateNonadaptivePauliScheme (n M : ℕ) where
  /-- Finite internal randomness space of the scheme. -/
  Seed : Type
  /-- Finiteness of the internal randomness space. -/
  [fintypeSeed : Fintype Seed]
  /-- Nonadaptive distribution over `(seed, Pauli observables)` independent of `ρ` and `σ`. -/
  queryDist : PMF (Seed × (Fin M → PauliObs n))
  /-- Classical post-processing map producing `D̂ ∈ ℝ`. -/
  estimate : Seed → (Fin M → PauliObs n) → (Fin M → Bool) → (Fin M → Bool) → ℝ

instance instFintypeTwoStateNonadaptivePauliSchemeSeed {n M : ℕ}
    (S : TwoStateNonadaptivePauliScheme n M) : Fintype S.Seed :=
  S.fintypeSeed

/-- Joint outcome distribution of `TwoStateNonadaptivePauliScheme` on density matrices `ρ, σ`. -/
@[expose] noncomputable def TwoStateNonadaptivePauliScheme.outcomeDist {n M : ℕ}
    (S : TwoStateNonadaptivePauliScheme n M) (ρ σ : QubitMatrix n)
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    PMF ((S.Seed × (Fin M → PauliObs n)) × (Fin M → Bool) × (Fin M → Bool)) :=
  S.queryDist.bind fun sq ↦
    (Cslib.Probability.PMF.pi (fun i : Fin M ↦
      (pauliObsPOVM (sq.2 i)).measureDensity ρ hρ)).bind fun xs ↦
      (Cslib.Probability.PMF.pi (fun i : Fin M ↦
        (pauliObsPOVM (sq.2 i)).measureDensity σ hσ)).map fun ys ↦ (sq, (xs, ys))

/-- Failure probability `Pr[|D̂ - ‖ρ - σ‖_F| > γ]` of a two-state Frobenius estimator. -/
@[expose] noncomputable def TwoStateNonadaptivePauliScheme.failureProb {n M : ℕ}
    (S : TwoStateNonadaptivePauliScheme n M) (ρ σ : QubitMatrix n)
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) (γ : ℝ) : ℝ :=
  ((S.outcomeDist ρ σ hρ hσ).toOuterMeasure
    {w | γ < |S.estimate w.1.1 w.1.2 w.2.1 w.2.2 - ‖ρ - σ‖|}).toReal

/-- Specification that `S` estimates `‖ρ - σ‖_F` within additive error `γ` with failure
probability at most `failBound` for every pair of `n`-qubit density matrices `ρ, σ`. -/
@[expose] def TwoStateNonadaptivePauliScheme.EstimatesFrobenius {n M : ℕ}
    (S : TwoStateNonadaptivePauliScheme n M) (γ failBound : ℝ) : Prop :=
  ∀ (ρ σ : QubitMatrix n) (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ),
    S.failureProb ρ σ hρ hσ γ ≤ failBound

/-- A nonadaptive Pauli product basis measurement scheme (`{X, Y, Z}^n`, `2^n` outcomes per copy)
making `M` measurements on independent copies of `ρ`. -/
structure NonadaptivePauliBasisScheme (n M : ℕ) (Out : Type*) where
  /-- Finite internal randomness space of the scheme. -/
  Seed : Type
  /-- Finiteness of the internal randomness space. -/
  [fintypeSeed : Fintype Seed]
  /-- Nonadaptive distribution over `(seed, Pauli product bases)` independent of `ρ`. -/
  basisDist : PMF (Seed × (Fin M → PauliBasis n))
  /-- Classical post-processing map from `M` `n`-bit outcomes to `Out`. -/
  postProcess : Seed → (Fin M → PauliBasis n) → (Fin M → (Fin n → Bool)) → Out

instance instFintypeNonadaptivePauliBasisSchemeSeed {n M : ℕ} {Out : Type*}
    (S : NonadaptivePauliBasisScheme n M Out) : Fintype S.Seed :=
  S.fintypeSeed

/-- Joint outcome distribution of a nonadaptive Pauli product basis scheme on `ρ`. -/
@[expose] noncomputable def NonadaptivePauliBasisScheme.outcomeDist {n M : ℕ} {Out : Type*}
    (S : NonadaptivePauliBasisScheme n M Out) (ρ : QubitMatrix n) (hρ : IsDensityMatrix ρ) :
    PMF ((S.Seed × (Fin M → PauliBasis n)) × (Fin M → (Fin n → Bool))) :=
  S.basisDist.bind fun sb ↦
    (Cslib.Probability.PMF.pi (fun i : Fin M ↦
      (pauliBasisPOVM (sb.2 i)).measureDensity ρ hρ)).map (sb, ·)

end MeasurementSchemes

section RademacherReduction

/-- Exact 1-copy Rademacher simulation (L1019 of `arXiv:2601.04444`):
Given independent `X ~ Rademacher(a)`, `Y ~ Rademacher(b)` with `a, b ∈ [-1, 1]` and an independent
fair coin `c ~ Uniform(Bool)`, returning `X` when `c = false` and `-Y` (`!Y`) when `c = true`
produces the exact distribution `Rademacher((a - b) / 2)`. -/
theorem rademacher_diff_simulation {a b : ℝ}
    (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    ((Cslib.Probability.PMF.uniformOfFintype Bool).bind fun c ↦
      (rademacherPMF a).bind fun x ↦
        (rademacherPMF b).map fun y ↦ if c then !y else x) =
      rademacherPMF ((a - b) / 2) := by
  have hab : (a - b) / 2 ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  ext z
  have hne1 : (((Cslib.Probability.PMF.uniformOfFintype Bool).bind fun c ↦
      (rademacherPMF a).bind fun x ↦
        (rademacherPMF b).map fun y ↦ if c then !y else x) z) ≠ ⊤ := PMF.apply_ne_top _ z
  have hne2 : rademacherPMF ((a - b) / 2) z ≠ ⊤ := PMF.apply_ne_top _ z
  rw [← ENNReal.toReal_eq_toReal_iff' hne1 hne2]
  simp only [PMF.bind_apply, PMF.map_apply, Cslib.Probability.PMF.uniformOfFintype_apply,
    Fintype.card_bool, tsum_fintype, Fintype.sum_bool]
  cases z with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true,
      zero_add, add_zero, mul_zero, Nat.cast_ofNat]
    have hsum_a : rademacherPMF a false + rademacherPMF a true = 1 := by
      have h1 := (rademacherPMF a).tsum_coe
      rw [tsum_fintype, Fintype.sum_bool, add_comm] at h1
      exact h1
    have hsum_b : rademacherPMF b false + rademacherPMF b true = 1 := by
      have h1 := (rademacherPMF b).tsum_coe
      rw [tsum_fintype, Fintype.sum_bool, add_comm] at h1
      exact h1
    have h_l :
        ((2 : ℝ≥0∞)⁻¹ * (rademacherPMF a true * rademacherPMF b true +
          rademacherPMF a false * rademacherPMF b true) +
        (2 : ℝ≥0∞)⁻¹ * (rademacherPMF a false * (rademacherPMF b true +
          rademacherPMF b false))) =
        (2 : ℝ≥0∞)⁻¹ * (rademacherPMF a false + rademacherPMF b true) := by
      rw [← add_mul, add_comm (rademacherPMF a true), hsum_a, one_mul,
        add_comm (rademacherPMF b true), hsum_b, mul_one, ← mul_add, add_comm]
    rw [h_l, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
      rademacherPMF_apply_false_toReal ha, rademacherPMF_apply_true_toReal hb,
      rademacherPMF_apply_false_toReal hab]
    ring
  | true =>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Bool.not_false, Bool.not_true,
      zero_add, add_zero, mul_zero, Nat.cast_ofNat]
    have hsum_a : rademacherPMF a false + rademacherPMF a true = 1 := by
      have h1 := (rademacherPMF a).tsum_coe
      rw [tsum_fintype, Fintype.sum_bool, add_comm] at h1
      exact h1
    have hsum_b : rademacherPMF b false + rademacherPMF b true = 1 := by
      have h1 := (rademacherPMF b).tsum_coe
      rw [tsum_fintype, Fintype.sum_bool, add_comm] at h1
      exact h1
    have h_l :
        ((2 : ℝ≥0∞)⁻¹ * (rademacherPMF a true * rademacherPMF b false +
          rademacherPMF a false * rademacherPMF b false) +
        (2 : ℝ≥0∞)⁻¹ * (rademacherPMF a true * (rademacherPMF b true +
          rademacherPMF b false))) =
        (2 : ℝ≥0∞)⁻¹ * (rademacherPMF a true + rademacherPMF b false) := by
      rw [← add_mul, add_comm (rademacherPMF a true), hsum_a, one_mul,
        add_comm (rademacherPMF b true), hsum_b, mul_one, ← mul_add, add_comm]
    rw [h_l, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
      rademacherPMF_apply_true_toReal ha, rademacherPMF_apply_false_toReal hb,
      rademacherPMF_apply_true_toReal hab]
    ring

/-- Fixed bijection between `n`-qubit Pauli observables `PauliObs n` and `Fin (4 ^ n)`. -/
noncomputable def pauliObsEquivFin (n : ℕ) : PauliObs n ≃ Fin (4 ^ n) :=
  Fintype.equivFinOfCardEq (by
    change Fintype.card (Fin n → SinglePauli) = 4 ^ n
    rw [Fintype.card_fun, Fintype.card_fin]
    have h4 : Fintype.card SinglePauli = 4 := by
      simpa using Fintype.card_congr singlePauliEquivFin4
    rw [h4])

/-- The Pauli difference vector `v_k = (1 / 2) Re Tr((ρ - σ) P_k)` indexed by `Fin (4 ^ n)`. -/
noncomputable def pauliDiffVec {n : ℕ} (ρ σ : QubitMatrix n) : Fin (4 ^ n) → ℝ :=
  fun k ↦ (((ρ - σ) * pauliObsMat ((pauliObsEquivFin n).symm k)).trace).re / 2

theorem pauliDiffVec_mem_Icc {n : ℕ} {ρ σ : QubitMatrix n}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) (k : Fin (4 ^ n)) :
    pauliDiffVec ρ σ k ∈ Set.Icc (-1 : ℝ) 1 := by
  unfold pauliDiffVec
  set P := (pauliObsEquivFin n).symm k
  have h1 := re_trace_mul_pauliObsMat_mem_Icc hρ P
  have h2 := re_trace_mul_pauliObsMat_mem_Icc hσ P
  have hsub : (((ρ - σ) * pauliObsMat P).trace).re =
      ((ρ * pauliObsMat P).trace).re - ((σ * pauliObsMat P).trace).re := by
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  rw [hsub]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem frobenius_eq_two_sqrt_dim_mul_rmsNorm {n : ℕ} {ρ σ : QubitMatrix n}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    ‖ρ - σ‖ = 2 * Real.sqrt (2 ^ n : ℝ) * rmsNorm (pauliDiffVec ρ σ) := by
  rw [frobenius_eq_two_sqrt_dim_mul_sqrt_avg_pauli hρ hσ]
  congr 1
  rw [← Real.sqrt_sq (rmsNorm_nonneg _), rmsNorm_sq]
  unfold pauliDiffVec
  congr 1
  push_cast
  congr 1
  exact Fintype.sum_equiv (pauliObsEquivFin n) _ _ (fun P ↦ by simp)

/-- Trivial upper bound `‖ρ - σ‖_F ≤ 2 √(2^n)` for any two `n`-qubit density matrices. -/
theorem frobenius_le_two_sqrt_dim {n : ℕ} {ρ σ : QubitMatrix n}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    ‖ρ - σ‖ ≤ 2 * Real.sqrt (2 ^ n : ℝ) := by
  rw [frobenius_eq_two_sqrt_dim_mul_rmsNorm hρ hσ]
  have hrms : rmsNorm (pauliDiffVec ρ σ) ≤ 1 := by
    have h4pos : (0 : ℝ) < (4 ^ n : ℝ) := by positivity
    have hsum : ∑ k : Fin (4 ^ n), pauliDiffVec ρ σ k ^ 2 ≤ (4 ^ n : ℝ) := by
      calc ∑ k : Fin (4 ^ n), pauliDiffVec ρ σ k ^ 2
          ≤ ∑ _k : Fin (4 ^ n), (1 : ℝ) := by
            refine Finset.sum_le_sum (fun k _ ↦ ?_)
            have hk := pauliDiffVec_mem_Icc hρ hσ k
            nlinarith [hk.1, hk.2]
        _ = (4 ^ n : ℝ) := by simp
    have hsq : rmsNorm (pauliDiffVec ρ σ) ^ 2 ≤ 1 := by
      rw [rmsNorm_sq]
      push_cast
      rw [one_div, inv_mul_le_iff₀ h4pos]
      simpa using hsum
    nlinarith [rmsNorm_nonneg (pauliDiffVec ρ σ), sq_nonneg (1 - rmsNorm (pauliDiffVec ρ σ))]
  nlinarith [Real.sqrt_nonneg (2 ^ n : ℝ)]

/-- Lifting a nonadaptive Rademacher norm estimator on `4^n` coordinates to a single-run two-state
nonadaptive Pauli Frobenius estimator via the 1-copy Rademacher simulation. -/
noncomputable def liftRademacherToFrobenius (n M : ℕ)
    (S : NonadaptiveRademacherScheme (4 ^ n) M) : TwoStateNonadaptivePauliScheme n M where
  Seed := S.Seed × (Fin M → Bool)
  fintypeSeed := inferInstance
  queryDist :=
    S.queryDist.bind fun sq ↦
      (Cslib.Probability.PMF.pi (fun _ : Fin M ↦
        Cslib.Probability.PMF.uniformOfFintype Bool)).map fun cs ↦
          ((sq.1, cs), fun i ↦ (pauliObsEquivFin n).symm (sq.2 i))
  estimate sc Ps xs ys :=
    2 * Real.sqrt (2 ^ n : ℝ) *
      S.estimate sc.1 (fun i ↦ pauliObsEquivFin n (Ps i))
        (fun i ↦ if sc.2 i then !(ys i) else xs i)

private lemma pi_zip3_map {M : ℕ} (p q r : Fin M → PMF Bool) (f : Bool → Bool → Bool → Bool) :
    (Cslib.Probability.PMF.pi p).bind (fun a ↦
      (Cslib.Probability.PMF.pi q).bind fun b ↦
        (Cslib.Probability.PMF.pi r).map fun c i ↦ f (a i) (b i) (c i)) =
    Cslib.Probability.PMF.pi (fun i ↦
      (p i).bind fun ai ↦ (q i).bind fun bi ↦ (r i).map fun ci ↦ f ai bi ci) := by
  have h1 : ∀ (a b : Fin M → Bool),
      (Cslib.Probability.PMF.pi r).map (fun c i ↦ f (a i) (b i) (c i)) =
      Cslib.Probability.PMF.pi (fun i ↦ (r i).map (f (a i) (b i))) :=
    fun a b ↦ (Cslib.Probability.PMF.pi_map r (fun i ci ↦ f (a i) (b i) ci)).symm
  simp_rw [h1]
  have h2 : ∀ a : Fin M → Bool,
      (Cslib.Probability.PMF.pi q).bind
        (fun b ↦ Cslib.Probability.PMF.pi (fun i ↦ (r i).map (f (a i) (b i)))) =
      Cslib.Probability.PMF.pi (fun i ↦ (q i).bind fun bi ↦ (r i).map (f (a i) bi)) :=
    fun a ↦ (Cslib.Probability.PMF.pi_bind q (fun i bi ↦ (r i).map (f (a i) bi))).symm
  simp_rw [h2]
  exact (Cslib.Probability.PMF.pi_bind p
    (fun i ai ↦ (q i).bind fun bi ↦ (r i).map (f ai bi))).symm

/-- Distributional identity: reducing `(liftRademacherToFrobenius n M S).outcomeDist` by the coin
selection produces exactly `S.outcomeDist (pauliDiffVec ρ σ)`. -/
private lemma liftRademacherToFrobenius_map_eq {n M : ℕ}
    (S : NonadaptiveRademacherScheme (4 ^ n) M) (ρ σ : QubitMatrix n)
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    ((liftRademacherToFrobenius n M S).outcomeDist ρ σ hρ hσ).map
      (fun w ↦ ((w.1.1.1, fun i ↦ pauliObsEquivFin n (w.1.2 i)),
        fun i ↦ if w.1.1.2 i then !(w.2.2 i) else w.2.1 i)) =
      S.outcomeDist (pauliDiffVec ρ σ) := by
  rw [NonadaptiveRademacherScheme.outcomeDist_eq_bind]
  unfold TwoStateNonadaptivePauliScheme.outcomeDist liftRademacherToFrobenius
  dsimp only
  rw [PMF.bind_bind, PMF.map_bind]
  congr 1
  funext sq
  rw [PMF.bind_map, PMF.map_bind]
  dsimp only [Function.comp_def]
  have h_inner : ∀ cs : Fin M → Bool,
      ((Cslib.Probability.PMF.pi (fun i : Fin M ↦
          (pauliObsPOVM ((pauliObsEquivFin n).symm (sq.2 i))).measureDensity ρ hρ)).bind
        fun xs ↦ (Cslib.Probability.PMF.pi (fun i : Fin M ↦
          (pauliObsPOVM ((pauliObsEquivFin n).symm (sq.2 i))).measureDensity σ hσ)).map
            fun ys ↦ (((sq.1, cs), fun i ↦ (pauliObsEquivFin n).symm (sq.2 i)), (xs, ys))).map
        (fun w ↦ ((w.1.1.1, fun i ↦ pauliObsEquivFin n (w.1.2 i)),
          fun i ↦ if w.1.1.2 i then !(w.2.2 i) else w.2.1 i)) =
      ((Cslib.Probability.PMF.pi (fun i : Fin M ↦
          (pauliObsPOVM ((pauliObsEquivFin n).symm (sq.2 i))).measureDensity ρ hρ)).bind
        fun xs ↦ (Cslib.Probability.PMF.pi (fun i : Fin M ↦
          (pauliObsPOVM ((pauliObsEquivFin n).symm (sq.2 i))).measureDensity σ hσ)).map
            fun ys i ↦ if cs i then !(ys i) else xs i).map (sq, ·) := by
    intro cs
    rw [PMF.map_bind, PMF.map_bind]
    congr 1
    funext xs
    rw [PMF.map_comp, PMF.map_comp]
    congr 1
    funext ys
    simp
  simp_rw [h_inner]
  rw [← PMF.map_bind]
  congr 1
  rw [pi_zip3_map (fun _ : Fin M ↦ Cslib.Probability.PMF.uniformOfFintype Bool)
    (fun i : Fin M ↦ (pauliObsPOVM ((pauliObsEquivFin n).symm (sq.2 i))).measureDensity ρ hρ)
    (fun i : Fin M ↦ (pauliObsPOVM ((pauliObsEquivFin n).symm (sq.2 i))).measureDensity σ hσ)
    (fun c x y ↦ if c then !y else x)]
  congr 1
  funext i
  set P := (pauliObsEquivFin n).symm (sq.2 i)
  rw [pauliObsPOVM_measureDensity_eq_rademacher hρ P,
    pauliObsPOVM_measureDensity_eq_rademacher hσ P,
    rademacher_diff_simulation (re_trace_mul_pauliObsMat_mem_Icc hρ P)
      (re_trace_mul_pauliObsMat_mem_Icc hσ P)]
  congr 1
  unfold pauliDiffVec
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]

/-- Failure-probability preservation under `liftRademacherToFrobenius`. -/
theorem liftRademacherToFrobenius_estimates {n M : ℕ}
    (S : NonadaptiveRademacherScheme (4 ^ n) M) {α p_succ : ℝ}
    (hS : S.ApproximatesNorm α p_succ) :
    (liftRademacherToFrobenius n M S).EstimatesFrobenius
      (2 * Real.sqrt (2 ^ n : ℝ) * α) (1 - p_succ) := by
  intro ρ σ hρ hσ
  have h2d_pos : (0 : ℝ) < 2 * Real.sqrt (2 ^ n : ℝ) := by positivity
  unfold TwoStateNonadaptivePauliScheme.failureProb
  have h_ev :
      ((liftRademacherToFrobenius n M S).outcomeDist ρ σ hρ hσ).toOuterMeasure
        {w | 2 * Real.sqrt (2 ^ n : ℝ) * α <
          |(liftRademacherToFrobenius n M S).estimate w.1.1 w.1.2 w.2.1 w.2.2 - ‖ρ - σ‖|} =
      (S.outcomeDist (pauliDiffVec ρ σ)).toOuterMeasure
        {p | α < |S.estimate p.1.1 p.1.2 p.2 - rmsNorm (pauliDiffVec ρ σ)|} := by
    rw [← liftRademacherToFrobenius_map_eq S ρ σ hρ hσ, PMF.toOuterMeasure_map_apply]
    congr 1
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq,
      frobenius_eq_two_sqrt_dim_mul_rmsNorm hρ hσ]
    change 2 * Real.sqrt (2 ^ n : ℝ) * α <
        |2 * Real.sqrt (2 ^ n : ℝ) *
            S.estimate w.1.1.1 (fun i ↦ pauliObsEquivFin n (w.1.2 i))
              (fun i ↦ if w.1.1.2 i then !(w.2.2 i) else w.2.1 i) -
          2 * Real.sqrt (2 ^ n : ℝ) * rmsNorm (pauliDiffVec ρ σ)| ↔ _
    rw [← mul_sub, abs_mul, abs_of_pos h2d_pos]
    exact mul_lt_mul_iff_right₀ h2d_pos
  rw [h_ev]
  exact hS (pauliDiffVec ρ σ) (pauliDiffVec_mem_Icc hρ hσ)

end RademacherReduction

section MedianAmplification

/-- Median-of-`R`-runs amplification wrapper for `TwoStateNonadaptivePauliScheme`:
runs `R` independent copies of `S` (total `R * M` Pauli measurements on each state) and outputs
`Cslib.median` of the `R` individual estimates. -/
noncomputable def repeatMedianTwoState {n M : ℕ} (R : ℕ)
    (S : TwoStateNonadaptivePauliScheme n M) : TwoStateNonadaptivePauliScheme n (R * M) where
  Seed := Fin R → S.Seed
  fintypeSeed := inferInstance
  queryDist :=
    (Cslib.Probability.PMF.pi (fun _ : Fin R ↦ S.queryDist)).map fun sqs ↦
      (fun r ↦ (sqs r).1, fun idx ↦ (sqs (finProdFinEquiv.symm idx).1).2
        (finProdFinEquiv.symm idx).2)
  estimate seeds Ps xs ys :=
    Cslib.median (fun r : Fin R ↦
      S.estimate (seeds r)
        (fun i ↦ Ps (finProdFinEquiv (r, i)))
        (fun i ↦ xs (finProdFinEquiv (r, i)))
        (fun i ↦ ys (finProdFinEquiv (r, i))))

private lemma pi_finProd_map_split {R M : ℕ} {α : Type*} [Finite α]
    (p : Fin R → Fin M → PMF α) :
    (Cslib.Probability.PMF.pi (fun idx : Fin (R * M) ↦
        p (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)).map
      (fun f (r : Fin R) (i : Fin M) ↦ f (finProdFinEquiv (r, i))) =
    Cslib.Probability.PMF.pi (fun r : Fin R ↦ Cslib.Probability.PMF.pi (p r)) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  ext g
  rw [PMF.map_apply, tsum_fintype, Cslib.Probability.PMF.pi_apply]
  let e : (Fin (R * M) → α) ≃ (Fin R → Fin M → α) :=
    { toFun := fun f r i ↦ f (finProdFinEquiv (r, i))
      invFun := fun h idx ↦ h (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
      left_inv := fun f ↦ by
        ext idx
        exact congrArg f (finProdFinEquiv.apply_symm_apply idx)
      right_inv := fun h ↦ by ext r i; simp }
  refine (Fintype.sum_equiv e _
    (fun h ↦ if g = h then ∏ r : Fin R, ∏ i : Fin M, p r i (h r i) else 0)
    (fun f ↦ ?_)).trans ?_
  · by_cases hgf : g = fun r i ↦ f (finProdFinEquiv (r, i))
    · simp only [hgf, ↓reduceIte, e, Equiv.coe_fn_mk, Cslib.Probability.PMF.pi_apply]
      rw [← Fintype.prod_prod_type (fun ri : Fin R × Fin M ↦ p ri.1 ri.2 (f (finProdFinEquiv ri)))]
      exact (Fintype.prod_equiv finProdFinEquiv
        (fun ri : Fin R × Fin M ↦ p ri.1 ri.2 (f (finProdFinEquiv ri)))
        (fun idx : Fin (R * M) ↦
          p (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 (f idx))
        (fun ri ↦ by simp)).symm
    · simp [hgf, e]
  · simp [Cslib.Probability.PMF.pi_apply]

/-- Mapping the flattened `R * M` run of `repeatMedianTwoState R S` onto the `R` individual runs
yields exactly `R` i.i.d. copies of `S.outcomeDist`. -/
private lemma repeatMedianTwoState_map_eq {n M : ℕ} (R : ℕ)
    (S : TwoStateNonadaptivePauliScheme n M) (ρ σ : QubitMatrix n)
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    ((repeatMedianTwoState R S).outcomeDist ρ σ hρ hσ).map
      (fun w (r : Fin R) ↦
        ((w.1.1 r, fun i ↦ w.1.2 (finProdFinEquiv (r, i))),
          (fun i ↦ w.2.1 (finProdFinEquiv (r, i)),
           fun i ↦ w.2.2 (finProdFinEquiv (r, i))))) =
      Cslib.Probability.PMF.pi (fun _ : Fin R ↦ S.outcomeDist ρ σ hρ hσ) := by
  unfold TwoStateNonadaptivePauliScheme.outcomeDist repeatMedianTwoState
  dsimp only
  rw [PMF.bind_map, PMF.map_bind]
  dsimp only [Function.comp_def]
  rw [Cslib.Probability.PMF.pi_bind]
  congr 1
  funext sqs
  have h1 :
      ((Cslib.Probability.PMF.pi (fun i : Fin (R * M) ↦
          (pauliObsPOVM ((sqs (finProdFinEquiv.symm i).1).2
            (finProdFinEquiv.symm i).2)).measureDensity ρ hρ)).bind fun xs ↦
        (Cslib.Probability.PMF.pi (fun i : Fin (R * M) ↦
          (pauliObsPOVM ((sqs (finProdFinEquiv.symm i).1).2
            (finProdFinEquiv.symm i).2)).measureDensity σ hσ)).map fun ys ↦
              ((fun r ↦ (sqs r).1, fun idx ↦ (sqs (finProdFinEquiv.symm idx).1).2
                (finProdFinEquiv.symm idx).2), (xs, ys))).map
        (fun w (r : Fin R) ↦
          ((w.1.1 r, fun i ↦ w.1.2 (finProdFinEquiv (r, i))),
            (fun i ↦ w.2.1 (finProdFinEquiv (r, i)),
             fun i ↦ w.2.2 (finProdFinEquiv (r, i))))) =
      ((Cslib.Probability.PMF.pi (fun i : Fin (R * M) ↦
          (pauliObsPOVM ((sqs (finProdFinEquiv.symm i).1).2
            (finProdFinEquiv.symm i).2)).measureDensity ρ hρ)).map
          (fun xs r i ↦ xs (finProdFinEquiv (r, i)))).bind fun xss ↦
        ((Cslib.Probability.PMF.pi (fun i : Fin (R * M) ↦
          (pauliObsPOVM ((sqs (finProdFinEquiv.symm i).1).2
            (finProdFinEquiv.symm i).2)).measureDensity σ hσ)).map
          (fun ys r i ↦ ys (finProdFinEquiv (r, i)))).map fun yss r ↦
            (sqs r, (xss r, yss r)) := by
    rw [PMF.map_bind, PMF.bind_map]
    congr 1
    funext xs
    dsimp only [Function.comp_def]
    rw [PMF.map_comp, PMF.map_comp]
    congr 1
    funext ys
    funext r
    simp only [Function.comp_def, Equiv.symm_apply_apply]
  rw [h1]
  rw [pi_finProd_map_split (fun r i ↦ (pauliObsPOVM ((sqs r).2 i)).measureDensity ρ hρ),
    pi_finProd_map_split (fun r i ↦ (pauliObsPOVM ((sqs r).2 i)).measureDensity σ hσ)]
  have h2 : ∀ xss : Fin R → Fin M → Bool,
      (Cslib.Probability.PMF.pi (fun r : Fin R ↦
        Cslib.Probability.PMF.pi (fun i : Fin M ↦
          (pauliObsPOVM ((sqs r).2 i)).measureDensity σ hσ))).map
        (fun yss r ↦ (sqs r, (xss r, yss r))) =
      Cslib.Probability.PMF.pi (fun r : Fin R ↦
        (Cslib.Probability.PMF.pi (fun i : Fin M ↦
          (pauliObsPOVM ((sqs r).2 i)).measureDensity σ hσ)).map
          (fun ys ↦ (sqs r, (xss r, ys)))) :=
    fun xss ↦ (Cslib.Probability.PMF.pi_map _ (fun r ys ↦ (sqs r, (xss r, ys)))).symm
  simp_rw [h2]
  exact (Cslib.Probability.PMF.pi_bind
    (fun r : Fin R ↦ Cslib.Probability.PMF.pi (fun i : Fin M ↦
      (pauliObsPOVM ((sqs r).2 i)).measureDensity ρ hρ))
    (fun r xs ↦ (Cslib.Probability.PMF.pi (fun i : Fin M ↦
      (pauliObsPOVM ((sqs r).2 i)).measureDensity σ hσ)).map
      (fun ys ↦ (sqs r, (xs, ys))))).symm

/-- Amplification bound for `repeatMedianTwoState`: if `S` has failure probability `≤ 1 / 3`, then
`repeatMedianTwoState R S` (`R ≥ 1`) has failure probability `≤ 2 * exp (-R / 18)`. -/
theorem repeatMedianTwoState_estimates {n M R : ℕ} (hR : 1 ≤ R)
    (S : TwoStateNonadaptivePauliScheme n M) {γ : ℝ}
    (hS : S.EstimatesFrobenius γ (1 / 3)) :
    (repeatMedianTwoState R S).EstimatesFrobenius γ (2 * Real.exp (-(R : ℝ) / 18)) := by
  intro ρ σ hρ hσ
  unfold TwoStateNonadaptivePauliScheme.failureProb
  have h_ev :
      ((repeatMedianTwoState R S).outcomeDist ρ σ hρ hσ).toOuterMeasure
        {w | γ < |(repeatMedianTwoState R S).estimate w.1.1 w.1.2 w.2.1 w.2.2 - ‖ρ - σ‖|} =
      (Cslib.Probability.PMF.pi (fun _ : Fin R ↦ S.outcomeDist ρ σ hρ hσ)).toOuterMeasure
        {ws | γ < |Cslib.median (fun r : Fin R ↦
          S.estimate (ws r).1.1 (ws r).1.2 (ws r).2.1 (ws r).2.2) - ‖ρ - σ‖|} := by
    rw [← repeatMedianTwoState_map_eq R S ρ σ hρ hσ, PMF.toOuterMeasure_map_apply]
    rfl
  rw [h_ev]
  exact pmf_median_amplification (S.outcomeDist ρ σ hρ hσ)
    (fun w ↦ S.estimate w.1.1 w.1.2 w.2.1 w.2.2) ‖ρ - σ‖ γ (hS ρ σ hρ hσ) hR

end MedianAmplification

section MainFrobeniusTheorem

/-- Trivial 0-measurement scheme outputting `0`, used when `γ > 2 √(2^n)`. -/
noncomputable def zeroFrobeniusScheme (n : ℕ) : TwoStateNonadaptivePauliScheme n 0 where
  Seed := Unit
  fintypeSeed := inferInstance
  queryDist := PMF.pure ((), Fin.elim0)
  estimate _ _ _ _ := 0

private lemma zeroFrobeniusScheme_estimates {n : ℕ} {γ p_fail : ℝ}
    (hγ : 2 * Real.sqrt (2 ^ n : ℝ) < γ) (hp : 0 ≤ p_fail) :
    (zeroFrobeniusScheme n).EstimatesFrobenius γ p_fail := by
  intro ρ σ hρ hσ
  unfold TwoStateNonadaptivePauliScheme.failureProb
  have hempty :
      {w : ((zeroFrobeniusScheme n).Seed × (Fin 0 → PauliObs n)) ×
        (Fin 0 → Bool) × (Fin 0 → Bool) |
        γ < |(zeroFrobeniusScheme n).estimate w.1.1 w.1.2 w.2.1 w.2.2 - ‖ρ - σ‖|} = ∅ := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    change |0 - ‖ρ - σ‖| ≤ γ
    rw [zero_sub, abs_neg, abs_of_nonneg (norm_nonneg _)]
    exact (frobenius_le_two_sqrt_dim hρ hσ).trans hγ.le
  rw [hempty]
  simp [hp]

/-- Theorem `thm:main-frobenius` (Frobenius Distance Estimation, Section 5 of `arXiv:2601.04444`):
There exists an absolute constant `C > 0` such that for every `n : ℕ`, accuracy `γ > 0`, and
`δ ∈ (0, 1]`, there exists a two-state nonadaptive Pauli observable measurement scheme (depending
only on `n`, `γ`, and `δ`) using `M ≤ C * 2^n * (log (2 + 4 * 2^n / γ))⁷ * log (2 / δ) / γ²`
measurements on each of `ρ` and `σ` (`= Õ(2^n log(1 / δ) / γ²)`) that estimates `‖ρ - σ‖_F` within
additive error `γ` with failure probability at most `(γ / 2^n)^10 * δ`. -/
theorem frobenius_distance_estimation :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (γ δ : ℝ), 0 < γ → 0 < δ → δ ≤ 1 →
        ∃ (M : ℕ) (S : TwoStateNonadaptivePauliScheme n M),
          (M : ℝ) ≤ C * (2 ^ n : ℝ) *
            (Real.log (2 + 4 * (2 ^ n : ℝ) / γ)) ^ 7 * Real.log (2 / δ) / γ ^ 2 ∧
          S.EstimatesFrobenius γ ((γ / (2 ^ n : ℝ)) ^ 10 * δ) := by
  rcases rademacherNorm_estimation with ⟨C₀, hC₀, hRad⟩
  refine ⟨1600 * C₀, by positivity, fun n γ δ hγ0 hδ0 hδ1 ↦ ?_⟩
  set d : ℝ := (2 ^ n : ℝ)
  have hd_ge1 : (1 : ℝ) ≤ d := by
    dsimp only [d]; exact_mod_cast Nat.one_le_pow n 2 (by norm_num)
  have hd_pos : 0 < d := by positivity
  have hlog_dγ_ge : (1 / 2 : ℝ) ≤ Real.log (2 + 4 * d / γ) := by
    have h2 : (2 : ℝ) ≤ 2 + 4 * d / γ := by linarith [show (0 : ℝ) < 4 * d / γ by positivity]
    have hlog2 : Real.log 2 ≤ Real.log (2 + 4 * d / γ) := Real.log_le_log (by norm_num) h2
    linarith [Real.log_two_gt_d9]
  have hlog_δ_ge : (1 / 2 : ℝ) ≤ Real.log (2 / δ) := by
    have h2 : (2 : ℝ) ≤ 2 / δ := by rw [le_div_iff₀ hδ0]; linarith
    have hlog2 : Real.log 2 ≤ Real.log (2 / δ) := Real.log_le_log (by norm_num) h2
    linarith [Real.log_two_gt_d9]
  by_cases hbig : 2 * Real.sqrt d < γ
  · refine ⟨0, zeroFrobeniusScheme n, ?_, zeroFrobeniusScheme_estimates hbig (by positivity)⟩
    have hpos : 0 ≤ 1600 * C₀ * d * (Real.log (2 + 4 * d / γ)) ^ 7 *
        Real.log (2 / δ) / γ ^ 2 := by
      have h1 : 0 ≤ Real.log (2 + 4 * d / γ) := by linarith
      have h2 : 0 ≤ Real.log (2 / δ) := by linarith
      positivity
    simpa using hpos
  · push Not at hbig
    set α : ℝ := γ / (2 * Real.sqrt d)
    have hα0 : 0 < α := by positivity
    have hα1 : α ≤ 1 := by
      dsimp only [α]
      exact (div_le_one (by positivity)).mpr hbig
    have hN : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by norm_num)
    rcases hRad (4 ^ n) hN α hα0 hα1 with ⟨M₀, S₀, hM₀_le, hS₀⟩
    set S₁ := liftRademacherToFrobenius n M₀ S₀
    have hS₁ : S₁.EstimatesFrobenius γ (1 / 3) := by
      have hγ_eq : 2 * Real.sqrt d * α = γ := by
        dsimp only [α]; field_simp [hd_pos.ne']
      have h13 : (1 : ℝ) - 2 / 3 = 1 / 3 := by norm_num
      have h := liftRademacherToFrobenius_estimates S₀ hS₀
      rw [hγ_eq, h13] at h
      exact h
    set p_fail : ℝ := (γ / d) ^ 10 * δ
    have hp_pos : 0 < p_fail := by positivity
    set R : ℕ := max 1 (Nat.ceil (18 * Real.log (2 / p_fail)))
    have hR1 : 1 ≤ R := le_max_left _ _
    refine ⟨R * M₀, repeatMedianTwoState R S₁, ?_, ?_⟩
    · have hR_le : (R : ℝ) ≤ 400 * Real.log (2 + 4 * d / γ) * Real.log (2 / δ) := by
        have h_log_p :
            Real.log (2 / p_fail) ≤ 10 * Real.log (2 + 4 * d / γ) + Real.log (2 / δ) := by
          have hrew : 2 / p_fail = (d / γ) ^ 10 * (2 / δ) := by
            dsimp only [p_fail]; field_simp [hγ0.ne', hd_pos.ne', hδ0.ne']
          rw [hrew, Real.log_mul (by positivity) (by positivity), Real.log_pow]
          have h_dγ : Real.log (d / γ) ≤ Real.log (2 + 4 * d / γ) := by
            apply Real.log_le_log (by positivity)
            have h4eq : 4 * d / γ = 4 * (d / γ) := by ring
            have hpos : 0 < d / γ := by positivity
            linarith
          push_cast
          linarith
        have h1 : (1 : ℝ) ≤ 400 * Real.log (2 + 4 * d / γ) * Real.log (2 / δ) := by nlinarith
        have h2 : (Nat.ceil (18 * Real.log (2 / p_fail)) : ℝ) ≤
            400 * Real.log (2 + 4 * d / γ) * Real.log (2 / δ) := by
          by_cases hneg : 18 * Real.log (2 / p_fail) ≤ 0
          · have hz : Nat.ceil (18 * Real.log (2 / p_fail)) = 0 := Nat.ceil_eq_zero.mpr hneg
            rw [hz]; simp; linarith
          · push Not at hneg
            have hlt : (Nat.ceil (18 * Real.log (2 / p_fail)) : ℝ) <
                18 * Real.log (2 / p_fail) + 1 := Nat.ceil_lt_add_one hneg.le
            nlinarith
        exact_mod_cast max_le h1 h2
      have hlog_α_le : Real.log (2 / α) ≤ Real.log (2 + 4 * d / γ) := by
        apply Real.log_le_log (by positivity)
        have hsqrt_le : Real.sqrt d ≤ d := by
          calc Real.sqrt d ≤ Real.sqrt (d ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            _ = d := Real.sqrt_sq hd_pos.le
        have h2α : 2 / α = 4 * Real.sqrt d / γ := by
          dsimp only [α]; field_simp [hγ0.ne', hd_pos.ne']; ring
        rw [h2α]
        have h4le : 4 * Real.sqrt d / γ ≤ 4 * d / γ := by gcongr
        linarith
      have hlog_α_nn : 0 ≤ Real.log (2 / α) := by
        apply Real.log_nonneg
        rw [one_le_div hα0]; linarith
      have hM₀_bound : (M₀ : ℝ) ≤
          4 * C₀ * d * (Real.log (2 + 4 * d / γ)) ^ 6 / γ ^ 2 := by
        have h1 : (M₀ : ℝ) ≤ C₀ * (Real.log (2 + 4 * d / γ)) ^ 6 / α ^ 2 := by
          refine hM₀_le.trans ?_
          gcongr
        have hα_sq : α ^ 2 = γ ^ 2 / (4 * d) := by
          dsimp only [α]
          rw [div_pow, mul_pow, Real.sq_sqrt hd_pos.le]
          ring
        rw [hα_sq] at h1
        calc (M₀ : ℝ)
            ≤ C₀ * (Real.log (2 + 4 * d / γ)) ^ 6 / (γ ^ 2 / (4 * d)) := h1
          _ = 4 * C₀ * d * (Real.log (2 + 4 * d / γ)) ^ 6 / γ ^ 2 := by
              field_simp [hγ0.ne', hd_pos.ne']
      push_cast
      calc (R : ℝ) * (M₀ : ℝ)
          ≤ (400 * Real.log (2 + 4 * d / γ) * Real.log (2 / δ)) *
              (4 * C₀ * d * (Real.log (2 + 4 * d / γ)) ^ 6 / γ ^ 2) :=
            mul_le_mul hR_le hM₀_bound (Nat.cast_nonneg M₀) (by
              have h1 : 0 ≤ Real.log (2 + 4 * d / γ) := by linarith
              have h2 : 0 ≤ Real.log (2 / δ) := by linarith
              positivity)
        _ = 1600 * C₀ * d * (Real.log (2 + 4 * d / γ)) ^ 7 * Real.log (2 / δ) / γ ^ 2 := by ring
    · intro ρ σ hρ hσ
      have hamp := repeatMedianTwoState_estimates hR1 S₁ hS₁ ρ σ hρ hσ
      refine hamp.trans ?_
      have hR_ge : 18 * Real.log (2 / p_fail) ≤ (R : ℝ) := by
        have hc : 18 * Real.log (2 / p_fail) ≤ (Nat.ceil (18 * Real.log (2 / p_fail)) : ℝ) :=
          Nat.le_ceil _
        have hm : (Nat.ceil (18 * Real.log (2 / p_fail)) : ℝ) ≤ (R : ℝ) := by
          exact_mod_cast le_max_right 1 (Nat.ceil (18 * Real.log (2 / p_fail)))
        exact hc.trans hm
      have hexp : Real.exp (-(R : ℝ) / 18) ≤ p_fail / 2 := by
        have h1 : -(R : ℝ) / 18 ≤ Real.log (p_fail / 2) := by
          have hlog_inv : Real.log (p_fail / 2) = -Real.log (2 / p_fail) := by
            rw [← Real.log_inv, inv_div]
          rw [hlog_inv]
          linarith
        calc Real.exp (-(R : ℝ) / 18) ≤ Real.exp (Real.log (p_fail / 2)) :=
              Real.exp_le_exp.mpr h1
          _ = p_fail / 2 := Real.exp_log (by positivity)
      linarith

end MainFrobeniusTheorem

section ClassicalSigmaReuse

/-- Simultaneous classical-`σ` evaluation of a two-state nonadaptive Pauli scheme `S` on a finite
family of known candidate density matrices `cand : ι → QubitMatrix n`:
the unknown state `ρ` is measured ONCE nonadaptively (`M` Pauli observable queries independent of
`ρ` and `cand`), and for each candidate `u : ι`, matching Pauli outcomes on `cand u` are simulated
classically. -/
@[expose] noncomputable def TwoStateNonadaptivePauliScheme.classicalMultiOutcomeDist {n M : ℕ}
    (S : TwoStateNonadaptivePauliScheme n M) {ι : Type*} [Fintype ι]
    (ρ : QubitMatrix n) (hρ : IsDensityMatrix ρ)
    (cand : ι → QubitMatrix n) (hcand : ∀ u, IsDensityMatrix (cand u)) :
    PMF (((S.Seed × (Fin M → PauliObs n)) × (Fin M → Bool)) × (ι → (Fin M → Bool))) :=
  (S.queryDist.bind fun sq ↦
    (Cslib.Probability.PMF.pi (fun i : Fin M ↦
      (pauliObsPOVM (sq.2 i)).measureDensity ρ hρ)).map (sq, ·)).bind fun r ↦
    (Cslib.Probability.PMF.pi (fun u : ι ↦
      Cslib.Probability.PMF.pi (fun i : Fin M ↦
        (pauliObsPOVM (r.1.2 i)).measureDensity (cand u) (hcand u)))).map (r, ·)

theorem TwoStateNonadaptivePauliScheme.classicalMultiOutcomeDist_eq_bind {n M : ℕ}
    (S : TwoStateNonadaptivePauliScheme n M) {ι : Type*} [Fintype ι]
    (ρ : QubitMatrix n) (hρ : IsDensityMatrix ρ)
    (cand : ι → QubitMatrix n) (hcand : ∀ u, IsDensityMatrix (cand u)) :
    S.classicalMultiOutcomeDist ρ hρ cand hcand =
      (S.queryDist.bind fun sq ↦
        (Cslib.Probability.PMF.pi (fun i : Fin M ↦
          (pauliObsPOVM (sq.2 i)).measureDensity ρ hρ)).map (sq, ·)).bind fun r ↦
        (Cslib.Probability.PMF.pi (fun u : ι ↦
          Cslib.Probability.PMF.pi (fun i : Fin M ↦
            (pauliObsPOVM (r.1.2 i)).measureDensity (cand u) (hcand u)))).map (r, ·) := by
  rfl

/-- Marginal projection of `classicalMultiOutcomeDist` onto any single candidate `u : ι` agrees
identically with `S.outcomeDist ρ (cand u)`. -/
theorem classicalMultiOutcomeDist_map_coord {n M : ℕ}
    (S : TwoStateNonadaptivePauliScheme n M) {ι : Type*} [Fintype ι]
    (ρ : QubitMatrix n) (hρ : IsDensityMatrix ρ)
    (cand : ι → QubitMatrix n) (hcand : ∀ u, IsDensityMatrix (cand u)) (u : ι) :
    (S.classicalMultiOutcomeDist ρ hρ cand hcand).map (fun w ↦ (w.1.1, (w.1.2, w.2 u))) =
      S.outcomeDist ρ (cand u) hρ (hcand u) := by
  unfold TwoStateNonadaptivePauliScheme.classicalMultiOutcomeDist
    TwoStateNonadaptivePauliScheme.outcomeDist
  rw [PMF.bind_bind, PMF.map_bind]
  congr 1
  funext sq
  rw [PMF.bind_map, PMF.map_bind]
  congr 1
  funext xs
  dsimp only [Function.comp_def]
  rw [PMF.map_comp]
  have hcomp :
      ((fun w : ((S.Seed × (Fin M → PauliObs n)) × (Fin M → Bool)) × (ι → Fin M → Bool) ↦
          (w.1.1, (w.1.2, w.2 u))) ∘ ((sq, xs), ·)) =
      (fun ys : Fin M → Bool ↦ (sq, (xs, ys))) ∘ (fun yss : ι → Fin M → Bool ↦ yss u) := rfl
  rw [hcomp, ← PMF.map_comp, Cslib.Probability.PMF.pi_map_eval]

/-- Simultaneous union bound for classical-`σ` reuse (used in Lemma `lem:find coeffs`):
measuring `ρ` ONCE with `S` and classically simulating every `cand u` (`u : ι`) yields simultaneous
`γ`-accurate Frobenius distance estimates for all `u : ι` with failure probability at most
`|ι| * p_fail`. -/
theorem frobenius_classical_sigma_simultaneous {n M : ℕ}
    (S : TwoStateNonadaptivePauliScheme n M) {γ p_fail : ℝ}
    (hS : S.EstimatesFrobenius γ p_fail)
    {ι : Type*} [Fintype ι]
    (ρ : QubitMatrix n) (hρ : IsDensityMatrix ρ)
    (cand : ι → QubitMatrix n) (hcand : ∀ u, IsDensityMatrix (cand u)) :
    ((S.classicalMultiOutcomeDist ρ hρ cand hcand).toOuterMeasure
      {w | ∃ u : ι, γ < |S.estimate w.1.1.1 w.1.1.2 w.1.2 (w.2 u) - ‖ρ - cand u‖|}).toReal ≤
      (Fintype.card ι : ℝ) * p_fail := by
  set p := S.classicalMultiOutcomeDist ρ hρ cand hcand
  let bad : ι → Set (((S.Seed × (Fin M → PauliObs n)) × (Fin M → Bool)) ×
      (ι → (Fin M → Bool))) :=
    fun u ↦ {w | γ < |S.estimate w.1.1.1 w.1.1.2 w.1.2 (w.2 u) - ‖ρ - cand u‖|}
  have hunion :
      {w | ∃ u : ι, γ < |S.estimate w.1.1.1 w.1.1.2 w.1.2 (w.2 u) - ‖ρ - cand u‖|} =
      ⋃ u ∈ (Finset.univ : Finset ι), bad u := by
    ext w
    simp [bad]
  rw [hunion]
  have hbi := toOuterMeasure_toReal_biUnion_finset_le p (Finset.univ : Finset ι) bad
  refine hbi.trans ?_
  have h_each : ∀ u : ι, (p.toOuterMeasure (bad u)).toReal ≤ p_fail := by
    intro u
    have hmap : (p.toOuterMeasure (bad u)).toReal = S.failureProb ρ (cand u) hρ (hcand u) γ := by
      unfold TwoStateNonadaptivePauliScheme.failureProb
      rw [← classicalMultiOutcomeDist_map_coord S ρ hρ cand hcand u, PMF.toOuterMeasure_map_apply]
      rfl
    rw [hmap]
    exact hS ρ (cand u) hρ (hcand u)
  calc ∑ u : ι, (p.toOuterMeasure (bad u)).toReal
      ≤ ∑ _u : ι, p_fail := Finset.sum_le_sum (fun u _ ↦ h_each u)
    _ = (Fintype.card ι : ℝ) * p_fail := by simp

end ClassicalSigmaReuse

end Papers.arxiv_2601_04444
