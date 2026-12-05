module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajjad Hashemian, "Quantum Sketches,
   Hashing, and Approximate Nearest Neighbors", arXiv:2602.19259,
   https://arxiv.org/abs/2602.19259. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
public import CslibFrontier.Computability.QueryComplexity.Quantum.Search
public import CslibFrontier.Computability.QueryComplexity.Quantum.UnknownSearch
public import CslibFrontier.Foundations.Quantum.POVM
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Candidate-Scanning Oracle Model: Grover Upper Bound and BBBV Optimality

This module formalizes Section 5 (What quantum improvements remain) of Sajjad Hashemian,
*Quantum Sketches, Hashing, and Approximate Nearest Neighbors* (`arXiv:2602.19259`).

## Main definitions

* `Papers.arxiv_2602_19259.candidateOracleBits` and
  `Papers.arxiv_2602_19259.candidateSatisfyingCount`: Definition 4 (`\label{def:candidate}`,
  `main.tex:406-416`), restricting a predicate on `[n]` to a candidate set `S(q) ⊆ [n]` of size
  `M = S.card` with `t` satisfying indices.
* `Papers.arxiv_2602_19259.groverIterations`: the Grover iteration count
  `⌊π / (4 * searchAngle M t)⌋₊`.
* `Papers.arxiv_2602_19259.blockOracle`: disjoint `t`-element block oracle family used in the
  general-`t` BBBV hybrid reduction.
* `Papers.arxiv_2602_19259.regPOVM`: the projective query-register POVM whose outcome
  probabilities equal `Cslib.Quantum.regProb`.

## Main results

* `Papers.arxiv_2602_19259.grover_candidate_search` and
  `Papers.arxiv_2602_19259.grover_candidate_search_on_set`: Theorem 3 (`\label{thm:grover}`,
  `main.tex:418-434`), proving that for every `1 ≤ t ≤ M`, Grover's algorithm finds a satisfying
  index with probability at least `1 / 2` using at most `(π / 4) * √(M / t)` oracle calls.
* `Papers.arxiv_2602_19259.bbbv_hybrid_sum_sq_blocks`: the BBBV hybrid bound
  `∑_{r < ⌊M/t⌋} ‖ψ_r^Q - φ^Q‖² ≤ 4 Q²` across `⌊M / t⌋` disjoint `t`-marked blocks.
* `Papers.arxiv_2602_19259.bbbv_candidate_search_povm_lower_bound`,
  `Papers.arxiv_2602_19259.bbbv_candidate_search_sqrt_lower_bound`,
  `Papers.arxiv_2602_19259.bbbv_unique_marked_lower_bound`, and
  `Papers.arxiv_2602_19259.bbbv_unique_marked_two_thirds`: Theorem 4 (`\label{thm:bbbv}`,
  `main.tex:436-448`), proving the `Ω(√(M / t))` quantum query lower bound for arbitrary final
  POVMs and arbitrary constant success probability `α > 0` (and specializing to `t = 1`).
-/

public section

namespace Papers.arxiv_2602_19259

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped MatrixOrder ComplexOrder

/-! ### Definition 4: Candidate-Scanning Oracle Model (`def:candidate`) -/

section CandidateModel

/-- Restrict a predicate `pred : Fin n → Bool` to a candidate set `S ⊆ Fin n` indexed by
`Fin S.card` (Definition 4, `main.tex:406-416`). -/
noncomputable def candidateOracleBits {n : ℕ} (S : Finset (Fin n)) (pred : Fin n → Bool) :
    Fin S.card → Bool :=
  fun k ↦ pred (S.equivFin.symm k).1

/-- Number `t` of satisfying indices in candidate set `S` (`main.tex:415`). -/
def candidateSatisfyingCount {n : ℕ} (S : Finset (Fin n)) (pred : Fin n → Bool) : ℕ :=
  (S.filter fun j ↦ pred j = true).card

/-- The Hamming weight of `candidateOracleBits S pred` equals `candidateSatisfyingCount S pred`. -/
theorem weight_candidateOracleBits {n : ℕ} (S : Finset (Fin n)) (pred : Fin n → Bool) :
    weight (candidateOracleBits S pred) = candidateSatisfyingCount S pred := by
  unfold weight candidateSatisfyingCount candidateOracleBits
  refine Finset.card_bij (fun k _ ↦ (S.equivFin.symm k).1) ?_ ?_ ?_
  · intro k hk
    exact Finset.mem_filter.mpr ⟨(S.equivFin.symm k).2, (Finset.mem_filter.mp hk).2⟩
  · intro k₁ _ k₂ _ hEq
    exact S.equivFin.symm.injective (Subtype.ext hEq)
  · intro j hj
    obtain ⟨hjS, hpred⟩ := Finset.mem_filter.mp hj
    refine ⟨S.equivFin ⟨j, hjS⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
      exact hpred
    · simp

/-- The number of satisfying indices in `S` is at most `S.card`. -/
theorem candidateSatisfyingCount_le_card {n : ℕ} (S : Finset (Fin n)) (pred : Fin n → Bool) :
    candidateSatisfyingCount S pred ≤ S.card :=
  Finset.card_filter_le S _

/-- Projective measurement of the query register `Fin M` of `State M W` as a `POVM`. -/
noncomputable def regPOVM (M : ℕ) (W : Type*) [Fintype W] [DecidableEq W] :
    POVM (Fin M) (Fin M × Bool × W) where
  effect i := diagonal fun p : Fin M × Bool × W ↦ if p.1 = i then (1 : ℂ) else 0
  posSemidef i := by
    rw [posSemidef_diagonal_iff]
    intro p
    split_ifs <;> simp
  sum_effect := by
    ext p q
    simp only [Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hpq : p = q
    · subst hpq
      simp only [ite_true]
      rw [Finset.sum_eq_single p.1]
      · simp
      · intro i _ hi; simp [Ne.symm hi]
      · intro h; exact absurd (Finset.mem_univ p.1) h
    · simp only [hpq, ite_false]
      exact Finset.sum_eq_zero fun _ _ ↦ rfl

/-- Measuring a state `ψ : State M W` with `regPOVM M W` yields exactly `Cslib.Quantum.regProb`. -/
theorem regPOVM_prob {M : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (ψ : State M W) (i : Fin M) :
    (regPOVM M W).prob ψ i = regProb ψ i := by
  rw [POVM.prob, regPOVM, regProb_eq_sum]
  simp only [mulVec_diagonal, dotProduct, Pi.star_apply, Fintype.sum_prod_type, Complex.re_sum]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [ite_true, one_mul, Complex.star_def]
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  · intro j _ hji
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hji]
  · intro h; exact absurd (Finset.mem_univ i) h

end CandidateModel

/-! ### Theorem 3: Grover Candidate Search (`thm:grover`) -/

section GroverSearch

/-- Grover iteration count `⌊π / (4 θ)⌋` where `θ = searchAngle M t = arcsin(√(t / M))`. -/
noncomputable def groverIterations (M t : ℕ) : ℕ :=
  ⌊Real.pi / (4 * searchAngle M t)⌋₊

/-- Exact Grover success probability on a candidate set `S` after `k` oracle calls
(`main.tex:432`, via `Cslib.Quantum.sum_regProb_run_grover`). -/
theorem grover_candidate_search_prob {n : ℕ} (S : Finset (Fin n)) (hS : 0 < S.card)
    (pred : Fin n → Bool) (k : ℕ) :
    ∑ i with candidateOracleBits S pred i = true,
        regProb (run (grover S.card) (uniform S.card) (candidateOracleBits S pred) k) i =
      Real.sin ((2 * k + 1) * searchAngle S.card (candidateSatisfyingCount S pred)) ^ 2 := by
  rw [sum_regProb_run_grover hS, weight_candidateOracleBits]

/-- **Theorem 3 (`\label{thm:grover}`, `main.tex:418-434`)**: for any candidate register of size
`M` and any predicate `x : Fin M → Bool` with `t = weight x ≥ 1` marked items, Grover's
algorithm starting from `uniform M` makes `k = groverIterations M t ≤ (π / 4) √(M / t)` oracle
calls and measures a marked index with probability at least `1 / 2`. -/
theorem grover_candidate_search {M : ℕ} (x : Fin M → Bool) (ht : 1 ≤ weight x) :
    (1 / 2 : ℝ) ≤
        ∑ i with x i = true,
          regProb (run (grover M) (uniform M) x (groverIterations M (weight x))) i ∧
      (groverIterations M (weight x) : ℝ) ≤
        (Real.pi / 4) * Real.sqrt ((M : ℝ) / (weight x : ℝ)) := by
  set t := weight x with ht_def
  have htM : t ≤ M := weight_le_length x
  have hM : 0 < M := lt_of_lt_of_le (by omega) htM
  have hM0 : (0 : ℝ) < (M : ℝ) := by positivity
  have ht0 : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  set θ := searchAngle M t with hθ_def
  have hsin : Real.sin θ = Real.sqrt ((t : ℝ) / (M : ℝ)) := sin_searchAngle htM
  have hsin_pos : 0 < Real.sin θ := by rw [hsin]; positivity
  have hθ_pos : 0 < θ := Real.arcsin_pos.mpr (by positivity)
  have hθ_le : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hsin_le_θ : Real.sin θ ≤ θ := Real.sin_le hθ_pos.le
  set k := groverIterations M t with hk_def
  have hk_le : (k : ℝ) ≤ Real.pi / (4 * θ) := Nat.floor_le (by positivity)
  have hquery : (k : ℝ) ≤ (Real.pi / 4) * Real.sqrt ((M : ℝ) / (t : ℝ)) := by
    calc
      (k : ℝ) ≤ Real.pi / (4 * θ) := hk_le
      _ ≤ Real.pi / (4 * Real.sin θ) := by
          gcongr
      _ = Real.pi / (4 * Real.sqrt ((t : ℝ) / (M : ℝ))) := by rw [hsin]
      _ = (Real.pi / 4) * Real.sqrt ((M : ℝ) / (t : ℝ)) := by
          have hprod : Real.sqrt ((t : ℝ) / (M : ℝ)) * Real.sqrt ((M : ℝ) / (t : ℝ)) = 1 := by
            rw [← Real.sqrt_mul (by positivity),
              show ((t : ℝ) / (M : ℝ)) * ((M : ℝ) / (t : ℝ)) = 1 by field_simp, Real.sqrt_one]
          have hsqt_ne : Real.sqrt ((t : ℝ) / (M : ℝ)) ≠ 0 := by positivity
          field_simp [hsqt_ne]
          linarith [congrArg (Real.pi * ·) hprod]
  refine ⟨?_, hquery⟩
  rw [sum_regProb_run_grover hM, ← ht_def, ← hθ_def]
  rcases lt_trichotomy M (2 * t) with hgt | heq | hlt
  · -- Case `t / M > 1 / 2`: `θ > π / 4`, so `k = 0` and `sin²(θ) = t / M > 1 / 2`.
    have hhalf_lt : (1 / 2 : ℝ) < (t : ℝ) / (M : ℝ) := by
      rw [div_lt_div_iff₀ zero_lt_two hM0]
      have : (M : ℝ) < 2 * (t : ℝ) := by exact_mod_cast hgt
      linarith
    have hsin_pi4 : Real.sin (Real.pi / 4) < Real.sin θ := by
      rw [Real.sin_pi_div_four, hsin]
      have hsq : (Real.sqrt 2 / 2) ^ 2 < (Real.sqrt ((t : ℝ) / (M : ℝ))) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
        linarith
      nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg ((t : ℝ) / (M : ℝ))]
    have hpi4_lt_θ : Real.pi / 4 < θ := by
      by_contra hle
      push Not at hle
      have hsin_le := Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hle
      linarith
    have hratio_lt : Real.pi / (4 * θ) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have hk0 : k = 0 := Nat.floor_eq_zero.mpr hratio_lt
    rw [hk0]
    simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, hsin,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (t : ℝ) / (M : ℝ))]
    linarith
  · -- Case `t / M = 1 / 2`: `θ = π / 4`, so `k = 1` and `sin²(3π / 4) = 1 / 2`.
    have hratio : (t : ℝ) / (M : ℝ) = 1 / 2 := by
      have hM_eq : (M : ℝ) = 2 * (t : ℝ) := by exact_mod_cast heq
      rw [hM_eq]
      field_simp [ht0.ne']
    have hθ_eq : θ = Real.pi / 4 := by
      have hsq : Real.sqrt ((1 : ℝ) / 2) = Real.sin (Real.pi / 4) := by
        rw [Real.sin_pi_div_four, Real.sqrt_div zero_le_one, Real.sqrt_one]
        have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hpos : 0 < Real.sqrt 2 := by positivity
        field_simp [hpos.ne']
        linarith
      rw [hθ_def, searchAngle, hratio, hsq, Real.arcsin_sin (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])]
    have hk1 : k = 1 := by
      rw [hk_def, groverIterations, ← hθ_def, hθ_eq]
      have hdiv : Real.pi / (4 * (Real.pi / 4)) = 1 := by
        field_simp [Real.pi_pos.ne']
      rw [hdiv]
      exact Nat.floor_one
    rw [hk1, hθ_eq]
    have h3 : (2 * ((1 : ℕ) : ℝ) + 1) * (Real.pi / 4) = Real.pi - Real.pi / 4 := by
      push_cast; ring
    rw [h3, Real.sin_pi_sub, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  · -- Case `t / M < 1 / 2`: `(2k + 1) θ` lies within `θ` of `π / 2`, so `sin² ≥ 1 - t/M > 1/2`.
    have hk_gt : Real.pi / (4 * θ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    set y : ℝ := (2 * (k : ℝ) + 1) * θ with hy_def
    have hy1 : y ≤ Real.pi / 2 + θ := by
      nlinarith [(le_div_iff₀ (by positivity)).mp hk_le]
    have hy2 : Real.pi / 2 - θ < y := by
      nlinarith [(div_lt_iff₀ (by positivity)).mp hk_gt]
    have hcos : Real.cos y ^ 2 ≤ Real.sin θ ^ 2 := by
      rw [← Real.sin_pi_div_two_sub]
      have h1 : Real.sin (Real.pi / 2 - y) ≤ Real.sin θ :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hθ_le (by linarith)
      have h2 : -Real.sin θ ≤ Real.sin (Real.pi / 2 - y) := by
        rw [← Real.sin_neg]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      nlinarith
    have htm_le : (t : ℝ) / (M : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hM0 zero_lt_two]
      have : 2 * (t : ℝ) ≤ (M : ℝ) := by exact_mod_cast hlt.le
      linarith
    rw [hsin, Real.sq_sqrt (by positivity)] at hcos
    nlinarith [Real.sin_sq_add_cos_sq y]

/-- **Theorem 3 on an explicit candidate set `S ⊆ Fin n`**: if `S` contains `t ≥ 1` indices
satisfying `pred`, Grover's algorithm finds a satisfying index in `S` with probability at least
`1 / 2` using `groverIterations S.card t ≤ (π / 4) * √(S.card / t)` oracle calls. -/
theorem grover_candidate_search_on_set {n : ℕ} (S : Finset (Fin n)) (pred : Fin n → Bool)
    (ht : 1 ≤ candidateSatisfyingCount S pred) :
    (1 / 2 : ℝ) ≤
        ∑ i with candidateOracleBits S pred i = true,
          regProb (run (grover S.card) (uniform S.card) (candidateOracleBits S pred)
            (groverIterations S.card (candidateSatisfyingCount S pred))) i ∧
      (groverIterations S.card (candidateSatisfyingCount S pred) : ℝ) ≤
        (Real.pi / 4) * Real.sqrt ((S.card : ℝ) / (candidateSatisfyingCount S pred : ℝ)) := by
  have h := grover_candidate_search (candidateOracleBits S pred)
    (by rwa [weight_candidateOracleBits])
  rwa [weight_candidateOracleBits] at h

end GroverSearch

/-! ### Theorem 4: BBBV Lower Bound for Candidate Scanning (`thm:bbbv`) -/

section BBBVLowerBound

/-- For any POVM `P` on `ℂ^ι`, subset `S` of outcomes, and unit vectors `ψ, φ`, the event
probabilities on `S` differ by at most `2 ‖ψ - φ‖`. -/
theorem povm_sum_prob_sub_le {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (P : POVM A ι) (S : Finset A) {ψ φ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    (∑ a ∈ S, P.prob ψ a) - (∑ a ∈ S, P.prob φ a) ≤ 2 * ‖ψ - φ‖ := by
  let E : Matrix ι ι ℂ := ∑ a ∈ S, P.effect a
  have hE : E.PosSemidef := posSemidef_sum S fun a _ ↦ P.posSemidef a
  let R : Matrix ι ι ℂ := CFC.sqrt E
  have hR_self : Rᴴ = R := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg E)).isHermitian.eq
  have hR_sq : R * R = E := CFC.sqrt_mul_sqrt_self _ hE.nonneg
  let mapR (v : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι := WithLp.toLp 2 (R *ᵥ v.ofLp)
  have hnorm_sq (v : EuclideanSpace ℂ ι) : ‖mapR v‖ ^ 2 = ∑ a ∈ S, P.prob v a := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow, ← EuclideanSpace.star_dotProduct_self_eq_norm_sq,
      Complex.ofReal_sum]
    simp_rw [POVM.ofReal_prob]
    rw [← dotProduct_sum, ← sum_mulVec]
    change star (R *ᵥ v.ofLp) ⬝ᵥ (R *ᵥ v.ofLp) = star v.ofLp ⬝ᵥ (E *ᵥ v.ofLp)
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hR_self, hR_sq]
  have hnorm_le (v : EuclideanSpace ℂ ι) : ‖mapR v‖ ≤ ‖v‖ := by
    have hsq : ‖mapR v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [hnorm_sq v, ← P.sum_prob v]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        fun a _ _ ↦ P.prob_nonneg v a
    nlinarith [norm_nonneg (mapR v), norm_nonneg v]
  have hmap_sub : mapR (ψ - φ) = mapR ψ - mapR φ := by
    ext i
    simp [mapR, Matrix.mulVec_sub]
  have hdiff : ‖mapR ψ‖ - ‖mapR φ‖ ≤ ‖ψ - φ‖ := by
    calc
      ‖mapR ψ‖ - ‖mapR φ‖ ≤ ‖mapR ψ - mapR φ‖ := norm_sub_norm_le _ _
      _ = ‖mapR (ψ - φ)‖ := by rw [← hmap_sub]
      _ ≤ ‖ψ - φ‖ := hnorm_le (ψ - φ)
  have hsum_le : ‖mapR ψ‖ + ‖mapR φ‖ ≤ 2 := by
    linarith [hnorm_le ψ, hnorm_le φ]
  rw [← hnorm_sq ψ, ← hnorm_sq φ]
  calc
    ‖mapR ψ‖ ^ 2 - ‖mapR φ‖ ^ 2 = (‖mapR ψ‖ + ‖mapR φ‖) * (‖mapR ψ‖ - ‖mapR φ‖) := by ring
    _ ≤ (‖mapR ψ‖ + ‖mapR φ‖) * ‖ψ - φ‖ := by gcongr
    _ ≤ 2 * ‖ψ - φ‖ := by gcongr

/-- Projection onto the control-`1` subspace supported on marked indices of `x : Fin M → Bool`. -/
private noncomputable def blockCtrlProj {M : ℕ} {W : Type*} (x : Fin M → Bool) (ψ : State M W) :
    State M W :=
  WithLp.toLp 2 fun p ↦ if x p.1 = true ∧ p.2.1 = true then ψ.ofLp p else 0

private theorem phaseOracle_sub_self {M : ℕ} {W : Type*} (x : Fin M → Bool) (ψ : State M W) :
    phaseOracle x ψ - ψ = (-2 : ℂ) • blockCtrlProj x ψ := by
  ext p
  simp only [PiLp.sub_apply, phaseOracle_apply, PiLp.smul_apply, blockCtrlProj, smul_eq_mul]
  cases x p.1 <;> cases p.2.1 <;> simp
  ring

private theorem norm_run_sub_zero_le {M : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → State M W →ₗᵢ[ℂ] State M W) (ψ₀ : State M W) (x : Fin M → Bool) (Q : ℕ) :
    ‖run U ψ₀ x Q - run U ψ₀ (fun _ ↦ false) Q‖ ≤
      2 * ∑ s ∈ Finset.range Q, ‖blockCtrlProj x (run U ψ₀ (fun _ ↦ false) s)‖ := by
  induction Q with
  | zero => simp [run]
  | succ Q ih =>
    set a := run U ψ₀ x Q
    set b := run U ψ₀ (fun _ ↦ false) Q
    have hstep : run U ψ₀ x (Q + 1) - run U ψ₀ (fun _ ↦ false) (Q + 1) =
        U (Q + 1) (phaseOracle x a - b) := by
      simp only [run, phaseOracle_zero, map_sub, a, b]
    rw [hstep, LinearIsometry.norm_map, Finset.sum_range_succ, mul_add]
    calc
      ‖phaseOracle x a - b‖
        ≤ ‖phaseOracle x a - phaseOracle x b‖ + ‖phaseOracle x b - b‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖a - b‖ + 2 * ‖blockCtrlProj x b‖ := by
          rw [← map_sub, norm_phaseOracle, phaseOracle_sub_self, norm_smul]
          norm_num
      _ ≤ _ := by linarith

private theorem norm_sq_blockCtrlProj_le {M : ℕ} {W : Type*} [Fintype W]
    (x : Fin M → Bool) (ψ : State M W) :
    ‖blockCtrlProj x ψ‖ ^ 2 ≤ ∑ j with x j = true, regProb ψ j := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  calc
    ∑ j : Fin M, ∑ w : Bool × W, ‖(blockCtrlProj x ψ).ofLp (j, w)‖ ^ 2
      = ∑ j : Fin M, if x j = true then
          ∑ w : Bool × W, ‖(blockCtrlProj x ψ).ofLp (j, w)‖ ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : x j = true
        · simp [hj]
        · simp only [hj]
          exact Finset.sum_eq_zero fun w _ ↦ by simp [blockCtrlProj, hj]
    _ = ∑ j with x j = true, ∑ w : Bool × W, ‖(blockCtrlProj x ψ).ofLp (j, w)‖ ^ 2 := by
        rw [Finset.sum_filter]
    _ ≤ ∑ j with x j = true, regProb ψ j := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [regProb_eq_sum]
        refine Finset.sum_le_sum fun w _ ↦ ?_
        simp only [blockCtrlProj, PiLp.toLp_apply]
        split_ifs
        · exact le_rfl
        · simp only [norm_zero, zero_pow two_ne_zero]
          positivity

/-- The `r`-th disjoint `t`-element block oracle on `Fin M` (`r < ⌊M / t⌋`), marking the indices
`j ∈ [r * t, (r + 1) * t)`. -/
def blockOracle (M t : ℕ) (r : Fin (M / t)) : Fin M → Bool :=
  fun j ↦ decide (r.val * t ≤ j.val ∧ j.val < (r.val + 1) * t)

/-- Each block oracle `blockOracle M t r` marks exactly `t` items. -/
theorem weight_blockOracle {M t : ℕ} (r : Fin (M / t)) :
    weight (blockOracle M t r) = t := by
  have hbound : r.val * t + t ≤ M := by
    have h1 : (r.val + 1) * t ≤ M :=
      (Nat.mul_le_mul_right t (Nat.succ_le_of_lt r.isLt)).trans (Nat.div_mul_le_self M t)
    rwa [add_mul, one_mul] at h1
  unfold weight blockOracle
  have hbij :
      #(Finset.univ.filter fun j : Fin M ↦
        decide (r.val * t ≤ j.val ∧ j.val < (r.val + 1) * t) = true) =
      #(Finset.univ : Finset (Fin t)) := by
    refine Finset.card_bij
      (fun j hj ↦ ⟨j.val - r.val * t, by
        have h := decide_eq_true_eq.mp (Finset.mem_filter.mp hj).2
        rw [add_mul, one_mul] at h
        omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro j₁ hj₁ j₂ hj₂ hEq
      have h1 := decide_eq_true_eq.mp (Finset.mem_filter.mp hj₁).2
      have h2 := decide_eq_true_eq.mp (Finset.mem_filter.mp hj₂).2
      have hv : j₁.val - r.val * t = j₂.val - r.val * t := congrArg Fin.val hEq
      exact Fin.ext (by omega)
    · intro u _
      refine ⟨⟨r.val * t + u.val, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
          add_mul, one_mul]
        constructor <;> omega
      · exact Fin.ext (by dsimp only; omega)
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- Distinct block oracles mark disjoint sets of indices. -/
theorem blockOracle_disjoint {M t : ℕ} {r₁ r₂ : Fin (M / t)} (hne : r₁ ≠ r₂) (j : Fin M) :
    ¬ (blockOracle M t r₁ j = true ∧ blockOracle M t r₂ j = true) := by
  simp only [blockOracle, decide_eq_true_eq]
  rintro ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
  have hne' : r₁.val ≠ r₂.val := fun h ↦ hne (Fin.ext h)
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · have : (r₁.val + 1) * t ≤ r₂.val * t := Nat.mul_le_mul_right t hlt
    omega
  · have : (r₂.val + 1) * t ≤ r₁.val * t := Nat.mul_le_mul_right t hgt
    omega

/-- **BBBV hybrid squared-distance sum over `⌊M / t⌋` disjoint `t`-marked blocks**
(`main.tex:445-447`): for any `Q`-query quantum algorithm `(U, ψ₀)` with unit initial state `ψ₀`,
`∑_{r < ⌊M/t⌋} ‖run U ψ₀ (blockOracle M t r) Q - run U ψ₀ 0 Q‖² ≤ 4 Q²`. -/
theorem bbbv_hybrid_sum_sq_blocks {M t : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → State M W →ₗᵢ[ℂ] State M W) {ψ₀ : State M W} (hψ₀ : ‖ψ₀‖ = 1) (Q : ℕ) :
    ∑ r : Fin (M / t),
        ‖run U ψ₀ (blockOracle M t r) Q - run U ψ₀ (fun _ ↦ false) Q‖ ^ 2 ≤
      4 * (Q : ℝ) ^ 2 := by
  set φ := run U ψ₀ (fun _ ↦ false)
  have hblock_sum (s : ℕ) :
      ∑ r : Fin (M / t), ‖blockCtrlProj (blockOracle M t r) (φ s)‖ ^ 2 ≤ 1 := by
    let B (r : Fin (M / t)) : Finset (Fin M) :=
      Finset.univ.filter fun j : Fin M ↦ blockOracle M t r j = true
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (M / t))) B := by
      intro r₁ _ r₂ _ hne
      change Disjoint (B r₁) (B r₂)
      rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      exact blockOracle_disjoint hne j
        ⟨(Finset.mem_filter.mp hj₁).2, (Finset.mem_filter.mp hj₂).2⟩
    calc
      ∑ r : Fin (M / t), ‖blockCtrlProj (blockOracle M t r) (φ s)‖ ^ 2
        ≤ ∑ r : Fin (M / t), ∑ j ∈ B r, regProb (φ s) j :=
          Finset.sum_le_sum fun r _ ↦ norm_sq_blockCtrlProj_le (blockOracle M t r) (φ s)
      _ = ∑ j ∈ Finset.univ.biUnion B, regProb (φ s) j := (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ j : Fin M, regProb (φ s) j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun j _ _ ↦ by rw [regProb_eq_sum]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
      _ = 1 := by rw [sum_regProb, norm_run, hψ₀, one_pow]
  calc
    ∑ r : Fin (M / t), ‖run U ψ₀ (blockOracle M t r) Q - φ Q‖ ^ 2
      ≤ ∑ r : Fin (M / t),
          (2 * ∑ s ∈ Finset.range Q, ‖blockCtrlProj (blockOracle M t r) (φ s)‖) ^ 2 :=
        Finset.sum_le_sum fun r _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (norm_run_sub_zero_le U ψ₀ (blockOracle M t r) Q) 2
    _ ≤ ∑ r : Fin (M / t),
          4 * ((Q : ℝ) * ∑ s ∈ Finset.range Q, ‖blockCtrlProj (blockOracle M t r) (φ s)‖ ^ 2) := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        rw [mul_pow]
        norm_num
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.range Q)
          (f := fun s ↦ ‖blockCtrlProj (blockOracle M t r) (φ s)‖)
    _ = 4 * ((Q : ℝ) * ∑ s ∈ Finset.range Q,
          ∑ r : Fin (M / t), ‖blockCtrlProj (blockOracle M t r) (φ s)‖ ^ 2) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 4 * ((Q : ℝ) * ∑ _s ∈ Finset.range Q, (1 : ℝ)) := by
        gcongr with s _
        exact hblock_sum s
    _ = 4 * (Q : ℝ) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        ring

/-- **Theorem 4 (`\label{thm:bbbv}`, `main.tex:436-448`), master hybrid bound for arbitrary final
POVMs**: if a `Q`-query quantum algorithm `(U, ψ₀)` (with `‖ψ₀‖ = 1`) followed by any POVM
`P : POVM (Fin M) (Fin M × Bool × W)` outputs a marked index with probability at least `α` on
every `t`-marked input `x : Fin M → Bool`, then `⌊M / t⌋ * α - 1 ≤ 4 * Q * √⌊M / t⌋`. -/
theorem bbbv_candidate_search_povm_lower_bound {M t : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (U : ℕ → State M W →ₗᵢ[ℂ] State M W) {ψ₀ : State M W} (hψ₀ : ‖ψ₀‖ = 1)
    (P : POVM (Fin M) (Fin M × Bool × W)) (Q : ℕ) {α : ℝ}
    (hsucc : ∀ x : Fin M → Bool, weight x = t →
      α ≤ ∑ j with x j = true, P.prob (run U ψ₀ x Q) j) :
    ((M / t : ℕ) : ℝ) * α - 1 ≤ 4 * (Q : ℝ) * Real.sqrt ((M / t : ℕ) : ℝ) := by
  set K : ℕ := M / t
  set φ := run U ψ₀ (fun _ ↦ false) Q
  have hφ : ‖φ‖ = 1 := by rw [norm_run, hψ₀]
  let B (r : Fin K) : Finset (Fin M) :=
    Finset.univ.filter fun j : Fin M ↦ blockOracle M t r j = true
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin K)) B := by
    intro r₁ _ r₂ _ hne
    change Disjoint (B r₁) (B r₂)
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    exact blockOracle_disjoint hne j
      ⟨(Finset.mem_filter.mp hj₁).2, (Finset.mem_filter.mp hj₂).2⟩
  have hsum_succ : (K : ℝ) * α ≤
      ∑ r : Fin K, ∑ j ∈ B r, P.prob (run U ψ₀ (blockOracle M t r) Q) j := by
    calc
      (K : ℝ) * α = ∑ _r : Fin K, α := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ r : Fin K, ∑ j ∈ B r, P.prob (run U ψ₀ (blockOracle M t r) Q) j :=
        Finset.sum_le_sum fun r _ ↦ hsucc (blockOracle M t r) (weight_blockOracle r)
  have hsum_zero : ∑ r : Fin K, ∑ j ∈ B r, P.prob φ j ≤ 1 := by
    calc
      ∑ r : Fin K, ∑ j ∈ B r, P.prob φ j
        = ∑ j ∈ Finset.univ.biUnion B, P.prob φ j := (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ j : Fin M, P.prob φ j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun j _ _ ↦ P.prob_nonneg φ j
      _ = 1 := by rw [P.sum_prob, hφ, one_pow]
  have hdiff_le :
      (K : ℝ) * α - 1 ≤ 2 * ∑ r : Fin K, ‖run U ψ₀ (blockOracle M t r) Q - φ‖ := by
    calc
      (K : ℝ) * α - 1
        ≤ (∑ r : Fin K, ∑ j ∈ B r, P.prob (run U ψ₀ (blockOracle M t r) Q) j) -
            ∑ r : Fin K, ∑ j ∈ B r, P.prob φ j := by linarith
      _ = ∑ r : Fin K,
            ((∑ j ∈ B r, P.prob (run U ψ₀ (blockOracle M t r) Q) j) -
              ∑ j ∈ B r, P.prob φ j) := (Finset.sum_sub_distrib _ _).symm
      _ ≤ ∑ r : Fin K, 2 * ‖run U ψ₀ (blockOracle M t r) Q - φ‖ :=
          Finset.sum_le_sum fun r _ ↦
            povm_sum_prob_sub_le P (B r) (by rw [norm_run, hψ₀]) hφ
      _ = 2 * ∑ r : Fin K, ‖run U ψ₀ (blockOracle M t r) Q - φ‖ := (Finset.mul_sum _ _ _).symm
  have hcs :
      (∑ r : Fin K, ‖run U ψ₀ (blockOracle M t r) Q - φ‖) ^ 2 ≤
        (2 * (Q : ℝ) * Real.sqrt (K : ℝ)) ^ 2 := by
    have hsq := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin K)))
      (f := fun r ↦ ‖run U ψ₀ (blockOracle M t r) Q - φ‖)
    rw [Finset.card_univ, Fintype.card_fin] at hsq
    have hhyb := bbbv_hybrid_sum_sq_blocks (t := t) U hψ₀ Q
    calc
      (∑ r : Fin K, ‖run U ψ₀ (blockOracle M t r) Q - φ‖) ^ 2
        ≤ (K : ℝ) * ∑ r : Fin K, ‖run U ψ₀ (blockOracle M t r) Q - φ‖ ^ 2 := hsq
      _ ≤ (K : ℝ) * (4 * (Q : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hhyb (Nat.cast_nonneg K)
      _ = (2 * (Q : ℝ) * Real.sqrt (K : ℝ)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)]
          ring
  have hsum_norm : ∑ r : Fin K, ‖run U ψ₀ (blockOracle M t r) Q - φ‖ ≤
      2 * (Q : ℝ) * Real.sqrt (K : ℝ) := by
    have hnn1 : 0 ≤ ∑ r : Fin K, ‖run U ψ₀ (blockOracle M t r) Q - φ‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hnn2 : 0 ≤ 2 * (Q : ℝ) * Real.sqrt (K : ℝ) := by positivity
    nlinarith
  linarith

/-- **Theorem 4 (`\label{thm:bbbv}`, `main.tex:436-448`), explicit `Ω(√(M / t))` lower bound**:
for any `1 ≤ t ≤ M`, constant success probability `α > 0` with `4 / α ≤ M / t`, and any
`Q`-query quantum algorithm `(U, ψ₀)` with arbitrary final POVM `P` succeeding with probability
at least `α` on every `t`-marked predicate, `(α / (8 √2)) * √(M / t) ≤ Q`. -/
theorem bbbv_candidate_search_sqrt_lower_bound {M t : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (ht : 1 ≤ t) (htM : t ≤ M) {α : ℝ} (hα : 0 < α) (hratio : 4 / α ≤ (M : ℝ) / (t : ℝ))
    (U : ℕ → State M W →ₗᵢ[ℂ] State M W) {ψ₀ : State M W} (hψ₀ : ‖ψ₀‖ = 1)
    (P : POVM (Fin M) (Fin M × Bool × W)) (Q : ℕ)
    (hsucc : ∀ x : Fin M → Bool, weight x = t →
      α ≤ ∑ j with x j = true, P.prob (run U ψ₀ x Q) j) :
    (α / (8 * Real.sqrt 2)) * Real.sqrt ((M : ℝ) / (t : ℝ)) ≤ (Q : ℝ) := by
  set K : ℕ := M / t
  have ht0 : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hK_ge1 : 1 ≤ K := Nat.div_pos htM (by omega)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  -- Since `K ≥ 1` and `M < (K + 1) * t ≤ 2 * K * t`, we have `M / (2 t) ≤ K`.
  have hM_lt : (M : ℝ) < ((K : ℝ) + 1) * (t : ℝ) := by
    have hnat : M < (K + 1) * t := by
      have hmod : t * K + M % t = M := Nat.div_add_mod M t
      have hlt := Nat.mod_lt M (by omega : 0 < t)
      rw [add_mul, one_mul, mul_comm K t]
      omega
    exact_mod_cast hnat
  have hhalf_le_K : (M : ℝ) / (2 * (t : ℝ)) ≤ (K : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge1
    nlinarith
  have hKα : 2 ≤ (K : ℝ) * α := by
    have h1 : 4 ≤ ((M : ℝ) / (t : ℝ)) * α := (div_le_iff₀ hα).mp hratio
    have h2 : (M : ℝ) / (t : ℝ) ≤ 2 * (K : ℝ) := by
      rw [div_le_iff₀ ht0]
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge1
      nlinarith
    nlinarith
  have hmaster := bbbv_candidate_search_povm_lower_bound (t := t) U hψ₀ P Q hsucc
  have hQ_ge_sqrtK : (α / 8) * Real.sqrt (K : ℝ) ≤ (Q : ℝ) := by
    have hsqrt_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_pos
    have hsq : Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) = (K : ℝ) := Real.mul_self_sqrt hK_pos.le
    have h1 : (K : ℝ) * α / 2 ≤ 4 * (Q : ℝ) * Real.sqrt (K : ℝ) := by linarith
    have h2 : (α / 8) * Real.sqrt (K : ℝ) * (8 * Real.sqrt (K : ℝ)) ≤
        (Q : ℝ) * (8 * Real.sqrt (K : ℝ)) := by
      calc
        (α / 8) * Real.sqrt (K : ℝ) * (8 * Real.sqrt (K : ℝ))
          = (Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ)) * α := by ring
        _ = (K : ℝ) * α := by rw [hsq]
        _ ≤ 8 * (Q : ℝ) * Real.sqrt (K : ℝ) := by linarith
        _ = (Q : ℝ) * (8 * Real.sqrt (K : ℝ)) := by ring
    exact le_of_mul_le_mul_right h2 (by positivity)
  have hsqrt_cmp : Real.sqrt ((M : ℝ) / (t : ℝ)) / Real.sqrt 2 ≤ Real.sqrt (K : ℝ) := by
    rw [← Real.sqrt_div (by positivity), div_div, mul_comm (t : ℝ) 2]
    exact Real.sqrt_le_sqrt hhalf_le_K
  calc
    (α / (8 * Real.sqrt 2)) * Real.sqrt ((M : ℝ) / (t : ℝ))
      = (α / 8) * (Real.sqrt ((M : ℝ) / (t : ℝ)) / Real.sqrt 2) := by ring
    _ ≤ (α / 8) * Real.sqrt (K : ℝ) := mul_le_mul_of_nonneg_left hsqrt_cmp (by positivity)
    _ ≤ (Q : ℝ) := hQ_ge_sqrtK

/-- **Theorem 4 specialization (`t = 1`, `main.tex:439`)**: for a unique marked item, any `Q`-query
quantum algorithm with arbitrary final POVM `P` achieving success probability `α > 0` satisfies
`M * α - 1 ≤ 4 * Q * √M` (hence `(α / 8) * √M ≤ Q` whenever `2 / α ≤ M`). -/
theorem bbbv_unique_marked_lower_bound {M : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (U : ℕ → State M W →ₗᵢ[ℂ] State M W) {ψ₀ : State M W} (hψ₀ : ‖ψ₀‖ = 1)
    (P : POVM (Fin M) (Fin M × Bool × W)) (Q : ℕ) {α : ℝ}
    (hsucc : ∀ s : Fin M, α ≤ P.prob (run U ψ₀ (marked s) Q) s) :
    (M : ℝ) * α - 1 ≤ 4 * (Q : ℝ) * Real.sqrt (M : ℝ) := by
  have h := bbbv_candidate_search_povm_lower_bound (M := M) (t := 1) U hψ₀ P Q (α := α)
    (fun x hx ↦ by
      have hcard : #(Finset.univ.filter fun j : Fin M ↦ x j = true) = 1 := hx
      obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hcard
      have hx_eq : x = marked s := by
        ext j
        have hj : j ∈ Finset.univ.filter (fun i : Fin M ↦ x i = true) ↔ j = s := by
          rw [hs, Finset.mem_singleton]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [marked]
        cases hxj : x j <;> simp_all
      rw [hs, Finset.sum_singleton, hx_eq]
      exact hsucc s)
  simpa only [Nat.div_one] using h

/-- Direct connection to `Cslib.Quantum.card_sub_two_le` (`t = 1`, `α = 2 / 3`, query-register
measurement `regProb`). -/
theorem bbbv_unique_marked_two_thirds {M : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → State M W →ₗᵢ[ℂ] State M W) {ψ₀ : State M W} (hψ₀ : ‖ψ₀‖ = 1) (Q : ℕ)
    (hsucc : ∀ s : Fin M, (2 / 3 : ℝ) ≤ regProb (run U ψ₀ (marked s) Q) s) :
    (M : ℝ) - 2 ≤ 144 * (Q : ℝ) ^ 2 :=
  Cslib.Quantum.card_sub_two_le U hψ₀ Q hsucc

end BBBVLowerBound

end Papers.arxiv_2602_19259
