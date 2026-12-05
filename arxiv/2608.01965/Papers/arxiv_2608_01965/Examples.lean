module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Marmsoler, "Isabelle/STARK: A
   Formalization of zk-STARK in Isabelle/HOL", arXiv:2608.01965,
   https://arxiv.org/abs/2608.01965. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01965.Completeness
public import Papers.arxiv_2608_01965.Soundness
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Concrete Finite-Field Instantiations: GF(5) Square Sequence and GF(17) Soundness Witness

Instantiates the executable STARK protocol, completeness theorem, and staged soundness theorem on
concrete prime finite fields:

1. **GF(5) Square-Sequence Completeness Example** (`Core/Galois_Field_5.thy` and
   `Examples/Square_Sequence.thy`, Section 9 of `arXiv:2608.01965`): `F = ZMod 5`, primitive
   generator `ω = 2` (`primOrder = 4`), `traceLen = 2`, `evalLen = 2`, coset shift `2`,
   boundary constraint `T(1) = 2`, transition constraint `T(4X) = T(X)^2` at `X = 1`, and honest
   trace polynomial `T(X) = 3 + 4X` (`[2, 4]`), unconditionally discharging `honestTraceValid`,
   `completeness`, and `completeness_accept_prob_one`.
2. **GF(17) Unsatisfiable Soundness Witness**: `F = ZMod 17`, primitive generator `ω = 3`
   (`primOrder = 16`), `traceLen = 2`, `evalLen = 8` (`scaleFactor = 4`), coset shift `3`,
   unsatisfiable constraints `T(1) = 2`, `T(16) = 5`, `T(16X) = T(X)^2` at `X = 1`, unique-decoding
   radii `eT = eC = 1`, and an adaptive syntactic ROM adversary `gf17SampleAdversary`,
   unconditionally demonstrating joint non-vacuity of `stark_soundness` and `stark_soundness_rom`.

## Main definitions

* `gf5Domain`, `gf5Sampler`, `gf5SquareSpec`, `gf5HonestTrace`: GF(5) square-sequence instance.
* `gf17Domain`, `gf17Sampler`, `gf17UnsatSpec`, `gf17SoundnessParams`, `gf17SampleAdversary`:
  GF(17) unsatisfiable soundness instance and adaptive ROM adversary.

## Main results

* `gf5_honestTraceValid`, `gf5_completeness`, `gf5_completeness_accept_prob_one`: concrete
  completeness theorems for the GF(5) square sequence.
* `gf17_not_existsValidTrace`, `gf17_adversary_controlled`, `gf17_soundness_bound`: concrete
  unconditional joint-hypothesis instantiation of `stark_soundness` and `stark_soundness_rom`.
-/

public section

namespace Papers.arxiv_2608_01965

open scoped ENNReal
open Polynomial

/-! ### Local prime-field facts and shared algebraic helpers -/

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance instFactPrimeSeventeen : Fact (Nat.Prime 17) := ⟨by decide⟩

private theorem isPrimitiveRoot_of_mod_check {F : Type} [Field F] {ω : F} {n : ℕ}
    (hn : 0 < n) (hpow : ω ^ n = 1)
    (hmod : ∀ r : Fin n, ω ^ r.val = 1 → r.val = 0) :
    IsPrimitiveRoot ω n := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨hpow, fun l hl ↦ ?_⟩
  have hred : ω ^ (l % n) = 1 := by
    have hdiv := Nat.div_add_mod l n
    rw [← hdiv, pow_add, pow_mul, hpow, one_pow, one_mul] at hl
    exact hl
  exact Nat.dvd_of_mod_eq_zero (hmod ⟨l % n, Nat.mod_lt l hn⟩ hred)

private theorem natDegree_le_one_of_degree_lt_two {F : Type} [Field F] {T : F[X]}
    (hdeg : T.degree < (2 : ℕ)) : T.natDegree ≤ 1 := by
  by_cases h0 : T = 0
  · simp [h0]
  · have := (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hdeg
    omega

private theorem natDegree_boundary_constraint_le {F : Type} [Field F] (dom : StarkDomain F)
    {c : F} {rs : List ℕ} {T : F[X]} (hdeg : T.degree < (2 : ℕ)) :
    (constraintPoly dom
      ({ poly := MvPolynomial.X (0 : Fin 2) - MvPolynomial.C c
         rootIndices := rs
         quotientDegBound := 0 } : Constraint F 2) T).natDegree ≤ 1 := by
  have hT := natDegree_le_one_of_degree_lt_two hdeg
  have hpoly : constraintPoly dom
      ({ poly := MvPolynomial.X (0 : Fin 2) - MvPolynomial.C c
         rootIndices := rs
         quotientDegBound := 0 } : Constraint F 2) T =
      dom.tracePowersOf T 0 - Polynomial.C c := by
    rw [constraintPoly_eq_aeval]; simp
  rw [hpoly]
  refine (Polynomial.natDegree_sub_le _ _).trans ?_
  simp only [Polynomial.natDegree_C, Nat.zero_le, max_eq_left]
  exact (dom.natDegree_tracePowersOf_le T 0).trans hT

private theorem natDegree_square_transition_constraint_le {F : Type} [Field F] (dom : StarkDomain F)
    {T : F[X]} (hdeg : T.degree < (2 : ℕ)) :
    (constraintPoly dom
      ({ poly := MvPolynomial.X (1 : Fin 2) - (MvPolynomial.X (0 : Fin 2)) ^ 2
         rootIndices := [0]
         quotientDegBound := 1 } : Constraint F 2) T).natDegree ≤ 2 := by
  have hT := natDegree_le_one_of_degree_lt_two hdeg
  have hpoly : constraintPoly dom
      ({ poly := MvPolynomial.X (1 : Fin 2) - (MvPolynomial.X (0 : Fin 2)) ^ 2
         rootIndices := [0]
         quotientDegBound := 1 } : Constraint F 2) T =
      dom.tracePowersOf T 1 - (dom.tracePowersOf T 0) ^ 2 := by
    rw [constraintPoly_eq_aeval]; simp
  rw [hpoly]
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact (dom.natDegree_tracePowersOf_le T 1).trans (by omega)
  · exact (Polynomial.natDegree_pow_le).trans (by
      have := (dom.natDegree_tracePowersOf_le T 0).trans hT
      omega)

/-! ### Example 1: GF(5) Square-Sequence Completeness (`Core/Galois_Field_5.thy`, Section 9) -/

/-- GF(5) STARK domain (`Core/Galois_Field_5.thy`, `Examples/Square_Sequence.thy`, Section 9):
`F = ZMod 5`, `ω = 2` (`primOrder = 4`), `traceLen = 2`, `evalLen = 2`, coset shift `2`. -/
def gf5Domain : StarkDomain (ZMod 5) where
  h2 := by decide
  primOrder := 4
  hPrimOrderPos := by decide
  ω := 2
  hω := isPrimitiveRoot_of_mod_check (by decide) (by decide) (by decide)
  logTraceLen := 1
  logEvalLen := 1
  hLogTracePos := le_rfl
  hLogLe := le_rfl
  hEvalDiv := by decide
  shift := 2
  hShiftNe := by decide
  hCosetDisjoint := by decide

/-- Canonical `ZMod.val` query sampler over `ZMod 5`. -/
def gf5Sampler : QuerySampler (ZMod 5) where
  toNat := ZMod.val
  toNat_lt := ZMod.val_lt
  toNat_injective := ZMod.val_injective 5

/-- Boundary constraint `T(1) = 2` for the GF(5) square sequence. -/
noncomputable def gf5BoundaryConstraint : Constraint (ZMod 5) 2 where
  poly := MvPolynomial.X (0 : Fin 2) - MvPolynomial.C 2
  rootIndices := [0]
  quotientDegBound := 0

/-- Transition constraint `T(4X) - T(X)^2 = 0` at `X = 1` for the GF(5) square sequence. -/
noncomputable def gf5TransitionConstraint : Constraint (ZMod 5) 2 where
  poly := MvPolynomial.X (1 : Fin 2) - (MvPolynomial.X (0 : Fin 2)) ^ 2
  rootIndices := [0]
  quotientDegBound := 1

/-- Algebraic STARK specification for the GF(5) square sequence `[2, 4]`
(`Examples/Square_Sequence.thy`, Section 9). -/
noncomputable def gf5SquareSpec : StarkSpec (ZMod 5) gf5Domain 2 where
  constraints := [gf5BoundaryConstraint, gf5TransitionConstraint]
  maxDegree := 1
  compDegLog := 1
  hMaxDegLt := by decide
  hCompLogLe := le_rfl
  hQuotBound := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> decide
  hRootsNodup := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp [gf5BoundaryConstraint, gf5TransitionConstraint]
  hRootsLt := by
    intro c hc j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · simp only [gf5BoundaryConstraint, List.mem_singleton] at hj
      subst hj; decide
    · simp only [gf5TransitionConstraint, List.mem_singleton] at hj
      subst hj; decide
  hDegSound := by
    intro c hc T hdeg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    have hdeg2 : T.degree < (2 : ℕ) := by simpa [StarkDomain.traceLen_eq, gf5Domain] using hdeg
    rcases hc with rfl | rfl
    · exact natDegree_boundary_constraint_le gf5Domain hdeg2
    · exact natDegree_square_transition_constraint_le gf5Domain hdeg2

/-- Honest interpolating trace polynomial `T(X) = 3 + 4X` over `ZMod 5`, evaluating to
`T(1) = 2` and `T(4) = 4 = 2^2`. -/
noncomputable def gf5HonestTrace : (ZMod 5)[X] :=
  Polynomial.C 3 + Polynomial.C 4 * Polynomial.X

/-- The honest square-sequence trace `T(X) = 3 + 4X` satisfies `honestTraceValid gf5SquareSpec`. -/
theorem gf5_honestTraceValid : honestTraceValid gf5SquareSpec gf5HonestTrace := by
  have hg : gf5Domain.g = 4 := by decide
  refine ⟨?_, ?_⟩
  · have hnat : gf5HonestTrace.natDegree ≤ 1 := by
      unfold gf5HonestTrace
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_mul_le).trans (by simp)
    have hlt : gf5HonestTrace.degree < ((2 : ℕ) : WithBot ℕ) :=
      (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hnat)).trans_lt (by decide)
    simpa [StarkDomain.traceLen_eq, gf5Domain] using hlt
  · intro c hc j hj
    simp only [gf5SquareSpec, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · simp only [gf5BoundaryConstraint, List.mem_singleton] at hj
      subst hj
      rw [eval_constraintPoly]
      simp only [gf5BoundaryConstraint, gf5HonestTrace, map_sub, MvPolynomial.eval_X,
        MvPolynomial.eval_C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Fin.val_zero, pow_zero, mul_one]
      decide
    · simp only [gf5TransitionConstraint, List.mem_singleton] at hj
      subst hj
      rw [eval_constraintPoly]
      simp only [gf5TransitionConstraint, gf5HonestTrace, map_sub, map_pow, MvPolynomial.eval_X,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one, hg]
      decide

/-- **Concrete Completeness Theorem for GF(5) Square Sequence** (`Examples/Square_Sequence.thy`,
Section 9): for any query count `numQueries`, the honest prover has rejection probability `≤ 0`. -/
theorem gf5_completeness (numQueries : ℕ) :
    wpError (starkExec gf5Domain gf5SquareSpec gf5Sampler numQueries gf5HonestTrace)
      initChannelState ≤ 0 :=
  completeness gf5Domain gf5SquareSpec gf5Sampler numQueries gf5_honestTraceValid

/-- Exact acceptance probability `1` for the GF(5) square-sequence instance. -/
theorem gf5_completeness_accept_prob_one (numQueries : ℕ) :
    wpSuccess (starkExec gf5Domain gf5SquareSpec gf5Sampler numQueries gf5HonestTrace)
      (fun _ _ ↦ True) initChannelState = 1 :=
  completeness_accept_prob_one gf5Domain gf5SquareSpec gf5Sampler numQueries gf5_honestTraceValid

/-! ### Example 2: GF(17) Unsatisfiable Soundness Witness -/

/-- GF(17) STARK domain with rate `1/4` (`traceLen = 2`, `evalLen = 8`, `scaleFactor = 4`),
primitive generator `ω = 3` (`primOrder = 16`), evaluation generator `h = 9`, trace generator
`g = 16 = -1`, and quadratic non-residue coset shift `shift = 3`. -/
def gf17Domain : StarkDomain (ZMod 17) where
  h2 := by decide
  primOrder := 16
  hPrimOrderPos := by decide
  ω := 3
  hω := isPrimitiveRoot_of_mod_check (by decide) (by decide) (by decide)
  logTraceLen := 1
  logEvalLen := 3
  hLogTracePos := le_rfl
  hLogLe := by decide
  hEvalDiv := by decide
  shift := 3
  hShiftNe := by decide
  hCosetDisjoint := by decide

/-- Canonical `ZMod.val` query sampler over `ZMod 17`. -/
def gf17Sampler : QuerySampler (ZMod 17) where
  toNat := ZMod.val
  toNat_lt := ZMod.val_lt
  toNat_injective := ZMod.val_injective 17

/-- Boundary constraint `T(1) = 2` over `ZMod 17`. -/
noncomputable def gf17BoundaryStart : Constraint (ZMod 17) 2 where
  poly := MvPolynomial.X (0 : Fin 2) - MvPolynomial.C 2
  rootIndices := [0]
  quotientDegBound := 0

/-- Conflicting terminal boundary constraint `T(16) = 5` over `ZMod 17`. -/
noncomputable def gf17BoundaryEnd : Constraint (ZMod 17) 2 where
  poly := MvPolynomial.X (0 : Fin 2) - MvPolynomial.C 5
  rootIndices := [1]
  quotientDegBound := 0

/-- Square transition constraint `T(16 X) - T(X)^2 = 0` at `X = 1` over `ZMod 17`. -/
noncomputable def gf17Transition : Constraint (ZMod 17) 2 where
  poly := MvPolynomial.X (1 : Fin 2) - (MvPolynomial.X (0 : Fin 2)) ^ 2
  rootIndices := [0]
  quotientDegBound := 1

/-- Unsatisfiable STARK specification over `ZMod 17` requiring `T(1) = 2`, `T(16) = 5`, and
`T(16) = T(1)^2 = 4`. -/
noncomputable def gf17UnsatSpec : StarkSpec (ZMod 17) gf17Domain 2 where
  constraints := [gf17BoundaryStart, gf17BoundaryEnd, gf17Transition]
  maxDegree := 1
  compDegLog := 1
  hMaxDegLt := by decide
  hCompLogLe := by decide
  hQuotBound := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> decide
  hRootsNodup := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> simp [gf17BoundaryStart, gf17BoundaryEnd, gf17Transition]
  hRootsLt := by
    intro c hc j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · simp only [gf17BoundaryStart, List.mem_singleton] at hj; subst hj; decide
    · simp only [gf17BoundaryEnd, List.mem_singleton] at hj; subst hj; decide
    · simp only [gf17Transition, List.mem_singleton] at hj; subst hj; decide
  hDegSound := by
    intro c hc T hdeg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    have hdeg2 : T.degree < (2 : ℕ) := by simpa [StarkDomain.traceLen_eq, gf17Domain] using hdeg
    rcases hc with rfl | rfl | rfl
    · exact natDegree_boundary_constraint_le gf17Domain (rs := [0]) hdeg2
    · exact natDegree_boundary_constraint_le gf17Domain (c := 5) (rs := [1]) hdeg2
    · exact natDegree_square_transition_constraint_le gf17Domain hdeg2

/-- Unique-decoding soundness parameters `(eT = 1, eC = 1)` for `gf17UnsatSpec`
(`2 * 1 + 2 = 4 ≤ 8`). -/
def gf17SoundnessParams : SoundnessParams (ZMod 17) gf17Domain gf17UnsatSpec where
  eT := 1
  eC := 1
  hUniqueT := by decide
  hUniqueC := by decide

/-- No valid trace satisfies `gf17UnsatSpec` (since `2^2 = 4 ≠ 5` in `ZMod 17`). -/
theorem gf17_not_existsValidTrace : ¬ existsValidTrace gf17UnsatSpec := by
  rintro ⟨T, -, hc⟩
  have h0 := hc gf17BoundaryStart (by simp [gf17UnsatSpec]) 0 (by simp [gf17BoundaryStart])
  have h1 := hc gf17BoundaryEnd (by simp [gf17UnsatSpec]) 1 (by simp [gf17BoundaryEnd])
  have h2 := hc gf17Transition (by simp [gf17UnsatSpec]) 0 (by simp [gf17Transition])
  rw [eval_constraintPoly] at h0 h1 h2
  simp only [gf17BoundaryStart, gf17BoundaryEnd, gf17Transition, map_sub, map_pow,
    MvPolynomial.eval_X, MvPolynomial.eval_C, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    one_mul, mul_one, sub_eq_zero] at h0 h1 h2
  rw [h0, h1] at h2
  exact absurd h2 (by decide)

/-- Non-trivial adaptive random-oracle adversary over `ZMod 17` making `2` field-oracle queries and
`1` query-batch oracle query before emitting transcript messages. -/
def gf17SampleAdversary : OracleAdversary (ZMod 17) 2 Unit :=
  .queryField (.leaf 2) fun r ↦
    .sendMsg r <|
      .queryField (.absorb 0 r) fun st ↦
        .queryBatch st fun qs ↦
          .sendMsg (qs 0) (.pure ())

/-- Unconditional discharge of `stagedBudgetWellformed` and `stagedAdversaryControlled` for
`gf17SampleAdversary`. -/
theorem gf17_adversary_controlled :
    stagedBudgetWellformed gf17SampleAdversary.budgets ∧
      stagedAdversaryControlled gf17SampleAdversary.budgets gf17SampleAdversary.eval :=
  stagedAdversaryControlled_of_oracleAdversary gf17SampleAdversary

/-- **Concrete Unconditional Joint-Hypothesis Soundness Instantiation**: directly instantiates
`stark_soundness` and `stark_soundness_rom` on the non-degenerate GF(17) unsatisfiable instance and
adaptive ROM adversary `gf17SampleAdversary`. -/
theorem gf17_soundness_bound :
    checkedStagedAdversaryAcceptanceProbability gf17Domain gf17UnsatSpec gf17Sampler 2
        gf17SampleAdversary.eval ≤
      concreteRestrictedTraceStarkSoundnessBoundFor gf17Domain gf17UnsatSpec 2
        gf17SoundnessParams gf17SampleAdversary.budgets :=
  stark_soundness_rom gf17Domain gf17UnsatSpec gf17Sampler 2 gf17SoundnessParams
    gf17SampleAdversary gf17_not_existsValidTrace

end Papers.arxiv_2608_01965
