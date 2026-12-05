module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Carlos A. Cadavid, Paulina Hoyos, Jay Jorgenson, Lejla Smajlović, and J. D. Vélez,
"Diffusion Computation versus Quantum Computation: A Comparative Model for Order Finding and
Factoring", arXiv:2601.02518 (v1), https://arxiv.org/abs/2601.02518. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.MarkovChain.GroupWalkMixing
public import Mathlib.Data.ZMod.Units

/-!
# Core Definitions for Diffusion Order Finding and Factoring

Shared paper-level definitions for `arXiv:2601.02518v1`: the dyadic exponent bound
`M = ⌊log₂ N⌋ + 1`, signed dyadic step words, word endpoints and loop differences, running gcd,
and the half-lazy dyadic Cayley walk on `Subgroup.zpowers b ⊆ (ZMod N)ˣ` expressed via
`ProbabilityTheory.groupWalkMatrix` and `Matrix.lazyChain`.

## Main declarations

- `Papers.arxiv_2601_02518.dyadicBound`: `Nat.log 2 N + 1`.
- `Papers.arxiv_2601_02518.DyadicStep`, `Papers.arxiv_2601_02518.wordExponent`,
  `Papers.arxiv_2601_02518.wordEndpoint`, `Papers.arxiv_2601_02518.IsWordCollision`,
  `Papers.arxiv_2601_02518.loopDiff`,
  `Papers.arxiv_2601_02518.IsNontrivialWordCollision`.
- `Papers.arxiv_2601_02518.runningGcd`: prefix gcd accumulator for collision exponents.
- `Papers.arxiv_2601_02518.dyadicStep`, `Papers.arxiv_2601_02518.dyadicStepDist`,
  `Papers.arxiv_2601_02518.dyadicWalkMatrix`, `Papers.arxiv_2601_02518.dyadicHalfLazyMatrix`,
  `Papers.arxiv_2601_02518.dyadicTransitionProb`,
  `Papers.arxiv_2601_02518.dyadicHeatKernel`.

## Source correspondence

Corresponds to Definitions in Sections 3, 4, 6, and 8 of
`main_Jan1_PH_final.tex` (`arXiv:2601.02518v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_02518

open scoped BigOperators Matrix
open ProbabilityTheory

/-! ### Dyadic bound and running gcd -/

/-- The dyadic exponent bound $M = \lfloor \log_2 N \rfloor + 1$ defined via `Nat.log 2 N + 1`. -/
@[expose] def dyadicBound (N : ℕ) : ℕ :=
  Nat.log 2 N + 1

/-- Unfolding lemma for `dyadicBound`. -/
lemma dyadicBound_def (N : ℕ) : dyadicBound N = Nat.log 2 N + 1 :=
  rfl

/-- Evaluation of `dyadicBound` at `0`. -/
@[simp] lemma dyadicBound_zero : dyadicBound 0 = 1 :=
  rfl

/-- Evaluation of `dyadicBound` at `1`. -/
@[simp] lemma dyadicBound_one : dyadicBound 1 = 1 :=
  rfl

/-- `dyadicBound N` is always positive. -/
lemma dyadicBound_pos (N : ℕ) : 0 < dyadicBound N :=
  Nat.succ_pos _

/-- For every natural number $N$, $N < 2^{\mathrm{dyadicBound}(N)}$. -/
lemma lt_two_pow_dyadicBound (N : ℕ) : N < 2 ^ dyadicBound N :=
  Nat.lt_pow_succ_log_self (by decide : 1 < 2) N

/-- Running greatest common divisor after taking the first `k` collision exponents. -/
@[expose] def runningGcd (L : List ℕ) (k : ℕ) : ℕ :=
  (L.take k).foldl Nat.gcd 0

/-- Unfolding lemma for `runningGcd`. -/
lemma runningGcd_def (L : List ℕ) (k : ℕ) : runningGcd L k = (L.take k).foldl Nat.gcd 0 :=
  rfl

/-- At `k = 0`, `runningGcd L 0 = 0`. -/
@[simp] lemma runningGcd_zero (L : List ℕ) : runningGcd L 0 = 0 :=
  rfl

/-- Factoring success probability lower bound `p(m) = 1 - (m + 1) / 2^m` for an odd composite
modulus with `m` distinct odd prime factors. -/
noncomputable def successProb (m : ℕ) : ℝ :=
  1 - (m + 1 : ℝ) / (2 : ℝ) ^ m

/-- Unfolding lemma for `successProb`. -/
lemma successProb_def (m : ℕ) : successProb m = 1 - (m + 1 : ℝ) / (2 : ℝ) ^ m := by
  unfold successProb; rfl

/-- Evaluation of `successProb` at `m = 0`. -/
@[simp] lemma successProb_zero : successProb 0 = 0 := by
  simp [successProb_def]

/-- Evaluation of `successProb` at `m = 1`. -/
@[simp] lemma successProb_one : successProb 1 = 0 := by
  norm_num [successProb_def]

/-- Evaluation of `successProb` at `m = 2`. -/
@[simp] lemma successProb_two : successProb 2 = 1 / 4 := by
  norm_num [successProb_def]

/-! ### Signed dyadic step words and loop relations -/

/-- A signed dyadic step `(ε, t)` with `ε ∈ {+1, -1}` encoded as `sign : Bool` (`true` for `+1`,
`false` for `-1`) and dyadic exponent `t ∈ {0, ..., M}`. -/
@[ext]
structure DyadicStep (M : ℕ) where
  /-- Sign of the dyadic step (`true` for `+1`, `false` for `-1`). -/
  sign : Bool
  /-- Dyadic exponent `t ∈ {0, ..., M}`. -/
  exp : Fin (M + 1)
  deriving DecidableEq

/-- The signed integer contribution `ε · 2^t` of a dyadic step `s`. -/
def DyadicStep.toInt {M : ℕ} (s : DyadicStep M) : ℤ :=
  (if s.sign then 1 else -1) * (2 : ℤ) ^ s.exp.val

/-- Unfolding lemma for `DyadicStep.toInt`. -/
lemma DyadicStep.toInt_def {M : ℕ} (s : DyadicStep M) :
    s.toInt = (if s.sign then 1 else -1) * (2 : ℤ) ^ s.exp.val := by
  unfold DyadicStep.toInt; rfl

/-- Positive dyadic step contribution `+2^t`. -/
@[simp] lemma DyadicStep.toInt_true {M : ℕ} (t : Fin (M + 1)) :
    (DyadicStep.mk true t).toInt = (2 : ℤ) ^ t.val := by
  simp [DyadicStep.toInt]

/-- Negative dyadic step contribution `-2^t`. -/
@[simp] lemma DyadicStep.toInt_false {M : ℕ} (t : Fin (M + 1)) :
    (DyadicStep.mk false t).toInt = -((2 : ℤ) ^ t.val) := by
  simp [DyadicStep.toInt]

/-- The integer exponent `E(w) = ∑ ε_i 2^{t_i}` of a dyadic word `w`. -/
def wordExponent {M : ℕ} (w : List (DyadicStep M)) : ℤ :=
  (w.map DyadicStep.toInt).sum

/-- Unfolding lemma for `wordExponent`. -/
lemma wordExponent_def {M : ℕ} (w : List (DyadicStep M)) :
    wordExponent w = (w.map DyadicStep.toInt).sum := by
  unfold wordExponent; rfl

/-- Exponent of the empty dyadic word. -/
@[simp] lemma wordExponent_nil {M : ℕ} :
    wordExponent ([] : List (DyadicStep M)) = 0 := by
  simp [wordExponent]

/-- Exponent of a cons dyadic word. -/
@[simp] lemma wordExponent_cons {M : ℕ} (s : DyadicStep M) (w : List (DyadicStep M)) :
    wordExponent (s :: w) = s.toInt + wordExponent w := by
  simp [wordExponent]

/-- Exponent of concatenated dyadic words. -/
@[simp] lemma wordExponent_append {M : ℕ} (w₁ w₂ : List (DyadicStep M)) :
    wordExponent (w₁ ++ w₂) = wordExponent w₁ + wordExponent w₂ := by
  simp [wordExponent]

/-- The group endpoint `x(w) = b^{E(w)}` reached by following the dyadic word `w` from the identity
in a group `G` with base element `b`. -/
def wordEndpoint {M : ℕ} {G : Type*} [Group G] (b : G) (w : List (DyadicStep M)) : G :=
  b ^ wordExponent w

/-- Unfolding lemma for `wordEndpoint`. -/
lemma wordEndpoint_def {M : ℕ} {G : Type*} [Group G] (b : G) (w : List (DyadicStep M)) :
    wordEndpoint b w = b ^ wordExponent w := by
  unfold wordEndpoint; rfl

/-- Endpoint of the empty dyadic word. -/
@[simp] lemma wordEndpoint_nil {M : ℕ} {G : Type*} [Group G] (b : G) :
    wordEndpoint b ([] : List (DyadicStep M)) = 1 := by
  simp [wordEndpoint]

/-- Endpoint of concatenated dyadic words. -/
@[simp] lemma wordEndpoint_append {M : ℕ} {G : Type*} [Group G] (b : G)
    (w₁ w₂ : List (DyadicStep M)) :
    wordEndpoint b (w₁ ++ w₂) = wordEndpoint b w₁ * wordEndpoint b w₂ := by
  simp [wordEndpoint, zpow_add]

/-- Two dyadic words `w, w'` form a word collision for `b` if they land at the same group element
`b^{E(w)} = b^{E(w')}`. -/
def IsWordCollision {M : ℕ} {G : Type*} [Group G] (b : G) (w w' : List (DyadicStep M)) : Prop :=
  wordEndpoint b w = wordEndpoint b w'

/-- Characterization of `IsWordCollision`. -/
@[simp] lemma isWordCollision_iff {M : ℕ} {G : Type*} [Group G] (b : G)
    (w w' : List (DyadicStep M)) :
    IsWordCollision b w w' ↔ wordEndpoint b w = wordEndpoint b w' := by
  unfold IsWordCollision; rfl

/-- The loop difference `D(w, w') = E(w) - E(w')` associated to a pair of dyadic words. -/
def loopDiff {M : ℕ} (w w' : List (DyadicStep M)) : ℤ :=
  wordExponent w - wordExponent w'

/-- Unfolding lemma for `loopDiff`. -/
lemma loopDiff_def {M : ℕ} (w w' : List (DyadicStep M)) :
    loopDiff w w' = wordExponent w - wordExponent w' := by
  unfold loopDiff; rfl

/-- Self loop difference vanishes. -/
@[simp] lemma loopDiff_self {M : ℕ} (w : List (DyadicStep M)) : loopDiff w w = 0 := by
  simp [loopDiff_def]

/-- A word collision `(w, w')` is nontrivial if its loop difference `E(w) - E(w')` is nonzero. -/
def IsNontrivialWordCollision {M : ℕ} {G : Type*} [Group G] (b : G)
    (w w' : List (DyadicStep M)) : Prop :=
  IsWordCollision b w w' ∧ loopDiff w w' ≠ 0

/-- Characterization of `IsNontrivialWordCollision`. -/
@[simp] lemma isNontrivialWordCollision_iff {M : ℕ} {G : Type*} [Group G] (b : G)
    (w w' : List (DyadicStep M)) :
    IsNontrivialWordCollision b w w' ↔ IsWordCollision b w w' ∧ loopDiff w w' ≠ 0 := by
  unfold IsNontrivialWordCollision; rfl

/-! ### Dyadic Cayley walk on `Subgroup.zpowers b` -/

/-- The dyadic step generator `b ^ (2 ^ t)` viewed as an element of `Subgroup.zpowers b`. -/
def dyadicStep {N : ℕ} (b : (ZMod N)ˣ) (t : ℕ) : Subgroup.zpowers b :=
  ⟨b ^ (2 ^ t), Subgroup.npow_mem_zpowers b (2 ^ t)⟩

/-- Unfolding lemma for `dyadicStep`. -/
lemma dyadicStep_def {N : ℕ} (b : (ZMod N)ˣ) (t : ℕ) :
    dyadicStep b t = ⟨b ^ (2 ^ t), Subgroup.npow_mem_zpowers b (2 ^ t)⟩ := by
  unfold dyadicStep; rfl

/-- Underlying unit of `dyadicStep b t`. -/
@[simp] lemma coe_dyadicStep {N : ℕ} (b : (ZMod N)ˣ) (t : ℕ) :
    ((dyadicStep b t : Subgroup.zpowers b) : (ZMod N)ˣ) = b ^ (2 ^ t) := by
  simp [dyadicStep_def]

/-- Underlying unit of `(dyadicStep b t)⁻¹`. -/
lemma coe_inv_dyadicStep {N : ℕ} (b : (ZMod N)ˣ) (t : ℕ) :
    (((dyadicStep b t)⁻¹ : Subgroup.zpowers b) : (ZMod N)ˣ) = (b ^ (2 ^ t))⁻¹ := by
  simp [dyadicStep_def]

/-- Step probability distribution on `Subgroup.zpowers b` assigning uniform multiset weight
`1 / (2 * (Nat.log 2 N + 2))` to each signed dyadic move `b ^ (± 2 ^ t)` for `0 ≤ t ≤ M`. -/
noncomputable def dyadicStepDist (N : ℕ) (b : (ZMod N)ˣ) (s : Subgroup.zpowers b) : ℝ :=
  (1 / (2 * (Nat.log 2 N + 2 : ℝ))) *
    ∑ t ∈ Finset.range (Nat.log 2 N + 2),
      ((if s = dyadicStep b t then (1 : ℝ) else 0) +
        (if s = (dyadicStep b t)⁻¹ then (1 : ℝ) else 0))

/-- Unfolding lemma for `dyadicStepDist`. -/
lemma dyadicStepDist_def (N : ℕ) (b : (ZMod N)ˣ) :
    dyadicStepDist N b = fun s ↦
      (1 / (2 * (Nat.log 2 N + 2 : ℝ))) *
        ∑ t ∈ Finset.range (Nat.log 2 N + 2),
          ((if s = dyadicStep b t then (1 : ℝ) else 0) +
            (if s = (dyadicStep b t)⁻¹ then (1 : ℝ) else 0)) := by
  unfold dyadicStepDist; rfl

/-- Pointwise evaluation of `dyadicStepDist`. -/
lemma dyadicStepDist_apply (N : ℕ) (b : (ZMod N)ˣ) (s : Subgroup.zpowers b) :
    dyadicStepDist N b s =
      (1 / (2 * (Nat.log 2 N + 2 : ℝ))) *
        ∑ t ∈ Finset.range (Nat.log 2 N + 2),
          ((if s = dyadicStep b t then (1 : ℝ) else 0) +
            (if s = (dyadicStep b t)⁻¹ then (1 : ℝ) else 0)) := by
  unfold dyadicStepDist; rfl

/-- Simple random-walk matrix on the dyadic Cayley graph of `Subgroup.zpowers b ⊆ (ZMod N)ˣ`
with generating multiset `{b ^ (± 2 ^ t) : 0 ≤ t ≤ Nat.log 2 N + 1}`, realized via
`ProbabilityTheory.groupWalkMatrix`. -/
noncomputable def dyadicWalkMatrix (N : ℕ) (b : (ZMod N)ˣ) :
    Matrix (Subgroup.zpowers b) (Subgroup.zpowers b) ℝ :=
  groupWalkMatrix (dyadicStepDist N b)

/-- Unfolding lemma linking `dyadicWalkMatrix` to `ProbabilityTheory.groupWalkMatrix`. -/
lemma dyadicWalkMatrix_def (N : ℕ) (b : (ZMod N)ˣ) :
    dyadicWalkMatrix N b = groupWalkMatrix (dyadicStepDist N b) := by
  unfold dyadicWalkMatrix; rfl

/-- Entrywise evaluation of `dyadicWalkMatrix N b`. -/
@[simp] lemma dyadicWalkMatrix_apply (N : ℕ) (b : (ZMod N)ˣ) (x y : Subgroup.zpowers b) :
    dyadicWalkMatrix N b x y =
      (1 / (2 * (Nat.log 2 N + 2 : ℝ))) *
        ∑ t ∈ Finset.range (Nat.log 2 N + 2),
          ((if y = x * dyadicStep b t then (1 : ℝ) else 0) +
            (if y = x * (dyadicStep b t)⁻¹ then (1 : ℝ) else 0)) := by
  rw [dyadicWalkMatrix_def, groupWalkMatrix_apply, dyadicStepDist_apply]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have h1 : y * x⁻¹ = dyadicStep b t ↔ y = x * dyadicStep b t := by
    rw [mul_inv_eq_iff_eq_mul, mul_comm (dyadicStep b t) x]
  have h2 : y * x⁻¹ = (dyadicStep b t)⁻¹ ↔ y = x * (dyadicStep b t)⁻¹ := by
    rw [mul_inv_eq_iff_eq_mul, mul_comm (dyadicStep b t)⁻¹ x]
  simp [h1, h2]

/-- Half-lazy walk matrix `W = (1 / 2) • (1 + dyadicWalkMatrix N b)` on `Subgroup.zpowers b`,
defined via `Matrix.lazyChain`. -/
noncomputable def dyadicHalfLazyMatrix (N : ℕ) (b : (ZMod N)ˣ) :
    Matrix (Subgroup.zpowers b) (Subgroup.zpowers b) ℝ :=
  (dyadicWalkMatrix N b).lazyChain

/-- Bridge linking `dyadicHalfLazyMatrix` to `Matrix.lazyChain`. -/
lemma dyadicHalfLazyMatrix_eq_lazyChain (N : ℕ) (b : (ZMod N)ˣ) :
    dyadicHalfLazyMatrix N b = (dyadicWalkMatrix N b).lazyChain := by
  unfold dyadicHalfLazyMatrix; rfl

/-- Unfolding lemma for `dyadicHalfLazyMatrix`. -/
lemma dyadicHalfLazyMatrix_def (N : ℕ) (b : (ZMod N)ˣ) :
    dyadicHalfLazyMatrix N b = (1 / 2 : ℝ) • (1 + dyadicWalkMatrix N b) := by
  rw [dyadicHalfLazyMatrix_eq_lazyChain, Matrix.lazyChain_def]

/-- Transition probability `w_t(x, y)` that the half-lazy dyadic walk started at `y` is at `x`
after `t` steps. -/
noncomputable def dyadicTransitionProb (N : ℕ) [NeZero N] (b : (ZMod N)ˣ)
    (y x : Subgroup.zpowers b) (t : ℕ) : ℝ :=
  ((dyadicHalfLazyMatrix N b ^ t) *ᵥ Pi.single y 1) x

/-- Unfolding lemma for `dyadicTransitionProb`. -/
lemma dyadicTransitionProb_def (N : ℕ) [NeZero N] (b : (ZMod N)ˣ)
    (y x : Subgroup.zpowers b) (t : ℕ) :
    dyadicTransitionProb N b y x t = ((dyadicHalfLazyMatrix N b ^ t) *ᵥ Pi.single y 1) x := by
  unfold dyadicTransitionProb; rfl

/-- Discrete-time heat kernel `p_n = W ^ n δ_1` of the half-lazy dyadic walk started at the
identity element `1 ∈ Subgroup.zpowers b`. -/
noncomputable def dyadicHeatKernel (N : ℕ) [NeZero N] (b : (ZMod N)ˣ) (n : ℕ) :
    Subgroup.zpowers b → ℝ :=
  (dyadicHalfLazyMatrix N b ^ n) *ᵥ Pi.single 1 1

/-- Unfolding lemma for `dyadicHeatKernel`. -/
lemma dyadicHeatKernel_def (N : ℕ) [NeZero N] (b : (ZMod N)ˣ) (n : ℕ) :
    dyadicHeatKernel N b n = (dyadicHalfLazyMatrix N b ^ n) *ᵥ Pi.single 1 1 := by
  unfold dyadicHeatKernel; rfl

/-- Transition probability from the identity equals `dyadicHeatKernel`. -/
@[simp] lemma dyadicTransitionProb_one_eq_dyadicHeatKernel (N : ℕ) [NeZero N] (b : (ZMod N)ˣ)
    (x : Subgroup.zpowers b) (t : ℕ) :
    dyadicTransitionProb N b 1 x t = dyadicHeatKernel N b t x := by
  rw [dyadicTransitionProb_def, dyadicHeatKernel_def]

end Papers.arxiv_2601_02518
