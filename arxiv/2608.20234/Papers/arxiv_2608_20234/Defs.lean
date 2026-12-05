module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude Gravel, "Algorithms, Complexity, and
   Entropy of the Bernard-Letac Fair-Sampling Construction", arXiv:2608.20234 (v2),
   https://arxiv.org/abs/2608.20234. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Entropy
public import PaperLib.Statistics.Sequential.WaldIdentity
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.Padics.PadicVal.Defs
public import Mathlib.Probability.ProductMeasure

import Mathlib.Data.Finsupp.BigOperators

/-!
# Core Definitions for the Bernard–Letac Fair-Sampling Construction

Core notation, canonical carriers, and basic API lemmas for
`arXiv:2608.20234v2` (*Algorithms, Complexity, and Entropy of the Bernard--Letac Fair-Sampling
Construction* by Claude Gravel).

## Main declarations

- `monWeight`, `multinomialCoeff`, `unitVec`: operations on the free abelian monoid `I →₀ ℕ`.
- `baseDigit`, `natDigitSum`, `natPadicOrder`, `natDigitDeg`, `monOrder`, `monDeg`,
  `kummerCarry`: base-`p` digit expansions, `p`-adic orders, highest nonzero digit degrees,
  and Kummer carries.
- `Hm`, `ContSet`: Bernard–Letac stopping set `H_m = {x | m ∣ c(x)}` and continuation set.
- `IsNonDegenerate`, `pmfMonomial`, `pmfMonomialReal`, `sourceMeasure`, `walkState`,
  `drawFiltration`, `hittingTime`, `IsFairStoppingTime`, `wordCounts`, `IsAvoidingPath`,
  `avoidingCount`: product probability space, random walk, stopping times, and avoiding paths.
- `powerSum`, `renyiOrderSum`, `shannonEntropy`, `renyiEntropy`: Rényi and Shannon entropy
  carriers bridged to `InformationTheory.pmfShannonEntropy` and `InformationTheory.pmfRenyiEntropy`.

## Source correspondence

Read against `manuscript_arxiv_v2.tex` (`arXiv:2608.20234v2`):

- Section 1 (`\label{sec:intro}`, Notation and background, L200–259): all declarations above.
- Section 3 (`\label{sec:complexity}`, Definition at L679–685): `shannonEntropy`, `renyiEntropy`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2608_20234

/-! ### Free abelian monoid and multinomial coefficients -/

section Monoid

variable {I : Type*}

/-- Total weight `|x| = ∑ i, x i` of an element `x : I →₀ ℕ` in the free abelian monoid on `I`. -/
def monWeight (x : I →₀ ℕ) : ℕ := x.sum fun _ n ↦ n

/-- Definitional unfolding of `monWeight`. -/
lemma monWeight_def (x : I →₀ ℕ) : monWeight x = x.sum fun _ n ↦ n := by rfl

/-- The weight of `0` is `0`. -/
@[simp, grind =] lemma monWeight_zero : monWeight (0 : I →₀ ℕ) = 0 := by
  simp [monWeight_def]

/-- The weight is additive on `I →₀ ℕ`. -/
@[simp, grind =] lemma monWeight_add (x y : I →₀ ℕ) :
    monWeight (x + y) = monWeight x + monWeight y := by
  classical
  simp [monWeight_def, Finsupp.sum_add_index]

/-- The weight of `Finsupp.single i n` is `n`. -/
@[simp, grind =] lemma monWeight_single (i : I) (n : ℕ) :
    monWeight (Finsupp.single i n) = n := by
  simp [monWeight_def]

/-- The weight of `n • x` is `n * monWeight x`. -/
@[simp, grind =] lemma monWeight_nsmul (n : ℕ) (x : I →₀ ℕ) :
    monWeight (n • x) = n * monWeight x := by
  induction n with
  | zero => simp
  | succ k ih => rw [succ_nsmul, monWeight_add, ih, Nat.succ_mul]

/-- `monWeight x = 0` iff `x = 0`. -/
@[simp, grind =] lemma monWeight_eq_zero_iff (x : I →₀ ℕ) : monWeight x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    ext i
    rw [monWeight_def, Finsupp.sum] at hx
    have hi : x i = 0 := by
      by_cases hmem : i ∈ x.support
      · exact Finset.sum_eq_zero_iff.mp hx i hmem
      · exact Finsupp.notMem_support_iff.mp hmem
    simpa using hi
  · rintro rfl; simp

/-- Monotonicity of `monWeight` under componentwise `≤`. -/
lemma monWeight_le_of_le {x y : I →₀ ℕ} (h : x ≤ y) : monWeight x ≤ monWeight y := by
  classical
  have hsub : x + (y - x) = y := add_tsub_cancel_of_le h
  rw [← hsub, monWeight_add]
  exact Nat.le_add_right _ _

/-- Strict monotonicity of `monWeight` under componentwise `<`. -/
lemma monWeight_lt_of_lt {x y : I →₀ ℕ} (h : x < y) : monWeight x < monWeight y := by
  classical
  have hsub : x + (y - x) = y := add_tsub_cancel_of_le h.le
  have hne : y - x ≠ 0 := by
    intro hz
    have : y ≤ x := tsub_eq_zero_iff_le.mp hz
    exact h.not_ge this
  have hpos : 0 < monWeight (y - x) := Nat.pos_of_ne_zero ((monWeight_eq_zero_iff _).not.mpr hne)
  rw [← hsub, monWeight_add]
  exact Nat.lt_add_of_pos_right hpos

/-- The `i`-th standard unit vector `ε^i = Finsupp.single i 1` in `I →₀ ℕ`. -/
noncomputable def unitVec (i : I) : I →₀ ℕ := Finsupp.single i 1

/-- Definitional unfolding of `unitVec`. -/
lemma unitVec_def (i : I) : unitVec i = Finsupp.single i 1 := by rfl

/-- Evaluation of `unitVec i` at `j`. -/
@[simp, grind =] lemma unitVec_apply [DecidableEq I] (i j : I) :
    unitVec i j = if i = j then 1 else 0 :=
  Finsupp.single_apply

/-- The weight of `unitVec i` is `1`. -/
@[simp, grind =] lemma monWeight_unitVec (i : I) : monWeight (unitVec i) = 1 := by
  simp [unitVec_def]

/-- `unitVec i` is nonzero. -/
@[simp] lemma unitVec_ne_zero (i : I) : unitVec i ≠ 0 := by
  rw [unitVec_def]
  exact Finsupp.single_ne_zero.mpr Nat.one_ne_zero

/-- `unitVec` is injective. -/
lemma unitVec_injective : Function.Injective (unitVec : I → I →₀ ℕ) :=
  fun i j h ↦ by
    classical
    have hij := congrArg (fun f : I →₀ ℕ ↦ f i) h
    simp only [unitVec_apply, ↓reduceIte] at hij
    by_contra hne
    simp [Ne.symm hne] at hij

/-- The multinomial coefficient `c(x) = |x|! / ∏ i, x_i!` of `x : I →₀ ℕ`. -/
def multinomialCoeff (x : I →₀ ℕ) : ℕ := x.multinomial

/-- Definitional unfolding of `multinomialCoeff`. -/
lemma multinomialCoeff_def (x : I →₀ ℕ) : multinomialCoeff x = x.multinomial := by rfl

/-- `multinomialCoeff 0 = 1`. -/
@[simp, grind =] lemma multinomialCoeff_zero : multinomialCoeff (0 : I →₀ ℕ) = 1 := by
  simp [multinomialCoeff_def, Finsupp.multinomial_eq]

/-- `multinomialCoeff (unitVec i) = 1`. -/
@[simp, grind =] lemma multinomialCoeff_unitVec (i : I) :
    multinomialCoeff (unitVec i) = 1 := by
  classical
  rw [multinomialCoeff_def, unitVec_def, Finsupp.multinomial_eq_of_support_subset
    (Finsupp.support_single_subset)]
  simp

/-- `multinomialCoeff` is strictly positive for every `x : I →₀ ℕ`. -/
lemma multinomialCoeff_pos (x : I →₀ ℕ) : 0 < multinomialCoeff x := by
  rw [multinomialCoeff_def, Finsupp.multinomial_eq]
  exact Nat.multinomial_pos _ _

/-- Factorial identity `(∏ i ∈ x.support, (x i)!) * c(x) = |x|!`. -/
lemma multinomialCoeff_spec (x : I →₀ ℕ) :
    (∏ i ∈ x.support, Nat.factorial (x i)) * multinomialCoeff x =
      Nat.factorial (monWeight x) := by
  rw [multinomialCoeff_def, Finsupp.multinomial_eq, monWeight_def, Finsupp.sum]
  exact Nat.multinomial_spec x.support x

end Monoid

/-! ### Base-p digits, valuations, degree, and Kummer carries -/

section BasePDigits

variable {I : Type*}

/-- The `α`-th base-`p` digit `h_α(n) = (n / p^α) % p` of `n : ℕ`. -/
def baseDigit (p α n : ℕ) : ℕ := (n / p ^ α) % p

/-- Definitional unfolding of `baseDigit`. -/
lemma baseDigit_def (p α n : ℕ) : baseDigit p α n = (n / p ^ α) % p := by rfl

/-- `baseDigit p α 0 = 0`. -/
@[simp, grind =] lemma baseDigit_zero (p α : ℕ) : baseDigit p α 0 = 0 := by
  simp [baseDigit_def]

/-- For `1 < p`, `baseDigit p α n < p`. -/
lemma baseDigit_lt {p : ℕ} (hp : 1 < p) (α n : ℕ) : baseDigit p α n < p :=
  Nat.mod_lt _ (zero_lt_one.trans hp)

/-- Base-`p` digit sum `‖n‖ = (p.digits n).sum` of `n : ℕ`. -/
def natDigitSum (p n : ℕ) : ℕ := (p.digits n).sum

/-- Definitional unfolding of `natDigitSum`. -/
lemma natDigitSum_def (p n : ℕ) : natDigitSum p n = (p.digits n).sum := by rfl

/-- `natDigitSum p 0 = 0`. -/
@[simp, grind =] lemma natDigitSum_zero (p : ℕ) : natDigitSum p 0 = 0 := by
  simp [natDigitSum_def]

/-- `p`-adic order `v_p(n) ∈ ℕ∞` with `v_p(0) = ⊤`. -/
def natPadicOrder (p n : ℕ) : ℕ∞ := if n = 0 then ⊤ else (padicValNat p n : ℕ∞)

/-- Definitional unfolding of `natPadicOrder`. -/
lemma natPadicOrder_def (p n : ℕ) :
    natPadicOrder p n = if n = 0 then ⊤ else (padicValNat p n : ℕ∞) := by rfl

/-- `natPadicOrder p 0 = ⊤`. -/
@[simp, grind =] lemma natPadicOrder_zero (p : ℕ) : natPadicOrder p 0 = ⊤ := by
  simp [natPadicOrder_def]

/-- For `n ≠ 0`, `natPadicOrder p n = (padicValNat p n : ℕ∞)`. -/
@[simp, grind =] lemma natPadicOrder_of_ne_zero {p n : ℕ} (hn : n ≠ 0) :
    natPadicOrder p n = (padicValNat p n : ℕ∞) := by
  simp [natPadicOrder_def, hn]

/-- Highest nonzero base-`p` digit position `d(n) ∈ WithBot ℕ` with `d(0) = ⊥`. -/
def natDigitDeg (p n : ℕ) : WithBot ℕ := if n = 0 then ⊥ else (Nat.log p n : WithBot ℕ)

/-- Definitional unfolding of `natDigitDeg`. -/
lemma natDigitDeg_def (p n : ℕ) :
    natDigitDeg p n = if n = 0 then ⊥ else (Nat.log p n : WithBot ℕ) := by rfl

/-- `natDigitDeg p 0 = ⊥`. -/
@[simp, grind =] lemma natDigitDeg_zero (p : ℕ) : natDigitDeg p 0 = ⊥ := by
  simp [natDigitDeg_def]

/-- For `n ≠ 0`, `natDigitDeg p n = (Nat.log p n : WithBot ℕ)`. -/
@[simp, grind =] lemma natDigitDeg_of_ne_zero {p n : ℕ} (hn : n ≠ 0) :
    natDigitDeg p n = (Nat.log p n : WithBot ℕ) := by
  simp [natDigitDeg_def, hn]

/-- Componentwise `p`-adic order `v_p(x) = inf_i v_p(x_i) ∈ ℕ∞` on `I →₀ ℕ`. -/
noncomputable def monOrder (p : ℕ) (x : I →₀ ℕ) : ℕ∞ := ⨅ i : I, natPadicOrder p (x i)

/-- Definitional unfolding of `monOrder`. -/
lemma monOrder_def (p : ℕ) (x : I →₀ ℕ) :
    monOrder p x = ⨅ i : I, natPadicOrder p (x i) := by rfl

/-- `monOrder p 0 = ⊤`. -/
@[simp, grind =] lemma monOrder_zero (p : ℕ) : monOrder p (0 : I →₀ ℕ) = ⊤ := by
  simp [monOrder_def]

/-- Componentwise highest digit position `d(x) = sup_i d(x_i) ∈ WithBot ℕ` on `I →₀ ℕ`. -/
noncomputable def monDeg (p : ℕ) (x : I →₀ ℕ) : WithBot ℕ := ⨆ i : I, natDigitDeg p (x i)

/-- Definitional unfolding of `monDeg`. -/
lemma monDeg_def (p : ℕ) (x : I →₀ ℕ) :
    monDeg p x = ⨆ i : I, natDigitDeg p (x i) := by rfl

/-- `monDeg p 0 = ⊥`. -/
@[simp, grind =] lemma monDeg_zero (p : ℕ) : monDeg p (0 : I →₀ ℕ) = ⊥ := by
  simp [monDeg_def]

/-- Carry into position `α` during base-`p` addition of the coordinates of `x` (so `carryIn 0 = 0`
and `carryIn (α + 1)` is the carry `q_α(x)` out of column `α`). -/
def kummerCarryIn (p : ℕ) (x : I →₀ ℕ) : ℕ → ℕ
  | 0 => 0
  | α + 1 => (kummerCarryIn p x α + ∑ i ∈ x.support, baseDigit p α (x i)) / p

/-- Definitional recurrence of `kummerCarryIn` at `0`. -/
@[simp] lemma kummerCarryIn_zero (p : ℕ) (x : I →₀ ℕ) : kummerCarryIn p x 0 = 0 := by rfl

/-- Definitional recurrence of `kummerCarryIn` at `α + 1`. -/
@[simp] lemma kummerCarryIn_succ (p : ℕ) (x : I →₀ ℕ) (α : ℕ) :
    kummerCarryIn p x (α + 1) =
      (kummerCarryIn p x α + ∑ i ∈ x.support, baseDigit p α (x i)) / p := by rfl

/-- Carry `q_α(x)` out of column `α` into column `α + 1` in base-`p` addition of `x`. -/
def kummerCarry (p : ℕ) (x : I →₀ ℕ) (α : ℕ) : ℕ := kummerCarryIn p x (α + 1)

/-- Definitional unfolding of `kummerCarry`. -/
lemma kummerCarry_def (p : ℕ) (x : I →₀ ℕ) (α : ℕ) :
    kummerCarry p x α = kummerCarryIn p x (α + 1) := by rfl

/-- Definitional recurrence for `kummerCarry` at `α = 0`. -/
@[simp, grind =] lemma kummerCarry_zero (p : ℕ) (x : I →₀ ℕ) :
    kummerCarry p x 0 = (∑ i ∈ x.support, baseDigit p 0 (x i)) / p := by
  simp [kummerCarry_def]

/-- Definitional recurrence for `kummerCarry` at `α + 1`. -/
@[simp, grind =] lemma kummerCarry_succ (p : ℕ) (x : I →₀ ℕ) (α : ℕ) :
    kummerCarry p x (α + 1) =
      (kummerCarry p x α + ∑ i ∈ x.support, baseDigit p (α + 1) (x i)) / p := by rfl

/-- At `x = 0`, all carries vanish. -/
@[simp, grind =] lemma kummerCarry_zero_vec (p α : ℕ) :
    kummerCarry p (0 : I →₀ ℕ) α = 0 := by
  induction α with
  | zero => simp
  | succ k ih => simp [ih]

end BasePDigits

/-! ### Stopping set, random walk, stopping times, and avoiding paths -/

section WalkAndStopping

variable {I : Type*}

/-- The Bernard–Letac stopping set `H_m = {x ∈ 𝔐 | m ∣ c(x)}`. -/
def Hm (I : Type*) (m : ℕ) : Set (I →₀ ℕ) := {x | m ∣ multinomialCoeff x}

/-- Membership characterization for `Hm`. -/
@[simp, grind =] lemma mem_Hm (I : Type*) (m : ℕ) (x : I →₀ ℕ) :
    x ∈ Hm I m ↔ m ∣ multinomialCoeff x := by rfl

/-- Continuation region `𝒞_m = 𝔐 \ H_m`. -/
def ContSet (I : Type*) (m : ℕ) : Set (I →₀ ℕ) := (Hm I m)ᶜ

/-- Membership characterization for `ContSet`. -/
@[simp, grind =] lemma mem_ContSet (I : Type*) (m : ℕ) (x : I →₀ ℕ) :
    x ∈ ContSet I m ↔ ¬ m ∣ multinomialCoeff x := by rfl

/-- Non-degeneracy of a probability distribution `π` on `I`: every atom has mass `< 1`. -/
def IsNonDegenerate (π : PMF I) : Prop := ∀ i : I, π i < 1

/-- Definitional unfolding of `IsNonDegenerate`. -/
lemma isNonDegenerate_def (π : PMF I) : IsNonDegenerate π ↔ ∀ i : I, π i < 1 := by rfl

/-- Monomial `π^x = ∏ i, π_i^{x_i}` valued in `ℝ≥0∞`. -/
noncomputable def pmfMonomial (π : PMF I) (x : I →₀ ℕ) : ℝ≥0∞ :=
  ∏ i ∈ x.support, (π i) ^ (x i)

/-- Definitional unfolding of `pmfMonomial`. -/
lemma pmfMonomial_def (π : PMF I) (x : I →₀ ℕ) :
    pmfMonomial π x = ∏ i ∈ x.support, (π i) ^ (x i) := by rfl

/-- `pmfMonomial π 0 = 1`. -/
@[simp, grind =] lemma pmfMonomial_zero (π : PMF I) : pmfMonomial π 0 = 1 := by
  simp [pmfMonomial_def]

/-- `pmfMonomial π (unitVec i) = π i`. -/
@[simp, grind =] lemma pmfMonomial_unitVec (π : PMF I) (i : I) :
    pmfMonomial π (unitVec i) = π i := by
  classical
  simp [pmfMonomial_def, unitVec_def]

/-- `pmfMonomial π` is multiplicative with respect to addition on `I →₀ ℕ`. -/
@[simp, grind =] lemma pmfMonomial_add (π : PMF I) (x y : I →₀ ℕ) :
    pmfMonomial π (x + y) = pmfMonomial π x * pmfMonomial π y := by
  classical
  have hsub : (x + y).support ⊆ x.support ∪ y.support := Finsupp.support_add
  have hxsub : x.support ⊆ x.support ∪ y.support := Finset.subset_union_left
  have hysub : y.support ⊆ x.support ∪ y.support := Finset.subset_union_right
  have hprod (z : I →₀ ℕ) (hs : z.support ⊆ x.support ∪ y.support) :
      ∏ i ∈ z.support, (π i) ^ (z i) = ∏ i ∈ x.support ∪ y.support, (π i) ^ (z i) :=
    Finset.prod_subset hs fun i _ hi ↦ by
      simp [Finsupp.notMem_support_iff.mp hi]
  rw [pmfMonomial_def, pmfMonomial_def, pmfMonomial_def,
    hprod (x + y) hsub, hprod x hxsub, hprod y hysub, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finsupp.coe_add, Pi.add_apply, pow_add]

/-- Real-valued monomial `π^x = ∏ i, (π i).toReal ^ (x i)`. -/
noncomputable def pmfMonomialReal (π : PMF I) (x : I →₀ ℕ) : ℝ :=
  ∏ i ∈ x.support, (π i).toReal ^ (x i)

/-- Definitional unfolding of `pmfMonomialReal`. -/
lemma pmfMonomialReal_def (π : PMF I) (x : I →₀ ℕ) :
    pmfMonomialReal π x = ∏ i ∈ x.support, (π i).toReal ^ (x i) := by rfl

/-- `pmfMonomialReal π 0 = 1`. -/
@[simp, grind =] lemma pmfMonomialReal_zero (π : PMF I) : pmfMonomialReal π 0 = 1 := by
  simp [pmfMonomialReal_def]

/-- `pmfMonomialReal π (unitVec i) = (π i).toReal`. -/
@[simp, grind =] lemma pmfMonomialReal_unitVec (π : PMF I) (i : I) :
    pmfMonomialReal π (unitVec i) = (π i).toReal := by
  classical
  simp [pmfMonomialReal_def, unitVec_def]

/-- `pmfMonomialReal π x` is nonnegative. -/
lemma pmfMonomialReal_nonneg (π : PMF I) (x : I →₀ ℕ) : 0 ≤ pmfMonomialReal π x := by
  rw [pmfMonomialReal_def]
  exact Finset.prod_nonneg fun i _ ↦ pow_nonneg ENNReal.toReal_nonneg _

/-- `pmfMonomial` equals `ENNReal.ofReal (pmfMonomialReal π x)`. -/
lemma pmfMonomial_eq_ofReal (π : PMF I) (x : I →₀ ℕ) :
    pmfMonomial π x = ENNReal.ofReal (pmfMonomialReal π x) := by
  rw [pmfMonomial_def, pmfMonomialReal_def, ENNReal.ofReal_prod_of_nonneg]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (π.apply_ne_top i)]
  · intro i _
    exact pow_nonneg ENNReal.toReal_nonneg _

/-- `pmfMonomialReal π` is multiplicative with respect to addition on `I →₀ ℕ`. -/
@[simp, grind =] lemma pmfMonomialReal_add (π : PMF I) (x y : I →₀ ℕ) :
    pmfMonomialReal π (x + y) = pmfMonomialReal π x * pmfMonomialReal π y := by
  have h := pmfMonomial_add π x y
  rw [pmfMonomial_eq_ofReal, pmfMonomial_eq_ofReal, pmfMonomial_eq_ofReal,
    ← ENNReal.ofReal_mul (pmfMonomialReal_nonneg π x)] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (pmfMonomialReal_nonneg π (x + y))
    (mul_nonneg (pmfMonomialReal_nonneg π x) (pmfMonomialReal_nonneg π y))).mp h

/-- Infinite i.i.d. product measure `P = ∏_{t=0}^∞ π` on `ℕ → I`. -/
noncomputable def sourceMeasure [MeasurableSpace I] (π : PMF I) : Measure (ℕ → I) :=
  Measure.infinitePiNat (fun _ ↦ π.toMeasure)

/-- Definitional unfolding of `sourceMeasure`. -/
lemma sourceMeasure_def [MeasurableSpace I] (π : PMF I) :
    sourceMeasure π = Measure.infinitePiNat (fun _ ↦ π.toMeasure) := by rfl

/-- `sourceMeasure π` is a probability measure. -/
instance instIsProbabilityMeasureSourceMeasure [MeasurableSpace I] (π : PMF I) :
    IsProbabilityMeasure (sourceMeasure π) := by
  rw [sourceMeasure_def]
  infer_instance

/-- Cumulative symbol-count walk `S_t(ω) = ∑_{k < t} ε^{ω(k)}` on `ℕ → I`. -/
noncomputable def walkState (t : ℕ) (ω : ℕ → I) : I →₀ ℕ :=
  partialSumProcess (fun k ω' ↦ unitVec (ω' k)) t ω

/-- Definitional unfolding of `walkState`. -/
lemma walkState_def (t : ℕ) (ω : ℕ → I) :
    walkState t ω = partialSumProcess (fun k ω' ↦ unitVec (ω' k)) t ω := by rfl

/-- `walkState 0 ω = 0`. -/
@[simp, grind =] lemma walkState_zero (ω : ℕ → I) : walkState 0 ω = 0 := by
  rw [walkState_def, partialSumProcess_zero]

/-- Step recurrence `walkState (t + 1) ω = walkState t ω + unitVec (ω t)`. -/
@[simp, grind =] lemma walkState_succ (t : ℕ) (ω : ℕ → I) :
    walkState (t + 1) ω = walkState t ω + unitVec (ω t) := by
  rw [walkState_def, walkState_def, partialSumProcess_succ]

/-- Weight of `walkState t ω` is `t`. -/
@[simp, grind =] lemma monWeight_walkState (t : ℕ) (ω : ℕ → I) :
    monWeight (walkState t ω) = t := by
  induction t with
  | zero => simp
  | succ k ih => rw [walkState_succ, monWeight_add, ih, monWeight_unitVec]

/-- Natural prefix filtration `(ℱ_t)_{t ≥ 0}` generated by the draws `(ω 0, ..., ω (t - 1))`. -/
noncomputable def drawFiltration (I : Type*) [MeasurableSpace I] :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → I)) :=
  prefixFiltration (fun k (ω : ℕ → I) ↦ ω k) (fun k ↦ measurable_pi_apply k)

/-- Definitional unfolding of `drawFiltration`. -/
lemma drawFiltration_def (I : Type*) [MeasurableSpace I] :
    drawFiltration I =
      prefixFiltration (fun k (ω : ℕ → I) ↦ ω k) (fun k ↦ measurable_pi_apply k) := by
  rfl

/-- At `t = 0`, `drawFiltration I 0 = ⊥`. -/
@[simp, grind =] lemma drawFiltration_zero (I : Type*) [MeasurableSpace I] :
    drawFiltration I 0 = ⊥ := by
  rw [drawFiltration_def, prefixFiltration_zero]

/-- First hitting time `T(E) = inf {t ≥ 1 | S_t ∈ E} : WithTop ℕ`. -/
noncomputable def hittingTime (E : Set (I →₀ ℕ)) (ω : ℕ → I) : WithTop ℕ :=
  sInf {t : WithTop ℕ | ∃ n : ℕ, 1 ≤ n ∧ (n : WithTop ℕ) = t ∧ walkState n ω ∈ E}

/-- Definitional unfolding of `hittingTime`. -/
lemma hittingTime_def (E : Set (I →₀ ℕ)) (ω : ℕ → I) :
    hittingTime E ω =
      sInf {t : WithTop ℕ | ∃ n : ℕ, 1 ≤ n ∧ (n : WithTop ℕ) = t ∧ walkState n ω ∈ E} := by rfl

/-- `hittingTime E ω = ⊤` iff `walkState n ω ∉ E` for all `n ≥ 1`. -/
lemma hittingTime_eq_top_iff (E : Set (I →₀ ℕ)) (ω : ℕ → I) :
    hittingTime E ω = ⊤ ↔ ∀ n : ℕ, 1 ≤ n → walkState n ω ∉ E := by
  rw [hittingTime_def, sInf_eq_top]
  constructor
  · intro h n hn hmem
    have htop := h (n : WithTop ℕ) ⟨n, hn, rfl, hmem⟩
    exact WithTop.coe_ne_top htop
  · rintro h t ⟨n, hn, rfl, hmem⟩
    exact absurd hmem (h n hn)

/-- `hittingTime E ω = (n : WithTop ℕ)` (for `n ≥ 1`) iff `walkState n ω ∈ E` and
`walkState k ω ∉ E` for all `1 ≤ k < n`. -/
lemma hittingTime_eq_coe_iff (E : Set (I →₀ ℕ)) (ω : ℕ → I) {n : ℕ} (hn : 1 ≤ n) :
    hittingTime E ω = (n : WithTop ℕ) ↔
      walkState n ω ∈ E ∧ ∀ k : ℕ, 1 ≤ k → k < n → walkState k ω ∉ E := by
  rw [hittingTime_def]
  constructor
  · intro h
    have hle : (n : WithTop ℕ) ≤ sInf
        {t : WithTop ℕ | ∃ m : ℕ, 1 ≤ m ∧ (m : WithTop ℕ) = t ∧ walkState m ω ∈ E} := h.symm.le
    have hk_not : ∀ k : ℕ, 1 ≤ k → k < n → walkState k ω ∉ E := by
      intro k hk hkn hmem
      have hk_ge := hle.trans (sInf_le ⟨k, hk, rfl, hmem⟩)
      exact not_lt_of_ge (WithTop.coe_le_coe.mp hk_ge) hkn
    refine ⟨?_, hk_not⟩
    by_contra hnot
    have hsucc : (n + 1 : WithTop ℕ) ≤ sInf
        {t : WithTop ℕ | ∃ m : ℕ, 1 ≤ m ∧ (m : WithTop ℕ) = t ∧ walkState m ω ∈ E} := by
      refine le_sInf ?_
      rintro t ⟨m, hm, rfl, hmem⟩
      have hmn : n < m := by
        by_contra! hle_mn
        rcases hle_mn.eq_or_lt with rfl | hlt
        · exact hnot hmem
        · exact hk_not m hm hlt hmem
      exact WithTop.coe_le_coe.mpr hmn
    rw [h] at hsucc
    exact not_lt_of_ge (WithTop.coe_le_coe.mp hsucc) (Nat.lt_succ_self n)
  · rintro ⟨hmem, hk_not⟩
    refine le_antisymm (sInf_le ⟨n, hn, rfl, hmem⟩) (le_sInf ?_)
    rintro t ⟨m, hm, rfl, hmm⟩
    refine WithTop.coe_le_coe.mpr ?_
    by_contra! hlt
    exact hk_not m hm hlt hmm

/-- `1 ≤ hittingTime E ω` for every `E` and `ω`. -/
lemma one_le_hittingTime (E : Set (I →₀ ℕ)) (ω : ℕ → I) :
    (1 : WithTop ℕ) ≤ hittingTime E ω := by
  rw [hittingTime_def]
  refine le_sInf ?_
  rintro t ⟨n, hn, rfl, _⟩
  exact WithTop.coe_le_coe.mpr hn

/-- `hittingTime E ω ≠ 0` for every `E` and `ω`. -/
@[simp] lemma hittingTime_ne_zero (E : Set (I →₀ ℕ)) (ω : ℕ → I) :
    hittingTime E ω ≠ 0 := by
  have h := one_le_hittingTime E ω
  intro hz
  rw [hz] at h
  exact not_lt_of_ge h (WithTop.coe_lt_coe.mpr zero_lt_one)

/-- The class `𝔄_m` of fair `m`-way stopping times: stopping times `τ` with respect to
`drawFiltration I` admitting an `ℱ_τ`-measurable partition `(A_1, ..., A_m)` of `ℕ → I` such that
`P_π(A_j) = 1 / m` for every `j : Fin m` and every non-degenerate `π : PMF I`. -/
def IsFairStoppingTime (I : Type*) [MeasurableSpace I] (m : ℕ)
    (τ : (ℕ → I) → WithTop ℕ) : Prop :=
  ∃ hτ : IsStoppingTime (drawFiltration I) τ,
    ∃ A : Fin m → Set (ℕ → I),
      (∀ j, MeasurableSet[hτ.measurableSpace] (A j)) ∧
      Pairwise (Function.onFun Disjoint A) ∧
      (⋃ j, A j) = Set.univ ∧
      ∀ (π : PMF I), IsNonDegenerate π → ∀ j, sourceMeasure π (A j) = (m : ℝ≥0∞)⁻¹

/-- Definitional unfolding of `IsFairStoppingTime`. -/
lemma isFairStoppingTime_def (I : Type*) [MeasurableSpace I] (m : ℕ)
    (τ : (ℕ → I) → WithTop ℕ) :
    IsFairStoppingTime I m τ ↔
      ∃ hτ : IsStoppingTime (drawFiltration I) τ,
        ∃ A : Fin m → Set (ℕ → I),
          (∀ j, MeasurableSet[hτ.measurableSpace] (A j)) ∧
          Pairwise (Function.onFun Disjoint A) ∧
          (⋃ j, A j) = Set.univ ∧
          ∀ (π : PMF I), IsNonDegenerate π → ∀ j, sourceMeasure π (A j) = (m : ℝ≥0∞)⁻¹ := by
  rfl

/-- Cumulative count vector in `I →₀ ℕ` of a finite word `w : List I`. -/
noncomputable def wordCounts (w : List I) : I →₀ ℕ := (w.map unitVec).sum

/-- Definitional unfolding of `wordCounts`. -/
lemma wordCounts_def (w : List I) : wordCounts w = (w.map unitVec).sum := by rfl

/-- `wordCounts [] = 0`. -/
@[simp, grind =] lemma wordCounts_nil : wordCounts ([] : List I) = 0 := by
  simp [wordCounts_def]

/-- `wordCounts (a :: w) = unitVec a + wordCounts w`. -/
@[simp, grind =] lemma wordCounts_cons (a : I) (w : List I) :
    wordCounts (a :: w) = unitVec a + wordCounts w := by
  simp [wordCounts_def]

/-- `wordCounts (u ++ v) = wordCounts u + wordCounts v`. -/
@[simp, grind =] lemma wordCounts_append (u v : List I) :
    wordCounts (u ++ v) = wordCounts u + wordCounts v := by
  simp [wordCounts_def]

/-- The weight of `wordCounts w` is `w.length`. -/
@[simp, grind =] lemma monWeight_wordCounts (w : List I) :
    monWeight (wordCounts w) = w.length := by
  induction w with
  | nil => simp
  | cons a t ih => simp [ih, Nat.add_comm]

/-- Predicate that a word `w : List I` represents a path from `0` to `x` avoiding `E \ {x}`
at every earlier time step. -/
def IsAvoidingPath (E : Set (I →₀ ℕ)) (x : I →₀ ℕ) (w : List I) : Prop :=
  wordCounts w = x ∧ ∀ k : ℕ, k < w.length → wordCounts (w.take k) ∉ E \ {x}

/-- Definitional unfolding of `IsAvoidingPath`. -/
lemma isAvoidingPath_def (E : Set (I →₀ ℕ)) (x : I →₀ ℕ) (w : List I) :
    IsAvoidingPath E x w ↔
      wordCounts w = x ∧ ∀ k : ℕ, k < w.length → wordCounts (w.take k) ∉ E \ {x} := by
  rfl

/-- Number `m_E(x)` of paths from `0` to `x` avoiding `E \ {x}`. -/
noncomputable def avoidingCount (E : Set (I →₀ ℕ)) (x : I →₀ ℕ) : ℕ :=
  Nat.card {w : List I // IsAvoidingPath E x w}

/-- Definitional unfolding of `avoidingCount`. -/
lemma avoidingCount_def (E : Set (I →₀ ℕ)) (x : I →₀ ℕ) :
    avoidingCount E x = Nat.card {w : List I // IsAvoidingPath E x w} := by rfl

end WalkAndStopping

/-! ### Power sums, Rényi entropy, and Shannon entropy -/

section Entropy

variable {I : Type*}

/-- Power sum `∑_{i ∈ I} π_i^q` in `ℝ`. -/
noncomputable def powerSum (π : PMF I) (q : ℝ) : ℝ :=
  ∑' i : I, (π i).toReal ^ q

/-- Definitional unfolding of `powerSum`. -/
lemma powerSum_def (π : PMF I) (q : ℝ) :
    powerSum π q = ∑' i : I, (π i).toReal ^ q := by rfl

/-- Rényi order-`p^n` power sum `U_n(π) = ∑_{i ∈ I} π_i^{p^n}` (for `n ≥ 1`). -/
noncomputable def renyiOrderSum (π : PMF I) (p : ℝ) (n : ℕ) : ℝ :=
  powerSum π (p ^ n)

/-- Definitional unfolding of `renyiOrderSum`. -/
lemma renyiOrderSum_def (π : PMF I) (p : ℝ) (n : ℕ) :
    renyiOrderSum π p n = powerSum π (p ^ n) := by rfl

/-- Shannon entropy `H(π) ∈ [0, ∞]` via `InformationTheory.pmfShannonEntropy`. -/
noncomputable def shannonEntropy (π : PMF I) : ℝ≥0∞ :=
  InformationTheory.pmfShannonEntropy π

/-- Definitional unfolding of `shannonEntropy`. -/
lemma shannonEntropy_def (π : PMF I) :
    shannonEntropy π = InformationTheory.pmfShannonEntropy π := by rfl

/-- Rényi entropy `H_α(π) ∈ [0, ∞]` via `InformationTheory.pmfRenyiEntropy`. -/
noncomputable def renyiEntropy (α : ℝ≥0∞) (π : PMF I) : ℝ≥0∞ :=
  InformationTheory.pmfRenyiEntropy α π

/-- Definitional unfolding of `renyiEntropy`. -/
lemma renyiEntropy_def (α : ℝ≥0∞) (π : PMF I) :
    renyiEntropy α π = InformationTheory.pmfRenyiEntropy α π := by rfl

/-- At `α = 1`, `renyiEntropy 1 π = shannonEntropy π`. -/
@[simp, grind =] lemma renyiEntropy_one (π : PMF I) :
    renyiEntropy 1 π = shannonEntropy π := by
  rw [renyiEntropy_def, shannonEntropy_def, InformationTheory.pmfRenyiEntropy_one]

end Entropy

end Papers.arxiv_2608_20234
