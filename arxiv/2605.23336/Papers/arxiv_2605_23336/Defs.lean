module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samruddhi Pednekar, Supartha Podder, "On
   the Approximate Non-Deterministic Degree of Total Boolean Functions", arXiv:2605.23336,
   https://arxiv.org/abs/2605.23336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.QueryComplexity.Measures
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import CslibFrontier.Computability.QueryComplexity.OneSided
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.BooleanAnalysis.Monotone
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core definitions for approximate non-deterministic degree

This module defines the polynomial degree measures and basic structural predicates for total
Boolean functions `f : Cslib.BooleanFunction n` (`(Fin n → Bool) → Bool`) studied in
Pednekar–Podder (`arXiv:2605.23336`), built on the canonical carriers of `Cslib` and
`CslibFrontier`:

- `Cslib.QueryComplexity.degree` (`deg(f)`)
- `Cslib.QueryComplexity.approxDegree` (`deg_ε(f)`, with `ε = 1/3` for `adeg(f)`)
- `Cslib.DecisionTree.complexity` (`D(f)`)
- `Cslib.BitString.sensitivity`, `sensitivityFor` (`s(f)`, `s₀(f)`, `s₁(f)`)
- `Cslib.QueryComplexity.blockSensitivity`, `blockSensitivityFor` (`bs(f)`)
- `Cslib.QueryComplexity.certificateComplexity`, `certificateComplexityFor`
  (`C(f)`, `C⁰(f)`, `C¹(f)`)
- `Cslib.BooleanFunction.IsSymmetric` (symmetric Boolean functions)

## Main definitions

- `ndeg`: exact non-deterministic degree `ndeg(f)` (Definition 2).
- `approxNdeg`, `approxNdegThird`, `maxApproxNdeg`, `maxApproxNdegThird`:
  `ε`-approximate non-deterministic degree `N_ε(f)`, `N(f) = N_{1/3}(f)`,
  `M_ε(f) = max(N_ε(f), N_ε(¬f))`, and `M(f) = M_{1/3}(f)` (Definition 3).
- `approxRationalDeg`, `rationalDeg`: approximate and exact rational degree `rdeg_ε(f)`, `rdeg(f)`
  (Definition 4).
- `signDegree`: sign (threshold) degree `deg_±(f)` (Definition 6).
- `IsMonotoneBool`, `IsUnateBool`: monotone (increasing or decreasing) and unate Boolean functions
  (Definitions 12–13).
- `LiteralSubst`, `applySubst`: restrictions, variable identifications, permutations, and literal
  negations.
- `DeWolfNdegConjecture`, `ApproxNdegExactConjecture`, `ApproxNdegPolyConjecture`:
  the three open conjectures stated in Section 1.

## Main results

- `approxNdeg_zero_eq_ndeg`: `N_0(f) = ndeg(f)`.
- `approxNdeg_le_two_mul_approxDegree`: `N(f) ≤ 2 * adeg(f)`.
- `exists_ampExp_approxNdeg_third_le`: error amplification `N(f) ≤ k_ε * N_ε(f)` for `0 < ε < 1`.
- `approxNdeg_comp_subst_le`, `maxApproxNdeg_comp_subst_le`: Lemma `lem:restrictions-projections`,
  monotonicity of `N_ε` and `M_ε` under restrictions, projections, permutations, and negations.
-/

public section

namespace Papers.arxiv_2605_23336

open Cslib Cslib.BitString Cslib.QueryComplexity Cslib.DecisionTree Finset

variable {n m : ℕ}

/-! ### Standard Boolean functions -/

/-- The negation `¬f` of a Boolean function `f : {0, 1}ⁿ → {0, 1}`. -/
@[expose] def negBool (f : BooleanFunction n) : BooleanFunction n := fun x => !f x

@[simp]
theorem negBool_apply (f : BooleanFunction n) (x : BitString n) :
    negBool f x = !f x := rfl

@[simp]
theorem negBool_negBool (f : BooleanFunction n) : negBool (negBool f) = f := by
  funext x
  simp [negBool]

/-- `OR_n`: outputs `true` iff at least one input bit is `true`. -/
@[expose] def orFunc (n : ℕ) : BooleanFunction n := Cslib.threshold n 1

/-- `NOR_n`: outputs `true` iff all input bits are `false`. -/
@[expose] def norFunc (n : ℕ) : BooleanFunction n := negBool (orFunc n)

/-- `AND_n`: outputs `true` iff all input bits are `true`. -/
@[expose] def andFunc (n : ℕ) : BooleanFunction n := Cslib.threshold n n

theorem orFunc_eq_true_iff (x : BitString n) :
    orFunc n x = true ↔ ∃ i, x i = true := by
  simp [orFunc, Cslib.threshold_one_right]

theorem norFunc_eq_true_iff (x : BitString n) :
    norFunc n x = true ↔ x = fun _ => false := by
  simp only [norFunc, negBool, Bool.not_eq_true', orFunc, Cslib.threshold_one_right,
    decide_eq_false_iff_not, not_exists, Bool.not_eq_true]
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩

theorem norFunc_zero (n : ℕ) : norFunc n (fun _ => false) = true :=
  (norFunc_eq_true_iff _).2 rfl

theorem andFunc_eq_true_iff (x : BitString n) :
    andFunc n x = true ↔ ∀ i, x i = true := by
  simp [andFunc, Cslib.threshold_self]

theorem andFunc_eq_norFunc_not (n : ℕ) (x : BitString n) :
    andFunc n x = norFunc n (fun i => !x i) := by
  apply Bool.eq_iff_iff.2
  rw [andFunc_eq_true_iff, norFunc_eq_true_iff]
  constructor
  · intro h; funext i; simp [h i]
  · intro h i; have := congrFun h i; simpa using this

/-! ### Exact non-deterministic degree (Definition 2) -/

/-- `p` is a non-deterministic real polynomial for `f` if `p(x) = 0 ↔ f(x) = false` on `{0,1}ⁿ`. -/
@[expose] def IsNdegPoly (f : BooleanFunction n) (p : BitString n → ℝ) : Prop :=
  ∀ x, p x = 0 ↔ f x = false

/-- Exact non-deterministic degree `ndeg(f)`: minimum degree of a non-deterministic polynomial
for `f`. -/
noncomputable def ndeg (f : BooleanFunction n) : ℕ :=
  sInf {D | ∃ p ∈ lowDegree ℝ (Fin n) D, IsNdegPoly f p}

theorem ndeg_feasible (f : BooleanFunction n) :
    ({D | ∃ p ∈ lowDegree ℝ (Fin n) D, IsNdegPoly f p} : Set ℕ).Nonempty := by
  refine ⟨degree f, fun x => bitVal ℝ (f x), degree_le_iff_mem_lowDegree.1 le_rfl, fun x => ?_⟩
  cases hx : f x <;> simp [bitVal, hx]

theorem ndeg_le_of_mem_lowDegree {f : BooleanFunction n} {p : BitString n → ℝ} {D : ℕ}
    (hp : p ∈ lowDegree ℝ (Fin n) D) (h : IsNdegPoly f p) : ndeg f ≤ D := by
  unfold ndeg
  exact Nat.sInf_le ⟨p, hp, h⟩

theorem exists_mem_lowDegree_ndeg (f : BooleanFunction n) :
    ∃ p ∈ lowDegree ℝ (Fin n) (ndeg f), IsNdegPoly f p := by
  unfold ndeg
  exact Nat.sInf_mem (ndeg_feasible f)

theorem ndeg_le_degree (f : BooleanFunction n) : ndeg f ≤ degree f := by
  refine ndeg_le_of_mem_lowDegree (degree_le_iff_mem_lowDegree.1 le_rfl) fun x => ?_
  cases f x <;> simp [bitVal]

theorem ndeg_le_card (f : BooleanFunction n) : ndeg f ≤ n :=
  (ndeg_le_degree f).trans (degree_le_card f)

/-! ### Approximate non-deterministic degree (Definition 3) -/

/-- `p` is an `ε`-approximate non-deterministic polynomial for `f` if `|p(x)| ≤ ε` whenever
`f(x) = false` and `|p(x)| ≥ 1` whenever `f(x) = true`. -/
@[expose] def IsApproxNdegPoly (ε : ℝ) (f : BooleanFunction n) (p : BitString n → ℝ) : Prop :=
  (∀ x, f x = false → |p x| ≤ ε) ∧ (∀ x, f x = true → 1 ≤ |p x|)

/-- The `ε`-approximate non-deterministic degree `N_ε(f) = ndeg_ε(f)`. -/
noncomputable def approxNdeg (ε : ℝ) (f : BooleanFunction n) : ℕ :=
  sInf {D | ∃ p ∈ lowDegree ℝ (Fin n) D, IsApproxNdegPoly ε f p}

/-- The `(1/3)`-approximate non-deterministic degree `N(f) = N_{1/3}(f)`. -/
@[expose] noncomputable def approxNdegThird (f : BooleanFunction n) : ℕ :=
  approxNdeg (1 / 3) f

theorem approxNdegThird_eq_approxNdeg (f : BooleanFunction n) :
    approxNdegThird f = approxNdeg (1 / 3) f := rfl

/-- `M_ε(f) := max(N_ε(f), N_ε(¬f))`. -/
@[expose] noncomputable def maxApproxNdeg (ε : ℝ) (f : BooleanFunction n) : ℕ :=
  max (approxNdeg ε f) (approxNdeg ε (negBool f))

/-- `M(f) := max(N(f), N(¬f))` at `ε = 1/3`. -/
@[expose] noncomputable def maxApproxNdegThird (f : BooleanFunction n) : ℕ :=
  maxApproxNdeg (1 / 3) f

theorem maxApproxNdegThird_eq_maxApproxNdeg (f : BooleanFunction n) :
    maxApproxNdegThird f = maxApproxNdeg (1 / 3) f := rfl

theorem approxNdeg_feasible {ε : ℝ} (hε : 0 ≤ ε) (f : BooleanFunction n) :
    ({D | ∃ p ∈ lowDegree ℝ (Fin n) D, IsApproxNdegPoly ε f p} : Set ℕ).Nonempty := by
  refine ⟨degree f, fun x => bitVal ℝ (f x), degree_le_iff_mem_lowDegree.1 le_rfl, ?_, ?_⟩
  · intro x hx; simp [hx, bitVal, hε]
  · intro x hx; simp [hx, bitVal]

theorem approxNdeg_le_of_mem_lowDegree {ε : ℝ} {f : BooleanFunction n}
    {p : BitString n → ℝ} {D : ℕ}
    (hp : p ∈ lowDegree ℝ (Fin n) D) (h : IsApproxNdegPoly ε f p) :
    approxNdeg ε f ≤ D := by
  unfold approxNdeg
  exact Nat.sInf_le ⟨p, hp, h⟩

theorem exists_mem_lowDegree_approxNdeg {ε : ℝ} (hε : 0 ≤ ε) (f : BooleanFunction n) :
    ∃ p ∈ lowDegree ℝ (Fin n) (approxNdeg ε f), IsApproxNdegPoly ε f p := by
  unfold approxNdeg
  exact Nat.sInf_mem (approxNdeg_feasible hε f)

theorem approxNdeg_le_degree {ε : ℝ} (hε : 0 ≤ ε) (f : BooleanFunction n) :
    approxNdeg ε f ≤ degree f := by
  refine approxNdeg_le_of_mem_lowDegree (degree_le_iff_mem_lowDegree.1 le_rfl) ⟨?_, ?_⟩
  · intro x hx; simp [hx, bitVal, hε]
  · intro x hx; simp [hx, bitVal]

theorem approxNdeg_le_card {ε : ℝ} (hε : 0 ≤ ε) (f : BooleanFunction n) :
    approxNdeg ε f ≤ n :=
  (approxNdeg_le_degree hε f).trans (degree_le_card f)

theorem approxNdeg_le_ndeg {ε : ℝ} (hε : 0 ≤ ε) (f : BooleanFunction n) :
    approxNdeg ε f ≤ ndeg f := by
  obtain ⟨p, hp, hnd⟩ := exists_mem_lowDegree_ndeg f
  by_cases h1 : ∃ x, f x = true
  · set S : Finset (BitString n) := univ.filter fun x => f x = true
    have hS : S.Nonempty := by
      obtain ⟨x, hx⟩ := h1
      exact ⟨x, mem_filter.2 ⟨mem_univ x, hx⟩⟩
    obtain ⟨x₀, hx₀, hmin⟩ := exists_min_image S (fun x => |p x|) hS
    have hx₀_true : f x₀ = true := (mem_filter.1 hx₀).2
    have hpos : 0 < |p x₀| := abs_pos.2 fun h0 => by
      have := (hnd x₀).1 h0
      rw [hx₀_true] at this
      exact Bool.noConfusion this
    refine approxNdeg_le_of_mem_lowDegree (Submodule.smul_mem _ (|p x₀|⁻¹) hp) ⟨?_, ?_⟩
    · intro x hx
      have hpx : p x = 0 := (hnd x).2 hx
      simp [hpx, hε]
    · intro x hx
      have hle : |p x₀| ≤ |p x| := hmin x (mem_filter.2 ⟨mem_univ x, hx⟩)
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_abs]
      rw [inv_mul_eq_div, one_le_div hpos]
      exact hle
  · push Not at h1
    have hfalse : ∀ x, f x = false := fun x => Bool.eq_false_iff.2 (h1 x)
    refine (approxNdeg_le_of_mem_lowDegree (const_mem_lowDegree 0 0) ⟨?_, ?_⟩).trans (Nat.zero_le _)
    · intro x _; simp [hε]
    · intro x hx; rw [hfalse x] at hx; exact Bool.noConfusion hx

/-- At `ε = 0`, approximate non-deterministic degree recovers exact non-deterministic degree. -/
theorem approxNdeg_zero_eq_ndeg (f : BooleanFunction n) : approxNdeg 0 f = ndeg f := by
  refine le_antisymm (approxNdeg_le_ndeg le_rfl f) ?_
  obtain ⟨p, hp, h0, h1⟩ := exists_mem_lowDegree_approxNdeg le_rfl f
  refine ndeg_le_of_mem_lowDegree hp fun x => ⟨fun hpx => ?_, fun hfx => ?_⟩
  · cases hfx : f x with
    | false => rfl
    | true =>
      have := h1 x hfx
      rw [hpx, abs_zero] at this
      linarith
  · exact abs_nonpos_iff.1 (h0 x hfx)

theorem approxNdeg_antitone {ε δ : ℝ} (hε : 0 ≤ ε) (hεδ : ε ≤ δ) (f : BooleanFunction n) :
    approxNdeg δ f ≤ approxNdeg ε f := by
  obtain ⟨p, hp, h0, h1⟩ := exists_mem_lowDegree_approxNdeg hε f
  exact approxNdeg_le_of_mem_lowDegree hp ⟨fun x hx => (h0 x hx).trans hεδ, h1⟩

theorem maxApproxNdeg_not (ε : ℝ) (f : BooleanFunction n) :
    maxApproxNdeg ε (negBool f) = maxApproxNdeg ε f := by
  simp [maxApproxNdeg, max_comm]

theorem approxNdeg_le_maxApproxNdeg (ε : ℝ) (f : BooleanFunction n) :
    approxNdeg ε f ≤ maxApproxNdeg ε f :=
  le_max_left _ _

theorem approxNdeg_neg_le_maxApproxNdeg (ε : ℝ) (f : BooleanFunction n) :
    approxNdeg ε (negBool f) ≤ maxApproxNdeg ε f :=
  le_max_right _ _

theorem approxNdeg_const_eq_zero {ε : ℝ} (hε : 0 ≤ ε) (b : Bool) :
    approxNdeg ε (fun _ : BitString n => b) = 0 := by
  cases b
  · exact Nat.le_zero.1 <| approxNdeg_le_of_mem_lowDegree (const_mem_lowDegree 0 0)
      ⟨fun _ _ => by simp [hε], fun _ h => Bool.noConfusion h⟩
  · exact Nat.le_zero.1 <| approxNdeg_le_of_mem_lowDegree (const_mem_lowDegree 0 1)
      ⟨fun _ h => Bool.noConfusion h, fun _ _ => by simp⟩

theorem approxNdeg_eq_zero_of_isConst {ε : ℝ} (hε : 0 ≤ ε) {f : BooleanFunction n}
    (hf : Function.IsConst f) : approxNdeg ε f = 0 := by
  obtain ⟨b, rfl⟩ := hf.exists_eq_const
  exact approxNdeg_const_eq_zero hε b

theorem maxApproxNdeg_eq_zero_of_isConst {ε : ℝ} (hε : 0 ≤ ε) {f : BooleanFunction n}
    (hf : Function.IsConst f) : maxApproxNdeg ε f = 0 := by
  obtain ⟨b, rfl⟩ := hf.exists_eq_const
  have h1 : approxNdeg ε (Function.const (BitString n) b) = 0 :=
    approxNdeg_const_eq_zero hε b
  have h2 : approxNdeg ε (negBool (Function.const (BitString n) b)) = 0 :=
    approxNdeg_const_eq_zero hε (!b)
  simp [maxApproxNdeg, h1, h2]

/-- Any real function in `lowDegree ℝ ι 0` is constant. -/
theorem eq_const_of_mem_lowDegree_zero {ι : Type*} {p : (ι → Bool) → ℝ}
    (hp : p ∈ lowDegree ℝ ι 0) : ∀ x y, p x = p y := by
  induction hp using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨S, hS, rfl⟩ := hf
    have hSe : S = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hS)
    subst hSe
    intro x y
    simp [monomial_empty]
  | zero => intro _ _; rfl
  | add f g _ _ hf hg => intro x y; simp [hf x y, hg x y]
  | smul a f _ hf => intro x y; simp [hf x y]

/-- Every non-constant Boolean function has `N_ε(f) ≥ 1` for `0 ≤ ε < 1`. -/
theorem one_le_approxNdeg_of_not_isConst {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {f : BooleanFunction n} (hf : ¬ Function.IsConst f) : 1 ≤ approxNdeg ε f := by
  by_contra hlt
  have hzero : approxNdeg ε f = 0 := by omega
  obtain ⟨p, hp, h0, h1⟩ := exists_mem_lowDegree_approxNdeg hε0 f
  rw [hzero] at hp
  have hconst := eq_const_of_mem_lowDegree_zero hp
  have ⟨x, y, hxy⟩ : ∃ x y, f x ≠ f y := by
    by_contra hall
    push Not at hall
    exact hf hall
  rcases hx : f x with _ | _ <;> rcases hy : f y with _ | _
  · exact hxy (hx.trans hy.symm)
  · have hle := h0 x hx
    have hge := h1 y hy
    rw [hconst x y] at hle
    linarith
  · have hge := h1 x hx
    have hle := h0 y hy
    rw [hconst x y] at hge
    linarith
  · exact hxy (hx.trans hy.symm)

theorem one_le_maxApproxNdeg_of_not_isConst {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {f : BooleanFunction n} (hf : ¬ Function.IsConst f) : 1 ≤ maxApproxNdeg ε f :=
  (one_le_approxNdeg_of_not_isConst hε0 hε1 hf).trans (approxNdeg_le_maxApproxNdeg ε f)

/-- Amplification: raising an `ε`-approximate non-deterministic polynomial to the `k`-th power
reduces the error from `ε` to `ε^k` while multiplying the degree by at most `k`. -/
theorem approxNdeg_pow_le_mul {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ) (f : BooleanFunction n) :
    approxNdeg (ε ^ k) f ≤ k * approxNdeg ε f := by
  obtain ⟨p, hp, h0, h1⟩ := exists_mem_lowDegree_approxNdeg hε f
  refine approxNdeg_le_of_mem_lowDegree (pow_mem_lowDegree hp k) ⟨?_, ?_⟩
  · intro x hx
    simp only [Pi.pow_apply, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (h0 x hx) k
  · intro x hx
    simp only [Pi.pow_apply, abs_pow]
    exact one_le_pow₀ (h1 x hx)

/-- For any fixed `0 < ε < 1`, there is a constant `k ≥ 1` (depending only on `ε`) such that
`N_{1/3}(f) ≤ k * N_ε(f)` and `M_{1/3}(f) ≤ k * M_ε(f)` for every `n` and `f : {0,1}ⁿ → {0,1}`. -/
theorem exists_amp_const {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ k : ℕ, 1 ≤ k ∧
      (∀ {n : ℕ} (f : BooleanFunction n), approxNdegThird f ≤ k * approxNdeg ε f) ∧
      (∀ {n : ℕ} (f : BooleanFunction n), maxApproxNdegThird f ≤ k * maxApproxNdeg ε f) := by
  have hlim : Filter.Tendsto (fun k : ℕ => ε ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hε0.le hε1
  have hev := (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))).exists
  obtain ⟨k₀, hk₀⟩ := hev
  refine ⟨max k₀ 1, le_max_right _ _, ?_, ?_⟩
  · intro n f
    have hpow : ε ^ max k₀ 1 ≤ 1 / 3 := by
      have hle : ε ^ max k₀ 1 ≤ ε ^ k₀ :=
        pow_le_pow_of_le_one hε0.le hε1.le (le_max_left _ _)
      linarith
    exact (approxNdeg_antitone (pow_nonneg hε0.le _) hpow f).trans
      (approxNdeg_pow_le_mul hε0.le (max k₀ 1) f)
  · intro n f
    have hpow : ε ^ max k₀ 1 ≤ 1 / 3 := by
      have hle : ε ^ max k₀ 1 ≤ ε ^ k₀ :=
        pow_le_pow_of_le_one hε0.le hε1.le (le_max_left _ _)
      linarith
    have h1 := (approxNdeg_antitone (pow_nonneg hε0.le _) hpow f).trans
      (approxNdeg_pow_le_mul hε0.le (max k₀ 1) f)
    have h2 := (approxNdeg_antitone (pow_nonneg hε0.le _) hpow (negBool f)).trans
      (approxNdeg_pow_le_mul hε0.le (max k₀ 1) (negBool f))
    exact max_le (h1.trans (Nat.mul_le_mul_left _ (le_max_left _ _)))
      (h2.trans (Nat.mul_le_mul_left _ (le_max_right _ _)))

/-- Upper bound `N(f) ≤ 2 * adeg(f)`: squaring `(3/2) p` turns a `(1/3)`-approximating polynomial
into a `(1/3)`-approximate non-deterministic polynomial. -/
theorem approxNdegThird_le_two_mul_approxDegree (f : BooleanFunction n) :
    approxNdegThird f ≤ 2 * approxDegree (1 / 3) f := by
  obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_approxDegree (ε := (1 / 3 : NNReal)) (f := f)
  have hq : ((3 / 2 : ℝ) • p) ^ 2 ∈ lowDegree ℝ (Fin n) (2 * approxDegree (1 / 3) f) :=
    pow_mem_lowDegree (Submodule.smul_mem _ _ hp) 2
  refine approxNdeg_le_of_mem_lowDegree hq ⟨?_, ?_⟩
  · intro x hx
    have hpx : |p x| ≤ 1 / 3 := by
      have := hpf x
      simpa [hx, bitVal] using this
    simp only [Pi.pow_apply, Pi.smul_apply, smul_eq_mul, abs_pow, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    nlinarith [abs_nonneg (p x)]
  · intro x hx
    have hpx : |p x - 1| ≤ 1 / 3 := by
      have := hpf x
      simpa [hx, bitVal] using this
    have hge : 2 / 3 ≤ |p x| := by
      have h1 : 2 / 3 ≤ p x := by linarith [(abs_le.1 hpx).1]
      exact h1.trans (le_abs_self _)
    simp only [Pi.pow_apply, Pi.smul_apply, smul_eq_mul, abs_pow, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    nlinarith

/-! ### Approximate rational degree (Definition 4) -/

/-- `(p, q)` is an `ε`-approximate rational representation of `f` if `q(x) ≠ 0` and
`|f(x) - p(x) / q(x)| ≤ ε` for all `x ∈ {0, 1}ⁿ`. -/
@[expose] def IsApproxRationalPoly (ε : ℝ) (f : BooleanFunction n)
    (p q : BitString n → ℝ) : Prop :=
  (∀ x, q x ≠ 0) ∧ ∀ x, |bitVal ℝ (f x) - p x / q x| ≤ ε

/-- Approximate rational degree `rdeg_ε(f)`: minimum `D` such that `p, q` of degree at most `D`
rationally `ε`-approximate `f`. -/
noncomputable def approxRationalDeg (ε : ℝ) (f : BooleanFunction n) : ℕ :=
  sInf {D | ∃ p ∈ lowDegree ℝ (Fin n) D, ∃ q ∈ lowDegree ℝ (Fin n) D,
    IsApproxRationalPoly ε f p q}

/-- Exact rational degree `rdeg(f) = rdeg_0(f)`. -/
@[expose] noncomputable def rationalDeg (f : BooleanFunction n) : ℕ :=
  approxRationalDeg 0 f

theorem approxRationalDeg_le_of_mem_lowDegree {ε : ℝ} {f : BooleanFunction n}
    {p q : BitString n → ℝ} {D : ℕ}
    (hp : p ∈ lowDegree ℝ (Fin n) D) (hq : q ∈ lowDegree ℝ (Fin n) D)
    (h : IsApproxRationalPoly ε f p q) : approxRationalDeg ε f ≤ D := by
  unfold approxRationalDeg
  exact Nat.sInf_le ⟨p, hp, q, hq, h⟩

/-! ### Sign degree / threshold degree (Definition 6) -/

/-- `p` sign-represents `f` if `p(x) < 0 ↔ f(x) = true` for all `x ∈ {0, 1}ⁿ`. -/
@[expose] def SignRepresents (f : BooleanFunction n) (p : BitString n → ℝ) : Prop :=
  ∀ x, p x < 0 ↔ f x = true

/-- `p` strictly sign-represents `f` if `p(x) < 0` on `1`-inputs and `p(x) > 0` on `0`-inputs. -/
@[expose] def StrictSignRepresents (f : BooleanFunction n) (p : BitString n → ℝ) : Prop :=
  (∀ x, f x = true → p x < 0) ∧ (∀ x, f x = false → 0 < p x)

theorem StrictSignRepresents.signRepresents {f : BooleanFunction n} {p : BitString n → ℝ}
    (h : StrictSignRepresents f p) : SignRepresents f p := by
  intro x
  cases hx : f x with
  | true => exact ⟨fun _ => rfl, fun _ => h.1 x hx⟩
  | false =>
    exact ⟨fun hlt => absurd (h.2 x hx) (not_lt.2 hlt.le), fun h' => Bool.noConfusion h'⟩

/-- Sign (threshold) degree `deg_±(f)`. -/
noncomputable def signDegree (f : BooleanFunction n) : ℕ :=
  sInf {D | ∃ p ∈ lowDegree ℝ (Fin n) D, SignRepresents f p}

theorem signDegree_feasible (f : BooleanFunction n) :
    ({D | ∃ p ∈ lowDegree ℝ (Fin n) D, SignRepresents f p} : Set ℕ).Nonempty := by
  have hmem : (fun x => (1 : ℝ) - 2 * bitVal ℝ (f x)) ∈ lowDegree ℝ (Fin n) (degree f) := by
    have h1 : (fun _ : BitString n => (1 : ℝ)) ∈ lowDegree ℝ (Fin n) (degree f) :=
      const_mem_lowDegree (degree f) 1
    have h2 : (2 : ℝ) • (fun x => bitVal ℝ (f x)) ∈ lowDegree ℝ (Fin n) (degree f) :=
      Submodule.smul_mem _ 2 (degree_le_iff_mem_lowDegree.1 le_rfl)
    exact Submodule.sub_mem _ h1 h2
  refine ⟨degree f, _, hmem, fun x => ?_⟩
  cases f x <;> norm_num [bitVal]

theorem signDegree_le_of_mem_lowDegree {f : BooleanFunction n} {p : BitString n → ℝ} {D : ℕ}
    (hp : p ∈ lowDegree ℝ (Fin n) D) (h : SignRepresents f p) : signDegree f ≤ D := by
  unfold signDegree
  exact Nat.sInf_le ⟨p, hp, h⟩

theorem exists_mem_lowDegree_signDegree (f : BooleanFunction n) :
    ∃ p ∈ lowDegree ℝ (Fin n) (signDegree f), SignRepresents f p := by
  unfold signDegree
  exact Nat.sInf_mem (signDegree_feasible f)

/-- On the finite cube `{0, 1}ⁿ`, any sign-representing polynomial can be shifted by a small
positive constant to become strictly nonzero everywhere without increasing its degree. -/
theorem exists_mem_lowDegree_strictSignRepresents {f : BooleanFunction n} {D : ℕ}
    {p : BitString n → ℝ} (hp : p ∈ lowDegree ℝ (Fin n) D) (h : SignRepresents f p) :
    ∃ q ∈ lowDegree ℝ (Fin n) D, StrictSignRepresents f q := by
  by_cases h1 : ∃ x, f x = true
  · set S : Finset (BitString n) := univ.filter fun x => f x = true
    have hS : S.Nonempty := by
      obtain ⟨x, hx⟩ := h1
      exact ⟨x, mem_filter.2 ⟨mem_univ x, hx⟩⟩
    obtain ⟨x₀, hx₀, hmin⟩ := exists_min_image S (fun x => -p x) hS
    have hpos : 0 < -p x₀ := neg_pos.2 ((h x₀).2 (mem_filter.1 hx₀).2)
    set δ := (-p x₀) / 2 with hδ_def
    have hδ : 0 < δ := half_pos hpos
    refine ⟨p + fun _ => δ, Submodule.add_mem _ hp (const_mem_lowDegree D δ), ?_, ?_⟩
    · intro x hx
      have hle : -p x₀ ≤ -p x := hmin x (mem_filter.2 ⟨mem_univ x, hx⟩)
      simp only [Pi.add_apply]
      linarith
    · intro x hx
      have hge : 0 ≤ p x := not_lt.1 fun hlt => by
        have := (h x).1 hlt
        rw [hx] at this
        exact Bool.noConfusion this
      simp only [Pi.add_apply]
      linarith
  · push Not at h1
    refine ⟨fun _ => 1, const_mem_lowDegree D 1, ?_, ?_⟩
    · intro x hx; exact absurd hx (h1 x)
    · intro _ _; norm_num

/-! ### Monotone and unate functions (Definitions 12–13) -/

/-- A Boolean function is monotone (in the paper's sense) if it is either monotonically increasing
or monotonically decreasing. -/
@[expose] def IsMonotoneBool (f : BooleanFunction n) : Prop :=
  Monotone f ∨ Antitone f

theorem IsMonotoneBool.neg {f : BooleanFunction n} (hf : IsMonotoneBool f) :
    IsMonotoneBool (negBool f) := by
  rcases hf with h | h
  · right
    intro x y hxy
    have := h hxy
    simp only [negBool]
    cases hx : f x <;> cases hy : f y <;> simp_all
  · left
    intro x y hxy
    have := h hxy
    simp only [negBool]
    cases hx : f x <;> cases hy : f y <;> simp_all

/-- A Boolean function is unate if `f(x) = g(x ⊕ a)` for some monotone `g` and `a ∈ {0,1}ⁿ`. -/
@[expose] def IsUnateBool (f : BooleanFunction n) : Prop :=
  ∃ a : BitString n, ∃ g : BooleanFunction n,
    IsMonotoneBool g ∧ ∀ x, f x = g (fun i => xor (x i) (a i))

/-! ### Restrictions, projections, permutations, and literal negations (Lemma 4) -/

/-- A single coordinate substitution replacing a variable by `0`, `1`, `y_j`, or `¬y_j`. -/
inductive LiteralSubst (m : ℕ) where
  | const (b : Bool)
  | lit (j : Fin m) (neg : Bool)

/-- Apply a tuple of literal substitutions `σ : Fin n → LiteralSubst m` to an input `y ∈ {0,1}ᵐ`. -/
@[expose] def applySubst (σ : Fin n → LiteralSubst m) (y : BitString m) : BitString n :=
  fun i => match σ i with
    | .const b => b
    | .lit j neg => if neg then !y j else y j

theorem applySubst_apply (σ : Fin n → LiteralSubst m) (y : BitString m) (i : Fin n) :
    applySubst σ y i = match σ i with
      | .const b => b
      | .lit j neg => if neg then !y j else y j := rfl

theorem applySubst_const {σ : Fin n → LiteralSubst m} {i : Fin n} {b : Bool}
    (h : σ i = .const b) (y : BitString m) : applySubst σ y i = b := by
  simp [applySubst, h]

theorem applySubst_lit {σ : Fin n → LiteralSubst m} {i : Fin n} {j : Fin m} {neg : Bool}
    (h : σ i = .lit j neg) (y : BitString m) :
    applySubst σ y i = if neg then !y j else y j := by
  simp [applySubst, h]

theorem bitVal_applySubst_mem_lowDegree_one (σ : Fin n → LiteralSubst m) (i : Fin n) :
    (fun y => bitVal ℝ (applySubst σ y i)) ∈ lowDegree ℝ (Fin m) 1 := by
  cases h : σ i with
  | const b =>
    have heq : (fun y => bitVal ℝ (applySubst σ y i)) = fun _ => bitVal ℝ b := by
      funext y; simp [applySubst, h]
    rw [heq]
    exact const_mem_lowDegree 1 _
  | lit j neg =>
    cases neg
    · have heq : (fun y => bitVal ℝ (applySubst σ y i)) = fun y => bitVal ℝ (y j) := by
        funext y; simp [applySubst, h]
      rw [heq]
      exact bitVal_mem_lowDegree j
    · have heq : (fun y => bitVal ℝ (applySubst σ y i)) =
          1 - fun y => bitVal ℝ (y j) := by
        funext y; simp [applySubst, h, bitVal_not]
      rw [heq]
      exact one_sub_mem_lowDegree (bitVal_mem_lowDegree j)

/-- **Lemma `lem:restrictions-projections`** (Restrictions and projections): substituting each
variable `x_i` by one of `{0, 1, y_j, 1 - y_j}` does not increase `N_ε(f)`. -/
theorem approxNdeg_comp_subst_le {ε : ℝ} (hε : 0 ≤ ε) (f : BooleanFunction n)
    (σ : Fin n → LiteralSubst m) :
    approxNdeg ε (fun y => f (applySubst σ y)) ≤ approxNdeg ε f := by
  obtain ⟨p, hp, h0, h1⟩ := exists_mem_lowDegree_approxNdeg hε f
  refine approxNdeg_le_of_mem_lowDegree
    (comp_mem_lowDegree (bitVal_applySubst_mem_lowDegree_one σ) hp) ⟨?_, ?_⟩
  · intro y hy; exact h0 (applySubst σ y) hy
  · intro y hy; exact h1 (applySubst σ y) hy

/-- **Lemma `lem:restrictions-projections`** for `M_ε(f)`. -/
theorem maxApproxNdeg_comp_subst_le {ε : ℝ} (hε : 0 ≤ ε) (f : BooleanFunction n)
    (σ : Fin n → LiteralSubst m) :
    maxApproxNdeg ε (fun y => f (applySubst σ y)) ≤ maxApproxNdeg ε f :=
  max_le ((approxNdeg_comp_subst_le hε f σ).trans (le_max_left _ _))
    ((approxNdeg_comp_subst_le hε (negBool f) σ).trans (le_max_right _ _))

/-- Special case of Lemma `lem:restrictions-projections`: restricting to a subset of coordinates
via an injection `e : Fin m → Fin n` while fixing the remaining coordinates to `a`. -/
theorem approxNdeg_restrict_le {ε : ℝ} (hε : 0 ≤ ε) (f : BooleanFunction n)
    (a : BitString n) (S : Finset (Fin n)) (e : Fin m ≃ S) :
    approxNdeg ε (fun y : BitString m =>
      f (fun i => if hi : i ∈ S then y (e.symm ⟨i, hi⟩) else a i)) ≤ approxNdeg ε f := by
  let σ : Fin n → LiteralSubst m := fun i =>
    if hi : i ∈ S then .lit (e.symm ⟨i, hi⟩) false else .const (a i)
  have heq : (fun y : BitString m =>
      f (fun i => if hi : i ∈ S then y (e.symm ⟨i, hi⟩) else a i)) =
      fun y => f (applySubst σ y) := by
    funext y
    congr 1
    funext i
    by_cases hi : i ∈ S <;> simp [σ, applySubst, hi]
  rw [heq]
  exact approxNdeg_comp_subst_le hε f σ

/-- Negating inputs via XOR with a fixed mask preserves `N_ε(f)`. -/
theorem approxNdeg_comp_xor {ε : ℝ} (hε : 0 ≤ ε) (f : BooleanFunction n) (a : BitString n) :
    approxNdeg ε (fun x => f (fun i => xor (x i) (a i))) = approxNdeg ε f := by
  have hle (g : BooleanFunction n) :
      approxNdeg ε (fun x => g (fun i => xor (x i) (a i))) ≤ approxNdeg ε g := by
    let σ : Fin n → LiteralSubst n := fun i => .lit i (a i)
    have heq : (fun x => g (fun i => xor (x i) (a i))) = fun x => g (applySubst σ x) := by
      funext x; congr 1; funext i; cases ha : a i <;> simp [σ, applySubst, ha]
    rw [heq]
    exact approxNdeg_comp_subst_le hε g σ
  refine le_antisymm (hle f) ?_
  have hinv := hle (fun x => f (fun i => xor (x i) (a i)))
  have hsimp : (fun x => f (fun i => xor (xor (x i) (a i)) (a i))) = f := by
    funext x; congr 1; funext i; cases x i <;> cases a i <;> rfl
  rwa [hsimp] at hinv

/-- Negating inputs via XOR with a fixed mask preserves `M_ε(f)`. -/
theorem maxApproxNdeg_comp_xor {ε : ℝ} (hε : 0 ≤ ε) (f : BooleanFunction n) (a : BitString n) :
    maxApproxNdeg ε (fun x => f (fun i => xor (x i) (a i))) = maxApproxNdeg ε f := by
  have h1 := approxNdeg_comp_xor hε f a
  have h2 := approxNdeg_comp_xor hε (negBool f) a
  exact congrArg₂ max h1 h2

/-- Negating all input bits preserves `N_ε(f)` and `M_ε(f)`. -/
theorem approxNdeg_comp_not {ε : ℝ} (hε : 0 ≤ ε) (f : BooleanFunction n) :
    approxNdeg ε (fun x => f (fun i => !x i)) = approxNdeg ε f := by
  simpa using approxNdeg_comp_xor hε f (fun _ => true)

theorem maxApproxNdeg_comp_not {ε : ℝ} (hε : 0 ≤ ε) (f : BooleanFunction n) :
    maxApproxNdeg ε (fun x => f (fun i => !x i)) = maxApproxNdeg ε f := by
  simpa using maxApproxNdeg_comp_xor hε f (fun _ => true)

/-- Negating inputs via XOR preserves `approxDegree`. -/
theorem approxDegree_comp_xor (ε : NNReal) (f : BooleanFunction n) (a : BitString n) :
    approxDegree ε (fun x => f (fun i => xor (x i) (a i))) = approxDegree ε f := by
  have hle (g : BooleanFunction n) :
      approxDegree ε (fun x => g (fun i => xor (x i) (a i))) ≤ approxDegree ε g := by
    obtain ⟨p, hp, hpg⟩ := exists_mem_lowDegree_approxDegree (ε := ε) (f := g)
    let σ : Fin n → LiteralSubst n := fun i => .lit i (a i)
    have hcomp := comp_mem_lowDegree (bitVal_applySubst_mem_lowDegree_one σ) hp
    have heq : (fun y => p (applySubst σ y)) = fun x => p (fun i => xor (x i) (a i)) := by
      funext x; congr 1; funext i; cases ha : a i <;> simp [σ, applySubst, ha]
    rw [heq] at hcomp
    exact approxDegree_le_of_mem_lowDegree hcomp fun x => hpg (fun i => xor (x i) (a i))
  refine le_antisymm (hle f) ?_
  have hinv := hle (fun x => f (fun i => xor (x i) (a i)))
  have hsimp : (fun x => f (fun i => xor (xor (x i) (a i)) (a i))) = f := by
    funext x; congr 1; funext i; cases x i <;> cases a i <;> rfl
  rwa [hsimp] at hinv

/-! ### Open conjectures stated in Section 1 -/

/-- **Conjecture 1** (de Wolf, 2000): `D(f) ≤ O(ndeg(f) * ndeg(¬f))` for every total Boolean
function `f`. -/
def DeWolfNdegConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (f : BooleanFunction n),
    (complexity f : ℝ) ≤ C * (ndeg f : ℝ) * (ndeg (negBool f) : ℝ)

/-- **Conjecture 2** (Approximate non-deterministic degree conjecture — exact form):
`adeg(f) ≤ max(N_ε(f), N_ε(¬f))` for every total Boolean function `f` and `0 < ε < 1`. -/
def ApproxNdegExactConjecture : Prop :=
  ∀ {ε : ℝ}, 0 < ε → ε < 1 → ∀ {n : ℕ} (f : BooleanFunction n),
    approxDegree (1 / 3) f ≤ maxApproxNdeg ε f

/-- **Conjecture 3** (Approximate non-deterministic degree conjecture — polynomial form):
`adeg(f) ≤ poly(N_ε(f), N_ε(¬f))` for every total Boolean function `f` and `0 < ε < 1`. -/
def ApproxNdegPolyConjecture : Prop :=
  ∀ {ε : ℝ}, 0 < ε → ε < 1 → ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ {n : ℕ} (f : BooleanFunction n),
      (approxDegree (1 / 3) f : ℝ) ≤ C * (maxApproxNdeg ε f : ℝ) ^ k

end Papers.arxiv_2605_23336
