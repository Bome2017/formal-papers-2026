module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pritish Kamath, Ravi Kumar, Pasin
   Manurangsi, "When Majority Fails: Tight Bounds for Correlation Distillation Conjectures",
   arXiv:2604.06590, https://arxiv.org/abs/2604.06590. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
public import CslibFrontier.Foundations.BooleanAnalysis.Fibers
public import CslibFrontier.Foundations.BooleanAnalysis.Monotone
public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
public import CslibFrontier.Foundations.Data.BitString.Balanced
public import CslibFrontier.Foundations.Data.BitString.Flip
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import CslibFrontier.Foundations.BooleanAnalysis.Majority
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Correlation Distillation Conjectures (`arXiv:2604.06590`)

This module defines the objects studied in *When Majority Fails: Tight Bounds for Correlation
Distillation Conjectures* (`arXiv:2604.06590`, Sections 1–3) on top of canonical
`Cslib` / `CslibFrontier` Boolean analysis carriers (`Cslib.BooleanFunction`, `Cslib.majority`,
`Cslib.BitString.signVal`, `Cslib.BitString.noiseStability`, `Cslib.BitString.IsUnate`,
`Cslib.BitString.IsPTF`, `Cslib.BitString.bernoulliAverage`, `Cslib.BitString.projectionAverage`).

## Main definitions

* `Papers.arxiv_2604_06590.IsUnbiased`: unbiased Boolean functions (`𝔼 x, signVal (f x) = 0`).
* `Papers.arxiv_2604_06590.erasureCorrelation`: the symmetric binary erasure source functional
  `Φ_p[f] = 𝔼_S 𝔼_{x_S} |𝔼_{x_{\bar{S}}} [f(x)]|` (`main.tex:174, 437`).
* `Papers.arxiv_2604_06590.sbesMarginalWeight`, `Papers.arxiv_2604_06590.sbesCondExp`:
  explicit `SBES_p` formulation over `ι → Option Bool` (`Table 1(b)`, `main.tex:148-160`).
* `Papers.arxiv_2604_06590.IsOptimalDecoder`: optimal `[-1, 1]`-valued erasure decoders `g⋆`.
* `Papers.arxiv_2604_06590.IsMajorityUpToSignFlips`: equivalence to `majority n` up to sign flips.
* `Papers.arxiv_2604_06590.disagreementSet`, `Papers.arxiv_2604_06590.disagreementProb`:
  `E_f` and `μ_f = Pr[f x ≠ Maj_n x]` (`main.tex:488`).
* `Papers.arxiv_2604_06590.boundaryPoint`, `Papers.arxiv_2604_06590.gopiCounterexample`:
  Gopi's counterexample `g_n` (`def:counter-exp`, `main.tex:246-252`).
* `Papers.arxiv_2604_06590.epsThreshold`, `Papers.arxiv_2604_06590.gammaThreshold`,
  `Papers.arxiv_2604_06590.gammaPrimeThreshold`: threshold functions `ε_n`, `γ_n`, `γ'_n`.
* `Papers.arxiv_2604_06590.MLSConjecture`, `Papers.arxiv_2604_06590.RefinedMLSConjecture`,
  `Papers.arxiv_2604_06590.NICDEConjecture`, `Papers.arxiv_2604_06590.RefinedNICDEConjecture`:
  the four correlation distillation conjectures (`main.tex:217-275`).

## Main results

* `Papers.arxiv_2604_06590.erasureCorrelation_eq_sbes`: equivalence of `erasureCorrelation` with
  the explicit `SBES_p` conditional-expectation definition over `ι → Option Bool`.
* `Papers.arxiv_2604_06590.noiseStability_comp_add`,
  `Papers.arxiv_2604_06590.erasureCorrelation_comp_add`,
  `Papers.arxiv_2604_06590.erasureCorrelation_not`: invariance under sign flips and negation.
* `Papers.arxiv_2604_06590.expect_mul_decoder_le_erasureCorrelation` and
  `Papers.arxiv_2604_06590.isOptimalDecoder_iff_eq_erasureCorrelation`: variational
  characterization of optimal decoders for `Φ_p[f]`.
-/

public section

namespace Papers.arxiv_2604_06590

open Cslib Cslib.BitString Finset
open scoped BigOperators

section GeneralCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A Boolean function `f : (ι → Bool) → Bool` is unbiased if its `±1`-valued expectation vanishes:
`𝔼 x, signVal (f x) = 0`. -/
def IsUnbiased (f : (ι → Bool) → Bool) : Prop :=
  𝔼 x, signVal (f x) = 0

/-- Characterization of unbiasedness as vanishing `±1`-valued expectation. -/
theorem isUnbiased_iff_expect_zero (f : (ι → Bool) → Bool) :
    IsUnbiased f ↔ 𝔼 x, signVal (f x) = 0 := by
  rfl

/-- Unbiased Boolean functions have zero `±1`-valued expectation. -/
theorem IsUnbiased.expect_signVal_eq_zero {f : (ι → Bool) → Bool} (hf : IsUnbiased f) :
    𝔼 x, signVal (f x) = 0 :=
  hf

/-- A Boolean function is unbiased iff it is balanced (`IsBalanced f`). -/
theorem isUnbiased_iff_isBalanced (f : (ι → Bool) → Bool) :
    IsUnbiased f ↔ IsBalanced f := by
  rw [IsUnbiased, Fintype.expect_eq_sum_div_card, div_eq_zero_iff]
  simp [sum_signVal_eq_zero_iff]

/-- Translating inputs by a sign-flip vector `a` preserves unbiasedness. -/
theorem isUnbiased_comp_add (f : (ι → Bool) → Bool) (a : ι → Bool) :
    IsUnbiased (fun x ↦ f (x + a)) ↔ IsUnbiased f := by
  simp only [IsUnbiased]
  rw [show (fun x ↦ signVal (f (x + a))) = (fun x ↦ signVal (f (a + x))) from
      funext fun x ↦ by rw [add_comm],
    Fintype.expect_add_left (fun x ↦ signVal (f x)) a]

/-- Negating the output of a Boolean function preserves unbiasedness. -/
theorem isUnbiased_not (f : (ι → Bool) → Bool) :
    IsUnbiased (fun x ↦ !f x) ↔ IsUnbiased f := by
  simp only [IsUnbiased, signVal_not, expect_neg_distrib, neg_eq_zero]

/-- An odd (self-dual) Boolean function `f (!x) = !f x` is unbiased. -/
theorem isUnbiased_of_selfDual {f : (ι → Bool) → Bool}
    (hf : ∀ x, f (fun i ↦ !x i) = !f x) : IsUnbiased f := by
  have h := Fintype.expect_comp_not (fun x ↦ signVal (f x))
  simp only [hf, signVal_not, expect_neg_distrib] at h
  rw [IsUnbiased]
  linarith

/-- On an odd number of bits, `majority n` is self-dual: `majority n (!x) = !majority n x`. -/
theorem majority_not_odd {n : ℕ} (hn : Odd n) (x : BitString n) :
    majority n (fun i ↦ !x i) = !majority n x := by
  obtain ⟨m, rfl⟩ := hn
  exact majority_not m x

/-- On an odd number of bits, `majority n` is unbiased. -/
theorem isUnbiased_majority {n : ℕ} (hn : Odd n) : IsUnbiased (majority n) :=
  isUnbiased_of_selfDual (majority_not_odd hn)

/-! ### Noise stability invariances and subset representation -/

/-- Translating inputs by a sign-flip mask `a` preserves the noise operator `T_ρ`. -/
theorem noiseOp_comp_add (ρ : ℝ) (f : (ι → Bool) → ℝ) (a x : ι → Bool) :
    noiseOp ρ (fun y ↦ f (y + a)) x = noiseOp ρ f (x + a) := by
  simp only [noiseOp]
  congr 1
  funext P
  rw [add_right_comm]

/-- Translating inputs by a sign-flip mask `a` preserves noise stability `Stab_ρ`. -/
theorem noiseStability_comp_add (ρ : ℝ) (f : (ι → Bool) → ℝ) (a : ι → Bool) :
    noiseStability ρ (fun x ↦ f (x + a)) = noiseStability ρ f := by
  simp only [noiseStability, noiseOp_comp_add]
  have h := Fintype.expect_add_left (fun y ↦ f y * noiseOp ρ f y) a
  simpa only [add_comm a] using h

/-- Negating a real function preserves its noise stability `Stab_ρ`. -/
theorem noiseStability_neg (ρ : ℝ) (f : (ι → Bool) → ℝ) :
    noiseStability ρ (fun x ↦ -f x) = noiseStability ρ f := by
  have h : (fun x ↦ -f x) = (fun x ↦ (-1 : ℝ) * f x) := funext fun x ↦ by ring
  simp only [noiseStability, h, noiseOp_const_mul]
  refine expect_congr rfl fun x _ ↦ by ring

/-- Noise stability at `ρ = 1 - 2 q` equals the Bernoulli average over flip masks `P` of
`𝔼_x [f x * f (x + P)]`. -/
theorem noiseStability_eq_bernoulliAverage_expect (q : ℝ) (f : (ι → Bool) → ℝ) :
    noiseStability (1 - 2 * q) f = bernoulliAverage q fun P ↦ 𝔼 x, f x * f (x + P) := by
  rw [noiseStability]
  simp only [noiseOp, show (1 - (1 - 2 * q)) / 2 = q by ring, ← bernoulliAverage_const_mul]
  exact (bernoulliAverage_expect_comm univ q fun P x ↦ f x * f (x + P)).symm

omit [Fintype ι] in
/-- Adding the indicator mask of a finite set `S` equals `flipOn S`. -/
theorem add_indicator_eq_flipOn (S : Finset ι) (x : ι → Bool) :
    x + (fun i ↦ decide (i ∈ S)) = flipOn S x := by
  funext i
  change (x i ^^ decide (i ∈ S)) = if i ∈ S then !x i else x i
  by_cases hi : i ∈ S <;> simp [hi]

/-- A mask `P : ι → Bool` is the indicator of its true-coordinate set `{i | P i = true}`. -/
theorem mask_eq_decide_mem_filter (P : ι → Bool) :
    (fun i ↦ decide (i ∈ univ.filter fun j ↦ P j = true)) = P := by
  funext i
  cases h : P i <;> simp [h]

/-- Grouping a `bernoulliAverage` over masks `P : ι → Bool` by their cardinality `k = weight P`
and corresponding subsets `S ∈ powersetCard k univ`. -/
theorem bernoulliAverage_eq_sum_powersetCard (q : ℝ) (h : Finset ι → ℝ) :
    bernoulliAverage q (fun P ↦ h (univ.filter fun i ↦ P i = true)) =
      ∑ k ∈ range (Fintype.card ι + 1),
        q ^ k * (1 - q) ^ (Fintype.card ι - k) * ∑ S ∈ univ.powersetCard k, h S := by
  rw [bernoulliAverage, ← sum_fiberwise_of_maps_to (g := weight)
    (t := range (Fintype.card ι + 1)) (fun P _ ↦ mem_range.2 (Nat.lt_succ_of_le (weight_le P)))]
  refine sum_congr rfl fun k _ ↦ ?_
  have hw : ∀ P ∈ univ.filter (fun P : ι → Bool ↦ weight P = k),
      bernoulliWeight q P * h (univ.filter fun i ↦ P i = true) =
        q ^ k * (1 - q) ^ (Fintype.card ι - k) * h (univ.filter fun i ↦ P i = true) := by
    intro P hP
    rw [bernoulliWeight_eq_pow_mul_pow, (mem_filter.1 hP).2]
  rw [sum_congr rfl hw, ← mul_sum]
  congr 1
  refine sum_nbij' (fun P ↦ univ.filter fun i ↦ P i = true)
    (fun S i ↦ decide (i ∈ S)) ?_ ?_ ?_ ?_ ?_
  · intro P hP
    exact mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hP).2⟩
  · intro S hS
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [← (mem_powersetCard.1 hS).2, weight]
    congr 1
    ext i
    simp
  · intro P _
    exact mask_eq_decide_mem_filter P
  · intro S _
    ext i
    simp
  · intro P _
    rfl

/-! ### Symmetric binary erasure source (`SBES_p`) and `Φ_p[f]` -/

/-- The symmetric binary erasure source correlation distillation functional (`main.tex:174, 437`):
`Φ_p[f] = 𝔼_{S ~ Ber(p)^ι} 𝔼_{x_S} |𝔼_{x_{\bar{S}}} [signVal (f x)]|`. -/
noncomputable def erasureCorrelation (p : ℝ) (f : (ι → Bool) → Bool) : ℝ :=
  bernoulliAverage p fun s ↦ 𝔼 x, |projectionAverage (fun y ↦ signVal (f y)) s x|

/-- Characterization of `erasureCorrelation` as a `bernoulliAverage` over revealed masks `s`. -/
theorem erasureCorrelation_eq_bernoulliAverage (p : ℝ) (f : (ι → Bool) → Bool) :
    erasureCorrelation p f =
      bernoulliAverage p fun s ↦ 𝔼 x, |projectionAverage (fun y ↦ signVal (f y)) s x| := by
  rfl

/-- Marginal probability weight of an erasure string `y : ι → Option Bool` under `SBES_p^{⊗ ι}`
(`Table 1(b)`, `main.tex:148-160`), where `some b` is an un-erased bit (probability `p / 2` each)
and `none` is the erasure symbol `⋆` (probability `1 - p`). -/
noncomputable def sbesMarginalWeight (p : ℝ) (y : ι → Option Bool) : ℝ :=
  ∏ i, match y i with
    | some _ => p / 2
    | none => 1 - p

/-- Conditional expectation `𝔼[signVal (f x) | y]` under `SBES_p^{⊗ ι}` given observed string
`y : ι → Option Bool`. -/
noncomputable def sbesCondExp (f : (ι → Bool) → Bool) (y : ι → Option Bool) : ℝ :=
  projectionAverage (fun x ↦ signVal (f x)) (fun i ↦ (y i).isSome) (fun i ↦ (y i).getD false)

/-- Equivalence between `erasureCorrelation p f` and the explicit `SBES_p^{⊗ ι}` expectation
`∑_y Pr[Y = y] * |𝔼[f(X) | Y = y]|` (`main.tex:174, 437`). -/
theorem erasureCorrelation_eq_sbes (p : ℝ) (f : (ι → Bool) → Bool) :
    erasureCorrelation p f = ∑ y : ι → Option Bool, sbesMarginalWeight p y * |sbesCondExp f y| := by
  let enc : (Σ s : ι → Bool, ({i // s i = true} → Bool)) ≃ (ι → Option Bool) :=
    { toFun := fun ⟨s, z⟩ i ↦ if h : s i = true then some (z ⟨i, h⟩) else none
      invFun := fun y ↦ ⟨fun i ↦ (y i).isSome, fun i ↦ (y i.1).get (by simpa using i.2)⟩
      left_inv := fun ⟨s, z⟩ ↦ by
        have hsi (i : ι) : (if h : s i = true then some (z ⟨i, h⟩) else none).isSome = s i := by
          by_cases h : s i = true <;> simp [h]
        have hs : (fun i ↦ (if h : s i = true then some (z ⟨i, h⟩) else none).isSome) = s :=
          funext hsi
        refine Sigma.ext hs ?_
        refine Function.hfunext (by dsimp only; simp_rw [hsi]) fun a b hab ↦ ?_
        have hval : a.1 = b.1 := by
          cases a with
          | mk i hi =>
            cases b with
            | mk j hj =>
              have hsub : ∀ {p q : ι → Prop} (hpq : p = q) (x : Subtype p) (y : Subtype q),
                  HEq x y → x.1 = y.1 := by
                rintro p _ rfl x _ rfl; rfl
              exact hsub (funext fun k ↦ by dsimp only; rw [hsi k]) ⟨i, hi⟩ ⟨j, hj⟩ hab
        have hbi : s a.1 = true := hval ▸ b.2
        have h1 : (if h : s a.1 = true then some (z ⟨a.1, h⟩) else none).get (by simpa using a.2) =
            z ⟨a.1, hbi⟩ := by
          simp [hbi]
        have h2 : (⟨a.1, hbi⟩ : {i // s i = true}) = b := Subtype.ext hval
        exact heq_of_eq (h1.trans (congrArg z h2))
      right_inv := fun y ↦ funext fun i ↦ by cases hy : y i <;> simp [hy] }
  rw [← Fintype.sum_equiv enc _ _ fun _ ↦ rfl, Fintype.sum_sigma, erasureCorrelation,
    bernoulliAverage]
  refine sum_congr rfl fun s _ ↦ ?_
  have hcond (z : {i // s i = true} → Bool) :
      sbesCondExp f (enc ⟨s, z⟩) = coordinateMarginal (fun x ↦ signVal (f x)) s z := by
    rw [sbesCondExp, projectionAverage_eq_coordinateMarginal,
      coordinateMarginal_eq_expect_completePattern, coordinateMarginal_eq_expect_completePattern]
    refine expect_congr rfl fun x _ ↦ congrArg (fun u ↦ signVal (f u)) (funext fun i ↦ ?_)
    by_cases h : s i = true <;> simp [enc, completePattern, h]
  have hwt (z : {i // s i = true} → Bool) :
      sbesMarginalWeight p (enc ⟨s, z⟩) =
        bernoulliWeight p s / (2 : ℝ) ^ Fintype.card {i // s i = true} := by
    rw [sbesMarginalWeight, bernoulliWeight]
    have hprod :
        ∏ i, (match enc ⟨s, z⟩ i with | some _ => p / 2 | none => 1 - p) =
          ∏ i, ((if s i = true then p else 1 - p) / (if s i = true then (2 : ℝ) else 1)) := by
      refine prod_congr rfl fun i _ ↦ ?_
      by_cases h : s i = true <;> simp [enc, h]
    rw [hprod, prod_div_distrib]
    congr 1
    rw [prod_ite, prod_const_one, mul_one, prod_const, Fintype.card_subtype]
  simp_rw [hcond, hwt, div_mul_eq_mul_div, ← sum_div, ← mul_sum, expect_comp_projectionAverage,
    Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow,
    Nat.cast_ofNat]
  ring

/-- `projectionAverage` commutes with translating inputs by a sign-flip vector `a`. -/
theorem projectionAverage_comp_add (f : (ι → Bool) → ℝ) (a s x : ι → Bool) :
    projectionAverage (fun y ↦ f (y + a)) s x = projectionAverage f s (x + a) := by
  simp only [projectionAverage]
  have hres (y : ι → Bool) : resample s y x + a = resample s (y + a) (x + a) := by
    funext i
    change ((if s i = true then x i else y i) ^^ a i) =
      if s i = true then (x i ^^ a i) else (y i ^^ a i)
    cases s i <;> rfl
  simp_rw [hres]
  have h := Fintype.expect_add_left (fun y ↦ f (resample s y (x + a))) a
  simpa only [add_comm a] using h

/-- Translating inputs by a sign-flip vector `a` preserves `erasureCorrelation`. -/
theorem erasureCorrelation_comp_add (p : ℝ) (f : (ι → Bool) → Bool) (a : ι → Bool) :
    erasureCorrelation p (fun x ↦ f (x + a)) = erasureCorrelation p f := by
  simp only [erasureCorrelation]
  congr 1
  funext s
  have hp (x : ι → Bool) :
      projectionAverage (fun y ↦ signVal (f (y + a))) s x =
        projectionAverage (fun y ↦ signVal (f y)) s (x + a) :=
    projectionAverage_comp_add (fun y ↦ signVal (f y)) a s x
  simp_rw [hp]
  have h := Fintype.expect_add_left
    (fun x ↦ |projectionAverage (fun y ↦ signVal (f y)) s x|) a
  simpa only [add_comm a] using h

/-- Negating the output preserves `erasureCorrelation`. -/
theorem erasureCorrelation_not (p : ℝ) (f : (ι → Bool) → Bool) :
    erasureCorrelation p (fun x ↦ !f x) = erasureCorrelation p f := by
  simp only [erasureCorrelation]
  congr 1
  funext s
  refine expect_congr rfl fun x _ ↦ ?_
  have hneg : projectionAverage (fun y ↦ signVal (!f y)) s x =
      -projectionAverage (fun y ↦ signVal (f y)) s x := by
    simp only [projectionAverage, signVal_not, expect_neg_distrib]
  rw [hneg, abs_neg]

/-- Permuting the coordinates preserves `erasureCorrelation`. -/
theorem erasureCorrelation_comp_equiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (p : ℝ) (f : (κ → Bool) → Bool) :
    erasureCorrelation p (fun x ↦ f (fun j ↦ x (e.symm j))) = erasureCorrelation p f := by
  simp only [erasureCorrelation]
  rw [← bernoulliAverage_reindex e p]
  congr 1
  funext s
  simp_rw [projectionAverage_reindex e (fun y ↦ signVal (f y))]
  exact Fintype.expect_comp_arrowCongr e
    (fun y ↦ |projectionAverage (fun z ↦ signVal (f z)) (fun j ↦ s (e.symm j)) y|)

/-- `erasureCorrelation` vanishes at `p = 0` for any unbiased Boolean function. -/
theorem erasureCorrelation_zero_of_isUnbiased {f : (ι → Bool) → Bool} (hf : IsUnbiased f) :
    erasureCorrelation 0 f = 0 := by
  rw [erasureCorrelation, bernoulliAverage_zero]
  have h0 (x : ι → Bool) : projectionAverage (fun y ↦ signVal (f y)) (fun _ ↦ false) x = 0 := by
    simpa only [IsUnbiased, projectionAverage, resample_false] using hf
  simp [h0]

/-- A decoder `g s x` depends only on the coordinates of `x` selected by `s`, takes values in
`[-1, 1]`, and achieves `|𝔼[f(x) | x_S]|` pointwise for every mask `s` and assignment `x`. -/
structure IsOptimalDecoder (f : (ι → Bool) → Bool)
    (g : (ι → Bool) → (ι → Bool) → ℝ) : Prop where
  /-- `g s` depends only on coordinates where `s i = true`. -/
  depends_on : ∀ s x y, (∀ i, s i = true → x i = y i) → g s x = g s y
  /-- `g s x` takes values in `[-1, 1]`. -/
  abs_le_one : ∀ s x, |g s x| ≤ 1
  /-- `g s x` achieves `|𝔼[f(x) | x_S]|` pointwise for every mask `s` and assignment `x`. -/
  mul_projectionAverage_eq_abs : ∀ s x,
    g s x * projectionAverage (fun y ↦ signVal (f y)) s x =
      |projectionAverage (fun y ↦ signVal (f y)) s x|

/-- If `g s` depends only on the coordinates selected by `s`, then `𝔼_x [f(x) g(s, x)]` equals
`𝔼_x [projectionAverage f s x * g(s, x)]`. -/
theorem expect_mul_eq_expect_projectionAverage_mul (f : (ι → Bool) → ℝ)
    (g : (ι → Bool) → (ι → Bool) → ℝ)
    (hdep : ∀ s x y, (∀ i, s i = true → x i = y i) → g s x = g s y) (s : ι → Bool) :
    𝔼 x, f x * g s x = 𝔼 x, projectionAverage f s x * g s x := by
  have h1 : 𝔼 x, f x * g s x = 𝔼 x, 𝔼 y, f (resample s y x) * g s (resample s y x) := by
    rw [← expect_resample (fun z ↦ f z * g s z) (fun i ↦ !s i)]
    refine expect_congr rfl fun x _ ↦ expect_congr rfl fun y _ ↦ ?_
    rw [resample_not]
  rw [h1]
  refine expect_congr rfl fun x _ ↦ ?_
  have hgs (y : ι → Bool) : g s (resample s y x) = g s x :=
    hdep s _ _ fun i hi ↦ by simp [resample, hi]
  simp_rw [hgs, ← expect_mul, projectionAverage]

/-- Any `[-1, 1]`-valued decoder `g` depending only on the un-erased coordinates achieves
correlation at most `erasureCorrelation p f` for `0 ≤ p ≤ 1`. -/
theorem expect_mul_decoder_le_erasureCorrelation {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : (ι → Bool) → Bool) (g : (ι → Bool) → (ι → Bool) → ℝ)
    (hdep : ∀ s x y, (∀ i, s i = true → x i = y i) → g s x = g s y)
    (hbdd : ∀ s x, |g s x| ≤ 1) :
    bernoulliAverage p (fun s ↦ 𝔼 x, signVal (f x) * g s x) ≤ erasureCorrelation p f := by
  rw [erasureCorrelation]
  refine bernoulliAverage_mono hp0 hp1 fun s ↦ ?_
  rw [expect_mul_eq_expect_projectionAverage_mul _ g hdep s]
  refine expect_le_expect fun x _ ↦ ?_
  calc projectionAverage (fun y ↦ signVal (f y)) s x * g s x
      ≤ |projectionAverage (fun y ↦ signVal (f y)) s x * g s x| := le_abs_self _
    _ = |projectionAverage (fun y ↦ signVal (f y)) s x| * |g s x| := abs_mul _ _
    _ ≤ |projectionAverage (fun y ↦ signVal (f y)) s x| * 1 :=
        mul_le_mul_of_nonneg_left (hbdd s x) (abs_nonneg _)
    _ = |projectionAverage (fun y ↦ signVal (f y)) s x| := mul_one _

/-- For `0 < p < 1`, a valid `[-1, 1]`-valued decoder achieves correlation `erasureCorrelation p f`
iff it satisfies `IsOptimalDecoder f g`. -/
theorem isOptimalDecoder_iff_eq_erasureCorrelation {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : (ι → Bool) → Bool) (g : (ι → Bool) → (ι → Bool) → ℝ)
    (hdep : ∀ s x y, (∀ i, s i = true → x i = y i) → g s x = g s y)
    (hbdd : ∀ s x, |g s x| ≤ 1) :
    IsOptimalDecoder f g ↔
      bernoulliAverage p (fun s ↦ 𝔼 x, signVal (f x) * g s x) = erasureCorrelation p f := by
  constructor
  · rintro ⟨_, _, hopt⟩
    rw [erasureCorrelation]
    congr 1
    funext s
    rw [expect_mul_eq_expect_projectionAverage_mul _ g hdep s]
    refine expect_congr rfl fun x _ ↦ ?_
    rw [mul_comm, hopt s x]
  · intro heq
    refine ⟨hdep, hbdd, fun s x ↦ ?_⟩
    have hdiff :
        bernoulliAverage p (fun t ↦ 𝔼 z,
          (|projectionAverage (fun y ↦ signVal (f y)) t z| -
            g t z * projectionAverage (fun y ↦ signVal (f y)) t z)) = 0 := by
      simp_rw [expect_sub_distrib, bernoulliAverage_sub]
      have hlhs :
          bernoulliAverage p (fun t ↦ 𝔼 z, g t z * projectionAverage (fun y ↦ signVal (f y)) t z) =
            bernoulliAverage p (fun t ↦ 𝔼 z, signVal (f z) * g t z) := by
        congr 1
        funext t
        rw [expect_mul_eq_expect_projectionAverage_mul _ g hdep t]
        exact expect_congr rfl fun z _ ↦ mul_comm _ _
      rw [hlhs, heq, erasureCorrelation, sub_self]
    have hpt_nonneg (t z : ι → Bool) :
        0 ≤ |projectionAverage (fun y ↦ signVal (f y)) t z| -
          g t z * projectionAverage (fun y ↦ signVal (f y)) t z := by
      have h1 : g t z * projectionAverage (fun y ↦ signVal (f y)) t z ≤
          |g t z * projectionAverage (fun y ↦ signVal (f y)) t z| := le_abs_self _
      rw [abs_mul] at h1
      have h2 := mul_le_mul_of_nonneg_right (hbdd t z) (abs_nonneg (projectionAverage
        (fun y ↦ signVal (f y)) t z))
      linarith
    have hterm_zero :
        bernoulliWeight p s * 𝔼 z,
          (|projectionAverage (fun y ↦ signVal (f y)) s z| -
            g s z * projectionAverage (fun y ↦ signVal (f y)) s z) = 0 := by
      rw [bernoulliAverage] at hdiff
      exact (sum_eq_zero_iff_of_nonneg fun t _ ↦
        mul_nonneg (bernoulliWeight_pos hp0 hp1 t).le
          (expect_nonneg fun z _ ↦ hpt_nonneg t z)).1 hdiff s (mem_univ s)
    have hexp_zero :
        𝔼 z, (|projectionAverage (fun y ↦ signVal (f y)) s z| -
          g s z * projectionAverage (fun y ↦ signVal (f y)) s z) = 0 :=
      (mul_eq_zero.1 hterm_zero).resolve_left (bernoulliWeight_pos hp0 hp1 s).ne'
    have hx := (expect_eq_zero_iff_of_nonneg fun z _ ↦ hpt_nonneg s z).1 hexp_zero x (mem_univ x)
    linarith

/-- On a `Fin n`-cube, `f` equals `majority n` up to input coordinate sign flips (and equivalently
up to output negation as well when `n` is odd, since `majority n` is self-dual). -/
@[expose] def IsMajorityUpToSignFlips {n : ℕ} (f : BooleanFunction n) : Prop :=
  ∃ a : BitString n, f = fun x ↦ majority n (x + a)

/-- Negated majority up to input sign flips is still `IsMajorityUpToSignFlips` for odd `n`. -/
theorem isMajorityUpToSignFlips_of_not {n : ℕ} (hn : Odd n) {f : BooleanFunction n}
    (hf : ∃ a : BitString n, f = fun x ↦ !majority n (x + a)) :
    IsMajorityUpToSignFlips f := by
  obtain ⟨a, rfl⟩ := hf
  refine ⟨fun i ↦ !a i, funext fun x ↦ ?_⟩
  rw [← majority_not_odd hn]
  congr 1
  funext i
  change (!(x i ^^ a i)) = (x i ^^ !a i)
  cases x i <;> cases a i <;> rfl

/-- Translating inputs preserves `IsMajorityUpToSignFlips`. -/
theorem isMajorityUpToSignFlips_comp_add {n : ℕ} (f : BooleanFunction n) (b : BitString n) :
    IsMajorityUpToSignFlips (fun x ↦ f (x + b)) ↔ IsMajorityUpToSignFlips f := by
  constructor
  · rintro ⟨a, h⟩
    refine ⟨b + a, funext fun x ↦ ?_⟩
    have hx := congrFun h (x + b)
    have hxb : x + b + b = x := by
      funext i
      change ((x i ^^ b i) ^^ b i) = x i
      cases x i <;> cases b i <;> rfl
    simpa only [hxb, add_assoc] using hx
  · rintro ⟨a, rfl⟩
    exact ⟨b + a, funext fun x ↦ by dsimp only; rw [add_assoc]⟩

end GeneralCube

section PaperObjects

/-! ### Disagreement with majority, Gopi's counterexample, thresholds, and conjectures -/

/-- The disagreement set `E_f = {x ∈ {0, 1}^n | f x ≠ majority n x}` (`main.tex:488`). -/
def disagreementSet {n : ℕ} (f : BooleanFunction n) : Finset (BitString n) :=
  univ.filter fun x ↦ f x ≠ majority n x

/-- The disagreement fraction `μ_f = Pr_x[f x ≠ majority n x]` (`main.tex:488`). -/
noncomputable def disagreementProb {n : ℕ} (f : BooleanFunction n) : ℝ :=
  𝔼 x : BitString n, if f x ≠ majority n x then 1 else 0

/-- Expectation expression for `disagreementProb`. -/
theorem disagreementProb_eq_expect {n : ℕ} (f : BooleanFunction n) :
    disagreementProb f = 𝔼 x : BitString n, if f x ≠ majority n x then 1 else 0 := by
  rfl

/-- The disagreement probability is nonnegative. -/
theorem disagreementProb_nonneg {n : ℕ} (f : BooleanFunction n) :
    0 ≤ disagreementProb f :=
  expect_nonneg fun _ _ ↦ by split_ifs <;> norm_num

/-- The disagreement probability equals `|E_f| / 2^n`. -/
theorem disagreementProb_eq_card_div {n : ℕ} (f : BooleanFunction n) :
    disagreementProb f = (disagreementSet f).card / (2 : ℝ) ^ n := by
  rw [disagreementProb, Fintype.expect_eq_sum_div_card, sum_boole, disagreementSet,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]

/-- The disagreement probability is strictly positive iff `f ≠ majority n`. -/
theorem disagreementProb_pos_iff {n : ℕ} (f : BooleanFunction n) :
    0 < disagreementProb f ↔ f ≠ majority n := by
  rw [disagreementProb_eq_card_div, div_pos_iff_of_pos_right (by positivity), Nat.cast_pos,
    card_pos, disagreementSet]
  constructor
  · rintro ⟨x, hx⟩ h
    exact (mem_filter.1 hx).2 (congrFun h x)
  · intro h
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply h
    funext x
    by_contra hx
    have : x ∈ univ.filter fun y ↦ f y ≠ majority n y := mem_filter.2 ⟨mem_univ x, hx⟩
    rw [hne] at this
    exact notMem_empty x this

/-- The distinguished boundary vector `e = 1_A ∘ (-1_B)` (`main.tex:246`): `false` (sign `+1`)
on `A = {0, ..., ⌊n/2⌋}` and `true` (sign `-1`) on `B = {⌊n/2⌋ + 1, ..., n - 1}`. -/
def boundaryPoint (n : ℕ) : BitString n :=
  fun i ↦ decide (n / 2 < i.val)

/-- Coordinate evaluation of `boundaryPoint`. -/
theorem boundaryPoint_apply (n : ℕ) (i : Fin n) :
    boundaryPoint n i = decide (n / 2 < i.val) := by
  rfl

/-- Gopi's counterexample `g_n` (`def:counter-exp`, `main.tex:247-252`), obtained from `majority n`
by negating its values at `boundaryPoint n` and its antipode. -/
def gopiCounterexample (n : ℕ) : BooleanFunction n :=
  fun x ↦ if x = boundaryPoint n ∨ x = (fun i ↦ !(boundaryPoint n i))
    then !majority n x else majority n x

/-- Pointwise evaluation of `gopiCounterexample`. -/
theorem gopiCounterexample_apply (n : ℕ) (x : BitString n) :
    gopiCounterexample n x =
      if x = boundaryPoint n ∨ x = (fun i ↦ !(boundaryPoint n i))
      then !majority n x else majority n x := by
  rfl

/-- Value of `gopiCounterexample n` at `boundaryPoint n`. -/
theorem gopiCounterexample_boundaryPoint (n : ℕ) :
    gopiCounterexample n (boundaryPoint n) = !majority n (boundaryPoint n) := by
  simp [gopiCounterexample]

/-- Value of `gopiCounterexample n` at the antipode of `boundaryPoint n`. -/
theorem gopiCounterexample_not_boundaryPoint (n : ℕ) :
    gopiCounterexample n (fun i ↦ !(boundaryPoint n i)) =
      !majority n (fun i ↦ !(boundaryPoint n i)) := by
  simp [gopiCounterexample]

/-- Value of `gopiCounterexample n` away from `±boundaryPoint n`. -/
theorem gopiCounterexample_of_ne {n : ℕ} {x : BitString n}
    (h1 : x ≠ boundaryPoint n) (h2 : x ≠ fun i ↦ !(boundaryPoint n i)) :
    gopiCounterexample n x = majority n x := by
  simp [gopiCounterexample, h1, h2]

/-- The negative-result noise threshold `ε_n = 4 / ((n - 3)^2 + 6)` (`thm:main-counterexample`). -/
noncomputable def epsThreshold (n : ℕ) : ℝ :=
  4 / (((n : ℝ) - 3) ^ 2 + 6)

/-- Formula for `epsThreshold`. -/
theorem epsThreshold_val (n : ℕ) : epsThreshold n = 4 / (((n : ℝ) - 3) ^ 2 + 6) := by
  rfl

/-- The positive-result noise threshold `γ_n = 4 / ((n + 7)(n - 1))` (`thm:main-example`). -/
noncomputable def gammaThreshold (n : ℕ) : ℝ :=
  4 / (((n : ℝ) + 7) * ((n : ℝ) - 1))

/-- Formula for `gammaThreshold`. -/
theorem gammaThreshold_val (n : ℕ) : gammaThreshold n = 4 / (((n : ℝ) + 7) * ((n : ℝ) - 1)) := by
  rfl

/-- The general unbiased erasure threshold `γ'_n = 2 / ((n + 2)(n - 1))` (`thm:main-example`). -/
noncomputable def gammaPrimeThreshold (n : ℕ) : ℝ :=
  2 / (((n : ℝ) + 2) * ((n : ℝ) - 1))

/-- Formula for `gammaPrimeThreshold`. -/
theorem gammaPrimeThreshold_val (n : ℕ) :
    gammaPrimeThreshold n = 2 / (((n : ℝ) + 2) * ((n : ℝ) - 1)) := by
  rfl

/-- The original **Majority is Least Stable (MLS)** conjecture (Benjamini–Kalai–Schramm 1999,
`main.tex:242-244`): for every odd `n`, unbiased LTF `f`, and `ρ ∈ [0, 1]`,
`Stab_ρ[majority n] ≤ Stab_ρ[f]`. -/
def MLSConjecture : Prop :=
  ∀ (n : ℕ), Odd n → ∀ (f : BooleanFunction n), IsUnbiased f → IsPTF 1 f →
    ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
      noiseStability ρ (fun x ↦ signVal (majority n x)) ≤
        noiseStability ρ (fun x ↦ signVal (f x))

/-- Characterization of `MLSConjecture`. -/
theorem mlsConjecture_iff :
    MLSConjecture ↔
      ∀ (n : ℕ), Odd n → ∀ (f : BooleanFunction n), IsUnbiased f → IsPTF 1 f →
        ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
          noiseStability ρ (fun x ↦ signVal (majority n x)) ≤
            noiseStability ρ (fun x ↦ signVal (f x)) := by
  rfl

/-- The **Refined MLS** conjecture (Gopi 2013, `conj:mils-refined`, `main.tex:217-219`): for every
`ρ ∈ (0, 1)`, odd `n`, and unbiased LTF `f`, `Stab_ρ[f] ≥ (2 / π) * arcsin ρ`. -/
def RefinedMLSConjecture : Prop :=
  ∀ (ρ : ℝ), 0 < ρ → ρ < 1 → ∀ (n : ℕ), Odd n →
    ∀ (f : BooleanFunction n), IsUnbiased f → IsPTF 1 f →
      (2 / Real.pi) * Real.arcsin ρ ≤ noiseStability ρ (fun x ↦ signVal (f x))

/-- Characterization of `RefinedMLSConjecture`. -/
theorem refinedMLSConjecture_iff :
    RefinedMLSConjecture ↔
      ∀ (ρ : ℝ), 0 < ρ → ρ < 1 → ∀ (n : ℕ), Odd n →
        ∀ (f : BooleanFunction n), IsUnbiased f → IsPTF 1 f →
          (2 / Real.pi) * Real.arcsin ρ ≤ noiseStability ρ (fun x ↦ signVal (f x)) := by
  rfl

/-- The original **NICD for Erasures (NICD-E)** conjecture (Yang 2003, O'Donnell 2012,
`main.tex:273-275`): for every odd `n`, unbiased `f`, and `p ∈ (0, 1/2)`,
`Φ_p[f] ≤ Φ_p[majority n]`. -/
def NICDEConjecture : Prop :=
  ∀ (n : ℕ), Odd n → ∀ (f : BooleanFunction n), IsUnbiased f →
    ∀ p : ℝ, 0 < p → p < 1 / 2 →
      erasureCorrelation p f ≤ erasureCorrelation p (majority n)

/-- Characterization of `NICDEConjecture`. -/
theorem nicdeConjecture_iff :
    NICDEConjecture ↔
      ∀ (n : ℕ), Odd n → ∀ (f : BooleanFunction n), IsUnbiased f →
        ∀ p : ℝ, 0 < p → p < 1 / 2 →
          erasureCorrelation p f ≤ erasureCorrelation p (majority n) := by
  rfl

/-- The **Refined NICD-E** conjecture (`conj:nicd-erasures-refined`, `main.tex:230-232`): for every
`p ∈ (0, 1/2)`, odd `n`, and unbiased `f`, `Φ_p[f] ≤ (2 / π) * arcsin (√p)`. -/
def RefinedNICDEConjecture : Prop :=
  ∀ (p : ℝ), 0 < p → p < 1 / 2 → ∀ (n : ℕ), Odd n →
    ∀ (f : BooleanFunction n), IsUnbiased f →
      erasureCorrelation p f ≤ (2 / Real.pi) * Real.arcsin (Real.sqrt p)

/-- Characterization of `RefinedNICDEConjecture`. -/
theorem refinedNICDEConjecture_iff :
    RefinedNICDEConjecture ↔
      ∀ (p : ℝ), 0 < p → p < 1 / 2 → ∀ (n : ℕ), Odd n →
        ∀ (f : BooleanFunction n), IsUnbiased f →
          erasureCorrelation p f ≤ (2 / Real.pi) * Real.arcsin (Real.sqrt p) := by
  rfl

end PaperObjects

end Papers.arxiv_2604_06590
