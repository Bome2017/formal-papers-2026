module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Alvarez Cruz, E. A. Alvarez Gutierrez,
   "A generalized monoid of infinite words: asymptotic prefix-suffix quotients and algebraic
   structure", arXiv:2608.20444v1, https://arxiv.org/abs/2608.20444. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2608_20444.Defs

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserSchoenfeldBounds
import PaperLib.NumberTheory.ExplicitPrimeBounds.Hanson
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Admissible Scales, Scaled Word Monoids, and Subsequential Asymptotics (`arXiv:2608.20444v1`)

This module formalizes general asymptotic scale functions on `(0, 1]`, `φ`-equivalence of moderate
word nets, the associated hierarchy of scaled generalized word monoids `widetilde(Σ^*)_φ`,
dyadic, prime, and Fibonacci subsequential scales, polynomial and exponential scales, and
scale-dependent unary idempotents (`arXiv:2608.20444v1`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.20444».logScale`, `Papers.«arxiv-2608.20444».IsAdmissibleScale`,
  `Papers.«arxiv-2608.20444».not_exists_monotone_pos_unbounded_Ioc01`,
  `Papers.«arxiv-2608.20444».logScale_one_eq_zero`: the canonical logarithmic scale
  `log₂(1 / ε)`, repaired admissible scale predicate, and boundary disproofs on `(0, 1]`.
* `Papers.«arxiv-2608.20444».ScaleWordEquiv`, `Papers.«arxiv-2608.20444».scaleWordCon`,
  `Papers.«arxiv-2608.20444».ScaledGeneralizedWordMonoid`,
  `Papers.«arxiv-2608.20444».mkScaledGeneralizedWord`,
  `Papers.«arxiv-2608.20444».scaledLogScaleMulEquiv`: `φ`-equivalence of moderate word nets, the
  associated multiplicative congruence and `StarMul` quotient monoid, and the canonical isomorphism
  at `logScale` with `GeneralizedWordMonoid`.
* `Papers.«arxiv-2608.20444».scaleWordEquiv_of_isBigO`,
  `Papers.«arxiv-2608.20444».scaleWordEquiv_eq_of_isBigO_symm`,
  `Papers.«arxiv-2608.20444».scaleQuotientMulEquiv`,
  `Papers.«arxiv-2608.20444».scaleWordEquiv_le_of_isLittleO`,
  `Papers.«arxiv-2608.20444».scaleQuotientHom`: monotonicity of `φ`-equivalence under asymptotic
  domination and the induced quotient homomorphisms and isomorphisms.
* `Papers.«arxiv-2608.20444».natRecipIoc01`, `Papers.«arxiv-2608.20444».logScale_dyadic`,
  `Papers.«arxiv-2608.20444».nth_prime_isEquivalent_mul_log`,
  `Papers.«arxiv-2608.20444».logScale_nth_prime_isEquivalent`,
  `Papers.«arxiv-2608.20444».tendsto_fib_div_goldenRatio_pow`,
  `Papers.«arxiv-2608.20444».not_fib_isEquivalent_goldenRatio_pow`,
  `Papers.«arxiv-2608.20444».fib_isEquivalent_goldenRatio_pow_div_sqrt_five`,
  `Papers.«arxiv-2608.20444».logb_two_fib_isEquivalent`: natural reciprocal sampling `ε = 1 / n`
  and effective dyadic, prime, and Fibonacci subsequential scales.
* `Papers.«arxiv-2608.20444».polyScale`, `Papers.«arxiv-2608.20444».expScale`,
  `Papers.«arxiv-2608.20444».scaleWordEquiv_polyScale_strictly_finer_logScale`,
  `Papers.«arxiv-2608.20444».scaleWordEquiv_expScale_strictly_finer_polyScale`,
  `Papers.«arxiv-2608.20444».isIdempotentElem_mkScaledGeneralizedWord_unary_iff`: polynomial and
  exponential scales, strict fineness of the scale hierarchy, and the asymptotic ratio criterion
  for unary idempotents.

## Source correspondence

* `\label{rem:scale_dependence}` — scale dependence of asymptotic equivalence, `polyScale`, and
  `not_scaleWordEquiv_polyScale_logWindow_double`.
* `\label{sec:scales}` — `logScale`, `IsAdmissibleScale`, `ScaleWordEquiv`, `scaleWordCon`,
  `ScaledGeneralizedWordMonoid`, `scaledLogScaleMulEquiv`.
* `\label{prop:scale_monotonicity}` — `scaleWordEquiv_of_isBigO`,
  `scaleWordEquiv_eq_of_isBigO_symm`, `scaleQuotientMulEquiv`, `scaleWordEquiv_le_of_isLittleO`,
  `scaleEquivClass_subset_of_isLittleO`, `scaleQuotientHom`, `scaleQuotientHom_surjective`.
* `\label{ex:natural_scales}` — `natRecipIoc01`, `logScale_natRecipIoc01`, `logScale_dyadic`,
  `nth_prime_isEquivalent_mul_log`, `logScale_nth_prime_isEquivalent`,
  `fib_isEquivalent_goldenRatio_pow_div_sqrt_five`, `logb_two_fib_isEquivalent`,
  `logScale_fib_succ_isEquivalent`.
* `\label{ex:poly_exp_scales}` — `polyScale`, `isAdmissibleScale_polyScale`,
  `logScale_isLittleO_polyScale`, `scaleWordEquiv_polyScale_strictly_finer_logScale`, `expScale`,
  `isAdmissibleScale_expScale`, `polyScale_isLittleO_expScale`,
  `scaleWordEquiv_expScale_strictly_finer_polyScale`.
* Scale-dependent unary idempotent remark in `\label{sec:scales}` —
  `isIdempotentElem_mkScaledGeneralizedWord_unary_iff`,
  `not_isIdempotentElem_mkScaledGeneralizedWord_logScale_logWindow`,
  `not_isIdempotentElem_mkScaledGeneralizedWord_polyScale_logWindow`.

## Formalization notes

* In the definition of admissible scale in `\label{sec:scales}`, the description "unbounded
  nondecreasing function $\varphi : (0, 1] \to \mathbb{R}_{>0}$" refers to monotonicity in the
  small-parameter direction $\varepsilon \to 0^+$ (`Antitone` in $\varepsilon$) with strict
  positivity on $(0, 1)$: any literally `Monotone` function on $(0, 1]$ is bounded above by its
  value at $1$ (`not_exists_monotone_pos_unbounded_Ioc01`), and the canonical logarithmic scale
  $\log_2(1 / \varepsilon)$ vanishes at $\varepsilon = 1$ (`logScale_one_eq_zero`).
* In the Fibonacci subsequential example in `\label{ex:natural_scales}`, Binet's formula gives
  $F_k \sim \phi^k / \sqrt{5}$ rather than $F_k \sim \phi^k$: the ratio $F_k / \phi^k$ converges
  to $1 / \sqrt{5} \neq 1$ (`tendsto_fib_div_goldenRatio_pow`,
  `not_fib_isEquivalent_goldenRatio_pow`, `fib_isEquivalent_goldenRatio_pow_div_sqrt_five`),
  whereas the stated logarithmic scale equivalence $\log_2 F_k \sim k \log_2 \phi$ holds as
  written (`logb_two_fib_isEquivalent`).
-/

public section

namespace Papers.arxiv_2608_20444

open Filter Topology

/-! ### 1. Canonical logarithmic scale, boundary disproofs, and admissible scales -/

/-- The canonical logarithmic scale `φ(ε) = log₂(1 / ε)` on `(0, 1]`. -/
noncomputable def logScale (ε : Ioc01) : ℝ := Real.logb 2 (1 / (ε : ℝ))

theorem logScale_def (ε : Ioc01) : logScale ε = Real.logb 2 (1 / (ε : ℝ)) := by rfl

/-- The logarithmic scale `logScale` is nonnegative on `(0, 1]`. -/
theorem logScale_nonneg (ε : Ioc01) : 0 ≤ logScale ε :=
  logb_two_one_div_nonneg ε

/-- The logarithmic scale `logScale` is strictly positive on `(0, 1)`. -/
theorem logScale_pos_of_lt_one {ε : Ioc01} (h : (ε : ℝ) < 1) : 0 < logScale ε :=
  logb_two_one_div_pos_of_lt_one h

/-- At the right endpoint `ε = 1` of `(0, 1]`, `logScale` vanishes rather than taking a strictly
positive value. -/
@[simp, grind =]
theorem logScale_one_eq_zero : logScale ⟨1, zero_lt_one, le_rfl⟩ = 0 := by
  simp [logScale_def]

/-- `logScale` is strictly decreasing in `ε` (hence strictly increasing in `1 / ε`). -/
theorem logScale_strictAnti : StrictAnti logScale := by
  intro ε₁ ε₂ h
  have hcoe : (ε₁ : ℝ) < (ε₂ : ℝ) := Subtype.coe_lt_coe.mpr h
  exact Real.logb_lt_logb one_lt_two (one_div_pos.mpr (Ioc01.coe_pos ε₂))
    (one_div_lt_one_div_of_lt (Ioc01.coe_pos ε₁) hcoe)

/-- `logScale` is antitone on `(0, 1]`. -/
theorem logScale_antitone : Antitone logScale :=
  logScale_strictAnti.antitone

/-- `logScale ε` tends to `+∞` as `ε → 0⁺`. -/
theorem tendsto_logScale_atZeroIoc : Filter.Tendsto logScale atZeroIoc Filter.atTop :=
  tendsto_logb_two_one_div_atZeroIoc_atTop

/-- Express `logWindow ε` as the natural floor of `logScale ε`. -/
theorem logWindow_eq_floor_logScale (ε : Ioc01) : logWindow ε = ⌊logScale ε⌋₊ :=
  logWindow_def ε

/-- Every function on `(0, 1]` that is `Monotone` in `ε` is bounded above by its value at `1`. -/
theorem bddAbove_range_of_monotone_Ioc01 {φ : Ioc01 → ℝ} (hmono : Monotone φ) :
    BddAbove (Set.range φ) := by
  refine ⟨φ ⟨1, zero_lt_one, le_rfl⟩, ?_⟩
  rintro _ ⟨ε, rfl⟩
  exact hmono (Subtype.coe_le_coe.mp (Ioc01.coe_le_one ε))

/-- No function `φ : (0, 1] → ℝ` can be simultaneously `Monotone` in `ε`, positive, and unbounded
above on `(0, 1]`. -/
theorem not_exists_monotone_pos_unbounded_Ioc01 :
    ¬ ∃ φ : Ioc01 → ℝ, Monotone φ ∧ (∀ ε : Ioc01, 0 < φ ε) ∧ ¬ BddAbove (Set.range φ) := by
  rintro ⟨φ, hmono, _, hbdd⟩
  exact hbdd (bddAbove_range_of_monotone_Ioc01 hmono)

/-- For an antitone function `φ` on `(0, 1]`, divergence to `+∞` along `ε → 0⁺` is equivalent to
unboundedness above of `Set.range φ`. -/
theorem tendsto_atZeroIoc_atTop_iff_not_bddAbove_of_antitone {φ : Ioc01 → ℝ}
    (hanti : Antitone φ) :
    Filter.Tendsto φ atZeroIoc Filter.atTop ↔ ¬ BddAbove (Set.range φ) := by
  constructor
  · rintro htend ⟨B, hB⟩
    obtain ⟨ε, hε⟩ := (htend.eventually_ge_atTop (B + 1)).exists
    linarith [hB (Set.mem_range_self ε)]
  · intro hbdd
    rw [Filter.tendsto_atTop]
    intro B
    have hnot : ¬ ∀ y ∈ Set.range φ, y ≤ B := fun h ↦ hbdd ⟨B, h⟩
    push Not at hnot
    obtain ⟨_, ⟨δ, rfl⟩, hδ⟩ := hnot
    refine eventually_atZeroIoc_iff.mpr ⟨(δ : ℝ), Ioc01.coe_pos δ, fun ε hε ↦ ?_⟩
    exact hδ.le.trans (hanti (Subtype.coe_le_coe.mp hε.le))

/-- An admissible asymptotic scale on `(0, 1]`: antitone in `ε`, strictly positive on `(0, 1)`,
and diverging to `+∞` as `ε → 0⁺`. -/
def IsAdmissibleScale (φ : Ioc01 → ℝ) : Prop :=
  Antitone φ ∧ (∀ ε : Ioc01, (ε : ℝ) < 1 → 0 < φ ε) ∧ Filter.Tendsto φ atZeroIoc Filter.atTop

theorem isAdmissibleScale_def (φ : Ioc01 → ℝ) :
    IsAdmissibleScale φ =
      (Antitone φ ∧ (∀ ε : Ioc01, (ε : ℝ) < 1 → 0 < φ ε) ∧
        Filter.Tendsto φ atZeroIoc Filter.atTop) := by rfl

@[grind =]
theorem isAdmissibleScale_iff {φ : Ioc01 → ℝ} :
    IsAdmissibleScale φ ↔
      Antitone φ ∧ (∀ ε : Ioc01, (ε : ℝ) < 1 → 0 < φ ε) ∧
        Filter.Tendsto φ atZeroIoc Filter.atTop := Iff.rfl

/-- Equivalent formulation of `IsAdmissibleScale` replacing `Tendsto φ atZeroIoc atTop` by
`¬ BddAbove (Set.range φ)`. -/
theorem isAdmissibleScale_iff_not_bddAbove {φ : Ioc01 → ℝ} :
    IsAdmissibleScale φ ↔
      Antitone φ ∧ (∀ ε : Ioc01, (ε : ℝ) < 1 → 0 < φ ε) ∧ ¬ BddAbove (Set.range φ) := by
  rw [isAdmissibleScale_iff]
  exact and_congr_right fun hanti ↦ and_congr_right fun _ ↦
    tendsto_atZeroIoc_atTop_iff_not_bddAbove_of_antitone hanti

theorem IsAdmissibleScale.antitone {φ : Ioc01 → ℝ} (hφ : IsAdmissibleScale φ) : Antitone φ :=
  hφ.1

theorem IsAdmissibleScale.pos_of_lt_one {φ : Ioc01 → ℝ} (hφ : IsAdmissibleScale φ) {ε : Ioc01}
    (hε : (ε : ℝ) < 1) : 0 < φ ε :=
  hφ.2.1 ε hε

theorem IsAdmissibleScale.tendsto_atTop {φ : Ioc01 → ℝ} (hφ : IsAdmissibleScale φ) :
    Filter.Tendsto φ atZeroIoc Filter.atTop :=
  hφ.2.2

/-- Every admissible scale is eventually strictly positive along `ε → 0⁺`. -/
theorem IsAdmissibleScale.eventually_pos {φ : Ioc01 → ℝ} (hφ : IsAdmissibleScale φ) :
    ∀ᶠ ε in atZeroIoc, 0 < φ ε :=
  eventually_atZeroIoc_iff.mpr ⟨1, zero_lt_one, fun _ hε ↦ hφ.pos_of_lt_one hε⟩

/-- The canonical logarithmic scale `logScale` is admissible. -/
theorem isAdmissibleScale_logScale : IsAdmissibleScale logScale :=
  ⟨logScale_antitone, fun _ ↦ logScale_pos_of_lt_one, tendsto_logScale_atZeroIoc⟩

/-! ### 2. `φ`-equivalence and scaled generalized word monoids -/

private theorem enat_coe_ereal_le_iff' {a b : ℕ∞} :
    ((a : ℕ∞) : EReal) ≤ ((b : ℕ∞) : EReal) ↔ a ≤ b :=
  EReal.coe_ennreal_le_coe_ennreal_iff.trans ENat.toENNReal_le

private theorem enat_coe_ereal_mono : Monotone (fun a : ℕ∞ ↦ ((a : ℕ∞) : EReal)) :=
  fun _ _ h ↦ enat_coe_ereal_le_iff'.mpr h

private theorem ereal_le_enat_natCast_iff' {r : ℝ} {k : ℕ} :
    (r : EReal) ≤ (((k : ℕ) : ℕ∞) : EReal) ↔ r ≤ (k : ℝ) := by
  have hk : (((k : ℕ) : ℕ∞) : EReal) = ((k : ℝ) : EReal) := by simp
  rw [hk, EReal.coe_le_coe_iff]

/-- `φ`-equivalence `u ~_φ v` of moderate word nets: for every `m : ℕ`, both `lcp (u ε) (v ε)` and
`lcs (u ε) (v ε)` eventually exceed `m * φ ε` as `ε → 0⁺`. -/
def ScaleWordEquiv {α : Type*} (φ : Ioc01 → ℝ) (u v : ModerateWordNet α) : Prop :=
  ∀ m : ℕ, ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ →
    ((m : ℝ) * φ ε : EReal) ≤
      ((min (lcp (u.1 ε) (v.1 ε)) (lcs (u.1 ε) (v.1 ε)) : ℕ∞) : EReal)

theorem scaleWordEquiv_def {α : Type*} (φ : Ioc01 → ℝ) (u v : ModerateWordNet α) :
    ScaleWordEquiv φ u v =
      (∀ m : ℕ, ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ →
        ((m : ℝ) * φ ε : EReal) ≤
          ((min (lcp (u.1 ε) (v.1 ε)) (lcs (u.1 ε) (v.1 ε)) : ℕ∞) : EReal)) := by rfl

@[grind =]
theorem scaleWordEquiv_iff {α : Type*} {φ : Ioc01 → ℝ} {u v : ModerateWordNet α} :
    ScaleWordEquiv φ u v ↔
      ∀ m : ℕ, ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ →
        ((m : ℝ) * φ ε : EReal) ≤
          ((min (lcp (u.1 ε) (v.1 ε)) (lcs (u.1 ε) (v.1 ε)) : ℕ∞) : EReal) := Iff.rfl

/-- Filter-eventual formulation of `ScaleWordEquiv` along `atZeroIoc`. -/
theorem scaleWordEquiv_iff_eventually {α : Type*} {φ : Ioc01 → ℝ} {u v : ModerateWordNet α} :
    ScaleWordEquiv φ u v ↔
      ∀ m : ℕ, ∀ᶠ ε in atZeroIoc,
        ((m : ℝ) * φ ε : EReal) ≤
          ((min (lcp (u.1 ε) (v.1 ε)) (lcs (u.1 ε) (v.1 ε)) : ℕ∞) : EReal) := by
  rw [scaleWordEquiv_iff]
  exact forall_congr' fun _ ↦ eventually_atZeroIoc_iff.symm

/-- At `logScale`, `ScaleWordEquiv` coincides with `AsymptoticWordEquiv`. -/
@[simp, grind =]
theorem scaleWordEquiv_logScale_iff {α : Type*} {u v : ModerateWordNet α} :
    ScaleWordEquiv logScale u v ↔ AsymptoticWordEquiv u v := by
  rw [scaleWordEquiv_iff, asymptoticWordEquiv_iff]
  rfl

/-- Reflexivity of `ScaleWordEquiv` for an arbitrary scale function `φ`. -/
theorem ScaleWordEquiv.refl {α : Type*} (φ : Ioc01 → ℝ) (u : ModerateWordNet α) :
    ScaleWordEquiv φ u u :=
  fun _ ↦ ⟨1, zero_lt_one, fun _ _ ↦ by simp⟩

/-- Symmetry of `ScaleWordEquiv` for an arbitrary scale function `φ`. -/
theorem ScaleWordEquiv.symm {α : Type*} {φ : Ioc01 → ℝ} {u v : ModerateWordNet α}
    (h : ScaleWordEquiv φ u v) : ScaleWordEquiv φ v u := by
  intro m
  obtain ⟨ε₀, hε₀, hm⟩ := h m
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  simpa only [lcp_comm, lcs_comm] using hm ε hε

/-- Transitivity of `ScaleWordEquiv` for an arbitrary scale function `φ`, proved via the
ultrametric inequalities for `lcp` and `lcs`. -/
theorem ScaleWordEquiv.trans {α : Type*} {φ : Ioc01 → ℝ} {u v w : ModerateWordNet α}
    (huv : ScaleWordEquiv φ u v) (hvw : ScaleWordEquiv φ v w) :
    ScaleWordEquiv φ u w := by
  intro m
  obtain ⟨ε₁, hε₁, h₁⟩ := huv m
  obtain ⟨ε₂, hε₂, h₂⟩ := hvw m
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε ↦ ?_⟩
  have hm₁ := h₁ ε (hε.trans_le (min_le_left _ _))
  have hm₂ := h₂ ε (hε.trans_le (min_le_right _ _))
  have hmin : min (min (lcp (u.1 ε) (v.1 ε)) (lcs (u.1 ε) (v.1 ε)))
      (min (lcp (v.1 ε) (w.1 ε)) (lcs (v.1 ε) (w.1 ε))) ≤
      min (lcp (u.1 ε) (w.1 ε)) (lcs (u.1 ε) (w.1 ε)) := by
    refine le_min ?_ ?_
    · exact (min_le_min (min_le_left _ _) (min_le_left _ _)).trans (min_lcp_le _ _ _)
    · exact (min_le_min (min_le_right _ _) (min_le_right _ _)).trans (min_lcs_le _ _ _)
  have hcoemin : min (((min (lcp (u.1 ε) (v.1 ε)) (lcs (u.1 ε) (v.1 ε)) : ℕ∞) : EReal))
      (((min (lcp (v.1 ε) (w.1 ε)) (lcs (v.1 ε) (w.1 ε)) : ℕ∞) : EReal)) =
      ((min (min (lcp (u.1 ε) (v.1 ε)) (lcs (u.1 ε) (v.1 ε)))
        (min (lcp (v.1 ε) (w.1 ε)) (lcs (v.1 ε) (w.1 ε))) : ℕ∞) : EReal) :=
    (enat_coe_ereal_mono.map_min).symm
  exact (le_min hm₁ hm₂).trans (hcoemin.le.trans (enat_coe_ereal_mono hmin))

/-- `ScaleWordEquiv φ` is an equivalence relation on `ModerateWordNet α` for every `φ`. -/
theorem scaleWordEquiv_equivalence (α : Type*) (φ : Ioc01 → ℝ) :
    Equivalence (ScaleWordEquiv (α := α) φ) :=
  ⟨ScaleWordEquiv.refl φ, ScaleWordEquiv.symm, ScaleWordEquiv.trans⟩

/-- Compatibility of `ScaleWordEquiv` with pointwise word concatenation for every `φ`. -/
theorem ScaleWordEquiv.mul {α : Type*} {φ : Ioc01 → ℝ} {u₁ u₂ v₁ v₂ : ModerateWordNet α}
    (h₁ : ScaleWordEquiv φ u₁ v₁) (h₂ : ScaleWordEquiv φ u₂ v₂) :
    ScaleWordEquiv φ (u₁ * u₂) (v₁ * v₂) := by
  intro m
  obtain ⟨ε₁, hε₁, hm₁⟩ := h₁ m
  obtain ⟨ε₂, hε₂, hm₂⟩ := h₂ m
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε ↦ ?_⟩
  have hle₁ := hm₁ ε (hε.trans_le (min_le_left _ _))
  have hle₂ := hm₂ ε (hε.trans_le (min_le_right _ _))
  have hmin : min (min (lcp (u₁.1 ε) (v₁.1 ε)) (lcs (u₁.1 ε) (v₁.1 ε)))
      (min (lcp (u₂.1 ε) (v₂.1 ε)) (lcs (u₂.1 ε) (v₂.1 ε))) ≤
      min (lcp ((u₁ * u₂).1 ε) ((v₁ * v₂).1 ε)) (lcs ((u₁ * u₂).1 ε) ((v₁ * v₂).1 ε)) := by
    simp only [ModerateWordNet.mul_apply]
    refine le_min ?_ ?_
    · exact (min_le_min (min_le_left _ _) (min_le_left _ _)).trans (min_lcp_le_lcp_mul _ _ _ _)
    · exact (min_le_min (min_le_right _ _) (min_le_right _ _)).trans (min_lcs_le_lcs_mul _ _ _ _)
  have hcoemin : min (((min (lcp (u₁.1 ε) (v₁.1 ε)) (lcs (u₁.1 ε) (v₁.1 ε)) : ℕ∞) : EReal))
      (((min (lcp (u₂.1 ε) (v₂.1 ε)) (lcs (u₂.1 ε) (v₂.1 ε)) : ℕ∞) : EReal)) =
      ((min (min (lcp (u₁.1 ε) (v₁.1 ε)) (lcs (u₁.1 ε) (v₁.1 ε)))
        (min (lcp (u₂.1 ε) (v₂.1 ε)) (lcs (u₂.1 ε) (v₂.1 ε))) : ℕ∞) : EReal) :=
    (enat_coe_ereal_mono.map_min).symm
  exact (le_min hle₁ hle₂).trans (hcoemin.le.trans (enat_coe_ereal_mono hmin))

/-- Compatibility of `ScaleWordEquiv` with word reversal `star` for every `φ`. -/
theorem ScaleWordEquiv.star {α : Type*} {φ : Ioc01 → ℝ} {u v : ModerateWordNet α}
    (h : ScaleWordEquiv φ u v) : ScaleWordEquiv φ (star u) (star v) := by
  intro m
  obtain ⟨ε₀, hε₀, hm⟩ := h m
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  simpa only [ModerateWordNet.star_apply, lcp_star, lcs_star, min_comm] using hm ε hε

@[simp]
theorem scaleWordEquiv_star_iff {α : Type*} {φ : Ioc01 → ℝ} {u v : ModerateWordNet α} :
    ScaleWordEquiv φ (star u) (star v) ↔ ScaleWordEquiv φ u v :=
  ⟨fun h ↦ by simpa using h.star, ScaleWordEquiv.star⟩

/-- Multiplicative congruence on `ModerateWordNet α` induced by `ScaleWordEquiv φ`. -/
def scaleWordCon (α : Type*) (φ : Ioc01 → ℝ) : Con (ModerateWordNet α) where
  r := ScaleWordEquiv φ
  iseqv := scaleWordEquiv_equivalence α φ
  mul' := ScaleWordEquiv.mul

@[simp, grind =]
theorem scaleWordCon_rel {α : Type*} {φ : Ioc01 → ℝ} {u v : ModerateWordNet α} :
    scaleWordCon α φ u v ↔ ScaleWordEquiv φ u v := Iff.rfl

/-- Scaled generalized monoid of words `widetilde(α^*)_φ = ℰ_M(α^*) / ~_φ`. -/
def ScaledGeneralizedWordMonoid (α : Type*) (φ : Ioc01 → ℝ) : Type _ :=
  (scaleWordCon α φ).Quotient

/-- Monoid structure on `ScaledGeneralizedWordMonoid α φ` induced by pointwise word
concatenation. -/
instance instMonoidScaledGeneralizedWordMonoid (α : Type*) (φ : Ioc01 → ℝ) :
    Monoid (ScaledGeneralizedWordMonoid α φ) :=
  inferInstanceAs (Monoid (scaleWordCon α φ).Quotient)

/-- Default identity element on `ScaledGeneralizedWordMonoid α φ`. -/
instance instInhabitedScaledGeneralizedWordMonoid (α : Type*) (φ : Ioc01 → ℝ) :
    Inhabited (ScaledGeneralizedWordMonoid α φ) :=
  ⟨1⟩

/-- Canonical quotient monoid homomorphism `ModerateWordNet α →* ScaledGeneralizedWordMonoid α φ`.
-/
def mkScaledGeneralizedWord {α : Type*} (φ : Ioc01 → ℝ) :
    ModerateWordNet α →* ScaledGeneralizedWordMonoid α φ :=
  (scaleWordCon α φ).mk'

/-- Every element of `ScaledGeneralizedWordMonoid α φ` is represented by a moderate word net. -/
theorem mkScaledGeneralizedWord_surjective {α : Type*} (φ : Ioc01 → ℝ) :
    Function.Surjective (mkScaledGeneralizedWord (α := α) φ) :=
  Con.mk'_surjective

/-- Induction principle for `ScaledGeneralizedWordMonoid α φ` along `mkScaledGeneralizedWord φ`. -/
theorem ScaledGeneralizedWordMonoid.ind {α : Type*} {φ : Ioc01 → ℝ}
    {motive : ScaledGeneralizedWordMonoid α φ → Prop}
    (mk : ∀ u : ModerateWordNet α, motive (mkScaledGeneralizedWord φ u))
    (x : ScaledGeneralizedWordMonoid α φ) : motive x :=
  Quotient.inductionOn' x mk

/-- Exactness of `mkScaledGeneralizedWord φ`: two moderate nets define the same class in
`ScaledGeneralizedWordMonoid α φ` if and only if they are `φ`-equivalent. -/
@[simp, grind =]
theorem mkScaledGeneralizedWord_eq_iff {α : Type*} {φ : Ioc01 → ℝ} {u v : ModerateWordNet α} :
    mkScaledGeneralizedWord φ u = mkScaledGeneralizedWord φ v ↔ ScaleWordEquiv φ u v :=
  (scaleWordCon α φ).eq

/-- Descend a function on `ModerateWordNet α` invariant under `ScaleWordEquiv φ` to
`ScaledGeneralizedWordMonoid α φ`. -/
def ScaledGeneralizedWordMonoid.lift {α β : Type*} {φ : Ioc01 → ℝ}
    (f : ModerateWordNet α → β) (hf : ∀ u v, ScaleWordEquiv φ u v → f u = f v) :
    ScaledGeneralizedWordMonoid α φ → β :=
  fun x ↦ Con.liftOn x f fun _ _ h ↦ hf _ _ h

@[simp, grind =]
theorem ScaledGeneralizedWordMonoid.lift_mk {α β : Type*} {φ : Ioc01 → ℝ}
    (f : ModerateWordNet α → β) (hf : ∀ u v, ScaleWordEquiv φ u v → f u = f v)
    (u : ModerateWordNet α) :
    ScaledGeneralizedWordMonoid.lift f hf (mkScaledGeneralizedWord φ u) = f u := by rfl

/-- Descend a monoid homomorphism on `ModerateWordNet α` invariant under `ScaleWordEquiv φ` to
`ScaledGeneralizedWordMonoid α φ`. -/
def ScaledGeneralizedWordMonoid.liftMonoidHom {α M : Type*} [Monoid M] {φ : Ioc01 → ℝ}
    (f : ModerateWordNet α →* M) (hf : ∀ u v, ScaleWordEquiv φ u v → f u = f v) :
    ScaledGeneralizedWordMonoid α φ →* M :=
  (scaleWordCon α φ).lift f fun _ _ h ↦ hf _ _ h

@[simp, grind =]
theorem ScaledGeneralizedWordMonoid.liftMonoidHom_mk {α M : Type*} [Monoid M] {φ : Ioc01 → ℝ}
    (f : ModerateWordNet α →* M) (hf : ∀ u v, ScaleWordEquiv φ u v → f u = f v)
    (u : ModerateWordNet α) :
    ScaledGeneralizedWordMonoid.liftMonoidHom f hf (mkScaledGeneralizedWord φ u) = f u := by rfl

/-- Reversal involution `StarMul` on `ScaledGeneralizedWordMonoid α φ` descended from pointwise
word reversal on `ModerateWordNet α`. -/
instance instStarMulScaledGeneralizedWordMonoid (α : Type*) (φ : Ioc01 → ℝ) :
    StarMul (ScaledGeneralizedWordMonoid α φ) where
  star := ScaledGeneralizedWordMonoid.lift (fun u ↦ mkScaledGeneralizedWord φ (star u))
    fun _ _ h ↦ mkScaledGeneralizedWord_eq_iff.mpr h.star
  star_involutive x := by
    induction x using ScaledGeneralizedWordMonoid.ind with | mk u =>
    simp only [ScaledGeneralizedWordMonoid.lift_mk, star_star]
  star_mul x y := by
    induction x using ScaledGeneralizedWordMonoid.ind with | mk u =>
    induction y using ScaledGeneralizedWordMonoid.ind with | mk v =>
    simp only [ScaledGeneralizedWordMonoid.lift_mk]
    rw [← map_mul, ScaledGeneralizedWordMonoid.lift_mk, star_mul, map_mul]

@[simp, grind =]
theorem mkScaledGeneralizedWord_star {α : Type*} (φ : Ioc01 → ℝ) (u : ModerateWordNet α) :
    star (mkScaledGeneralizedWord φ u) = mkScaledGeneralizedWord φ (star u) := by
  exact ScaledGeneralizedWordMonoid.lift_mk _ _ u

/-- Canonical multiplicative isomorphism between `ScaledGeneralizedWordMonoid α logScale` and
`GeneralizedWordMonoid α`. -/
noncomputable def scaledLogScaleMulEquiv (α : Type*) :
    ScaledGeneralizedWordMonoid α logScale ≃* GeneralizedWordMonoid α where
  toFun := ScaledGeneralizedWordMonoid.liftMonoidHom mkGeneralizedWord fun _ _ h ↦
    mkGeneralizedWord_eq_iff.mpr (scaleWordEquiv_logScale_iff.mp h)
  invFun := GeneralizedWordMonoid.liftMonoidHom (mkScaledGeneralizedWord logScale) fun _ _ h ↦
    mkScaledGeneralizedWord_eq_iff.mpr (scaleWordEquiv_logScale_iff.mpr h)
  left_inv x := by induction x using ScaledGeneralizedWordMonoid.ind with | mk _ => rfl
  right_inv x := by induction x using GeneralizedWordMonoid.ind with | mk _ => rfl
  map_mul' x y := map_mul _ x y

@[simp, grind =]
theorem scaledLogScaleMulEquiv_mk {α : Type*} (u : ModerateWordNet α) :
    scaledLogScaleMulEquiv α (mkScaledGeneralizedWord logScale u) = mkGeneralizedWord u := by rfl

@[simp, grind =]
theorem scaledLogScaleMulEquiv_symm_mk {α : Type*} (u : ModerateWordNet α) :
    (scaledLogScaleMulEquiv α).symm (mkGeneralizedWord u) = mkScaledGeneralizedWord logScale u := by
  rfl

/-! ### 3. Monotonicity of admissible scales and quotient maps -/

/-- Big-`O` domination transfer between admissible scales: if `φ = O(ψ)` along `ε → 0⁺`, then
every `ψ`-equivalence implies `φ`-equivalence. -/
theorem scaleWordEquiv_of_isBigO {α : Type*} {φ ψ : Ioc01 → ℝ}
    (hφ : IsAdmissibleScale φ) (hψ : IsAdmissibleScale ψ)
    (h : Asymptotics.IsBigO atZeroIoc φ ψ) {u v : ModerateWordNet α}
    (huv : ScaleWordEquiv ψ u v) : ScaleWordEquiv φ u v := by
  intro m
  obtain ⟨C, hC, hbound⟩ := h.exists_pos
  rw [Asymptotics.isBigOWith_iff, eventually_atZeroIoc_iff] at hbound
  obtain ⟨ε₁, hε₁, hCψ⟩ := hbound
  let k : ℕ := ⌈(m : ℝ) * C⌉₊
  obtain ⟨ε₂, hε₂, hk⟩ := huv k
  refine ⟨min 1 (min ε₁ ε₂), lt_min zero_lt_one (lt_min hε₁ hε₂), fun ε hε ↦ ?_⟩
  have hlt1 : (ε : ℝ) < 1 := hε.trans_le (min_le_left _ _)
  have hε_rest : (ε : ℝ) < min ε₁ ε₂ := hε.trans_le (min_le_right _ _)
  have hφ_pos : 0 < φ ε := hφ.pos_of_lt_one hlt1
  have hψ_pos : 0 < ψ ε := hψ.pos_of_lt_one hlt1
  have hle_φ : φ ε ≤ C * ψ ε := by
    have hnorm := hCψ ε (hε_rest.trans_le (min_le_left _ _))
    rwa [Real.norm_of_nonneg hφ_pos.le, Real.norm_of_nonneg hψ_pos.le] at hnorm
  have hmul : (m : ℝ) * φ ε ≤ (k : ℝ) * ψ ε := by
    calc
      (m : ℝ) * φ ε ≤ (m : ℝ) * (C * ψ ε) := mul_le_mul_of_nonneg_left hle_φ (Nat.cast_nonneg m)
      _ = ((m : ℝ) * C) * ψ ε := (mul_assoc _ _ _).symm
      _ ≤ (k : ℝ) * ψ ε := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hψ_pos.le
  exact (EReal.coe_le_coe_iff.mpr hmul).trans (hk ε (hε_rest.trans_le (min_le_right _ _)))

/-- Mutual `O`-domination between admissible scales yields identical equivalence relations on
`ModerateWordNet α`. -/
theorem scaleWordEquiv_eq_of_isBigO_symm {α : Type*} {φ ψ : Ioc01 → ℝ}
    (hφ : IsAdmissibleScale φ) (hψ : IsAdmissibleScale ψ)
    (h₁ : Asymptotics.IsBigO atZeroIoc φ ψ) (h₂ : Asymptotics.IsBigO atZeroIoc ψ φ) :
    ScaleWordEquiv (α := α) φ = ScaleWordEquiv (α := α) ψ := by
  ext u v
  exact ⟨scaleWordEquiv_of_isBigO hψ hφ h₂, scaleWordEquiv_of_isBigO hφ hψ h₁⟩

/-- Canonical quotient monoid homomorphism `ScaledGeneralizedWordMonoid α ψ →*
ScaledGeneralizedWordMonoid α φ` induced when `φ = O(ψ)` along `ε → 0⁺`. -/
def scaleQuotientHom (α : Type*) {φ ψ : Ioc01 → ℝ}
    (hφ : IsAdmissibleScale φ) (hψ : IsAdmissibleScale ψ)
    (h : Asymptotics.IsBigO atZeroIoc φ ψ) :
    ScaledGeneralizedWordMonoid α ψ →* ScaledGeneralizedWordMonoid α φ :=
  ScaledGeneralizedWordMonoid.liftMonoidHom (mkScaledGeneralizedWord φ) fun _ _ huv ↦
    mkScaledGeneralizedWord_eq_iff.mpr (scaleWordEquiv_of_isBigO hφ hψ h huv)

@[simp, grind =]
theorem scaleQuotientHom_mk {α : Type*} {φ ψ : Ioc01 → ℝ}
    (hφ : IsAdmissibleScale φ) (hψ : IsAdmissibleScale ψ)
    (h : Asymptotics.IsBigO atZeroIoc φ ψ) (u : ModerateWordNet α) :
    scaleQuotientHom α hφ hψ h (mkScaledGeneralizedWord ψ u) = mkScaledGeneralizedWord φ u := by rfl

/-- The canonical coarsening homomorphism `scaleQuotientHom` is surjective. -/
theorem scaleQuotientHom_surjective (α : Type*) {φ ψ : Ioc01 → ℝ}
    (hφ : IsAdmissibleScale φ) (hψ : IsAdmissibleScale ψ)
    (h : Asymptotics.IsBigO atZeroIoc φ ψ) :
    Function.Surjective (scaleQuotientHom α hφ hψ h) := by
  intro x
  obtain ⟨u, rfl⟩ := mkScaledGeneralizedWord_surjective φ x
  exact ⟨mkScaledGeneralizedWord ψ u, rfl⟩

/-- Canonical multiplicative isomorphism between `ScaledGeneralizedWordMonoid α φ` and
`ScaledGeneralizedWordMonoid α ψ` when `φ = O(ψ)` and `ψ = O(φ)`. -/
def scaleQuotientMulEquiv (α : Type*) {φ ψ : Ioc01 → ℝ}
    (hφ : IsAdmissibleScale φ) (hψ : IsAdmissibleScale ψ)
    (h₁ : Asymptotics.IsBigO atZeroIoc φ ψ) (h₂ : Asymptotics.IsBigO atZeroIoc ψ φ) :
    ScaledGeneralizedWordMonoid α φ ≃* ScaledGeneralizedWordMonoid α ψ where
  toFun := scaleQuotientHom α hψ hφ h₂
  invFun := scaleQuotientHom α hφ hψ h₁
  left_inv x := by induction x using ScaledGeneralizedWordMonoid.ind with | mk _ => rfl
  right_inv x := by induction x using ScaledGeneralizedWordMonoid.ind with | mk _ => rfl
  map_mul' x y := map_mul _ x y

@[simp, grind =]
theorem scaleQuotientMulEquiv_mk {α : Type*} {φ ψ : Ioc01 → ℝ}
    (hφ : IsAdmissibleScale φ) (hψ : IsAdmissibleScale ψ)
    (h₁ : Asymptotics.IsBigO atZeroIoc φ ψ) (h₂ : Asymptotics.IsBigO atZeroIoc ψ φ)
    (u : ModerateWordNet α) :
    scaleQuotientMulEquiv α hφ hψ h₁ h₂ (mkScaledGeneralizedWord φ u) =
      mkScaledGeneralizedWord ψ u := by rfl

@[simp, grind =]
theorem scaleQuotientMulEquiv_symm_mk {α : Type*} {φ ψ : Ioc01 → ℝ}
    (hφ : IsAdmissibleScale φ) (hψ : IsAdmissibleScale ψ)
    (h₁ : Asymptotics.IsBigO atZeroIoc φ ψ) (h₂ : Asymptotics.IsBigO atZeroIoc ψ φ)
    (u : ModerateWordNet α) :
    (scaleQuotientMulEquiv α hφ hψ h₁ h₂).symm (mkScaledGeneralizedWord ψ u) =
      mkScaledGeneralizedWord φ u := by rfl

/-- Little-`o` fineness: if `φ = o(ψ)` along `ε → 0⁺`, then `~_ψ` refines `~_φ`. -/
theorem scaleWordEquiv_le_of_isLittleO {α : Type*} {φ ψ : Ioc01 → ℝ}
    (hφ : IsAdmissibleScale φ) (hψ : IsAdmissibleScale ψ)
    (ho : Asymptotics.IsLittleO atZeroIoc φ ψ) {u v : ModerateWordNet α}
    (huv : ScaleWordEquiv ψ u v) : ScaleWordEquiv φ u v :=
  scaleWordEquiv_of_isBigO hφ hψ ho.isBigO huv

/-- Equivalent class-inclusion form of little-`o` fineness: every `ψ`-equivalence class is
contained in the corresponding `φ`-equivalence class. -/
theorem scaleEquivClass_subset_of_isLittleO {α : Type*} {φ ψ : Ioc01 → ℝ}
    (hφ : IsAdmissibleScale φ) (hψ : IsAdmissibleScale ψ)
    (ho : Asymptotics.IsLittleO atZeroIoc φ ψ) (u : ModerateWordNet α) :
    {v : ModerateWordNet α | ScaleWordEquiv ψ u v} ⊆
      {v : ModerateWordNet α | ScaleWordEquiv φ u v} :=
  fun _ huv ↦ scaleWordEquiv_le_of_isLittleO hφ hψ ho huv

/-! ### 4. Natural reciprocal sampling and dyadic, prime, and Fibonacci scales -/

/-- Reciprocal embedding `n ↦ 1 / n ∈ (0, 1]` for positive integers `1 ≤ n`. -/
noncomputable def natRecipIoc01 {n : ℕ} (hn : 1 ≤ n) : Ioc01 :=
  ⟨(n : ℝ)⁻¹, inv_pos.mpr (by exact_mod_cast hn), inv_le_one_of_one_le₀ (by exact_mod_cast hn)⟩

theorem natRecipIoc01_def {n : ℕ} (hn : 1 ≤ n) :
    natRecipIoc01 hn =
      ⟨(n : ℝ)⁻¹, inv_pos.mpr (by exact_mod_cast hn),
        inv_le_one_of_one_le₀ (by exact_mod_cast hn)⟩ := by rfl

@[simp, grind =]
theorem coe_natRecipIoc01 {n : ℕ} (hn : 1 ≤ n) :
    ((natRecipIoc01 hn : Ioc01) : ℝ) = (n : ℝ)⁻¹ := by rfl

/-- Evaluating `logScale` at `ε = 1 / n` yields `log₂ n`. -/
@[simp, grind =]
theorem logScale_natRecipIoc01 {n : ℕ} (hn : 1 ≤ n) :
    logScale (natRecipIoc01 hn) = Real.logb 2 (n : ℝ) := by
  simp [logScale_def]

/-- Dyadic subsequential scale: along `n = 2^k`, `logScale(1 / 2^k) = k`. -/
theorem logScale_dyadic (k : ℕ) :
    logScale (natRecipIoc01 (Nat.one_le_two_pow (n := k))) = (k : ℝ) := by
  rw [logScale_natRecipIoc01]
  push_cast
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

private theorem isEquivalent_logb_two_of_isEquivalent {f g : ℕ → ℝ}
    (hfg : Asymptotics.IsEquivalent Filter.atTop f g)
    (hg_pos : ∀ᶠ k in Filter.atTop, 0 < g k)
    (hg_top : Filter.Tendsto (fun k ↦ Real.logb 2 (g k)) Filter.atTop Filter.atTop) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun k ↦ Real.logb 2 (f k)) (fun k ↦ Real.logb 2 (g k)) := by
  have hg_ne : ∀ᶠ k in Filter.atTop, g k ≠ 0 := hg_pos.mono fun _ h ↦ h.ne'
  have hdiv : Filter.Tendsto (fun k ↦ f k / g k) Filter.atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hg_ne).mp hfg
  have hf_pos : ∀ᶠ k in Filter.atTop, 0 < f k := by
    filter_upwards [hg_pos, hdiv.eventually (lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))]
      with k hgk hfgk
    exact (div_pos_iff_of_pos_right hgk).mp hfgk
  have hlog_div : Filter.Tendsto (fun k ↦ Real.logb 2 (f k / g k)) Filter.atTop (𝓝 0) := by
    simpa only [Real.logb_one] using hdiv.logb one_ne_zero
  have hdiff : Filter.Tendsto
      (fun k ↦ Real.logb 2 (f k) - Real.logb 2 (g k)) Filter.atTop (𝓝 0) := by
    refine hlog_div.congr' ?_
    filter_upwards [hf_pos, hg_pos] with k hfk hgk
    exact Real.logb_div hfk.ne' hgk.ne'
  refine Asymptotics.isLittleO_of_tendsto' ?_ (hdiff.div_atTop hg_top)
  filter_upwards [hg_top.eventually_ge_atTop 1] with k hk hzero
  linarith

/-- Prime Number Theorem asymptotic equivalence for the `k`-th prime: `p_k ~ k log k` as
`k → ∞`. -/
theorem nth_prime_isEquivalent_mul_log :
    Asymptotics.IsEquivalent Filter.atTop
      (fun k : ℕ ↦ (Nat.nth Nat.Prime k : ℝ))
      (fun k : ℕ ↦ (k : ℝ) * Real.log (k : ℝ)) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hlog_top : Filter.Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Filter.Tendsto (fun k : ℕ ↦ 1 + 1 / (k : ℝ)) Filter.atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have h2 : Filter.Tendsto
      (fun k : ℕ ↦ (1 + Real.log 2) / Real.log (k : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  have h3 : Filter.Tendsto
      (fun k : ℕ ↦ Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)) Filter.atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog_top
  have hup_lim : Filter.Tendsto
      (fun k : ℕ ↦ (1 + 1 / (k : ℝ)) *
        (1 + (1 + Real.log 2) / Real.log (k : ℝ) +
          Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)))
      Filter.atTop (𝓝 1) := by
    have hinner : Filter.Tendsto
        (fun k : ℕ ↦ 1 + (1 + Real.log 2) / Real.log (k : ℝ) +
          Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)) Filter.atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h2).add h3
    simpa using h1.mul hinner
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_lim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 5] with k hk
    have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk1
    have hkl : (k : ℝ) * Real.log (k : ℝ) ≤ (k + 1 : ℝ) * Real.log (k + 1 : ℝ) :=
      mul_le_mul (by linarith) (Real.log_le_log hk_pos (by linarith)) hlog_pos.le (by positivity)
    exact (one_le_div (mul_pos hk_pos hlog_pos)).mpr
      (hkl.trans (Nat.mul_log_le_nth_prime k))
  · filter_upwards [Filter.eventually_ge_atTop 5] with k hk
    have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk1
    have hub := Nat.nth_prime_sub_one_le_mul_log_add_log_log_proved (n := k + 1) (by omega)
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hub
    have hlog_succ1 : Real.log ((k : ℝ) + 1) ≤ Real.log (k : ℝ) + 1 := by
      have hle := Real.log_le_sub_one_of_pos (div_pos (add_pos hk_pos zero_lt_one) hk_pos)
      have hlogd :
          Real.log (((k : ℝ) + 1) / (k : ℝ)) = Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) :=
        Real.log_div (by positivity) hk_pos.ne'
      have hdiv_le : ((k : ℝ) + 1) / (k : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hk_pos]
        linarith
      linarith
    have hlog_succ2 : Real.log ((k : ℝ) + 1) ≤ 2 * Real.log (k : ℝ) := by
      have hsq : (k : ℝ) + 1 ≤ (k : ℝ) ^ (2 : ℕ) := by
        have hk5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith
      calc
        Real.log ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) ^ (2 : ℕ)) :=
          Real.log_le_log (by positivity) hsq
        _ = 2 * Real.log (k : ℝ) := by rw [Real.log_pow]; norm_num
    have hll : Real.log (Real.log ((k : ℝ) + 1)) ≤ Real.log 2 + Real.log (Real.log (k : ℝ)) := by
      have hlog_s_pos : 0 < Real.log ((k : ℝ) + 1) := Real.log_pos (by linarith)
      calc
        Real.log (Real.log ((k : ℝ) + 1)) ≤ Real.log (2 * Real.log (k : ℝ)) :=
          Real.log_le_log hlog_s_pos hlog_succ2
        _ = Real.log 2 + Real.log (Real.log (k : ℝ)) :=
          Real.log_mul two_ne_zero hlog_pos.ne'
    have hsum : Real.log ((k : ℝ) + 1) + Real.log (Real.log ((k : ℝ) + 1)) ≤
        Real.log (k : ℝ) + (1 + Real.log 2) + Real.log (Real.log (k : ℝ)) := by linarith
    simp only [Pi.div_apply]
    rw [div_le_iff₀ (mul_pos hk_pos hlog_pos)]
    calc
      (Nat.nth Nat.Prime k : ℝ)
        ≤ ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 1) + Real.log (Real.log ((k : ℝ) + 1))) := hub
      _ ≤ ((k : ℝ) + 1) *
            (Real.log (k : ℝ) + (1 + Real.log 2) + Real.log (Real.log (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (1 + 1 / (k : ℝ)) *
            (1 + (1 + Real.log 2) / Real.log (k : ℝ) +
              Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)) *
            ((k : ℝ) * Real.log (k : ℝ)) := by
          field_simp [hk_pos.ne', hlog_pos.ne']

/-- Prime subsequential scale: along `n = p_k`, `logScale(1 / p_k) = log₂ p_k` is asymptotically
equivalent to `log₂ k + log₂(log k)`. -/
theorem logScale_nth_prime_isEquivalent :
    Asymptotics.IsEquivalent Filter.atTop
      (fun k : ℕ ↦ logScale (natRecipIoc01 (Nat.Prime.one_le (Nat.prime_nth_prime k))))
      (fun k : ℕ ↦ Real.logb 2 (k : ℝ) + Real.logb 2 (Real.log (k : ℝ))) := by
  have hg_pos : ∀ᶠ k : ℕ in Filter.atTop, 0 < (k : ℝ) * Real.log (k : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 3] with k hk
    have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    exact mul_pos (by positivity) (Real.log_pos hk1)
  have hg_top : Filter.Tendsto
      (fun k : ℕ ↦ Real.logb 2 ((k : ℝ) * Real.log (k : ℝ))) Filter.atTop Filter.atTop := by
    refine (Real.tendsto_logb_atTop one_lt_two).comp ?_
    exact tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have heq := isEquivalent_logb_two_of_isEquivalent nth_prime_isEquivalent_mul_log hg_pos hg_top
  simp only [logScale_natRecipIoc01]
  refine heq.congr_right ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with k hk
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  exact Real.logb_mul (by positivity) (Real.log_pos hk1).ne'

/-- Binet limit for Fibonacci numbers: `F_k / φ^k → 1 / √5` as `k → ∞`, where
`φ = Real.goldenRatio = (1 + √5) / 2`. -/
theorem tendsto_fib_div_goldenRatio_pow :
    Filter.Tendsto (fun k : ℕ ↦ (Nat.fib k : ℝ) / Real.goldenRatio ^ k)
      Filter.atTop (𝓝 (1 / Real.sqrt 5)) := by
  have hr_lt : |Real.goldenConj / Real.goldenRatio| < 1 := by
    rw [abs_div, abs_of_neg Real.goldenConj_neg, abs_of_pos Real.goldenRatio_pos,
      div_lt_one Real.goldenRatio_pos]
    linarith [Real.neg_one_lt_goldenConj, Real.one_lt_goldenRatio]
  have hpow : Filter.Tendsto
      (fun k : ℕ ↦ (Real.goldenConj / Real.goldenRatio) ^ k) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr_lt
  have hlim : Filter.Tendsto
      (fun k : ℕ ↦ (1 - (Real.goldenConj / Real.goldenRatio) ^ k) / Real.sqrt 5)
      Filter.atTop (𝓝 (1 / Real.sqrt 5)) := by
    simpa [one_div] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).div_const (Real.sqrt 5)
  refine hlim.congr fun k ↦ ?_
  have hφk : Real.goldenRatio ^ k ≠ 0 := pow_ne_zero k Real.goldenRatio_ne_zero
  rw [Real.coe_fib_eq k, div_pow]
  field_simp [hφk]

/-- Disproof of the unnormalized equivalence `F_k ~ φ^k`: because `F_k / φ^k → 1 / √5 ≠ 1`,
`Nat.fib k` is not asymptotically equivalent to `φ^k`. -/
theorem not_fib_isEquivalent_goldenRatio_pow :
    ¬ Asymptotics.IsEquivalent Filter.atTop
      (fun k : ℕ ↦ (Nat.fib k : ℝ)) (fun k : ℕ ↦ Real.goldenRatio ^ k) := by
  intro h
  have hne : ∀ᶠ k : ℕ in Filter.atTop, Real.goldenRatio ^ k ≠ 0 :=
    Filter.Eventually.of_forall fun k ↦ pow_ne_zero k Real.goldenRatio_ne_zero
  have h1 : Filter.Tendsto
      (fun k : ℕ ↦ (Nat.fib k : ℝ) / Real.goldenRatio ^ k) Filter.atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hne).mp h
  have heq : (1 : ℝ) / Real.sqrt 5 = 1 :=
    tendsto_nhds_unique tendsto_fib_div_goldenRatio_pow h1
  have hgt : (1 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  have hsq_ne : Real.sqrt 5 ≠ 0 := by positivity
  have hsq1 : Real.sqrt 5 = 1 := by
    have := congrArg (· * Real.sqrt 5) heq
    simpa [div_mul_cancel₀ _ hsq_ne] using this.symm
  linarith

/-- Exact Binet asymptotic equivalence for Fibonacci numbers: `F_k ~ φ^k / √5` as `k → ∞`. -/
theorem fib_isEquivalent_goldenRatio_pow_div_sqrt_five :
    Asymptotics.IsEquivalent Filter.atTop
      (fun k : ℕ ↦ (Nat.fib k : ℝ))
      (fun k : ℕ ↦ Real.goldenRatio ^ k / Real.sqrt 5) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have h5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hmul : Filter.Tendsto
      (fun k : ℕ ↦ ((Nat.fib k : ℝ) / Real.goldenRatio ^ k) * Real.sqrt 5)
      Filter.atTop (𝓝 1) := by
    simpa [one_div_mul_cancel h5_pos.ne'] using
      tendsto_fib_div_goldenRatio_pow.mul_const (Real.sqrt 5)
  refine hmul.congr fun k ↦ ?_
  simp only [Pi.div_apply]
  rw [div_div_eq_mul_div, div_mul_eq_mul_div]

/-- Logarithmic Fibonacci scale equivalence: `log₂ F_k ~ k * log₂ φ` as `k → ∞`, since the
additive constant `-log₂ √5` is negligible relative to `k * log₂ φ`. -/
theorem logb_two_fib_isEquivalent :
    Asymptotics.IsEquivalent Filter.atTop
      (fun k : ℕ ↦ Real.logb 2 (Nat.fib k : ℝ))
      (fun k : ℕ ↦ (k : ℝ) * Real.logb 2 Real.goldenRatio) := by
  have h5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hlogφ_pos : 0 < Real.logb 2 Real.goldenRatio :=
    Real.logb_pos one_lt_two Real.one_lt_goldenRatio
  have hg_pos : ∀ᶠ k : ℕ in Filter.atTop, 0 < Real.goldenRatio ^ k / Real.sqrt 5 :=
    Filter.Eventually.of_forall fun k ↦ div_pos (pow_pos Real.goldenRatio_pos k) h5_pos
  have hg_top : Filter.Tendsto
      (fun k : ℕ ↦ Real.logb 2 (Real.goldenRatio ^ k / Real.sqrt 5))
      Filter.atTop Filter.atTop :=
    (Real.tendsto_logb_atTop one_lt_two).comp
      ((tendsto_pow_atTop_atTop_of_one_lt Real.one_lt_goldenRatio).atTop_div_const h5_pos)
  have h1 := isEquivalent_logb_two_of_isEquivalent
    fib_isEquivalent_goldenRatio_pow_div_sqrt_five hg_pos hg_top
  have hv_top : Filter.Tendsto
      (norm ∘ fun k : ℕ ↦ (k : ℝ) * Real.logb 2 Real.goldenRatio)
      Filter.atTop Filter.atTop := by
    have hlin : Filter.Tendsto
        (fun k : ℕ ↦ (k : ℝ) * Real.logb 2 Real.goldenRatio) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hlogφ_pos
    refine hlin.congr fun k ↦ ?_
    exact (Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hlogφ_pos.le)).symm
  have h2 : Asymptotics.IsEquivalent Filter.atTop
      (fun k : ℕ ↦ (k : ℝ) * Real.logb 2 Real.goldenRatio + (-Real.logb 2 (Real.sqrt 5)))
      (fun k : ℕ ↦ (k : ℝ) * Real.logb 2 Real.goldenRatio) :=
    Asymptotics.IsEquivalent.refl.add_const_of_norm_tendsto_atTop hv_top
  refine (h1.congr_right ?_).trans h2
  refine Filter.Eventually.of_forall fun k ↦ ?_
  dsimp only
  rw [Real.logb_div (pow_ne_zero k Real.goldenRatio_ne_zero) h5_pos.ne', Real.logb_pow,
    sub_eq_add_neg]

/-- For every `k ≥ 1`, `Nat.fib k ≥ 1` and `logScale` at `1 / F_k` equals `log₂ F_k`. -/
theorem logScale_fib_of_one_le {k : ℕ} (hk : 1 ≤ k) :
    logScale (natRecipIoc01 (Nat.fib_pos.mpr hk)) = Real.logb 2 (Nat.fib k : ℝ) :=
  logScale_natRecipIoc01 (Nat.fib_pos.mpr hk)

/-- Subsequential `logScale` equivalence along positive Fibonacci indices `k + 1 ≥ 1`:
`logScale (1 / F_{k + 1}) ~ (k + 1) * log₂ φ` as `k → ∞`. -/
theorem logScale_fib_succ_isEquivalent :
    Asymptotics.IsEquivalent Filter.atTop
      (fun k : ℕ ↦ logScale (natRecipIoc01 (Nat.fib_pos.mpr (Nat.succ_pos k))))
      (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * Real.logb 2 Real.goldenRatio) := by
  simp only [logScale_natRecipIoc01]
  exact logb_two_fib_isEquivalent.comp_tendsto (Filter.tendsto_add_atTop_nat 1)

/-! ### 5. Polynomial and exponential scales, strict hierarchy, and unary idempotents -/

private theorem toList_of_pow' {α : Type*} (a : α) (n : ℕ) :
    (FreeMonoid.of a ^ n).toList = List.replicate n a := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ', ih, List.replicate_succ]

/-- Polynomial scale `φ_α(ε) = ε^{-α}` on `(0, 1]`. -/
noncomputable def polyScale (α_exp : ℝ) (ε : Ioc01) : ℝ := (ε : ℝ) ^ (-α_exp)

theorem polyScale_def (α_exp : ℝ) (ε : Ioc01) : polyScale α_exp ε = (ε : ℝ) ^ (-α_exp) := by rfl

theorem polyScale_eq_inv_rpow (α_exp : ℝ) (ε : Ioc01) :
    polyScale α_exp ε = ((ε : ℝ)⁻¹) ^ α_exp := by
  rw [polyScale_def, Real.rpow_neg (Ioc01.coe_nonneg ε), Real.inv_rpow (Ioc01.coe_nonneg ε)]

/-- Every polynomial scale `polyScale α_exp` is strictly positive on all of `(0, 1]`. -/
theorem polyScale_pos (α_exp : ℝ) (ε : Ioc01) : 0 < polyScale α_exp ε :=
  Real.rpow_pos_of_pos (Ioc01.coe_pos ε) (-α_exp)

/-- For `α_exp ≥ 0`, `polyScale α_exp ε ≥ 1` on `(0, 1]`. -/
theorem one_le_polyScale {α_exp : ℝ} (hα : 0 ≤ α_exp) (ε : Ioc01) :
    1 ≤ polyScale α_exp ε := by
  rw [polyScale_eq_inv_rpow]
  exact Real.one_le_rpow (inv_ge_one ε) hα

/-- For `α_exp > 0`, `polyScale α_exp` is strictly antitone on `(0, 1]`. -/
theorem polyScale_strictAnti {α_exp : ℝ} (hα : 0 < α_exp) : StrictAnti (polyScale α_exp) := by
  intro ε₁ ε₂ h
  rw [polyScale_eq_inv_rpow, polyScale_eq_inv_rpow]
  have hcoe : (ε₁ : ℝ) < (ε₂ : ℝ) := Subtype.coe_lt_coe.mpr h
  exact Real.rpow_lt_rpow (inv_nonneg.mpr (Ioc01.coe_nonneg ε₂))
    (inv_strictAnti₀ (Ioc01.coe_pos ε₁) hcoe) hα

/-- For `α_exp > 0`, `polyScale α_exp` diverges to `+∞` as `ε → 0⁺`. -/
theorem tendsto_polyScale_atZeroIoc {α_exp : ℝ} (hα : 0 < α_exp) :
    Filter.Tendsto (polyScale α_exp) atZeroIoc Filter.atTop := by
  have h := (tendsto_rpow_atTop hα).comp tendsto_inv_atZeroIoc_atTop
  exact h.congr fun ε ↦ (polyScale_eq_inv_rpow α_exp ε).symm

/-- For every `α_exp > 0`, `polyScale α_exp` is an admissible scale. -/
theorem isAdmissibleScale_polyScale {α_exp : ℝ} (hα : 0 < α_exp) :
    IsAdmissibleScale (polyScale α_exp) :=
  ⟨(polyScale_strictAnti hα).antitone, fun ε _ ↦ polyScale_pos α_exp ε,
    tendsto_polyScale_atZeroIoc hα⟩

/-- `logScale` is `o(polyScale α_exp)` as `ε → 0⁺` for every `α_exp > 0`. -/
theorem logScale_isLittleO_polyScale {α_exp : ℝ} (hα : 0 < α_exp) :
    Asymptotics.IsLittleO atZeroIoc logScale (polyScale α_exp) := by
  have hlog := (isLittleO_log_rpow_atTop hα).comp_tendsto tendsto_inv_atZeroIoc_atTop
  have hmul := hlog.const_mul_left (Real.log 2)⁻¹
  refine hmul.congr' (Filter.Eventually.of_forall fun ε ↦ ?_)
    (Filter.Eventually.of_forall fun ε ↦ (polyScale_eq_inv_rpow α_exp ε).symm)
  dsimp only [Function.comp_apply]
  rw [logScale_def, one_div, ← Real.log_div_log, div_eq_inv_mul]

/-- The ratio `⌊log₂(1 / ε)⌋₊ / ε^{-α}` tends to `0` as `ε → 0⁺` for every `α_exp > 0`. -/
theorem tendsto_logWindow_div_polyScale_atZeroIoc {α_exp : ℝ} (hα : 0 < α_exp) :
    Filter.Tendsto (fun ε : Ioc01 ↦ (logWindow ε : ℝ) / polyScale α_exp ε)
      atZeroIoc (𝓝 0) := by
  have hlim := (logScale_isLittleO_polyScale hα).tendsto_div_nhds_zero
  refine squeeze_zero (fun ε ↦ div_nonneg (Nat.cast_nonneg _) (polyScale_pos α_exp ε).le)
    (fun ε ↦ div_le_div_of_nonneg_right (logWindow_le_logb ε) (polyScale_pos α_exp ε).le) hlim

/-- Logarithmic-window powers `a^{⌊log₂(1 / ε)⌋₊}` and `a^{2 ⌊log₂(1 / ε)⌋₊}` remain
inequivalent under every polynomial scale `polyScale α_exp` (`α_exp > 0`). -/
theorem not_scaleWordEquiv_polyScale_logWindow_double {α : Type*} (a : α) {α_exp : ℝ}
    (hα : 0 < α_exp) :
    ¬ ScaleWordEquiv (polyScale α_exp) (logWindowPowNet a 1) (logWindowPowNet a 2) := by
  intro h
  have hlog := scaleWordEquiv_le_of_isLittleO isAdmissibleScale_logScale
    (isAdmissibleScale_polyScale hα) (logScale_isLittleO_polyScale hα) h
  exact not_asymptoticWordEquiv_logWindow_double a (scaleWordEquiv_logScale_iff.mp hlog)

/-- Exponential scale `φ_{exp}(ε) = 2^{ε⁻¹}` on `(0, 1]`. -/
noncomputable def expScale (ε : Ioc01) : ℝ := (2 : ℝ) ^ ((ε : ℝ)⁻¹)

theorem expScale_def (ε : Ioc01) : expScale ε = (2 : ℝ) ^ ((ε : ℝ)⁻¹) := by rfl

/-- `expScale` is strictly positive on `(0, 1]`. -/
theorem expScale_pos (ε : Ioc01) : 0 < expScale ε :=
  Real.rpow_pos_of_pos two_pos _

/-- `expScale` is strictly antitone on `(0, 1]`. -/
theorem expScale_strictAnti : StrictAnti expScale := by
  intro ε₁ ε₂ h
  have hcoe : (ε₁ : ℝ) < (ε₂ : ℝ) := Subtype.coe_lt_coe.mpr h
  exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two
    (inv_strictAnti₀ (Ioc01.coe_pos ε₁) hcoe)

/-- `expScale` diverges to `+∞` as `ε → 0⁺`. -/
theorem tendsto_expScale_atZeroIoc : Filter.Tendsto expScale atZeroIoc Filter.atTop :=
  (tendsto_rpow_atTop_of_base_gt_one 2 one_lt_two).comp tendsto_inv_atZeroIoc_atTop

/-- The exponential scale `expScale` is admissible. -/
theorem isAdmissibleScale_expScale : IsAdmissibleScale expScale :=
  ⟨expScale_strictAnti.antitone, fun ε _ ↦ expScale_pos ε, tendsto_expScale_atZeroIoc⟩

/-- Every polynomial scale `polyScale α_exp` (`α_exp > 0`) is `o(expScale)` as `ε → 0⁺`. -/
theorem polyScale_isLittleO_expScale {α_exp : ℝ} (hα : 0 < α_exp) :
    Asymptotics.IsLittleO atZeroIoc (polyScale α_exp) expScale := by
  have hc : 0 < Real.log 2 / α_exp := div_pos (Real.log_pos one_lt_two) hα
  have hbase : Asymptotics.IsLittleO atZeroIoc
      (fun ε : Ioc01 ↦ (ε : ℝ)⁻¹)
      (fun ε : Ioc01 ↦ Real.exp ((Real.log 2 / α_exp) * (ε : ℝ)⁻¹)) :=
    ((isLittleO_pow_exp_pos_mul_atTop 1 hc).comp_tendsto tendsto_inv_atZeroIoc_atTop).congr
      (fun _ ↦ pow_one _) (fun _ ↦ rfl)
  have hrpow := hbase.rpow hα
    (Filter.Eventually.of_forall fun ε ↦ (Real.exp_pos _).le)
  refine hrpow.congr'
    (Filter.Eventually.of_forall fun ε ↦ (polyScale_eq_inv_rpow α_exp ε).symm)
    (Filter.Eventually.of_forall fun ε ↦ ?_)
  dsimp only
  rw [← Real.exp_mul, expScale_def, Real.rpow_def_of_pos two_pos]
  congr 1
  field_simp [hα.ne']

/-- If `0 < α_exp < β_exp`, then `polyScale α_exp = o(polyScale β_exp)` as `ε → 0⁺`. -/
theorem polyScale_isLittleO_polyScale {α_exp β_exp : ℝ} (hlt : α_exp < β_exp) :
    Asymptotics.IsLittleO atZeroIoc (polyScale α_exp) (polyScale β_exp) := by
  refine Asymptotics.isLittleO_of_tendsto (fun ε h ↦ ((polyScale_pos β_exp ε).ne' h).elim) ?_
  have hlim : Filter.Tendsto (fun ε : Ioc01 ↦ (ε : ℝ) ^ (β_exp - α_exp)) atZeroIoc (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hlt)).comp tendsto_inv_atZeroIoc_atTop
    refine h.congr fun ε ↦ ?_
    rw [Function.comp_apply, Real.rpow_neg (inv_nonneg.mpr (Ioc01.coe_nonneg ε)),
      Real.inv_rpow (Ioc01.coe_nonneg ε), inv_inv]
  refine hlim.congr fun ε ↦ ?_
  rw [polyScale_def, polyScale_def, ← Real.rpow_sub (Ioc01.coe_pos ε), sub_neg_eq_add]
  ring_nf

/-- Characterization of scale-dependent unary idempotents: for an admissible scale `φ` and a
moderate word net `u` satisfying `u.1 ε = (of a)^{ℓ ε}` with `ℓ ε > 0` eventually, the class of
`u` in `ScaledGeneralizedWordMonoid α φ` is idempotent if and only if `ℓ(ε) / φ(ε) → +∞` as
`ε → 0⁺`. -/
theorem isIdempotentElem_mkScaledGeneralizedWord_unary_iff {α : Type*} {φ : Ioc01 → ℝ}
    (hφ : IsAdmissibleScale φ) {a : α} {u : ModerateWordNet α} {ℓ : Ioc01 → ℕ}
    (hu : ∀ ε : Ioc01, u.1 ε = FreeMonoid.of a ^ ℓ ε)
    (hℓ : ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ → 0 < ℓ ε) :
    IsIdempotentElem (mkScaledGeneralizedWord φ u) ↔
      Filter.Tendsto (fun ε : Ioc01 ↦ (ℓ ε : ℝ) / φ ε) atZeroIoc Filter.atTop := by
  rw [isIdempotentElem_iff, ← map_mul, mkScaledGeneralizedWord_eq_iff]
  have hsymm : ScaleWordEquiv φ (u * u) u ↔ ScaleWordEquiv φ u (u * u) :=
    ⟨ScaleWordEquiv.symm, ScaleWordEquiv.symm⟩
  rw [hsymm]
  obtain ⟨ε_pos, hε_pos, hℓ_pos⟩ := hℓ
  constructor
  · intro heq
    rw [Filter.tendsto_atTop]
    intro B
    let m : ℕ := ⌈max B 0⌉₊
    obtain ⟨ε₁, hε₁, hm⟩ := heq m
    refine eventually_atZeroIoc_iff.mpr
      ⟨min 1 (min ε₁ ε_pos), lt_min zero_lt_one (lt_min hε₁ hε_pos), fun ε hε ↦ ?_⟩
    have hlt1 : (ε : ℝ) < 1 := hε.trans_le (min_le_left _ _)
    have hrest : (ε : ℝ) < min ε₁ ε_pos := hε.trans_le (min_le_right _ _)
    have hφ_pos : 0 < φ ε := hφ.pos_of_lt_one hlt1
    have hℓ_gt : 0 < ℓ ε := hℓ_pos ε (hrest.trans_le (min_le_right _ _))
    have hne : ℓ ε ≠ 2 * ℓ ε := by omega
    have hmin_eq : min (ℓ ε) (2 * ℓ ε) = ℓ ε := by omega
    have hbound := hm ε (hrest.trans_le (min_le_left _ _))
    have hmul_pow : (u * u).1 ε = FreeMonoid.of a ^ (2 * ℓ ε) := by
      rw [ModerateWordNet.mul_apply, hu ε, ← pow_add, two_mul]
    rw [hu ε, hmul_pow, lcp_pow_single hne, lcs_pow_single hne, min_self, hmin_eq] at hbound
    have hreal : (m : ℝ) * φ ε ≤ (ℓ ε : ℝ) := ereal_le_enat_natCast_iff'.mp hbound
    have hBm : B ≤ (m : ℝ) := (le_max_left B 0).trans (Nat.le_ceil _)
    exact hBm.trans ((le_div_iff₀ hφ_pos).mpr hreal)
  · intro htend m
    obtain ⟨ε₁, hε₁, hm⟩ := eventually_atZeroIoc_iff.mp (htend.eventually_ge_atTop (m : ℝ))
    refine ⟨min 1 (min ε₁ ε_pos), lt_min zero_lt_one (lt_min hε₁ hε_pos), fun ε hε ↦ ?_⟩
    have hlt1 : (ε : ℝ) < 1 := hε.trans_le (min_le_left _ _)
    have hrest : (ε : ℝ) < min ε₁ ε_pos := hε.trans_le (min_le_right _ _)
    have hφ_pos : 0 < φ ε := hφ.pos_of_lt_one hlt1
    have hℓ_gt : 0 < ℓ ε := hℓ_pos ε (hrest.trans_le (min_le_right _ _))
    have hne : ℓ ε ≠ 2 * ℓ ε := by omega
    have hmin_eq : min (ℓ ε) (2 * ℓ ε) = ℓ ε := by omega
    have hmul_pow : (u * u).1 ε = FreeMonoid.of a ^ (2 * ℓ ε) := by
      rw [ModerateWordNet.mul_apply, hu ε, ← pow_add, two_mul]
    rw [hu ε, hmul_pow, lcp_pow_single hne, lcs_pow_single hne, min_self, hmin_eq]
    exact ereal_le_enat_natCast_iff'.mpr ((le_div_iff₀ hφ_pos).mp
      (hm ε (hrest.trans_le (min_le_left _ _))))

/-- Passing to a finer admissible scale preserves idempotency in the coarser quotient: if
`φ = o(ψ)` and `u` represents an idempotent modulo `~_ψ`, then `u` represents an idempotent
modulo `~_φ`. -/
theorem isIdempotentElem_mkScaledGeneralizedWord_of_isLittleO {α : Type*} {φ ψ : Ioc01 → ℝ}
    (hφ : IsAdmissibleScale φ) (hψ : IsAdmissibleScale ψ)
    (ho : Asymptotics.IsLittleO atZeroIoc φ ψ) {u : ModerateWordNet α}
    (hidem : IsIdempotentElem (mkScaledGeneralizedWord ψ u)) :
    IsIdempotentElem (mkScaledGeneralizedWord φ u) := by
  simpa only [scaleQuotientHom_mk] using hidem.map (scaleQuotientHom α hφ hψ ho.isBigO)

private theorem exists_logWindow_pos :
    ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ → 0 < logWindow ε := by
  obtain ⟨ε₀, hε₀, h⟩ := eventually_atZeroIoc_iff.mp
    (tendsto_logWindow_atZeroIoc.eventually_ge_atTop 1)
  exact ⟨ε₀, hε₀, fun ε hε ↦ h ε hε⟩

/-- Under `logScale`, the logarithmic-window unary net `a^{⌊log₂(1 / ε)⌋₊}` is not idempotent. -/
theorem not_isIdempotentElem_mkScaledGeneralizedWord_logScale_logWindow {α : Type*} (a : α) :
    ¬ IsIdempotentElem (mkScaledGeneralizedWord logScale (logWindowPowNet a 1)) := by
  rw [isIdempotentElem_mkScaledGeneralizedWord_unary_iff isAdmissibleScale_logScale
    (a := a) (ℓ := logWindow) (fun ε ↦ by simp) exists_logWindow_pos]
  intro htend
  have hev_le : ∀ᶠ ε : Ioc01 in atZeroIoc, (logWindow ε : ℝ) / logScale ε ≤ 1 := by
    refine eventually_atZeroIoc_iff.mpr ⟨1, zero_lt_one, fun ε hε ↦ ?_⟩
    exact (div_le_one (logScale_pos_of_lt_one hε)).mpr (logWindow_le_logb ε)
  obtain ⟨ε, h1, h2⟩ := (hev_le.and (htend.eventually_ge_atTop 2)).exists
  linarith

/-- Under any polynomial scale `polyScale α_exp` (`α_exp > 0`), the logarithmic-window unary net
`a^{⌊log₂(1 / ε)⌋₊}` is not idempotent. -/
theorem not_isIdempotentElem_mkScaledGeneralizedWord_polyScale_logWindow {α : Type*} (a : α)
    {α_exp : ℝ} (hα : 0 < α_exp) :
    ¬ IsIdempotentElem (mkScaledGeneralizedWord (polyScale α_exp) (logWindowPowNet a 1)) := by
  intro hidem
  exact not_isIdempotentElem_mkScaledGeneralizedWord_logScale_logWindow a
    (isIdempotentElem_mkScaledGeneralizedWord_of_isLittleO isAdmissibleScale_logScale
      (isAdmissibleScale_polyScale hα) (logScale_isLittleO_polyScale hα) hidem)

/-- Moderate unary word net `ε ↦ (of a)^{⌊polyScale α_exp ε⌋₊}` of polynomial length growth
`⌊ε^{-α}⌋₊`. -/
noncomputable def polyFloorPowNet {α : Type*} (a : α) (α_exp : ℝ) : ModerateWordNet α :=
  ⟨fun ε ↦ FreeMonoid.of a ^ ⌊polyScale α_exp ε⌋₊, by
    rw [mem_moderateWordSubmonoid_iff, isModerateWordNet_iff]
    let N : ℕ := ⌈max α_exp 0⌉₊
    refine ⟨N, 1, zero_lt_one, 1, zero_lt_one, fun ε _ ↦ ?_⟩
    rw [toList_of_pow', List.length_replicate, one_mul]
    have hfl : (⌊polyScale α_exp ε⌋₊ : ℝ) ≤ polyScale α_exp ε :=
      Nat.floor_le (polyScale_pos α_exp ε).le
    have hexp : α_exp ≤ (N : ℝ) := (le_max_left α_exp 0).trans (Nat.le_ceil _)
    have hrpow : polyScale α_exp ε ≤ (ε : ℝ) ^ (-(N : ℤ)) := by
      rw [polyScale_eq_inv_rpow, zpow_neg, zpow_natCast, ← inv_pow, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (inv_ge_one ε) hexp
    exact hfl.trans hrpow⟩

@[simp, grind =]
theorem polyFloorPowNet_apply {α : Type*} (a : α) (α_exp : ℝ) (ε : Ioc01) :
    (polyFloorPowNet a α_exp).1 ε = FreeMonoid.of a ^ ⌊polyScale α_exp ε⌋₊ := by rfl

private theorem tendsto_floor_div_atTop_of_isLittleO {φ ψ : Ioc01 → ℝ}
    (hφ : IsAdmissibleScale φ) (hψ : IsAdmissibleScale ψ)
    (ho : Asymptotics.IsLittleO atZeroIoc φ ψ) :
    Filter.Tendsto (fun ε : Ioc01 ↦ (⌊ψ ε⌋₊ : ℝ) / φ ε) atZeroIoc Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  let C : ℝ := max B 1
  have hC : 0 < C := by positivity
  have hsmall := Asymptotics.isLittleO_iff.mp ho (show (0 : ℝ) < 1 / (2 * C) by positivity)
  filter_upwards [hφ.eventually_pos, hψ.tendsto_atTop.eventually_ge_atTop 2, hsmall]
    with ε hφ_pos hψ2 hle
  have hψ_pos : 0 < ψ ε := by linarith
  rw [Real.norm_of_nonneg hφ_pos.le, Real.norm_of_nonneg hψ_pos.le] at hle
  have hfl : ψ ε / 2 ≤ (⌊ψ ε⌋₊ : ℝ) := by
    have hlt := Nat.lt_floor_add_one (ψ ε)
    linarith
  have hCφ : C * φ ε ≤ ψ ε / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hle hC.le
    have h2 : C * (1 / (2 * C) * ψ ε) = ψ ε / 2 := by field_simp [hC.ne']
    linarith
  have hBC : B ≤ C := le_max_left B 1
  exact hBC.trans ((le_div_iff₀ hφ_pos).mpr (hCφ.trans hfl))

/-- For `α_exp > 0`, `polyFloorPowNet a α_exp` represents an idempotent under `logScale`,
witnessing that unary idempotents exist under `logScale` and separate it from `polyScale α_exp`. -/
theorem isIdempotentElem_mkScaledGeneralizedWord_logScale_polyFloorPowNet {α : Type*} (a : α)
    {α_exp : ℝ} (hα : 0 < α_exp) :
    IsIdempotentElem (mkScaledGeneralizedWord logScale (polyFloorPowNet a α_exp)) := by
  rw [isIdempotentElem_mkScaledGeneralizedWord_unary_iff isAdmissibleScale_logScale
    (ℓ := fun ε ↦ ⌊polyScale α_exp ε⌋₊) (fun _ ↦ rfl)
    ⟨1, zero_lt_one, fun ε _ ↦ Nat.le_floor (by exact_mod_cast one_le_polyScale hα.le ε)⟩]
  exact tendsto_floor_div_atTop_of_isLittleO isAdmissibleScale_logScale
    (isAdmissibleScale_polyScale hα) (logScale_isLittleO_polyScale hα)

/-- For `α_exp > 0`, `polyFloorPowNet a α_exp` is not idempotent under `polyScale α_exp`. -/
theorem not_isIdempotentElem_mkScaledGeneralizedWord_polyScale_polyFloorPowNet {α : Type*}
    (a : α) {α_exp : ℝ} (hα : 0 < α_exp) :
    ¬ IsIdempotentElem (mkScaledGeneralizedWord (polyScale α_exp) (polyFloorPowNet a α_exp)) := by
  rw [isIdempotentElem_mkScaledGeneralizedWord_unary_iff (isAdmissibleScale_polyScale hα)
    (ℓ := fun ε ↦ ⌊polyScale α_exp ε⌋₊) (fun _ ↦ rfl)
    ⟨1, zero_lt_one, fun ε _ ↦ Nat.le_floor (by exact_mod_cast one_le_polyScale hα.le ε)⟩]
  intro htend
  have hev_le : ∀ᶠ ε : Ioc01 in atZeroIoc,
      (⌊polyScale α_exp ε⌋₊ : ℝ) / polyScale α_exp ε ≤ 1 :=
    Filter.Eventually.of_forall fun ε ↦
      (div_le_one (polyScale_pos α_exp ε)).mpr (Nat.floor_le (polyScale_pos α_exp ε).le)
  obtain ⟨ε, h1, h2⟩ := (hev_le.and (htend.eventually_ge_atTop 2)).exists
  linarith

/-- Over any nonempty alphabet `α`, every polynomial scale `polyScale α_exp` (`α_exp > 0`) is
strictly finer than `logScale`: it refines `logScale` and separates `polyFloorPowNet a α_exp`
from its square. -/
theorem scaleWordEquiv_polyScale_strictly_finer_logScale {α : Type*} [Nonempty α] {α_exp : ℝ}
    (hα : 0 < α_exp) :
    (∀ u v : ModerateWordNet α,
        ScaleWordEquiv (polyScale α_exp) u v → ScaleWordEquiv logScale u v) ∧
      ∃ u v : ModerateWordNet α,
        ScaleWordEquiv logScale u v ∧ ¬ ScaleWordEquiv (polyScale α_exp) u v := by
  refine ⟨fun _ _ h ↦ scaleWordEquiv_le_of_isLittleO isAdmissibleScale_logScale
    (isAdmissibleScale_polyScale hα) (logScale_isLittleO_polyScale hα) h, ?_⟩
  obtain ⟨a⟩ := ‹Nonempty α›
  let u := polyFloorPowNet a α_exp
  refine ⟨u, u * u, ?_, ?_⟩
  · have hidem := isIdempotentElem_mkScaledGeneralizedWord_logScale_polyFloorPowNet a hα
    rw [isIdempotentElem_iff, ← map_mul, mkScaledGeneralizedWord_eq_iff] at hidem
    exact hidem.symm
  · intro heq
    apply not_isIdempotentElem_mkScaledGeneralizedWord_polyScale_polyFloorPowNet a hα
    rw [isIdempotentElem_iff, ← map_mul, mkScaledGeneralizedWord_eq_iff]
    exact heq.symm

/-- Over any nonempty alphabet `α`, `expScale` is strictly finer than every polynomial scale
`polyScale α_exp` (`α_exp > 0`). -/
theorem scaleWordEquiv_expScale_strictly_finer_polyScale {α : Type*} [Nonempty α] {α_exp : ℝ}
    (hα : 0 < α_exp) :
    (∀ u v : ModerateWordNet α,
        ScaleWordEquiv expScale u v → ScaleWordEquiv (polyScale α_exp) u v) ∧
      ∃ u v : ModerateWordNet α,
        ScaleWordEquiv (polyScale α_exp) u v ∧ ¬ ScaleWordEquiv expScale u v := by
  refine ⟨fun _ _ h ↦ scaleWordEquiv_le_of_isLittleO (isAdmissibleScale_polyScale hα)
    isAdmissibleScale_expScale (polyScale_isLittleO_expScale hα) h, ?_⟩
  obtain ⟨a⟩ := ‹Nonempty α›
  let β_exp : ℝ := (⌈α_exp⌉₊ : ℝ) + 1
  have hlt : α_exp < β_exp := by
    have : α_exp ≤ (⌈α_exp⌉₊ : ℝ) := Nat.le_ceil α_exp
    linarith
  have hβ : 0 < β_exp := hα.trans hlt
  let u := polyFloorPowNet a β_exp
  refine ⟨u, u * u, ?_, ?_⟩
  · have hidem : IsIdempotentElem (mkScaledGeneralizedWord (polyScale α_exp) u) := by
      rw [isIdempotentElem_mkScaledGeneralizedWord_unary_iff (isAdmissibleScale_polyScale hα)
        (ℓ := fun ε ↦ ⌊polyScale β_exp ε⌋₊) (fun _ ↦ rfl)
        ⟨1, zero_lt_one, fun ε _ ↦ Nat.le_floor (by exact_mod_cast one_le_polyScale hβ.le ε)⟩]
      exact tendsto_floor_div_atTop_of_isLittleO (isAdmissibleScale_polyScale hα)
        (isAdmissibleScale_polyScale hβ) (polyScale_isLittleO_polyScale hlt)
    rw [isIdempotentElem_iff, ← map_mul, mkScaledGeneralizedWord_eq_iff] at hidem
    exact hidem.symm
  · intro heq
    have hidem : IsIdempotentElem (mkScaledGeneralizedWord expScale u) := by
      rw [isIdempotentElem_iff, ← map_mul, mkScaledGeneralizedWord_eq_iff]
      exact heq.symm
    have hnot : ¬ IsIdempotentElem (mkScaledGeneralizedWord (polyScale β_exp) u) :=
      not_isIdempotentElem_mkScaledGeneralizedWord_polyScale_polyFloorPowNet a hβ
    exact hnot (isIdempotentElem_mkScaledGeneralizedWord_of_isLittleO
      (isAdmissibleScale_polyScale hβ) isAdmissibleScale_expScale
      (polyScale_isLittleO_expScale hβ) hidem)

end Papers.arxiv_2608_20444
