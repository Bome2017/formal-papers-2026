module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanuš Kameník, "On certain fine
   properties of sequence spaces" (metadata: "On Certian Fine Properties of Sequence Spaces"),
   arXiv:2609.17143 (2026-09-15; no version suffix supplied), https://arxiv.org/abs/2609.17143.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.OrliczSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2609_17143.OrliczSpaces

import Mathlib.MeasureTheory.Measure.Prod

/-!
# Density Integral Representations for Young Functions and Complementary Functions

Formalizes the Section 4 density representation equation (`\label{E:derivace_Young}`,
`body.tex:303-314`) and its converse discrepancy (`Erratum #0b`) for Hanuš Kameník,
*On certain fine properties of sequence spaces* (`arXiv:2609.17143`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_17143.youngDensity`: left-derivative density `f` of a Young function `A`.
* `Papers.arxiv_2609_17143.youngDensityInv`: right-continuous generalized inverse
  `f⁻¹(t) = sup {τ ≥ 0 | f τ ≤ t}`.
* `Papers.arxiv_2609_17143.IsYoungFunction.lintegral_Ioc_youngDensity`,
  `Papers.arxiv_2609_17143.IsYoungFunction.lintegral_Ioi_youngDensity`,
  `Papers.arxiv_2609_17143.IsYoungFunction.exists_density_lintegral`:
  integral representation `A(t) = ∫₀ᵗ f(τ) dτ` on `[0, ∞]`.
* `Papers.arxiv_2609_17143.not_isYoungFunction_lintegral_zero_top`:
  counterexample to the unguarded density converse (`Erratum #0b`).
* `Papers.arxiv_2609_17143.isYoungFunction_lintegral_of_monotone`:
  repaired converse showing `t ↦ ∫₀ᵗ f(τ) dτ` is a Young function when `f` is non-decreasing,
  vanishes at `0`, is non-constant on `[0, ∞)`, and is finite at some positive point.
* `Papers.arxiv_2609_17143.youngComplement_lintegral_eq_lintegral_youngDensityInv`,
  `Papers.arxiv_2609_17143.IsYoungFunction.youngComplement_eq_lintegral_youngDensityInv`,
  `Papers.arxiv_2609_17143.IsYoungFunction.lintegral_Ioi_youngDensityInv`:
  complementary density integral representation `Ã(t) = ∫₀ᵗ f⁻¹(τ) dτ` on `[0, ∞]`.

## Source correspondence

* Section 4 (`body.tex:303-309`): `youngDensity`,
  `IsYoungFunction.lintegral_Ioc_youngDensity`, `IsYoungFunction.lintegral_Ioi_youngDensity`,
  `IsYoungFunction.exists_density_lintegral`, and `isYoungFunction_lintegral_of_monotone`.
* Section 4 (`body.tex:310-314`): `youngDensityInv`,
  `youngComplement_lintegral_eq_lintegral_youngDensityInv`,
  `IsYoungFunction.youngComplement_eq_lintegral_youngDensityInv`, and
  `IsYoungFunction.lintegral_Ioi_youngDensityInv`.

## Formalization Notes

* **Erratum #0b** (`body.tex:308`): The text asserts that if `f : [0, ∞) → [0, ∞]` is
  non-decreasing, non-constant on `[0, ∞)`, and satisfies `f(0) = 0`, then `A(t) = ∫₀ᵗ f(τ) dτ`
  is a Young function. For `f(0) = 0` and `f(τ) = ∞` (`τ > 0`), `A(t) = ∞` for all `t > 0`, which
  is constant on `(0, ∞)` and violates both Axiom (iv) and `∃ x₁ > 0, A x₁ < ∞`
  (`not_isYoungFunction_lintegral_zero_top`). Adding `∃ x₁ > 0, f x₁ < ∞` repairs the converse
  (`isYoungFunction_lintegral_of_monotone`).
-/

public noncomputable section

namespace Papers.arxiv_2609_17143

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### Density function and generalized inverse definitions -/

/-- Canonical monotone density function associated with `A : ℝ≥0 → ℝ≥0∞`, defined at `τ > 0`
as the supremum of difference quotients `(A τ - A s) / (τ - s)` over `0 ≤ s < τ`, and `0` at
`τ = 0`. -/
def youngDensity (A : ℝ≥0 → ℝ≥0∞) (τ : ℝ≥0) : ℝ≥0∞ :=
  if τ = 0 then 0 else ⨆ (s : ℝ≥0) (_ : s < τ), (A τ - A s) / ((τ - s : ℝ≥0) : ℝ≥0∞)

/-- Definitional unfolding of `youngDensity`. -/
theorem youngDensity_def (A : ℝ≥0 → ℝ≥0∞) :
    youngDensity A = fun τ : ℝ≥0 ↦
      if τ = 0 then 0 else ⨆ (s : ℝ≥0) (_ : s < τ), (A τ - A s) / ((τ - s : ℝ≥0) : ℝ≥0∞) :=
  (rfl)

/-- Pointwise evaluation of `youngDensity`. -/
@[simp, grind =]
theorem youngDensity_apply (A : ℝ≥0 → ℝ≥0∞) (τ : ℝ≥0) :
    youngDensity A τ =
      if τ = 0 then 0 else ⨆ (s : ℝ≥0) (_ : s < τ), (A τ - A s) / ((τ - s : ℝ≥0) : ℝ≥0∞) :=
  (rfl)

/-- The canonical density vanishes at `0`. -/
theorem youngDensity_zero (A : ℝ≥0 → ℝ≥0∞) : youngDensity A 0 = 0 := by simp

/-- Right-continuous generalized inverse `f⁻¹(t) = sup {τ ≥ 0 | f τ ≤ t}` valued in `ℝ≥0∞`. -/
def youngDensityInv (f : ℝ≥0 → ℝ≥0∞) (t : ℝ≥0) : ℝ≥0∞ :=
  ⨆ (τ : ℝ≥0) (_ : f τ ≤ (t : ℝ≥0∞)), (τ : ℝ≥0∞)

/-- Definitional unfolding of `youngDensityInv`. -/
theorem youngDensityInv_def (f : ℝ≥0 → ℝ≥0∞) :
    youngDensityInv f = fun t : ℝ≥0 ↦ ⨆ (τ : ℝ≥0) (_ : f τ ≤ (t : ℝ≥0∞)), (τ : ℝ≥0∞) := (rfl)

/-- Pointwise evaluation of `youngDensityInv`. -/
@[simp, grind =]
theorem youngDensityInv_apply (f : ℝ≥0 → ℝ≥0∞) (t : ℝ≥0) :
    youngDensityInv f t = ⨆ (τ : ℝ≥0) (_ : f τ ≤ (t : ℝ≥0∞)), (τ : ℝ≥0∞) := (rfl)

/-- Monotonicity of the generalized inverse `youngDensityInv f`. -/
theorem youngDensityInv_mono (f : ℝ≥0 → ℝ≥0∞) : Monotone (youngDensityInv f) := by
  intro t₁ t₂ ht; simp only [youngDensityInv_apply]
  exact iSup₂_mono' fun τ hτ ↦ ⟨τ, hτ.trans (ENNReal.coe_le_coe.2 ht), le_rfl⟩

/-! ### Measure-theoretic and convexity helpers -/

private lemma measurable_comp_toNNReal {f : ℝ≥0 → ℝ≥0∞} (hf : Monotone f) :
    Measurable fun τ : ℝ ↦ f τ.toNNReal :=
  hf.measurable.comp measurable_real_toNNReal

private lemma ioc_disjoint_ioc_self {a b c : ℝ} : Disjoint (Ioc a b) (Ioc b c) :=
  Set.disjoint_left.2 fun _ h1 h2 ↦ h1.2.not_gt h2.1

private lemma setLIntegral_Ioc_add {f : ℝ → ℝ≥0∞} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∫⁻ τ in Ioc a c, f τ = (∫⁻ τ in Ioc a b, f τ) + ∫⁻ τ in Ioc b c, f τ := by
  rw [← Ioc_union_Ioc_eq_Ioc hab hbc, lintegral_union measurableSet_Ioc ioc_disjoint_ioc_self]

private lemma setLIntegral_Ioo_eq_Ioc {f : ℝ → ℝ≥0∞} {a b : ℝ} (hab : a < b) :
    ∫⁻ τ in Ioo a b, f τ = ∫⁻ τ in Ioc a b, f τ := by
  symm
  rw [← Set.Ioo_union_right hab, lintegral_union (MeasurableSet.singleton b)
    (Set.disjoint_singleton_right.2 (by simp : b ∉ Ioo a b)),
    setLIntegral_measure_zero {b} f Real.volume_singleton, add_zero]

private lemma volume_Ioc_nnreal (a b : ℝ≥0) (hab : a ≤ b) :
    volume (Ioc (a : ℝ) (b : ℝ)) = ((b - a : ℝ≥0) : ℝ≥0∞) := by
  rw [Real.volume_Ioc, ← NNReal.coe_sub hab, ENNReal.ofReal_coe_nnreal]

private lemma secant_le_secant {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A) {x y z : ℝ≥0}
    (hxy : x < y) (hyz : y < z) (hz : A z < ∞) :
    (A y - A x) / ((y - x : ℝ≥0) : ℝ≥0∞) ≤ (A z - A y) / ((z - y : ℝ≥0) : ℝ≥0∞) := by
  have hx_lt : A x < ∞ := (hA.monotone (hxy.trans hyz).le).trans_lt hz
  have hy_lt : A y < ∞ := (hA.monotone hyz.le).trans_lt hz
  have hxz : x < z := hxy.trans hyz
  let θ : ℝ≥0 := (y - x) / (z - x)
  have hθ_le : θ ≤ 1 := div_le_one_of_le₀ (tsub_le_tsub_right hyz.le x) zero_le
  have hconv_id : (1 - θ) * x + θ * z = y := by
    ext
    rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_sub hθ_le, NNReal.coe_one]
    dsimp only [θ]
    rw [NNReal.coe_div, NNReal.coe_sub hxy.le, NNReal.coe_sub hxz.le]
    have hzx : (z : ℝ) - x ≠ 0 := sub_ne_zero.2 (NNReal.coe_lt_coe.2 hxz).ne'
    field_simp [hzx]; ring
  have hconv := hA.convex_le (a := x) (b := z) (tsub_add_cancel_of_le hθ_le)
  rw [hconv_id] at hconv
  have htoReal : (A y).toReal ≤ (1 - (θ : ℝ)) * (A x).toReal + (θ : ℝ) * (A z).toReal := by
    have hfin1 : ((1 - θ : ℝ≥0) : ℝ≥0∞) * A x ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top hx_lt.ne
    have hfin2 : (θ : ℝ≥0∞) * A z ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top hz.ne
    have hm := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin1, hfin2⟩) hconv
    rwa [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.coe_toReal, ENNReal.coe_toReal, NNReal.coe_sub hθ_le, NNReal.coe_one] at hm
  have hyx_pos : (0 : ℝ) < (y : ℝ) - x := sub_pos.2 (NNReal.coe_lt_coe.2 hxy)
  have hzy_pos : (0 : ℝ) < (z : ℝ) - y := sub_pos.2 (NNReal.coe_lt_coe.2 hyz)
  have hzx_pos : (0 : ℝ) < (z : ℝ) - x := sub_pos.2 (NNReal.coe_lt_coe.2 hxz)
  have hslope_real :
      ((A y).toReal - (A x).toReal) / ((y : ℝ) - x) ≤
        ((A z).toReal - (A y).toReal) / ((z : ℝ) - y) := by
    rw [div_le_div_iff₀ hyx_pos hzy_pos]
    dsimp only [θ] at htoReal
    rw [NNReal.coe_div, NNReal.coe_sub hxy.le, NNReal.coe_sub hxz.le] at htoReal
    have hmul := mul_le_mul_of_nonneg_right htoReal hzx_pos.le
    field_simp [hzx_pos.ne'] at hmul
    linarith
  have lhs_eq :
      (A y - A x) / ((y - x : ℝ≥0) : ℝ≥0∞) =
        ENNReal.ofReal (((A y).toReal - (A x).toReal) / ((y : ℝ) - x)) := by
    rw [ENNReal.ofReal_div_of_pos hyx_pos, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hy_lt.ne, ENNReal.ofReal_toReal hx_lt.ne,
      ← NNReal.coe_sub hxy.le, ENNReal.ofReal_coe_nnreal]
  have rhs_eq :
      (A z - A y) / ((z - y : ℝ≥0) : ℝ≥0∞) =
        ENNReal.ofReal (((A z).toReal - (A y).toReal) / ((z : ℝ) - y)) := by
    rw [ENNReal.ofReal_div_of_pos hzy_pos, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hz.ne, ENNReal.ofReal_toReal hy_lt.ne,
      ← NNReal.coe_sub hyz.le, ENNReal.ofReal_coe_nnreal]
  rw [lhs_eq, rhs_eq]
  exact ENNReal.ofReal_le_ofReal hslope_real

private lemma youngDensity_eq_top_of_apply_eq_top {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A)
    {τ : ℝ≥0} (hτ : 0 < τ) (htop : A τ = ∞) : youngDensity A τ = ∞ := by
  rw [youngDensity_apply, ite_eq_right hτ.ne']
  refine top_unique (le_iSup₂_of_le (0 : ℝ≥0) hτ ?_)
  rw [htop, hA.map_zero, tsub_zero, tsub_zero, ENNReal.top_div_of_ne_top ENNReal.coe_ne_top]

/-- Monotonicity of `youngDensity A` on `ℝ≥0` for any Young function `A`. -/
theorem IsYoungFunction.monotone_youngDensity {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A) :
    Monotone (youngDensity A) := by
  intro τ₁ τ₂ hle
  rcases eq_or_ne τ₁ 0 with rfl | hτ₁
  · simp
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  have hτ₂ : 0 < τ₂ := (pos_iff_ne_zero.2 hτ₁).trans hlt
  rcases eq_or_ne (A τ₂) ∞ with htop | hfin
  · rw [youngDensity_eq_top_of_apply_eq_top hA hτ₂ htop]; exact le_top
  rw [youngDensity_apply, ite_eq_right hτ₁]
  refine iSup₂_le fun s hs ↦ ?_
  refine (secant_le_secant hA hs hlt hfin.lt_top).trans ?_
  rw [youngDensity_apply, ite_eq_right hτ₂.ne']
  exact le_iSup₂_of_le τ₁ hlt le_rfl

/-- Strict positivity and finiteness of `youngDensity A` at a positive point. -/
theorem IsYoungFunction.exists_lt_top_youngDensity {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A) :
    ∃ τ : ℝ≥0, 0 < τ ∧ youngDensity A τ < ∞ := by
  obtain ⟨x₁, hx₁_pos, hx₁_lt⟩ := hA.exists_lt_top
  let τ : ℝ≥0 := x₁ / 2
  have hτ_pos : 0 < τ := half_pos hx₁_pos
  have hτ_lt : τ < x₁ := half_lt_self hx₁_pos
  refine ⟨τ, hτ_pos, ?_⟩
  have hle : youngDensity A τ ≤ (A x₁ - A τ) / ((x₁ - τ : ℝ≥0) : ℝ≥0∞) := by
    rw [youngDensity_apply, ite_eq_right hτ_pos.ne']
    exact iSup₂_le fun s hs ↦ secant_le_secant hA hs hτ_lt hx₁_lt
  refine lt_of_le_of_lt hle (ENNReal.div_lt_top (lt_of_le_of_lt tsub_le_self hx₁_lt).ne
    (ENNReal.coe_ne_zero.2 (tsub_pos_of_lt hτ_lt).ne'))

private lemma secant_le_youngDensity {A : ℝ≥0 → ℝ≥0∞} {x y : ℝ≥0}
    (hxy : x < y) : (A y - A x) / ((y - x : ℝ≥0) : ℝ≥0∞) ≤ youngDensity A y := by
  rw [youngDensity_apply, ite_eq_right (zero_le.trans_lt hxy).ne']
  exact le_iSup₂_of_le x hxy le_rfl

private lemma youngDensity_le_secant {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A) {y z : ℝ≥0}
    (hy0 : 0 < y) (hyz : y < z) (hz : A z < ∞) :
    youngDensity A y ≤ (A z - A y) / ((z - y : ℝ≥0) : ℝ≥0∞) := by
  rw [youngDensity_apply, ite_eq_right hy0.ne']
  exact iSup₂_le fun s hs ↦ secant_le_secant hA hs hyz hz

private lemma lintegral_Ioc_partition_nnreal (g : ℝ → ℝ≥0∞) (u h : ℝ≥0) (N : ℕ) :
    ∫⁻ τ in Ioc (u : ℝ) ((u + N * h : ℝ≥0) : ℝ), g τ =
      ∑ i ∈ Finset.range N,
        ∫⁻ τ in Ioc ((u + i * h : ℝ≥0) : ℝ) ((u + (i + 1) * h : ℝ≥0) : ℝ), g τ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hle₁ : (u : ℝ) ≤ ((u + N * h : ℝ≥0) : ℝ) := NNReal.coe_le_coe.2 le_self_add
    have hle₂ : ((u + N * h : ℝ≥0) : ℝ) ≤ ((u + (N + 1) * h : ℝ≥0) : ℝ) :=
      NNReal.coe_le_coe.2 (add_le_add_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.le_succ N) zero_le) u)
    simpa [Nat.cast_add, Nat.cast_one] using setLIntegral_Ioc_add hle₁ hle₂

private lemma lintegral_Ioc_youngDensity_interior {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A)
    {u v b : ℝ≥0} (hu0 : 0 < u) (huv : u < v) (hvb : v < b) (hb : A b < ∞) :
    A u + ∫⁻ τ in Ioc (u : ℝ) (v : ℝ), youngDensity A τ.toNNReal = A v := by
  let f : ℝ → ℝ≥0∞ := fun τ ↦ youngDensity A τ.toNNReal
  have hf_mono : Monotone (youngDensity A) := IsYoungFunction.monotone_youngDensity hA
  have hlower (N : ℕ) (hN : 2 ≤ N) :
      A (u + ((N - 1 : ℕ) : ℝ≥0) * ((v - u) / N)) ≤
        A u + ∫⁻ τ in Ioc (u : ℝ) (v : ℝ), f τ := by
    let h : ℝ≥0 := (v - u) / N
    have hN_pos : 0 < N := by omega
    have hh_pos : 0 < h := div_pos (tsub_pos_of_lt huv) (Nat.cast_pos.2 hN_pos)
    let x : ℕ → ℝ≥0 := fun i ↦ u + i * h
    have hx_mono : Monotone x := fun i j hij ↦
      add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hij) zero_le) u
    have hx_smono : StrictMono x := fun i j hij ↦
      add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.2 hij) hh_pos) u
    have hxN : x N = v := by
      dsimp only [x, h]
      rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hN_pos.ne'), add_tsub_cancel_of_le huv.le]
    have hstep (i : ℕ) (hi1 : 1 ≤ i) :
        A (x i) - A (x (i - 1)) ≤ ∫⁻ τ in Ioc ((x i : ℝ≥0) : ℝ) ((x (i + 1) : ℝ≥0) : ℝ), f τ := by
      have hdiff : x i - x (i - 1) = h := by
        dsimp only [x]
        rw [show (i : ℝ≥0) = ((i - 1 : ℕ) : ℝ≥0) + 1 by
          exact_mod_cast (Nat.sub_add_cancel hi1).symm, add_mul, one_mul, ← add_assoc,
          add_tsub_cancel_left]
      have hdiff' : x (i + 1) - x i = h := by
        dsimp only [x]; rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc,
          add_tsub_cancel_left]
      have hsec : (A (x i) - A (x (i - 1))) / (h : ℝ≥0∞) ≤ youngDensity A (x i) :=
        hdiff ▸ secant_le_youngDensity (hx_smono (by omega))
      have hmono_int : ∀ τ ∈ Ioc ((x i : ℝ≥0) : ℝ) ((x (i + 1) : ℝ≥0) : ℝ),
          (A (x i) - A (x (i - 1))) / (h : ℝ≥0∞) ≤ f τ := fun τ hτ ↦
        hsec.trans (hf_mono ((Real.le_toNNReal_iff_coe_le
          ((x i).coe_nonneg.trans hτ.1.le)).2 hτ.1.le))
      calc A (x i) - A (x (i - 1))
          = ((A (x i) - A (x (i - 1))) / (h : ℝ≥0∞)) * (h : ℝ≥0∞) :=
              (ENNReal.div_mul_cancel (ENNReal.coe_ne_zero.2 hh_pos.ne') ENNReal.coe_ne_top).symm
        _ = ((A (x i) - A (x (i - 1))) / (h : ℝ≥0∞)) *
              volume (Ioc ((x i : ℝ≥0) : ℝ) ((x (i + 1) : ℝ≥0) : ℝ)) := by
              rw [volume_Ioc_nnreal _ _ (hx_mono (Nat.le_succ i)), hdiff']
        _ = ∫⁻ _ in Ioc ((x i : ℝ≥0) : ℝ) ((x (i + 1) : ℝ≥0) : ℝ),
              (A (x i) - A (x (i - 1))) / (h : ℝ≥0∞) := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ τ in Ioc ((x i : ℝ≥0) : ℝ) ((x (i + 1) : ℝ≥0) : ℝ), f τ :=
              setLIntegral_mono' measurableSet_Ioc hmono_int
    have hind : ∀ k : ℕ, 1 ≤ k → A (x (k - 1)) ≤ A u +
        ∑ i ∈ Finset.range k, ∫⁻ τ in Ioc ((x i : ℝ≥0) : ℝ) ((x (i + 1) : ℝ≥0) : ℝ), f τ := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        simp only [Nat.sub_self, Finset.range_one, Finset.sum_singleton]
        simp [x]
      | succ k hk ih =>
        rw [Finset.sum_range_succ, Nat.add_sub_cancel]
        have hsum_step : A (x k) = A (x (k - 1)) + (A (x k) - A (x (k - 1))) :=
          (add_tsub_cancel_of_le (hA.monotone (hx_mono (Nat.sub_le k 1)))).symm
        calc A (x k)
            = A (x (k - 1)) + (A (x k) - A (x (k - 1))) := hsum_step
          _ ≤ (A u + ∑ i ∈ Finset.range k,
                ∫⁻ τ in Ioc ((x i : ℝ≥0) : ℝ) ((x (i + 1) : ℝ≥0) : ℝ), f τ) +
                ∫⁻ τ in Ioc ((x k : ℝ≥0) : ℝ) ((x (k + 1) : ℝ≥0) : ℝ), f τ :=
              add_le_add ih (hstep k hk)
          _ = _ := by rw [add_assoc]
    have hpart : ∫⁻ τ in Ioc (u : ℝ) (v : ℝ), f τ = ∑ i ∈ Finset.range N,
        ∫⁻ τ in Ioc ((x i : ℝ≥0) : ℝ) ((x (i + 1) : ℝ≥0) : ℝ), f τ := by
      conv_lhs => rw [← hxN]
      exact (lintegral_Ioc_partition_nnreal f u h N).trans
        (Finset.sum_congr rfl fun i _ ↦ by simp [x])
    rw [hpart]
    exact hind N (by omega)
  have hupper (N : ℕ) (hN : 2 ≤ N) :
      A (u + ((v - u) / N)) + ∫⁻ τ in Ioc (u : ℝ) (v : ℝ), f τ ≤
        A v + ((A b - A v) / ((b - v : ℝ≥0) : ℝ≥0∞)) * (((v - u) / N : ℝ≥0) : ℝ≥0∞) := by
    let h : ℝ≥0 := (v - u) / N
    have hN_pos : 0 < N := by omega
    have hh_pos : 0 < h := div_pos (tsub_pos_of_lt huv) (Nat.cast_pos.2 hN_pos)
    let x : ℕ → ℝ≥0 := fun i ↦ u + i * h
    have hx_mono : Monotone x := fun i j hij ↦
      add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hij) zero_le) u
    have hx_smono : StrictMono x := fun i j hij ↦
      add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.2 hij) hh_pos) u
    have hxN : x N = v := by
      dsimp only [x, h]
      rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hN_pos.ne'), add_tsub_cancel_of_le huv.le]
    have hdiff (i : ℕ) : x (i + 1) - x i = h := by
      dsimp only [x]
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, add_tsub_cancel_left]
    have hstep (i : ℕ) (hi : i + 1 < N) :
        ∫⁻ τ in Ioc ((x i : ℝ≥0) : ℝ) ((x (i + 1) : ℝ≥0) : ℝ), f τ ≤
          A (x (i + 2)) - A (x (i + 1)) := by
      have hxb : x (i + 2) ≤ v := hxN ▸ hx_mono (by omega)
      have hAx_lt : A (x (i + 2)) < ∞ := (hA.monotone (hxb.trans hvb.le)).trans_lt hb
      have hsec : youngDensity A (x (i + 1)) ≤
          (A (x (i + 2)) - A (x (i + 1))) / (h : ℝ≥0∞) :=
        hdiff (i + 1) ▸ youngDensity_le_secant hA
          (hu0.trans_le le_self_add)
          (hx_smono (Nat.lt_succ_self (i + 1))) hAx_lt
      have hmono_int : ∀ τ ∈ Ioc ((x i : ℝ≥0) : ℝ) ((x (i + 1) : ℝ≥0) : ℝ),
          f τ ≤ (A (x (i + 2)) - A (x (i + 1))) / (h : ℝ≥0∞) := fun τ hτ ↦
        (hf_mono (Real.toNNReal_le_iff_le_coe.2 hτ.2)).trans hsec
      calc ∫⁻ τ in Ioc ((x i : ℝ≥0) : ℝ) ((x (i + 1) : ℝ≥0) : ℝ), f τ
          ≤ ∫⁻ _ in Ioc ((x i : ℝ≥0) : ℝ) ((x (i + 1) : ℝ≥0) : ℝ),
              (A (x (i + 2)) - A (x (i + 1))) / (h : ℝ≥0∞) :=
            setLIntegral_mono' measurableSet_Ioc hmono_int
        _ = ((A (x (i + 2)) - A (x (i + 1))) / (h : ℝ≥0∞)) *
              volume (Ioc ((x i : ℝ≥0) : ℝ) ((x (i + 1) : ℝ≥0) : ℝ)) := setLIntegral_const _ _
        _ = ((A (x (i + 2)) - A (x (i + 1))) / (h : ℝ≥0∞)) * (h : ℝ≥0∞) := by
              rw [volume_Ioc_nnreal _ _ (hx_mono (Nat.le_succ i)), hdiff i]
        _ = A (x (i + 2)) - A (x (i + 1)) :=
              ENNReal.div_mul_cancel (ENNReal.coe_ne_zero.2 hh_pos.ne') ENNReal.coe_ne_top
    have hind : ∀ k : ℕ, k ≤ N - 1 →
        A (x 1) + ∑ i ∈ Finset.range k,
          ∫⁻ τ in Ioc ((x i : ℝ≥0) : ℝ) ((x (i + 1) : ℝ≥0) : ℝ), f τ ≤ A (x (k + 1)) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ← add_assoc]
        calc (A (x 1) + ∑ i ∈ Finset.range k,
                ∫⁻ τ in Ioc ((x i : ℝ≥0) : ℝ) ((x (i + 1) : ℝ≥0) : ℝ), f τ) +
                ∫⁻ τ in Ioc ((x k : ℝ≥0) : ℝ) ((x (k + 1) : ℝ≥0) : ℝ), f τ
            ≤ A (x (k + 1)) + (A (x (k + 2)) - A (x (k + 1))) :=
              add_le_add (ih (by omega)) (hstep k (by omega))
          _ = A (x (k + 2)) :=
              add_tsub_cancel_of_le (hA.monotone (hx_mono (Nat.le_succ (k + 1))))
    have htele := hind (N - 1) le_rfl
    rw [show N - 1 + 1 = N by omega, hxN] at htele
    have htail : ∫⁻ τ in Ioc ((x (N - 1) : ℝ≥0) : ℝ) ((x N : ℝ≥0) : ℝ), f τ ≤
        ((A b - A v) / ((b - v : ℝ≥0) : ℝ≥0∞)) * (h : ℝ≥0∞) := by
      have hsec : youngDensity A v ≤ (A b - A v) / ((b - v : ℝ≥0) : ℝ≥0∞) :=
        youngDensity_le_secant hA (hu0.trans huv) hvb hb
      have hmono_int : ∀ τ ∈ Ioc ((x (N - 1) : ℝ≥0) : ℝ) ((x N : ℝ≥0) : ℝ),
          f τ ≤ (A b - A v) / ((b - v : ℝ≥0) : ℝ≥0∞) := fun τ hτ ↦
        (hf_mono (Real.toNNReal_le_iff_le_coe.2 (hxN ▸ hτ.2))).trans hsec
      calc ∫⁻ τ in Ioc ((x (N - 1) : ℝ≥0) : ℝ) ((x N : ℝ≥0) : ℝ), f τ
          ≤ ∫⁻ _ in Ioc ((x (N - 1) : ℝ≥0) : ℝ) ((x N : ℝ≥0) : ℝ),
              (A b - A v) / ((b - v : ℝ≥0) : ℝ≥0∞) :=
            setLIntegral_mono' measurableSet_Ioc hmono_int
        _ = ((A b - A v) / ((b - v : ℝ≥0) : ℝ≥0∞)) *
              volume (Ioc ((x (N - 1) : ℝ≥0) : ℝ) ((x N : ℝ≥0) : ℝ)) := setLIntegral_const _ _
        _ = ((A b - A v) / ((b - v : ℝ≥0) : ℝ≥0∞)) * (h : ℝ≥0∞) := by
              rw [volume_Ioc_nnreal _ _ (hx_mono (Nat.sub_le N 1)),
                show x N - x (N - 1) = h by
                  have hN_eq : N = (N - 1) + 1 := by omega
                  conv_lhs => rw [hN_eq]
                  exact hdiff (N - 1)]
    have hsplit : ∑ i ∈ Finset.range N,
        ∫⁻ τ in Ioc ((x i : ℝ≥0) : ℝ) ((x (i + 1) : ℝ≥0) : ℝ), f τ =
        (∑ i ∈ Finset.range (N - 1),
          ∫⁻ τ in Ioc ((x i : ℝ≥0) : ℝ) ((x (i + 1) : ℝ≥0) : ℝ), f τ) +
        ∫⁻ τ in Ioc ((x (N - 1) : ℝ≥0) : ℝ) ((x N : ℝ≥0) : ℝ), f τ := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, Finset.sum_range_succ,
        show N - 1 + 1 = N by omega]
    have hpart : ∫⁻ τ in Ioc (u : ℝ) (v : ℝ), f τ = ∑ i ∈ Finset.range N,
        ∫⁻ τ in Ioc ((x i : ℝ≥0) : ℝ) ((x (i + 1) : ℝ≥0) : ℝ), f τ := by
      conv_lhs => rw [← hxN]
      exact (lintegral_Ioc_partition_nnreal f u h N).trans
        (Finset.sum_congr rfl fun i _ ↦ by simp [x])
    rw [show A (u + (v - u) / N) = A (x 1) by simp [x, h], hpart, hsplit, ← add_assoc]
    exact add_le_add htele htail
  have hinv_tend : Tendsto (fun N : ℕ ↦ (((v - u) / N : ℝ≥0))) atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    simpa [NNReal.coe_div] using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hA_cont_v : ContinuousAt A v := IsYoungFunction.continuousAt_of_lt_top hA hb hvb
  have hA_cont_u : ContinuousAt A u := IsYoungFunction.continuousAt_of_lt_top hA hb (huv.trans hvb)
  have h_lower_lim : A v ≤ A u + ∫⁻ τ in Ioc (u : ℝ) (v : ℝ), f τ := by
    have hv_tend : Tendsto (fun N : ℕ ↦ u + ((N - 1 : ℕ) : ℝ≥0) * ((v - u) / N)) atTop (𝓝 v) := by
      rw [← NNReal.tendsto_coe]
      have hsub : Tendsto (fun N : ℕ ↦ ((v : ℝ) - ((v : ℝ) - u) / N)) atTop (𝓝 (v : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (v : ℝ))).sub
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      refine hsub.congr' (eventually_atTop.2 ⟨1, fun N hN ↦ ?_⟩)
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      dsimp only
      rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
        NNReal.coe_natCast, NNReal.coe_sub huv.le, Nat.cast_sub hN, Nat.cast_one]
      field_simp [hN0]; ring
    exact le_of_tendsto (hA_cont_v.tendsto.comp hv_tend)
      (eventually_atTop.2 ⟨2, fun N hN ↦ hlower N hN⟩)
  have h_upper_lim : A u + ∫⁻ τ in Ioc (u : ℝ) (v : ℝ), f τ ≤ A v := by
    have hu_tend : Tendsto (fun N : ℕ ↦ u + (v - u) / N) atTop (𝓝 u) := by
      simpa using tendsto_const_nhds.add hinv_tend
    have hM_fin : ((A b - A v) / ((b - v : ℝ≥0) : ℝ≥0∞)) ≠ ∞ :=
      (ENNReal.div_lt_top (lt_of_le_of_lt tsub_le_self hb).ne
        (ENNReal.coe_ne_zero.2 (tsub_pos_of_lt hvb).ne')).ne
    have herr_tend : Tendsto (fun N : ℕ ↦
        ((A b - A v) / ((b - v : ℝ≥0) : ℝ≥0∞)) * (((v - u) / N : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_coe.2 hinv_tend) (Or.inr hM_fin)
    exact le_of_tendsto_of_tendsto
      ((hA_cont_u.tendsto.comp hu_tend).add tendsto_const_nhds)
      (by simpa using (tendsto_const_nhds (x := A v)).add herr_tend)
      (eventually_atTop.2 ⟨2, fun N hN ↦ hupper N hN⟩)
  exact le_antisymm h_upper_lim h_lower_lim

/-- Density integral representation for every Young function `A` and `t ≥ 0`:
`A t = ∫⁻ τ in Ioc 0 t, youngDensity A τ.toNNReal ∂volume`. -/
theorem IsYoungFunction.lintegral_Ioc_youngDensity {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A)
    (t : ℝ≥0) :
    A t = ∫⁻ τ in Ioc (0 : ℝ) (t : ℝ), youngDensity A τ.toNNReal ∂volume := by
  let f : ℝ → ℝ≥0∞ := fun τ ↦ youngDensity A τ.toNNReal
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [hA.map_zero]
  have ht_pos : 0 < t := pos_iff_ne_zero.2 ht0
  by_cases hfin_lt : ∀ v : ℝ≥0, v < t → A v < ∞
  · let u : ℕ → ℝ≥0 := fun n ↦ t / (n + 3 : ℕ)
    let v : ℕ → ℝ≥0 := fun n ↦ t * ((n + 2 : ℕ) : ℝ≥0) / ((n + 3 : ℕ) : ℝ≥0)
    let b : ℕ → ℝ≥0 := fun n ↦ (v n + t) / 2
    have hu_pos (n : ℕ) : 0 < u n := div_pos ht_pos (Nat.cast_pos.2 (by omega))
    have huv (n : ℕ) : u n < v n := by
      dsimp only [u, v]
      rw [div_lt_div_iff_of_pos_right (Nat.cast_pos.2 (by omega : 0 < n + 3))]
      exact lt_mul_of_one_lt_right ht_pos (by exact_mod_cast (by omega : 1 < n + 2))
    have hvt (n : ℕ) : v n < t := by
      dsimp only [v]
      rw [div_lt_iff₀ (Nat.cast_pos.2 (by omega : 0 < n + 3))]
      exact mul_lt_mul_of_pos_left (by exact_mod_cast (by omega : n + 2 < n + 3)) ht_pos
    have hvb (n : ℕ) : v n < b n := by
      rw [← NNReal.coe_lt_coe]; dsimp only [b]; push_cast
      linarith [NNReal.coe_lt_coe.2 (hvt n)]
    have hbt (n : ℕ) : b n < t := by
      rw [← NNReal.coe_lt_coe]; dsimp only [b]; push_cast
      linarith [NNReal.coe_lt_coe.2 (hvt n)]
    have heq_n (n : ℕ) : A (u n) + ∫⁻ τ in Ioc (u n : ℝ) (v n : ℝ), f τ = A (v n) :=
      lintegral_Ioc_youngDensity_interior hA (hu_pos n) (huv n) (hvb n) (hfin_lt (b n) (hbt n))
    have hu_anti : Antitone u := fun i j hij ↦
      div_le_div_of_nonneg_left ht_pos.le (Nat.cast_pos.2 (by omega)) (by exact_mod_cast (by omega))
    have hv_mono : Monotone v := fun i j hij ↦ by
      dsimp only [v]
      rw [div_le_div_iff₀ (Nat.cast_pos.2 (by omega : 0 < i + 3))
        (Nat.cast_pos.2 (by omega : 0 < j + 3))]
      have hcross : (i + 2 : ℕ) * (j + 3) ≤ (j + 2) * (i + 3) := by nlinarith
      calc t * ((i + 2 : ℕ) : ℝ≥0) * ((j + 3 : ℕ) : ℝ≥0)
          = t * (((i + 2 : ℕ) * (j + 3) : ℕ) : ℝ≥0) := by push_cast; ring
        _ ≤ t * (((j + 2 : ℕ) * (i + 3) : ℕ) : ℝ≥0) :=
            mul_le_mul_of_nonneg_left (Nat.cast_le.2 hcross) zero_le
        _ = t * ((j + 2 : ℕ) : ℝ≥0) * ((i + 3 : ℕ) : ℝ≥0) := by push_cast; ring
    have hI_dir : Directed (· ⊆ ·) (fun n : ℕ ↦ Ioc (u n : ℝ) (v n : ℝ)) := fun i j ↦
      ⟨max i j, Ioc_subset_Ioc (NNReal.coe_le_coe.2 (hu_anti (le_max_left i j)))
          (NNReal.coe_le_coe.2 (hv_mono (le_max_left i j))),
        Ioc_subset_Ioc (NNReal.coe_le_coe.2 (hu_anti (le_max_right i j)))
          (NNReal.coe_le_coe.2 (hv_mono (le_max_right i j)))⟩
    have hunion : (⋃ n : ℕ, Ioc (u n : ℝ) (v n : ℝ)) = Ioo (0 : ℝ) (t : ℝ) := by
      ext τ; simp only [mem_iUnion, mem_Ioc, mem_Ioo]
      refine ⟨fun ⟨n, h1, h2⟩ ↦ ⟨(NNReal.coe_pos.2 (hu_pos n)).trans h1,
          h2.trans_lt (NNReal.coe_lt_coe.2 (hvt n))⟩,
        fun ⟨hτ0, hτt⟩ ↦ ?_⟩
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((t : ℝ) / τ)
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((t : ℝ) / ((t : ℝ) - τ))
      let n := max N₁ N₂
      refine ⟨n, ?_, ?_⟩
      · change (t : ℝ) / ((n + 3 : ℕ) : ℝ) < τ
        rw [div_lt_iff₀ (Nat.cast_pos.2 (by omega))]
        have hlt : (t : ℝ) / τ < ((n + 3 : ℕ) : ℝ) := hN₁.trans (Nat.cast_lt.2 (by omega))
        exact ((div_lt_iff₀ hτ0).1 hlt).trans_eq (mul_comm _ _)
      · change τ ≤ (t : ℝ) * ((n + 2 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ)
        rw [le_div_iff₀ (Nat.cast_pos.2 (by omega))]
        have hlt : (t : ℝ) / ((t : ℝ) - τ) < ((n + 3 : ℕ) : ℝ) :=
          hN₂.trans (Nat.cast_lt.2 (by omega))
        have hm := ((div_lt_iff₀ (sub_pos.2 hτt)).1 hlt).le
        push_cast at hm ⊢
        linarith
    have hI_sup : (⨆ n : ℕ, ∫⁻ τ in Ioc (u n : ℝ) (v n : ℝ), f τ) =
        ∫⁻ τ in Ioc (0 : ℝ) (t : ℝ), f τ := by
      rw [← setLIntegral_Ioo_eq_Ioc (NNReal.coe_pos.2 ht_pos), ← hunion,
        setLIntegral_iUnion_of_directed f hI_dir]
    have hI_tend : Tendsto (fun n : ℕ ↦ ∫⁻ τ in Ioc (u n : ℝ) (v n : ℝ), f τ)
        atTop (𝓝 (∫⁻ τ in Ioc (0 : ℝ) (t : ℝ), f τ)) := by
      rw [← hI_sup]
      exact tendsto_atTop_iSup fun i j hij ↦ lintegral_mono_set
        (Ioc_subset_Ioc (NNReal.coe_le_coe.2 (hu_anti hij)) (NNReal.coe_le_coe.2 (hv_mono hij)))
    have hu_tend_0 : Tendsto u atTop (𝓝 0) := by
      rw [← NNReal.tendsto_coe]
      simpa [u] using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3))
    have hv_tend_t : Tendsto v atTop (𝓝[≤] t) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun n ↦ (hvt n).le)
      rw [← NNReal.tendsto_coe]
      have h1 : Tendsto (fun n : ℕ ↦ (t : ℝ) - (t : ℝ) / ((n + 3 : ℕ) : ℝ)) atTop (𝓝 (t : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (t : ℝ))).sub (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)))
      refine h1.congr fun n ↦ ?_
      change (t : ℝ) - (t : ℝ) / ((n + 3 : ℕ) : ℝ) = (t : ℝ) * ((n + 2 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ)
      have hn0 : ((n + 3 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      push_cast; field_simp [hn0]; ring
    have hAu_tend : Tendsto (fun n : ℕ ↦ A (u n)) atTop (𝓝 0) := by
      rw [← hA.map_zero]
      exact (IsYoungFunction.continuousAt_of_lt_top hA (hfin_lt (b 0) (hbt 0))
        (((hu_pos 0).trans (huv 0)).trans (hvb 0))).tendsto.comp hu_tend_0
    have hAv_tend : Tendsto (fun n : ℕ ↦ A (v n)) atTop (𝓝 (A t)) :=
      (hA.continuousWithinAt_Iic t).tendsto.comp hv_tend_t
    have hsum_tend := hAu_tend.add hI_tend
    rw [zero_add] at hsum_tend
    exact (tendsto_nhds_unique (hsum_tend.congr fun n ↦ heq_n n) hAv_tend).symm
  · push Not at hfin_lt
    obtain ⟨s, hst, hs_inf⟩ := hfin_lt
    have hs_top : A s = ∞ := top_unique hs_inf
    have hA_top : A t = ∞ := top_unique (hs_top ▸ hA.monotone hst.le)
    rw [hA_top]
    have hIoc_sub : Ioc (s : ℝ) (t : ℝ) ⊆ Ioc (0 : ℝ) (t : ℝ) :=
      Ioc_subset_Ioc s.coe_nonneg le_rfl
    have hval : ∀ τ ∈ Ioc (s : ℝ) (t : ℝ), f τ = ∞ := fun τ hτ ↦ by
      have hsτ : s < τ.toNNReal := Real.lt_toNNReal_iff_coe_lt.2 hτ.1
      exact youngDensity_eq_top_of_apply_eq_top hA (zero_le.trans_lt hsτ)
        (top_unique (hs_top ▸ hA.monotone hsτ.le))
    have hvol_pos : 0 < volume (Ioc (s : ℝ) (t : ℝ)) := by
      rw [volume_Ioc_nnreal s t hst.le, ENNReal.coe_pos]
      exact tsub_pos_of_lt hst
    symm; refine top_unique ?_
    calc ∞ = ∫⁻ _ in Ioc (s : ℝ) (t : ℝ), ∞ := by
            rw [setLIntegral_const, ENNReal.top_mul hvol_pos.ne']
      _ = ∫⁻ τ in Ioc (s : ℝ) (t : ℝ), f τ :=
            setLIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ (hval τ hτ).symm
      _ ≤ ∫⁻ τ in Ioc (0 : ℝ) (t : ℝ), f τ := lintegral_mono_set hIoc_sub

/-- Density integral at `∞`: `∫⁻ τ in Ioi 0, youngDensity A τ.toNNReal ∂volume = ∞` for every
Young function `A`. -/
theorem IsYoungFunction.lintegral_Ioi_youngDensity {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A) :
    ∫⁻ τ in Ioi (0 : ℝ), youngDensity A τ.toNNReal ∂volume = ∞ := by
  have hun : (⋃ n : ℕ, Ioc (0 : ℝ) ((n : ℝ≥0) : ℝ)) = Ioi (0 : ℝ) := by
    ext τ; simp only [mem_iUnion, mem_Ioc, mem_Ioi, NNReal.coe_natCast]
    refine ⟨fun ⟨_, h1, _⟩ ↦ h1, fun hτ ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_ge τ
    exact ⟨n, hτ, hn⟩
  have hdir : Directed (· ⊆ ·) (fun n : ℕ ↦ Ioc (0 : ℝ) ((n : ℝ≥0) : ℝ)) := fun i j ↦
    ⟨max i j, Ioc_subset_Ioc_right (Nat.cast_le.2 (le_max_left i j)),
      Ioc_subset_Ioc_right (Nat.cast_le.2 (le_max_right i j))⟩
  rw [← hun, setLIntegral_iUnion_of_directed _ hdir]
  simp_rw [← IsYoungFunction.lintegral_Ioc_youngDensity hA]
  exact ENNReal.eq_top_of_forall_nnreal_le fun M ↦ by
    obtain ⟨N₀, hN₀⟩ :=
      eventually_atTop.1 (ENNReal.tendsto_nhds_top_iff_nnreal.1 hA.tendsto_atTop M)
    obtain ⟨n, hn⟩ := exists_nat_ge N₀
    exact (hN₀ (n : ℝ≥0) hn).le.trans (le_iSup (fun m : ℕ ↦ A (m : ℝ≥0)) n)

/-- Every Young function has a non-vanishing density (`∃ τ, 0 < youngDensity A τ`). -/
theorem IsYoungFunction.exists_pos_youngDensity {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A) :
    ∃ τ : ℝ≥0, 0 < youngDensity A τ := by
  obtain ⟨x₂, hx₂⟩ := hA.exists_pos
  refine ⟨x₂, by_contra fun hle ↦ ?_⟩
  have h0 : youngDensity A x₂ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hle)
  have hzero : ∀ τ ∈ Ioc (0 : ℝ) (x₂ : ℝ), youngDensity A τ.toNNReal = 0 := fun τ hτ ↦
    nonpos_iff_eq_zero.1 (((IsYoungFunction.monotone_youngDensity hA)
      (Real.toNNReal_le_iff_le_coe.2 hτ.2)).trans_eq h0)
  rw [IsYoungFunction.lintegral_Ioc_youngDensity hA x₂,
    setLIntegral_congr_fun measurableSet_Ioc hzero, lintegral_zero] at hx₂
  exact lt_irrefl 0 hx₂

/-- Every Young function admits a monotone density `f : ℝ≥0 → ℝ≥0∞` with `f 0 = 0`, finite
somewhere on `(0, ∞)`, strictly positive somewhere, and `A t = ∫⁻ τ in Ioc 0 t, f τ.toNNReal`
(with `∫⁻ τ in Ioi 0, f τ.toNNReal = ∞`). -/
theorem IsYoungFunction.exists_density_lintegral {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A) :
    ∃ f : ℝ≥0 → ℝ≥0∞, f 0 = 0 ∧ Monotone f ∧ (∃ x₁ : ℝ≥0, 0 < x₁ ∧ f x₁ < ∞) ∧
      (∃ x₂ : ℝ≥0, 0 < f x₂) ∧
      (∀ t : ℝ≥0, A t = ∫⁻ τ in Ioc (0 : ℝ) (t : ℝ), f τ.toNNReal ∂volume) ∧
      (∫⁻ τ in Ioi (0 : ℝ), f τ.toNNReal ∂volume = ∞) :=
  ⟨youngDensity A, youngDensity_zero A, IsYoungFunction.monotone_youngDensity hA,
    IsYoungFunction.exists_lt_top_youngDensity hA, IsYoungFunction.exists_pos_youngDensity hA,
    IsYoungFunction.lintegral_Ioc_youngDensity hA, IsYoungFunction.lintegral_Ioi_youngDensity hA⟩

/-! ### Converse integral theorem and Erratum #0b counterexample -/

/-- Counterexample refuting the unguarded density converse: `f τ = if τ = 0 then 0 else ∞` is
monotone, non-constant on `[0, ∞)`, and satisfies `f 0 = 0`, yet `t ↦ ∫⁻ τ in Ioc 0 t, f τ`
is constant on `(0, ∞)` (equal to `∞`) and is not a Young function. -/
theorem not_isYoungFunction_lintegral_zero_top :
    let f : ℝ≥0 → ℝ≥0∞ := fun τ ↦ if τ = 0 then 0 else ∞
    let A : ℝ≥0 → ℝ≥0∞ := fun t ↦ ∫⁻ τ in Ioc (0 : ℝ) (t : ℝ), f τ.toNNReal ∂volume
    f 0 = 0 ∧ Monotone f ∧ f 0 ≠ f 1 ∧ (∀ x y : ℝ≥0, 0 < x → 0 < y → A x = A y) ∧
      ¬ IsYoungFunction A := by
  intro f A
  have hmono : Monotone f := fun a b hab ↦ by
    dsimp only [f]; split_ifs with ha hb hb
    exacts [le_rfl, zero_le, absurd (nonpos_iff_eq_zero.1 (hab.trans_eq hb)) ha, le_rfl]
  have htop : ∀ x : ℝ≥0, 0 < x → A x = ∞ := fun x hx ↦ by
    have hval : ∀ τ ∈ Ioc (0 : ℝ) (x : ℝ), f τ.toNNReal = ∞ := fun τ hτ ↦ by
      have hne : τ.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hτ.1).ne'
      simp [f, hne]
    have hvol : 0 < volume (Ioc (0 : ℝ) (x : ℝ)) := by
      rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_coe_nnreal, ENNReal.coe_pos]; exact hx
    dsimp only [A]; rw [setLIntegral_congr_fun measurableSet_Ioc hval, setLIntegral_const,
      ENNReal.top_mul hvol.ne']
  refine ⟨by simp [f], hmono, by simp [f], fun x y hx hy ↦ (htop x hx).trans (htop y hy).symm,
    fun hA ↦ ?_⟩
  obtain ⟨x₁, hx₁, hx₁_lt⟩ := hA.exists_lt_top
  rw [htop x₁ hx₁] at hx₁_lt
  exact lt_irrefl ∞ hx₁_lt

/-- Repaired density converse: if `f : ℝ≥0 → ℝ≥0∞` satisfies `f 0 = 0`, `Monotone f`,
`∃ x₁ > 0, f x₁ < ∞`, and `∃ x₂, f x₂ ≠ f 0`, then `t ↦ ∫⁻ τ in Ioc 0 t, f τ.toNNReal` is a
Young function. -/
theorem isYoungFunction_lintegral_of_monotone {f : ℝ≥0 → ℝ≥0∞} (hf0 : f 0 = 0)
    (hf_mono : Monotone f) (hx₁ : ∃ x₁ : ℝ≥0, 0 < x₁ ∧ f x₁ < ∞)
    (hnc : ∃ x₂ : ℝ≥0, f x₂ ≠ f 0) :
    IsYoungFunction (fun t : ℝ≥0 ↦ ∫⁻ τ in Ioc (0 : ℝ) (t : ℝ), f τ.toNNReal ∂volume) := by
  let A : ℝ≥0 → ℝ≥0∞ := fun t ↦ ∫⁻ τ in Ioc (0 : ℝ) (t : ℝ), f τ.toNNReal ∂volume
  have hA0 : A 0 = 0 := by simp [A]
  have hA_mono : Monotone A := fun a b hab ↦
    lintegral_mono_set (Ioc_subset_Ioc_right (NNReal.coe_le_coe.2 hab))
  have hconv_le (a b t₁ t₂ : ℝ≥0) (hab : a ≤ b) (ht : t₁ + t₂ = 1) :
      A (t₁ * a + t₂ * b) ≤ (t₁ : ℝ≥0∞) * A a + (t₂ : ℝ≥0∞) * A b := by
    let c : ℝ≥0 := t₁ * a + t₂ * b
    have hac : a ≤ c := by
      calc a = (t₁ + t₂) * a := by rw [ht, one_mul]
        _ = t₁ * a + t₂ * a := add_mul _ _ _
        _ ≤ t₁ * a + t₂ * b := add_le_add_right (mul_le_mul_of_nonneg_left hab zero_le) _
    have hcb : c ≤ b := by
      calc t₁ * a + t₂ * b ≤ t₁ * b + t₂ * b :=
            add_le_add_left (mul_le_mul_of_nonneg_left hab zero_le) _
        _ = (t₁ + t₂) * b := (add_mul _ _ _).symm
        _ = b := by rw [ht, one_mul]
    have hca : c - a = t₂ * (b - a) := by
      ext
      have ht1 : (t₁ : ℝ) + (t₂ : ℝ) = 1 := by exact_mod_cast ht
      rw [NNReal.coe_sub hac, NNReal.coe_mul, NNReal.coe_sub hab]
      change (t₁ : ℝ) * (a : ℝ) + (t₂ : ℝ) * (b : ℝ) - (a : ℝ) = (t₂ : ℝ) * ((b : ℝ) - (a : ℝ))
      linarith [show (a : ℝ) = ((t₁ : ℝ) + (t₂ : ℝ)) * (a : ℝ) by rw [ht1, one_mul]]
    have hbc : b - c = t₁ * (b - a) := by
      ext
      have ht1 : (t₁ : ℝ) + (t₂ : ℝ) = 1 := by exact_mod_cast ht
      rw [NNReal.coe_sub hcb, NNReal.coe_mul, NNReal.coe_sub hab]
      change (b : ℝ) - ((t₁ : ℝ) * (a : ℝ) + (t₂ : ℝ) * (b : ℝ)) = (t₁ : ℝ) * ((b : ℝ) - (a : ℝ))
      linarith [show (b : ℝ) = ((t₁ : ℝ) + (t₂ : ℝ)) * (b : ℝ) by rw [ht1, one_mul]]
    have hAc : A c = A a + ∫⁻ τ in Ioc (a : ℝ) (c : ℝ), f τ.toNNReal := by
      dsimp only [A]; exact setLIntegral_Ioc_add a.coe_nonneg (NNReal.coe_le_coe.2 hac)
    have hAb : A b = A c + ∫⁻ τ in Ioc (c : ℝ) (b : ℝ), f τ.toNNReal := by
      dsimp only [A]; exact setLIntegral_Ioc_add c.coe_nonneg (NNReal.coe_le_coe.2 hcb)
    have hIac : ∫⁻ τ in Ioc (a : ℝ) (c : ℝ), f τ.toNNReal ≤
        f c * (t₂ : ℝ≥0∞) * ((b - a : ℝ≥0) : ℝ≥0∞) := by
      calc ∫⁻ τ in Ioc (a : ℝ) (c : ℝ), f τ.toNNReal
          ≤ ∫⁻ _ in Ioc (a : ℝ) (c : ℝ), f c := setLIntegral_mono' measurableSet_Ioc fun τ hτ ↦
              hf_mono (Real.toNNReal_le_iff_le_coe.2 hτ.2)
        _ = f c * volume (Ioc (a : ℝ) (c : ℝ)) := setLIntegral_const _ _
        _ = f c * ((t₂ * (b - a) : ℝ≥0) : ℝ≥0∞) := by
              rw [volume_Ioc_nnreal a c hac, hca]
        _ = f c * (t₂ : ℝ≥0∞) * ((b - a : ℝ≥0) : ℝ≥0∞) := by push_cast; ring
    have hIcb : f c * (t₁ : ℝ≥0∞) * ((b - a : ℝ≥0) : ℝ≥0∞) ≤
        ∫⁻ τ in Ioc (c : ℝ) (b : ℝ), f τ.toNNReal := by
      calc f c * (t₁ : ℝ≥0∞) * ((b - a : ℝ≥0) : ℝ≥0∞)
          = f c * ((t₁ * (b - a) : ℝ≥0) : ℝ≥0∞) := by push_cast; ring
        _ = f c * volume (Ioc (c : ℝ) (b : ℝ)) := by rw [volume_Ioc_nnreal c b hcb, hbc]
        _ = ∫⁻ _ in Ioc (c : ℝ) (b : ℝ), f c := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ τ in Ioc (c : ℝ) (b : ℝ), f τ.toNNReal :=
            setLIntegral_mono' measurableSet_Ioc fun τ hτ ↦
              hf_mono ((Real.le_toNNReal_iff_coe_le (c.coe_nonneg.trans hτ.1.le)).2 hτ.1.le)
    have hmid : (t₁ : ℝ≥0∞) * ∫⁻ τ in Ioc (a : ℝ) (c : ℝ), f τ.toNNReal ≤
        (t₂ : ℝ≥0∞) * ∫⁻ τ in Ioc (c : ℝ) (b : ℝ), f τ.toNNReal := by
      calc (t₁ : ℝ≥0∞) * ∫⁻ τ in Ioc (a : ℝ) (c : ℝ), f τ.toNNReal
          ≤ (t₁ : ℝ≥0∞) * (f c * (t₂ : ℝ≥0∞) * ((b - a : ℝ≥0) : ℝ≥0∞)) :=
            mul_le_mul_of_nonneg_left hIac zero_le
        _ = (t₂ : ℝ≥0∞) * (f c * (t₁ : ℝ≥0∞) * ((b - a : ℝ≥0) : ℝ≥0∞)) := by ring
        _ ≤ (t₂ : ℝ≥0∞) * ∫⁻ τ in Ioc (c : ℝ) (b : ℝ), f τ.toNNReal :=
            mul_le_mul_of_nonneg_left hIcb zero_le
    have ht_enn : (t₁ : ℝ≥0∞) + (t₂ : ℝ≥0∞) = 1 := by exact_mod_cast ht
    calc A c = ((t₁ : ℝ≥0∞) + (t₂ : ℝ≥0∞)) * A c := by rw [ht_enn, one_mul]
      _ = (t₁ : ℝ≥0∞) * (A a + ∫⁻ τ in Ioc (a : ℝ) (c : ℝ), f τ.toNNReal) +
            (t₂ : ℝ≥0∞) * A c := by rw [add_mul, hAc]
      _ = (t₁ : ℝ≥0∞) * A a + (t₂ : ℝ≥0∞) * A c +
            (t₁ : ℝ≥0∞) * ∫⁻ τ in Ioc (a : ℝ) (c : ℝ), f τ.toNNReal := by ring
      _ ≤ (t₁ : ℝ≥0∞) * A a + (t₂ : ℝ≥0∞) * A c +
            (t₂ : ℝ≥0∞) * ∫⁻ τ in Ioc (c : ℝ) (b : ℝ), f τ.toNNReal := add_le_add le_rfl hmid
      _ = (t₁ : ℝ≥0∞) * A a + (t₂ : ℝ≥0∞) * (A c + ∫⁻ τ in Ioc (c : ℝ) (b : ℝ), f τ.toNNReal) :=
          by ring
      _ = (t₁ : ℝ≥0∞) * A a + (t₂ : ℝ≥0∞) * A b := by rw [← hAb]
  refine isYoungFunction_iff.2 ⟨hA0, fun a b t₁ t₂ ht ↦ ?_, fun x ↦ ?_, ⟨?_, ?_⟩⟩
  · rcases le_total a b with hab | hba
    · exact hconv_le a b t₁ t₂ hab ht
    · simpa only [add_comm] using hconv_le b a t₂ t₁ hba (add_comm t₁ t₂ ▸ ht)
  · refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
    · rcases eq_or_ne x 0 with rfl | hx0
      · simp at hc
      have hx_pos : 0 < x := pos_iff_ne_zero.2 hx0
      let v : ℕ → ℝ≥0 := fun n ↦ x * ((n + 1 : ℕ) : ℝ≥0) / ((n + 2 : ℕ) : ℝ≥0)
      have hv_lt (n : ℕ) : v n < x := by
        dsimp only [v]; rw [div_lt_iff₀ (Nat.cast_pos.2 (by omega : 0 < n + 2))]
        exact mul_lt_mul_of_pos_left (by exact_mod_cast (by omega : n + 1 < n + 2)) hx_pos
      have hv_mono : Monotone v := fun i j hij ↦ by
        dsimp only [v]
        rw [div_le_div_iff₀ (Nat.cast_pos.2 (by omega : 0 < i + 2))
          (Nat.cast_pos.2 (by omega : 0 < j + 2))]
        have hcross : (i + 1 : ℕ) * (j + 2) ≤ (j + 1) * (i + 2) := by nlinarith
        calc x * ((i + 1 : ℕ) : ℝ≥0) * ((j + 2 : ℕ) : ℝ≥0)
            = x * (((i + 1 : ℕ) * (j + 2) : ℕ) : ℝ≥0) := by push_cast; ring
          _ ≤ x * (((j + 1 : ℕ) * (i + 2) : ℕ) : ℝ≥0) :=
              mul_le_mul_of_nonneg_left (Nat.cast_le.2 hcross) zero_le
          _ = x * ((j + 1 : ℕ) : ℝ≥0) * ((i + 2 : ℕ) : ℝ≥0) := by push_cast; ring
      have hdir : Directed (· ⊆ ·) (fun n : ℕ ↦ Ioc (0 : ℝ) (v n : ℝ)) := fun i j ↦
        ⟨max i j, Ioc_subset_Ioc_right (NNReal.coe_le_coe.2 (hv_mono (le_max_left i j))),
          Ioc_subset_Ioc_right (NNReal.coe_le_coe.2 (hv_mono (le_max_right i j)))⟩
      have hun : (⋃ n : ℕ, Ioc (0 : ℝ) (v n : ℝ)) = Ioo (0 : ℝ) (x : ℝ) := by
        ext τ; simp only [mem_iUnion, mem_Ioc, mem_Ioo]
        refine ⟨fun ⟨n, h1, h2⟩ ↦ ⟨h1, h2.trans_lt (NNReal.coe_lt_coe.2 (hv_lt n))⟩,
          fun ⟨hτ0, hτx⟩ ↦ ?_⟩
        obtain ⟨n, hn⟩ := exists_nat_gt ((x : ℝ) / ((x : ℝ) - τ))
        refine ⟨n, hτ0, ?_⟩
        change τ ≤ (x : ℝ) * ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)
        rw [le_div_iff₀ (Nat.cast_pos.2 (by omega))]
        have hm := ((div_lt_iff₀ (sub_pos.2 hτx)).1
          (hn.trans (Nat.cast_lt.2 (Nat.lt_add_of_pos_right (by omega : 0 < 2))))).le
        push_cast at hm ⊢
        linarith
      have hsup : (⨆ n : ℕ, A (v n)) = A x := by
        dsimp only [A]
        rw [← setLIntegral_Ioo_eq_Ioc (NNReal.coe_pos.2 hx_pos), ← hun,
          setLIntegral_iUnion_of_directed _ hdir]
      dsimp only [A] at hsup hc
      rw [← hsup, lt_iSup_iff] at hc
      obtain ⟨n, hn⟩ := hc
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (hv_lt n))] with y hy
      exact hn.trans_le (hA_mono hy.le)
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hA_mono hy).trans_lt hc
  · obtain ⟨x₁, hx₁_pos, hx₁_lt⟩ := hx₁
    refine ⟨x₁, hx₁_pos, ?_⟩
    calc A x₁ ≤ ∫⁻ _ in Ioc (0 : ℝ) (x₁ : ℝ), f x₁ :=
          setLIntegral_mono' measurableSet_Ioc fun τ hτ ↦
            hf_mono (Real.toNNReal_le_iff_le_coe.2 hτ.2)
      _ = f x₁ * (x₁ : ℝ≥0∞) := by
            rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_coe_nnreal]
      _ < ∞ := ENNReal.mul_lt_top hx₁_lt ENNReal.coe_lt_top
  · obtain ⟨x₂, hx₂⟩ := hnc
    have hx₂_pos : 0 < f x₂ := pos_iff_ne_zero.2 (by rwa [hf0] at hx₂)
    refine ⟨x₂ + 1, lt_of_lt_of_le (ENNReal.mul_pos hx₂_pos.ne' one_ne_zero) ?_⟩
    calc f x₂ * 1 = ∫⁻ _ in Ioc (x₂ : ℝ) ((x₂ + 1 : ℝ≥0) : ℝ), f x₂ := by
          rw [setLIntegral_const, volume_Ioc_nnreal x₂ (x₂ + 1) le_self_add,
            add_tsub_cancel_left, ENNReal.coe_one]
      _ ≤ ∫⁻ τ in Ioc (x₂ : ℝ) ((x₂ + 1 : ℝ≥0) : ℝ), f τ.toNNReal :=
          setLIntegral_mono' measurableSet_Ioc fun τ hτ ↦
            hf_mono ((Real.le_toNNReal_iff_coe_le (x₂.coe_nonneg.trans hτ.1.le)).2 hτ.1.le)
      _ ≤ A (x₂ + 1) := by
          dsimp only [A]
          exact lintegral_mono_set (Ioc_subset_Ioc x₂.coe_nonneg le_rfl)

/-! ### Complementary function density integral representation -/

private lemma young_ineq_density_prod {f : ℝ≥0 → ℝ≥0∞} (hf_mono : Monotone f) (t s : ℝ≥0) :
    (t : ℝ≥0∞) * (s : ℝ≥0∞) ≤
      (∫⁻ τ in Ioc (0 : ℝ) (t : ℝ), f τ.toNNReal ∂volume) +
      (∫⁻ σ in Ioc (0 : ℝ) (s : ℝ), youngDensityInv f σ.toNNReal ∂volume) := by
  rcases eq_or_ne t 0 with rfl | ht0; · simp
  rcases eq_or_ne s 0 with rfl | hs0; · simp
  have ht_pos : 0 < t := pos_iff_ne_zero.2 ht0
  have hs_pos : 0 < s := pos_iff_ne_zero.2 hs0
  let P : Set (ℝ × ℝ) := Ioc (0 : ℝ) (t : ℝ) ×ˢ Ioc (0 : ℝ) (s : ℝ)
  let E₁ : Set (ℝ × ℝ) := {p | ENNReal.ofReal p.2 < f p.1.toNNReal}
  let E₂ : Set (ℝ × ℝ) := {p | f p.1.toNNReal ≤ ENNReal.ofReal p.2}
  have hf_meas : Measurable fun p : ℝ × ℝ ↦ f p.1.toNNReal :=
    (measurable_comp_toNNReal hf_mono).comp measurable_fst
  have hσ_meas : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2 :=
    ENNReal.continuous_ofReal.measurable.comp measurable_snd
  have hE1 : MeasurableSet E₁ := measurableSet_lt hσ_meas hf_meas
  have hE2 : MeasurableSet E₂ := measurableSet_le hf_meas hσ_meas
  have hvol : (t : ℝ≥0∞) * (s : ℝ≥0∞) =
      (∫⁻ z in P, E₁.indicator (fun _ ↦ 1) z ∂(volume.prod volume)) +
      (∫⁻ z in P, E₂.indicator (fun _ ↦ 1) z ∂(volume.prod volume)) := by
    have hsum_one : (fun z : ℝ × ℝ ↦ E₁.indicator (fun _ ↦ 1) z + E₂.indicator (fun _ ↦ 1) z) =
        fun _ ↦ (1 : ℝ≥0∞) := by
      ext z; dsimp only [E₁, E₂, Set.indicator]
      split_ifs with h1 h2 h2 <;> simp only [Set.mem_ofPred_eq] at h1 h2
      · exact False.elim (h1.not_ge h2)
      · simp
      · simp
      · exact False.elim (h1 (not_le.1 h2))
    rw [← lintegral_add_left (measurable_const.indicator hE1), hsum_one, setLIntegral_const,
      one_mul, Measure.prod_prod, Real.volume_Ioc, sub_zero, Real.volume_Ioc, sub_zero,
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  have hbound1 : ∫⁻ z in P, E₁.indicator (fun _ ↦ 1) z ∂(volume.prod volume) ≤
      ∫⁻ τ in Ioc (0 : ℝ) (t : ℝ), f τ.toNNReal ∂volume := by
    rw [setLIntegral_prod _ (measurable_const.indicator hE1).aemeasurable]
    refine setLIntegral_mono' measurableSet_Ioc fun τ _ ↦ ?_
    rcases eq_or_ne (f τ.toNNReal) ∞ with htop | hfin
    · rw [htop]; exact le_top
    have hsub : Ioc (0 : ℝ) (s : ℝ) ∩ {σ : ℝ | ENNReal.ofReal σ < f τ.toNNReal} ⊆
        Ioc (0 : ℝ) (f τ.toNNReal).toReal := fun σ ⟨hσ, hlt⟩ ↦
      ⟨hσ.1, ((ENNReal.ofReal_lt_iff_lt_toReal hσ.1.le hfin).1 hlt).le⟩
    have hmeas_ind : (fun σ : ℝ ↦ E₁.indicator (fun _ ↦ 1) (τ, σ)) =
        {σ : ℝ | ENNReal.ofReal σ < f τ.toNNReal}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext σ; simp [E₁, Set.indicator]
    have hm1 : MeasurableSet {σ : ℝ | ENNReal.ofReal σ < f τ.toNNReal} :=
      measurableSet_lt ENNReal.continuous_ofReal.measurable measurable_const
    rw [hmeas_ind, setLIntegral_indicator hm1, lintegral_one,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, inter_comm]
    refine (measure_mono hsub).trans ?_
    rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_toReal hfin]
  have hbound2 : ∫⁻ z in P, E₂.indicator (fun _ ↦ 1) z ∂(volume.prod volume) ≤
      ∫⁻ σ in Ioc (0 : ℝ) (s : ℝ), youngDensityInv f σ.toNNReal ∂volume := by
    rw [setLIntegral_prod_symm _ (measurable_const.indicator hE2).aemeasurable]
    refine setLIntegral_mono' measurableSet_Ioc fun σ hσ ↦ ?_
    rcases eq_or_ne (youngDensityInv f σ.toNNReal) ∞ with htop | hfin
    · rw [htop]; exact le_top
    have hsub : Ioc (0 : ℝ) (t : ℝ) ∩ {τ : ℝ | f τ.toNNReal ≤ ENNReal.ofReal σ} ⊆
        Ioc (0 : ℝ) (youngDensityInv f σ.toNNReal).toReal := fun τ ⟨hτ, hle⟩ ↦ by
      refine ⟨hτ.1, ?_⟩
      have hle' : f τ.toNNReal ≤ (σ.toNNReal : ℝ≥0∞) := by
        change f τ.toNNReal ≤ ENNReal.ofReal σ at hle
        rwa [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal σ hσ.1.le]
      have hτ_le : (τ.toNNReal : ℝ≥0∞) ≤ youngDensityInv f σ.toNNReal := by
        rw [youngDensityInv_apply]
        exact le_iSup₂_of_le τ.toNNReal hle' le_rfl
      have h1 := ENNReal.toReal_mono hfin hτ_le
      rwa [ENNReal.coe_toReal, Real.coe_toNNReal _ hτ.1.le] at h1
    have hmeas_ind : (fun τ : ℝ ↦ E₂.indicator (fun _ ↦ 1) (τ, σ)) =
        {τ : ℝ | f τ.toNNReal ≤ ENNReal.ofReal σ}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext τ; simp [E₂, Set.indicator]
    have hm2 : MeasurableSet {τ : ℝ | f τ.toNNReal ≤ ENNReal.ofReal σ} :=
      measurableSet_le (measurable_comp_toNNReal hf_mono) measurable_const
    rw [hmeas_ind, setLIntegral_indicator hm2, lintegral_one,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, inter_comm]
    refine (measure_mono hsub).trans ?_
    rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_toReal hfin]
  exact hvol.trans_le (add_le_add hbound1 hbound2)

private lemma youngComplement_lintegral_ge_of_lt_top {f : ℝ≥0 → ℝ≥0∞} (hf_mono : Monotone f)
    {u : ℝ≥0} (hu_fin : youngDensityInv f u < ∞) :
    (∫⁻ σ in Ioc (0 : ℝ) (u : ℝ), youngDensityInv f σ.toNNReal ∂volume) ≤
      youngComplement (fun t : ℝ≥0 ↦ ∫⁻ τ in Ioc (0 : ℝ) (t : ℝ), f τ.toNNReal ∂volume) u := by
  let A : ℝ≥0 → ℝ≥0∞ := fun t ↦ ∫⁻ τ in Ioc (0 : ℝ) (t : ℝ), f τ.toNNReal ∂volume
  let B : ℝ≥0 → ℝ≥0∞ := fun s ↦ ∫⁻ σ in Ioc (0 : ℝ) (s : ℝ), youngDensityInv f σ.toNNReal ∂volume
  let t : ℝ≥0 := (youngDensityInv f u).toNNReal
  have ht_eq : (t : ℝ≥0∞) = youngDensityInv f u := ENNReal.coe_toNNReal hu_fin.ne
  rcases eq_or_ne t 0 with ht0 | ht_ne0
  · have hzero : ∀ σ ∈ Ioc (0 : ℝ) (u : ℝ), youngDensityInv f σ.toNNReal = 0 := fun σ hσ ↦
      nonpos_iff_eq_zero.1 ((youngDensityInv_mono f (Real.toNNReal_le_iff_le_coe.2 hσ.2)).trans_eq
        (ht_eq.symm.trans (by rw [ht0, ENNReal.coe_zero])))
    have hBu : B u = 0 := by
      dsimp only [B]; rw [setLIntegral_congr_fun measurableSet_Ioc hzero, lintegral_zero]
    change B u ≤ _; rw [hBu]; exact zero_le
  have ht_pos : 0 < t := pos_iff_ne_zero.2 ht_ne0
  let P : Set (ℝ × ℝ) := Ioo (0 : ℝ) (t : ℝ) ×ˢ Ioc (0 : ℝ) (u : ℝ)
  let E₁ : Set (ℝ × ℝ) := {p | ENNReal.ofReal p.2 < f p.1.toNNReal}
  let E₂ : Set (ℝ × ℝ) := {p | f p.1.toNNReal ≤ ENNReal.ofReal p.2}
  have hf_meas : Measurable fun p : ℝ × ℝ ↦ f p.1.toNNReal :=
    (measurable_comp_toNNReal hf_mono).comp measurable_fst
  have hσ_meas : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2 :=
    ENNReal.continuous_ofReal.measurable.comp measurable_snd
  have hE1 : MeasurableSet E₁ := measurableSet_lt hσ_meas hf_meas
  have hE2 : MeasurableSet E₂ := measurableSet_le hf_meas hσ_meas
  have hvol : (∫⁻ z in P, E₁.indicator (fun _ ↦ 1) z ∂(volume.prod volume)) +
      (∫⁻ z in P, E₂.indicator (fun _ ↦ 1) z ∂(volume.prod volume)) =
      (t : ℝ≥0∞) * (u : ℝ≥0∞) := by
    have hsum_one : (fun z : ℝ × ℝ ↦ E₁.indicator (fun _ ↦ 1) z + E₂.indicator (fun _ ↦ 1) z) =
        fun _ ↦ (1 : ℝ≥0∞) := by
      ext z; dsimp only [E₁, E₂, Set.indicator]
      split_ifs with h1 h2 h2 <;> simp only [Set.mem_ofPred_eq] at h1 h2
      · exact False.elim (h1.not_ge h2)
      · simp
      · simp
      · exact False.elim (h1 (not_le.1 h2))
    rw [← lintegral_add_left (measurable_const.indicator hE1), hsum_one, setLIntegral_const,
      one_mul, Measure.prod_prod, Real.volume_Ioo, sub_zero, ENNReal.ofReal_coe_nnreal,
      Real.volume_Ioc, sub_zero, ENNReal.ofReal_coe_nnreal]
  have hlow1 : A t ≤ ∫⁻ z in P, E₁.indicator (fun _ ↦ 1) z ∂(volume.prod volume) := by
    rw [setLIntegral_prod _ (measurable_const.indicator hE1).aemeasurable]
    dsimp only [A]
    rw [← setLIntegral_Ioo_eq_Ioc (NNReal.coe_pos.2 ht_pos)]
    refine setLIntegral_mono' measurableSet_Ioo fun τ hτ ↦ ?_
    have hτt : τ.toNNReal < t := (Real.toNNReal_lt_iff_lt_coe hτ.1.le).2 hτ.2
    have hlt_sup : (τ.toNNReal : ℝ≥0∞) < youngDensityInv f u := by
      rw [← ht_eq, ENNReal.coe_lt_coe]; exact hτt
    rw [youngDensityInv_apply, lt_iSup_iff] at hlt_sup
    obtain ⟨r, hr_sup⟩ := hlt_sup
    rw [lt_iSup_iff] at hr_sup
    obtain ⟨hr_le, hτr⟩ := hr_sup
    have hfτ_le : f τ.toNNReal ≤ (u : ℝ≥0∞) :=
      (hf_mono (ENNReal.coe_lt_coe.1 hτr).le).trans hr_le
    have hfτ_fin : f τ.toNNReal < ∞ := hfτ_le.trans_lt ENNReal.coe_lt_top
    have hmeas_ind : (fun σ : ℝ ↦ E₁.indicator (fun _ ↦ 1) (τ, σ)) =
        {σ : ℝ | ENNReal.ofReal σ < f τ.toNNReal}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext σ; simp [E₁, Set.indicator]
    have hm1 : MeasurableSet {σ : ℝ | ENNReal.ofReal σ < f τ.toNNReal} :=
      measurableSet_lt ENNReal.continuous_ofReal.measurable measurable_const
    rw [hmeas_ind, setLIntegral_indicator hm1, lintegral_one,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, inter_comm]
    have hsub : Ioo (0 : ℝ) (f τ.toNNReal).toReal ⊆
        Ioc (0 : ℝ) (u : ℝ) ∩ {σ : ℝ | ENNReal.ofReal σ < f τ.toNNReal} := fun σ hσ ↦ by
      refine ⟨⟨hσ.1, hσ.2.le.trans ?_⟩, ?_⟩
      · simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hfτ_le
      · exact (ENNReal.ofReal_lt_ofReal_iff (hσ.1.trans hσ.2)).2 hσ.2 |>.trans_eq
          (ENNReal.ofReal_toReal hfτ_fin.ne)
    calc f τ.toNNReal = volume (Ioo (0 : ℝ) (f τ.toNNReal).toReal) := by
          rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal hfτ_fin.ne]
      _ ≤ _ := measure_mono hsub
  have hlow2 : B u ≤ ∫⁻ z in P, E₂.indicator (fun _ ↦ 1) z ∂(volume.prod volume) := by
    rw [setLIntegral_prod_symm _ (measurable_const.indicator hE2).aemeasurable]
    refine setLIntegral_mono' measurableSet_Ioc fun σ hσ ↦ ?_
    have hinv_le : youngDensityInv f σ.toNNReal ≤ (t : ℝ≥0∞) :=
      ht_eq.symm ▸ youngDensityInv_mono f (Real.toNNReal_le_iff_le_coe.2 hσ.2)
    have hinv_fin : youngDensityInv f σ.toNNReal < ∞ := hinv_le.trans_lt ENNReal.coe_lt_top
    have hmeas_ind : (fun τ : ℝ ↦ E₂.indicator (fun _ ↦ 1) (τ, σ)) =
        {τ : ℝ | f τ.toNNReal ≤ ENNReal.ofReal σ}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext τ; simp [E₂, Set.indicator]
    have hm2 : MeasurableSet {τ : ℝ | f τ.toNNReal ≤ ENNReal.ofReal σ} :=
      measurableSet_le (measurable_comp_toNNReal hf_mono) measurable_const
    rw [hmeas_ind, setLIntegral_indicator hm2, lintegral_one,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, inter_comm]
    have hsub : Ioo (0 : ℝ) (youngDensityInv f σ.toNNReal).toReal ⊆
        Ioo (0 : ℝ) (t : ℝ) ∩ {τ : ℝ | f τ.toNNReal ≤ ENNReal.ofReal σ} := fun τ hτ ↦ by
      refine ⟨⟨hτ.1, hτ.2.trans_le ?_⟩, ?_⟩
      · simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hinv_le
      · have hlt_sup : (τ.toNNReal : ℝ≥0∞) < youngDensityInv f σ.toNNReal := by
          rw [← ENNReal.ofReal_toReal hinv_fin.ne, ← ENNReal.ofReal_coe_nnreal,
            Real.coe_toNNReal _ hτ.1.le]
          exact (ENNReal.ofReal_lt_ofReal_iff (hτ.1.trans hτ.2)).2 hτ.2
        rw [youngDensityInv_apply, lt_iSup_iff] at hlt_sup
        obtain ⟨r, hr_sup⟩ := hlt_sup
        rw [lt_iSup_iff] at hr_sup
        obtain ⟨hr_le, hτr⟩ := hr_sup
        refine (hf_mono (ENNReal.coe_lt_coe.1 hτr).le).trans ?_
        exact hr_le.trans_eq (by rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal σ hσ.1.le])
    calc youngDensityInv f σ.toNNReal =
          volume (Ioo (0 : ℝ) (youngDensityInv f σ.toNNReal).toReal) := by
          rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal hinv_fin.ne]
      _ ≤ _ := measure_mono hsub
  have hAt_fin : A t ≠ ∞ :=
    ((le_trans hlow1 (le_self_add.trans_eq hvol)).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top)).ne
  have hle_prod : A t + B u ≤ (t : ℝ≥0∞) * (u : ℝ≥0∞) := (add_le_add hlow1 hlow2).trans_eq hvol
  exact (ENNReal.le_sub_of_add_le_left hAt_fin hle_prod).trans
    (youngComplement_apply A u ▸ le_iSup (fun r : ℝ≥0 ↦ (r : ℝ≥0∞) * (u : ℝ≥0∞) - A r) t)

/-- Complementary function density integral representation for any monotone density `f`:
for `A t = ∫⁻ τ in Ioc 0 t, f τ.toNNReal ∂volume` and every `s : ℝ≥0`,
`youngComplement A s = ∫⁻ σ in Ioc 0 s, youngDensityInv f σ.toNNReal ∂volume`. -/
theorem youngComplement_lintegral_eq_lintegral_youngDensityInv {f : ℝ≥0 → ℝ≥0∞}
    (hf_mono : Monotone f) (s : ℝ≥0) :
    youngComplement (fun t : ℝ≥0 ↦ ∫⁻ τ in Ioc (0 : ℝ) (t : ℝ), f τ.toNNReal ∂volume) s =
      ∫⁻ σ in Ioc (0 : ℝ) (s : ℝ), youngDensityInv f σ.toNNReal ∂volume := by
  let A : ℝ≥0 → ℝ≥0∞ := fun t ↦ ∫⁻ τ in Ioc (0 : ℝ) (t : ℝ), f τ.toNNReal ∂volume
  let B : ℝ≥0 → ℝ≥0∞ := fun s ↦ ∫⁻ σ in Ioc (0 : ℝ) (s : ℝ), youngDensityInv f σ.toNNReal ∂volume
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  have hs_pos : 0 < s := pos_iff_ne_zero.2 hs0
  apply le_antisymm
  · rw [youngComplement_apply]; refine iSup_le fun t ↦ ?_
    rcases eq_or_ne (A t) ∞ with htop | _
    · dsimp only [A] at htop; rw [htop]; simp
    exact tsub_le_iff_right.2 ((young_ineq_density_prod hf_mono t s).trans_eq (add_comm _ _))
  · by_cases hall_fin : ∀ u : ℝ≥0, u < s → youngDensityInv f u < ∞
    · let u : ℕ → ℝ≥0 := fun n ↦ s * ((n + 1 : ℕ) : ℝ≥0) / ((n + 2 : ℕ) : ℝ≥0)
      have hus (n : ℕ) : u n < s := by
        dsimp only [u]; rw [div_lt_iff₀ (Nat.cast_pos.2 (by omega : 0 < n + 2))]
        exact mul_lt_mul_of_pos_left (by exact_mod_cast (by omega : n + 1 < n + 2)) hs_pos
      have hu_mono : Monotone u := fun i j hij ↦ by
        dsimp only [u]
        rw [div_le_div_iff₀ (Nat.cast_pos.2 (by omega : 0 < i + 2))
          (Nat.cast_pos.2 (by omega : 0 < j + 2))]
        have hcross : (i + 1 : ℕ) * (j + 2) ≤ (j + 1) * (i + 2) := by nlinarith
        calc s * ((i + 1 : ℕ) : ℝ≥0) * ((j + 2 : ℕ) : ℝ≥0)
            = s * (((i + 1 : ℕ) * (j + 2) : ℕ) : ℝ≥0) := by push_cast; ring
          _ ≤ s * (((j + 1 : ℕ) * (i + 2) : ℕ) : ℝ≥0) :=
              mul_le_mul_of_nonneg_left (Nat.cast_le.2 hcross) zero_le
          _ = s * ((j + 1 : ℕ) : ℝ≥0) * ((i + 2 : ℕ) : ℝ≥0) := by push_cast; ring
      have hdir : Directed (· ⊆ ·) (fun n : ℕ ↦ Ioc (0 : ℝ) (u n : ℝ)) := fun i j ↦
        ⟨max i j, Ioc_subset_Ioc_right (NNReal.coe_le_coe.2 (hu_mono (le_max_left i j))),
          Ioc_subset_Ioc_right (NNReal.coe_le_coe.2 (hu_mono (le_max_right i j)))⟩
      have hun : (⋃ n : ℕ, Ioc (0 : ℝ) (u n : ℝ)) = Ioo (0 : ℝ) (s : ℝ) := by
        ext σ; simp only [mem_iUnion, mem_Ioc, mem_Ioo]
        refine ⟨fun ⟨n, h1, h2⟩ ↦ ⟨h1, h2.trans_lt (NNReal.coe_lt_coe.2 (hus n))⟩,
          fun ⟨hσ0, hσs⟩ ↦ ?_⟩
        obtain ⟨n, hn⟩ := exists_nat_gt ((s : ℝ) / ((s : ℝ) - σ))
        refine ⟨n, hσ0, ?_⟩
        change σ ≤ (s : ℝ) * ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)
        rw [le_div_iff₀ (Nat.cast_pos.2 (by omega))]
        have hm := ((div_lt_iff₀ (sub_pos.2 hσs)).1
          (hn.trans (Nat.cast_lt.2 (Nat.lt_add_of_pos_right (by omega : 0 < 2))))).le
        push_cast at hm ⊢
        linarith
      have hsup : (⨆ n : ℕ, B (u n)) = B s := by
        dsimp only [B]
        rw [← setLIntegral_Ioo_eq_Ioc (NNReal.coe_pos.2 hs_pos), ← hun,
          setLIntegral_iUnion_of_directed _ hdir]
      dsimp only [B] at hsup
      rw [← hsup]
      exact iSup_le fun n ↦
        (youngComplement_lintegral_ge_of_lt_top hf_mono (hall_fin (u n) (hus n))).trans
          (monotone_youngComplement A (hus n).le)
    · push Not at hall_fin
      obtain ⟨u, hus, hu_inf⟩ := hall_fin
      have hu_top : youngDensityInv f u = ∞ := top_unique hu_inf
      have hcomp_top : youngComplement A s = ∞ := ENNReal.eq_top_of_forall_nnreal_le fun M ↦ by
        have hsu : 0 < s - u := tsub_pos_of_lt hus
        let t : ℝ≥0 := (M + 1) / (s - u)
        have ht_sup : (t : ℝ≥0∞) < youngDensityInv f u := by rw [hu_top]; exact ENNReal.coe_lt_top
        rw [youngDensityInv_apply, lt_iSup_iff] at ht_sup
        obtain ⟨τ, hτ_sup⟩ := ht_sup
        rw [lt_iSup_iff] at hτ_sup
        obtain ⟨hτ_le, htτ⟩ := hτ_sup
        have hAt : A t ≤ (u : ℝ≥0∞) * (t : ℝ≥0∞) := by
          have hle_u : ∀ x ∈ Ioc (0 : ℝ) (t : ℝ), f x.toNNReal ≤ (u : ℝ≥0∞) := fun x hx ↦
            (hf_mono ((Real.toNNReal_le_iff_le_coe.2 hx.2).trans (ENNReal.coe_lt_coe.1 htτ).le)
              ).trans hτ_le
          calc A t ≤ ∫⁻ _ in Ioc (0 : ℝ) (t : ℝ), (u : ℝ≥0∞) :=
                setLIntegral_mono' measurableSet_Ioc hle_u
            _ = (u : ℝ≥0∞) * (t : ℝ≥0∞) := by
                rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_coe_nnreal]
        have hsub_le : (t * (s - u) : ℝ≥0) = M + 1 := by
          dsimp only [t]; rw [div_mul_cancel₀ _ hsu.ne']
        have hdiff : ((M + 1 : ℝ≥0) : ℝ≥0∞) + (u : ℝ≥0∞) * (t : ℝ≥0∞) =
            (t : ℝ≥0∞) * (s : ℝ≥0∞) := by
          rw [← hsub_le, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_add]
          congr 1
          calc t * (s - u) + u * t = t * (s - u) + t * u := by rw [mul_comm u t]
            _ = t * (s - u + u) := (mul_add _ _ _).symm
            _ = t * s := by rw [tsub_add_cancel_of_le hus.le]
        have hat_fin : A t ≠ ∞ :=
          (hAt.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top)).ne
        have hM_le : (M : ℝ≥0∞) ≤ (t : ℝ≥0∞) * (s : ℝ≥0∞) - A t :=
          (ENNReal.coe_le_coe.2 (le_self_add (a := M) (b := 1))).trans
            (ENNReal.le_sub_of_add_le_right hat_fin ((add_le_add le_rfl hAt).trans_eq hdiff))
        exact hM_le.trans (by
          rw [youngComplement_apply]
          exact le_iSup (fun x : ℝ≥0 ↦ (x : ℝ≥0∞) * (s : ℝ≥0∞) - A x) t)
      change B s ≤ youngComplement A s
      rw [hcomp_top]
      exact le_top

/-- Complementary density integral representation for any Young function `A` and `t ≥ 0`:
`youngComplement A t = ∫⁻ τ in Ioc 0 t, youngDensityInv (youngDensity A) τ.toNNReal ∂volume`. -/
theorem IsYoungFunction.youngComplement_eq_lintegral_youngDensityInv {A : ℝ≥0 → ℝ≥0∞}
    (hA : IsYoungFunction A) (t : ℝ≥0) :
    MeasureTheory.youngComplement A t =
      ∫⁻ τ in Ioc (0 : ℝ) (t : ℝ), youngDensityInv (youngDensity A) τ.toNNReal ∂volume := by
  have hA_eq : A = fun x : ℝ≥0 ↦ ∫⁻ τ in Ioc (0 : ℝ) (x : ℝ), youngDensity A τ.toNNReal ∂volume :=
    funext (IsYoungFunction.lintegral_Ioc_youngDensity hA)
  conv_lhs => rw [hA_eq]
  exact youngComplement_lintegral_eq_lintegral_youngDensityInv
    (IsYoungFunction.monotone_youngDensity hA) t

/-- Complementary density integral at `∞`:
`∫⁻ τ in Ioi 0, youngDensityInv (youngDensity A) τ.toNNReal ∂volume = ∞` for every Young
function `A`. -/
theorem IsYoungFunction.lintegral_Ioi_youngDensityInv {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A) :
    ∫⁻ τ in Ioi (0 : ℝ), youngDensityInv (youngDensity A) τ.toNNReal ∂volume = ∞ := by
  have hun : (⋃ n : ℕ, Ioc (0 : ℝ) ((n : ℝ≥0) : ℝ)) = Ioi (0 : ℝ) := by
    ext τ; simp only [mem_iUnion, mem_Ioc, mem_Ioi, NNReal.coe_natCast]
    refine ⟨fun ⟨_, h1, _⟩ ↦ h1, fun hτ ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_ge τ
    exact ⟨n, hτ, hn⟩
  have hdir : Directed (· ⊆ ·) (fun n : ℕ ↦ Ioc (0 : ℝ) ((n : ℝ≥0) : ℝ)) := fun i j ↦
    ⟨max i j, Ioc_subset_Ioc_right (Nat.cast_le.2 (le_max_left i j)),
      Ioc_subset_Ioc_right (Nat.cast_le.2 (le_max_right i j))⟩
  rw [← hun, setLIntegral_iUnion_of_directed _ hdir]
  simp_rw [← IsYoungFunction.youngComplement_eq_lintegral_youngDensityInv hA]
  exact ENNReal.eq_top_of_forall_nnreal_le fun M ↦ by
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
      (ENNReal.tendsto_nhds_top_iff_nnreal.1 hA.youngComplement.tendsto_atTop M)
    obtain ⟨n, hn⟩ := exists_nat_ge N₀
    exact (hN₀ (n : ℝ≥0) hn).le.trans (le_iSup (fun m : ℕ ↦ MeasureTheory.youngComplement A m) n)

end Papers.arxiv_2609_17143
