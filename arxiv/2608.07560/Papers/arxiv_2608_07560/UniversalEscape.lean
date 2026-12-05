module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Brian Shen, "The Exponent Set: A
   Third Natural Extension of the Mandelbrot-Julia Framework", arXiv:2608.07560,
   https://arxiv.org/abs/2608.07560. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.ENNReal.Basic
public import Papers.arxiv_2608_07560.Framework

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.IntermediateValue

/-!
# Failure of Universal Escape Radii (Unit Circle and Positive Real Axis) and Excursion Invariant

This module formalizes the universal escape radius predicate for the Exponent Set $E(z_0, c)$,
the bounded-excursion invariant $A(z_0, c) \in [0, \infty]$ together with its finiteness
equivalence and degenerate exact values $A(0, 0) = 0$ and $A(1, 0) = 1$, and the exact-collapse
constructions proving that no finite universal escape radius exists on the unit circle
($\lVert z_0 \rVert = 1, z_0 \ne 1$) or on the positive real axis ($z_0 > 0, z_0 \ne 1$)
for $c = 0$.

## Main declarations

- `Papers.arxiv_2608_07560.IsUniversalEscapeRadius`: predicate asserting that $r > 0$ is a
  universal escape radius for $E(z_0, c)$, together with its uniform-orbit-bound equivalence
  `isUniversalEscapeRadius_iff_forall_mem_exponentSet`.
- `Papers.arxiv_2608_07560.isBoundedOrbit_of_forall_ge_le`,
  `Papers.arxiv_2608_07560.purePower_collapse_mem_exponentSet`: eventual boundedness and
  period-$1$ exact-collapse criteria for pure-power orbits $z_{n+1} = z_n^x$.
- `Papers.arxiv_2608_07560.exists_excursion_mem_exponentSet_unit_circle`,
  `Papers.arxiv_2608_07560.not_exists_isUniversalEscapeRadius_unit_circle`: absence of a finite
  universal escape radius for $E(z_0, 0)$ whenever $\lVert z_0 \rVert = 1$ and $z_0 \ne 1$.
- `Papers.arxiv_2608_07560.exists_excursion_mem_exponentSet_pos_real`,
  `Papers.arxiv_2608_07560.not_exists_isUniversalEscapeRadius_pos_real`: absence of a finite
  universal escape radius for $E(z_0, 0)$ whenever $z_0 \in \mathbb{R}$, $z_0 > 0$, and $z_0 \ne 1$.
- `Papers.arxiv_2608_07560.boundedExcursionInvariant`,
  `Papers.arxiv_2608_07560.boundedExcursionInvariant_lt_top_iff`,
  `Papers.arxiv_2608_07560.boundedExcursionInvariant_zero_zero`,
  `Papers.arxiv_2608_07560.boundedExcursionInvariant_one_zero`: the bounded-excursion supremum
  $A(z_0, c) \in [0, \infty]$, its equivalence with existence of a finite universal escape radius,
  and exact values at $(0, 0)$ and $(1, 0)$.

## Source correspondence

Corresponds to `main.tex`:
- Section 3.1 (Universal Escape Radius definition): `IsUniversalEscapeRadius`,
  `isUniversalEscapeRadius_iff_forall_mem_exponentSet`,
  `not_exists_isUniversalEscapeRadius_of_forall_excursion`.
- Theorem 3.1 (`\label{thm:no-universal-radius-unit-circle}`, Absence of a Universal Escape
  Radius on the Unit Circle): `exists_excursion_mem_exponentSet_unit_circle`,
  `not_exists_isUniversalEscapeRadius_unit_circle`.
- Theorem 3.2 (`\label{thm:no-universal-radius-positive-real}`, Absence of a Universal Escape
  Radius for Positive Real Initial Values): `exists_excursion_mem_exponentSet_pos_real`,
  `not_exists_isUniversalEscapeRadius_pos_real`.
- Section 6.2 (Proof Programs for the Conjectures, bounded-excursion invariant $A(z_0, c)$):
  `boundedExcursionInvariant`, `boundedExcursionInvariant_lt_top_iff`,
  `boundedExcursionInvariant_eq_top_of_not_exists_radius`,
  `boundedExcursionInvariant_zero_zero`, `boundedExcursionInvariant_one_zero`,
  `boundedExcursionInvariant_unit_circle`, `boundedExcursionInvariant_pos_real`.

## Formalization Notes

None.
-/

public section

open Filter Topology
open scoped ENNReal

namespace Papers.arxiv_2608_07560

/-! ### Universal Escape Radius Definition and General Collapse Criteria -/

section UniversalEscapeDefinition

/-- A positive real number $r > 0$ is a universal escape radius for $E(z_0, c)$ if every
all-time well-defined orbit whose modulus exceeds $r$ at some step lies outside $E(z_0, c)$. -/
@[expose] def IsUniversalEscapeRadius (z₀ c : ℂ) (r : ℝ) : Prop :=
  0 < r ∧ ∀ x : ℂ, IsAllTimeDefined z₀ c x →
    (∃ n : ℕ, r < ‖orbitSeq z₀ c x n‖) → x ∉ exponentSet z₀ c

/-- Definitional unfolding of `IsUniversalEscapeRadius`. -/
theorem isUniversalEscapeRadius_def (z₀ c : ℂ) (r : ℝ) :
    IsUniversalEscapeRadius z₀ c r =
      (0 < r ∧ ∀ x : ℂ, IsAllTimeDefined z₀ c x →
        (∃ n : ℕ, r < ‖orbitSeq z₀ c x n‖) → x ∉ exponentSet z₀ c) := rfl

/-- Characterization of `IsUniversalEscapeRadius`. -/
@[simp]
theorem isUniversalEscapeRadius_iff {z₀ c : ℂ} {r : ℝ} :
    IsUniversalEscapeRadius z₀ c r ↔
      0 < r ∧ ∀ x : ℂ, IsAllTimeDefined z₀ c x →
        (∃ n : ℕ, r < ‖orbitSeq z₀ c x n‖) → x ∉ exponentSet z₀ c := Iff.rfl

/-- Equivalent uniform-bound formulation: $r > 0$ is a universal escape radius for $E(z_0, c)$
iff every $x \in E(z_0, c)$ satisfies $\lVert z_n(x) \rVert \le r$ for all $n \ge 0$. -/
theorem isUniversalEscapeRadius_iff_forall_mem_exponentSet {z₀ c : ℂ} {r : ℝ} :
    IsUniversalEscapeRadius z₀ c r ↔
      0 < r ∧ ∀ x ∈ exponentSet z₀ c, ∀ n : ℕ, ‖orbitSeq z₀ c x n‖ ≤ r := by
  rw [isUniversalEscapeRadius_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro huniv x hx n
    by_contra hgt
    push Not at hgt
    exact huniv x (mem_exponentSet_iff.mp hx).1 ⟨n, hgt⟩ hx
  · intro hle x _ ⟨n, hgt⟩ hx
    exact not_lt_of_ge (hle x hx n) hgt

/-- If for every $r > 0$ there exists $x \in E(z_0, c)$ whose orbit exceeds $r$ at some step,
then $E(z_0, c)$ admits no finite universal escape radius. -/
theorem not_exists_isUniversalEscapeRadius_of_forall_excursion {z₀ c : ℂ}
    (h : ∀ r : ℝ, 0 < r → ∃ x ∈ exponentSet z₀ c, ∃ n : ℕ, r < ‖orbitSeq z₀ c x n‖) :
    ¬ ∃ r : ℝ, IsUniversalEscapeRadius z₀ c r := by
  rintro ⟨r, hr⟩
  obtain ⟨hrpos, huniv⟩ := isUniversalEscapeRadius_iff.mp hr
  obtain ⟨x, hx, n, hgt⟩ := h r hrpos
  exact huniv x (mem_exponentSet_iff.mp hx).1 ⟨n, hgt⟩ hx

/-- An orbit whose norms are bounded by $B$ from some index $N$ onward is globally bounded. -/
theorem isBoundedOrbit_of_forall_ge_le {z₀ c x : ℂ} (N : ℕ) (B : ℝ)
    (h : ∀ n : ℕ, N ≤ n → ‖orbitSeq z₀ c x n‖ ≤ B) :
    IsBoundedOrbit z₀ c x := by
  rw [isBoundedOrbit_iff_exists_le]
  refine ⟨max B (∑ k ∈ Finset.range N, ‖orbitSeq z₀ c x k‖), fun n ↦ ?_⟩
  by_cases hn : N ≤ n
  · exact (h n hn).trans (le_max_left _ _)
  · push Not at hn
    have hmem : n ∈ Finset.range N := Finset.mem_range.mpr hn
    have hle : ‖orbitSeq z₀ c x n‖ ≤ ∑ k ∈ Finset.range N, ‖orbitSeq z₀ c x k‖ :=
      Finset.single_le_sum (fun k _ ↦ norm_nonneg _) hmem
    exact hle.trans (le_max_right _ _)

/-- Exact-collapse lemma for $c = 0$: if $z_0 \ne 0$, $z_1 = z_0^x \ne 0$, and
$(z_0^x)^x = 1$, then the orbit is $z_0, z_0^x, 1, 1, \ldots$, so $x \in E(z_0, 0)$. -/
theorem purePower_collapse_mem_exponentSet {z₀ x : ℂ} (hz₀ : z₀ ≠ 0)
    (hz₁ : z₀ ^ x ≠ 0) (hz₂ : (z₀ ^ x) ^ x = 1) :
    x ∈ exponentSet z₀ 0 ∧ orbitSeq z₀ 0 x 1 = z₀ ^ x ∧
      ∀ n : ℕ, 2 ≤ n → orbitSeq z₀ 0 x n = 1 := by
  let seq : ℕ → ℂ
    | 0 => z₀
    | 1 => z₀ ^ x
    | _ + 2 => 1
  have hstep : ∀ n : ℕ, seq (n + 1) = seq n ^ x + 0 := by
    intro n
    rcases n with _ | _ | n
    · simp [seq]
    · simp [seq, hz₂]
    · simp [seq, Complex.one_cpow]
  have hne : ∀ n : ℕ, seq n ≠ 0 := by
    intro n
    rcases n with _ | _ | n
    · exact hz₀
    · exact hz₁
    · exact one_ne_zero
  obtain ⟨hdef, hseq⟩ := isAllTimeDefined_of_forall_ne_zero seq rfl hstep hne
  have hge2 : ∀ n : ℕ, 2 ≤ n → orbitSeq z₀ 0 x n = 1 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [hseq (2 + k)]
    have hidx : 2 + k = k + 2 := Nat.add_comm 2 k
    rw [hidx]
  have hbdd : IsBoundedOrbit z₀ 0 x :=
    isBoundedOrbit_of_forall_ge_le 2 1 fun n hn ↦ by simp [hge2 n hn]
  refine ⟨mem_exponentSet_iff.mpr ⟨hdef, hbdd⟩, ?_, hge2⟩
  rw [hseq 1]

end UniversalEscapeDefinition

/-! ### Theorem 3.1: Unit Circle Initial Values -/

section UnitCircle

private lemma exp_int_mul_two_pi_mul_I (m : ℤ) :
    Complex.exp ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 :=
  Complex.exp_eq_one_iff.mpr ⟨m, rfl⟩

/-- **Theorem 3.1 (quantitative excursion)**: for $c = 0$ and $\lVert z_0 \rVert = 1$ with
$z_0 \ne 1$, every $r \in \mathbb{R}$ admits an exponent $x \in E(z_0, 0)$ whose first iterate
exceeds $r$. -/
theorem exists_excursion_mem_exponentSet_unit_circle {z₀ : ℂ} (hnorm : ‖z₀‖ = 1) (hne : z₀ ≠ 1)
    (r : ℝ) :
    ∃ x ∈ exponentSet z₀ 0, ∃ n : ℕ, r < ‖orbitSeq z₀ 0 x n‖ := by
  have hz₀ : z₀ ≠ 0 := fun h0 ↦ by simp [h0] at hnorm
  set θ : ℝ := Complex.arg z₀
  have hθ_ne : θ ≠ 0 := by
    intro hθ0
    have hpol := Complex.norm_mul_exp_arg_mul_I z₀
    rw [hnorm] at hpol
    change (1 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = z₀ at hpol
    rw [hθ0] at hpol
    simp at hpol
    exact hne hpol.symm
  have hlog_z₀ : Complex.log z₀ = (θ : ℂ) * Complex.I := by
    rw [Complex.log, hnorm, Real.log_one, Complex.ofReal_zero, zero_add]
  have hc_pos : 0 < 2 * Real.pi * |θ| :=
    mul_pos (mul_pos two_pos Real.pi_pos) (abs_pos.mpr hθ_ne)
  have htend : Tendsto (fun k : ℕ ↦ Real.exp (Real.sqrt (2 * Real.pi * (k : ℝ) * |θ|)))
      atTop atTop := by
    refine Real.tendsto_exp_atTop.comp ?_
    refine Filter.tendsto_atTop_atTop.mpr fun B ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_gt ((max B 0) ^ 2 / (2 * Real.pi * |θ|))
    refine ⟨k, fun m hm ↦ ?_⟩
    have hm' : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    have hsq : (max B 0) ^ 2 ≤ 2 * Real.pi * (m : ℝ) * |θ| := by
      have h1 : (max B 0) ^ 2 < (k : ℝ) * (2 * Real.pi * |θ|) :=
        (div_lt_iff₀ hc_pos).mp hk
      nlinarith
    exact (le_max_left B 0).trans (Real.le_sqrt_of_sq_le hsq)
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp ((tendsto_atTop.mp htend) (r + 1))
  let k : ℕ := max k₀ 1
  have hk_gt : r + 1 ≤ Real.exp (Real.sqrt (2 * Real.pi * (k : ℝ) * |θ|)) :=
    hk₀ k (le_max_left _ _)
  let M : ℝ := Real.sqrt (2 * Real.pi * (k : ℝ) * |θ|)
  let x : ℂ := (M : ℂ) / ((θ : ℂ) * Complex.I)
  have hθI_ne : (θ : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hθ_ne) Complex.I_ne_zero
  have hx_log0 : x * Complex.log z₀ = (M : ℂ) := by
    rw [hlog_z₀]
    dsimp [x]
    exact div_mul_cancel₀ _ hθI_ne
  have hz₁_eq : z₀ ^ x = Complex.exp (M : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero hz₀, mul_comm, hx_log0]
  have hz₁_ne : z₀ ^ x ≠ 0 := by
    rw [hz₁_eq]
    exact Complex.exp_ne_zero _
  have hlog_z₁ : Complex.log (z₀ ^ x) = (M : ℂ) := by
    rw [hz₁_eq, ← Complex.ofReal_exp, ← Complex.ofReal_log (Real.exp_pos M).le, Real.log_exp]
  have hM_sq : M ^ 2 = 2 * Real.pi * (k : ℝ) * |θ| :=
    Real.sq_sqrt (by positivity)
  have hx_log1 : x * Complex.log (z₀ ^ x) = -(((M ^ 2 / θ : ℝ) : ℂ) * Complex.I) := by
    rw [hlog_z₁]
    dsimp [x]
    rw [div_mul_eq_mul_div, Complex.ofReal_div, Complex.ofReal_pow, div_eq_iff hθI_ne]
    have hθC : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ_ne
    calc (M : ℂ) * (M : ℂ) = -(M : ℂ) ^ 2 * (-1) := by ring
      _ = -(M : ℂ) ^ 2 * Complex.I ^ 2 := by rw [Complex.I_sq]
      _ = -((M : ℂ) ^ 2 / (θ : ℂ) * Complex.I) * ((θ : ℂ) * Complex.I) := by
            field_simp [hθC]
  have hz₂_eq : (z₀ ^ x) ^ x = 1 := by
    rw [Complex.cpow_def_of_ne_zero hz₁_ne, mul_comm, hx_log1]
    rcases lt_or_gt_of_ne hθ_ne with hθ_neg | hθ_pos
    · have habs : |θ| = -θ := abs_of_neg hθ_neg
      have hdiv : -(M ^ 2 / θ) = ((k : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [hM_sq, habs]
        field_simp [hθ_ne]
        push_cast
        rfl
      have hcast := congrArg Complex.ofReal hdiv
      rw [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_intCast,
        Complex.ofReal_mul, Complex.ofReal_ofNat] at hcast
      have harg : -(((M ^ 2 / θ : ℝ) : ℂ) * Complex.I) =
          ((k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        rw [← neg_mul, hcast]
        ring
      rw [harg, exp_int_mul_two_pi_mul_I]
    · have habs : |θ| = θ := abs_of_pos hθ_pos
      have hdiv : -(M ^ 2 / θ) = ((-k : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [hM_sq, habs]
        field_simp [hθ_ne]
        push_cast
        ring
      have hcast := congrArg Complex.ofReal hdiv
      rw [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_intCast,
        Complex.ofReal_mul, Complex.ofReal_ofNat] at hcast
      have harg : -(((M ^ 2 / θ : ℝ) : ℂ) * Complex.I) =
          ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        rw [← neg_mul, hcast]
        ring
      rw [harg, exp_int_mul_two_pi_mul_I]
  obtain ⟨hx_mem, horb1, _⟩ := purePower_collapse_mem_exponentSet hz₀ hz₁_ne hz₂_eq
  refine ⟨x, hx_mem, 1, ?_⟩
  rw [horb1, hz₁_eq, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos M)]
  linarith

/-- **Theorem 3.1**: for $c = 0$ and $\lVert z_0 \rVert = 1$ with $z_0 \ne 1$, the Exponent Set
$E(z_0, 0)$ admits no finite universal escape radius. -/
theorem not_exists_isUniversalEscapeRadius_unit_circle {z₀ : ℂ} (hnorm : ‖z₀‖ = 1) (hne : z₀ ≠ 1) :
    ¬ ∃ r : ℝ, IsUniversalEscapeRadius z₀ 0 r :=
  not_exists_isUniversalEscapeRadius_of_forall_excursion fun r _ ↦
    exists_excursion_mem_exponentSet_unit_circle hnorm hne r

end UnitCircle

/-! ### Theorem 3.2: Positive Real Initial Values -/

section PositiveReal

private noncomputable def posRealAux (L : ℝ) (p : ℕ) (θ : ℝ) : ℝ :=
  Real.sqrt (θ * (θ + 2 * Real.pi * (p : ℝ))) * (2 * θ + 2 * Real.pi * (p : ℝ)) /
    (2 * Real.pi * |L|)

private lemma continuousOn_posRealAux (L : ℝ) (p : ℕ) :
    ContinuousOn (posRealAux L p) (Set.Icc (Real.pi / 2) Real.pi) := by
  unfold posRealAux
  fun_prop

private lemma posRealAux_half_pi (L : ℝ) (p : ℕ) :
    posRealAux L p (Real.pi / 2) =
      Real.pi * (2 * (p : ℝ) + 1) * Real.sqrt (4 * (p : ℝ) + 1) / (4 * |L|) := by
  unfold posRealAux
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : Real.pi / 2 * (Real.pi / 2 + 2 * Real.pi * (p : ℝ)) =
      (Real.pi / 2) ^ 2 * (4 * (p : ℝ) + 1) := by ring
  have h2 : Real.sqrt (Real.pi / 2 * (Real.pi / 2 + 2 * Real.pi * (p : ℝ))) =
      Real.pi / 2 * Real.sqrt (4 * (p : ℝ) + 1) := by
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [h2]
  field_simp [hpi]
  ring

private lemma posRealAux_pi (L : ℝ) (p : ℕ) :
    posRealAux L p Real.pi =
      Real.pi * ((p : ℝ) + 1) * Real.sqrt (2 * (p : ℝ) + 1) / |L| := by
  unfold posRealAux
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : Real.pi * (Real.pi + 2 * Real.pi * (p : ℝ)) =
      Real.pi ^ 2 * (2 * (p : ℝ) + 1) := by ring
  have h2 : Real.sqrt (Real.pi * (Real.pi + 2 * Real.pi * (p : ℝ))) =
      Real.pi * Real.sqrt (2 * (p : ℝ) + 1) := by
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq Real.pi_nonneg]
  rw [h2]
  field_simp [hpi]
  ring

private lemma posRealAux_half_pi_pos {L : ℝ} (hL : L ≠ 0) (p : ℕ) :
    0 < posRealAux L p (Real.pi / 2) := by
  rw [posRealAux_half_pi]
  have hpi : 0 < Real.pi := Real.pi_pos
  have habs : 0 < |L| := abs_pos.mpr hL
  positivity

private lemma exists_nat_posRealAux_properties {L : ℝ} (hL : L ≠ 0) (B : ℝ) :
    ∃ p : ℕ, 1 ≤ p ∧ 1 < posRealAux L p Real.pi - posRealAux L p (Real.pi / 2) ∧
      B < Real.sqrt (Real.pi / 2 * (Real.pi / 2 + 2 * Real.pi * (p : ℝ))) := by
  have habs : 0 < |L| := abs_pos.mpr hL
  have hpi : 0 < Real.pi := Real.pi_pos
  obtain ⟨p₁, hp₁⟩ := exists_nat_gt (4 * |L| / Real.pi + 1)
  obtain ⟨p₂, hp₂⟩ := exists_nat_gt ((max B 0) ^ 2)
  let p : ℕ := max (max p₁ p₂) 1
  have hp_ge1 : 1 ≤ p := le_max_right _ _
  have hp1_le : (p₁ : ℝ) ≤ (p : ℝ) :=
    Nat.cast_le.mpr ((le_max_left p₁ p₂).trans (le_max_left _ 1))
  have hp2_le : (p₂ : ℝ) ≤ (p : ℝ) :=
    Nat.cast_le.mpr ((le_max_right p₁ p₂).trans (le_max_left _ 1))
  have hp_pos : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge1
  refine ⟨p, hp_ge1, ?_, ?_⟩
  · rw [posRealAux_pi, posRealAux_half_pi]
    have hsq1 : 1 ≤ Real.sqrt (2 * (p : ℝ) + 1) :=
      Real.le_sqrt_of_sq_le (by linarith)
    have hsq_le : Real.sqrt (4 * (p : ℝ) + 1) ≤ (3 / 2) * Real.sqrt (2 * (p : ℝ) + 1) := by
      have h94 : Real.sqrt ((3 / 2 : ℝ) ^ 2 * (2 * (p : ℝ) + 1)) =
          (3 / 2) * Real.sqrt (2 * (p : ℝ) + 1) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      rw [← h94]
      exact Real.sqrt_le_sqrt (by linarith)
    have hlin : (2 * (p : ℝ) + 1) * Real.sqrt (4 * (p : ℝ) + 1) ≤
        (3 * (p : ℝ) + 3 / 2) * Real.sqrt (2 * (p : ℝ) + 1) := by
      have h1 : (2 * (p : ℝ) + 1) * Real.sqrt (4 * (p : ℝ) + 1) ≤
          (2 * (p : ℝ) + 1) * ((3 / 2) * Real.sqrt (2 * (p : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hsq_le (by linarith)
      linarith
    have hdiff_inner : (p : ℝ) ≤
        4 * ((p : ℝ) + 1) * Real.sqrt (2 * (p : ℝ) + 1) -
          (2 * (p : ℝ) + 1) * Real.sqrt (4 * (p : ℝ) + 1) := by
      have hmul : (p : ℝ) ≤ (p : ℝ) * Real.sqrt (2 * (p : ℝ) + 1) := by
        simpa using mul_le_mul_of_nonneg_left hsq1 (by positivity : (0 : ℝ) ≤ (p : ℝ))
      have h4p : ((p : ℝ) + (3 * (p : ℝ) + 3 / 2)) * Real.sqrt (2 * (p : ℝ) + 1) ≤
          4 * ((p : ℝ) + 1) * Real.sqrt (2 * (p : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      have hsplit : ((p : ℝ) + (3 * (p : ℝ) + 3 / 2)) * Real.sqrt (2 * (p : ℝ) + 1) =
          (p : ℝ) * Real.sqrt (2 * (p : ℝ) + 1) +
            (3 * (p : ℝ) + 3 / 2) * Real.sqrt (2 * (p : ℝ) + 1) := by ring
      linarith
    have hnum : Real.pi * (p : ℝ) ≤
        Real.pi * (4 * ((p : ℝ) + 1) * Real.sqrt (2 * (p : ℝ) + 1) -
          (2 * (p : ℝ) + 1) * Real.sqrt (4 * (p : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hdiff_inner hpi.le
    have hdiv_gt : 4 * |L| < Real.pi * (p : ℝ) := by
      have h1 : 4 * |L| / Real.pi < (p : ℝ) := lt_of_lt_of_le (by linarith) hp1_le
      have h2 : 4 * |L| < (p : ℝ) * Real.pi := (div_lt_iff₀ hpi).mp h1
      linarith
    rw [lt_sub_iff_add_lt, one_add_div (by positivity : 4 * |L| ≠ 0)]
    have hrew : Real.pi * ((p : ℝ) + 1) * Real.sqrt (2 * (p : ℝ) + 1) / |L| =
        4 * (Real.pi * ((p : ℝ) + 1) * Real.sqrt (2 * (p : ℝ) + 1)) / (4 * |L|) := by
      ring
    rw [hrew, div_lt_div_iff_of_pos_right (by positivity : 0 < 4 * |L|)]
    linarith
  · have hpi_sq : 1 ≤ Real.pi ^ 2 := by
      have hpi2 : 2 ≤ Real.pi := Real.two_le_pi
      nlinarith
    have hprod : (max B 0) ^ 2 < Real.pi / 2 * (Real.pi / 2 + 2 * Real.pi * (p : ℝ)) := by
      have h1 : (max B 0) ^ 2 < (p : ℝ) := lt_of_lt_of_le hp₂ hp2_le
      nlinarith
    exact lt_of_le_of_lt (le_max_left B 0) (Real.lt_sqrt_of_sq_lt hprod)

private lemma arg_ofReal_mul_exp_ofReal_mul_I {R θ : ℝ} (hR : 0 < R)
    (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    Complex.arg ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = θ := by
  have h1 : Complex.arg ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      Complex.arg (Complex.exp ((θ : ℂ) * Complex.I)) :=
    Complex.arg_real_mul _ hR
  rw [h1, Complex.arg_exp_mul_I]
  exact (toIocMod_eq_self Real.two_pi_pos).mpr
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

private lemma log_ofReal_mul_exp_ofReal_mul_I {R θ : ℝ} (hR : 0 < R)
    (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    Complex.log ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      (Real.log R : ℂ) + (θ : ℂ) * Complex.I := by
  have hnorm : ‖(R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = R := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [Complex.log, hnorm, arg_ofReal_mul_exp_ofReal_mul_I hR hθ]

/-- **Theorem 3.2 (quantitative excursion)**: for $c = 0$ and real $z_0 > 0$ with $z_0 \ne 1$,
every $r > 0$ admits an exponent $x \in E(z_0, 0)$ whose first iterate exceeds $r$. -/
theorem exists_excursion_mem_exponentSet_pos_real {z₀ : ℝ} (hz₀ : 0 < z₀) (hne : z₀ ≠ 1)
    {r : ℝ} (hr : 0 < r) :
    ∃ x ∈ exponentSet (z₀ : ℂ) 0, ∃ n : ℕ, r < ‖orbitSeq (z₀ : ℂ) 0 x n‖ := by
  have hz₀C : (z₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz₀.ne'
  set L : ℝ := Real.log z₀
  have hL : L ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hz₀ hne
  have hlog_z₀ : Complex.log (z₀ : ℂ) = (L : ℂ) :=
    (Complex.ofReal_log hz₀.le).symm
  obtain ⟨p, _, hgap, hM_low⟩ :=
    exists_nat_posRealAux_properties hL (max 0 (Real.log r))
  let m : ℕ := Nat.ceil (posRealAux L p (Real.pi / 2))
  have hm_ge : posRealAux L p (Real.pi / 2) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_le : (m : ℝ) ≤ posRealAux L p Real.pi := by
    have hlt : (m : ℝ) < posRealAux L p (Real.pi / 2) + 1 := Nat.ceil_lt_add_one
      (posRealAux_half_pi_pos hL p).le
    linarith
  have hivt := intermediate_value_Icc (by linarith [Real.pi_pos] : Real.pi / 2 ≤ Real.pi)
    (continuousOn_posRealAux L p)
  obtain ⟨θ, hθ_mem, hθ_eq⟩ := hivt ⟨hm_ge, hm_le⟩
  have hθ_pos : 0 < θ := by linarith [hθ_mem.1, Real.pi_pos]
  let T : ℝ := θ + 2 * Real.pi * (p : ℝ)
  have hT_pos : 0 < T := by
    dsimp [T]
    positivity
  let M : ℝ := Real.sqrt (θ * T)
  have hM_gt : max 0 (Real.log r) < M := by
    have hle : Real.pi / 2 * (Real.pi / 2 + 2 * Real.pi * (p : ℝ)) ≤ θ * T := by
      dsimp [T]
      nlinarith [hθ_mem.1, Real.pi_pos]
    exact hM_low.trans_le (Real.sqrt_le_sqrt hle)
  have hM_pos : 0 < M := lt_of_le_of_lt (le_max_left 0 (Real.log r)) hM_gt
  have hM_sq : M ^ 2 = θ * T := Real.sq_sqrt (mul_pos hθ_pos hT_pos).le
  let x : ℂ := ((M : ℂ) + (T : ℂ) * Complex.I) / (L : ℂ)
  have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  have hx_log0 : x * Complex.log (z₀ : ℂ) = (M : ℂ) + (T : ℂ) * Complex.I := by
    rw [hlog_z₀]
    dsimp [x]
    exact div_mul_cancel₀ _ hLC
  have hz₁_eq : (z₀ : ℂ) ^ x = (Real.exp M : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero hz₀C, mul_comm, hx_log0, Complex.exp_add,
      ← Complex.ofReal_exp]
    congr 1
    have hT_split : (T : ℂ) * Complex.I =
        (θ : ℂ) * Complex.I + (p : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      dsimp [T]
      push_cast
      ring
    rw [hT_split, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have hz₁_ne : (z₀ : ℂ) ^ x ≠ 0 := by
    rw [hz₁_eq]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos M).ne')
      (Complex.exp_ne_zero _)
  have hθ_Ioc : θ ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [hθ_mem.1, Real.pi_pos], hθ_mem.2⟩
  have hlog_z₁ : Complex.log ((z₀ : ℂ) ^ x) = (M : ℂ) + (θ : ℂ) * Complex.I := by
    rw [hz₁_eq, log_ofReal_mul_exp_ofReal_mul_I (Real.exp_pos M) hθ_Ioc, Real.log_exp]
  have hMT_sum : M * (T + θ) = 2 * Real.pi * (m : ℝ) * |L| := by
    have haux : posRealAux L p θ = (m : ℝ) := hθ_eq
    unfold posRealAux at haux
    have hT_rel : 2 * θ + 2 * Real.pi * (p : ℝ) = T + θ := by
      dsimp [T]
      ring
    have hM_rel : Real.sqrt (θ * (θ + 2 * Real.pi * (p : ℝ))) = M := rfl
    rw [hM_rel, hT_rel] at haux
    have hden : 2 * Real.pi * |L| ≠ 0 := by
      have : 0 < |L| := abs_pos.mpr hL
      positivity
    linarith [(div_eq_iff hden).mp haux]
  have hx_log1 : x * Complex.log ((z₀ : ℂ) ^ x) =
      (((M * (T + θ) / L : ℝ) : ℂ) * Complex.I) := by
    rw [hlog_z₁]
    dsimp [x]
    have hprod : ((M : ℂ) + (T : ℂ) * Complex.I) * ((M : ℂ) + (θ : ℂ) * Complex.I) =
        ((M * (T + θ) : ℝ) : ℂ) * Complex.I := by
      have hM2 : (M : ℂ) ^ 2 = (T : ℂ) * (θ : ℂ) := by
        rw [← Complex.ofReal_pow, hM_sq, mul_comm, Complex.ofReal_mul]
      push_cast
      linear_combination hM2 + (T : ℂ) * (θ : ℂ) * Complex.I_sq
    rw [div_mul_eq_mul_div, hprod, Complex.ofReal_div]
    ring
  have hz₂_eq : ((z₀ : ℂ) ^ x) ^ x = 1 := by
    rw [Complex.cpow_def_of_ne_zero hz₁_ne, mul_comm, hx_log1]
    rcases lt_or_gt_of_ne hL with hL_neg | hL_pos
    · have habs : |L| = -L := abs_of_neg hL_neg
      have hdiv : M * (T + θ) / L = ((-m : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [hMT_sum, habs]
        field_simp [hL]
        push_cast
        ring
      have hcast := congrArg Complex.ofReal hdiv
      rw [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_mul,
        Complex.ofReal_ofNat] at hcast
      have harg : (((M * (T + θ) / L : ℝ) : ℂ) * Complex.I) =
          ((-m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        rw [hcast]
        ring
      rw [harg, exp_int_mul_two_pi_mul_I]
    · have habs : |L| = L := abs_of_pos hL_pos
      have hdiv : M * (T + θ) / L = ((m : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [hMT_sum, habs]
        field_simp [hL]
        push_cast
        rfl
      have hcast := congrArg Complex.ofReal hdiv
      rw [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_mul,
        Complex.ofReal_ofNat] at hcast
      have harg : (((M * (T + θ) / L : ℝ) : ℂ) * Complex.I) =
          ((m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        rw [hcast]
        ring
      rw [harg, exp_int_mul_two_pi_mul_I]
  obtain ⟨hx_mem, horb1, _⟩ := purePower_collapse_mem_exponentSet hz₀C hz₁_ne hz₂_eq
  refine ⟨x, hx_mem, 1, ?_⟩
  rw [horb1, hz₁_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos M), Complex.norm_exp_ofReal_mul_I, mul_one]
  exact (Real.log_lt_iff_lt_exp hr).mp ((le_max_right 0 (Real.log r)).trans_lt hM_gt)

/-- **Theorem 3.2**: for $c = 0$ and real $z_0 > 0$ with $z_0 \ne 1$, the Exponent Set
$E(z_0, 0)$ admits no finite universal escape radius. -/
theorem not_exists_isUniversalEscapeRadius_pos_real {z₀ : ℝ} (hz₀ : 0 < z₀) (hne : z₀ ≠ 1) :
    ¬ ∃ r : ℝ, IsUniversalEscapeRadius (z₀ : ℂ) 0 r :=
  not_exists_isUniversalEscapeRadius_of_forall_excursion fun _ hr ↦
    exists_excursion_mem_exponentSet_pos_real hz₀ hne hr

end PositiveReal

/-! ### Section 6.2: Bounded-Excursion Invariant $A(z_0, c)$ -/

section BoundedExcursionInvariant

/-- The bounded-excursion invariant
$A(z_0, c) := \sup \{\lVert z_n(x) \rVert : x \in E(z_0, c),\, n \ge 0\} \in [0, \infty]$,
with empty supremum equal to $0$. -/
@[expose] noncomputable def boundedExcursionInvariant (z₀ c : ℂ) : ℝ≥0∞ :=
  ⨆ (x ∈ exponentSet z₀ c) (n : ℕ), ENNReal.ofReal ‖orbitSeq z₀ c x n‖

/-- Definitional unfolding of `boundedExcursionInvariant`. -/
theorem boundedExcursionInvariant_def (z₀ c : ℂ) :
    boundedExcursionInvariant z₀ c =
      ⨆ (x ∈ exponentSet z₀ c) (n : ℕ), ENNReal.ofReal ‖orbitSeq z₀ c x n‖ := rfl

/-- Every iterate of every $x \in E(z_0, c)$ is bounded in `ℝ≥0∞` by
`boundedExcursionInvariant z₀ c`. -/
theorem ofReal_norm_orbitSeq_le_boundedExcursionInvariant {z₀ c x : ℂ}
    (hx : x ∈ exponentSet z₀ c) (n : ℕ) :
    ENNReal.ofReal ‖orbitSeq z₀ c x n‖ ≤ boundedExcursionInvariant z₀ c := by
  rw [boundedExcursionInvariant_def]
  exact le_iSup_of_le x (le_iSup_of_le hx (le_iSup (fun m ↦ ENNReal.ofReal ‖orbitSeq z₀ c x m‖) n))

/-- Upper bound criterion for `boundedExcursionInvariant`. -/
theorem boundedExcursionInvariant_le_of_forall {z₀ c : ℂ} {B : ℝ}
    (h : ∀ x ∈ exponentSet z₀ c, ∀ n : ℕ, ‖orbitSeq z₀ c x n‖ ≤ B) :
    boundedExcursionInvariant z₀ c ≤ ENNReal.ofReal B := by
  rw [boundedExcursionInvariant_def]
  refine iSup₂_le fun x hx ↦ iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (h x hx n)

/-- Equivalence (Section 6.2): $A(z_0, c) < +\infty$ if and only if $E(z_0, c)$ admits a finite
universal escape radius. -/
theorem boundedExcursionInvariant_lt_top_iff {z₀ c : ℂ} :
    boundedExcursionInvariant z₀ c < ⊤ ↔ ∃ r : ℝ, IsUniversalEscapeRadius z₀ c r := by
  constructor
  · intro hlt
    let r : ℝ := (boundedExcursionInvariant z₀ c).toReal + 1
    have hr : 0 < r := by
      dsimp [r]
      linarith [ENNReal.toReal_nonneg (a := boundedExcursionInvariant z₀ c)]
    refine ⟨r, isUniversalEscapeRadius_iff_forall_mem_exponentSet.mpr ⟨hr, fun x hx n ↦ ?_⟩⟩
    have hle := ENNReal.toReal_mono hlt.ne (ofReal_norm_orbitSeq_le_boundedExcursionInvariant hx n)
    rw [ENNReal.toReal_ofReal (norm_nonneg _)] at hle
    dsimp [r]
    linarith
  · rintro ⟨r, hr⟩
    obtain ⟨_, hle⟩ := isUniversalEscapeRadius_iff_forall_mem_exponentSet.mp hr
    exact (boundedExcursionInvariant_le_of_forall hle).trans_lt ENNReal.ofReal_lt_top

/-- When $E(z_0, c)$ admits no finite universal escape radius, $A(z_0, c) = +\infty$. -/
theorem boundedExcursionInvariant_eq_top_of_not_exists_radius {z₀ c : ℂ}
    (h : ¬ ∃ r : ℝ, IsUniversalEscapeRadius z₀ c r) :
    boundedExcursionInvariant z₀ c = ⊤ := by
  by_contra hne
  exact h (boundedExcursionInvariant_lt_top_iff.mp (lt_top_iff_ne_top.mpr hne))

/-- Exact value $A(0, 0) = 0$. -/
theorem boundedExcursionInvariant_zero_zero :
    boundedExcursionInvariant 0 0 = 0 := by
  refine le_antisymm ?_ bot_le
  have hle := boundedExcursionInvariant_le_of_forall (z₀ := 0) (c := 0) (B := 0) fun x hx n ↦ ?_
  · simpa using hle
  · rw [exponentSet_zero_zero, Set.mem_ofPred_eq] at hx
    have hdef : IsAllTimeDefined 0 0 x := isAllTimeDefined_of_re_pos hx
    have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
    have horb : ∀ k : ℕ, orbitSeq 0 0 x k = 0 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [orbitSeq_succ_of_isAllTimeDefined hdef k, ih, Complex.zero_cpow hx0, add_zero]
    simp [horb n]

/-- Exact value $A(1, 0) = 1$. -/
theorem boundedExcursionInvariant_one_zero :
    boundedExcursionInvariant 1 0 = 1 := by
  refine le_antisymm ?_ ?_
  · have hle := boundedExcursionInvariant_le_of_forall (z₀ := 1) (c := 0) (B := 1)
      fun x _ n ↦ ?_
    · simpa using hle
    · obtain ⟨_, hseq⟩ := isAllTimeDefined_of_forall_ne_zero (z₀ := 1) (c := 0) (x := x)
        (fun _ ↦ 1) rfl (fun _ ↦ by simp) (fun _ ↦ one_ne_zero)
      simp [hseq n]
  · have h0 : (0 : ℂ) ∈ exponentSet 1 0 := by simp [exponentSet_one_zero]
    have hle := ofReal_norm_orbitSeq_le_boundedExcursionInvariant h0 0
    simpa using hle

/-- On the unit circle ($\lVert z_0 \rVert = 1, z_0 \ne 1$), $A(z_0, 0) = +\infty$. -/
theorem boundedExcursionInvariant_unit_circle {z₀ : ℂ} (hnorm : ‖z₀‖ = 1) (hne : z₀ ≠ 1) :
    boundedExcursionInvariant z₀ 0 = ⊤ :=
  boundedExcursionInvariant_eq_top_of_not_exists_radius
    (not_exists_isUniversalEscapeRadius_unit_circle hnorm hne)

/-- On the positive real axis ($z_0 > 0, z_0 \ne 1$), $A(z_0, 0) = +\infty$. -/
theorem boundedExcursionInvariant_pos_real {z₀ : ℝ} (hz₀ : 0 < z₀) (hne : z₀ ≠ 1) :
    boundedExcursionInvariant (z₀ : ℂ) 0 = ⊤ :=
  boundedExcursionInvariant_eq_top_of_not_exists_radius
    (not_exists_isUniversalEscapeRadius_pos_real hz₀ hne)

end BoundedExcursionInvariant

end Papers.arxiv_2608_07560
