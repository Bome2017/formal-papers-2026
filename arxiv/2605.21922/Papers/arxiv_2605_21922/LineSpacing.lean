module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael T. M. Emmerich, Mahboubeh
   Nezhadmoghaddam, Jesús Guillermo Falcón Cardona, "Exact Uniform L1 Spacing for
   Solow-Polasky Diversity on Lines and Ordered Pareto Fronts", arXiv:2605.21922,
   https://arxiv.org/abs/2605.21922v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.MetricMagnitude.Basic
public import PaperLib.Geometry.MetricMagnitude.PositiveDefinite
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Normed.Lp.PiLp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Solow--Polasky Diversity on Lines and Uniform Unit-Interval Spacing

This module formalizes Section 2.1 and Appendix A of Emmerich, Nezhadmoghaddam, and Falcón
Cardona (`arXiv:2605.21922`, `ENF2026L1v1.tex`) under standard Lean axioms:

- **Solow--Polasky diversity** `solowPolaskyDiversity` at inverse-length scale `β` via finite
  metric magnitude `Metric.finiteMagAt`, together with its inverse similarity matrix sum formula
  and well-definedness on `ℝ` and `ℓ₁` spaces for `β > 0`.
- **Finite Jensen inequality for uniform averages** (`finite_jensen_uniform_avg` and its equality
  characterization `finite_jensen_uniform_avg_eq_iff`, Appendix A), proved by induction on the
  number of points.
- **Strict monotonicity and strict concavity** of `t ↦ Real.tanh (β * t / 2)` on `[0, ∞)` for
  `β > 0` (`strictMonoOn_tanh_half_mul`, `strictConcaveOn_tanh_half_mul`).
- **Adjacent-gap line formula** (`line_gap_formula`, Equation (1)) for ordered finite subsets of
  `ℝ`.
- **Exact uniform spacing on `[0, 1]`** (`unit_line_uniform_spacing_le`,
  `unit_line_uniform_spacing_unique`, and `unit_line_uniform_spacing`, Theorem 1): among all
  `k`-point subsets of `[0, 1]` (`k ≥ 2`, `β > 0`), the uniformly spaced grid
  `{0, 1/(k - 1), ..., 1}` uniquely maximizes `solowPolaskyDiversity β` with value
  `1 + (k - 1) * Real.tanh (β / (2 * (k - 1)))`.
-/

namespace Papers.arxiv_2605_21922

open PaperLib

public section

/-! ### Solow--Polasky Diversity -/

/-- A finite subset `S` of a pseudometric space has well-defined Solow--Polasky diversity at
scale `β` when its exponential similarity matrix `(exp (-β * dist x y))_{x, y ∈ S}` has
magnitude. -/
def hasSolowPolaskyDiversity {M : Type*} [PseudoMetricSpace M] (β : ℝ) (S : Finset M) : Prop :=
  Metric.HasMetricMagAt S β

/-- Definitional unfolding of `hasSolowPolaskyDiversity`. -/
theorem hasSolowPolaskyDiversity_def {M : Type*} [PseudoMetricSpace M] (β : ℝ) (S : Finset M) :
    hasSolowPolaskyDiversity β S ↔ Metric.HasMetricMagAt S β :=
  Iff.rfl

/-- Simplification rewriting `hasSolowPolaskyDiversity` to `Metric.HasMetricMagAt`. -/
@[simp]
theorem hasSolowPolaskyDiversity_iff_hasMetricMagAt {M : Type*} [PseudoMetricSpace M]
    (β : ℝ) (S : Finset M) :
    hasSolowPolaskyDiversity β S ↔ Metric.HasMetricMagAt S β :=
  Iff.rfl

/-- The Solow--Polasky diversity `D_β(S)` of a finite subset `S` at scale `β`, coinciding with
the finite metric magnitude `Metric.finiteMagAt S β`. -/
@[expose]
noncomputable def solowPolaskyDiversity {M : Type*} [PseudoMetricSpace M]
    (β : ℝ) (S : Finset M) : ℝ :=
  Metric.finiteMagAt S β

/-- Definitional unfolding of `solowPolaskyDiversity`. -/
theorem solowPolaskyDiversity_def {M : Type*} [PseudoMetricSpace M] (β : ℝ) (S : Finset M) :
    solowPolaskyDiversity β S = Metric.finiteMagAt S β :=
  rfl

/-- Simplification rewriting `solowPolaskyDiversity` to `Metric.finiteMagAt`. -/
@[simp]
theorem solowPolaskyDiversity_eq_finiteMagAt {M : Type*} [PseudoMetricSpace M]
    (β : ℝ) (S : Finset M) :
    solowPolaskyDiversity β S = Metric.finiteMagAt S β :=
  rfl

/-- When the exponential similarity matrix `Z_S` of `S` at scale `β` is invertible, the
Solow--Polasky diversity `D_β(S)` equals `𝟏ᵀ Z_S⁻¹ 𝟏 = ∑_{x, y ∈ S} Z_S⁻¹(x, y)`. -/
theorem solowPolaskyDiversity_eq_sum_inv_of_isUnit {M : Type*} [PseudoMetricSpace M]
    [DecidableEq M] {β : ℝ} {S : Finset M}
    (hu : IsUnit (MagnitudeHomology.similarityMatrix (↥S) (Real.exp (-β)))) :
    solowPolaskyDiversity β S =
      ∑ x : ↥S, ∑ y : ↥S, (MagnitudeHomology.similarityMatrix (↥S) (Real.exp (-β)))⁻¹ x y := by
  rw [solowPolaskyDiversity_eq_finiteMagAt, Metric.finiteMagAt_eq_metricMagnitude_of_isUnit hu,
    MagnitudeHomology.metricMagnitude_def]

/-- Any finite subset of a pseudometric space that is positive definite at scale `β` has
well-defined Solow--Polasky diversity at scale `β`. -/
theorem hasSolowPolaskyDiversity_of_isPosDefAt {M : Type*} [PseudoMetricSpace M]
    {β : ℝ} (hM : Metric.IsPosDefAt M β) (S : Finset M) :
    hasSolowPolaskyDiversity β S := by
  rw [hasSolowPolaskyDiversity_iff_hasMetricMagAt, Metric.hasMetricMagAt_def]
  exact (hM.posDef_finset S).hasMagnitude

/-- For `β > 0`, every finite subset `S ⊆ ℝ` has well-defined Solow--Polasky diversity. -/
theorem hasSolowPolaskyDiversity_real_of_pos {β : ℝ} (hβ : 0 < β) (S : Finset ℝ) :
    hasSolowPolaskyDiversity β S :=
  hasSolowPolaskyDiversity_of_isPosDefAt (Metric.isPosDefAt_real hβ) S

/-- For `β > 0`, every finite subset `S ⊆ ℓ₁(Fin m)` has well-defined Solow--Polasky
diversity. -/
theorem hasSolowPolaskyDiversity_piLp_one_of_pos {m : ℕ} {β : ℝ} (hβ : 0 < β)
    (S : Finset (PiLp 1 (fun _ : Fin m ↦ ℝ))) :
    hasSolowPolaskyDiversity β S :=
  hasSolowPolaskyDiversity_of_isPosDefAt (Metric.isPosDefAt_piLp_one m hβ) S

/-! ### Appendix A: Finite Jensen Inequality for Uniform Averages -/

private theorem convex_uniform_avg_mem {I : Set ℝ} (hI : Convex ℝ I) :
    ∀ {n : ℕ}, 1 ≤ n → ∀ (u : Fin n → ℝ), (∀ i, u i ∈ I) →
      (1 / (n : ℝ)) * ∑ i : Fin n, u i ∈ I := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro u hu
    simp only [Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true, div_self, one_mul,
      Fin.sum_univ_one]
    exact hu 0
  | succ m hm ih =>
    intro u hu
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    let v : Fin m → ℝ := fun i ↦ u i.castSucc
    have hv_mem : (1 / (m : ℝ)) * ∑ i : Fin m, v i ∈ I := ih v (fun i ↦ hu i.castSucc)
    let a : ℝ := (m : ℝ) / ((m + 1 : ℕ) : ℝ)
    let b : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
    have ha : 0 ≤ a := div_nonneg hm_pos.le hm1_pos.le
    have hb : 0 ≤ b := div_nonneg zero_le_one hm1_pos.le
    have hab : a + b = 1 := by
      dsimp only [a, b]
      push_cast
      field_simp
    have hcomb : a • ((1 / (m : ℝ)) * ∑ i : Fin m, v i) + b • u (Fin.last m) =
        (1 / ((m + 1 : ℕ) : ℝ)) * ∑ i : Fin (m + 1), u i := by
      rw [Fin.sum_univ_castSucc]
      dsimp only [a, b, v]
      rw [smul_eq_mul, smul_eq_mul]
      push_cast
      field_simp
    rw [← hcomb]
    exact hI hv_mem (hu (Fin.last m)) ha hb hab

/-- **Appendix A (Finite Jensen inequality for uniform averages)**: For a concave function `f`
on a convex set `I ⊆ ℝ`, `n ≥ 1`, and points `u_1, ..., u_n ∈ I`, the uniform average of `f(u_i)`
is bounded above by `f` evaluated at the uniform average of `u_i`. -/
theorem finite_jensen_uniform_avg {I : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ I f) :
    ∀ {n : ℕ}, 1 ≤ n → ∀ (u : Fin n → ℝ), (∀ i, u i ∈ I) →
      (1 / (n : ℝ)) * ∑ i : Fin n, f (u i) ≤ f ((1 / (n : ℝ)) * ∑ i : Fin n, u i) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro u _
    simp only [Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true, div_self, one_mul,
      Fin.sum_univ_one, le_rfl]
  | succ m hm ih =>
    intro u hu
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    let v : Fin m → ℝ := fun i ↦ u i.castSucc
    let ubar : ℝ := (1 / (m : ℝ)) * ∑ i : Fin m, v i
    have hubar_mem : ubar ∈ I := convex_uniform_avg_mem hf.1 hm v (fun i ↦ hu i.castSucc)
    have h_ih : (1 / (m : ℝ)) * ∑ i : Fin m, f (v i) ≤ f ubar := ih v (fun i ↦ hu i.castSucc)
    let a : ℝ := (m : ℝ) / ((m + 1 : ℕ) : ℝ)
    let b : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
    have ha : 0 ≤ a := div_nonneg hm_pos.le hm1_pos.le
    have hb : 0 ≤ b := div_nonneg zero_le_one hm1_pos.le
    have hab : a + b = 1 := by
      dsimp only [a, b]
      push_cast
      field_simp
    have h_two : a * f ubar + b * f (u (Fin.last m)) ≤ f (a * ubar + b * u (Fin.last m)) := by
      simpa only [smul_eq_mul] using hf.2 hubar_mem (hu (Fin.last m)) ha hb hab
    have hlhs : (1 / ((m + 1 : ℕ) : ℝ)) * ∑ i : Fin (m + 1), f (u i) =
        a * ((1 / (m : ℝ)) * ∑ i : Fin m, f (v i)) + b * f (u (Fin.last m)) := by
      rw [Fin.sum_univ_castSucc]
      dsimp only [a, b, v]
      push_cast
      field_simp
    have hrhs : a * ubar + b * u (Fin.last m) =
        (1 / ((m + 1 : ℕ) : ℝ)) * ∑ i : Fin (m + 1), u i := by
      rw [Fin.sum_univ_castSucc]
      dsimp only [a, b, ubar, v]
      push_cast
      field_simp
    rw [hlhs, ← hrhs]
    calc
      a * ((1 / (m : ℝ)) * ∑ i : Fin m, f (v i)) + b * f (u (Fin.last m))
          ≤ a * f ubar + b * f (u (Fin.last m)) := by gcongr
      _ ≤ f (a * ubar + b * u (Fin.last m)) := h_two

/-- **Appendix A (Equality case in finite Jensen inequality)**: When `f` is strictly concave on
`I` and `n ≥ 2`, equality holds in `finite_jensen_uniform_avg` if and only if all `u_i` are
equal. -/
theorem finite_jensen_uniform_avg_eq_iff {I : Set ℝ} {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ I f) :
    ∀ {n : ℕ}, 2 ≤ n → ∀ (u : Fin n → ℝ), (∀ i, u i ∈ I) →
      ((1 / (n : ℝ)) * ∑ i : Fin n, f (u i) = f ((1 / (n : ℝ)) * ∑ i : Fin n, u i) ↔
        ∀ i j : Fin n, u i = u j) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro u hu
    constructor
    · intro heq
      have h01 : u 0 = u 1 := by
        by_contra hne
        have hlt := hf.2 (hu 0) (hu 1) hne (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
        simp only [smul_eq_mul, Fin.sum_univ_two, Nat.cast_ofNat] at heq hlt
        have harg : (1 / 2 : ℝ) * (u 0 + u 1) = (1 / 2 : ℝ) * u 0 + (1 / 2 : ℝ) * u 1 := by ring
        rw [harg] at heq
        linarith
      intro i j
      fin_cases i <;> fin_cases j <;> simp [h01]
    · intro hall
      have h01 : u 1 = u 0 := hall 1 0
      simp only [Fin.sum_univ_two, Nat.cast_ofNat, h01]
      ring_nf
  | succ m hm ih =>
    intro u hu
    constructor
    · intro heq
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      let v : Fin m → ℝ := fun i ↦ u i.castSucc
      let ubar : ℝ := (1 / (m : ℝ)) * ∑ i : Fin m, v i
      have hubar_mem : ubar ∈ I :=
        convex_uniform_avg_mem hf.1 (by omega) v (fun i ↦ hu i.castSucc)
      have h_ih_le : (1 / (m : ℝ)) * ∑ i : Fin m, f (v i) ≤ f ubar :=
        finite_jensen_uniform_avg hf.concaveOn (by omega) v (fun i ↦ hu i.castSucc)
      let a : ℝ := (m : ℝ) / ((m + 1 : ℕ) : ℝ)
      let b : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
      have ha_pos : 0 < a := div_pos hm_pos hm1_pos
      have hb_pos : 0 < b := div_pos zero_lt_one hm1_pos
      have hab : a + b = 1 := by
        dsimp only [a, b]
        push_cast
        field_simp
      have h_two_le : a * f ubar + b * f (u (Fin.last m)) ≤ f (a * ubar + b * u (Fin.last m)) := by
        simpa only [smul_eq_mul] using
          hf.concaveOn.2 hubar_mem (hu (Fin.last m)) ha_pos.le hb_pos.le hab
      have hlhs : (1 / ((m + 1 : ℕ) : ℝ)) * ∑ i : Fin (m + 1), f (u i) =
          a * ((1 / (m : ℝ)) * ∑ i : Fin m, f (v i)) + b * f (u (Fin.last m)) := by
        rw [Fin.sum_univ_castSucc]
        dsimp only [a, b, v]
        push_cast
        field_simp
      have hrhs : a * ubar + b * u (Fin.last m) =
          (1 / ((m + 1 : ℕ) : ℝ)) * ∑ i : Fin (m + 1), u i := by
        rw [Fin.sum_univ_castSucc]
        dsimp only [a, b, ubar, v]
        push_cast
        field_simp
      rw [hlhs, ← hrhs] at heq
      have h_mul_eq : a * ((1 / (m : ℝ)) * ∑ i : Fin m, f (v i)) = a * f ubar := by
        nlinarith
      have h_ih_eq : (1 / (m : ℝ)) * ∑ i : Fin m, f (v i) = f ubar :=
        mul_left_cancel₀ ha_pos.ne' h_mul_eq
      have h_two_eq : a * f ubar + b * f (u (Fin.last m)) = f (a * ubar + b * u (Fin.last m)) := by
        linarith
      have hubar_eq_last : ubar = u (Fin.last m) := by
        by_contra hne
        have hlt := hf.2 hubar_mem (hu (Fin.last m)) hne ha_pos hb_pos hab
        simp only [smul_eq_mul] at hlt
        linarith
      have hv_all : ∀ i j : Fin m, u i.castSucc = u j.castSucc :=
        (ih v (fun i ↦ hu i.castSucc)).mp h_ih_eq
      let i0 : Fin m := ⟨0, by omega⟩
      have hv_const : ∀ i : Fin m, u i.castSucc = u i0.castSucc := fun i ↦ hv_all i i0
      have hubar_eq_i0 : ubar = u i0.castSucc := by
        dsimp only [ubar, v]
        simp_rw [hv_const]
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp [hm_pos.ne']
      have hall_i0 : ∀ i : Fin (m + 1), u i = u i0.castSucc := by
        intro i
        refine Fin.lastCases ?_ ?_ i
        · exact hubar_eq_last.symm.trans hubar_eq_i0
        · exact hv_const
      intro i j
      exact (hall_i0 i).trans (hall_i0 j).symm
    · intro hall
      let i0 : Fin (m + 1) := ⟨0, by omega⟩
      have hconst : ∀ i : Fin (m + 1), u i = u i0 := fun i ↦ hall i i0
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      simp_rw [hconst]
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul]
      field_simp [hm1_pos.ne']

/-! ### Monotonicity and Strict Concavity of `t ↦ tanh(β t / 2)` -/

/-- For `β > 0`, the gap contribution function `t ↦ tanh(β t / 2)` is strictly increasing on
`ℝ`. -/
theorem strictMonoOn_tanh_half_mul {β : ℝ} (hβ : 0 < β) :
    StrictMono (fun t : ℝ ↦ Real.tanh (β * t / 2)) := by
  intro t₁ t₂ ht
  apply Real.tanh_strictMono
  nlinarith

private theorem cosh_lt_cosh_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    Real.cosh x < Real.cosh y := by
  have hexp1 : Real.exp x < Real.exp y := Real.exp_lt_exp.mpr hxy
  have hexp2 : Real.exp (-(x + y)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hprod : 0 < (Real.exp y - Real.exp x) * (1 - Real.exp (-(x + y))) :=
    mul_pos (sub_pos.mpr hexp1) (sub_pos.mpr hexp2)
  have hexp_mul : Real.exp y * Real.exp (-(x + y)) = Real.exp (-x) := by
    rw [← Real.exp_add]
    ring_nf
  have hexp_mul2 : Real.exp x * Real.exp (-(x + y)) = Real.exp (-y) := by
    rw [← Real.exp_add]
    ring_nf
  rw [Real.cosh_eq, Real.cosh_eq]
  nlinarith

private theorem deriv_tanh_half_mul (β t : ℝ) :
    deriv (fun s : ℝ ↦ Real.tanh (β * s / 2)) t = (β / 2) / Real.cosh (β * t / 2) ^ 2 := by
  have hlin : HasDerivAt (fun s : ℝ ↦ β * s / 2) (β * 1 / 2) t :=
    ((hasDerivAt_id t).const_mul β).div_const 2
  have hcomp := (Real.hasDerivAt_tanh (β * t / 2)).comp t hlin
  change HasDerivAt (fun s : ℝ ↦ Real.tanh (β * s / 2)) _ t at hcomp
  rw [hcomp.deriv]
  ring

/-- For `β > 0`, the gap contribution function `t ↦ tanh(β t / 2)` is strictly concave on
`[0, ∞)`. -/
theorem strictConcaveOn_tanh_half_mul {β : ℝ} (hβ : 0 < β) :
    StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ Real.tanh (β * t / 2)) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) ?_ ?_
  · exact (Real.continuous_tanh.comp
      (by fun_prop : Continuous fun t : ℝ ↦ β * t / 2)).continuousOn
  · rw [interior_Ici]
    intro t₁ ht₁ t₂ ht₂ ht
    rw [deriv_tanh_half_mul, deriv_tanh_half_mul]
    have hx₁ : 0 < β * t₁ / 2 := by
      have : 0 < t₁ := ht₁
      positivity
    have hxy : β * t₁ / 2 < β * t₂ / 2 := by nlinarith
    have hcosh_lt : Real.cosh (β * t₁ / 2) < Real.cosh (β * t₂ / 2) :=
      cosh_lt_cosh_of_nonneg hx₁.le hxy
    have hcosh_pos : 0 < Real.cosh (β * t₁ / 2) := Real.cosh_pos _
    have hsq_lt : Real.cosh (β * t₁ / 2) ^ 2 < Real.cosh (β * t₂ / 2) ^ 2 :=
      pow_lt_pow_left₀ hcosh_lt hcosh_pos.le (by decide)
    exact div_lt_div_of_pos_left (by positivity) (sq_pos_of_pos hcosh_pos) hsq_lt

/-! ### Equation (1): Adjacent-Gap Formula on the Real Line -/

/-- **Equation (1) (`eq:line-formula`)**: For any strictly increasing `k`-tuple `x : Fin k → ℝ`
(`k > 0`) and scale `β : ℝ`, the Solow--Polasky diversity of `{x_1, ..., x_k}` equals
`1 + ∑_{i=1}^{k-1} tanh(β (x_{i+1} - x_i) / 2)`. -/
theorem line_gap_formula {k : ℕ} (hk : 0 < k) {x : Fin k → ℝ} (hx : StrictMono x) (β : ℝ) :
    solowPolaskyDiversity β (Finset.image x Finset.univ) =
      1 + ∑ i : Fin (k - 1),
        Real.tanh (β * (x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩) / 2) := by
  rw [solowPolaskyDiversity_eq_finiteMagAt, Metric.finiteMagAt_image_strictMono_real hk hx β]

/-! ### Theorem 1: Exact Uniform Spacing on `[0, 1]` -/

/-- The `i`-th point `i / (k - 1)` of the uniformly spaced `k`-point grid on `[0, 1]`. -/
@[expose]
noncomputable def uniformLineGridPoint (k : ℕ) (i : Fin k) : ℝ :=
  (i : ℝ) / ((k - 1 : ℕ) : ℝ)

/-- Definitional unfolding of `uniformLineGridPoint`. -/
theorem uniformLineGridPoint_def (k : ℕ) (i : Fin k) :
    uniformLineGridPoint k i = (i : ℝ) / ((k - 1 : ℕ) : ℝ) :=
  rfl

/-- Evaluation of `uniformLineGridPoint`. -/
@[simp]
theorem uniformLineGridPoint_apply (k : ℕ) (i : Fin k) :
    uniformLineGridPoint k i = (i : ℝ) / ((k - 1 : ℕ) : ℝ) :=
  rfl

/-- For `k ≥ 2`, `uniformLineGridPoint k` is strictly increasing. -/
theorem uniformLineGridPoint_strictMono {k : ℕ} (hk : 2 ≤ k) :
    StrictMono (uniformLineGridPoint k) := by
  intro i j hij
  simp only [uniformLineGridPoint_apply]
  have hden : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hden

/-- The uniformly spaced `k`-point subset `{0, 1/(k - 1), 2/(k - 1), ..., 1}` of `[0, 1]`. -/
@[expose]
noncomputable def uniformLineGrid (k : ℕ) : Finset ℝ :=
  Finset.image (uniformLineGridPoint k) Finset.univ

/-- Definitional unfolding of `uniformLineGrid`. -/
theorem uniformLineGrid_def (k : ℕ) :
    uniformLineGrid k = Finset.image (uniformLineGridPoint k) Finset.univ :=
  rfl

/-- For `k ≥ 2`, `uniformLineGrid k` has cardinality `k`. -/
theorem uniformLineGrid_card {k : ℕ} (hk : 2 ≤ k) :
    (uniformLineGrid k).card = k := by
  rw [uniformLineGrid_def,
    Finset.card_image_of_injective _ (uniformLineGridPoint_strictMono hk).injective,
    Finset.card_fin]

/-- For `k ≥ 2`, `uniformLineGrid k` is a subset of `[0, 1]`. -/
theorem uniformLineGrid_subset_unitInterval {k : ℕ} (hk : 2 ≤ k) :
    (uniformLineGrid k : Set ℝ) ⊆ Set.Icc 0 1 := by
  intro y hy
  rw [Finset.mem_coe, uniformLineGrid_def, Finset.mem_image] at hy
  rcases hy with ⟨i, _, rfl⟩
  simp only [uniformLineGridPoint_apply, Set.mem_Icc]
  have hden : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hi_le : (i : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
  exact ⟨div_nonneg (Nat.cast_nonneg _) hden.le, (div_le_one hden).mpr hi_le⟩

/-- Exact Solow--Polasky diversity of the uniformly spaced grid `uniformLineGrid k` (`k ≥ 2`). -/
theorem solowPolaskyDiversity_uniformLineGrid {k : ℕ} (hk : 2 ≤ k) (β : ℝ) :
    solowPolaskyDiversity β (uniformLineGrid k) =
      1 + ((k - 1 : ℕ) : ℝ) * Real.tanh (β / (2 * ((k - 1 : ℕ) : ℝ))) := by
  rw [uniformLineGrid_def, line_gap_formula (by omega) (uniformLineGridPoint_strictMono hk) β]
  have hden : ((k - 1 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have hterm : ∀ i : Fin (k - 1),
      Real.tanh (β * (uniformLineGridPoint k ⟨i.1 + 1, by omega⟩ -
        uniformLineGridPoint k ⟨i.1, by omega⟩) / 2) =
      Real.tanh (β / (2 * ((k - 1 : ℕ) : ℝ))) := by
    intro i
    congr 1
    simp only [uniformLineGridPoint_apply]
    push_cast
    field_simp
    ring
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

private theorem sum_consecutive_gaps :
    ∀ {k : ℕ} (hk : 2 ≤ k) (x : Fin k → ℝ),
      ∑ i : Fin (k - 1), (x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩) =
        x ⟨k - 1, by omega⟩ - x ⟨0, by omega⟩ := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro x
    exact Fin.sum_univ_one _
  | succ m hm ih =>
    intro x
    let e : Fin (m + 1 - 1) ≃ Fin ((m - 1) + 1) := finCongr (by omega)
    have hreindex : ∑ i : Fin (m + 1 - 1), (x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩) =
        ∑ j : Fin ((m - 1) + 1), (x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩) :=
      Finset.sum_equiv e (fun _ ↦ by simp) (fun i _ ↦ rfl)
    rw [hreindex, Fin.sum_univ_castSucc]
    have hprev : ∑ i : Fin (m - 1),
        (x ⟨(i.castSucc).1 + 1, by omega⟩ - x ⟨(i.castSucc).1, by omega⟩) =
        x ⟨m - 1, by omega⟩ - x ⟨0, by omega⟩ :=
      ih (fun j : Fin m ↦ x ⟨j.1, by omega⟩)
    rw [hprev]
    have hlast : x ⟨(Fin.last (m - 1)).1 + 1, by omega⟩ -
        x ⟨(Fin.last (m - 1)).1, by omega⟩ =
        x ⟨m + 1 - 1, by omega⟩ - x ⟨m - 1, by omega⟩ := by
      congr 1
      · congr 1
        ext
        simp only [Fin.val_last]
        omega
    rw [hlast]
    ring

private theorem eq_uniformLineGridPoint_of_const_gaps {k : ℕ} (hk : 2 ≤ k) {x : Fin k → ℝ}
    (hx0 : x ⟨0, by omega⟩ = 0)
    (hgap : ∀ i : Fin (k - 1),
      x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩ = 1 / ((k - 1 : ℕ) : ℝ)) :
    ∀ i : Fin k, x i = uniformLineGridPoint k i := by
  intro i
  rcases i with ⟨m, hm⟩
  induction m with
  | zero =>
    simpa [uniformLineGridPoint_apply] using hx0
  | succ m ih =>
    have hstep := hgap ⟨m, by omega⟩
    have ihm := ih (by omega)
    simp only [uniformLineGridPoint_apply] at ihm ⊢
    push_cast
    linarith [show (1 : ℝ) / ((k - 1 : ℕ) : ℝ) = ((m : ℝ) + 1) / ((k - 1 : ℕ) : ℝ) -
      (m : ℝ) / ((k - 1 : ℕ) : ℝ) by ring]

/-- **Theorem 1 (Optimality bound)**: For `k ≥ 2` and `β > 0`, every `k`-point subset
`S ⊆ [0, 1]` satisfies `D_β(S) ≤ D_β(S_k^★)`. -/
theorem unit_line_uniform_spacing_le {k : ℕ} (hk : 2 ≤ k) {β : ℝ} (hβ : 0 < β)
    {S : Finset ℝ} (hS_sub : (S : Set ℝ) ⊆ Set.Icc 0 1) (hS_card : S.card = k) :
    solowPolaskyDiversity β S ≤ solowPolaskyDiversity β (uniformLineGrid k) := by
  let iso : Fin k ≃o S := S.orderIsoOfFin hS_card
  let x : Fin k → ℝ := fun i ↦ (iso i).1
  have hx_mono : StrictMono x := fun i j hij ↦ iso.strictMono hij
  have hx_img : Finset.image x Finset.univ = S := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, x]
    constructor
    · rintro ⟨i, rfl⟩
      exact (iso i).2
    · intro hy
      exact ⟨iso.symm ⟨y, hy⟩, congrArg Subtype.val (iso.apply_symm_apply ⟨y, hy⟩)⟩
  have hx_mem_Icc : ∀ i : Fin k, x i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ hS_sub (iso i).2
  let δ : Fin (k - 1) → ℝ := fun i ↦ x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩
  have hδ_nonneg : ∀ i : Fin (k - 1), δ i ∈ Set.Ici (0 : ℝ) := by
    intro i
    simp only [Set.mem_Ici, δ, sub_nonneg]
    exact (hx_mono (Fin.mk_lt_mk.mpr (by omega))).le
  have hδ_sum_le : ∑ i : Fin (k - 1), δ i ≤ 1 := by
    have hsum : ∑ i : Fin (k - 1), δ i = x ⟨k - 1, by omega⟩ - x ⟨0, by omega⟩ :=
      sum_consecutive_gaps hk x
    have h0 := (hx_mem_Icc ⟨0, by omega⟩).1
    have h1 := (hx_mem_Icc ⟨k - 1, by omega⟩).2
    linarith
  have hm_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let δ_avg : ℝ := (1 / ((k - 1 : ℕ) : ℝ)) * ∑ i : Fin (k - 1), δ i
  have hδ_avg_le : δ_avg ≤ 1 / ((k - 1 : ℕ) : ℝ) := by
    dsimp only [δ_avg]
    calc
      (1 / ((k - 1 : ℕ) : ℝ)) * ∑ i : Fin (k - 1), δ i
          ≤ (1 / ((k - 1 : ℕ) : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hδ_sum_le (by positivity)
      _ = 1 / ((k - 1 : ℕ) : ℝ) := mul_one _
  have hjensen := finite_jensen_uniform_avg (strictConcaveOn_tanh_half_mul hβ).concaveOn
    (by omega : 1 ≤ k - 1) δ hδ_nonneg
  have hsum_le_avg : ∑ i : Fin (k - 1), Real.tanh (β * δ i / 2) ≤
      ((k - 1 : ℕ) : ℝ) * Real.tanh (β * δ_avg / 2) := by
    have hmul := mul_le_mul_of_nonneg_left hjensen hm_pos.le
    have hcancel : ((k - 1 : ℕ) : ℝ) *
        ((1 / ((k - 1 : ℕ) : ℝ)) * ∑ i : Fin (k - 1), Real.tanh (β * δ i / 2)) =
        ∑ i : Fin (k - 1), Real.tanh (β * δ i / 2) := by
      field_simp [hm_pos.ne']
    linarith
  have hmono_le : Real.tanh (β * δ_avg / 2) ≤ Real.tanh (β / (2 * ((k - 1 : ℕ) : ℝ))) := by
    have harg : β * (1 / ((k - 1 : ℕ) : ℝ)) / 2 = β / (2 * ((k - 1 : ℕ) : ℝ)) := by ring
    rw [← harg]
    exact (strictMonoOn_tanh_half_mul hβ).monotone hδ_avg_le
  rw [← hx_img, line_gap_formula (by omega) hx_mono β, solowPolaskyDiversity_uniformLineGrid hk β]
  have hmul2 := mul_le_mul_of_nonneg_left hmono_le hm_pos.le
  dsimp only [δ] at hsum_le_avg
  linarith

/-- **Theorem 1 (Uniqueness of maximizer)**: For `k ≥ 2` and `β > 0`, a `k`-point subset
`S ⊆ [0, 1]` achieves `D_β(S) = D_β(S_k^★)` if and only if `S = S_k^★`. -/
theorem unit_line_uniform_spacing_unique {k : ℕ} (hk : 2 ≤ k) {β : ℝ} (hβ : 0 < β)
    {S : Finset ℝ} (hS_sub : (S : Set ℝ) ⊆ Set.Icc 0 1) (hS_card : S.card = k) :
    solowPolaskyDiversity β S = solowPolaskyDiversity β (uniformLineGrid k) ↔
      S = uniformLineGrid k := by
  constructor
  · intro heq
    let iso : Fin k ≃o S := S.orderIsoOfFin hS_card
    let x : Fin k → ℝ := fun i ↦ (iso i).1
    have hx_mono : StrictMono x := fun i j hij ↦ iso.strictMono hij
    have hx_img : Finset.image x Finset.univ = S := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, x]
      constructor
      · rintro ⟨i, rfl⟩
        exact (iso i).2
      · intro hy
        exact ⟨iso.symm ⟨y, hy⟩, congrArg Subtype.val (iso.apply_symm_apply ⟨y, hy⟩)⟩
    have hx_mem_Icc : ∀ i : Fin k, x i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ hS_sub (iso i).2
    let δ : Fin (k - 1) → ℝ := fun i ↦ x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩
    have hδ_nonneg : ∀ i : Fin (k - 1), δ i ∈ Set.Ici (0 : ℝ) := by
      intro i
      simp only [Set.mem_Ici, δ, sub_nonneg]
      exact (hx_mono (Fin.mk_lt_mk.mpr (by omega))).le
    have hsum_δ : ∑ i : Fin (k - 1), δ i = x ⟨k - 1, by omega⟩ - x ⟨0, by omega⟩ :=
      sum_consecutive_gaps hk x
    have h0_ge := (hx_mem_Icc ⟨0, by omega⟩).1
    have h1_le := (hx_mem_Icc ⟨k - 1, by omega⟩).2
    have hδ_sum_le : ∑ i : Fin (k - 1), δ i ≤ 1 := by linarith
    have hm_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    let δ_avg : ℝ := (1 / ((k - 1 : ℕ) : ℝ)) * ∑ i : Fin (k - 1), δ i
    have hδ_avg_le : δ_avg ≤ 1 / ((k - 1 : ℕ) : ℝ) := by
      dsimp only [δ_avg]
      calc
        (1 / ((k - 1 : ℕ) : ℝ)) * ∑ i : Fin (k - 1), δ i
            ≤ (1 / ((k - 1 : ℕ) : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hδ_sum_le (by positivity)
        _ = 1 / ((k - 1 : ℕ) : ℝ) := mul_one _
    have hjensen := finite_jensen_uniform_avg (strictConcaveOn_tanh_half_mul hβ).concaveOn
      (by omega : 1 ≤ k - 1) δ hδ_nonneg
    have hsum_le_avg : ∑ i : Fin (k - 1), Real.tanh (β * δ i / 2) ≤
        ((k - 1 : ℕ) : ℝ) * Real.tanh (β * δ_avg / 2) := by
      have hmul := mul_le_mul_of_nonneg_left hjensen hm_pos.le
      have hcancel : ((k - 1 : ℕ) : ℝ) *
          ((1 / ((k - 1 : ℕ) : ℝ)) * ∑ i : Fin (k - 1), Real.tanh (β * δ i / 2)) =
          ∑ i : Fin (k - 1), Real.tanh (β * δ i / 2) := by
        field_simp [hm_pos.ne']
      linarith
    have harg : β * (1 / ((k - 1 : ℕ) : ℝ)) / 2 = β / (2 * ((k - 1 : ℕ) : ℝ)) := by ring
    have hmono_le : Real.tanh (β * δ_avg / 2) ≤ Real.tanh (β / (2 * ((k - 1 : ℕ) : ℝ))) := by
      rw [← harg]
      exact (strictMonoOn_tanh_half_mul hβ).monotone hδ_avg_le
    rw [← hx_img, line_gap_formula (by omega) hx_mono β,
      solowPolaskyDiversity_uniformLineGrid hk β] at heq
    have hsum_eq : ∑ i : Fin (k - 1), Real.tanh (β * δ i / 2) =
        ((k - 1 : ℕ) : ℝ) * Real.tanh (β / (2 * ((k - 1 : ℕ) : ℝ))) := by
      dsimp only [δ]
      linarith
    have hmul2 := mul_le_mul_of_nonneg_left hmono_le hm_pos.le
    have hmono_eq : Real.tanh (β * δ_avg / 2) = Real.tanh (β * (1 / ((k - 1 : ℕ) : ℝ)) / 2) := by
      rw [harg]
      exact mul_left_cancel₀ hm_pos.ne' (by linarith)
    have hδ_avg_eq : δ_avg = 1 / ((k - 1 : ℕ) : ℝ) :=
      (strictMonoOn_tanh_half_mul hβ).injective hmono_eq
    have hδ_sum_eq_one : ∑ i : Fin (k - 1), δ i = 1 := by
      dsimp only [δ_avg] at hδ_avg_eq
      have hmul := congrArg (fun z : ℝ ↦ ((k - 1 : ℕ) : ℝ) * z) hδ_avg_eq
      field_simp [hm_pos.ne'] at hmul
      linarith
    have hx0 : x ⟨0, by omega⟩ = 0 := by linarith
    have hgap_const : ∀ i : Fin (k - 1), δ i = 1 / ((k - 1 : ℕ) : ℝ) := by
      by_cases hk2 : k = 2
      · subst hk2
        intro i
        fin_cases i
        simpa [Fin.sum_univ_one] using hδ_sum_eq_one
      · have hk3 : 2 ≤ k - 1 := by omega
        have hjensen_eq : (1 / ((k - 1 : ℕ) : ℝ)) * ∑ i : Fin (k - 1), Real.tanh (β * δ i / 2) =
            Real.tanh (β * δ_avg / 2) := by
          rw [hsum_eq, hmono_eq, harg]
          field_simp [hm_pos.ne']
        have hall_δ : ∀ i j : Fin (k - 1), δ i = δ j :=
          (finite_jensen_uniform_avg_eq_iff (strictConcaveOn_tanh_half_mul hβ) hk3 δ
            hδ_nonneg).mp hjensen_eq
        intro i
        have hconst : ∀ j : Fin (k - 1), δ j = δ i := fun j ↦ hall_δ j i
        have hsum_i := hδ_sum_eq_one
        simp_rw [hconst, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum_i
        field_simp [hm_pos.ne'] at hsum_i ⊢
        linarith
    have hx_eq : x = uniformLineGridPoint k :=
      funext (eq_uniformLineGridPoint_of_const_gaps hk hx0 hgap_const)
    rw [← hx_img, hx_eq, uniformLineGrid_def]
  · rintro rfl
    rfl

/-- **Theorem 1 (Uniform spacing on the unit interval)**: For `k ≥ 2` and `β > 0`, among all
`k`-point subsets of `[0, 1]`, the uniformly spaced grid `uniformLineGrid k` has cardinality `k`,
lies in `[0, 1]`, achieves Solow--Polasky diversity `1 + (k - 1) tanh(β / (2(k - 1)))`, and is
the unique maximizing `k`-point subset of `[0, 1]`. -/
theorem unit_line_uniform_spacing {k : ℕ} (hk : 2 ≤ k) {β : ℝ} (hβ : 0 < β) :
    (uniformLineGrid k : Set ℝ) ⊆ Set.Icc 0 1 ∧
      (uniformLineGrid k).card = k ∧
      solowPolaskyDiversity β (uniformLineGrid k) =
        1 + ((k - 1 : ℕ) : ℝ) * Real.tanh (β / (2 * ((k - 1 : ℕ) : ℝ))) ∧
      ∀ S : Finset ℝ, (S : Set ℝ) ⊆ Set.Icc 0 1 → S.card = k →
        solowPolaskyDiversity β S ≤ solowPolaskyDiversity β (uniformLineGrid k) ∧
        (solowPolaskyDiversity β S = solowPolaskyDiversity β (uniformLineGrid k) ↔
          S = uniformLineGrid k) :=
  ⟨uniformLineGrid_subset_unitInterval hk, uniformLineGrid_card hk,
    solowPolaskyDiversity_uniformLineGrid hk β,
    fun _ hS_sub hS_card ↦
      ⟨unit_line_uniform_spacing_le hk hβ hS_sub hS_card,
        unit_line_uniform_spacing_unique hk hβ hS_sub hS_card⟩⟩

end

end Papers.arxiv_2605_21922
