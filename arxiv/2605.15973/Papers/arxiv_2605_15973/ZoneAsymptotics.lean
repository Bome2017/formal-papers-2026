module

/- Source paper attribution (adapted work):
Authors/Creators: Joaquín Menacho, Marta Pellicer, J. Solà-Morales
Title: On the rate of convergence to steady state in a linear chromatography model
Source: arXiv:2605.15973, https://arxiv.org/abs/2605.15973
Copyright (c) 2026 Joaquín Menacho, Marta Pellicer, J. Solà-Morales
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
  legalcode: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of Warranties: Provided without warranties (CC BY 4.0 Section 5).
Modifications: Adapted into a Lean 4 formalization from the source preprint;
  no endorsement by the original authors is implied. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2605_15973.ZoneTransition

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Order.Field

/-!
# Asymptotic Predicates `O(1)`, `O^+(1)`, and Zone Transition Asymptotics

Formalization of the bounded-order and strictly-positive-order asymptotic predicates `O(1)` and
`O^+(1)` from Remark 3.1, together with the `|λ| → ∞` asymptotic expansions of `a_i(λ)`,
`φ_{a_i}(λ)`, `b_i(λ)`, `e^{a_i(λ)} / b_i(λ)`, `sinh b_i(λ)`, `cosh b_i(λ)`, and the zone
transition matrices `M_i(λ)` (`arXiv:2605.15973`, Section 3.1 and Appendix B).

## Main declarations

* `IsBigOOne`, `IsBigOPlusOne`, `isBigOOne_iff_isBigO_one`, `IsBigOPlusOne.isBigOOne`,
  `isBigOOne_of_tendsto`, `isBigOPlusOne_of_tendsto_pos`.
* `zoneRealA_sub_linear_isBigOOne`, `zonePhiA_sub_linear_isBigOOne`, `zoneRealB_sq_sub_zonePhiA_sq`,
  `zoneRealB_expansion_isBigOOne_atTop`, `zoneRealB_expansion_isBigOOne_atBot`,
  `exists_printed_appendixB_bi_atBot_not_isBigOOne`.
* `exp_zoneRealA_div_zoneRealB_isBigOPlusOne_atTop`,
  `exp_zoneRealA_div_zoneRealB_isBigOPlusOne_atBot`,
  `tendsto_exp_smul_fundamentalMatrixReal_atBot`,
  `tendsto_exp_smul_fundamentalMatrixReal_atTop`.

## Source correspondence

* Section 3.1, Remark 3.1: `IsBigOOne`, `IsBigOPlusOne`.
* Appendix B (zone transition expansions): `zoneRealA_sub_linear_isBigOOne`,
  `zonePhiA_sub_linear_isBigOOne`, `zoneRealB_expansion_isBigOOne_atTop`,
  `zoneRealB_expansion_isBigOOne_atBot`, `tendsto_exp_smul_fundamentalMatrixReal_atBot`,
  `tendsto_exp_smul_fundamentalMatrixReal_atTop`.

## Formalization notes

* In Appendix B (line 1821 of `arXiv:2605.15973v1`), the `|λ|⁻¹` term in the display formula for
  `b_i(λ)` is printed with an extra `sign(λ)` factor (`-P² R² / (v_i + 1) * sign(λ) * |λ|⁻¹`).
  For `λ → -∞`, `zoneRealB_expansion_isBigOOne_atBot` proves the true `-P² R² / (v_i + 1) * |λ|⁻¹`
  coefficient (matching line 1852), and `exists_printed_appendixB_bi_atBot_not_isBigOOne` refutes
  the printed `sign(λ)` variant.
-/

@[expose] public section

namespace Papers.arxiv_2605_15973

open Filter MeasureTheory Set TopologicalSpace
open scoped Asymptotics Matrix Matrix.Norms.Operator Topology

/-! ### 1. Bounded (`O(1)`) and Positive-Order (`O^+(1)`) Asymptotic Predicates -/

/-- Bounded-order predicate `φ(λ) = O(1)` along a filter `l` on `ℝ`, meaning `|φ(λ)| ≤ M`
eventually along `l` for some `M > 0`. -/
def IsBigOOne (l : Filter ℝ) (φ : ℝ → ℝ) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ᶠ lam in l, |φ lam| ≤ M

theorem isBigOOne_def (l : Filter ℝ) (φ : ℝ → ℝ) :
    IsBigOOne l φ ↔ ∃ M : ℝ, 0 < M ∧ ∀ᶠ lam in l, |φ lam| ≤ M := Iff.rfl

/-- Strictly-positive bounded-order predicate `φ(λ) = O^+(1)` along a filter `l` on `ℝ`, meaning
`0 < m ≤ φ(λ) ≤ M` eventually along `l` for some constants `m, M`. -/
def IsBigOPlusOne (l : Filter ℝ) (φ : ℝ → ℝ) : Prop :=
  ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ᶠ lam in l, m ≤ φ lam ∧ φ lam ≤ M

theorem isBigOPlusOne_def (l : Filter ℝ) (φ : ℝ → ℝ) :
    IsBigOPlusOne l φ ↔ ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ᶠ lam in l, m ≤ φ lam ∧ φ lam ≤ M := Iff.rfl

/-- `IsBigOOne l φ` agrees with Mathlib's `φ =O[l] 1`. -/
theorem isBigOOne_iff_isBigO_one (l : Filter ℝ) (φ : ℝ → ℝ) :
    IsBigOOne l φ ↔ φ =O[l] (fun _ : ℝ ↦ (1 : ℝ)) := by
  rw [isBigOOne_def, Asymptotics.isBigO_iff]
  constructor
  · rintro ⟨M, _, hM⟩
    exact ⟨M, hM.mono fun x hx ↦ by simpa using hx⟩
  · rintro ⟨c, hc⟩
    refine ⟨max c 1, lt_of_lt_of_le zero_lt_one (le_max_right c 1), hc.mono fun x hx ↦ ?_⟩
    have hx' : |φ x| ≤ c := by simpa using hx
    exact hx'.trans (le_max_left c 1)

/-- Every `O^+(1)` function is `O(1)`. -/
theorem IsBigOPlusOne.isBigOOne {l : Filter ℝ} {φ : ℝ → ℝ} (h : IsBigOPlusOne l φ) :
    IsBigOOne l φ := by
  rcases h with ⟨m, M, hm, hmM, hφ⟩
  refine ⟨M, lt_of_lt_of_le hm hmM, hφ.mono fun x hx ↦ ?_⟩
  rw [abs_of_pos (lt_of_lt_of_le hm hx.1)]
  exact hx.2

/-- Every `O^+(1)` function is eventually strictly positive. -/
theorem IsBigOPlusOne.eventually_pos {l : Filter ℝ} {φ : ℝ → ℝ} (h : IsBigOPlusOne l φ) :
    ∀ᶠ lam in l, 0 < φ lam := by
  rcases h with ⟨m, _, hm, _, hφ⟩
  exact hφ.mono fun _ hx ↦ lt_of_lt_of_le hm hx.1

/-- Congruence of `IsBigOOne` under eventual equality. -/
theorem IsBigOOne.congr {l : Filter ℝ} {φ ψ : ℝ → ℝ} (h : IsBigOOne l φ) (heq : φ =ᶠ[l] ψ) :
    IsBigOOne l ψ := by
  rcases h with ⟨M, hM, hφ⟩
  exact ⟨M, hM, hφ.mp (heq.mono fun _ hxy hx ↦ hxy ▸ hx)⟩

/-- Congruence of `IsBigOPlusOne` under eventual equality. -/
theorem IsBigOPlusOne.congr {l : Filter ℝ} {φ ψ : ℝ → ℝ} (h : IsBigOPlusOne l φ)
    (heq : φ =ᶠ[l] ψ) : IsBigOPlusOne l ψ := by
  rcases h with ⟨m, M, hm, hmM, hφ⟩
  exact ⟨m, M, hm, hmM, hφ.mp (heq.mono fun _ hxy hx ↦ hxy ▸ hx)⟩

/-- Any function converging to a finite limit along `l` satisfies `IsBigOOne l`. -/
theorem isBigOOne_of_tendsto {l : Filter ℝ} {φ : ℝ → ℝ} {c : ℝ} (h : Tendsto φ l (𝓝 c)) :
    IsBigOOne l φ := by
  have h1 : ∀ᶠ x in l, φ x ∈ Metric.ball c 1 := h (Metric.ball_mem_nhds c zero_lt_one)
  refine ⟨|c| + 1, by positivity, h1.mono fun x hx ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hx
  linarith [abs_sub_abs_le_abs_sub (φ x) c]

/-- Any function converging to a strictly positive limit `c > 0` along `l` satisfies
`IsBigOPlusOne l`. -/
theorem isBigOPlusOne_of_tendsto_pos {l : Filter ℝ} {φ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : Tendsto φ l (𝓝 c)) : IsBigOPlusOne l φ := by
  have h1 : ∀ᶠ x in l, φ x ∈ Metric.ball c (c / 2) :=
    h (Metric.ball_mem_nhds c (half_pos hc))
  refine ⟨c / 2, 3 * c / 2, half_pos hc, by linarith, h1.mono fun x hx ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
  exact ⟨by linarith, by linarith⟩

/-- Closure of `IsBigOOne` under addition. -/
theorem IsBigOOne.add {l : Filter ℝ} {φ ψ : ℝ → ℝ} (hφ : IsBigOOne l φ) (hψ : IsBigOOne l ψ) :
    IsBigOOne l (fun x ↦ φ x + ψ x) := by
  rcases hφ with ⟨M₁, hM₁, hb₁⟩
  rcases hψ with ⟨M₂, hM₂, hb₂⟩
  exact ⟨M₁ + M₂, add_pos hM₁ hM₂,
    (hb₁.and hb₂).mono fun x ⟨h1, h2⟩ ↦ (abs_add_le _ _).trans (add_le_add h1 h2)⟩

/-- Closure of `IsBigOOne` under negation. -/
theorem IsBigOOne.neg {l : Filter ℝ} {φ : ℝ → ℝ} (hφ : IsBigOOne l φ) :
    IsBigOOne l (fun x ↦ -φ x) := by
  rcases hφ with ⟨M, hM, hb⟩
  exact ⟨M, hM, hb.mono fun x hx ↦ by simpa using hx⟩

/-- Closure of `IsBigOOne` under multiplication. -/
theorem IsBigOOne.mul {l : Filter ℝ} {φ ψ : ℝ → ℝ} (hφ : IsBigOOne l φ) (hψ : IsBigOOne l ψ) :
    IsBigOOne l (fun x ↦ φ x * ψ x) := by
  rcases hφ with ⟨M₁, hM₁, hb₁⟩
  rcases hψ with ⟨M₂, hM₂, hb₂⟩
  refine ⟨M₁ * M₂, mul_pos hM₁ hM₂, (hb₁.and hb₂).mono fun x ⟨h1, h2⟩ ↦ ?_⟩
  rw [abs_mul]
  exact mul_le_mul h1 h2 (abs_nonneg _) hM₁.le

/-- Closure of `IsBigOPlusOne` under multiplication. -/
theorem IsBigOPlusOne.mul {l : Filter ℝ} {φ ψ : ℝ → ℝ} (hφ : IsBigOPlusOne l φ)
    (hψ : IsBigOPlusOne l ψ) : IsBigOPlusOne l (fun x ↦ φ x * ψ x) := by
  rcases hφ with ⟨m₁, M₁, hm₁, hmM₁, hb₁⟩
  rcases hψ with ⟨m₂, M₂, hm₂, hmM₂, hb₂⟩
  refine ⟨m₁ * m₂, M₁ * M₂, mul_pos hm₁ hm₂, mul_le_mul hmM₁ hmM₂ hm₂.le (hm₁.le.trans hmM₁),
    (hb₁.and hb₂).mono fun x ⟨h1, h2⟩ ↦
      ⟨mul_le_mul h1.1 h2.1 hm₂.le (hm₁.le.trans h1.1),
       mul_le_mul h1.2 h2.2 (hm₂.le.trans h2.1) (hm₁.le.trans hmM₁)⟩⟩

/-- Closure of `IsBigOPlusOne` under pointwise inversion. -/
theorem IsBigOPlusOne.inv {l : Filter ℝ} {φ : ℝ → ℝ} (hφ : IsBigOPlusOne l φ) :
    IsBigOPlusOne l (fun x ↦ (φ x)⁻¹) := by
  rcases hφ with ⟨m, M, hm, hmM, hb⟩
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  refine ⟨M⁻¹, m⁻¹, inv_pos.mpr hM, inv_anti₀ hm hmM, hb.mono fun x ⟨h1, h2⟩ ↦ ?_⟩
  exact ⟨inv_anti₀ (lt_of_lt_of_le hm h1) h2, inv_anti₀ hm h1⟩

/-! ### 2. Asymptotics of `a_i(λ)`, `φ_{a_i}(λ)`, `b_i(λ)`, and `M_i(λ)` -/

private lemma tendsto_abs_atTop_atTop_real : Tendsto (fun x : ℝ ↦ |x|) atTop atTop :=
  tendsto_atTop.mpr fun b ↦ (eventually_ge_atTop (max b 0)).mono fun x hx ↦ by
    rw [abs_of_nonneg (le_trans (le_max_right b 0) hx)]
    exact le_trans (le_max_left b 0) hx

private lemma tendsto_abs_atBot_atTop_real : Tendsto (fun x : ℝ ↦ |x|) atBot atTop :=
  tendsto_atTop.mpr fun b ↦ (eventually_le_atBot (-max b 0)).mono fun x hx ↦ by
    have hx0 : x ≤ 0 := by linarith [le_max_right b 0]
    rw [abs_of_nonpos hx0]
    linarith [le_max_left b 0]

private lemma tendsto_abs_inv_atTop_zero : Tendsto (fun x : ℝ ↦ |x|⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_abs_atTop_atTop_real

private lemma tendsto_abs_inv_atBot_zero : Tendsto (fun x : ℝ ↦ |x|⁻¹) atBot (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_abs_atBot_atTop_real

/-- Exact affine decomposition of `a_i(λ)`. -/
theorem zoneRealA_eq_linear_add_const {v : Fin 4 → ℝ} {i : Fin 4} (hvi : v i ≠ 0)
    (R P lam : ℝ) :
    zoneRealA v R P i lam =
      (v i - 1) / (2 * v i) * lam + (v i - P ^ 2) * R / (2 * v i) := by
  rw [zoneRealA_def, zoneAlphaReal_def]
  field_simp [hvi]

/-- `a_i(λ) = ((v_i - 1) / (2 v_i)) λ + O(1)` along any filter `l`. -/
theorem zoneRealA_sub_linear_isBigOOne {v : Fin 4 → ℝ} {i : Fin 4} (hvi : v i ≠ 0)
    (R P : ℝ) (l : Filter ℝ) :
    IsBigOOne l (fun lam ↦ zoneRealA v R P i lam - (v i - 1) / (2 * v i) * lam) := by
  refine (isBigOOne_of_tendsto (c := (v i - P ^ 2) * R / (2 * v i)) tendsto_const_nhds).congr ?_
  exact Eventually.of_forall fun lam ↦ by dsimp only; rw [zoneRealA_eq_linear_add_const hvi]; ring

/-- Exact affine decomposition of `φ_{a_i}(λ) = λ + R - a_i(λ)`. -/
theorem zonePhiA_eq_linear_add_const {v : Fin 4 → ℝ} {i : Fin 4} (hvi : v i ≠ 0)
    (R P lam : ℝ) :
    zonePhiA v R P i lam =
      (v i + 1) / (2 * v i) * lam + R * (v i + P ^ 2) / (2 * v i) := by
  rw [zonePhiA_def, zoneRealA_def, zoneAlphaReal_def]
  field_simp [hvi]
  ring

/-- `φ_{a_i}(λ) = ((v_i + 1) / (2 v_i)) λ + O^+(1)` along any filter `l` when `v_i > 0` and
`R > 0`. -/
theorem zonePhiA_sub_linear_isBigOPlusOne {v : Fin 4 → ℝ} {i : Fin 4} (hvi : 0 < v i)
    {R : ℝ} (hR : 0 < R) (P : ℝ) (l : Filter ℝ) :
    IsBigOPlusOne l (fun lam ↦ zonePhiA v R P i lam - (v i + 1) / (2 * v i) * lam) := by
  have hc : 0 < R * (v i + P ^ 2) / (2 * v i) := by positivity
  refine (isBigOPlusOne_of_tendsto_pos hc tendsto_const_nhds).congr ?_
  exact Eventually.of_forall fun lam ↦ by
    dsimp only; rw [zonePhiA_eq_linear_add_const hvi.ne']; ring

/-- Completed-square identity `α_i(λ)² + v_i β(λ) = v_i² (φ_{a_i}(λ)² - R² P² / v_i)`. -/
theorem zoneScaledDiscReal_eq_completed_sq {v : Fin 4 → ℝ} {i : Fin 4} (hvi : v i ≠ 0)
    (R P lam : ℝ) :
    zoneScaledDiscReal v R P i lam =
      v i ^ 2 * (zonePhiA v R P i lam ^ 2 - R ^ 2 * P ^ 2 / v i) := by
  have h4 := four_mul_zoneScaledDiscReal v R P i lam
  rw [zonePhiA_eq_linear_add_const hvi]
  have hsq : 4 * (v i ^ 2 *
      (((v i + 1) / (2 * v i) * lam + R * (v i + P ^ 2) / (2 * v i)) ^ 2 -
        R ^ 2 * P ^ 2 / v i)) =
      (v i + 1) ^ 2 * lam ^ 2 + 2 * lam * R * (v i + 1) * (v i + P ^ 2) +
        (v i - P ^ 2) ^ 2 * R ^ 2 := by
    field_simp [hvi]; ring
  linarith

/-- In Case 3 (`λ ∉ [λ_{i,1}, λ_{i,2}]`), `b_i(λ)² - φ_{a_i}(λ)² = -R² P² / v_i`. -/
theorem zoneRealB_sq_sub_zonePhiA_sq {v : Fin 4 → ℝ} {i : Fin 4} (hvi : 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P) {lam : ℝ}
    (hmem : lam ∉ Set.Icc (zoneDiscRoot1 v R P i) (zoneDiscRoot2 v R P i)) :
    zoneRealB v R P i lam ^ 2 - zonePhiA v R P i lam ^ 2 = -(R ^ 2 * P ^ 2 / v i) := by
  have hpos : 0 ≤ zoneScaledDiscReal v R P i lam := by
    by_contra hlt
    have hneg := not_le.mp hlt
    have hmem' : lam ∈ Set.Ioo (zoneDiscRoot1 v R P i) (zoneDiscRoot2 v R P i) := by
      have hfac := zoneScaledDiscReal_eq_mul_roots hvi.le R P lam
      have h12 := zoneDiscRoot1_lt_zoneDiscRoot2 hvi hR hP
      have hv1 : 0 < (v i + 1) ^ 2 := by positivity
      have hm : (lam - zoneDiscRoot1 v R P i) * (lam - zoneDiscRoot2 v R P i) < 0 := by nlinarith
      rcases mul_neg_iff.mp hm with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨by linarith, by linarith⟩
      · linarith
    exact hmem ⟨hmem'.1.le, hmem'.2.le⟩
  rw [zoneRealB_def, div_pow, Real.sq_sqrt hpos, zoneScaledDiscReal_eq_completed_sq hvi.ne']
  field_simp [hvi.ne']; ring

private lemma eventually_notMem_disc_Icc_atTop (v : Fin 4 → ℝ) {i : Fin 4} (hvi : 0 < v i)
    {R : ℝ} (hR : 0 < R) (P : ℝ) :
    ∀ᶠ lam in atTop, lam ∉ Set.Icc (zoneDiscRoot1 v R P i) (zoneDiscRoot2 v R P i) := by
  have hr2 := zoneDiscRoot2_nonpos hvi.le hR P
  exact (eventually_gt_atTop 0).mono fun lam hlam hmem ↦ by linarith [hmem.2]

private lemma eventually_notMem_disc_Icc_atBot (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) :
    ∀ᶠ lam in atBot, lam ∉ Set.Icc (zoneDiscRoot1 v R P i) (zoneDiscRoot2 v R P i) :=
  (eventually_lt_atBot (zoneDiscRoot1 v R P i)).mono fun _ hlam hmem ↦ by linarith [hmem.1]

private lemma tendsto_zoneScaledDiscReal_div_sq {l : Filter ℝ}
    (hinv : Tendsto (fun lam : ℝ ↦ lam⁻¹) l (𝓝 0)) (hne : ∀ᶠ lam : ℝ in l, lam ≠ 0)
    (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) :
    Tendsto (fun lam ↦ zoneScaledDiscReal v R P i lam / lam ^ 2) l
      (𝓝 ((v i + 1) ^ 2 / 4)) := by
  have hlim : Tendsto
      (fun lam : ℝ ↦ (v i + 1) ^ 2 / 4 + R * (v i + 1) * (v i + P ^ 2) / 2 * lam⁻¹ +
        (v i - P ^ 2) ^ 2 * R ^ 2 / 4 * (lam⁻¹ * lam⁻¹))
      l (𝓝 ((v i + 1) ^ 2 / 4 + R * (v i + 1) * (v i + P ^ 2) / 2 * 0 +
        (v i - P ^ 2) ^ 2 * R ^ 2 / 4 * (0 * 0))) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)).add
      (tendsto_const_nhds.mul (hinv.mul hinv))
  simp only [mul_zero, add_zero] at hlim
  refine hlim.congr' (hne.mono fun lam hlam ↦ ?_)
  dsimp only
  have h4 := four_mul_zoneScaledDiscReal v R P i lam
  have hdisc : zoneScaledDiscReal v R P i lam =
      ((v i + 1) ^ 2 * lam ^ 2 + 2 * lam * R * (v i + 1) * (v i + P ^ 2) +
        (v i - P ^ 2) ^ 2 * R ^ 2) / 4 := by linarith
  rw [hdisc]; field_simp [hlam]; ring

/-- `b_i(λ) / |λ| → (v_i + 1) / (2 v_i)` as `λ → +∞`. -/
theorem tendsto_zoneRealB_div_abs_atTop {v : Fin 4 → ℝ} {i : Fin 4} (hvi : 0 < v i)
    (R P : ℝ) :
    Tendsto (fun lam ↦ zoneRealB v R P i lam / |lam|) atTop (𝓝 ((v i + 1) / (2 * v i))) := by
  have hsq := (Real.continuous_sqrt.tendsto _).comp (tendsto_zoneScaledDiscReal_div_sq
    tendsto_inv_atTop_zero ((eventually_gt_atTop 0).mono fun _ h ↦ h.ne') v R P i)
  have hval : Real.sqrt ((v i + 1) ^ 2 / 4) / v i = (v i + 1) / (2 * v i) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by linarith),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  rw [← hval]
  refine (hsq.div_const (v i)).congr' ((eventually_gt_atTop 0).mono fun lam _ ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [zoneRealB_def, div_right_comm, Real.sqrt_div' _ (sq_nonneg lam), Real.sqrt_sq_eq_abs]

/-- `b_i(λ) / |λ| → (v_i + 1) / (2 v_i)` as `λ → -∞`. -/
theorem tendsto_zoneRealB_div_abs_atBot {v : Fin 4 → ℝ} {i : Fin 4} (hvi : 0 < v i)
    (R P : ℝ) :
    Tendsto (fun lam ↦ zoneRealB v R P i lam / |lam|) atBot (𝓝 ((v i + 1) / (2 * v i))) := by
  have hsq := (Real.continuous_sqrt.tendsto _).comp (tendsto_zoneScaledDiscReal_div_sq
    tendsto_inv_atBot_zero ((eventually_lt_atBot 0).mono fun _ h ↦ h.ne) v R P i)
  have hval : Real.sqrt ((v i + 1) ^ 2 / 4) / v i = (v i + 1) / (2 * v i) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by linarith),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  rw [← hval]
  refine (hsq.div_const (v i)).congr' ((eventually_lt_atBot 0).mono fun lam _ ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [zoneRealB_def, div_right_comm, Real.sqrt_div' _ (sq_nonneg lam), Real.sqrt_sq_eq_abs]

private lemma eventually_zonePhiA_nonpos_atBot {v : Fin 4 → ℝ} {i : Fin 4} (hvi : 0 < v i)
    (R P : ℝ) : ∀ᶠ lam in atBot, lam < 0 ∧ zonePhiA v R P i lam ≤ 0 := by
  let B := -(|R * (v i + P ^ 2)| / (v i + 1) + 1)
  refine (eventually_lt_atBot B).mono fun lam hlam ↦
    ⟨lt_trans hlam (neg_neg_of_pos (by positivity)), ?_⟩
  rw [zonePhiA_eq_linear_add_const hvi.ne']
  have hv1 : 0 < v i + 1 := by linarith
  have h1 : (v i + 1) * lam < (v i + 1) * B := mul_lt_mul_of_pos_left hlam hv1
  have h2 : (v i + 1) * B = -|R * (v i + P ^ 2)| - (v i + 1) := by
    dsimp [B]; field_simp [hv1.ne']; ring
  rw [show (v i + 1) / (2 * v i) * lam + R * (v i + P ^ 2) / (2 * v i) =
    ((v i + 1) * lam + R * (v i + P ^ 2)) / (2 * v i) by ring]
  exact div_nonpos_of_nonpos_of_nonneg
    (by linarith [le_abs_self (R * (v i + P ^ 2))]) (by positivity)

private lemma tendsto_abs_zonePhiA_div_abs_atTop {v : Fin 4 → ℝ} {i : Fin 4} (hvi : 0 < v i)
    {R : ℝ} (hR : 0 < R) (P : ℝ) :
    Tendsto (fun lam ↦ |zonePhiA v R P i lam| / |lam|) atTop (𝓝 ((v i + 1) / (2 * v i))) := by
  have hlim : Tendsto (fun lam : ℝ ↦ (v i + 1) / (2 * v i) +
      R * (v i + P ^ 2) / (2 * v i) * lam⁻¹) atTop
      (𝓝 ((v i + 1) / (2 * v i) + R * (v i + P ^ 2) / (2 * v i) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
  simp only [mul_zero, add_zero] at hlim
  refine hlim.congr' ((eventually_gt_atTop 0).mono fun lam hlam ↦ ?_)
  dsimp only
  have hφ : 0 < zonePhiA v R P i lam := by
    rw [zonePhiA_eq_linear_add_const hvi.ne']; positivity
  rw [abs_of_pos hφ, abs_of_pos hlam, zonePhiA_eq_linear_add_const hvi.ne']
  field_simp [hlam.ne']

private lemma tendsto_abs_zonePhiA_div_abs_atBot {v : Fin 4 → ℝ} {i : Fin 4} (hvi : 0 < v i)
    (R P : ℝ) :
    Tendsto (fun lam ↦ |zonePhiA v R P i lam| / |lam|) atBot (𝓝 ((v i + 1) / (2 * v i))) := by
  have hlim : Tendsto (fun lam : ℝ ↦ (v i + 1) / (2 * v i) +
      R * (v i + P ^ 2) / (2 * v i) * lam⁻¹) atBot
      (𝓝 ((v i + 1) / (2 * v i) + R * (v i + P ^ 2) / (2 * v i) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atBot_zero)
  simp only [mul_zero, add_zero] at hlim
  refine hlim.congr' ((eventually_zonePhiA_nonpos_atBot hvi R P).mono fun lam ⟨hlam, hφ⟩ ↦ ?_)
  dsimp only
  rw [abs_of_nonpos hφ, abs_of_neg hlam, zonePhiA_eq_linear_add_const hvi.ne']
  simp only [inv_eq_one_div]; field_simp [hlam.ne, hvi.ne']

private lemma tendsto_zoneRealB_sub_abs_zonePhiA {l : Filter ℝ} {v : Fin 4 → ℝ} {i : Fin 4}
    (hvi : 0 < v i) {R P : ℝ} (hR : 0 < R) (hP : 0 < P)
    (hdisc : ∀ᶠ lam in l, lam ∉ Set.Icc (zoneDiscRoot1 v R P i) (zoneDiscRoot2 v R P i))
    (hb : Tendsto (fun lam ↦ zoneRealB v R P i lam / |lam|) l (𝓝 ((v i + 1) / (2 * v i))))
    (hφ : Tendsto (fun lam ↦ |zonePhiA v R P i lam| / |lam|) l (𝓝 ((v i + 1) / (2 * v i))))
    (hinv : Tendsto (fun lam : ℝ ↦ |lam|⁻¹) l (𝓝 0)) :
    Tendsto (fun lam ↦ |lam| * (zoneRealB v R P i lam - |zonePhiA v R P i lam|)) l
      (𝓝 (-(P ^ 2 * R ^ 2 / (v i + 1)))) ∧
    Tendsto (fun lam ↦ zoneRealB v R P i lam - |zonePhiA v R P i lam|) l (𝓝 0) := by
  have hsum := hb.add hφ
  have hsum_val : (v i + 1) / (2 * v i) + (v i + 1) / (2 * v i) = (v i + 1) / v i := by ring
  rw [hsum_val] at hsum
  have hpos_sum : 0 < (v i + 1) / v i := by positivity
  have hpos_ev := (tendsto_order.mp hsum).1 0 hpos_sum
  have hrat := tendsto_const_nhds (x := -(R ^ 2 * P ^ 2 / v i)).div hsum hpos_sum.ne'
  have hrat_val : -(R ^ 2 * P ^ 2 / v i) / ((v i + 1) / v i) = -(P ^ 2 * R ^ 2 / (v i + 1)) := by
    field_simp [hvi.ne', (by linarith : v i + 1 ≠ 0)]
  rw [hrat_val] at hrat
  have h1 : Tendsto (fun lam ↦ |lam| * (zoneRealB v R P i lam - |zonePhiA v R P i lam|)) l
      (𝓝 (-(P ^ 2 * R ^ 2 / (v i + 1)))) := by
    refine hrat.congr' ((hdisc.and hpos_ev).mono fun lam ⟨hmem, hsp⟩ ↦ ?_)
    dsimp only [Pi.div_apply] at hsp ⊢
    have hlam0 : |lam| ≠ 0 := fun h0 ↦ by simp [h0] at hsp
    have hs0 : zoneRealB v R P i lam + |zonePhiA v R P i lam| ≠ 0 := fun h0 ↦ by
      rw [← add_div, h0, zero_div] at hsp; exact lt_irrefl 0 hsp
    have hdiff := zoneRealB_sq_sub_zonePhiA_sq hvi hR hP hmem
    have hprod : -(R ^ 2 * P ^ 2 / v i) =
        (zoneRealB v R P i lam - |zonePhiA v R P i lam|) *
          (zoneRealB v R P i lam + |zonePhiA v R P i lam|) := by
      calc -(R ^ 2 * P ^ 2 / v i)
          = zoneRealB v R P i lam ^ 2 - |zonePhiA v R P i lam| ^ 2 := by rw [sq_abs, hdiff]
        _ = (zoneRealB v R P i lam - |zonePhiA v R P i lam|) *
              (zoneRealB v R P i lam + |zonePhiA v R P i lam|) := by ring
    rw [← add_div, hprod, div_div_eq_mul_div, mul_right_comm, mul_div_cancel_right₀ _ hs0, mul_comm]
  have h2 : Tendsto (fun lam ↦ zoneRealB v R P i lam - |zonePhiA v R P i lam|) l (𝓝 0) := by
    have hm := h1.mul hinv
    rw [mul_zero] at hm
    refine hm.congr' (hpos_ev.mono fun lam hsp ↦ ?_)
    dsimp only at hsp ⊢
    have hlam0 : |lam| ≠ 0 := fun h0 ↦ by simp [h0] at hsp
    field_simp [hlam0]
  exact ⟨h1, h2⟩

/-- `b_i(λ) - ((v_i + 1) / (2 v_i)) |λ| → R (v_i + P²) / (2 v_i)` as `λ → +∞`. -/
theorem tendsto_zoneRealB_sub_linear_atTop {v : Fin 4 → ℝ} {i : Fin 4} (hvi : 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P) :
    Tendsto (fun lam ↦ zoneRealB v R P i lam - (v i + 1) / (2 * v i) * |lam|) atTop
      (𝓝 (R * (v i + P ^ 2) / (2 * v i))) := by
  have hd := (tendsto_zoneRealB_sub_abs_zonePhiA hvi hR hP
    (eventually_notMem_disc_Icc_atTop v hvi hR P)
    (tendsto_zoneRealB_div_abs_atTop hvi R P)
    (tendsto_abs_zonePhiA_div_abs_atTop hvi hR P) tendsto_abs_inv_atTop_zero).2
  have hadd := hd.add (tendsto_const_nhds (x := R * (v i + P ^ 2) / (2 * v i)))
  rw [zero_add] at hadd
  refine hadd.congr' ((eventually_gt_atTop 0).mono fun lam hlam ↦ ?_)
  dsimp only
  have hφ : 0 < zonePhiA v R P i lam := by
    rw [zonePhiA_eq_linear_add_const hvi.ne']; positivity
  rw [abs_of_pos hφ, abs_of_pos hlam, zonePhiA_eq_linear_add_const hvi.ne']; ring

/-- `b_i(λ) - ((v_i + 1) / (2 v_i)) |λ| → -R (v_i + P²) / (2 v_i)` as `λ → -∞`. -/
theorem tendsto_zoneRealB_sub_linear_atBot {v : Fin 4 → ℝ} {i : Fin 4} (hvi : 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P) :
    Tendsto (fun lam ↦ zoneRealB v R P i lam - (v i + 1) / (2 * v i) * |lam|) atBot
      (𝓝 (-R * (v i + P ^ 2) / (2 * v i))) := by
  have hd := (tendsto_zoneRealB_sub_abs_zonePhiA hvi hR hP
    (eventually_notMem_disc_Icc_atBot v R P i)
    (tendsto_zoneRealB_div_abs_atBot hvi R P)
    (tendsto_abs_zonePhiA_div_abs_atBot hvi R P) tendsto_abs_inv_atBot_zero).2
  have hadd := hd.add (tendsto_const_nhds (x := -R * (v i + P ^ 2) / (2 * v i)))
  rw [zero_add] at hadd
  refine hadd.congr' ((eventually_zonePhiA_nonpos_atBot hvi R P).mono fun lam ⟨hlam0, hφ⟩ ↦ ?_)
  dsimp only
  rw [abs_of_nonpos hφ, abs_of_neg hlam0, zonePhiA_eq_linear_add_const hvi.ne']; ring

/-- Second-order asymptotic expansion
`b_i(λ) = ((v_i + 1)/(2 v_i)) |λ| + R(v_i + P²)/(2 v_i) - P² R²/(v_i + 1) |λ|⁻¹ + O(|λ|⁻²)`
as `λ → +∞`. -/
theorem zoneRealB_expansion_isBigOOne_atTop {v : Fin 4 → ℝ} {i : Fin 4} (hvi : 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P) :
    IsBigOOne atTop fun lam ↦
      lam ^ 2 * (zoneRealB v R P i lam -
        ((v i + 1) / (2 * v i) * |lam| + R * (v i + P ^ 2) / (2 * v i) -
          P ^ 2 * R ^ 2 / (v i + 1) * |lam|⁻¹)) := by
  have hd := (tendsto_zoneRealB_sub_abs_zonePhiA hvi hR hP
    (eventually_notMem_disc_Icc_atTop v hvi hR P)
    (tendsto_zoneRealB_div_abs_atTop hvi R P)
    (tendsto_abs_zonePhiA_div_abs_atTop hvi hR P) tendsto_abs_inv_atTop_zero).2
  have hsum := (tendsto_zoneRealB_div_abs_atTop hvi R P).add
    (tendsto_abs_zonePhiA_div_abs_atTop hvi hR P)
  have hsum_val : (v i + 1) / (2 * v i) + (v i + 1) / (2 * v i) = (v i + 1) / v i := by ring
  rw [hsum_val] at hsum
  have hpos_sum : 0 < (v i + 1) / v i := by positivity
  have hpos_ev := (tendsto_order.mp hsum).1 0 hpos_sum
  have hnum := (hd.add (tendsto_const_nhds (x := R * (v i + P ^ 2) / v i))).const_mul
    (P ^ 2 * R ^ 2 / (v i + 1))
  have hlim := hnum.div hsum hpos_sum.ne'
  refine (isBigOOne_of_tendsto hlim).congr
    (((eventually_gt_atTop 0).and ((eventually_notMem_disc_Icc_atTop v hvi hR P).and hpos_ev)
      ).mono fun lam ⟨hlam, hmem, hsp⟩ ↦ ?_)
  dsimp only [Pi.div_apply] at hsp ⊢
  have hφ : 0 < zonePhiA v R P i lam := by
    rw [zonePhiA_eq_linear_add_const hvi.ne']; positivity
  have hs0 : zoneRealB v R P i lam + |zonePhiA v R P i lam| ≠ 0 := fun h0 ↦ by
    rw [← add_div, h0, zero_div] at hsp; exact lt_irrefl 0 hsp
  have hv1 : v i + 1 ≠ 0 := by linarith
  have hdiff := zoneRealB_sq_sub_zonePhiA_sq hvi hR hP hmem
  rw [abs_of_pos hφ] at hs0
  rw [abs_of_pos hφ, abs_of_pos hlam]
  have hbmφ : zoneRealB v R P i lam - zonePhiA v R P i lam =
      -(R ^ 2 * P ^ 2 / v i) / (zoneRealB v R P i lam + zonePhiA v R P i lam) :=
    eq_div_of_mul_eq hs0 (by linear_combination hdiff)
  have hnum_eq : zoneRealB v R P i lam - zonePhiA v R P i lam + R * (v i + P ^ 2) / v i =
      (zoneRealB v R P i lam + zonePhiA v R P i lam) - (v i + 1) / v i * lam := by
    rw [zonePhiA_eq_linear_add_const hvi.ne']; field_simp [hvi.ne']; ring
  have hrhs : zoneRealB v R P i lam -
      ((v i + 1) / (2 * v i) * lam + R * (v i + P ^ 2) / (2 * v i) -
        P ^ 2 * R ^ 2 / (v i + 1) * lam⁻¹) =
      -(R ^ 2 * P ^ 2 / v i) / (zoneRealB v R P i lam + zonePhiA v R P i lam) +
        P ^ 2 * R ^ 2 / (v i + 1) * lam⁻¹ := by
    rw [← zonePhiA_eq_linear_add_const hvi.ne']; linear_combination hbmφ
  rw [hnum_eq, hrhs, ← add_div, inv_eq_one_div]
  field_simp [hlam.ne', hs0, hv1, hvi.ne']; ring

/-- Second-order asymptotic expansion
`b_i(λ) = ((v_i + 1)/(2 v_i)) |λ| - R(v_i + P²)/(2 v_i) - P² R²/(v_i + 1) |λ|⁻¹ + O(|λ|⁻²)`
as `λ → -∞`. -/
theorem zoneRealB_expansion_isBigOOne_atBot {v : Fin 4 → ℝ} {i : Fin 4} (hvi : 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P) :
    IsBigOOne atBot fun lam ↦
      lam ^ 2 * (zoneRealB v R P i lam -
        ((v i + 1) / (2 * v i) * |lam| - R * (v i + P ^ 2) / (2 * v i) -
          P ^ 2 * R ^ 2 / (v i + 1) * |lam|⁻¹)) := by
  have hd := (tendsto_zoneRealB_sub_abs_zonePhiA hvi hR hP
    (eventually_notMem_disc_Icc_atBot v R P i)
    (tendsto_zoneRealB_div_abs_atBot hvi R P)
    (tendsto_abs_zonePhiA_div_abs_atBot hvi R P) tendsto_abs_inv_atBot_zero).2
  have hsum := (tendsto_zoneRealB_div_abs_atBot hvi R P).add
    (tendsto_abs_zonePhiA_div_abs_atBot hvi R P)
  have hsum_val : (v i + 1) / (2 * v i) + (v i + 1) / (2 * v i) = (v i + 1) / v i := by ring
  rw [hsum_val] at hsum
  have hpos_sum : 0 < (v i + 1) / v i := by positivity
  have hpos_ev := (tendsto_order.mp hsum).1 0 hpos_sum
  have hnum := (hd.add (tendsto_const_nhds (x := -(R * (v i + P ^ 2) / v i)))).const_mul
    (P ^ 2 * R ^ 2 / (v i + 1))
  have hlim := hnum.div hsum hpos_sum.ne'
  refine (isBigOOne_of_tendsto hlim).congr
    (((eventually_zonePhiA_nonpos_atBot hvi R P).and
      ((eventually_notMem_disc_Icc_atBot v R P i).and hpos_ev)).mono
      fun lam ⟨⟨hlam0, hφ⟩, hmem, hsp⟩ ↦ ?_)
  dsimp only [Pi.div_apply] at hsp ⊢
  have hv1_pos : 0 < v i + 1 := by linarith
  have hs0 : zoneRealB v R P i lam + |zonePhiA v R P i lam| ≠ 0 := fun h0 ↦ by
    rw [← add_div, h0, zero_div] at hsp; exact lt_irrefl 0 hsp
  have hdiff := zoneRealB_sq_sub_zonePhiA_sq hvi hR hP hmem
  rw [abs_of_nonpos hφ] at hs0
  rw [abs_of_nonpos hφ, abs_of_neg hlam0]
  have hs0' : zoneRealB v R P i lam - zonePhiA v R P i lam ≠ 0 := by rwa [sub_eq_add_neg]
  have hbpφ : zoneRealB v R P i lam + zonePhiA v R P i lam =
      -(R ^ 2 * P ^ 2 / v i) / (zoneRealB v R P i lam - zonePhiA v R P i lam) :=
    eq_div_of_mul_eq hs0' (by linear_combination hdiff)
  have hnum_eq : zoneRealB v R P i lam - -zonePhiA v R P i lam + -(R * (v i + P ^ 2) / v i) =
      (zoneRealB v R P i lam - zonePhiA v R P i lam) + (v i + 1) / v i * lam := by
    rw [zonePhiA_eq_linear_add_const hvi.ne']; field_simp [hvi.ne']; ring
  have hneg_φ : (v i + 1) / (2 * v i) * -lam - R * (v i + P ^ 2) / (2 * v i) =
      -zonePhiA v R P i lam := by rw [zonePhiA_eq_linear_add_const hvi.ne']; ring
  have hrhs : zoneRealB v R P i lam -
      ((v i + 1) / (2 * v i) * -lam - R * (v i + P ^ 2) / (2 * v i) -
        P ^ 2 * R ^ 2 / (v i + 1) * (-lam)⁻¹) =
      -(R ^ 2 * P ^ 2 / v i) / (zoneRealB v R P i lam - zonePhiA v R P i lam) +
        P ^ 2 * R ^ 2 / (v i + 1) * (-lam)⁻¹ := by
    rw [hneg_φ]; linear_combination hbpφ
  rw [hnum_eq, hrhs, ← add_div, ← sub_eq_add_neg, inv_eq_one_div]
  field_simp [hlam0.ne, hs0', hv1_pos.ne', hvi.ne']; ring

private lemma exp_zoneRealA_div_zoneRealB_isBigOPlusOne_aux {l : Filter ℝ} {v : Fin 4 → ℝ}
    {i : Fin 4} (hvi : 0 < v i) (R P : ℝ)
    (hb : Tendsto (fun lam ↦ zoneRealB v R P i lam / |lam|) l (𝓝 ((v i + 1) / (2 * v i))))
    (hne : ∀ᶠ lam : ℝ in l, lam ≠ 0) :
    IsBigOPlusOne l fun lam ↦
      (Real.exp (zoneRealA v R P i lam) / zoneRealB v R P i lam) /
        (Real.exp ((v i - 1) / (2 * v i) * lam) * |lam|⁻¹) := by
  have hb_pos : 0 < (v i + 1) / (2 * v i) := by positivity
  have hlim := tendsto_const_nhds (x := Real.exp ((v i - P ^ 2) * R / (2 * v i))).div hb hb_pos.ne'
  refine (isBigOPlusOne_of_tendsto_pos (div_pos (Real.exp_pos _) hb_pos) hlim).congr
    ((hne.and ((tendsto_order.mp hb).1 0 hb_pos)).mono fun lam ⟨hlam, hbp⟩ ↦ ?_)
  dsimp only [Pi.div_apply] at hbp ⊢
  have hb0 : zoneRealB v R P i lam ≠ 0 := fun h0 ↦ by simp [h0] at hbp
  rw [zoneRealA_eq_linear_add_const hvi.ne', Real.exp_add]
  field_simp [hb0, (Real.exp_pos _).ne', abs_ne_zero.mpr hlam]

/-- `e^{a_i(λ)} / b_i(λ) = O^+(1) exp(((v_i - 1) / (2 v_i)) λ) |λ|⁻¹` as `λ → +∞`. -/
theorem exp_zoneRealA_div_zoneRealB_isBigOPlusOne_atTop {v : Fin 4 → ℝ} {i : Fin 4}
    (hvi : 0 < v i) (R P : ℝ) :
    IsBigOPlusOne atTop fun lam ↦
      (Real.exp (zoneRealA v R P i lam) / zoneRealB v R P i lam) /
        (Real.exp ((v i - 1) / (2 * v i) * lam) * |lam|⁻¹) :=
  exp_zoneRealA_div_zoneRealB_isBigOPlusOne_aux hvi R P
    (tendsto_zoneRealB_div_abs_atTop hvi R P) ((eventually_gt_atTop 0).mono fun _ h ↦ h.ne')

/-- `e^{a_i(λ)} / b_i(λ) = O^+(1) exp(((v_i - 1) / (2 v_i)) λ) |λ|⁻¹` as `λ → -∞`. -/
theorem exp_zoneRealA_div_zoneRealB_isBigOPlusOne_atBot {v : Fin 4 → ℝ} {i : Fin 4}
    (hvi : 0 < v i) (R P : ℝ) :
    IsBigOPlusOne atBot fun lam ↦
      (Real.exp (zoneRealA v R P i lam) / zoneRealB v R P i lam) /
        (Real.exp ((v i - 1) / (2 * v i) * lam) * |lam|⁻¹) :=
  exp_zoneRealA_div_zoneRealB_isBigOPlusOne_aux hvi R P
    (tendsto_zoneRealB_div_abs_atBot hvi R P) ((eventually_lt_atBot 0).mono fun _ h ↦ h.ne)

private lemma tendsto_neg_mul_atTop_atBot {c : ℝ} (hc : 0 < c)
    {l : Filter ℝ} {g : ℝ → ℝ} (hg : Tendsto g l atTop) :
    Tendsto (fun x ↦ -c * g x) l atBot :=
  tendsto_atBot.mpr fun B ↦ (tendsto_atTop.mp hg (-B / c)).mono fun x hx ↦ by
    have hmul := mul_le_mul_of_nonneg_left hx hc.le
    have hB : c * (-B / c) = -B := by field_simp [hc.ne']
    linarith

private lemma tendsto_sinh_cosh_zoneRealB_div_exp {l : Filter ℝ} {v : Fin 4 → ℝ} {i : Fin 4}
    (hvi : 0 < v i) {R P c : ℝ}
    (hdiff : Tendsto (fun lam ↦ zoneRealB v R P i lam - (v i + 1) / (2 * v i) * |lam|) l (𝓝 c))
    (habs : Tendsto (fun lam : ℝ ↦ |lam|) l atTop) :
    Tendsto (fun lam ↦ Real.sinh (zoneRealB v R P i lam) /
        Real.exp ((v i + 1) / (2 * v i) * |lam|)) l (𝓝 (Real.exp c / 2)) ∧
    Tendsto (fun lam ↦ Real.cosh (zoneRealB v R P i lam) /
        Real.exp ((v i + 1) / (2 * v i) * |lam|)) l (𝓝 (Real.exp c / 2)) := by
  have he1 : Tendsto (fun lam ↦ Real.exp
      (zoneRealB v R P i lam - (v i + 1) / (2 * v i) * |lam|)) l (𝓝 (Real.exp c)) :=
    (Real.continuous_exp.tendsto c).comp hdiff
  have hneg_lin : Tendsto (fun lam ↦ -((v i + 1) / v i) * |lam|) l atBot :=
    tendsto_neg_mul_atTop_atBot (by positivity) habs
  have hsum_atBot : Tendsto (fun lam ↦ -zoneRealB v R P i lam -
      (v i + 1) / (2 * v i) * |lam|) l atBot := by
    refine tendsto_atBot.mpr fun B ↦ ?_
    have hb1 := hdiff.eventually (Metric.ball_mem_nhds c zero_lt_one)
    have hb2 := tendsto_atBot.mp hneg_lin (B + c - 1)
    refine (hb1.and hb2).mono fun lam ⟨h1, h2⟩ ↦ ?_
    rw [Real.dist_eq, abs_lt] at h1
    have hlin : -zoneRealB v R P i lam - (v i + 1) / (2 * v i) * |lam| =
        -((v i + 1) / v i) * |lam| -
          (zoneRealB v R P i lam - (v i + 1) / (2 * v i) * |lam|) := by
      field_simp [hvi.ne']; ring
    linarith
  have he2 : Tendsto (fun lam ↦ Real.exp (-zoneRealB v R P i lam -
      (v i + 1) / (2 * v i) * |lam|)) l (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hsum_atBot
  constructor
  · have hs := (he1.sub he2).div_const 2
    rw [sub_zero] at hs
    refine hs.congr' (Eventually.of_forall fun lam ↦ ?_)
    dsimp only
    rw [Real.sinh_eq, Real.exp_sub, Real.exp_sub, Real.exp_neg]
    field_simp [(Real.exp_pos _).ne']
  · have hc' := (he1.add he2).div_const 2
    rw [add_zero] at hc'
    refine hc'.congr' (Eventually.of_forall fun lam ↦ ?_)
    dsimp only
    rw [Real.cosh_eq, Real.exp_sub, Real.exp_sub, Real.exp_neg]
    field_simp [(Real.exp_pos _).ne']

/-- `sinh(b_i(λ)) / exp(((v_i + 1) / (2 v_i)) |λ|) = O^+(1)` as `λ → +∞` and as `λ → -∞`. -/
theorem sinh_zoneRealB_div_exp_isBigOPlusOne {v : Fin 4 → ℝ} {i : Fin 4} (hvi : 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P) :
    IsBigOPlusOne atTop (fun lam ↦
      Real.sinh (zoneRealB v R P i lam) / Real.exp ((v i + 1) / (2 * v i) * |lam|)) ∧
    IsBigOPlusOne atBot (fun lam ↦
      Real.sinh (zoneRealB v R P i lam) / Real.exp ((v i + 1) / (2 * v i) * |lam|)) :=
  ⟨isBigOPlusOne_of_tendsto_pos (by positivity)
      (tendsto_sinh_cosh_zoneRealB_div_exp hvi
        (tendsto_zoneRealB_sub_linear_atTop hvi hR hP) tendsto_abs_atTop_atTop_real).1,
   isBigOPlusOne_of_tendsto_pos (by positivity)
      (tendsto_sinh_cosh_zoneRealB_div_exp hvi
        (tendsto_zoneRealB_sub_linear_atBot hvi hR hP) tendsto_abs_atBot_atTop_real).1⟩

/-- `cosh(b_i(λ)) / exp(((v_i + 1) / (2 v_i)) |λ|) = O^+(1)` as `λ → +∞` and as `λ → -∞`. -/
theorem cosh_zoneRealB_div_exp_isBigOPlusOne {v : Fin 4 → ℝ} {i : Fin 4} (hvi : 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P) :
    IsBigOPlusOne atTop (fun lam ↦
      Real.cosh (zoneRealB v R P i lam) / Real.exp ((v i + 1) / (2 * v i) * |lam|)) ∧
    IsBigOPlusOne atBot (fun lam ↦
      Real.cosh (zoneRealB v R P i lam) / Real.exp ((v i + 1) / (2 * v i) * |lam|)) :=
  ⟨isBigOPlusOne_of_tendsto_pos (by positivity)
      (tendsto_sinh_cosh_zoneRealB_div_exp hvi
        (tendsto_zoneRealB_sub_linear_atTop hvi hR hP) tendsto_abs_atTop_atTop_real).2,
   isBigOPlusOne_of_tendsto_pos (by positivity)
      (tendsto_sinh_cosh_zoneRealB_div_exp hvi
        (tendsto_zoneRealB_sub_linear_atBot hvi hR hP) tendsto_abs_atBot_atTop_real).2⟩

/-- Scaled entrywise limit of `M_i(λ)` as `λ → -∞`:
`exp(-|λ| / v_i) • M_i(λ) → diag(exp(-R P² / v_i), 0)`. -/
theorem tendsto_exp_smul_fundamentalMatrixReal_atBot {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P) (i : Fin 4) (r c : Fin 2) :
    Tendsto (fun lam ↦ Real.exp (-|lam| / v i) * fundamentalMatrixReal v R P i lam r c) atBot
      (𝓝 (Matrix.of ![![Real.exp (-R * P ^ 2 / v i), (0 : ℝ)], ![0, 0] ] r c)) := by
  have hvi := hv i
  have hb_sub := tendsto_zoneRealB_sub_linear_atBot hvi hR hP
  have hexp_plus : Tendsto (fun lam ↦
      Real.exp (zoneRealA v R P i lam + zoneRealB v R P i lam - |lam| / v i)) atBot
      (𝓝 (Real.exp (-R * P ^ 2 / v i))) := by
    have harg : Tendsto (fun lam ↦
        (v i - P ^ 2) * R / (2 * v i) +
          (zoneRealB v R P i lam - (v i + 1) / (2 * v i) * |lam|)) atBot
        (𝓝 ((v i - P ^ 2) * R / (2 * v i) + (-R * (v i + P ^ 2) / (2 * v i)))) :=
      tendsto_const_nhds.add hb_sub
    have hval : (v i - P ^ 2) * R / (2 * v i) + (-R * (v i + P ^ 2) / (2 * v i)) =
        -R * P ^ 2 / v i := by field_simp [hvi.ne']; ring
    rw [hval] at harg
    refine ((Real.continuous_exp.tendsto _).comp harg).congr'
      ((eventually_lt_atBot 0).mono fun lam hlam ↦ ?_)
    dsimp only [Function.comp_apply]
    congr 1
    rw [zoneRealA_eq_linear_add_const hvi.ne', abs_of_neg hlam]
    field_simp [hvi.ne']; ring
  have hexp_minus : Tendsto (fun lam ↦
      Real.exp (zoneRealA v R P i lam - zoneRealB v R P i lam - |lam| / v i)) atBot (𝓝 0) := by
    have hbot : Tendsto (fun lam ↦
        zoneRealA v R P i lam - zoneRealB v R P i lam - |lam| / v i) atBot atBot := by
      have hn := tendsto_neg_mul_atTop_atBot (c := (v i + 1) / v i) (by positivity)
        tendsto_abs_atBot_atTop_real
      refine tendsto_atBot.mpr fun B ↦ ?_
      let c₀ := (v i - P ^ 2) * R / (2 * v i) - (-R * (v i + P ^ 2) / (2 * v i))
      have hb1 := hb_sub.eventually
        (Metric.ball_mem_nhds (-R * (v i + P ^ 2) / (2 * v i)) zero_lt_one)
      have hb2 := tendsto_atBot.mp hn (B - c₀ - 1)
      refine ((eventually_lt_atBot 0).and (hb1.and hb2)).mono fun lam ⟨hlam, h1, h2⟩ ↦ ?_
      rw [Real.dist_eq, abs_lt] at h1
      have heq : zoneRealA v R P i lam - zoneRealB v R P i lam - |lam| / v i =
          -((v i + 1) / v i) * |lam| + (v i - P ^ 2) * R / (2 * v i) -
            (zoneRealB v R P i lam - (v i + 1) / (2 * v i) * |lam|) := by
        rw [zoneRealA_eq_linear_add_const hvi.ne', abs_of_neg hlam]
        field_simp [hvi.ne']; ring
      rw [heq]; dsimp [c₀] at h2; linarith
    exact Real.tendsto_exp_atBot.comp hbot
  have hb_div := tendsto_zoneRealB_div_abs_atBot hvi R P
  have hb_pos : 0 < (v i + 1) / (2 * v i) := by positivity
  have hφ_div : Tendsto (fun lam ↦ zonePhiA v R P i lam / |lam|) atBot
      (𝓝 (-((v i + 1) / (2 * v i)))) := by
    have hl : Tendsto (fun lam : ℝ ↦ -((v i + 1) / (2 * v i)) -
        R * (v i + P ^ 2) / (2 * v i) * lam⁻¹) atBot
        (𝓝 (-((v i + 1) / (2 * v i)) - R * (v i + P ^ 2) / (2 * v i) * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_atBot_zero)
    simp only [mul_zero, sub_zero] at hl
    refine hl.congr' ((eventually_lt_atBot 0).mono fun lam hlam ↦ ?_)
    dsimp only
    rw [abs_of_neg hlam, zonePhiA_eq_linear_add_const hvi.ne']; field_simp [hlam.ne]; ring
  have hcoef_minus : Tendsto (fun lam ↦
      (zoneRealB v R P i lam - zonePhiA v R P i lam) / (2 * zoneRealB v R P i lam)) atBot
      (𝓝 1) := by
    have hq := (hb_div.sub hφ_div).div (hb_div.const_mul 2) (by positivity)
    have hqv : ((v i + 1) / (2 * v i) - -((v i + 1) / (2 * v i))) /
        (2 * ((v i + 1) / (2 * v i))) = 1 := by field_simp [hb_pos.ne']; ring
    rw [hqv] at hq
    refine hq.congr' (((eventually_lt_atBot 0).and ((tendsto_order.mp hb_div).1 0 hb_pos)).mono
      fun lam ⟨hlam, hbp⟩ ↦ ?_)
    dsimp only [Pi.div_apply] at hbp ⊢
    have hb0 : zoneRealB v R P i lam ≠ 0 := fun h0 ↦ by simp [h0] at hbp
    have ha0 : |lam| ≠ 0 := abs_ne_zero.mpr hlam.ne
    field_simp [hb0, ha0]
  have hcoef_plus : Tendsto (fun lam ↦
      (zoneRealB v R P i lam + zonePhiA v R P i lam) / (2 * zoneRealB v R P i lam)) atBot
      (𝓝 0) := by
    have hq := (tendsto_const_nhds (x := (1 : ℝ))).sub hcoef_minus
    rw [sub_self] at hq
    refine hq.congr' (((tendsto_order.mp hb_div).1 0 hb_pos).mono fun lam hbp ↦ ?_)
    dsimp only at hbp ⊢
    have hb0 : zoneRealB v R P i lam ≠ 0 := fun h0 ↦ by simp [h0] at hbp
    field_simp [hb0]; ring
  have hinv_b : Tendsto (fun lam ↦ (zoneRealB v R P i lam)⁻¹) atBot (𝓝 0) := by
    have hq := (tendsto_abs_inv_atBot_zero).div hb_div hb_pos.ne'
    rw [zero_div] at hq
    refine hq.congr' (((eventually_lt_atBot 0).and ((tendsto_order.mp hb_div).1 0 hb_pos)).mono
      fun lam ⟨hlam, hbp⟩ ↦ ?_)
    dsimp only [Pi.div_apply] at hbp ⊢
    have hb0 : zoneRealB v R P i lam ≠ 0 := fun h0 ↦ by simp [h0] at hbp
    have ha0 : |lam| ≠ 0 := abs_ne_zero.mpr hlam.ne
    field_simp [hb0, ha0]
  have hboth_ev := (eventually_notMem_disc_Icc_atBot v R P i).and
    ((tendsto_order.mp hb_div).1 0 hb_pos)
  have he1 (lam : ℝ) : zoneRealA v R P i lam + zoneRealB v R P i lam - |lam| / v i =
      (-|lam| / v i) + zoneRealA v R P i lam + zoneRealB v R P i lam := by ring
  have he2 (lam : ℝ) : zoneRealA v R P i lam - zoneRealB v R P i lam - |lam| / v i =
      (-|lam| / v i) + zoneRealA v R P i lam + -zoneRealB v R P i lam := by ring
  fin_cases r <;> fin_cases c
  · have hl := (hcoef_minus.mul hexp_plus).add (hcoef_plus.mul hexp_minus)
    simp only [one_mul, zero_mul, add_zero, Matrix.of_apply] at hl ⊢; dsimp at hl ⊢
    refine hl.congr' (hboth_ev.mono fun lam ⟨hmem, hbp⟩ ↦ ?_)
    dsimp only at hbp ⊢
    have hb0 : zoneRealB v R P i lam ≠ 0 := fun h0 ↦ by simp [h0] at hbp
    rw [fundamentalMatrixReal_eq_case3 hv hR hP i hmem]
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Real.sinh_eq, Real.cosh_eq]; dsimp
    rw [he1, he2, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
    field_simp [hb0]; ring
  · have hl := ((hinv_b.const_mul (R * P / (2 * v i))).mul (hexp_plus.sub hexp_minus))
    simp only [mul_zero, zero_mul, Matrix.of_apply] at hl ⊢; dsimp at hl ⊢
    refine hl.congr' (hboth_ev.mono fun lam ⟨hmem, hbp⟩ ↦ ?_)
    dsimp only at hbp ⊢
    have hb0 : zoneRealB v R P i lam ≠ 0 := fun h0 ↦ by simp [h0] at hbp
    rw [fundamentalMatrixReal_eq_case3 hv hR hP i hmem]
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Real.sinh_eq]; dsimp
    rw [he1, he2, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
    field_simp [hb0, hvi.ne']
  · have hl := ((hinv_b.const_mul (-R * P / 2)).mul (hexp_plus.sub hexp_minus))
    simp only [mul_zero, zero_mul, Matrix.of_apply] at hl ⊢; dsimp at hl ⊢
    refine hl.congr' (hboth_ev.mono fun lam ⟨hmem, hbp⟩ ↦ ?_)
    dsimp only at hbp ⊢
    have hb0 : zoneRealB v R P i lam ≠ 0 := fun h0 ↦ by simp [h0] at hbp
    rw [fundamentalMatrixReal_eq_case3 hv hR hP i hmem]
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Real.sinh_eq]; dsimp
    rw [he1, he2, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
    field_simp [hb0]
  · have hl := (hcoef_plus.mul hexp_plus).add (hcoef_minus.mul hexp_minus)
    simp only [zero_mul, mul_zero, add_zero, Matrix.of_apply] at hl ⊢; dsimp at hl ⊢
    refine hl.congr' (hboth_ev.mono fun lam ⟨hmem, hbp⟩ ↦ ?_)
    dsimp only at hbp ⊢
    have hb0 : zoneRealB v R P i lam ≠ 0 := fun h0 ↦ by simp [h0] at hbp
    rw [fundamentalMatrixReal_eq_case3 hv hR hP i hmem]
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Real.sinh_eq, Real.cosh_eq]; dsimp
    rw [he1, he2, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
    field_simp [hb0]; ring

/-- Scaled entrywise limit of `M_i(λ)` as `λ → +∞`:
`exp(-λ) • M_i(λ) → diag(0, exp(R))`. -/
theorem tendsto_exp_smul_fundamentalMatrixReal_atTop {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P) (i : Fin 4) (r c : Fin 2) :
    Tendsto (fun lam ↦ Real.exp (-lam) * fundamentalMatrixReal v R P i lam r c) atTop
      (𝓝 (Matrix.of ![![(0 : ℝ), 0], ![0, Real.exp R] ] r c)) := by
  have hvi := hv i
  have hb_sub := tendsto_zoneRealB_sub_linear_atTop hvi hR hP
  have hexp_plus : Tendsto (fun lam ↦
      Real.exp (zoneRealA v R P i lam + zoneRealB v R P i lam - lam)) atTop
      (𝓝 (Real.exp R)) := by
    have harg : Tendsto (fun lam ↦
        (v i - P ^ 2) * R / (2 * v i) +
          (zoneRealB v R P i lam - (v i + 1) / (2 * v i) * |lam|)) atTop
        (𝓝 ((v i - P ^ 2) * R / (2 * v i) + R * (v i + P ^ 2) / (2 * v i))) :=
      tendsto_const_nhds.add hb_sub
    have hval : (v i - P ^ 2) * R / (2 * v i) + R * (v i + P ^ 2) / (2 * v i) = R := by
      field_simp [hvi.ne']; ring
    rw [hval] at harg
    refine ((Real.continuous_exp.tendsto _).comp harg).congr'
      ((eventually_gt_atTop 0).mono fun lam hlam ↦ ?_)
    dsimp only [Function.comp_apply]
    congr 1
    rw [zoneRealA_eq_linear_add_const hvi.ne', abs_of_pos hlam]
    field_simp [hvi.ne']; ring
  have hexp_minus : Tendsto (fun lam ↦
      Real.exp (zoneRealA v R P i lam - zoneRealB v R P i lam - lam)) atTop (𝓝 0) := by
    have hbot : Tendsto (fun lam ↦
        zoneRealA v R P i lam - zoneRealB v R P i lam - lam) atTop atBot := by
      have hn := tendsto_neg_mul_atTop_atBot (c := (v i + 1) / v i) (by positivity)
        tendsto_abs_atTop_atTop_real
      refine tendsto_atBot.mpr fun B ↦ ?_
      let c₀ := (v i - P ^ 2) * R / (2 * v i) - R * (v i + P ^ 2) / (2 * v i)
      have hb1 := hb_sub.eventually
        (Metric.ball_mem_nhds (R * (v i + P ^ 2) / (2 * v i)) zero_lt_one)
      have hb2 := tendsto_atBot.mp hn (B - c₀ - 1)
      refine ((eventually_gt_atTop 0).and (hb1.and hb2)).mono fun lam ⟨hlam, h1, h2⟩ ↦ ?_
      rw [Real.dist_eq, abs_lt] at h1
      have heq : zoneRealA v R P i lam - zoneRealB v R P i lam - lam =
          -((v i + 1) / v i) * |lam| + (v i - P ^ 2) * R / (2 * v i) -
            (zoneRealB v R P i lam - (v i + 1) / (2 * v i) * |lam|) := by
        rw [zoneRealA_eq_linear_add_const hvi.ne', abs_of_pos hlam]
        field_simp [hvi.ne']; ring
      rw [heq]; dsimp [c₀] at h2; linarith
    exact Real.tendsto_exp_atBot.comp hbot
  have hb_div := tendsto_zoneRealB_div_abs_atTop hvi R P
  have hb_pos : 0 < (v i + 1) / (2 * v i) := by positivity
  have hφ_div : Tendsto (fun lam ↦ zonePhiA v R P i lam / |lam|) atTop
      (𝓝 ((v i + 1) / (2 * v i))) := by
    refine (tendsto_abs_zonePhiA_div_abs_atTop hvi hR P).congr'
      ((eventually_gt_atTop 0).mono fun lam _ ↦ ?_)
    dsimp only
    have hφ : 0 < zonePhiA v R P i lam := by
      rw [zonePhiA_eq_linear_add_const hvi.ne']; positivity
    rw [abs_of_pos hφ]
  have hcoef_plus : Tendsto (fun lam ↦
      (zoneRealB v R P i lam + zonePhiA v R P i lam) / (2 * zoneRealB v R P i lam)) atTop
      (𝓝 1) := by
    have hq := (hb_div.add hφ_div).div (hb_div.const_mul 2) (by positivity)
    have hqv : ((v i + 1) / (2 * v i) + (v i + 1) / (2 * v i)) /
        (2 * ((v i + 1) / (2 * v i))) = 1 := by field_simp [hb_pos.ne']; ring
    rw [hqv] at hq
    refine hq.congr' (((eventually_gt_atTop 0).and ((tendsto_order.mp hb_div).1 0 hb_pos)).mono
      fun lam ⟨hlam, hbp⟩ ↦ ?_)
    dsimp only [Pi.div_apply] at hbp ⊢
    have hb0 : zoneRealB v R P i lam ≠ 0 := fun h0 ↦ by simp [h0] at hbp
    have ha0 : |lam| ≠ 0 := abs_ne_zero.mpr hlam.ne'
    field_simp [hb0, ha0]
  have hcoef_minus : Tendsto (fun lam ↦
      (zoneRealB v R P i lam - zonePhiA v R P i lam) / (2 * zoneRealB v R P i lam)) atTop
      (𝓝 0) := by
    have hq := (tendsto_const_nhds (x := (1 : ℝ))).sub hcoef_plus
    rw [sub_self] at hq
    refine hq.congr' (((tendsto_order.mp hb_div).1 0 hb_pos).mono fun lam hbp ↦ ?_)
    dsimp only at hbp ⊢
    have hb0 : zoneRealB v R P i lam ≠ 0 := fun h0 ↦ by simp [h0] at hbp
    field_simp [hb0]; ring
  have hinv_b : Tendsto (fun lam ↦ (zoneRealB v R P i lam)⁻¹) atTop (𝓝 0) := by
    have hq := (tendsto_abs_inv_atTop_zero).div hb_div hb_pos.ne'
    rw [zero_div] at hq
    refine hq.congr' (((eventually_gt_atTop 0).and ((tendsto_order.mp hb_div).1 0 hb_pos)).mono
      fun lam ⟨hlam, hbp⟩ ↦ ?_)
    dsimp only [Pi.div_apply] at hbp ⊢
    have hb0 : zoneRealB v R P i lam ≠ 0 := fun h0 ↦ by simp [h0] at hbp
    have ha0 : |lam| ≠ 0 := abs_ne_zero.mpr hlam.ne'
    field_simp [hb0, ha0]
  have hboth_ev := (eventually_notMem_disc_Icc_atTop v hvi hR P).and
    ((tendsto_order.mp hb_div).1 0 hb_pos)
  have he1 (lam : ℝ) : zoneRealA v R P i lam + zoneRealB v R P i lam - lam =
      -lam + zoneRealA v R P i lam + zoneRealB v R P i lam := by ring
  have he2 (lam : ℝ) : zoneRealA v R P i lam - zoneRealB v R P i lam - lam =
      -lam + zoneRealA v R P i lam + -zoneRealB v R P i lam := by ring
  fin_cases r <;> fin_cases c
  · have hl := (hcoef_minus.mul hexp_plus).add (hcoef_plus.mul hexp_minus)
    simp only [zero_mul, mul_zero, add_zero, Matrix.of_apply] at hl ⊢; dsimp at hl ⊢
    refine hl.congr' (hboth_ev.mono fun lam ⟨hmem, hbp⟩ ↦ ?_)
    dsimp only at hbp ⊢
    have hb0 : zoneRealB v R P i lam ≠ 0 := fun h0 ↦ by simp [h0] at hbp
    rw [fundamentalMatrixReal_eq_case3 hv hR hP i hmem]
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Real.sinh_eq, Real.cosh_eq]; dsimp
    rw [he1, he2, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
    field_simp [hb0]; ring
  · have hl := ((hinv_b.const_mul (R * P / (2 * v i))).mul (hexp_plus.sub hexp_minus))
    simp only [mul_zero, zero_mul, Matrix.of_apply] at hl ⊢; dsimp at hl ⊢
    refine hl.congr' (hboth_ev.mono fun lam ⟨hmem, hbp⟩ ↦ ?_)
    dsimp only at hbp ⊢
    have hb0 : zoneRealB v R P i lam ≠ 0 := fun h0 ↦ by simp [h0] at hbp
    rw [fundamentalMatrixReal_eq_case3 hv hR hP i hmem]
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Real.sinh_eq]; dsimp
    rw [he1, he2, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
    field_simp [hb0, hvi.ne']
  · have hl := ((hinv_b.const_mul (-R * P / 2)).mul (hexp_plus.sub hexp_minus))
    simp only [mul_zero, zero_mul, Matrix.of_apply] at hl ⊢; dsimp at hl ⊢
    refine hl.congr' (hboth_ev.mono fun lam ⟨hmem, hbp⟩ ↦ ?_)
    dsimp only at hbp ⊢
    have hb0 : zoneRealB v R P i lam ≠ 0 := fun h0 ↦ by simp [h0] at hbp
    rw [fundamentalMatrixReal_eq_case3 hv hR hP i hmem]
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Real.sinh_eq]; dsimp
    rw [he1, he2, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
    field_simp [hb0]
  · have hl := (hcoef_plus.mul hexp_plus).add (hcoef_minus.mul hexp_minus)
    simp only [one_mul, mul_zero, add_zero, Matrix.of_apply] at hl ⊢; dsimp at hl ⊢
    refine hl.congr' (hboth_ev.mono fun lam ⟨hmem, hbp⟩ ↦ ?_)
    dsimp only at hbp ⊢
    have hb0 : zoneRealB v R P i lam ≠ 0 := fun h0 ↦ by simp [h0] at hbp
    rw [fundamentalMatrixReal_eq_case3 hv hR hP i hmem]
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Real.sinh_eq, Real.cosh_eq]; dsimp
    rw [he1, he2, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
    field_simp [hb0]; ring


/-- Refutation of the printed `sign(λ)` factor on the `|λ|⁻¹` term of `b_i(λ)` in Appendix B
(line 1821) as `λ → -∞`: for `v = (2, 1, 2, 1)`, `R = 1`, `P = 1`, and zone `i = 0`, multiplying
the printed remainder by `λ²` diverges like `(2/3) |λ| → +∞` rather than staying `O(1)`. -/
theorem exists_printed_appendixB_bi_atBot_not_isBigOOne :
    ∃ (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4),
      (∀ j, 0 < v j) ∧ IsStrictDissipative v ∧ 0 < R ∧ 0 < P ∧
      ¬ IsBigOOne atBot (fun lam ↦ lam ^ 2 *
        (zoneRealB v R P i lam - ((v i + 1) / (2 * v i) * |lam| +
          R * (v i + P ^ 2) / (2 * v i) * (-1 : ℝ) -
          P ^ 2 * R ^ 2 / (v i + 1) * (-1 : ℝ) * |lam|⁻¹))) := by
  let v : Fin 4 → ℝ := ![2, 1, 2, 1]
  have hv_pos : ∀ j, 0 < v j := by intro j; fin_cases j <;> norm_num [v]
  have hsd : IsStrictDissipative v := by rw [isStrictDissipative_iff]; norm_num [v]
  refine ⟨v, 1, 1, 0, hv_pos, hsd, zero_lt_one, zero_lt_one, fun hbad ↦ ?_⟩
  have htrue := zoneRealB_expansion_isBigOOne_atBot (v := v) (i := 0) (hv_pos 0)
    zero_lt_one zero_lt_one
  rw [isBigOOne_def] at htrue hbad
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := htrue
  obtain ⟨M₂, hM₂_pos, hM₂⟩ := hbad
  obtain ⟨B, hB⟩ := eventually_atBot.mp (hM₁.and hM₂)
  set lam : ℝ := min (B - 1) (-(3 * (M₁ + M₂) / 2 + 1))
  have hlam_B : lam ≤ B := le_trans (min_le_left _ _) (by linarith)
  have hlam_M : lam ≤ -(3 * (M₁ + M₂) / 2 + 1) := min_le_right _ _
  have hlam_neg : lam < 0 := by linarith
  obtain ⟨hv1, hv2⟩ := hB lam hlam_B
  set e₁ : ℝ := lam ^ 2 * (zoneRealB v 1 1 0 lam -
    ((v 0 + 1) / (2 * v 0) * |lam| - 1 * (v 0 + 1 ^ 2) / (2 * v 0) -
      1 ^ 2 * 1 ^ 2 / (v 0 + 1) * |lam|⁻¹))
  set e₂ : ℝ := lam ^ 2 * (zoneRealB v 1 1 0 lam -
    ((v 0 + 1) / (2 * v 0) * |lam| + 1 * (v 0 + 1 ^ 2) / (2 * v 0) * (-1 : ℝ) -
      1 ^ 2 * 1 ^ 2 / (v 0 + 1) * (-1 : ℝ) * |lam|⁻¹))
  have hsimp : e₁ - e₂ = -(2 / 3 : ℝ) * lam := by
    have hv0 : v 0 = 2 := rfl
    dsimp only [e₁, e₂]
    rw [hv0, abs_of_neg hlam_neg, inv_neg]
    field_simp [hlam_neg.ne]
    ring
  have htri : |-(2 / 3 : ℝ) * lam| ≤ M₁ + M₂ := by
    calc |-(2 / 3 : ℝ) * lam|
        = |e₁ - e₂| := by rw [hsimp]
      _ = |e₁ + (-e₂)| := by rw [sub_eq_add_neg]
      _ ≤ |e₁| + |-e₂| := abs_add_le e₁ (-e₂)
      _ = |e₁| + |e₂| := by rw [abs_neg]
      _ ≤ M₁ + M₂ := add_le_add hv1 hv2
  rw [neg_mul, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3),
    abs_of_neg hlam_neg] at htri
  linarith

end Papers.arxiv_2605_15973
