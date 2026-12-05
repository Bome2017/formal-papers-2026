module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingzhi Yu, Rui Pan, Yuxing Liu, Difan Zou,
   Tong Zhang, "StoSignSGD: Unbiased Structural Stochasticity Fixes SignSGD for Training Large
   Language Models", arXiv:2604.15416 (v2), https://arxiv.org/abs/2604.15416. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachLocalTheory.BanachMazur
public import PaperLib.Analysis.Convex.LpStrongConvex
public import PaperLib.Optimization.NonsmoothOptimization.RandomScaling
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.Basic.Real.Sign
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Preliminaries, Norms, Standing Assumptions, and Technical Lemmas

Foundational definitions and technical lemmas for `arXiv:2604.15416v2` (*StoSignSGD: Unbiased
Structural Stochasticity Fixes SignSGD for Training Large Language Models*), built on canonical
`EuclideanSpace ℝ (Fin d)`, `Convex.lpNorm`, `PiLp.idCLM`, `TauCeti.subdifferential`,
`ProbabilityTheory.expMeasure`, and `NonsmoothOptimization.IsLineIntegralGradient` carriers.

## Main declarations

- `lpNorm_sub_le`, `lpNorm_top_le_iff`, `lpNorm_le_opNorm_mul_lpNorm`, `continuous_lpNorm`,
  `measurable_lpNorm`, `dual_lpNorm_attain`, `lpBall`, `boxBall`: finite-dimensional `ℓ_p` norm
  helpers (building on `Convex.lpNorm`), dual-norm attainment, `ℓ_q` balls, and `ℓ_∞` boxes.
- `IsConvexDomain`, `HasConvexMinimizer`, `IsSubgradientAt`, `IsWellBehaved`,
  `coordHistNorm`, `HasCoordGradHistBound`: formalizations of Assumptions 1–4.
- `sum_one_div_sqrt_le`, `sum_one_div_sqrt_fin_le`, `expMeasure_moment_eq`,
  `expect_l1Norm_sum_martingale_le`: technical lemmas (`lem:sqrt-sum`, `lem:exp-moments`,
  `lem:coordinate-variance`).

## Source correspondence

Corresponds to `arxiv.tex` (`arXiv:2604.15416v2`):
- Section 2.1 (`arxiv.tex:65-88`): notations (`B_q(x, δ)`), `\label{ass:convexity}`,
  `\label{ass:non-convexity}`, `\label{ass:coord-lipschitz}`, `\label{ass:well-behavedness}`.
- Appendix C.5 (`arxiv.tex:1449-1490`): `\label{lem:sqrt-sum}`, `\label{lem:exp-moments}`,
  `\label{lem:coordinate-variance}`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace

namespace Papers.arxiv_2604_15416

/-! ### Finite-dimensional `ℓ_p` norms, balls, and Hölder duality -/

section LpNorms

theorem lpNorm_sub_le {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x y z : EuclideanSpace ℝ (Fin d)) :
    Convex.lpNorm p (x - z) ≤ Convex.lpNorm p (x - y) + Convex.lpNorm p (y - z) := by
  have h : x - z = (x - y) + (y - z) := by abel
  rw [h]
  exact Convex.lpNorm_add_le (Fact.out : 1 ≤ p) _ _

theorem lpNorm_top_le_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 ≤ r) :
    Convex.lpNorm ⊤ x ≤ r ↔ ∀ i : Fin d, |x i| ≤ r := by
  rw [Convex.lpNorm_top_eq]
  rcases isEmpty_or_nonempty (Fin d) with _ | _
  · simp [hr]
  · exact ciSup_le_iff (Finite.bddAbove_range _)

theorem lpNorm_le_opNorm_mul_lpNorm {d : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (x : EuclideanSpace ℝ (Fin d)) :
    Convex.lpNorm q x ≤ ‖PiLp.idCLM ℝ (Fin d) p q‖ * Convex.lpNorm p x := by
  rw [Convex.lpNorm_def, Convex.lpNorm_def]
  have h := (PiLp.idCLM ℝ (Fin d) p q).le_opNorm (WithLp.toLp p x.ofLp)
  rw [PiLp.idCLM_def, WithLp.ofLp_toLp] at h
  exact h

theorem continuous_lpNorm {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Continuous (Convex.lpNorm (d := d) p) := by
  have h : Convex.lpNorm (d := d) p = fun x ↦ ‖PiLp.idCLM ℝ (Fin d) 2 p x‖ := by
    ext x
    rw [Convex.lpNorm_def, PiLp.idCLM_def]
  rw [h]
  exact continuous_norm.comp (PiLp.idCLM ℝ (Fin d) 2 p).continuous

theorem measurable_lpNorm {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Measurable (Convex.lpNorm (d := d) p) :=
  (continuous_lpNorm p).measurable

/-- **Dual-norm attainment characterization**: if `p.HolderConjugate q`, `0 ≤ G`, and
`∀ v, |⟪z, v⟫_ℝ| ≤ G * ‖v‖_p`, then `‖z‖_q ≤ G`. -/
theorem dual_lpNorm_attain {d : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {z : EuclideanSpace ℝ (Fin d)} {G : ℝ} (hG : 0 ≤ G)
    (hbound : ∀ v : EuclideanSpace ℝ (Fin d), |⟪z, v⟫_ℝ| ≤ G * Convex.lpNorm p v) :
    Convex.lpNorm q z ≤ G := by
  by_cases hz : z = 0
  · simpa [hz] using hG
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · have hq : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ q).1 rfl
    subst hq
    let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ Real.sign (z i)
    have hv_top : Convex.lpNorm ⊤ v ≤ 1 := (lpNorm_top_le_iff zero_le_one).2 fun i ↦ by
      change |Real.sign (z i)| ≤ 1
      rcases Real.sign_apply_eq (z i) with h | h | h <;> norm_num [h]
    have hinner : ⟪z, v⟫_ℝ = Convex.lpNorm 1 z := by
      rw [PiLp.inner_apply, Convex.lpNorm_one_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change inner ℝ (z i) (Real.sign (z i)) = |z i|
      rw [Real.inner_apply]
      rcases lt_trichotomy (z i) 0 with h | h | h
      · rw [Real.sign_of_neg h, abs_of_neg h]; ring
      · simp [h]
      · rw [Real.sign_of_pos h, abs_of_pos h]; ring
    have hb := hbound v
    rw [hinner, abs_of_nonneg (Convex.lpNorm_nonneg 1 z)] at hb
    exact hb.trans (mul_le_of_le_one_right hG hv_top)
  rcases eq_or_ne q ⊤ with rfl | hq_top
  · have hqp := hpq.symm
    have hp : p = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ p).1 rfl
    subst hp
    rw [Convex.lpNorm_top_eq]
    rcases isEmpty_or_nonempty (Fin d) with _ | _
    · exact absurd (Subsingleton.elim z 0) hz
    refine ciSup_le fun i ↦ ?_
    let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
    have hv1 : Convex.lpNorm 1 v = 1 := by
      rw [Convex.lpNorm_one_eq]
      simp [v, apply_ite abs]
    have hinner : |⟪z, v⟫_ℝ| = |z i| := by
      simp [v, PiLp.inner_apply]
    have hb := hbound v
    rwa [hinner, hv1, mul_one] at hb
  have hreal : p.toReal.HolderConjugate q.toReal := by
    have : p.HolderConjugate q := hpq
    exact ENNReal.HolderConjugate.toReal_of_ne_top hp_top hq_top
  have hp_pos : 0 < p.toReal := hreal.pos
  have hq_pos : 0 < q.toReal := hreal.symm.pos
  have hq_gt_one : 1 < q.toReal := hreal.symm.lt
  let v : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun i ↦ Real.sign (z i) * |z i| ^ (q.toReal - 1)
  set S : ℝ := ∑ i : Fin d, |z i| ^ q.toReal
  have hS_pos : 0 < S := by
    have hne : ∃ i : Fin d, z i ≠ 0 := by
      by_contra h
      push Not at h
      exact hz (WithLp.ofLp_injective 2 (funext h))
    obtain ⟨i₀, hi₀⟩ := hne
    refine lt_of_lt_of_le (Real.rpow_pos_of_pos (abs_pos.mpr hi₀) q.toReal) ?_
    exact Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i₀)
  have hv_inner : ⟪z, v⟫_ℝ = S := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change inner ℝ (z i) (Real.sign (z i) * |z i| ^ (q.toReal - 1)) = |z i| ^ q.toReal
    rw [Real.inner_apply]
    by_cases hzi : z i = 0
    · simp [hzi, hq_pos.ne']
    · have hsign : Real.sign (z i) * z i = |z i| := by
        rcases lt_or_gt_of_ne hzi with h | h
        · rw [Real.sign_of_neg h, abs_of_neg h]; ring
        · rw [Real.sign_of_pos h, abs_of_pos h]; ring
      calc z i * (Real.sign (z i) * |z i| ^ (q.toReal - 1))
          = (Real.sign (z i) * z i) * |z i| ^ (q.toReal - 1) := by ring
        _ = |z i| ^ (1 : ℝ) * |z i| ^ (q.toReal - 1) := by rw [hsign, Real.rpow_one]
        _ = |z i| ^ (1 + (q.toReal - 1)) := (Real.rpow_add (abs_pos.mpr hzi) _ _).symm
        _ = |z i| ^ q.toReal := by ring_nf
  have hpq_exp : (q.toReal - 1) * p.toReal = q.toReal := by
    have hinv : 1 / p.toReal + 1 / q.toReal = 1 := by
      simpa [one_div] using hreal.inv_add_inv_eq_one
    field_simp [hp_pos.ne', hq_pos.ne'] at hinv ⊢
    linarith
  have hv_p_eq : Convex.lpNorm p v ^ p.toReal = S := by
    rw [Convex.lpNorm_rpow_eq_sum hpq.pos hp_top v]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change |Real.sign (z i) * |z i| ^ (q.toReal - 1)| ^ p.toReal = |z i| ^ q.toReal
    by_cases hzi : z i = 0
    · have hqm : q.toReal - 1 ≠ 0 := sub_ne_zero.mpr hq_gt_one.ne'
      simp [hzi, hqm, hq_pos.ne', hp_pos.ne']
    · have hs_abs : |Real.sign (z i)| = 1 := by
        rcases lt_or_gt_of_ne hzi with h | h
        · rw [Real.sign_of_neg h]; norm_num
        · rw [Real.sign_of_pos h]; norm_num
      rw [abs_mul, hs_abs, one_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (abs_nonneg _), hpq_exp]
  have hv_p : Convex.lpNorm p v = S ^ (1 / p.toReal) := by
    rw [← hv_p_eq, ← Real.rpow_mul (Convex.lpNorm_nonneg p v), mul_one_div_cancel hp_pos.ne',
      Real.rpow_one]
  have hb := hbound v
  rw [hv_inner, abs_of_pos hS_pos, hv_p] at hb
  have hS_pow : S = S ^ (1 / q.toReal) * S ^ (1 / p.toReal) := by
    rw [← Real.rpow_add hS_pos, add_comm, one_div, one_div, hreal.inv_add_inv_eq_one,
      Real.rpow_one]
  have hpos_p : 0 < S ^ (1 / p.toReal) := Real.rpow_pos_of_pos hS_pos _
  have hb' : S ^ (1 / q.toReal) * S ^ (1 / p.toReal) ≤ G * S ^ (1 / p.toReal) := by
    rwa [← hS_pow]
  have hq_le : S ^ (1 / q.toReal) ≤ G := le_of_mul_le_mul_right hb' hpos_p
  have hz_eq : Convex.lpNorm q z = S ^ (1 / q.toReal) := by
    have hS_eq : S = Convex.lpNorm q z ^ q.toReal :=
      (Convex.lpNorm_rpow_eq_sum hpq.symm.pos hq_top z).symm
    rw [hS_eq, ← Real.rpow_mul (Convex.lpNorm_nonneg q z), mul_one_div_cancel hq_pos.ne',
      Real.rpow_one]
  rwa [hz_eq]

/-- Closed `ℓ_q` ball `B_q(x, δ) = {y | ‖y - x‖_q ≤ δ}` in `EuclideanSpace ℝ (Fin d)`. -/
def lpBall {d : ℕ} (q : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {y | Convex.lpNorm q (y - x) ≤ δ}

theorem lpBall_def {d : ℕ} (q : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    lpBall q x δ = {y | Convex.lpNorm q (y - x) ≤ δ} := by
  rfl

@[simp]
theorem mem_lpBall_iff {d : ℕ} {q : ℝ≥0∞} {x y : EuclideanSpace ℝ (Fin d)} {δ : ℝ} :
    y ∈ lpBall q x δ ↔ Convex.lpNorm q (y - x) ≤ δ := by
  rfl

theorem nonempty_lpBall {d : ℕ} (q : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 ≤ δ) :
    (lpBall q x δ).Nonempty :=
  ⟨x, by simpa using hδ⟩

theorem isClosed_lpBall {d : ℕ} (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (x : EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    IsClosed (lpBall q x δ) := by
  have heq : lpBall q x δ =
      (fun y : EuclideanSpace ℝ (Fin d) ↦ Convex.lpNorm q (y - x)) ⁻¹' Set.Iic δ := by
    rw [lpBall_def]
    rfl
  rw [heq]
  exact isClosed_Iic.preimage ((continuous_lpNorm q).comp (continuous_id.sub continuous_const))

theorem measurableSet_lpBall {d : ℕ} (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (x : EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    MeasurableSet (lpBall q x δ) :=
  (isClosed_lpBall q x δ).measurableSet

theorem convex_lpBall {d : ℕ} (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (x : EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    Convex ℝ (lpBall q x δ) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  rw [mem_lpBall_iff] at hy₁ hy₂ ⊢
  have hlin : (a • y₁ + b • y₂) - x = a • (y₁ - x) + b • (y₂ - x) := by
    calc (a • y₁ + b • y₂) - x
        = (a • y₁ + b • y₂) - (a + b) • x := by rw [hab, one_smul]
      _ = a • (y₁ - x) + b • (y₂ - x) := by simp only [add_smul, smul_sub]; abel
  rw [hlin]
  calc Convex.lpNorm q (a • (y₁ - x) + b • (y₂ - x))
      ≤ Convex.lpNorm q (a • (y₁ - x)) + Convex.lpNorm q (b • (y₂ - x)) :=
        Convex.lpNorm_add_le (Fact.out : 1 ≤ q) _ _
    _ = |a| * Convex.lpNorm q (y₁ - x) + |b| * Convex.lpNorm q (y₂ - x) := by
        rw [Convex.lpNorm_smul (Fact.out : 1 ≤ q), Convex.lpNorm_smul (Fact.out : 1 ≤ q)]
    _ = a * Convex.lpNorm q (y₁ - x) + b * Convex.lpNorm q (y₂ - x) := by
        rw [abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * δ + b * δ := add_le_add (mul_le_mul_of_nonneg_left hy₁ ha)
        (mul_le_mul_of_nonneg_left hy₂ hb)
    _ = δ := by rw [← add_mul, hab, one_mul]

theorem isBounded_lpBall {d : ℕ} (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (x : EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    Bornology.IsBounded (lpBall q x δ) := by
  let C : ℝ := ‖PiLp.idCLM ℝ (Fin d) q 2‖
  have hsub : lpBall q x δ ⊆ Metric.closedBall x (max (C * δ) 0) := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, ← Convex.lpNorm_two_eq]
    have h1 := lpNorm_le_opNorm_mul_lpNorm q 2 (y - x)
    have h2 : C * Convex.lpNorm q (y - x) ≤ C * δ :=
      mul_le_mul_of_nonneg_left hy (norm_nonneg _)
    exact (h1.trans h2).trans (le_max_left _ _)
  exact (Metric.isBounded_closedBall).subset hsub

theorem isCompact_lpBall {d : ℕ} (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (x : EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    IsCompact (lpBall q x δ) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_lpBall q x δ) (isBounded_lpBall q x δ)

/-- Coordinatewise `ℓ_∞` box `B_∞(0, D) = {x | ∀ i, |x i| ≤ D}` in `EuclideanSpace ℝ (Fin d)`. -/
def boxBall {d : ℕ} (D : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, |x i| ≤ D}

theorem boxBall_def {d : ℕ} (D : ℝ) :
    boxBall (d := d) D = {x | ∀ i : Fin d, |x i| ≤ D} := by
  rfl

@[simp]
theorem mem_boxBall_iff {d : ℕ} {D : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ boxBall D ↔ ∀ i : Fin d, |x i| ≤ D := by
  rfl

theorem boxBall_eq_lpBall {d : ℕ} {D : ℝ} (hD : 0 ≤ D) :
    boxBall (d := d) D = lpBall ⊤ 0 D := by
  ext x
  rw [mem_boxBall_iff, mem_lpBall_iff, sub_zero, lpNorm_top_le_iff hD]

theorem nonempty_boxBall {d : ℕ} {D : ℝ} (hD : 0 ≤ D) :
    (boxBall (d := d) D).Nonempty :=
  ⟨0, fun _ ↦ by simpa using hD⟩

theorem isClosed_boxBall {d : ℕ} (D : ℝ) : IsClosed (boxBall (d := d) D) := by
  have heq : boxBall (d := d) D = ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | |x i| ≤ D} := by
    ext x
    simp
  rw [heq]
  exact isClosed_iInter fun i ↦
    isClosed_Iic.preimage (continuous_abs.comp (PiLp.continuous_apply 2 _ i))

theorem convex_boxBall {d : ℕ} (D : ℝ) : Convex ℝ (boxBall (d := d) D) := by
  intro x hx y hy a b ha hb hab i
  simp only [mem_boxBall_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  calc |a * x i + b * y i|
      ≤ |a * x i| + |b * y i| := abs_add_le _ _
    _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * D + b * D := add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
        (mul_le_mul_of_nonneg_left (hy i) hb)
    _ = D := by rw [← add_mul, hab, one_mul]

theorem isCompact_boxBall {d : ℕ} (D : ℝ) : IsCompact (boxBall (d := d) D) := by
  rcases lt_or_ge D 0 with hD | hD
  · rcases isEmpty_or_nonempty (Fin d) with hd | _
    · exact (Set.subsingleton_of_subsingleton).isCompact
    · have hempty : boxBall (d := d) D = ∅ := by
        ext x
        simp only [mem_boxBall_iff, Set.mem_empty_iff_false, iff_false, not_forall, not_le]
        exact ⟨Classical.arbitrary (Fin d), lt_of_lt_of_le hD (abs_nonneg _)⟩
      rw [hempty]
      exact isCompact_empty
  · rw [boxBall_eq_lpBall hD]
    exact isCompact_lpBall ⊤ 0 D

end LpNorms

/-! ### Standing assumptions (Assumptions 1–4) -/

section Assumptions

/-- **Assumption 1 (`ass:convexity`)**: `X ⊆ ℝ^d` is nonempty, closed, convex, and `ℓ_∞`-bounded
with diameter at most `D_∞ ≥ 0`. -/
def IsConvexDomain {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (DInf : ℝ) : Prop :=
  X.Nonempty ∧ IsClosed X ∧ Convex ℝ X ∧ 0 ≤ DInf ∧
    ∀ x ∈ X, ∀ x' ∈ X, Convex.lpNorm ⊤ (x - x') ≤ DInf

theorem isConvexDomain_def {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (DInf : ℝ) :
    IsConvexDomain X DInf = (X.Nonempty ∧ IsClosed X ∧ Convex ℝ X ∧ 0 ≤ DInf ∧
      ∀ x ∈ X, ∀ x' ∈ X, Convex.lpNorm ⊤ (x - x') ≤ DInf) := by
  rfl

@[simp]
theorem isConvexDomain_iff {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {DInf : ℝ} :
    IsConvexDomain X DInf ↔
      X.Nonempty ∧ IsClosed X ∧ Convex ℝ X ∧ 0 ≤ DInf ∧
        ∀ x ∈ X, ∀ x' ∈ X, Convex.lpNorm ⊤ (x - x') ≤ DInf := by
  rfl

theorem IsConvexDomain.nonempty {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {DInf : ℝ}
    (hX : IsConvexDomain X DInf) : X.Nonempty :=
  hX.1

theorem IsConvexDomain.isClosed {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {DInf : ℝ}
    (hX : IsConvexDomain X DInf) : IsClosed X :=
  hX.2.1

theorem IsConvexDomain.convex {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {DInf : ℝ}
    (hX : IsConvexDomain X DInf) : Convex ℝ X :=
  hX.2.2.1

theorem IsConvexDomain.diam_nonneg {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {DInf : ℝ}
    (hX : IsConvexDomain X DInf) : 0 ≤ DInf :=
  hX.2.2.2.1

theorem IsConvexDomain.lpNorm_sub_le {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {DInf : ℝ}
    (hX : IsConvexDomain X DInf) {x x' : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) (hx' : x' ∈ X) :
    Convex.lpNorm ⊤ (x - x') ≤ DInf :=
  hX.2.2.2.2 x hx x' hx'

theorem IsConvexDomain.isCompact {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {DInf : ℝ}
    (hX : IsConvexDomain X DInf) : IsCompact X := by
  obtain ⟨x₀, hx₀⟩ := hX.nonempty
  have hsub : X ⊆ lpBall ⊤ x₀ DInf := fun x hx ↦ hX.lpNorm_sub_le hx hx₀
  exact (isCompact_lpBall ⊤ x₀ DInf).of_isClosed_subset hX.isClosed hsub

/-- `ConvexOn ℝ Set.univ f` together with an attained minimizer `x_* ∈ X` on `X`. -/
def HasConvexMinimizer {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ConvexOn ℝ Set.univ f ∧ ∃ xStar ∈ X, IsMinOn f X xStar

theorem hasConvexMinimizer_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) :
    HasConvexMinimizer f X = (ConvexOn ℝ Set.univ f ∧ ∃ xStar ∈ X, IsMinOn f X xStar) := by
  rfl

@[simp]
theorem hasConvexMinimizer_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} :
    HasConvexMinimizer f X ↔ ConvexOn ℝ Set.univ f ∧ ∃ xStar ∈ X, IsMinOn f X xStar := by
  rfl

/-- Subgradient relation `g ∈ ∂f(x)` via `TauCeti.subdifferential (innerₗ ℝ E)`. -/
def IsSubgradientAt {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x g : EuclideanSpace ℝ (Fin d)) : Prop :=
  g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) (fun z ↦ (f z : EReal)) x

theorem isSubgradientAt_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x g : EuclideanSpace ℝ (Fin d)) :
    IsSubgradientAt f x g =
      (g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun z ↦ (f z : EReal)) x) := by
  rfl

@[simp]
theorem isSubgradientAt_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x g : EuclideanSpace ℝ (Fin d)} :
    IsSubgradientAt f x g ↔ ∀ y : EuclideanSpace ℝ (Fin d), f x + ⟪g, y - x⟫_ℝ ≤ f y := by
  rw [isSubgradientAt_def, TauCeti.mem_subdifferential_coe_iff]
  refine forall_congr' fun y ↦ ?_
  rw [innerₗ_apply_apply, real_inner_comm]

/-- **Assumption 4 (`ass:well-behavedness`)**: `f` is differentiable everywhere and satisfies the
line-segment fundamental theorem of calculus along every line segment. -/
def IsWellBehaved {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Differentiable ℝ f ∧ NonsmoothOptimization.IsLineIntegralGradient f (gradient f)

theorem isWellBehaved_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsWellBehaved f =
      (Differentiable ℝ f ∧ NonsmoothOptimization.IsLineIntegralGradient f (gradient f)) := by
  rfl

@[simp]
theorem isWellBehaved_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsWellBehaved f ↔
      Differentiable ℝ f ∧ NonsmoothOptimization.IsLineIntegralGradient f (gradient f) := by
  rfl

/-- Historical coordinatewise `ℓ_∞` norm `‖g_{1:T,i}‖_∞ = ‖(g t i)_{t}‖_∞` on `Fin T`. -/
def coordHistNorm {d T : ℕ} (g : Fin T → EuclideanSpace ℝ (Fin d)) (i : Fin d) : ℝ :=
  ‖WithLp.toLp ⊤ (fun t : Fin T ↦ g t i)‖

theorem coordHistNorm_def {d T : ℕ} (g : Fin T → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    coordHistNorm g i = ‖WithLp.toLp ⊤ (fun t : Fin T ↦ g t i)‖ := by
  rfl

@[simp]
theorem coordHistNorm_nonneg {d T : ℕ} (g : Fin T → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    0 ≤ coordHistNorm g i :=
  norm_nonneg _

theorem abs_apply_le_coordHistNorm {d T : ℕ} (g : Fin T → EuclideanSpace ℝ (Fin d))
    (t : Fin T) (i : Fin d) :
    |g t i| ≤ coordHistNorm g i := by
  rw [coordHistNorm_def, PiLp.norm_eq_ciSup]
  have h := le_ciSup (Finite.bddAbove_range (fun s : Fin T ↦ ‖g s i‖)) t
  simpa [Real.norm_eq_abs] using h

theorem coordHistNorm_le_iff {d T : ℕ} {g : Fin T → EuclideanSpace ℝ (Fin d)} {i : Fin d}
    {r : ℝ} (hr : 0 ≤ r) :
    coordHistNorm g i ≤ r ↔ ∀ t : Fin T, |g t i| ≤ r := by
  rw [coordHistNorm_def, PiLp.norm_eq_ciSup]
  rcases isEmpty_or_nonempty (Fin T) with hT | _
  · simp [hr]
  · simpa [Real.norm_eq_abs] using ciSup_le_iff (Finite.bddAbove_range _)

theorem coordHistNorm_prefix_le {d T : ℕ} (g : Fin T → EuclideanSpace ℝ (Fin d))
    {k : ℕ} (hk : k ≤ T) (i : Fin d) :
    coordHistNorm (fun s : Fin k ↦ g ⟨s.1, lt_of_lt_of_le s.2 hk⟩) i ≤ coordHistNorm g i :=
  (coordHistNorm_le_iff (coordHistNorm_nonneg g i)).2 fun s ↦
    abs_apply_le_coordHistNorm g ⟨s.1, lt_of_lt_of_le s.2 hk⟩ i

/-- **Assumption 3 (`ass:coord-lipschitz`)**: `L_i ≥ 0`, every stochastic gradient `g t` is
`AEStronglyMeasurable`, and `E[‖g_{1:T,i}‖_∞^2] ≤ L_i^2` for each coordinate `i : Fin d`. -/
def HasCoordGradHistBound {Ω : Type*} [MeasurableSpace Ω] {d T : ℕ}
    (P : Measure Ω) (g : Fin T → Ω → EuclideanSpace ℝ (Fin d)) (L : Fin d → ℝ) : Prop :=
  (∀ i : Fin d, 0 ≤ L i) ∧
    (∀ t : Fin T, AEStronglyMeasurable (g t) P) ∧
    (∀ i : Fin d,
      Integrable (fun ω ↦ coordHistNorm (fun t ↦ g t ω) i ^ 2) P ∧
      ∫ ω, coordHistNorm (fun t ↦ g t ω) i ^ 2 ∂P ≤ (L i) ^ 2)

theorem hasCoordGradHistBound_def {Ω : Type*} [MeasurableSpace Ω] {d T : ℕ}
    (P : Measure Ω) (g : Fin T → Ω → EuclideanSpace ℝ (Fin d)) (L : Fin d → ℝ) :
    HasCoordGradHistBound P g L =
      ((∀ i : Fin d, 0 ≤ L i) ∧
        (∀ t : Fin T, AEStronglyMeasurable (g t) P) ∧
        (∀ i : Fin d,
          Integrable (fun ω ↦ coordHistNorm (fun t ↦ g t ω) i ^ 2) P ∧
          ∫ ω, coordHistNorm (fun t ↦ g t ω) i ^ 2 ∂P ≤ (L i) ^ 2)) := by
  rfl

theorem HasCoordGradHistBound.nonneg {Ω : Type*} [MeasurableSpace Ω] {d T : ℕ}
    {P : Measure Ω} {g : Fin T → Ω → EuclideanSpace ℝ (Fin d)} {L : Fin d → ℝ}
    (hL : HasCoordGradHistBound P g L) (i : Fin d) :
    0 ≤ L i :=
  hL.1 i

theorem HasCoordGradHistBound.sum_nonneg {Ω : Type*} [MeasurableSpace Ω] {d T : ℕ}
    {P : Measure Ω} {g : Fin T → Ω → EuclideanSpace ℝ (Fin d)} {L : Fin d → ℝ}
    (hL : HasCoordGradHistBound P g L) :
    0 ≤ ∑ i : Fin d, L i :=
  Finset.sum_nonneg fun i _ ↦ hL.nonneg i

theorem HasCoordGradHistBound.aestronglyMeasurable {Ω : Type*} [MeasurableSpace Ω] {d T : ℕ}
    {P : Measure Ω} {g : Fin T → Ω → EuclideanSpace ℝ (Fin d)} {L : Fin d → ℝ}
    (hL : HasCoordGradHistBound P g L) (t : Fin T) :
    AEStronglyMeasurable (g t) P :=
  hL.2.1 t

theorem HasCoordGradHistBound.integrable_coordHistNorm_sq {Ω : Type*} [MeasurableSpace Ω] {d T : ℕ}
    {P : Measure Ω} {g : Fin T → Ω → EuclideanSpace ℝ (Fin d)} {L : Fin d → ℝ}
    (hL : HasCoordGradHistBound P g L) (i : Fin d) :
    Integrable (fun ω ↦ coordHistNorm (fun t ↦ g t ω) i ^ 2) P :=
  (hL.2.2 i).1

theorem HasCoordGradHistBound.integral_coordHistNorm_sq_le {Ω : Type*} [MeasurableSpace Ω] {d T : ℕ}
    {P : Measure Ω} {g : Fin T → Ω → EuclideanSpace ℝ (Fin d)} {L : Fin d → ℝ}
    (hL : HasCoordGradHistBound P g L) (i : Fin d) :
    ∫ ω, coordHistNorm (fun t ↦ g t ω) i ^ 2 ∂P ≤ (L i) ^ 2 :=
  (hL.2.2 i).2

private lemma aestronglyMeasurable_finsetFold_max {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d T : ℕ} (g : Fin T → Ω → EuclideanSpace ℝ (Fin d)) (i : Fin d)
    (hg : ∀ t : Fin T, AEStronglyMeasurable (g t) P) (s : Finset (Fin T)) :
    AEStronglyMeasurable (fun ω ↦ s.fold max (0 : ℝ) (fun t ↦ |g t ω i|)) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : Ω ↦ (0 : ℝ)) P)
  | @insert a s has ih =>
      have ha : AEStronglyMeasurable (fun ω ↦ |g a ω i|) P :=
        (continuous_abs.comp (PiLp.continuous_apply 2 _ i)).comp_aestronglyMeasurable (hg a)
      have heq : (fun ω ↦ (insert a s).fold max (0 : ℝ) (fun t ↦ |g t ω i|)) =
          fun ω ↦ (|g a ω i| + s.fold max (0 : ℝ) (fun t ↦ |g t ω i|) +
            abs (|g a ω i| - s.fold max (0 : ℝ) (fun t ↦ |g t ω i|))) / 2 := by
        ext ω
        rw [Finset.fold_insert has]
        rcases le_total (|g a ω i|) (s.fold max (0 : ℝ) (fun t ↦ |g t ω i|)) with h | h
        · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]; ring
        · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]; ring
      rw [heq]
      exact (continuous_id.div_const (2 : ℝ)).comp_aestronglyMeasurable
        ((ha.add ih).add (continuous_abs.comp_aestronglyMeasurable (ha.sub ih)))

theorem HasCoordGradHistBound.integrable_coordHistNorm {Ω : Type*} [MeasurableSpace Ω] {d T : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Fin T → Ω → EuclideanSpace ℝ (Fin d)} {L : Fin d → ℝ}
    (hL : HasCoordGradHistBound P g L) (i : Fin d) :
    Integrable (fun ω ↦ coordHistNorm (fun t ↦ g t ω) i) P := by
  have hfold_nonneg : ∀ (s : Finset (Fin T)) (f : Fin T → ℝ), 0 ≤ s.fold max (0 : ℝ) f := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
        rw [Finset.fold_insert has]
        exact le_max_of_le_right ih
  have hle_fold : ∀ (s : Finset (Fin T)) (f : Fin T → ℝ) (t : Fin T),
      t ∈ s → f t ≤ s.fold max (0 : ℝ) f := by
    intro s f t ht
    classical
    induction s using Finset.induction_on with
    | empty => simp at ht
    | @insert a s has ih =>
        rw [Finset.fold_insert has]
        rcases Finset.mem_insert.1 ht with rfl | hts
        · exact le_max_left _ _
        · exact le_max_of_le_right (ih hts)
  have hfold_le : ∀ (s : Finset (Fin T)) (f : Fin T → ℝ) (c : ℝ),
      0 ≤ c → (∀ t ∈ s, f t ≤ c) → s.fold max (0 : ℝ) f ≤ c := by
    intro s f c hc hfc
    classical
    induction s using Finset.induction_on with
    | empty => simpa using hc
    | @insert a s has ih =>
        rw [Finset.fold_insert has]
        exact max_le (hfc a (Finset.mem_insert_self a s))
          (ih fun t ht ↦ hfc t (Finset.mem_insert_of_mem ht))
  have heq : (fun ω ↦ coordHistNorm (fun t ↦ g t ω) i) =
      fun ω ↦ Finset.univ.fold max (0 : ℝ) (fun t : Fin T ↦ |g t ω i|) := by
    ext ω
    refine le_antisymm ?_ ?_
    · refine (coordHistNorm_le_iff (hfold_nonneg Finset.univ _)).2 fun t ↦ ?_
      exact hle_fold Finset.univ (fun s : Fin T ↦ |g s ω i|) t (Finset.mem_univ t)
    · exact hfold_le Finset.univ _ _ (coordHistNorm_nonneg _ i)
        fun t _ ↦ abs_apply_le_coordHistNorm (fun s ↦ g s ω) t i
  have hmeas : AEStronglyMeasurable (fun ω ↦ coordHistNorm (fun t ↦ g t ω) i) P := by
    rw [heq]
    exact aestronglyMeasurable_finsetFold_max g i hL.aestronglyMeasurable Finset.univ
  refine Integrable.mono' ((hL.integrable_coordHistNorm_sq i).add (integrable_const (1 : ℝ)))
    hmeas (ae_of_all P fun ω ↦ ?_)
  have hnn : 0 ≤ coordHistNorm (fun t ↦ g t ω) i := coordHistNorm_nonneg _ i
  rw [Real.norm_of_nonneg hnn]
  change coordHistNorm (fun t ↦ g t ω) i ≤ coordHistNorm (fun t ↦ g t ω) i ^ 2 + 1
  nlinarith [sq_nonneg (coordHistNorm (fun t ↦ g t ω) i - 1)]

theorem HasCoordGradHistBound.integral_coordHistNorm_le {Ω : Type*} [MeasurableSpace Ω] {d T : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Fin T → Ω → EuclideanSpace ℝ (Fin d)} {L : Fin d → ℝ}
    (hL : HasCoordGradHistBound P g L) (i : Fin d) :
    ∫ ω, coordHistNorm (fun t ↦ g t ω) i ∂P ≤ L i := by
  have hint := hL.integrable_coordHistNorm i
  have hint2 := hL.integrable_coordHistNorm_sq i
  set m : ℝ := ∫ ω, coordHistNorm (fun t ↦ g t ω) i ∂P
  have hm_sq : m ^ 2 ≤ ∫ ω, coordHistNorm (fun t ↦ g t ω) i ^ 2 ∂P := by
    have hnn : 0 ≤ ∫ ω, (coordHistNorm (fun t ↦ g t ω) i ^ 2 -
        2 * m * coordHistNorm (fun t ↦ g t ω) i + m ^ 2) ∂P :=
      integral_nonneg fun ω ↦ by
        simp only [Pi.zero_apply]
        nlinarith [sq_nonneg (coordHistNorm (fun t ↦ g t ω) i - m)]
    rw [integral_add (f := fun ω ↦ coordHistNorm (fun t ↦ g t ω) i ^ 2 -
          2 * m * coordHistNorm (fun t ↦ g t ω) i) (g := fun _ ↦ m ^ 2)
          (hint2.sub (hint.const_mul (2 * m))) (integrable_const (m ^ 2)),
      integral_sub hint2 (hint.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, one_smul] at hnn
    change 0 ≤ ∫ ω, coordHistNorm (fun t ↦ g t ω) i ^ 2 ∂P - 2 * m * m + m ^ 2 at hnn
    linarith
  have hm2_le : m ^ 2 ≤ (L i) ^ 2 := hm_sq.trans (hL.integral_coordHistNorm_sq_le i)
  have hle_abs := abs_le_of_sq_le_sq' hm2_le (hL.nonneg i)
  exact hle_abs.2

theorem HasCoordGradHistBound.integrable_coord_sq {Ω : Type*} [MeasurableSpace Ω] {d T : ℕ}
    {P : Measure Ω} {g : Fin T → Ω → EuclideanSpace ℝ (Fin d)} {L : Fin d → ℝ}
    (hL : HasCoordGradHistBound P g L) (t : Fin T) (i : Fin d) :
    Integrable (fun ω ↦ (g t ω i) ^ 2) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ (g t ω i) ^ 2) P :=
    ((continuous_pow 2).comp (PiLp.continuous_apply 2 _ i)).comp_aestronglyMeasurable
      (hL.aestronglyMeasurable t)
  refine (hL.integrable_coordHistNorm_sq i).mono hmeas (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_le_sq.mpr ((abs_apply_le_coordHistNorm (fun s ↦ g s ω) t i).trans
    (le_abs_self _))

theorem HasCoordGradHistBound.integrable {Ω : Type*} [MeasurableSpace Ω] {d T : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Fin T → Ω → EuclideanSpace ℝ (Fin d)} {L : Fin d → ℝ}
    (hL : HasCoordGradHistBound P g L) (t : Fin T) :
    Integrable (g t) P := by
  refine (integrable_piLp_iff (q := 2)).2 fun i ↦ ?_
  have hmeas : AEStronglyMeasurable (fun ω ↦ g t ω i) P :=
    (PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable (hL.aestronglyMeasurable t)
  exact (hL.integrable_coordHistNorm i).mono hmeas (ae_of_all P fun ω ↦ by
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (coordHistNorm_nonneg _ i)]
    exact abs_apply_le_coordHistNorm (fun s ↦ g s ω) t i)

end Assumptions

/-! ### Technical lemmas (Appendix C.5) -/

section TechnicalLemmas

/-- **Folklore square-root sum bound (`lem:sqrt-sum`)**:
for every `T ≥ 1`, `∑ t ∈ Finset.Icc 1 T, 1 / √t ≤ 2 √T - 1`. -/
theorem sum_one_div_sqrt_le (T : ℕ) (hT : 1 ≤ T) :
    (∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / Real.sqrt t) ≤ 2 * Real.sqrt T - 1 := by
  induction T, hT using Nat.le_induction with
  | base =>
      norm_num
  | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k))]
      have hstep : (2 * Real.sqrt k - 1) + 1 / Real.sqrt ((k : ℝ) + 1) ≤
          2 * Real.sqrt ((k : ℝ) + 1) - 1 := by
        have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hdiff : (Real.sqrt ((k : ℝ) + 1) - Real.sqrt k) *
            (Real.sqrt ((k : ℝ) + 1) + Real.sqrt k) = 1 := by
          nlinarith [Real.sq_sqrt hkpos.le, Real.sq_sqrt (Nat.cast_nonneg k)]
        have hsum_le : Real.sqrt ((k : ℝ) + 1) + Real.sqrt k ≤
            2 * Real.sqrt ((k : ℝ) + 1) := by
          linarith [Real.sqrt_le_sqrt (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)]
        have hinv : 1 / Real.sqrt ((k : ℝ) + 1) ≤
            2 * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt k) := by
          rw [div_le_iff₀ (Real.sqrt_pos.mpr hkpos)]
          calc (1 : ℝ) = (Real.sqrt ((k : ℝ) + 1) - Real.sqrt k) *
                (Real.sqrt ((k : ℝ) + 1) + Real.sqrt k) := hdiff.symm
            _ ≤ (Real.sqrt ((k : ℝ) + 1) - Real.sqrt k) * (2 * Real.sqrt ((k : ℝ) + 1)) := by
                refine mul_le_mul_of_nonneg_left hsum_le ?_
                exact sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
            _ = 2 * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt k) * Real.sqrt ((k : ℝ) + 1) := by ring
        linarith
      calc (∑ t ∈ Finset.Icc 1 k, (1 : ℝ) / Real.sqrt t) + 1 / Real.sqrt (↑(k + 1))
          = (∑ t ∈ Finset.Icc 1 k, (1 : ℝ) / Real.sqrt t) + 1 / Real.sqrt ((k : ℝ) + 1) := by
              push_cast; rfl
        _ ≤ (2 * Real.sqrt k - 1) + 1 / Real.sqrt ((k : ℝ) + 1) := by gcongr
        _ ≤ 2 * Real.sqrt ((k : ℝ) + 1) - 1 := hstep
        _ = 2 * Real.sqrt (↑(k + 1)) - 1 := by push_cast; rfl

/-- Zero-indexed `Fin T` variant of `sum_one_div_sqrt_le`. -/
theorem sum_one_div_sqrt_fin_le (T : ℕ) (hT : 1 ≤ T) :
    (∑ t : Fin T, (1 : ℝ) / Real.sqrt ((t : ℝ) + 1)) ≤ 2 * Real.sqrt T - 1 := by
  have heq : (∑ t : Fin T, (1 : ℝ) / Real.sqrt ((t : ℝ) + 1)) =
      ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / Real.sqrt t := by
    rw [Fin.sum_univ_eq_sum_range (fun t ↦ (1 : ℝ) / Real.sqrt ((t : ℝ) + 1))]
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      exact Finset.mem_Icc.2 ⟨Nat.succ_pos k, hk⟩
    · intro k₁ _ k₂ _ h
      omega
    · intro m hm
      rw [Finset.mem_Icc] at hm
      exact ⟨m - 1, Finset.mem_range.2 (by omega), by omega⟩
    · intro k _
      push_cast
      rfl
  rw [heq]
  exact sum_one_div_sqrt_le T hT

/-- **Exponential moments (`lem:exp-moments`)**: for `s ~ Exp(λ)` with `λ > 0`,
`E[s ^ n] = n! / λ ^ n` for every `n : ℕ`. -/
theorem expMeasure_moment_eq {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    ∫ s : ℝ, s ^ n ∂(expMeasure lam) = (Nat.factorial n : ℝ) / lam ^ n :=
  TauCeti.Probability.integral_pow_expMeasure hlam n

/-- **Coordinatewise variance bound (`lem:coordinate-variance`)**: if coordinatewise errors
`ε_t` have zero cross-step covariance `E[ε_{s,i} ε_{t,i}] = 0` for `s < t` and bounded second
moment `E[ε_{t,i}^2] ≤ σ_i^2`, then `E[‖∑_t ε_t‖_1] ≤ √T ∑_i σ_i`. -/
theorem expect_l1Norm_sum_martingale_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d T : ℕ}
    (eps : Fin T → Ω → EuclideanSpace ℝ (Fin d)) (σ : Fin d → ℝ) (hσ : ∀ i, 0 ≤ σ i)
    (hmeas : ∀ t, Integrable (eps t) P)
    (hsq_int : ∀ t i, Integrable (fun ω ↦ (eps t ω i) ^ 2) P)
    (hmul_int : ∀ s t i, s < t → Integrable (fun ω ↦ eps s ω i * eps t ω i) P)
    (hvar : ∀ t i, ∫ ω, (eps t ω i) ^ 2 ∂P ≤ (σ i) ^ 2)
    (horth : ∀ s t i, s < t → ∫ ω, eps s ω i * eps t ω i ∂P = 0) :
    ∫ ω, Convex.lpNorm 1 (∑ t : Fin T, eps t ω) ∂P ≤ Real.sqrt T * ∑ i : Fin d, σ i := by
  have hint_coord : ∀ t : Fin T, ∀ i : Fin d, Integrable (fun ω ↦ eps t ω i) P := fun t i ↦
    (integrable_piLp_iff (q := 2)).1 (hmeas t) i
  have hint_sum : ∀ i : Fin d, Integrable (fun ω ↦ |∑ t : Fin T, eps t ω i|) P := fun i ↦
    (integrable_finsetSum Finset.univ fun t _ ↦ hint_coord t i).abs
  have heq_l1 : (fun ω ↦ Convex.lpNorm 1 (∑ t : Fin T, eps t ω)) =
      fun ω ↦ ∑ i : Fin d, |∑ t : Fin T, eps t ω i| := by
    ext ω
    rw [Convex.lpNorm_one_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Finset.sum_apply]
  rw [heq_l1, integral_finsetSum Finset.univ fun i _ ↦ hint_sum i, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set S : Ω → ℝ := fun ω ↦ ∑ t : Fin T, eps t ω i
  have hS_int : Integrable (fun ω ↦ |S ω|) P := hint_sum i
  have hS_sq_eq : (fun ω ↦ (S ω) ^ 2) =
      fun ω ↦ ∑ s : Fin T, ∑ t : Fin T, eps s ω i * eps t ω i := by
    ext ω
    simp only [S, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have hterm_int : ∀ s t : Fin T, Integrable (fun ω ↦ eps s ω i * eps t ω i) P := by
    intro s t
    rcases lt_trichotomy s t with hst | rfl | hts
    · exact hmul_int s t i hst
    · simpa only [sq] using hsq_int s i
    · have heq' : (fun ω ↦ eps s ω i * eps t ω i) = fun ω ↦ eps t ω i * eps s ω i := by
        ext ω; ring
      rw [heq']
      exact hmul_int t s i hts
  have hS_sq_int : Integrable (fun ω ↦ (S ω) ^ 2) P := by
    rw [hS_sq_eq]
    exact integrable_finsetSum Finset.univ fun s _ ↦
      integrable_finsetSum Finset.univ fun t _ ↦ hterm_int s t
  have hS_sq_val : ∫ ω, (S ω) ^ 2 ∂P = ∑ t : Fin T, ∫ ω, (eps t ω i) ^ 2 ∂P := by
    rw [hS_sq_eq, integral_finsetSum Finset.univ fun s _ ↦
      integrable_finsetSum Finset.univ fun t _ ↦ hterm_int s t]
    simp_rw [integral_finsetSum Finset.univ fun t _ ↦ hterm_int _ t]
    have hdiag : ∀ s : Fin T, (∑ t : Fin T, ∫ ω, eps s ω i * eps t ω i ∂P) =
        ∫ ω, (eps s ω i) ^ 2 ∂P := fun s ↦ by
      rw [Finset.sum_eq_single s]
      · simp only [sq]
      · intro t _ hts
        rcases lt_or_gt_of_ne hts with hlt | hgt
        · have heq' : (fun ω ↦ eps s ω i * eps t ω i) = fun ω ↦ eps t ω i * eps s ω i := by
            ext ω; ring
          rw [heq']
          exact horth t s i hlt
        · exact horth s t i hgt
      · simp
    simp_rw [hdiag]
  have hvar_sum : ∫ ω, (S ω) ^ 2 ∂P ≤ (T : ℝ) * (σ i) ^ 2 := by
    rw [hS_sq_val]
    calc (∑ t : Fin T, ∫ ω, (eps t ω i) ^ 2 ∂P)
        ≤ ∑ _t : Fin T, (σ i) ^ 2 := Finset.sum_le_sum fun t _ ↦ hvar t i
      _ = (T : ℝ) * (σ i) ^ 2 := by simp
  set m : ℝ := ∫ ω, |S ω| ∂P
  have hm_sq : m ^ 2 ≤ ∫ ω, (S ω) ^ 2 ∂P := by
    have hnn : 0 ≤ ∫ ω, ((S ω) ^ 2 - 2 * m * |S ω| + m ^ 2) ∂P :=
      integral_nonneg fun ω ↦ by
        simp only [Pi.zero_apply]
        nlinarith [sq_abs (S ω), sq_nonneg (|S ω| - m)]
    rw [integral_add (f := fun ω ↦ (S ω) ^ 2 - 2 * m * |S ω|) (g := fun _ ↦ m ^ 2)
          (hS_sq_int.sub (hS_int.const_mul (2 * m))) (integrable_const (m ^ 2)),
      integral_sub hS_sq_int (hS_int.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, one_smul] at hnn
    change 0 ≤ ∫ ω, (S ω) ^ 2 ∂P - 2 * m * m + m ^ 2 at hnn
    linarith
  have hm2 : m ^ 2 ≤ (Real.sqrt T * σ i) ^ 2 := by
    calc m ^ 2 ≤ ∫ ω, (S ω) ^ 2 ∂P := hm_sq
      _ ≤ (T : ℝ) * (σ i) ^ 2 := hvar_sum
      _ = (Real.sqrt T * σ i) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg T)]
  exact (abs_le_of_sq_le_sq' hm2 (mul_nonneg (Real.sqrt_nonneg T) (hσ i))).2

/-- Filtration-based version of `expect_l1Norm_sum_martingale_le`: derives cross-step
orthogonality automatically from a martingale difference property with respect to `ℱ`. -/
theorem expect_l1Norm_sum_martingale_le_of_condExp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {d T : ℕ}
    (ℱ : Fin T → MeasurableSpace Ω) (hℱ_le : ∀ t, ℱ t ≤ mΩ)
    (eps : Fin T → Ω → EuclideanSpace ℝ (Fin d)) (σ : Fin d → ℝ) (hσ : ∀ i, 0 ≤ σ i)
    (hmeas : ∀ t, Integrable (eps t) P)
    (hsq_int : ∀ t i, Integrable (fun ω ↦ (eps t ω i) ^ 2) P)
    (hadapt : ∀ s t i, s < t → AEStronglyMeasurable[ℱ t] (fun ω ↦ eps s ω i) P)
    (hmart : ∀ t i, P[fun ω ↦ eps t ω i | ℱ t] =ᵐ[P] 0)
    (hvar : ∀ t i, ∫ ω, (eps t ω i) ^ 2 ∂P ≤ (σ i) ^ 2) :
    ∫ ω, Convex.lpNorm 1 (∑ t : Fin T, eps t ω) ∂P ≤ Real.sqrt T * ∑ i : Fin d, σ i := by
  have hmul_int : ∀ s t i, s < t → Integrable (fun ω ↦ eps s ω i * eps t ω i) P := by
    intro s t i _
    have hs := (integrable_piLp_iff (q := 2)).1 (hmeas s) i
    have ht := (integrable_piLp_iff (q := 2)).1 (hmeas t) i
    have hsm : AEStronglyMeasurable (fun ω ↦ eps s ω i * eps t ω i) P :=
      hs.aestronglyMeasurable.mul ht.aestronglyMeasurable
    refine ((hsq_int s i).add (hsq_int t i)).mono hsm (ae_of_all P fun ω ↦ ?_)
    have hnn : 0 ≤ (eps s ω i) ^ 2 + (eps t ω i) ^ 2 := by positivity
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg hnn]
    nlinarith [sq_nonneg (|eps s ω i| - |eps t ω i|), abs_mul (eps s ω i) (eps t ω i),
      sq_abs (eps s ω i), sq_abs (eps t ω i)]
  refine expect_l1Norm_sum_martingale_le eps σ hσ hmeas hsq_int hmul_int hvar fun s t i hst ↦ ?_
  have hpull := MeasureTheory.condExp_mul_of_aestronglyMeasurable_left (hadapt s t i hst)
    (hmul_int s t i hst) ((integrable_piLp_iff (q := 2)).1 (hmeas t) i)
  rw [← integral_condExp (hℱ_le t)]
  have hzero : (P[fun ω ↦ eps s ω i * eps t ω i | ℱ t]) =ᵐ[P] 0 := by
    filter_upwards [hpull, hmart t i] with ω h1 h2
    change (P[fun ω ↦ eps s ω i * eps t ω i | ℱ t]) ω = 0
    have h1' : P[fun ω ↦ eps s ω i * eps t ω i | ℱ t] ω =
        eps s ω i * (P[fun ω ↦ eps t ω i | ℱ t]) ω := h1
    rw [h1', h2, Pi.zero_apply, mul_zero]
  rw [integral_congr_ae hzero]
  simp

end TechnicalLemmas

end Papers.arxiv_2604_15416

end
