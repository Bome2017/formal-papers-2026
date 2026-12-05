module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Arathoon, Gavin Ball, Matthew D.
   Kvalheim, "The Maxwell Conjecture is False", arXiv:2607.27197 (v1),
   https://arxiv.org/abs/2607.27197. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27197.AnalyticTaylor

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Calculus.ContDiff.Bounds

/-!
# Axial Potential Expansion, Lemma 1, and Remark 3 Rescaled Convergence

This module establishes the real-analytic expansion of the axial pair potential `V_±^ε`, proves
Lemma 1 (`\label{lem:convergence}`, including its Remark 1 `c₅`-generalization and uniform
`C^k(K)` estimate), and proves the general rescaled pair convergence and off-zero `C^k(K)` decay
theorems of Remark 3.

## Main declarations

* `Papers.arxiv_2607_27197.axialF`, `Papers.arxiv_2607_27197.axialTaylorOpen`,
  `Papers.arxiv_2607_27197.exists_analyticOnNhd_axialF_expansion`,
  `Papers.arxiv_2607_27197.axialPotentialWith_eq_axialF`, and
  `Papers.arxiv_2607_27197.axialPotential_order4_isBigO`: axial pair Taylor expansions.
* `Papers.arxiv_2607_27197.exists_analyticOnNhd_deformedPotentialWithC5_eq`,
  `Papers.arxiv_2607_27197.exists_analyticOnNhd_deformedPotential_eq`,
  `Papers.arxiv_2607_27197.deformedPotentialWithC5_cK_bound`, and
  `Papers.arxiv_2607_27197.deformedPotential_cK_bound`: Lemma 1 analytic expansion
  `Φ_ε(X) = Φ₀(X) + ε² Ψ(ε², X)` and uniform `C^k(K)` convergence.
* `Papers.arxiv_2607_27197.exists_analyticOnNhd_rescaled_pair_expansion` and
  `Papers.arxiv_2607_27197.axialPotentialWith_cK_tendsto_zero_off_zero`: Remark 3 analytic
  convergence and `C^k(K)` decay away from `0`.

## Source correspondence

* `counterexample.tex` (Section 2, L158–170, Lemma 1
  `\label{lem:convergence}` at L186–229, Remark 1 at L269–271, Remark 3 `\label{eq:Upotential}`
  at L327–341).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_27197

open Filter Function InnerProductSpace Metric Set Topology
open scoped RealInnerProductSpace

/-! #### 4.2 Axial potential rescaled expansion -/

/-- Rescaled difference function `F(ε, X) = (V_±^ε(ε² X) - V_±^ε(0)) / (q_ε / ε)`. -/
noncomputable def axialF (ε : ℝ) (X : R3) : ℝ :=
  (Real.sqrt (1 - 2 * ε * X 2 + ε ^ 2 * ‖X‖ ^ 2))⁻¹ +
    (Real.sqrt (1 + 2 * ε * X 2 + ε ^ 2 * ‖X‖ ^ 2))⁻¹ - 2

lemma axialF_def (ε : ℝ) (X : R3) :
    axialF ε X =
      (Real.sqrt (1 - 2 * ε * X 2 + ε ^ 2 * ‖X‖ ^ 2))⁻¹ +
        (Real.sqrt (1 + 2 * ε * X 2 + ε ^ 2 * ‖X‖ ^ 2))⁻¹ - 2 := by
  unfold axialF; rfl

/-- Open neighborhood of `{0} ×ˢ univ` on which the even-in-`ε` representative `axialFEven`
of `axialF` is real-analytic. -/
def axialTaylorOpen : Set (ℝ × R3) :=
  {p : ℝ × R3 | |p.1| * (1 + ‖p.2‖ ^ 2) < (1 / 16 : ℝ)}

lemma axialTaylorOpen_def :
    axialTaylorOpen = {p : ℝ × R3 | |p.1| * (1 + ‖p.2‖ ^ 2) < (1 / 16 : ℝ)} := by
  unfold axialTaylorOpen; rfl

@[simp]
lemma mem_axialTaylorOpen_iff {p : ℝ × R3} :
    p ∈ axialTaylorOpen ↔ |p.1| * (1 + ‖p.2‖ ^ 2) < (1 / 16 : ℝ) := by
  rw [axialTaylorOpen_def]; rfl

/-- `axialTaylorOpen` is open in `ℝ × R3`. -/
theorem isOpen_axialTaylorOpen : IsOpen axialTaylorOpen :=
  isOpen_lt (continuous_fst.abs.mul (continuous_const.add (continuous_snd.norm.pow 2)))
    continuous_const

/-- `(0, 0)` belongs to `axialTaylorOpen`. -/
theorem zero_mem_axialTaylorOpen : (0 : ℝ × R3) ∈ axialTaylorOpen := by
  simp [axialTaylorOpen_def]

/-- Every point `(0, X)` belongs to `axialTaylorOpen`. -/
theorem zero_fst_mem_axialTaylorOpen (X : R3) : (0, X) ∈ axialTaylorOpen := by
  simp [axialTaylorOpen_def]

/-- Even-in-`ε` real-analytic representative `axialFEven(t, X)` agreeing with `axialF ε X`
at `t = ε²`. -/
noncomputable def axialFEven (t : ℝ) (X : R3) : ℝ :=
  Real.sqrt
      (2 * (1 + t * ‖X‖ ^ 2) / ((1 + t * ‖X‖ ^ 2) ^ 2 - 4 * t * X 2 ^ 2) +
        2 / Real.sqrt ((1 + t * ‖X‖ ^ 2) ^ 2 - 4 * t * X 2 ^ 2)) - 2

lemma axialFEven_def (t : ℝ) (X : R3) :
    axialFEven t X =
      Real.sqrt
          (2 * (1 + t * ‖X‖ ^ 2) / ((1 + t * ‖X‖ ^ 2) ^ 2 - 4 * t * X 2 ^ 2) +
            2 / Real.sqrt ((1 + t * ‖X‖ ^ 2) ^ 2 - 4 * t * X 2 ^ 2)) - 2 := by
  unfold axialFEven; rfl

private lemma axialTaylorOpen_bounds {t : ℝ} {X : R3} (hp : (t, X) ∈ axialTaylorOpen) :
    (15 / 16 : ℝ) < 1 + t * ‖X‖ ^ 2 ∧
      (161 / 256 : ℝ) < (1 + t * ‖X‖ ^ 2) ^ 2 - 4 * t * X 2 ^ 2 ∧
      0 < 2 * (1 + t * ‖X‖ ^ 2) / ((1 + t * ‖X‖ ^ 2) ^ 2 - 4 * t * X 2 ^ 2) +
        2 / Real.sqrt ((1 + t * ‖X‖ ^ 2) ^ 2 - 4 * t * X 2 ^ 2) := by
  rw [mem_axialTaylorOpen_iff] at hp
  have hn2 : 0 ≤ ‖X‖ ^ 2 := sq_nonneg ‖X‖
  have htn : |t * ‖X‖ ^ 2| < (1 / 16 : ℝ) := by
    rw [abs_mul, abs_of_nonneg hn2]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)) hp
  have hA : (15 / 16 : ℝ) < 1 + t * ‖X‖ ^ 2 := by linarith [(abs_lt.1 htn).1]
  have hx2_le : X 2 ^ 2 ≤ ‖X‖ ^ 2 := by
    rw [r3_norm_sq X]
    linarith [sq_nonneg (X 0), sq_nonneg (X 1)]
  have htz : |t * X 2 ^ 2| < (1 / 16 : ℝ) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (X 2))]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx2_le (abs_nonneg t)) (by
      rwa [abs_mul, abs_of_nonneg hn2] at htn)
  have hD : (161 / 256 : ℝ) < (1 + t * ‖X‖ ^ 2) ^ 2 - 4 * t * X 2 ^ 2 := by
    have hAsq : (225 / 256 : ℝ) < (1 + t * ‖X‖ ^ 2) ^ 2 := by nlinarith
    linarith [(abs_lt.1 htz).2]
  have hD_pos : 0 < (1 + t * ‖X‖ ^ 2) ^ 2 - 4 * t * X 2 ^ 2 := by linarith
  have hB : 0 < 2 * (1 + t * ‖X‖ ^ 2) / ((1 + t * ‖X‖ ^ 2) ^ 2 - 4 * t * X 2 ^ 2) +
      2 / Real.sqrt ((1 + t * ‖X‖ ^ 2) ^ 2 - 4 * t * X 2 ^ 2) :=
    add_pos (div_pos (by linarith) hD_pos) (div_pos (by norm_num) (Real.sqrt_pos.2 hD_pos))
  exact ⟨hA, hD, hB⟩

/-- `axialFEven` is jointly real-analytic on `axialTaylorOpen`. -/
theorem analyticOnNhd_axialFEven :
    AnalyticOnNhd ℝ (fun p : ℝ × R3 ↦ axialFEven p.1 p.2) axialTaylorOpen := by
  let A : ℝ × R3 → ℝ := fun p ↦ 1 + p.1 * ‖p.2‖ ^ 2
  let D : ℝ × R3 → ℝ := fun p ↦ A p ^ 2 - 4 * p.1 * (p.2 2) ^ 2
  let B : ℝ × R3 → ℝ := fun p ↦ 2 * A p / D p + 2 * (Real.sqrt (D p))⁻¹
  have hA_an : AnalyticOnNhd ℝ A Set.univ :=
    analyticOnNhd_const.add (analyticOnNhd_prod_fst_real.mul analyticOnNhd_prod_norm_sq)
  have hD_an : AnalyticOnNhd ℝ D Set.univ :=
    (hA_an.pow 2).sub
      ((analyticOnNhd_const.mul analyticOnNhd_prod_fst_real).mul
        ((analyticOnNhd_prod_coord 2).pow 2))
  intro p hp
  obtain ⟨_, hD_gt, hB_pos⟩ := axialTaylorOpen_bounds hp
  have hD_pos : 0 < D p := by linarith
  have hinv_an : AnalyticAt ℝ (fun q : ℝ × R3 ↦ (Real.sqrt (D q))⁻¹) p :=
    (analyticAt_inv_sqrt hD_pos).comp (hD_an p trivial)
  have hB_an : AnalyticAt ℝ B p :=
    ((analyticAt_const.mul (hA_an p trivial)).div (hD_an p trivial) hD_pos.ne').add
      (analyticAt_const.mul hinv_an)
  have hB_pos' : 0 < B p := by simpa only [B, div_eq_mul_inv] using hB_pos
  have han : AnalyticAt ℝ (fun q : ℝ × R3 ↦ Real.sqrt (B q) - 2) p :=
    ((analyticAt_sqrt hB_pos').comp hB_an).sub analyticAt_const
  refine han.congr (Filter.Eventually.of_forall fun q ↦ ?_)
  simp only [axialFEven_def, B, D, A, div_eq_mul_inv]

/-- On `axialTaylorOpen`, `axialFEven (ε ^ 2) X = axialF ε X`. -/
theorem axialFEven_sq_eq_axialF {ε : ℝ} {X : R3} (hp : (ε ^ 2, X) ∈ axialTaylorOpen) :
    axialFEven (ε ^ 2) X = axialF ε X := by
  have hp' := hp
  rw [mem_axialTaylorOpen_iff, abs_of_nonneg (sq_nonneg ε)] at hp'
  have hx2_le : X 2 ^ 2 ≤ ‖X‖ ^ 2 := by
    rw [r3_norm_sq X]; linarith [sq_nonneg (X 0), sq_nonneg (X 1)]
  have h2ez_sq : (2 * ε * X 2) ^ 2 < (1 / 4 : ℝ) := by
    calc (2 * ε * X 2) ^ 2 = 4 * (ε ^ 2 * X 2 ^ 2) := by ring
      _ ≤ 4 * (ε ^ 2 * (1 + ‖X‖ ^ 2)) := by
          gcongr; linarith [sq_nonneg (X 2)]
      _ < 4 * (1 / 16 : ℝ) := by linarith
      _ = 1 / 4 := by norm_num
  have h2ez_abs : |2 * ε * X 2| < (1 / 2 : ℝ) := by
    nlinarith [abs_nonneg (2 * ε * X 2), sq_abs (2 * ε * X 2)]
  let u : ℝ := 1 - 2 * ε * X 2 + ε ^ 2 * ‖X‖ ^ 2
  let v : ℝ := 1 + 2 * ε * X 2 + ε ^ 2 * ‖X‖ ^ 2
  have hu : 0 < u := by linarith [(abs_lt.1 h2ez_abs).2, mul_nonneg (sq_nonneg ε) (sq_nonneg ‖X‖)]
  have hv : 0 < v := by linarith [(abs_lt.1 h2ez_abs).1, mul_nonneg (sq_nonneg ε) (sq_nonneg ‖X‖)]
  have huv_mul : u * v = (1 + ε ^ 2 * ‖X‖ ^ 2) ^ 2 - 4 * ε ^ 2 * X 2 ^ 2 := by
    simp only [u, v]; ring
  have huv_add : u + v = 2 * (1 + ε ^ 2 * ‖X‖ ^ 2) := by
    simp only [u, v]; ring
  have hsq : ((Real.sqrt u)⁻¹ + (Real.sqrt v)⁻¹) ^ 2 =
      2 * (1 + ε ^ 2 * ‖X‖ ^ 2) / ((1 + ε ^ 2 * ‖X‖ ^ 2) ^ 2 - 4 * ε ^ 2 * X 2 ^ 2) +
        2 / Real.sqrt ((1 + ε ^ 2 * ‖X‖ ^ 2) ^ 2 - 4 * ε ^ 2 * X 2 ^ 2) := by
    have hsu : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
    have hsv : 0 < Real.sqrt v := Real.sqrt_pos.2 hv
    calc ((Real.sqrt u)⁻¹ + (Real.sqrt v)⁻¹) ^ 2
        = (Real.sqrt u ^ 2)⁻¹ + (Real.sqrt v ^ 2)⁻¹ + 2 / (Real.sqrt u * Real.sqrt v) := by
            ring
      _ = u⁻¹ + v⁻¹ + 2 / Real.sqrt (u * v) := by
            rw [Real.sq_sqrt hu.le, Real.sq_sqrt hv.le, Real.sqrt_mul hu.le]
      _ = (u + v) / (u * v) + 2 / Real.sqrt (u * v) := by
            congr 1; field_simp [hu.ne', hv.ne']; ring
      _ = _ := by rw [huv_add, huv_mul]
  rw [axialFEven_def, axialF_def, ← hsq, Real.sqrt_sq (by positivity)]

/-- Any `(ε ^ 2, X) ∈ axialTaylorOpen` with `ε ≠ 0` avoids both axial charge points. -/
theorem axialTaylorOpen_ne_axialPoint {ε : ℝ} {X : R3} (hε : ε ≠ 0)
    (hp : (ε ^ 2, X) ∈ axialTaylorOpen) (j : Fin 2) :
    ε ^ 2 • X ≠ axialPoint ε j := by
  rw [mem_axialTaylorOpen_iff, abs_of_nonneg (sq_nonneg ε)] at hp
  have hx2_le : X 2 ^ 2 ≤ ‖X‖ ^ 2 := by
    rw [r3_norm_sq X]; linarith [sq_nonneg (X 0), sq_nonneg (X 1)]
  have hez : (ε * X 2) ^ 2 < 1 / 16 := by
    calc (ε * X 2) ^ 2 = ε ^ 2 * X 2 ^ 2 := by ring
      _ ≤ ε ^ 2 * (1 + ‖X‖ ^ 2) := by gcongr; linarith
      _ < 1 / 16 := hp
  have hez_abs : |ε * X 2| < 1 := by nlinarith [abs_nonneg (ε * X 2), sq_abs (ε * X 2)]
  intro h
  fin_cases j
  · change ε ^ 2 • X = axialPoint ε 0 at h
    have h2 := congrArg (fun v : R3 ↦ v 2) h
    simp only [PiLp.smul_apply, smul_eq_mul, axialPoint_zero, vec3_apply_two] at h2
    have hmul : |ε| * |ε * X 2| = |ε| := by
      calc |ε| * |ε * X 2| = |ε ^ 2 * X 2| := by rw [← abs_mul]; ring_nf
        _ = |ε| := by rw [h2]
    have hlt : |ε| * |ε * X 2| < |ε| * 1 := mul_lt_mul_of_pos_left hez_abs (abs_pos.2 hε)
    linarith
  · change ε ^ 2 • X = axialPoint ε 1 at h
    have h2 := congrArg (fun v : R3 ↦ v 2) h
    simp only [PiLp.smul_apply, smul_eq_mul, axialPoint_one, vec3_apply_two] at h2
    have hmul : |ε| * |ε * X 2| = |ε| := by
      calc |ε| * |ε * X 2| = |ε ^ 2 * X 2| := by rw [← abs_mul]; ring_nf
        _ = |-ε| := by rw [h2]
        _ = |ε| := abs_neg ε
    have hlt : |ε| * |ε * X 2| < |ε| * 1 := mul_lt_mul_of_pos_left hez_abs (abs_pos.2 hε)
    linarith

private noncomputable def axialPolyRem (ε z n : ℝ) : ℝ :=
  -(5 / 8 : ℝ) * n ^ 3 + (105 / 8 : ℝ) * z ^ 2 * n ^ 2 + (35 / 64 : ℝ) * ε ^ 2 * n ^ 4 -
    (315 / 8 : ℝ) * z ^ 4 * n - (315 / 16 : ℝ) * ε ^ 2 * z ^ 2 * n ^ 3 -
    (63 / 128 : ℝ) * ε ^ 4 * n ^ 5

private lemma sum_invSqrtTaylorPoly5_axial (ε : ℝ) (X : R3) :
    invSqrtTaylorPoly5 (-2 * ε * X 2 + ε ^ 2 * ‖X‖ ^ 2) +
      invSqrtTaylorPoly5 (2 * ε * X 2 + ε ^ 2 * ‖X‖ ^ 2) - 2 =
      -ε ^ 2 * harmonicH2 X + (1 / 4 : ℝ) * ε ^ 4 * harmonicH4 X +
        ε ^ 6 * axialPolyRem ε (X 2) (‖X‖ ^ 2) := by
  rw [invSqrtTaylorPoly5_def, invSqrtTaylorPoly5_def, axialPolyRem,
    harmonicH2_def, harmonicH4_def, r3_norm_sq X]
  ring

/-- Order-3 analytic Taylor factorization of `axialFEven` on `axialTaylorOpen`, and induced
order-6 expansion of `axialF ε X`. -/
theorem exists_analyticOnNhd_axialF_expansion :
    ∃ Rpm : ℝ × R3 → ℝ, AnalyticOnNhd ℝ Rpm axialTaylorOpen ∧
      (∀ p ∈ axialTaylorOpen, axialFEven p.1 p.2 =
        -p.1 * harmonicH2 p.2 + (1 / 4 : ℝ) * p.1 ^ 2 * harmonicH4 p.2 + p.1 ^ 3 * Rpm p) ∧
      ∀ {ε : ℝ} {X : R3}, (ε ^ 2, X) ∈ axialTaylorOpen →
        axialF ε X = -ε ^ 2 * harmonicH2 X + (1 / 4 : ℝ) * ε ^ 4 * harmonicH4 X +
          ε ^ 6 * Rpm (ε ^ 2, X) := by
  obtain ⟨R5, hR5_an, hR5_eq⟩ := exists_analyticOnNhd_inv_sqrt_one_add_order5
  let G : ℝ × R3 → ℝ := fun p ↦
    axialFEven p.1 p.2 - (-p.1 * harmonicH2 p.2 + (1 / 4 : ℝ) * p.1 ^ 2 * harmonicH4 p.2)
  have hG_an : AnalyticOnNhd ℝ G axialTaylorOpen := by
    refine analyticOnNhd_axialFEven.sub ?_
    intro p _
    have hf := analyticOnNhd_prod_fst_real p trivial
    have hh2 := (analyticOnNhd_harmonicH2 p.2 trivial).comp_of_eq analyticAt_snd rfl
    have hh4 := (analyticOnNhd_harmonicH4 p.2 trivial).comp_of_eq analyticAt_snd rfl
    exact ((hf.neg.mul hh2).add ((analyticAt_const.mul (hf.pow 2)).mul hh4))
  have hord : ∀ X : R3, (3 : ℕ∞) ≤ analyticOrderAt (fun τ : ℝ ↦ G (τ, X)) 0 := by
    intro X
    let g : ℝ → ℝ := fun τ ↦ G (τ, X)
    have hg : AnalyticAt ℝ g 0 :=
      (hG_an (0, X) (zero_fst_mem_axialTaylorOpen X)).comp_of_eq
        (analyticAt_id.prod analyticAt_const) rfl
    have hg2 : AnalyticAt ℝ (fun ε : ℝ ↦ g (ε ^ 2)) 0 :=
      hg.comp_of_eq (analyticAt_id.pow 2) (by norm_num)
    let rem : ℝ → ℝ := fun ε ↦
      axialPolyRem ε (X 2) (‖X‖ ^ 2) +
        (-2 * X 2 + ε * ‖X‖ ^ 2) ^ 6 * R5 (-2 * ε * X 2 + ε ^ 2 * ‖X‖ ^ 2) +
        (2 * X 2 + ε * ‖X‖ ^ 2) ^ 6 * R5 (2 * ε * X 2 + ε ^ 2 * ‖X‖ ^ 2)
    have hrem_cont : ContinuousAt rem 0 := by
      have hu1 : ContinuousAt (fun ε : ℝ ↦ -2 * ε * X 2 + ε ^ 2 * ‖X‖ ^ 2) 0 := by fun_prop
      have hu2 : ContinuousAt (fun ε : ℝ ↦ 2 * ε * X 2 + ε ^ 2 * ‖X‖ ^ 2) 0 := by fun_prop
      have hr1 : ContinuousAt (fun ε : ℝ ↦ R5 (-2 * ε * X 2 + ε ^ 2 * ‖X‖ ^ 2)) 0 :=
        (hR5_an 0 (by norm_num)).continuousAt.comp_of_eq hu1 (by norm_num)
      have hr2 : ContinuousAt (fun ε : ℝ ↦ R5 (2 * ε * X 2 + ε ^ 2 * ‖X‖ ^ 2)) 0 :=
        (hR5_an 0 (by norm_num)).continuousAt.comp_of_eq hu2 (by norm_num)
      have hpoly : ContinuousAt (fun ε : ℝ ↦ axialPolyRem ε (X 2) (‖X‖ ^ 2)) 0 := by
        simp only [axialPolyRem]; fun_prop
      exact (hpoly.add (((by fun_prop :
        ContinuousAt (fun ε : ℝ ↦ (-2 * X 2 + ε * ‖X‖ ^ 2) ^ 6) 0).mul hr1))).add
        (((by fun_prop :
          ContinuousAt (fun ε : ℝ ↦ (2 * X 2 + ε * ‖X‖ ^ 2) ^ 6) 0).mul hr2))
    have hmem0 : ((0 : ℝ) ^ 2, X) ∈ axialTaylorOpen := by
      simpa only [zero_pow (by norm_num : 2 ≠ 0)] using zero_fst_mem_axialTaylorOpen X
    have hev_mem : ∀ᶠ ε : ℝ in 𝓝 0, (ε ^ 2, X) ∈ axialTaylorOpen :=
      ((continuous_pow 2).prodMk continuous_const).continuousAt.eventually
        (isOpen_axialTaylorOpen.mem_nhds hmem0)
    have hev_bd : ∀ᶠ ε : ℝ in 𝓝 0, |rem ε| ≤ |rem 0| + 1 := by
      have hlt : ∀ᶠ ε : ℝ in 𝓝 0, ‖rem ε‖ < ‖rem 0‖ + 1 :=
        hrem_cont.norm.eventually (gt_mem_nhds (by linarith))
      exact hlt.mono fun ε hε ↦ (by simpa only [Real.norm_eq_abs] using hε.le)
    have hbigO : (fun ε : ℝ ↦ g (ε ^ 2)) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 6 := by
      refine Asymptotics.IsBigO.of_bound (|rem 0| + 1) ?_
      filter_upwards [hev_mem, hev_bd] with ε hmem hbd
      have hge : g (ε ^ 2) = ε ^ 6 * rem ε := by
        simp only [g, G]
        rw [axialFEven_sq_eq_axialF hmem, axialF_def]
        have h1m : 1 - 2 * ε * X 2 + ε ^ 2 * ‖X‖ ^ 2 =
            1 + (-2 * ε * X 2 + ε ^ 2 * ‖X‖ ^ 2) := by ring
        have h1p : 1 + 2 * ε * X 2 + ε ^ 2 * ‖X‖ ^ 2 =
            1 + (2 * ε * X 2 + ε ^ 2 * ‖X‖ ^ 2) := by ring
        rw [h1m, h1p, hR5_eq, hR5_eq]
        have hsum : (invSqrtTaylorPoly5 (-2 * ε * X 2 + ε ^ 2 * ‖X‖ ^ 2) +
            (-2 * ε * X 2 + ε ^ 2 * ‖X‖ ^ 2) ^ 6 * R5 (-2 * ε * X 2 + ε ^ 2 * ‖X‖ ^ 2)) +
            (invSqrtTaylorPoly5 (2 * ε * X 2 + ε ^ 2 * ‖X‖ ^ 2) +
            (2 * ε * X 2 + ε ^ 2 * ‖X‖ ^ 2) ^ 6 * R5 (2 * ε * X 2 + ε ^ 2 * ‖X‖ ^ 2)) - 2 -
            (-(ε ^ 2) * harmonicH2 X + (1 / 4 : ℝ) * (ε ^ 2) ^ 2 * harmonicH4 X) =
            (invSqrtTaylorPoly5 (-2 * ε * X 2 + ε ^ 2 * ‖X‖ ^ 2) +
              invSqrtTaylorPoly5 (2 * ε * X 2 + ε ^ 2 * ‖X‖ ^ 2) - 2 -
              (-ε ^ 2 * harmonicH2 X + (1 / 4 : ℝ) * ε ^ 4 * harmonicH4 X)) +
              (-2 * ε * X 2 + ε ^ 2 * ‖X‖ ^ 2) ^ 6 * R5 (-2 * ε * X 2 + ε ^ 2 * ‖X‖ ^ 2) +
              (2 * ε * X 2 + ε ^ 2 * ‖X‖ ^ 2) ^ 6 * R5 (2 * ε * X 2 + ε ^ 2 * ‖X‖ ^ 2) := by
          ring
        rw [hsum, sum_invSqrtTaylorPoly5_axial]
        simp only [rem]
        ring
      rw [hge, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right hbd (abs_nonneg (ε ^ 6))
    have hle6 : (6 : ℕ∞) ≤ analyticOrderAt (fun ε : ℝ ↦ g (ε ^ 2)) 0 := by
      have h6 : analyticOrderAt (fun ε : ℝ ↦ ε ^ 6) 0 = 6 := by
        simpa only [zero_pow (by norm_num : 6 ≠ 0), sub_zero, Nat.cast_ofNat] using
          TauCeti.analyticOrderAt_pow_sub_zero_pow (𝕜 := ℝ) (m := 6) (by norm_num)
      rw [← h6]
      exact hg2.analyticOrderAt_le_of_isBigO hbigO
    rw [TauCeti.analyticOrderAt_comp_pow_zero hg (by norm_num : 0 < 2)] at hle6
    cases hgo : analyticOrderAt g 0 with
    | top => simp
    | coe m =>
      rw [hgo] at hle6
      norm_cast at hle6 ⊢
      omega
  obtain ⟨Rpm, hRpm_an, hRpm_eq⟩ :=
    exists_analyticOnNhd_pow_mul_eq isOpen_axialTaylorOpen zero_fst_mem_axialTaylorOpen hG_an 3 hord
  refine ⟨Rpm, hRpm_an, fun p _ ↦ ?_, fun {ε X} hp ↦ ?_⟩
  · have hpG := hRpm_eq p
    simp only [G] at hpG
    linarith
  · have hpG := hRpm_eq (ε ^ 2, X)
    simp only [G] at hpG
    rw [← axialFEven_sq_eq_axialF hp]
    linarith

/-- Value of `axialPotentialWith ε q` at the origin for `ε > 0`. -/
lemma axialPotentialWith_zero {ε : ℝ} (hε : 0 < ε) (q : ℝ) :
    axialPotentialWith ε q 0 = 2 * q / ε := by
  rw [axialPotentialWith_def]
  have h0 : ‖(0 : R3) - axialPoint ε 0‖ = ε := by
    rw [zero_sub, norm_neg, ← sq_eq_sq₀ (norm_nonneg _) hε.le, axialPoint_zero, norm_sq_vec3]
    ring
  have h1 : ‖(0 : R3) - axialPoint ε 1‖ = ε := by
    rw [zero_sub, norm_neg, ← sq_eq_sq₀ (norm_nonneg _) hε.le, axialPoint_one, norm_sq_vec3]
    ring
  rw [h0, h1]
  ring

/-- Exact identification of `axialPotentialWith ε q (ε ^ 2 • X) - axialPotentialWith ε q 0` with
`(q / ε) * axialF ε X` for every `ε > 0`, `q : ℝ`, and `X : R3`. -/
theorem axialPotentialWith_eq_axialF {ε : ℝ} (hε : 0 < ε) (q : ℝ) (X : R3) :
    axialPotentialWith ε q (ε ^ 2 • X) - axialPotentialWith ε q 0 = (q / ε) * axialF ε X := by
  rw [axialPotentialWith_def, axialPotentialWith_zero hε, axialF_def]
  have hn0 : ‖ε ^ 2 • X - axialPoint ε 0‖ =
      ε * Real.sqrt (1 - 2 * ε * X 2 + ε ^ 2 * ‖X‖ ^ 2) := by
    have hsq : ‖ε ^ 2 • X - axialPoint ε 0‖ ^ 2 =
        ε ^ 2 * (1 - 2 * ε * X 2 + ε ^ 2 * ‖X‖ ^ 2) := by
      rw [← vec3_eta X, smul_vec3, axialPoint_zero, vec3_sub, norm_sq_vec3, norm_sq_vec3,
        vec3_apply_two]
      ring
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le]
  have hn1 : ‖ε ^ 2 • X - axialPoint ε 1‖ =
      ε * Real.sqrt (1 + 2 * ε * X 2 + ε ^ 2 * ‖X‖ ^ 2) := by
    have hsq : ‖ε ^ 2 • X - axialPoint ε 1‖ ^ 2 =
        ε ^ 2 * (1 + 2 * ε * X 2 + ε ^ 2 * ‖X‖ ^ 2) := by
      rw [← vec3_eta X, smul_vec3, axialPoint_one, vec3_sub, norm_sq_vec3, norm_sq_vec3,
        vec3_apply_two]
      ring
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le]
  rw [hn0, hn1]
  field_simp [hε.ne']

private lemma abs_axialPolyRem_one_le {z r : ℝ} (hz : |z| ≤ r) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    |axialPolyRem 1 z (r ^ 2)| ≤ (9453 / 128 : ℝ) * r ^ 6 := by
  have hpow8 : r ^ 8 ≤ r ^ 6 := by
    have hsq1 : r ^ 2 ≤ 1 := pow_le_one₀ hr0 hr1
    calc r ^ 8 = r ^ 6 * r ^ 2 := by ring
      _ ≤ r ^ 6 * 1 := mul_le_mul_of_nonneg_left hsq1 (pow_nonneg hr0 6)
      _ = r ^ 6 := mul_one _
  have hpow10 : r ^ 10 ≤ r ^ 6 := by
    have h41 : r ^ 4 ≤ 1 := pow_le_one₀ hr0 hr1
    calc r ^ 10 = r ^ 6 * r ^ 4 := by ring
      _ ≤ r ^ 6 * 1 := mul_le_mul_of_nonneg_left h41 (pow_nonneg hr0 6)
      _ = r ^ 6 := mul_one _
  have hn6 : |(r ^ 2) ^ 3| ≤ r ^ 6 := by
    rw [abs_of_nonneg (pow_nonneg (sq_nonneg r) 3)]; ring_nf; rfl
  have hz2n2 : |z ^ 2 * (r ^ 2) ^ 2| ≤ r ^ 6 := by
    rw [abs_mul, abs_pow, abs_of_nonneg (sq_nonneg (r ^ 2))]
    exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hz 2)
      (by positivity)) (by ring_nf; rfl)
  have hn4 : |(r ^ 2) ^ 4| ≤ r ^ 8 := by
    rw [abs_of_nonneg (pow_nonneg (sq_nonneg r) 4)]; ring_nf; rfl
  have hz4n : |z ^ 4 * r ^ 2| ≤ r ^ 6 := by
    rw [abs_mul, abs_pow, abs_of_nonneg (sq_nonneg r)]
    exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hz 4)
      (by positivity)) (by ring_nf; rfl)
  have hz2n3 : |z ^ 2 * (r ^ 2) ^ 3| ≤ r ^ 8 := by
    rw [abs_mul, abs_pow, abs_of_nonneg (pow_nonneg (sq_nonneg r) 3)]
    exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hz 2)
      (by positivity)) (by ring_nf; rfl)
  have hn5 : |(r ^ 2) ^ 5| ≤ r ^ 10 := by
    rw [abs_of_nonneg (pow_nonneg (sq_nonneg r) 5)]; ring_nf; rfl
  have ht1 : |-(5 / 8 : ℝ) * (r ^ 2) ^ 3| ≤ (5 / 8 : ℝ) * r ^ 6 := by
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 8)]
    exact mul_le_mul_of_nonneg_left hn6 (by norm_num)
  have ht2 : |(105 / 8 : ℝ) * (z ^ 2 * (r ^ 2) ^ 2)| ≤ (105 / 8 : ℝ) * r ^ 6 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 105 / 8)]
    exact mul_le_mul_of_nonneg_left hz2n2 (by norm_num)
  have ht3 : |(35 / 64 : ℝ) * (r ^ 2) ^ 4| ≤ (35 / 64 : ℝ) * r ^ 6 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 35 / 64)]
    exact mul_le_mul_of_nonneg_left (hn4.trans hpow8) (by norm_num)
  have ht4 : |-(315 / 8 : ℝ) * (z ^ 4 * r ^ 2)| ≤ (315 / 8 : ℝ) * r ^ 6 := by
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 315 / 8)]
    exact mul_le_mul_of_nonneg_left hz4n (by norm_num)
  have ht5 : |-(315 / 16 : ℝ) * (z ^ 2 * (r ^ 2) ^ 3)| ≤ (315 / 16 : ℝ) * r ^ 6 := by
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 315 / 16)]
    exact mul_le_mul_of_nonneg_left (hz2n3.trans hpow8) (by norm_num)
  have ht6 : |-(63 / 128 : ℝ) * (r ^ 2) ^ 5| ≤ (63 / 128 : ℝ) * r ^ 6 := by
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 63 / 128)]
    exact mul_le_mul_of_nonneg_left (hn5.trans hpow10) (by norm_num)
  rw [axialPolyRem]
  have hexp : -(5 / 8 : ℝ) * (r ^ 2) ^ 3 + (105 / 8 : ℝ) * z ^ 2 * (r ^ 2) ^ 2 +
      (35 / 64 : ℝ) * 1 ^ 2 * (r ^ 2) ^ 4 - (315 / 8 : ℝ) * z ^ 4 * r ^ 2 -
      (315 / 16 : ℝ) * 1 ^ 2 * z ^ 2 * (r ^ 2) ^ 3 -
      (63 / 128 : ℝ) * 1 ^ 4 * (r ^ 2) ^ 5 =
      -(5 / 8 : ℝ) * (r ^ 2) ^ 3 + (105 / 8 : ℝ) * (z ^ 2 * (r ^ 2) ^ 2) +
        (35 / 64 : ℝ) * (r ^ 2) ^ 4 + (-(315 / 8 : ℝ) * (z ^ 4 * r ^ 2)) +
        (-(315 / 16 : ℝ) * (z ^ 2 * (r ^ 2) ^ 3)) +
        (-(63 / 128 : ℝ) * (r ^ 2) ^ 5) := by ring
  rw [hexp]
  linarith [abs_add_le (-(5 / 8 : ℝ) * (r ^ 2) ^ 3 +
    (105 / 8 : ℝ) * (z ^ 2 * (r ^ 2) ^ 2) + (35 / 64 : ℝ) * (r ^ 2) ^ 4 +
    (-(315 / 8 : ℝ) * (z ^ 4 * r ^ 2)) + (-(315 / 16 : ℝ) * (z ^ 2 * (r ^ 2) ^ 3)))
    (-(63 / 128 : ℝ) * (r ^ 2) ^ 5),
    abs_add_le (-(5 / 8 : ℝ) * (r ^ 2) ^ 3 +
    (105 / 8 : ℝ) * (z ^ 2 * (r ^ 2) ^ 2) + (35 / 64 : ℝ) * (r ^ 2) ^ 4 +
    (-(315 / 8 : ℝ) * (z ^ 4 * r ^ 2))) (-(315 / 16 : ℝ) * (z ^ 2 * (r ^ 2) ^ 3)),
    abs_add_le (-(5 / 8 : ℝ) * (r ^ 2) ^ 3 +
    (105 / 8 : ℝ) * (z ^ 2 * (r ^ 2) ^ 2) + (35 / 64 : ℝ) * (r ^ 2) ^ 4)
    (-(315 / 8 : ℝ) * (z ^ 4 * r ^ 2)),
    abs_add_le (-(5 / 8 : ℝ) * (r ^ 2) ^ 3 +
    (105 / 8 : ℝ) * (z ^ 2 * (r ^ 2) ^ 2)) ((35 / 64 : ℝ) * (r ^ 2) ^ 4),
    abs_add_le (-(5 / 8 : ℝ) * (r ^ 2) ^ 3) ((105 / 8 : ℝ) * (z ^ 2 * (r ^ 2) ^ 2))]

/-- Order-4 (`O(‖x‖⁶)`) Taylor expansion of `axialPotentialWith ε q x` around `0` for fixed
`ε > 0`. -/
theorem axialPotentialWith_order4_isBigO {ε : ℝ} (hε : 0 < ε) (q : ℝ) :
    (fun x : R3 ↦ axialPotentialWith ε q x -
      (2 * q / ε - (q / ε ^ 3) * harmonicH2 x + (q / (4 * ε ^ 5)) * harmonicH4 x))
      =O[𝓝 (0 : R3)] fun x : R3 ↦ ‖x‖ ^ 6 := by
  obtain ⟨R5, hR5_an, hR5_eq⟩ := exists_analyticOnNhd_inv_sqrt_one_add_order5
  have hcont : ContinuousOn R5 (Metric.closedBall (0 : ℝ) (1 / 2)) :=
    hR5_an.continuousOn.mono fun u hu ↦ by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hu
      rw [Set.mem_Ioi]
      linarith [(abs_le.1 hu).1]
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ) (1 / 2)).exists_bound_of_continuousOn hcont
  let C : ℝ := |q / ε| * ((9453 / 128 : ℝ) + 1458 * M) / ε ^ 6
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds (0 : R3) (by positivity : (0 : ℝ) < ε / 6)] with x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  let y : R3 := ε⁻¹ • x
  have hy_norm : ‖y‖ = ‖x‖ / ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hε), inv_mul_eq_div]
  have hy_lt : ‖y‖ < 1 / 6 := by
    rw [hy_norm, div_lt_iff₀ hε]
    linarith
  have hy1 : ‖y‖ ≤ 1 := by linarith [norm_nonneg y]
  have hF_eq : axialPotentialWith ε q x - (2 * q / ε) = (q / ε) * axialF 1 y := by
    rw [axialPotentialWith_def, axialF_def]
    have hy2 : y 2 = ε⁻¹ * x 2 := by simp [y]
    have hyn : ‖y‖ ^ 2 = (ε⁻¹) ^ 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
      rw [hy_norm, div_pow, r3_norm_sq x]; field_simp [hε.ne']
    have hn0 : ‖x - axialPoint ε 0‖ = ε * Real.sqrt (1 - 2 * 1 * y 2 + 1 ^ 2 * ‖y‖ ^ 2) := by
      have hsq : ‖x - axialPoint ε 0‖ ^ 2 =
          ε ^ 2 * (1 - 2 * 1 * y 2 + 1 ^ 2 * ‖y‖ ^ 2) := by
        rw [hy2, hyn, ← vec3_eta x, axialPoint_zero, vec3_sub, norm_sq_vec3]
        simp only [vec3_apply_zero, vec3_apply_one, vec3_apply_two]
        field_simp [hε.ne']
        ring
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le]
    have hn1 : ‖x - axialPoint ε 1‖ = ε * Real.sqrt (1 + 2 * 1 * y 2 + 1 ^ 2 * ‖y‖ ^ 2) := by
      have hsq : ‖x - axialPoint ε 1‖ ^ 2 =
          ε ^ 2 * (1 + 2 * 1 * y 2 + 1 ^ 2 * ‖y‖ ^ 2) := by
        rw [hy2, hyn, ← vec3_eta x, axialPoint_one, vec3_sub, norm_sq_vec3]
        simp only [vec3_apply_zero, vec3_apply_one, vec3_apply_two]
        field_simp [hε.ne']
        ring
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le]
    rw [hn0, hn1]
    field_simp [hε.ne']
  have hH2 : harmonicH2 y = ε⁻¹ ^ 2 * harmonicH2 x := harmonicH2_smul ε⁻¹ x
  have hH4 : harmonicH4 y = ε⁻¹ ^ 4 * harmonicH4 x := harmonicH4_smul ε⁻¹ x
  have hrem_eq : axialPotentialWith ε q x -
      (2 * q / ε - (q / ε ^ 3) * harmonicH2 x + (q / (4 * ε ^ 5)) * harmonicH4 x) =
      (q / ε) * (axialF 1 y - (-harmonicH2 y + (1 / 4 : ℝ) * harmonicH4 y)) := by
    have hax : axialPotentialWith ε q x = 2 * q / ε + (q / ε) * axialF 1 y := by linarith [hF_eq]
    rw [hax, hH2, hH4]
    field_simp [hε.ne']
    ring
  rw [hrem_eq, axialF_def]
  have h1m : 1 - 2 * 1 * y 2 + 1 ^ 2 * ‖y‖ ^ 2 = 1 + (-2 * 1 * y 2 + 1 ^ 2 * ‖y‖ ^ 2) := by ring
  have h1p : 1 + 2 * 1 * y 2 + 1 ^ 2 * ‖y‖ ^ 2 = 1 + (2 * 1 * y 2 + 1 ^ 2 * ‖y‖ ^ 2) := by ring
  rw [h1m, h1p, hR5_eq, hR5_eq]
  have hsum : (invSqrtTaylorPoly5 (-2 * 1 * y 2 + 1 ^ 2 * ‖y‖ ^ 2) +
      (-2 * 1 * y 2 + 1 ^ 2 * ‖y‖ ^ 2) ^ 6 * R5 (-2 * 1 * y 2 + 1 ^ 2 * ‖y‖ ^ 2)) +
      (invSqrtTaylorPoly5 (2 * 1 * y 2 + 1 ^ 2 * ‖y‖ ^ 2) +
      (2 * 1 * y 2 + 1 ^ 2 * ‖y‖ ^ 2) ^ 6 * R5 (2 * 1 * y 2 + 1 ^ 2 * ‖y‖ ^ 2)) - 2 -
      (-harmonicH2 y + (1 / 4 : ℝ) * harmonicH4 y) =
      (invSqrtTaylorPoly5 (-2 * 1 * y 2 + 1 ^ 2 * ‖y‖ ^ 2) +
        invSqrtTaylorPoly5 (2 * 1 * y 2 + 1 ^ 2 * ‖y‖ ^ 2) - 2 -
        (-1 ^ 2 * harmonicH2 y + (1 / 4 : ℝ) * 1 ^ 4 * harmonicH4 y)) +
        (-2 * y 2 + ‖y‖ ^ 2) ^ 6 * R5 (-2 * y 2 + ‖y‖ ^ 2) +
        (2 * y 2 + ‖y‖ ^ 2) ^ 6 * R5 (2 * y 2 + ‖y‖ ^ 2) := by
    ring
  rw [hsum, sum_invSqrtTaylorPoly5_axial]
  simp only [one_pow, one_mul, add_sub_cancel_left]
  have hy2_le : |y 2| ≤ ‖y‖ := by
    have hsq : |y 2| ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [sq_abs, r3_norm_sq y]; linarith [sq_nonneg (y 0), sq_nonneg (y 1)]
    nlinarith [abs_nonneg (y 2), norm_nonneg y]
  have hpoly : |axialPolyRem 1 (y 2) (‖y‖ ^ 2)| ≤ (9453 / 128 : ℝ) * ‖y‖ ^ 6 :=
    abs_axialPolyRem_one_le hy2_le (norm_nonneg y) hy1
  have htail (sgn : ℝ) (hsgn : |sgn| = 1) :
      |(2 * sgn * y 2 + ‖y‖ ^ 2) ^ 6 * R5 (2 * sgn * y 2 + ‖y‖ ^ 2)| ≤ 729 * M * ‖y‖ ^ 6 := by
    have hu_abs : |2 * sgn * y 2 + ‖y‖ ^ 2| ≤ 3 * ‖y‖ := by
      calc |2 * sgn * y 2 + ‖y‖ ^ 2|
          ≤ |2 * sgn * y 2| + |‖y‖ ^ 2| := abs_add_le _ _
        _ = 2 * |sgn| * |y 2| + ‖y‖ ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
              abs_of_nonneg (sq_nonneg ‖y‖)]
        _ ≤ 2 * 1 * ‖y‖ + ‖y‖ * 1 := by
            rw [hsgn]; nlinarith [sq_nonneg ‖y‖, norm_nonneg y]
        _ = 3 * ‖y‖ := by ring
    have hu_mem : 2 * sgn * y 2 + ‖y‖ ^ 2 ∈ Metric.closedBall (0 : ℝ) (1 / 2) := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      linarith
    have hR5_bd : |R5 (2 * sgn * y 2 + ‖y‖ ^ 2)| ≤ M := by
      simpa only [Real.norm_eq_abs] using hM _ hu_mem
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) hR5_bd
    rw [abs_mul, abs_pow]
    calc |2 * sgn * y 2 + ‖y‖ ^ 2| ^ 6 * |R5 (2 * sgn * y 2 + ‖y‖ ^ 2)|
        ≤ (3 * ‖y‖) ^ 6 * M := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hu_abs 6)
          hR5_bd (abs_nonneg _) (by positivity)
      _ = 729 * M * ‖y‖ ^ 6 := by ring
  have hm' : |(-2 * y 2 + ‖y‖ ^ 2) ^ 6 * R5 (-2 * y 2 + ‖y‖ ^ 2)| ≤ 729 * M * ‖y‖ ^ 6 := by
    simpa only [mul_neg, mul_one, neg_mul] using htail (-1) (by norm_num)
  have hp' : |(2 * y 2 + ‖y‖ ^ 2) ^ 6 * R5 (2 * y 2 + ‖y‖ ^ 2)| ≤ 729 * M * ‖y‖ ^ 6 := by
    simpa only [mul_one] using htail 1 (by norm_num)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) 6)]
  have hinner : |axialPolyRem 1 (y 2) (‖y‖ ^ 2) +
      (-2 * y 2 + ‖y‖ ^ 2) ^ 6 * R5 (-2 * y 2 + ‖y‖ ^ 2) +
      (2 * y 2 + ‖y‖ ^ 2) ^ 6 * R5 (2 * y 2 + ‖y‖ ^ 2)| ≤
      ((9453 / 128 : ℝ) + 1458 * M) * ‖y‖ ^ 6 := by
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) hp').trans ?_)
    linarith
  calc |q / ε| * |axialPolyRem 1 (y 2) (‖y‖ ^ 2) +
        (-2 * y 2 + ‖y‖ ^ 2) ^ 6 * R5 (-2 * y 2 + ‖y‖ ^ 2) +
        (2 * y 2 + ‖y‖ ^ 2) ^ 6 * R5 (2 * y 2 + ‖y‖ ^ 2)|
      ≤ |q / ε| * (((9453 / 128 : ℝ) + 1458 * M) * ‖y‖ ^ 6) :=
        mul_le_mul_of_nonneg_left hinner (abs_nonneg _)
    _ = C * ‖x‖ ^ 6 := by
        dsimp only [C]
        rw [hy_norm, div_pow]
        ring

/-- Order-4 (`O(‖x‖⁶)`) Taylor expansion of `axialPotential ε x` around `0` for fixed `ε > 0`. -/
theorem axialPotential_order4_isBigO {ε : ℝ} (hε : 0 < ε) :
    (fun x : R3 ↦ axialPotential ε x -
      (2 * chargeStrength ε / ε - (chargeStrength ε / ε ^ 3) * harmonicH2 x +
        (chargeStrength ε / (4 * ε ^ 5)) * harmonicH4 x))
      =O[𝓝 (0 : R3)] fun x : R3 ↦ ‖x‖ ^ 6 := by
  have heq : axialPotential ε = axialPotentialWith ε (chargeStrength ε) := by
    ext x; rw [axialPotential_def, axialPotentialWith_def]
  rw [heq]
  exact axialPotentialWith_order4_isBigO hε (chargeStrength ε)

/-! #### 4.3 Lemma 1 and General `c₅` Variant -/

/-- General `c₅`-parameterized deformed potential corresponding to axial charge
`q_ε = (3 / 4) ε³ + c₅ ε⁵`. -/
noncomputable def deformedPotentialWithC5 (c₅ ε : ℝ) (X : R3) : ℝ :=
  (trianglePotential (ε ^ 2 • X) +
    axialPotentialWith ε ((3 / 4 : ℝ) * ε ^ 3 + c₅ * ε ^ 5) (ε ^ 2 • X) -
    (trianglePotential 0 +
      axialPotentialWith ε ((3 / 4 : ℝ) * ε ^ 3 + c₅ * ε ^ 5) 0)) / ε ^ 6

lemma deformedPotentialWithC5_def (c₅ ε : ℝ) (X : R3) :
    deformedPotentialWithC5 c₅ ε X =
      (trianglePotential (ε ^ 2 • X) +
        axialPotentialWith ε ((3 / 4 : ℝ) * ε ^ 3 + c₅ * ε ^ 5) (ε ^ 2 • X) -
        (trianglePotential 0 +
          axialPotentialWith ε ((3 / 4 : ℝ) * ε ^ 3 + c₅ * ε ^ 5) 0)) / ε ^ 6 := by
  unfold deformedPotentialWithC5; rfl

@[simp]
lemma deformedPotentialWithC5_neg_five_thirtytwo :
    deformedPotentialWithC5 (-(5 / 32 : ℝ)) = deformedPotential := by
  ext ε X
  have hax : axialPotential ε = axialPotentialWith ε (chargeStrength ε) := by
    ext x; rw [axialPotential_def, axialPotentialWith_def]
  have hq : (3 / 4 : ℝ) * ε ^ 3 + -(5 / 32 : ℝ) * ε ^ 5 = chargeStrength ε := by
    rw [chargeStrength_def]; ring
  rw [deformedPotentialWithC5_def, deformedPotential_def, fiveChargePotential_eq_add,
    fiveChargePotential_eq_add, hax, hq]

/-- Lemma 1 (general `c₅`): there exists an open neighborhood `U` of `{0} ×ˢ univ` and a
real-analytic function `Ψ` on `U` such that `ε² • X` avoids all five charges and
`deformedPotentialWithC5 c₅ ε X = phi0WithC5 c₅ X + ε² * Ψ (ε², X)` whenever `ε > 0` and
`(ε², X) ∈ U`. -/
theorem exists_analyticOnNhd_deformedPotentialWithC5_eq (c₅ : ℝ) :
    ∃ U : Set (ℝ × R3), IsOpen U ∧ (∀ X : R3, (0, X) ∈ U) ∧
      (∀ {ε : ℝ} {X : R3}, 0 < ε → (ε ^ 2, X) ∈ U →
        ∀ i : Fin 5, ε ^ 2 • X ≠ fiveChargePos ε i) ∧
      ∃ Ψ : ℝ × R3 → ℝ, AnalyticOnNhd ℝ Ψ U ∧
        ∀ {ε : ℝ} {X : R3}, 0 < ε → (ε ^ 2, X) ∈ U →
          deformedPotentialWithC5 c₅ ε X = phi0WithC5 c₅ X + ε ^ 2 * Ψ (ε ^ 2, X) := by
  obtain ⟨Rtri, hRtri_an, hRtri_eq⟩ := exists_analyticOnNhd_trianglePotential_expansion
  obtain ⟨Rpm, hRpm_an, _, hRpm_eq⟩ := exists_analyticOnNhd_axialF_expansion
  let U : Set (ℝ × R3) := triangleTaylorOpen ∩ axialTaylorOpen
  let Ψ : ℝ × R3 → ℝ := fun p ↦
    ((9 / 64 : ℝ) + c₅ / 4) * harmonicH4 p.2 + p.1 * Rtri p +
      ((3 / 4 : ℝ) + c₅ * p.1) * Rpm p
  have hU_open : IsOpen U := isOpen_triangleTaylorOpen.inter isOpen_axialTaylorOpen
  have hU0 : ∀ X : R3, (0, X) ∈ U := fun X ↦
    ⟨zero_fst_mem_triangleTaylorOpen X, zero_fst_mem_axialTaylorOpen X⟩
  have hU_ne : ∀ {ε : ℝ} {X : R3}, 0 < ε → (ε ^ 2, X) ∈ U →
      ∀ i : Fin 5, ε ^ 2 • X ≠ fiveChargePos ε i := by
    intro ε X hε hmem i
    fin_cases i
    · change ε ^ 2 • X ≠ fiveChargePos ε 0
      rw [fiveChargePos_zero]; exact triangleTaylorOpen_mem_triangleDomain hmem.1 0
    · change ε ^ 2 • X ≠ fiveChargePos ε 1
      rw [fiveChargePos_one]; exact triangleTaylorOpen_mem_triangleDomain hmem.1 1
    · change ε ^ 2 • X ≠ fiveChargePos ε 2
      rw [fiveChargePos_two]; exact triangleTaylorOpen_mem_triangleDomain hmem.1 2
    · change ε ^ 2 • X ≠ fiveChargePos ε 3
      rw [fiveChargePos_three]; exact axialTaylorOpen_ne_axialPoint hε.ne' hmem.2 0
    · change ε ^ 2 • X ≠ fiveChargePos ε 4
      rw [fiveChargePos_four]; exact axialTaylorOpen_ne_axialPoint hε.ne' hmem.2 1
  have hΨ_an : AnalyticOnNhd ℝ Ψ U := by
    intro p hp
    have hh4 := (analyticOnNhd_harmonicH4 p.2 trivial).comp_of_eq analyticAt_snd rfl
    have htri := hRtri_an p hp.1
    have hpm := hRpm_an p hp.2
    exact (((analyticAt_const.mul hh4).add
      ((analyticOnNhd_prod_fst_real p trivial).mul htri)).add
      ((analyticAt_const.add (analyticAt_const.mul
        (analyticOnNhd_prod_fst_real p trivial))).mul hpm))
  refine ⟨U, hU_open, hU0, hU_ne, Ψ, hΨ_an, fun {ε X} hε hmem ↦ ?_⟩
  have htri0 : trianglePotential 0 = 3 := by
    have h := hRtri_eq (0, X) (zero_fst_mem_triangleTaylorOpen X)
    simp only [zero_smul] at h
    linarith
  have htri := hRtri_eq (ε ^ 2, X) hmem.1
  have hax := axialPotentialWith_eq_axialF hε ((3 / 4 : ℝ) * ε ^ 3 + c₅ * ε ^ 5) X
  have hF := hRpm_eq hmem.2
  rw [deformedPotentialWithC5_def, phi0WithC5_def]
  have hnum : (trianglePotential (ε ^ 2 • X) +
      axialPotentialWith ε ((3 / 4 : ℝ) * ε ^ 3 + c₅ * ε ^ 5) (ε ^ 2 • X) -
      (trianglePotential 0 +
        axialPotentialWith ε ((3 / 4 : ℝ) * ε ^ 3 + c₅ * ε ^ 5) 0)) =
      (trianglePotential (ε ^ 2 • X) - trianglePotential 0) +
        (axialPotentialWith ε ((3 / 4 : ℝ) * ε ^ 3 + c₅ * ε ^ 5) (ε ^ 2 • X) -
          axialPotentialWith ε ((3 / 4 : ℝ) * ε ^ 3 + c₅ * ε ^ 5) 0) := by ring
  rw [hnum, htri0, htri, hax, hF]
  have hε6 : ε ^ 6 ≠ 0 := pow_ne_zero 6 hε.ne'
  simp only [Ψ]
  field_simp [hε.ne', hε6]
  ring

/-- Lemma 1 (part 1): there exists an open neighborhood `U` of `{0} ×ˢ univ` and a real-analytic
function `Ψ` on `U` such that `ε² • X` avoids all five charges and
`Φ_ε(X) = Φ₀(X) + ε² Ψ(ε², X)` whenever `ε > 0` and `(ε², X) ∈ U`. -/
theorem exists_analyticOnNhd_deformedPotential_eq :
    ∃ U : Set (ℝ × R3), IsOpen U ∧ (∀ X : R3, (0, X) ∈ U) ∧
      (∀ {ε : ℝ} {X : R3}, 0 < ε → (ε ^ 2, X) ∈ U →
        ∀ i : Fin 5, ε ^ 2 • X ≠ fiveChargePos ε i) ∧
      ∃ Ψ : ℝ × R3 → ℝ, AnalyticOnNhd ℝ Ψ U ∧
        ∀ {ε : ℝ} {X : R3}, 0 < ε → (ε ^ 2, X) ∈ U →
          deformedPotential ε X = phi0 X + ε ^ 2 * Ψ (ε ^ 2, X) := by
  simpa only [deformedPotentialWithC5_neg_five_thirtytwo, phi0WithC5_neg_five_thirtytwo] using
    exists_analyticOnNhd_deformedPotentialWithC5_eq (-(5 / 32 : ℝ))

/-- Lemma 1 (part 2, general `c₅`): uniform `C^k(K)` convergence of `deformedPotentialWithC5`
to `phi0WithC5` at rate `O(ε²)`. -/
theorem deformedPotentialWithC5_cK_bound (c₅ : ℝ) (k : ℕ) {K : Set R3} (hK : IsCompact K) :
    ∃ C ≥ 0, ∃ ε₁ > 0, ∀ ε, 0 < ε → ε < ε₁ → ∀ j ≤ k, ∀ X ∈ K,
      ‖iteratedFDeriv ℝ j (fun Y ↦ deformedPotentialWithC5 c₅ ε Y - phi0WithC5 c₅ Y) X‖ ≤
        C * ε ^ 2 := by
  obtain ⟨U, hU_open, hU0, _, Ψ, hΨ_an, hΨ_eq⟩ :=
    exists_analyticOnNhd_deformedPotentialWithC5_eq c₅
  obtain ⟨A, hA0, δ, hδ, V, hV_open, hKV, hsub, hbd⟩ :=
    analyticOnNhd_prod_cK_bound hU_open hΨ_an hK (fun X _ ↦ hU0 X) k
  refine ⟨A, hA0, Real.sqrt (δ / 2), Real.sqrt_pos.2 (half_pos hδ),
    fun ε hε hε_lt j hj X hX ↦ ?_⟩
  have hε2_lt : ε ^ 2 < δ / 2 := by
    calc ε ^ 2 < (Real.sqrt (δ / 2)) ^ 2 := pow_lt_pow_left₀ hε_lt hε.le (by norm_num)
      _ = δ / 2 := Real.sq_sqrt (half_pos hδ).le
  have hε2_cb : ε ^ 2 ∈ Metric.closedBall (0 : ℝ) (δ / 2) := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg ε)]
    exact hε2_lt.le
  have hε2_b : ε ^ 2 ∈ Metric.ball (0 : ℝ) δ :=
    Metric.closedBall_subset_ball (by linarith) hε2_cb
  have hev : (fun Y ↦ deformedPotentialWithC5 c₅ ε Y - phi0WithC5 c₅ Y) =ᶠ[𝓝 X]
      fun Y ↦ (ε ^ 2) • Ψ (ε ^ 2, Y) := by
    filter_upwards [hV_open.mem_nhds (hKV hX)] with Y hYV
    have hYU : (ε ^ 2, Y) ∈ U := hsub ⟨hε2_b, hYV⟩
    rw [hΨ_eq hε hYU, smul_eq_mul]
    ring
  rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
  have hcd_slice : ContDiffAt ℝ j (fun Y ↦ Ψ (ε ^ 2, Y)) X :=
    ((hΨ_an (ε ^ 2, X) (hsub ⟨hε2_b, hKV hX⟩)).comp_of_eq
      (analyticAt_const.prod analyticAt_id) rfl).contDiffAt.of_le le_top
  change ‖iteratedFDeriv ℝ j ((ε ^ 2) • fun Y ↦ Ψ (ε ^ 2, Y)) X‖ ≤ A * ε ^ 2
  rw [iteratedFDeriv_const_smul_apply hcd_slice, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg ε), mul_comm]
  exact mul_le_mul_of_nonneg_right (hbd (ε ^ 2) hε2_cb j hj X hX) (sq_nonneg ε)

/-- Lemma 1 (part 2): for every `k : ℕ` and compact `K ⊂ ℝ³`,
`‖Φ_ε - Φ₀‖_{C^k(K)} ≤ C * ε²` for all sufficiently small `ε > 0`. -/
theorem deformedPotential_cK_bound (k : ℕ) {K : Set R3} (hK : IsCompact K) :
    ∃ C ≥ 0, ∃ ε₁ > 0, ∀ ε, 0 < ε → ε < ε₁ → ∀ j ≤ k, ∀ X ∈ K,
      ‖iteratedFDeriv ℝ j (fun Y ↦ deformedPotential ε Y - phi0 Y) X‖ ≤ C * ε ^ 2 := by
  simpa only [deformedPotentialWithC5_neg_five_thirtytwo, phi0WithC5_neg_five_thirtytwo] using
    deformedPotentialWithC5_cK_bound (-(5 / 32 : ℝ)) k hK

/-! #### 4.4 Remark 3 Rescaled Pair Convergence -/

private lemma rescaled_G_U_analytic
    {U : R3 → ℝ} {ρ α β lam : ℝ} (hU : AnalyticOnNhd ℝ U (Metric.ball 0 ρ)) :
    AnalyticOnNhd ℝ
      (fun p : ℝ × R3 ↦ U ((lam * p.1) • p.2) -
        (U 0 + α * (lam * p.1) ^ 2 * harmonicH2 p.2 + β * (lam * p.1) ^ 3 * harmonicH3 p.2))
      {p : ℝ × R3 | |lam| * |p.1| * ‖p.2‖ < ρ} := by
  intro p hp
  have hball : (lam * p.1) • p.2 ∈ Metric.ball 0 ρ := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_mul]
    exact hp
  have hmap : AnalyticAt ℝ (fun q : ℝ × R3 ↦ (lam * q.1) • q.2) p :=
    (analyticAt_const.mul (analyticOnNhd_prod_fst_real p trivial)).smul analyticAt_snd
  have hUcomp : AnalyticAt ℝ (fun q : ℝ × R3 ↦ U ((lam * q.1) • q.2)) p :=
    (hU ((lam * p.1) • p.2) hball).comp_of_eq hmap rfl
  have hh2 := (analyticOnNhd_harmonicH2 p.2 trivial).comp_of_eq analyticAt_snd rfl
  have hh3 := (analyticOnNhd_harmonicH3 p.2 trivial).comp_of_eq analyticAt_snd rfl
  have hf := analyticOnNhd_prod_fst_real p trivial
  exact hUcomp.sub ((analyticAt_const.add
    ((analyticAt_const.mul ((analyticAt_const.mul hf).pow 2)).mul hh2)).add
    ((analyticAt_const.mul ((analyticAt_const.mul hf).pow 3)).mul hh3))

private lemma rescaled_G_U_order_ge_four
    {U : R3 → ℝ} {ρ α β lam : ℝ} (hρ : 0 < ρ) (hU : AnalyticOnNhd ℝ U (Metric.ball 0 ρ))
    (hU_exp : (fun x : R3 ↦ U x - (U 0 + α * harmonicH2 x + β * harmonicH3 x))
      =O[𝓝 (0 : R3)] fun x ↦ ‖x‖ ^ 4) (X : R3) :
    (4 : ℕ∞) ≤ analyticOrderAt
      (fun τ : ℝ ↦ U ((lam * τ) • X) -
        (U 0 + α * (lam * τ) ^ 2 * harmonicH2 X + β * (lam * τ) ^ 3 * harmonicH3 X)) 0 := by
  let g : ℝ → ℝ := fun τ ↦
    U ((lam * τ) • X) -
      (U 0 + α * (lam * τ) ^ 2 * harmonicH2 X + β * (lam * τ) ^ 3 * harmonicH3 X)
  have hmem0 : (0, X) ∈ {p : ℝ × R3 | |lam| * |p.1| * ‖p.2‖ < ρ} := by simpa using hρ
  have hg : AnalyticAt ℝ g 0 :=
    (rescaled_G_U_analytic (α := α) (β := β) (lam := lam) hU (0, X) hmem0).comp_of_eq
      (analyticAt_id.prod analyticAt_const) rfl
  have htend : Tendsto (fun τ : ℝ ↦ (lam * τ) • X) (𝓝 (0 : ℝ)) (𝓝 (0 : R3)) := by
    have h0 : (lam * (0 : ℝ)) • X = 0 := by simp
    rw [← h0]
    exact ((continuous_const.mul continuous_id).smul continuous_const).continuousAt.tendsto
  have hcomp := hU_exp.comp_tendsto htend
  have heq_g : g =
      (fun x ↦ U x - (U 0 + α * harmonicH2 x + β * harmonicH3 x)) ∘
        (fun τ : ℝ ↦ (lam * τ) • X) := by
    ext τ
    simp only [g, Function.comp_apply, harmonicH2_smul, harmonicH3_smul]
    ring
  have hpow4 : (fun τ : ℝ ↦ ‖(lam * τ) • X‖ ^ 4) =O[𝓝 (0 : ℝ)] fun τ : ℝ ↦ τ ^ 4 := by
    refine Asymptotics.IsBigO.of_bound ((|lam| * ‖X‖) ^ 4) (Filter.Eventually.of_forall fun τ ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4), Real.norm_eq_abs, norm_smul,
      Real.norm_eq_abs, abs_mul, abs_pow]
    have heq : (|lam| * |τ| * ‖X‖) ^ 4 = (|lam| * ‖X‖) ^ 4 * |τ| ^ 4 := by ring
    rw [heq]
  have hgO : g =O[𝓝 (0 : ℝ)] fun τ : ℝ ↦ τ ^ 4 := by
    rw [heq_g]
    exact hcomp.trans hpow4
  have h4 : analyticOrderAt (fun τ : ℝ ↦ τ ^ 4) 0 = 4 := by
    simpa only [zero_pow (by norm_num : 4 ≠ 0), sub_zero, Nat.cast_ofNat] using
      TauCeti.analyticOrderAt_pow_sub_zero_pow (𝕜 := ℝ) (m := 4) (by norm_num)
  rw [← h4]
  exact hg.analyticOrderAt_le_of_isBigO hgO

private lemma rescaled_pair_algebra
    {α β lam gam η h2 h3 h4 rU rPm : ℝ} (hη : η ≠ 0) :
    ((α * (lam * η ^ 2) ^ 2 * h2 + β * (lam * η ^ 2) ^ 3 * h3 + (η ^ 2) ^ 4 * rU) +
        ((α * η ^ 3 - gam * η ^ 5) / η) *
          (-η ^ 2 * (lam ^ 2 * h2) + (1 / 4 : ℝ) * η ^ 4 * (lam ^ 4 * h4) + η ^ 6 * rPm)) /
        η ^ 6 =
      gam * lam ^ 2 * h2 + β * lam ^ 3 * h3 + (1 / 4 : ℝ) * α * lam ^ 4 * h4 +
        η ^ 2 * (rU - (gam / 4 : ℝ) * lam ^ 4 * h4 + (α - gam * η ^ 2) * rPm) := by
  have hη6 : η ^ 6 ≠ 0 := pow_ne_zero 6 hη
  field_simp [hη, hη6]
  ring

private def rescaledPairOpen (lam ρ : ℝ) : Set (ℝ × R3) :=
  {p : ℝ × R3 | |lam| * |p.1| * ‖p.2‖ < ρ} ∩ {p : ℝ × R3 | (p.1, lam • p.2) ∈ axialTaylorOpen}

private lemma isOpen_rescaledPairOpen (lam ρ : ℝ) : IsOpen (rescaledPairOpen lam ρ) := by
  unfold rescaledPairOpen
  refine (isOpen_lt ((continuous_const.mul continuous_fst.abs).mul continuous_snd.norm)
    continuous_const).inter ?_
  let L : (ℝ × R3) →L[ℝ] (ℝ × R3) :=
    (ContinuousLinearMap.fst ℝ ℝ R3).prod (lam • ContinuousLinearMap.snd ℝ ℝ R3)
  have hpre : {p : ℝ × R3 | (p.1, lam • p.2) ∈ axialTaylorOpen} = L ⁻¹' axialTaylorOpen := rfl
  rw [hpre]
  exact isOpen_axialTaylorOpen.preimage L.continuous

private lemma rescaled_pair_psi_analytic {lam ρ α gam : ℝ} {RU Rpm : ℝ × R3 → ℝ}
    (hRU : AnalyticOnNhd ℝ RU {p : ℝ × R3 | |lam| * |p.1| * ‖p.2‖ < ρ})
    (hRpm : AnalyticOnNhd ℝ Rpm axialTaylorOpen) :
    AnalyticOnNhd ℝ
      (fun p : ℝ × R3 ↦ RU p - (gam / 4 : ℝ) * lam ^ 4 * harmonicH4 p.2 +
        (α - gam * p.1) * Rpm (p.1, lam • p.2))
      (rescaledPairOpen lam ρ) := by
  intro p hp
  have hp1 : p ∈ {q : ℝ × R3 | |lam| * |q.1| * ‖q.2‖ < ρ} := hp.1
  have hp2 : (p.1, lam • p.2) ∈ axialTaylorOpen := hp.2
  have hRU_p : AnalyticAt ℝ RU p := hRU p hp1
  have hh4 : AnalyticAt ℝ (fun q : ℝ × R3 ↦ harmonicH4 q.2) p :=
    (analyticOnNhd_harmonicH4 p.2 trivial).comp_of_eq analyticAt_snd rfl
  let L : (ℝ × R3) →L[ℝ] (ℝ × R3) :=
    (ContinuousLinearMap.fst ℝ ℝ R3).prod (lam • ContinuousLinearMap.snd ℝ ℝ R3)
  have hmap2 : AnalyticAt ℝ (fun q : ℝ × R3 ↦ (q.1, lam • q.2)) p := L.analyticAt p
  have hRpm_p : AnalyticAt ℝ (fun q : ℝ × R3 ↦ Rpm (q.1, lam • q.2)) p :=
    (hRpm (p.1, lam • p.2) hp2).comp_of_eq hmap2 rfl
  exact (hRU_p.sub (analyticAt_const.mul hh4)).add
    ((analyticAt_const.sub (analyticAt_const.mul (analyticOnNhd_prod_fst_real p trivial))).mul
      hRpm_p)

/-- Remark 3 (part 1): given a potential `U` real-analytic on `Metric.ball 0 ρ` with order-3
expansion `U x = U 0 + α H₂ x + β H₃ x + O(‖x‖⁴)`, adding an axial charge pair of strength
`α η³ - gam η⁵` at `(0, 0, ±η)` and rescaling by `x = lam * η² X` produces a deformed potential
with analytic expansion `rescaledPhi0 α β lam gam X + η² Ψ(η², X)` on an open neighborhood `W`
of `{0} ×ˢ univ`. -/
theorem exists_analyticOnNhd_rescaled_pair_expansion
    {U : R3 → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hU : AnalyticOnNhd ℝ U (Metric.ball 0 ρ))
    {α β lam gam : ℝ}
    (hU_exp : (fun x : R3 ↦ U x - (U 0 + α * harmonicH2 x + β * harmonicH3 x))
      =O[𝓝 (0 : R3)] fun x ↦ ‖x‖ ^ 4) :
    ∃ W : Set (ℝ × R3), IsOpen W ∧ (∀ X : R3, (0, X) ∈ W) ∧
      (∀ {η : ℝ} {X : R3}, 0 < η → (η ^ 2, X) ∈ W →
        (lam * η ^ 2) • X ∈ Metric.ball 0 ρ ∧
          ∀ j : Fin 2, (lam * η ^ 2) • X ≠ axialPoint η j) ∧
      ∃ Ψ : ℝ × R3 → ℝ, AnalyticOnNhd ℝ Ψ W ∧
        ∀ {η : ℝ} {X : R3}, 0 < η → (η ^ 2, X) ∈ W →
          ((U ((lam * η ^ 2) • X) +
              axialPotentialWith η (α * η ^ 3 - gam * η ^ 5) ((lam * η ^ 2) • X)) -
            (U 0 + axialPotentialWith η (α * η ^ 3 - gam * η ^ 5) 0)) / η ^ 6 =
            rescaledPhi0 α β lam gam X + η ^ 2 * Ψ (η ^ 2, X) := by
  obtain ⟨Rpm, hRpm_an, _, hRpm_eq⟩ := exists_analyticOnNhd_axialF_expansion
  have hW₁_open : IsOpen {p : ℝ × R3 | |lam| * |p.1| * ‖p.2‖ < ρ} :=
    isOpen_lt ((continuous_const.mul continuous_fst.abs).mul continuous_snd.norm) continuous_const
  have hW₁0 : ∀ X : R3, (0, X) ∈ {p : ℝ × R3 | |lam| * |p.1| * ‖p.2‖ < ρ} := fun X ↦ by
    simpa using hρ
  have hW0 : ∀ X : R3, (0, X) ∈ rescaledPairOpen lam ρ := fun X ↦
    ⟨hW₁0 X, zero_fst_mem_axialTaylorOpen (lam • X)⟩
  have hW_prop : ∀ {η : ℝ} {X : R3}, 0 < η → (η ^ 2, X) ∈ rescaledPairOpen lam ρ →
      (lam * η ^ 2) • X ∈ Metric.ball 0 ρ ∧
        ∀ j : Fin 2, (lam * η ^ 2) • X ≠ axialPoint η j := by
    intro η X hη hmem
    refine ⟨?_, fun j ↦ ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_mul]
      exact hmem.1
    · rw [mul_comm lam (η ^ 2), mul_smul]
      exact axialTaylorOpen_ne_axialPoint hη.ne' hmem.2 j
  have hG_an := rescaled_G_U_analytic (α := α) (β := β) (lam := lam) hU
  have hord : ∀ X : R3, (4 : ℕ∞) ≤ analyticOrderAt
      (fun τ : ℝ ↦ U ((lam * τ) • X) -
        (U 0 + α * (lam * τ) ^ 2 * harmonicH2 X + β * (lam * τ) ^ 3 * harmonicH3 X)) 0 :=
    fun X ↦ rescaled_G_U_order_ge_four hρ hU hU_exp X
  obtain ⟨RU, hRU_an, hRU_eq⟩ :=
    exists_analyticOnNhd_pow_mul_eq hW₁_open hW₁0 hG_an 4 hord
  refine ⟨rescaledPairOpen lam ρ, isOpen_rescaledPairOpen lam ρ, hW0, hW_prop,
    fun p ↦ RU p - (gam / 4 : ℝ) * lam ^ 4 * harmonicH4 p.2 +
      (α - gam * p.1) * Rpm (p.1, lam • p.2),
    rescaled_pair_psi_analytic hRU_an hRpm_an, fun {η X} hη hmem ↦ ?_⟩
  have hU_id : U ((lam * η ^ 2) • X) - U 0 =
      α * (lam * η ^ 2) ^ 2 * harmonicH2 X + β * (lam * η ^ 2) ^ 3 * harmonicH3 X +
        (η ^ 2) ^ 4 * RU (η ^ 2, X) := by
    have h := hRU_eq (η ^ 2, X)
    linarith
  have hax_id : axialPotentialWith η (α * η ^ 3 - gam * η ^ 5) ((lam * η ^ 2) • X) -
      axialPotentialWith η (α * η ^ 3 - gam * η ^ 5) 0 =
      ((α * η ^ 3 - gam * η ^ 5) / η) * axialF η (lam • X) := by
    rw [mul_comm lam (η ^ 2), mul_smul]
    exact axialPotentialWith_eq_axialF hη (α * η ^ 3 - gam * η ^ 5) (lam • X)
  have hF_id : axialF η (lam • X) =
      -η ^ 2 * (lam ^ 2 * harmonicH2 X) + (1 / 4 : ℝ) * η ^ 4 * (lam ^ 4 * harmonicH4 X) +
        η ^ 6 * Rpm (η ^ 2, lam • X) := by
    rw [hRpm_eq hmem.2, harmonicH2_smul, harmonicH4_smul]
  have hnum : (U ((lam * η ^ 2) • X) +
      axialPotentialWith η (α * η ^ 3 - gam * η ^ 5) ((lam * η ^ 2) • X)) -
      (U 0 + axialPotentialWith η (α * η ^ 3 - gam * η ^ 5) 0) =
      (U ((lam * η ^ 2) • X) - U 0) +
        (axialPotentialWith η (α * η ^ 3 - gam * η ^ 5) ((lam * η ^ 2) • X) -
          axialPotentialWith η (α * η ^ 3 - gam * η ^ 5) 0) := by ring
  rw [hnum, hU_id, hax_id, hF_id, rescaledPhi0_def]
  dsimp only
  exact rescaled_pair_algebra hη.ne'

/-- Remark 3 (part 2): on any compact `K ⊂ ℝ³` disjoint from `0`, the added axial potential
`axialPotentialWith η (α η³ - gam η⁵)` decays to `0` in `C^k(K)` at rate `O(η³)`. -/
theorem axialPotentialWith_cK_tendsto_zero_off_zero (α gam : ℝ) (k : ℕ) {K : Set R3}
    (hK : IsCompact K) (h0 : (0 : R3) ∉ K) :
    ∃ C ≥ 0, ∃ η₁ > 0, ∀ η, 0 < η → η < η₁ → ∀ j ≤ k, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (axialPotentialWith η (α * η ^ 3 - gam * η ^ 5)) x‖ ≤ C * η ^ 3 := by
  let U_K : Set (ℝ × R3) :=
    {p : ℝ × R3 | p.2 ≠ axialPoint p.1 0 ∧ p.2 ≠ axialPoint p.1 1}
  have hap0 : Continuous (fun p : ℝ × R3 ↦ p.2 - axialPoint p.1 0) := by
    have heq : (fun p : ℝ × R3 ↦ p.2 - axialPoint p.1 0) =
        fun p ↦ p.2 - p.1 • vec3 0 0 1 := by
      ext p i
      fin_cases i <;> simp [axialPoint_zero]
    rw [heq]
    exact continuous_snd.sub (continuous_fst.smul continuous_const)
  have hap1 : Continuous (fun p : ℝ × R3 ↦ p.2 - axialPoint p.1 1) := by
    have heq : (fun p : ℝ × R3 ↦ p.2 - axialPoint p.1 1) =
        fun p ↦ p.2 - (-p.1) • vec3 0 0 1 := by
      ext p i
      fin_cases i <;> simp [axialPoint_one]
    rw [heq]
    exact continuous_snd.sub (continuous_fst.neg.smul continuous_const)
  have hU_eq : U_K =
      ((fun p : ℝ × R3 ↦ p.2 - axialPoint p.1 0) ⁻¹' {y : R3 | y ≠ 0}) ∩
      ((fun p : ℝ × R3 ↦ p.2 - axialPoint p.1 1) ⁻¹' {y : R3 | y ≠ 0}) := by
    ext p; simp [U_K, sub_ne_zero]
  have hU_open : IsOpen U_K := by
    rw [hU_eq]
    exact (isOpen_ne.preimage hap0).inter (isOpen_ne.preimage hap1)
  have hUK : ∀ x ∈ K, (0, x) ∈ U_K := by
    intro x hx
    have hx0 : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
    have ha0 : axialPoint 0 0 = 0 := by ext i; fin_cases i <;> simp [axialPoint_zero]
    have ha1 : axialPoint 0 1 = 0 := by ext i; fin_cases i <;> simp [axialPoint_one]
    exact ⟨by rwa [ha0], by rwa [ha1]⟩
  let G_K : ℝ × R3 → ℝ := fun p ↦
    (α - gam * p.1 ^ 2) *
      ((Real.sqrt (‖p.2 - axialPoint p.1 0‖ ^ 2))⁻¹ +
        (Real.sqrt (‖p.2 - axialPoint p.1 1‖ ^ 2))⁻¹)
  have hsq0_an : AnalyticOnNhd ℝ (fun p : ℝ × R3 ↦ ‖p.2 - axialPoint p.1 0‖ ^ 2) Set.univ := by
    have heq : (fun p : ℝ × R3 ↦ ‖p.2 - axialPoint p.1 0‖ ^ 2) =
        fun p ↦ p.2 0 ^ 2 + p.2 1 ^ 2 + (p.2 2 - p.1) ^ 2 := by
      ext p
      rw [← vec3_eta p.2, axialPoint_zero, vec3_sub, norm_sq_vec3]
      simp
    rw [heq]
    exact (((analyticOnNhd_prod_coord 0).pow 2).add ((analyticOnNhd_prod_coord 1).pow 2)).add
      (((analyticOnNhd_prod_coord 2).sub analyticOnNhd_prod_fst_real).pow 2)
  have hsq1_an : AnalyticOnNhd ℝ (fun p : ℝ × R3 ↦ ‖p.2 - axialPoint p.1 1‖ ^ 2) Set.univ := by
    have heq : (fun p : ℝ × R3 ↦ ‖p.2 - axialPoint p.1 1‖ ^ 2) =
        fun p ↦ p.2 0 ^ 2 + p.2 1 ^ 2 + (p.2 2 + p.1) ^ 2 := by
      ext p
      rw [← vec3_eta p.2, axialPoint_one, vec3_sub, norm_sq_vec3]
      simp [sub_neg_eq_add]
    rw [heq]
    exact (((analyticOnNhd_prod_coord 0).pow 2).add ((analyticOnNhd_prod_coord 1).pow 2)).add
      (((analyticOnNhd_prod_coord 2).add analyticOnNhd_prod_fst_real).pow 2)
  have hG_an : AnalyticOnNhd ℝ G_K U_K := by
    intro p hp
    have hp0 : 0 < ‖p.2 - axialPoint p.1 0‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hp.1))
    have hp1 : 0 < ‖p.2 - axialPoint p.1 1‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hp.2))
    have hi0 : AnalyticAt ℝ (fun q : ℝ × R3 ↦ (Real.sqrt (‖q.2 - axialPoint q.1 0‖ ^ 2))⁻¹) p :=
      (analyticAt_inv_sqrt hp0).comp (f := fun q : ℝ × R3 ↦ ‖q.2 - axialPoint q.1 0‖ ^ 2)
        (hsq0_an p trivial)
    have hi1 : AnalyticAt ℝ (fun q : ℝ × R3 ↦ (Real.sqrt (‖q.2 - axialPoint q.1 1‖ ^ 2))⁻¹) p :=
      (analyticAt_inv_sqrt hp1).comp (f := fun q : ℝ × R3 ↦ ‖q.2 - axialPoint q.1 1‖ ^ 2)
        (hsq1_an p trivial)
    exact (analyticAt_const.sub (analyticAt_const.mul
      ((analyticOnNhd_prod_fst_real p trivial).pow 2))).mul (hi0.add hi1)
  obtain ⟨A, hA0, δ, hδ, V, hV_open, hKV, hsub, hbd⟩ :=
    analyticOnNhd_prod_cK_bound hU_open hG_an hK hUK k
  refine ⟨A, hA0, δ / 2, half_pos hδ, fun η hη hη_lt j hj x hx ↦ ?_⟩
  have hη_cb : η ∈ Metric.closedBall (0 : ℝ) (δ / 2) := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos hη]
    exact hη_lt.le
  have heq : axialPotentialWith η (α * η ^ 3 - gam * η ^ 5) =
      (η ^ 3) • fun y : R3 ↦ G_K (η, y) := by
    ext y
    simp only [axialPotentialWith_def, Pi.smul_apply, smul_eq_mul, G_K,
      Real.sqrt_sq (norm_nonneg _), div_eq_mul_inv]
    ring
  rw [heq]
  have hcd_slice : ContDiffAt ℝ j (fun y : R3 ↦ G_K (η, y)) x := by
    have hxU : (η, x) ∈ U_K :=
      hsub ⟨Metric.closedBall_subset_ball (by linarith) hη_cb, hKV hx⟩
    exact ((hG_an (η, x) hxU).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).contDiffAt.of_le
      le_top
  rw [iteratedFDeriv_const_smul_apply hcd_slice, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg hη.le 3), mul_comm]
  exact mul_le_mul_of_nonneg_right (hbd η hη_cb j hj x hx) (pow_nonneg hη.le 3)

end Papers.arxiv_2607_27197
