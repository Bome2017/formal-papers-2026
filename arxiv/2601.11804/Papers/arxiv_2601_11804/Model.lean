module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishi Dadlani, John S. McAlister, Tahra L.
   Eissa, Nina H. Fefferman, "Classification of dynamics for a two person model of planned
   behavior", arXiv:2601.11804, https://arxiv.org/abs/2601.11804, DOI:
   https://doi.org/10.1103/l3vx-x5yf. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11804.Defs
public import PaperLib.Analysis.SpecialFunctions.Trigonometric.TanhCalculus

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall

/-!
# Hybrid ODE–Threshold Model of Planned Behavior

Analytical properties of the continuous-time ODE dynamics, discrete threshold reset rule, explicit
inter-event flow, smoothness (`PROP:Cinfty`), ODE uniqueness, and global non-Zeno hybrid trajectory
construction for the $n$-individual Theory of Planned Behavior (TPB) hybrid system.
-/

@[expose] public section

namespace Papers.arxiv_2601_11804

open Filter Finset Set
open scoped Topology

namespace TPBParams

lemma perceivedControl_nonneg {n : ℕ} (p : TPBParams n) {y : Fin n → ℝ} (hy : ∀ j, 0 ≤ y j)
    (i : Fin n) : 0 ≤ p.perceivedControl y i := by
  rw [perceivedControl_def]
  split_ifs with hn
  · exact le_rfl
  · have hn' : (1 : ℝ) < n := by exact_mod_cast Nat.not_le.mp hn
    exact mul_nonneg (one_div_nonneg.mpr (by linarith)) (sum_nonneg fun j _ ↦ hy j)

lemma perceivedControl_le_one {n : ℕ} (p : TPBParams n) {y : Fin n → ℝ} (hy : ∀ j, y j ≤ 1)
    (i : Fin n) : p.perceivedControl y i ≤ 1 := by
  rw [perceivedControl_def]
  split_ifs with hn
  · norm_num
  · have hn' : (1 : ℝ) < n := by exact_mod_cast Nat.not_le.mp hn
    have hcard : ((univ.erase i).card : ℝ) = (n : ℝ) - 1 := by
      rw [card_erase_of_mem (mem_univ i), card_fin,
        Nat.cast_sub (Nat.one_le_of_lt (Nat.not_le.mp hn)), Nat.cast_one]
    have hsum : ∑ j ∈ univ.erase i, y j ≤ (n : ℝ) - 1 := by
      calc ∑ j ∈ univ.erase i, y j ≤ ∑ _j ∈ univ.erase i, (1 : ℝ) := sum_le_sum fun j _ ↦ hy j
        _ = ((univ.erase i).card : ℝ) := by simp
        _ = (n : ℝ) - 1 := hcard
    rw [one_div_mul_eq_div, div_le_one (by linarith)]
    exact hsum

lemma perceivedControl_exp_scale {n : ℕ} (p : TPBParams n) (y₀ : Fin n → ℝ) (c : ℝ) (i : Fin n) :
    p.perceivedControl (fun j ↦ y₀ j * c) i = p.perceivedControl y₀ i * c := by
  rw [perceivedControl_def, perceivedControl_def]
  split_ifs with hn
  · simp
  · rw [← sum_mul]; ring

lemma rateFactor_eq_polynomial {n : ℕ} (p : TPBParams n) (i : Fin n) (g t : ℝ) :
    p.rateFactor i g t =
      p.autonomousRate i + p.linearNudgeCoeff i * (g * Real.exp (-p.r * t)) +
        p.quadNudgeCoeff * (g * Real.exp (-p.r * t)) ^ 2 := by
  rw [rateFactor_def, autonomousRate_def, linearNudgeCoeff_def, quadNudgeCoeff_def]
  ring

lemma intentionDrift_eq_rateFactor {n : ℕ} (p : TPBParams n) (x y₀ : Fin n → ℝ) (i : Fin n)
    (t : ℝ) :
    p.intentionDrift x (fun j ↦ y₀ j * Real.exp (-p.r * t)) i =
      p.rateFactor i (p.perceivedControl y₀ i) t * (1 - x i ^ 2) := by
  rw [intentionDrift_def, p.perceivedControl_exp_scale, rateFactor_def]
  ring

lemma maxIntentionSpeed_pos {n : ℕ} (p : TPBParams n) : 0 < p.maxIntentionSpeed := by
  have h1 : 0 < p.σA + p.σS + 1 := by linarith [p.hσA, p.hσS]
  have h2 : 0 < p.σC + 1 := by linarith [p.hσC]
  have h3 : 0 < 1 + p.μC := by linarith [p.hμC]
  change 0 < (p.σA + p.σS + 1) * (p.σC + 1) * (1 + p.μC)
  positivity

lemma abs_intentionDrift_le {n : ℕ} (p : TPBParams n) {x y : Fin n → ℝ}
    (hx : ∀ i, -1 ≤ x i ∧ x i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) (i : Fin n) :
    |p.intentionDrift x y i| ≤ p.maxIntentionSpeed := by
  have hγ0 : 0 ≤ p.perceivedControl y i := p.perceivedControl_nonneg (fun j ↦ (hy j).1) i
  have hγ1 : p.perceivedControl y i ≤ 1 := p.perceivedControl_le_one (fun j ↦ (hy j).2) i
  have hα1 : |p.α i| ≤ 1 := abs_le.mpr ⟨le_of_lt (p.hα_gt i), le_of_lt (p.hα_lt i)⟩
  have hγμS : |p.perceivedControl y i - p.μS| ≤ 1 :=
    abs_le.mpr ⟨by linarith [p.hμS_le_one], by linarith [p.hμS_nonneg]⟩
  have hterm1 : |p.σA * p.α i + p.σS * (p.perceivedControl y i - p.μS)| ≤ p.σA + p.σS + 1 := by
    calc |p.σA * p.α i + p.σS * (p.perceivedControl y i - p.μS)|
        ≤ |p.σA * p.α i| + |p.σS * (p.perceivedControl y i - p.μS)| := abs_add_le _ _
      _ = p.σA * |p.α i| + p.σS * |p.perceivedControl y i - p.μS| := by
        rw [abs_mul, abs_mul, abs_of_nonneg p.hσA, abs_of_nonneg p.hσS]
      _ ≤ p.σA * 1 + p.σS * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hα1 p.hσA) (mul_le_mul_of_nonneg_left hγμS p.hσS)
      _ ≤ p.σA + p.σS + 1 := by linarith
  have hterm2_nonneg : 0 ≤ p.σC * (p.perceivedControl y i + p.μC) :=
    mul_nonneg p.hσC (by linarith [p.hμC])
  have hterm2 : |p.σC * (p.perceivedControl y i + p.μC)| ≤ (p.σC + 1) * (1 + p.μC) := by
    rw [abs_of_nonneg hterm2_nonneg]
    exact mul_le_mul (by linarith) (by linarith) (by linarith [p.hμC]) (by linarith [p.hσC])
  have hlog_nonneg : 0 ≤ (1 - x i) * (1 + x i) := by
    have := (hx i).1; have := (hx i).2; nlinarith
  have hlog_le : |(1 - x i) * (1 + x i)| ≤ 1 := by
    rw [abs_of_nonneg hlog_nonneg]
    have := (hx i).1; have := (hx i).2; nlinarith [sq_nonneg (x i)]
  have hb1 : 0 ≤ p.σA + p.σS + 1 := by linarith [p.hσA, p.hσS]
  have hb2 : 0 ≤ (p.σC + 1) * (1 + p.μC) := by positivity [p.hσC, p.hμC]
  rw [intentionDrift_def, abs_mul, abs_mul]
  change |p.σA * p.α i + p.σS * (p.perceivedControl y i - p.μS)| *
      |p.σC * (p.perceivedControl y i + p.μC)| * |(1 - x i) * (1 + x i)| ≤
    (p.σA + p.σS + 1) * (p.σC + 1) * (1 + p.μC)
  calc |p.σA * p.α i + p.σS * (p.perceivedControl y i - p.μS)| *
        |p.σC * (p.perceivedControl y i + p.μC)| * |(1 - x i) * (1 + x i)|
      ≤ (p.σA + p.σS + 1) * ((p.σC + 1) * (1 + p.μC)) * 1 :=
        mul_le_mul (mul_le_mul hterm1 hterm2 (abs_nonneg _) hb1) hlog_le
          (abs_nonneg _) (mul_nonneg hb1 hb2)
    _ = (p.σA + p.σS + 1) * (p.σC + 1) * (1 + p.μC) := by ring

lemma hasDerivAt_freePhase {n : ℕ} (p : TPBParams n) (y₀ : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    HasDerivAt (p.freePhase y₀ i) (p.rateFactor i (p.perceivedControl y₀ i) t) t := by
  by_cases hr0 : p.r = 0
  · have hfun : p.freePhase y₀ i = fun s ↦ p.rateFactor i (p.perceivedControl y₀ i) 0 * s := by
      ext s; simp only [freePhase_def, hr0, ↓reduceIte]
    have hrate : p.rateFactor i (p.perceivedControl y₀ i) t =
        p.rateFactor i (p.perceivedControl y₀ i) 0 := by
      simp only [rateFactor_def, hr0, neg_zero, zero_mul, Real.exp_zero]
    rw [hfun, hrate]
    simpa using (hasDerivAt_id t).const_mul (p.rateFactor i (p.perceivedControl y₀ i) 0)
  · have hr_pos : 0 < p.r := lt_of_le_of_ne p.hr (Ne.symm hr0)
    have h2r_ne : 2 * p.r ≠ 0 := by positivity
    have hfun : p.freePhase y₀ i = fun s ↦
        p.autonomousRate i * s +
          (p.linearNudgeCoeff i * p.perceivedControl y₀ i / p.r) * (1 - Real.exp (-p.r * s)) +
          (p.quadNudgeCoeff * (p.perceivedControl y₀ i) ^ 2 / (2 * p.r)) *
            (1 - Real.exp (-2 * p.r * s)) := by
      ext s; simp only [freePhase_def, hr0, ↓reduceIte]
    rw [hfun]
    have h1 : HasDerivAt (fun s ↦ p.autonomousRate i * s) (p.autonomousRate i) t := by
      simpa using (hasDerivAt_id t).const_mul (p.autonomousRate i)
    have he1 : HasDerivAt (fun s ↦ Real.exp (-p.r * s)) (Real.exp (-p.r * t) * (-p.r)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-p.r)).exp
    have he2 : HasDerivAt (fun s ↦ Real.exp (-2 * p.r * s))
        (Real.exp (-2 * p.r * t) * (-2 * p.r)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-2 * p.r)).exp
    have h2 : HasDerivAt
        (fun s ↦ (p.linearNudgeCoeff i * p.perceivedControl y₀ i / p.r) *
          (1 - Real.exp (-p.r * s)))
        (p.linearNudgeCoeff i * (p.perceivedControl y₀ i * Real.exp (-p.r * t))) t := by
      convert (he1.const_sub 1).const_mul
        (p.linearNudgeCoeff i * p.perceivedControl y₀ i / p.r) using 1
      field_simp [hr0]
    have h3 : HasDerivAt
        (fun s ↦ (p.quadNudgeCoeff * (p.perceivedControl y₀ i) ^ 2 / (2 * p.r)) *
          (1 - Real.exp (-2 * p.r * s)))
        (p.quadNudgeCoeff * (p.perceivedControl y₀ i * Real.exp (-p.r * t)) ^ 2) t := by
      convert (he2.const_sub 1).const_mul
        (p.quadNudgeCoeff * (p.perceivedControl y₀ i) ^ 2 / (2 * p.r)) using 1
      have hexp_sq : Real.exp (-p.r * t) ^ 2 = Real.exp (-2 * p.r * t) := by
        rw [← Real.exp_nat_mul]; ring_nf
      rw [mul_pow, hexp_sq]; field_simp [h2r_ne]
    rw [rateFactor_eq_polynomial]
    exact (h1.add h2).add h3

lemma contDiff_freePhase {n : ℕ} (p : TPBParams n) (y₀ : Fin n → ℝ) (i : Fin n) :
    ContDiff ℝ ⊤ (p.freePhase y₀ i) := by
  by_cases hr0 : p.r = 0
  · have hfun : p.freePhase y₀ i = fun s ↦ p.rateFactor i (p.perceivedControl y₀ i) 0 * s := by
      ext s; simp only [freePhase_def, hr0, ↓reduceIte]
    rw [hfun]; exact contDiff_const.mul contDiff_id
  · have hfun : p.freePhase y₀ i = fun s ↦
        p.autonomousRate i * s +
          (p.linearNudgeCoeff i * p.perceivedControl y₀ i / p.r) * (1 - Real.exp (-p.r * s)) +
          (p.quadNudgeCoeff * (p.perceivedControl y₀ i) ^ 2 / (2 * p.r)) *
            (1 - Real.exp (-2 * p.r * s)) := by
      ext s; simp only [freePhase_def, hr0, ↓reduceIte]
    rw [hfun]
    have h1 : ContDiff ℝ ⊤ (fun s ↦ p.autonomousRate i * s) := contDiff_const.mul contDiff_id
    have he1 : ContDiff ℝ ⊤ (fun s ↦ Real.exp (-p.r * s)) :=
      Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    have he2 : ContDiff ℝ ⊤ (fun s ↦ Real.exp (-2 * p.r * s)) :=
      Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    exact (h1.add (contDiff_const.mul (contDiff_const.sub he1))).add
      (contDiff_const.mul (contDiff_const.sub he2))

@[simp]
lemma freeFlowX_zero {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) (i : Fin n) :
    p.freeFlowX s₀ 0 i = s₀.x i := by
  rw [freeFlowX_def, freePhase_zero, zero_add]
  exact Real.tanh_artanh (mem_Ioo.mpr ⟨s₀.hx_gt i, s₀.hx_lt i⟩)

@[simp]
lemma freeFlowY_zero {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) (i : Fin n) :
    p.freeFlowY s₀ 0 i = s₀.y i := by
  rw [freeFlowY_def, mul_zero, Real.exp_zero, mul_one]

lemma freeFlowX_gt_neg_one {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) (t : ℝ) (i : Fin n) :
    -1 < p.freeFlowX s₀ t i := by
  rw [freeFlowX_def]; exact Real.neg_one_lt_tanh _

lemma freeFlowX_lt_one {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) (t : ℝ) (i : Fin n) :
    p.freeFlowX s₀ t i < 1 := by
  rw [freeFlowX_def]; exact Real.tanh_lt_one _

lemma freeFlowY_nonneg {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) (t : ℝ) (i : Fin n) :
    0 ≤ p.freeFlowY s₀ t i := by
  rw [freeFlowY_def]; exact mul_nonneg (s₀.hy_nonneg i) (Real.exp_nonneg _)

lemma freeFlowY_le_one {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin n) : p.freeFlowY s₀ t i ≤ 1 := by
  rw [freeFlowY_def]
  calc s₀.y i * Real.exp (-p.r * t) ≤ 1 * 1 :=
        mul_le_mul (s₀.hy_le_one i) (Real.exp_le_one_iff.mpr (by nlinarith [p.hr]))
          (Real.exp_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma hasDerivAt_freeFlowY {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun s ↦ p.freeFlowY s₀ s i) (p.nudgeDrift (p.freeFlowY s₀ t) i) t := by
  have he : HasDerivAt (fun s ↦ Real.exp (-p.r * s)) (Real.exp (-p.r * t) * (-p.r)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-p.r)).exp
  have hd : HasDerivAt (fun s ↦ p.freeFlowY s₀ s i)
      (s₀.y i * (Real.exp (-p.r * t) * (-p.r))) t := by
    simpa only [freeFlowY_def] using he.const_mul (s₀.y i)
  convert hd using 1
  rw [nudgeDrift_def, freeFlowY_def]; ring

lemma hasDerivAt_freeFlowX {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun s ↦ p.freeFlowX s₀ s i)
      (p.intentionDrift (p.freeFlowX s₀ t) (p.freeFlowY s₀ t) i) t := by
  have hφ := (p.hasDerivAt_freePhase s₀.y i t).add_const (Real.artanh (s₀.x i))
  have htanh := Real.hasDerivAt_tanh_one_sub_sq (p.freePhase s₀.y i t + Real.artanh (s₀.x i))
  have hcomp : HasDerivAt (fun s ↦ p.freeFlowX s₀ s i)
      ((1 - Real.tanh (p.freePhase s₀.y i t + Real.artanh (s₀.x i)) ^ 2) *
        p.rateFactor i (p.perceivedControl s₀.y i) t) t := by
    have hfun : (fun s ↦ p.freeFlowX s₀ s i) =
        Real.tanh ∘ fun s ↦ p.freePhase s₀.y i s + Real.artanh (s₀.x i) := by
      ext s; exact p.freeFlowX_def s₀ s i
    rw [hfun]; exact htanh.comp t hφ
  convert hcomp using 1
  have hy_fun : p.freeFlowY s₀ t = fun j ↦ s₀.y j * Real.exp (-p.r * t) := by
    ext j; exact p.freeFlowY_def s₀ t j
  rw [hy_fun, p.intentionDrift_eq_rateFactor (p.freeFlowX s₀ t) s₀.y i t, freeFlowX_def]; ring

/-- Proposition 1 (`PROP:Cinfty`): on any action-free interval, $x_i$ is $C^\infty$. -/
theorem contDiff_freeFlowX {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) (i : Fin n) :
    ContDiff ℝ ⊤ (fun t ↦ p.freeFlowX s₀ t i) := by
  have hfun : (fun t ↦ p.freeFlowX s₀ t i) =
      fun t ↦ Real.tanh (p.freePhase s₀.y i t + Real.artanh (s₀.x i)) := by
    ext t; exact p.freeFlowX_def s₀ t i
  rw [hfun]; exact Real.contDiff_tanh.comp ((p.contDiff_freePhase s₀.y i).add contDiff_const)

/-- Smoothness ($C^\infty$) of the nudge trajectory $y_i$ on any action-free interval. -/
theorem contDiff_freeFlowY {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) (i : Fin n) :
    ContDiff ℝ ⊤ (fun t ↦ p.freeFlowY s₀ t i) := by
  have hfun : (fun t ↦ p.freeFlowY s₀ t i) = fun t ↦ s₀.y i * Real.exp (-p.r * t) := by
    ext t; exact p.freeFlowY_def s₀ t i
  rw [hfun]; exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

/-- Semigroup property of `freeFlowX` under time translation. -/
lemma freeFlowX_add {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) {t₁ : ℝ} (ht₁ : 0 ≤ t₁)
    (t₂ : ℝ) (i : Fin n) :
    p.freeFlowX s₀ (t₁ + t₂) i = p.freeFlowX (p.freeFlowState s₀ ht₁) t₂ i := by
  rw [freeFlowX_def, freeFlowX_def, freeFlowState_x, freeFlowState_y, freeFlowX_def,
    Real.artanh_tanh]
  congr 1
  by_cases hr0 : p.r = 0
  · have hy_eq : p.freeFlowY s₀ t₁ = s₀.y := by
      ext j; rw [freeFlowY_def, hr0, neg_zero, zero_mul, Real.exp_zero, mul_one]
    simp only [freePhase_def, hr0, ↓reduceIte, hy_eq]; ring
  · have h2r_ne : 2 * p.r ≠ 0 := by
      have : 0 < p.r := lt_of_le_of_ne p.hr (Ne.symm hr0); positivity
    have hy_fun : p.freeFlowY s₀ t₁ = fun j ↦ s₀.y j * Real.exp (-p.r * t₁) := by
      ext j; exact p.freeFlowY_def s₀ t₁ j
    have hpc : p.perceivedControl (p.freeFlowY s₀ t₁) i =
        p.perceivedControl s₀.y i * Real.exp (-p.r * t₁) := by
      rw [hy_fun]; exact p.perceivedControl_exp_scale s₀.y (Real.exp (-p.r * t₁)) i
    simp only [freePhase_def, hr0, ↓reduceIte]
    rw [hpc, show -p.r * (t₁ + t₂) = -p.r * t₁ + -p.r * t₂ by ring,
      show -2 * p.r * (t₁ + t₂) = -2 * p.r * t₁ + -2 * p.r * t₂ by ring,
      Real.exp_add, Real.exp_add, mul_pow,
      show Real.exp (-p.r * t₁) ^ 2 = Real.exp (-2 * p.r * t₁) by rw [← Real.exp_nat_mul]; ring_nf]
    field_simp [hr0, h2r_ne]; ring

/-- Semigroup property of `freeFlowY` under time translation. -/
lemma freeFlowY_add {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) {t₁ : ℝ} (ht₁ : 0 ≤ t₁)
    (t₂ : ℝ) (i : Fin n) :
    p.freeFlowY s₀ (t₁ + t₂) i = p.freeFlowY (p.freeFlowState s₀ ht₁) t₂ i := by
  rw [freeFlowY_def, freeFlowY_def, freeFlowState_y, freeFlowY_def]
  rw [show -p.r * (t₁ + t₂) = -p.r * t₁ + -p.r * t₂ by ring, Real.exp_add, mul_assoc]

/-- Uniqueness of $C^1$ solutions to the action-free ODE system on `[a, b]`. -/
theorem unique_freeFlow {n : ℕ} (p : TPBParams n) {a b : ℝ} (_hab : a ≤ b) (s₀ : TPBState n)
    {x y : ℝ → Fin n → ℝ}
    (hx_cont : ∀ i, ContinuousOn (fun t ↦ x t i) (Icc a b))
    (hy_cont : ∀ i, ContinuousOn (fun t ↦ y t i) (Icc a b))
    (hx_deriv : ∀ i, ∀ t ∈ Ico a b,
      HasDerivWithinAt (fun s ↦ x s i) (p.intentionDrift (x t) (y t) i) (Ici t) t)
    (hy_deriv : ∀ i, ∀ t ∈ Ico a b,
      HasDerivWithinAt (fun s ↦ y s i) (p.nudgeDrift (y t) i) (Ici t) t)
    (hx_mem : ∀ i, ∀ t ∈ Icc a b, x t i ∈ Icc (-1 : ℝ) 1)
    (hx_init : ∀ i, x a i = s₀.x i)
    (hy_init : ∀ i, y a i = s₀.y i) :
    ∀ t ∈ Icc a b, ∀ i,
      x t i = p.freeFlowX s₀ (t - a) i ∧ y t i = p.freeFlowY s₀ (t - a) i := by
  have hy_eq : ∀ i, ∀ t ∈ Icc a b, y t i = p.freeFlowY s₀ (t - a) i := by
    intro i
    let Kr : NNReal := ⟨p.r, p.hr⟩
    have hlip : ∀ _t ∈ Ico a b, LipschitzOnWith Kr (fun u : ℝ ↦ -p.r * u) univ := by
      intro _ _; rw [lipschitzOnWith_iff_dist_le_mul]; intro u _ v _
      rw [Real.dist_eq, Real.dist_eq, show -p.r * u - -p.r * v = -p.r * (u - v) by ring,
        abs_mul, abs_neg, abs_of_nonneg p.hr]; rfl
    have hg_deriv : ∀ t ∈ Ico a b,
        HasDerivWithinAt (fun s ↦ p.freeFlowY s₀ (s - a) i)
          (-p.r * p.freeFlowY s₀ (t - a) i) (Ici t) t := by
      intro t _
      have hd : HasDerivWithinAt (fun s ↦ p.freeFlowY s₀ (s - a) i)
          (p.nudgeDrift (p.freeFlowY s₀ (t - a)) i * 1) (Ici t) t := by
        simpa [Function.comp_def] using ((p.hasDerivAt_freeFlowY s₀ i (t - a)).comp t
          ((hasDerivAt_id t).sub_const a)).hasDerivWithinAt
      convert hd using 1; rw [nudgeDrift_def]; ring
    have hdist := dist_le_of_trajectories_ODE_of_mem (δ := 0) hlip (hy_cont i) (hy_deriv i)
      (fun _ _ ↦ mem_univ _)
      ((p.contDiff_freeFlowY s₀ i).continuous.comp
        (continuous_id.sub continuous_const)).continuousOn
      hg_deriv (fun _ _ ↦ mem_univ _) (by simp [hy_init i])
    intro t ht; have h0 := hdist t ht; rw [zero_mul, dist_le_zero] at h0; exact h0
  intro t ht i
  refine ⟨?_, hy_eq i t ht⟩
  have hγ_eq : ∀ s ∈ Ico a b,
      p.perceivedControl (y s) i = p.perceivedControl s₀.y i * Real.exp (-p.r * (s - a)) := by
    intro s hs
    have hy_fun : y s = fun j ↦ s₀.y j * Real.exp (-p.r * (s - a)) := by
      ext j; rw [hy_eq j s (Ico_subset_Icc_self hs), freeFlowY_def]
    rw [hy_fun]; exact p.perceivedControl_exp_scale s₀.y (Real.exp (-p.r * (s - a))) i
  let M_rate : ℝ := p.maxIntentionSpeed
  have hM0 : 0 ≤ M_rate := le_of_lt p.maxIntentionSpeed_pos
  have hM_rate : ∀ s ∈ Ico a b, |p.rateFactor i (p.perceivedControl s₀.y i) (s - a)| ≤ M_rate := by
    intro s hs
    have hy_mem : ∀ j : Fin n, 0 ≤ p.freeFlowY s₀ (s - a) j ∧ p.freeFlowY s₀ (s - a) j ≤ 1 :=
      fun j ↦ ⟨p.freeFlowY_nonneg s₀ (s - a) j, p.freeFlowY_le_one s₀ (sub_nonneg.mpr hs.1) j⟩
    have h0_mem : ∀ j : Fin n, -1 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
    have hdrift := p.abs_intentionDrift_le h0_mem hy_mem i
    have hy_fun : p.freeFlowY s₀ (s - a) = fun j ↦ s₀.y j * Real.exp (-p.r * (s - a)) := by
      ext j; exact p.freeFlowY_def s₀ (s - a) j
    rw [hy_fun, p.intentionDrift_eq_rateFactor (fun _ ↦ (0 : ℝ)) s₀.y i (s - a)] at hdrift
    simpa [M_rate] using hdrift
  let Kx : NNReal := ⟨2 * M_rate, by positivity [p.maxIntentionSpeed_pos]⟩
  let vx : ℝ → ℝ → ℝ := fun s u ↦ p.rateFactor i (p.perceivedControl s₀.y i) (s - a) * (1 - u ^ 2)
  have hlip_x : ∀ s ∈ Ico a b, LipschitzOnWith Kx (vx s) (Icc (-1 : ℝ) 1) := by
    intro s hs; rw [lipschitzOnWith_iff_dist_le_mul]; intro u hu v hv
    rw [Real.dist_eq, Real.dist_eq,
      show vx s u - vx s v =
        p.rateFactor i (p.perceivedControl s₀.y i) (s - a) * (-(u + v) * (u - v)) by
        dsimp only [vx]; ring,
      abs_mul, abs_mul, abs_neg]
    have huv : |u + v| ≤ 2 := abs_le.mpr ⟨by linarith [hu.1, hv.1], by linarith [hu.2, hv.2]⟩
    calc |p.rateFactor i (p.perceivedControl s₀.y i) (s - a)| * (|u + v| * |u - v|)
        ≤ M_rate * (2 * |u - v|) :=
          mul_le_mul (hM_rate s hs) (mul_le_mul_of_nonneg_right huv (abs_nonneg _))
            (by positivity) hM0
      _ = (Kx : ℝ) * |u - v| := by change M_rate * (2 * |u - v|) = (2 * M_rate) * |u - v|; ring
  have hf_deriv : ∀ s ∈ Ico a b, HasDerivWithinAt (fun r' ↦ x r' i) (vx s (x s i)) (Ici s) s := by
    intro s hs; have hd := hx_deriv i s hs
    have hv : p.intentionDrift (x s) (y s) i = vx s (x s i) := by
      rw [intentionDrift_def, hγ_eq s hs]; dsimp only [vx]; rw [rateFactor_def]; ring
    rwa [hv] at hd
  have hg_deriv : ∀ s ∈ Ico a b,
      HasDerivWithinAt (fun r' ↦ p.freeFlowX s₀ (r' - a) i)
        (vx s (p.freeFlowX s₀ (s - a) i)) (Ici s) s := by
    intro s _
    have hd : HasDerivWithinAt (fun r' ↦ p.freeFlowX s₀ (r' - a) i)
        (p.intentionDrift (p.freeFlowX s₀ (s - a)) (p.freeFlowY s₀ (s - a)) i * 1) (Ici s) s := by
      simpa [Function.comp_def] using ((p.hasDerivAt_freeFlowX s₀ i (s - a)).comp s
        ((hasDerivAt_id s).sub_const a)).hasDerivWithinAt
    convert hd using 1
    have hy_fun : p.freeFlowY s₀ (s - a) = fun j ↦ s₀.y j * Real.exp (-p.r * (s - a)) := by
      ext j; exact p.freeFlowY_def s₀ (s - a) j
    rw [hy_fun, p.intentionDrift_eq_rateFactor (p.freeFlowX s₀ (s - a)) s₀.y i (s - a)]
    dsimp only [vx]; ring
  have hdist := dist_le_of_trajectories_ODE_of_mem (δ := 0) hlip_x (hx_cont i) hf_deriv
    (fun s hs ↦ hx_mem i s (Ico_subset_Icc_self hs))
    ((p.contDiff_freeFlowX s₀ i).continuous.comp (continuous_id.sub continuous_const)).continuousOn
    hg_deriv (fun s _ ↦ ⟨le_of_lt (p.freeFlowX_gt_neg_one s₀ (s - a) i),
      le_of_lt (p.freeFlowX_lt_one s₀ (s - a) i)⟩)
    (by simp [hx_init i])
  have h0 := hdist t ht; rw [zero_mul, dist_le_zero] at h0; exact h0

private lemma freeFlowX_sub_le_maxSpeed {n : ℕ} (p : TPBParams n) (s : TPBState n) {δ : ℝ}
    (hδ : 0 ≤ δ) (i : Fin n) :
    p.freeFlowX s δ i - s.x i ≤ p.maxIntentionSpeed * δ := by
  by_cases hδ0 : δ = 0
  · subst hδ0; simp
  · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hδ0)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ p.freeFlowX s t i)
      (fun t ↦ p.intentionDrift (p.freeFlowX s t) (p.freeFlowY s t) i) hδ_pos
      (p.contDiff_freeFlowX s i).continuous.continuousOn
      (fun t _ ↦ p.hasDerivAt_freeFlowX s i t)
    rw [sub_zero, eq_div_iff (ne_of_gt hδ_pos), freeFlowX_zero] at hslope
    have hy_mem : ∀ j, 0 ≤ p.freeFlowY s c j ∧ p.freeFlowY s c j ≤ 1 := fun j ↦
      ⟨p.freeFlowY_nonneg s c j, p.freeFlowY_le_one s (le_of_lt hc.1) j⟩
    have hx_mem : ∀ j, -1 ≤ p.freeFlowX s c j ∧ p.freeFlowX s c j ≤ 1 := fun j ↦
      ⟨le_of_lt (p.freeFlowX_gt_neg_one s c j), le_of_lt (p.freeFlowX_lt_one s c j)⟩
    have hbd := le_trans (le_abs_self _) (p.abs_intentionDrift_le hx_mem hy_mem i)
    rw [← hslope]; exact mul_le_mul_of_nonneg_right hbd hδ

@[simp]
lemma resetState_eq_self {n : ℕ} (p : TPBParams n) {s : TPBState n} (hs : ∀ i, s.x i < p.τ) :
    p.resetState s = s := by
  ext i
  · rw [resetState_x, ite_eq_right_iff.mpr (fun h ↦ False.elim (not_lt_of_ge h (hs i)))]
  · rw [resetState_y, ite_eq_right_iff.mpr (fun h ↦ False.elim (not_lt_of_ge h (hs i)))]

lemma resetState_lt_τ {n : ℕ} (p : TPBParams n) (s : TPBState n) (i : Fin n) :
    (p.resetState s).x i < p.τ := by
  rw [resetState_x]; split_ifs with h
  · exact p.hτ_pos
  · exact not_le.mp h

/-- Step duration from state `s` (with `∀ i, s.x i < p.τ`) to the next threshold crossing, or `1`
if no individual ever reaches `p.τ`. -/
noncomputable def nextStepDelta {n : ℕ} (p : TPBParams n) (s : TPBState n) : ℝ := by
  classical
  exact if _ : ∃ i, ∃ δ > 0, p.τ ≤ p.freeFlowX s δ i then
    sInf {δ : ℝ | 0 < δ ∧ ∃ i, p.τ ≤ p.freeFlowX s δ i}
  else
    1

lemma nextStepDelta_pos {n : ℕ} (p : TPBParams n) {s : TPBState n} (hs : ∀ i, s.x i < p.τ) :
    0 < p.nextStepDelta s := by
  classical
  unfold nextStepDelta
  split_ifs with h
  · obtain ⟨i₀, δ₀, hδ₀_pos, hδ₀_ge⟩ := h
    let S := {δ : ℝ | 0 < δ ∧ ∃ i, p.τ ≤ p.freeFlowX s δ i}
    have hV : 0 < p.maxIntentionSpeed := p.maxIntentionSpeed_pos
    let m : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨i₀⟩)
      (fun i ↦ (p.τ - s.x i) / p.maxIntentionSpeed)
    have hm_pos : 0 < m :=
      (Finset.lt_inf'_iff _).mpr fun i _ ↦ div_pos (sub_pos.mpr (hs i)) hV
    have hm_lb : ∀ δ ∈ S, m ≤ δ := by
      intro δ ⟨hδ_pos, i, hi_ge⟩
      have hdiff := p.freeFlowX_sub_le_maxSpeed s (le_of_lt hδ_pos) i
      exact le_trans (Finset.inf'_le _ (mem_univ i)) ((div_le_iff₀ hV).mpr (by linarith))
    exact lt_of_lt_of_le hm_pos (le_csInf ⟨δ₀, hδ₀_pos, i₀, hδ₀_ge⟩ hm_lb)
  · norm_num

lemma nextStepDelta_spec {n : ℕ} (p : TPBParams n) {s : TPBState n} (hs : ∀ i, s.x i < p.τ) :
    (∀ t, 0 ≤ t → t < p.nextStepDelta s → ∀ i, p.freeFlowX s t i < p.τ) ∧
    ((∃ i, p.τ ≤ p.freeFlowX s (p.nextStepDelta s) i) ∨
      (p.nextStepDelta s = 1 ∧ ∀ i, ∀ t ≥ 0, p.freeFlowX s t i < p.τ)) := by
  classical
  unfold nextStepDelta
  split_ifs with h
  · obtain ⟨i₀, δ₀, hδ₀_pos, hδ₀_ge⟩ := h
    let S := {δ : ℝ | 0 < δ ∧ ∃ i, p.τ ≤ p.freeFlowX s δ i}
    have hS_ne : S.Nonempty := ⟨δ₀, hδ₀_pos, i₀, hδ₀_ge⟩
    have hS_bdd : BddBelow S := ⟨0, fun δ hδ ↦ le_of_lt hδ.1⟩
    set δs := sInf S
    have hlt : ∀ t, 0 ≤ t → t < δs → ∀ i, p.freeFlowX s t i < p.τ := by
      intro t ht0 ht_lt i
      by_cases ht_eq : t = 0
      · subst ht_eq; simpa using hs i
      · by_contra hnot; push Not at hnot
        exact not_lt_of_ge (csInf_le hS_bdd ⟨lt_of_le_of_ne ht0 (Ne.symm ht_eq), i, hnot⟩) ht_lt
    refine ⟨hlt, Or.inl ?_⟩
    by_contra hnone; push Not at hnone
    have hall : ∀ᶠ δ in 𝓝 δs, ∀ i, p.freeFlowX s δ i < p.τ := eventually_all.mpr fun i ↦
      (p.contDiff_freeFlowX s i).continuous.continuousAt.eventually (Iio_mem_nhds (hnone i))
    obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp hall
    obtain ⟨δ₁, hδ₁_mem, hδ₁_lt⟩ := exists_lt_of_csInf_lt hS_ne (by linarith : δs < δs + ε / 2)
    have hδ₁_ge : δs ≤ δ₁ := csInf_le hS_bdd hδ₁_mem
    have hdist : dist δ₁ δs < ε := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hδ₁_ge)]; linarith
    obtain ⟨_, i₁, hi₁⟩ := hδ₁_mem
    exact not_lt_of_ge hi₁ (hε hdist i₁)
  · push Not at h
    refine ⟨fun t ht0 _ i ↦ ?_, Or.inr ⟨rfl, fun i t ht0 ↦ ?_⟩⟩
    · by_cases ht_eq : t = 0
      · subst ht_eq; simpa using hs i
      · exact h i t (lt_of_le_of_ne ht0 (Ne.symm ht_eq))
    · by_cases ht_eq : t = 0
      · subst ht_eq; simpa using hs i
      · exact h i t (lt_of_le_of_ne ht0 (Ne.symm ht_eq))

/-- Recursive sequence of post-event states and event/checkpoint times `(T_k, s_k)`. -/
noncomputable def eventStep {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) (k : ℕ) :
    ℝ × TPBState n :=
  Nat.rec (motive := fun _ ↦ ℝ × TPBState n) (0, p.resetState s₀)
    (fun _ prev ↦
      let s' := p.resetState prev.2
      let δ := p.nextStepDelta s'
      let sMinus := p.freeFlowState s' (le_of_lt (p.nextStepDelta_pos (p.resetState_lt_τ s')))
      (prev.1 + δ, p.resetState sMinus)) k

@[simp]
lemma eventStep_zero {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) :
    p.eventStep s₀ 0 = (0, p.resetState s₀) := rfl

lemma eventStep_state_lt_τ {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) (k : ℕ) (i : Fin n) :
    (p.eventStep s₀ k).2.x i < p.τ := by
  cases k with
  | zero => exact p.resetState_lt_τ s₀ i
  | succ k => exact p.resetState_lt_τ _ i

lemma resetState_eventStep_snd {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) (k : ℕ) :
    p.resetState (p.eventStep s₀ k).2 = (p.eventStep s₀ k).2 :=
  p.resetState_eq_self (p.eventStep_state_lt_τ s₀ k)

lemma eventStep_succ {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) (k : ℕ) :
    p.eventStep s₀ (k + 1) =
      let δ := p.nextStepDelta (p.eventStep s₀ k).2
      let sMinus := p.freeFlowState (p.eventStep s₀ k).2
        (le_of_lt (p.nextStepDelta_pos (p.eventStep_state_lt_τ s₀ k)))
      ((p.eventStep s₀ k).1 + δ, p.resetState sMinus) := by
  have hrec : p.eventStep s₀ (k + 1) =
      let s' := p.resetState (p.eventStep s₀ k).2
      let δ := p.nextStepDelta s'
      let sMinus := p.freeFlowState s' (le_of_lt (p.nextStepDelta_pos (p.resetState_lt_τ s')))
      ((p.eventStep s₀ k).1 + δ, p.resetState sMinus) := rfl
  rw [hrec]; simp only [p.resetState_eventStep_snd s₀ k]

lemma eventStep_time_strictMono {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) :
    StrictMono (fun k ↦ (p.eventStep s₀ k).1) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [p.eventStep_succ s₀ k]; dsimp only
  linarith [p.nextStepDelta_pos (p.eventStep_state_lt_τ s₀ k)]

/-- Non-Zeno property: event/checkpoint times diverge to $\infty$ as $k \to \infty$. -/
theorem tendsto_eventStep_time {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) :
    Tendsto (fun k ↦ (p.eventStep s₀ k).1) atTop atTop := by
  let V := p.maxIntentionSpeed
  have hV : 0 < V := p.maxIntentionSpeed_pos
  let Δ : ℝ := min 1 (p.τ / V)
  have hΔ_pos : 0 < Δ := lt_min zero_lt_one (div_pos p.hτ_pos hV)
  have hblock : ∀ k : ℕ, (p.eventStep s₀ k).1 + Δ ≤ (p.eventStep s₀ (k + (n + 1))).1 := by
    intro k
    by_cases hnoact : ∃ j ∈ Finset.range (n + 1),
        ∀ i, p.τ ≤ (p.freeFlowState (p.eventStep s₀ (k + j)).2
          (le_of_lt (p.nextStepDelta_pos (p.eventStep_state_lt_τ s₀ (k + j))))).x i → False
    · obtain ⟨j, hj_mem, hj⟩ := hnoact
      have hspec := (p.nextStepDelta_spec (p.eventStep_state_lt_τ s₀ (k + j))).2
      have hδ1 : p.nextStepDelta (p.eventStep s₀ (k + j)).2 = 1 := by
        rcases hspec with ⟨i, hi⟩ | ⟨h1, _⟩
        · exfalso; exact hj i hi
        · exact h1
      have hmono := (p.eventStep_time_strictMono s₀).monotone
      have hj_le : k + j ≤ k + n := by have := Finset.mem_range.mp hj_mem; omega
      have hstep : (p.eventStep s₀ (k + j)).1 + 1 = (p.eventStep s₀ (k + j + 1)).1 := by
        rw [p.eventStep_succ s₀ (k + j)]; dsimp only; rw [hδ1]
      calc (p.eventStep s₀ k).1 + Δ
          ≤ (p.eventStep s₀ (k + j)).1 + 1 := by
            linarith [hmono (Nat.le_add_right k j), min_le_left (1 : ℝ) (p.τ / V)]
        _ = (p.eventStep s₀ (k + j + 1)).1 := hstep
        _ ≤ (p.eventStep s₀ (k + (n + 1))).1 := hmono (by omega)
    · push Not at hnoact
      choose actor hactor using hnoact
      have hlt_card : (Finset.image (fun j : Fin (n + 1) ↦ actor j.1 (Finset.mem_range.mpr j.2))
          Finset.univ).card < (Finset.univ : Finset (Fin (n + 1))).card := by
        calc (Finset.image _ Finset.univ).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
          _ < (Finset.univ : Finset (Fin (n + 1))).card := by
            rw [Finset.card_univ, Fintype.card_fin, Fintype.card_fin]; omega
      obtain ⟨a, _, b, _, hab_ne, hab_eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
        hlt_card (fun x _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ x))
      wlog hab : a < b generalizing a b
      · exact this b (Finset.mem_univ b) a (Finset.mem_univ a) hab_ne.symm hab_eq.symm
          (lt_of_le_of_ne (not_lt.mp hab) hab_ne.symm)
      set i := actor a.1 (Finset.mem_range.mpr a.2)
      have hxi_zero : (p.eventStep s₀ (k + a.1 + 1)).2.x i = 0 := by
        have ha_act : p.τ ≤ (p.freeFlowState (p.eventStep s₀ (k + a.1)).2
            (le_of_lt (p.nextStepDelta_pos (p.eventStep_state_lt_τ s₀ (k + a.1))))).x i :=
          (hactor a.1 (Finset.mem_range.mpr a.2)).1
        rw [freeFlowState_x] at ha_act
        rw [p.eventStep_succ s₀ (k + a.1), resetState_x, freeFlowState_x]
        simp [ha_act]
      have hgrowth : ∀ m : ℕ,
          (p.eventStep s₀ (k + a.1 + 1 + m)).2.x i - (p.eventStep s₀ (k + a.1 + 1)).2.x i ≤
            V * ((p.eventStep s₀ (k + a.1 + 1 + m)).1 - (p.eventStep s₀ (k + a.1 + 1)).1) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          set idx := k + a.1 + 1 + m
          set δ := p.nextStepDelta (p.eventStep s₀ idx).2
          have hδ_pos : 0 < δ := p.nextStepDelta_pos (p.eventStep_state_lt_τ s₀ idx)
          have hseg := p.freeFlowX_sub_le_maxSpeed (p.eventStep s₀ idx).2 (le_of_lt hδ_pos) i
          have hreset_le : (p.eventStep s₀ (idx + 1)).2.x i ≤
              p.freeFlowX (p.eventStep s₀ idx).2 δ i := by
            rw [p.eventStep_succ s₀ idx, resetState_x, freeFlowState_x]
            split_ifs with hge
            · linarith [p.hτ_pos]
            · exact le_rfl
          have ht_step : (p.eventStep s₀ (idx + 1)).1 = (p.eventStep s₀ idx).1 + δ := by
            rw [p.eventStep_succ s₀ idx]
          have hidx_succ : k + a.1 + 1 + (m + 1) = idx + 1 := by omega
          rw [hidx_succ, ht_step]; linarith
      set m := b.1 - (a.1 + 1)
      have hgm := hgrowth m
      rw [show k + a.1 + 1 + m = k + b.1 by omega, hxi_zero, sub_zero] at hgm
      set δb := p.nextStepDelta (p.eventStep s₀ (k + b.1)).2
      have hδb_pos : 0 < δb := p.nextStepDelta_pos (p.eventStep_state_lt_τ s₀ (k + b.1))
      have hb_act : p.τ ≤ p.freeFlowX (p.eventStep s₀ (k + b.1)).2 δb i := by
        have := (hactor b.1 (Finset.mem_range.mpr b.2)).1
        rw [freeFlowState_x] at this
        simpa only [i, hab_eq, δb] using this
      have hseg_b := p.freeFlowX_sub_le_maxSpeed (p.eventStep s₀ (k + b.1)).2 (le_of_lt hδb_pos) i
      have hτ_le : p.τ ≤
          V * ((p.eventStep s₀ (k + b.1 + 1)).1 - (p.eventStep s₀ (k + a.1 + 1)).1) := by
        rw [show (p.eventStep s₀ (k + b.1 + 1)).1 = (p.eventStep s₀ (k + b.1)).1 + δb by
          rw [p.eventStep_succ s₀ (k + b.1)]]
        nlinarith
      have hdiv_le : Δ ≤ (p.eventStep s₀ (k + b.1 + 1)).1 - (p.eventStep s₀ (k + a.1 + 1)).1 :=
        le_trans (min_le_right _ _) ((div_le_iff₀ hV).mpr (by linarith))
      have hmono := (p.eventStep_time_strictMono s₀).monotone
      have hb_le : k + b.1 + 1 ≤ k + (n + 1) := by have := b.isLt; omega
      calc (p.eventStep s₀ k).1 + Δ
          ≤ (p.eventStep s₀ (k + a.1 + 1)).1 + Δ := by
            linarith [hmono (by omega : k ≤ k + a.1 + 1)]
        _ ≤ (p.eventStep s₀ (k + b.1 + 1)).1 := by linarith
        _ ≤ (p.eventStep s₀ (k + (n + 1))).1 := hmono hb_le
  have hlinear : ∀ q : ℕ, (q : ℝ) * Δ ≤ (p.eventStep s₀ (q * (n + 1))).1 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith [hblock (q * (n + 1))]
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨q, hq⟩ := exists_nat_gt (B / Δ)
  refine ⟨q * (n + 1), fun k hk ↦ ?_⟩
  have h1 : B < (q : ℝ) * Δ := (div_lt_iff₀ hΔ_pos).mp hq
  have h2 := (p.eventStep_time_strictMono s₀).monotone hk
  linarith [hlinear q]

lemma exists_eventStep_bracket {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) {t : ℝ} (ht : 0 ≤ t) :
    ∃ k : ℕ, (p.eventStep s₀ k).1 ≤ t ∧ t < (p.eventStep s₀ (k + 1)).1 := by
  classical
  have hex : ∃ m : ℕ, t < (p.eventStep s₀ m).1 := by
    obtain ⟨m, hm⟩ := (tendsto_atTop_atTop.mp (p.tendsto_eventStep_time s₀)) (t + 1)
    exact ⟨m, by linarith [hm m le_rfl]⟩
  let m₀ := Nat.find hex
  have hm₀ : t < (p.eventStep s₀ m₀).1 := Nat.find_spec hex
  have hm₀_pos : 0 < m₀ := by
    by_contra h0
    have heq0 : m₀ = 0 := by omega
    rw [heq0, eventStep_zero] at hm₀; linarith
  refine ⟨m₀ - 1, ?_, ?_⟩
  · by_contra hgt; push Not at hgt
    exact Nat.find_min hex (Nat.sub_lt hm₀_pos zero_lt_one) hgt
  · rwa [Nat.sub_add_cancel hm₀_pos]

/-- Constructive global hybrid trajectory on $[0, \infty)$ starting from `s₀`. -/
noncomputable def hybridTrajectory {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) (t : ℝ) :
    TPBState n :=
  if ht : 0 ≤ t then
    let k := Classical.choose (p.exists_eventStep_bracket s₀ ht)
    p.freeFlowState (p.eventStep s₀ k).2
      (sub_nonneg.mpr (Classical.choose_spec (p.exists_eventStep_bracket s₀ ht)).1)
  else
    p.resetState s₀

/-- Helper showing `hybridTrajectory` on `[T k, T (k + 1))` equals `freeFlowState`. -/
lemma hybridTrajectory_on_interval {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) {t : ℝ} (ht : 0 ≤ t)
    {k : ℕ} (hk1 : (p.eventStep s₀ k).1 ≤ t) (hk2 : t < (p.eventStep s₀ (k + 1)).1) :
    p.hybridTrajectory s₀ t = p.freeFlowState (p.eventStep s₀ k).2 (sub_nonneg.mpr hk1) := by
  have hdef : p.hybridTrajectory s₀ t =
      p.freeFlowState (p.eventStep s₀ (Classical.choose (p.exists_eventStep_bracket s₀ ht))).2
        (sub_nonneg.mpr (Classical.choose_spec (p.exists_eventStep_bracket s₀ ht)).1) := by
    simp only [hybridTrajectory, ht, ↓reduceDIte]
  rw [hdef]
  set k' := Classical.choose (p.exists_eventStep_bracket s₀ ht)
  obtain ⟨hk'1, hk'2⟩ := Classical.choose_spec (p.exists_eventStep_bracket s₀ ht)
  have hmono := p.eventStep_time_strictMono s₀
  have hk_eq : k' = k := by
    apply le_antisymm
    · by_contra hgt; linarith [hmono.monotone (by omega : k + 1 ≤ k')]
    · by_contra hgt; linarith [hmono.monotone (by omega : k' + 1 ≤ k)]
  subst hk_eq; rfl

/-- The constructive `hybridTrajectory` satisfies `IsHybridTrajectory`. -/
theorem isHybridTrajectory_hybridTrajectory {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) :
    p.IsHybridTrajectory s₀ (p.hybridTrajectory s₀) := by
  let T : ℕ → ℝ := fun k ↦ (p.eventStep s₀ k).1
  have hT0 : T 0 = 0 := rfl
  have hT_mono : StrictMono T := p.eventStep_time_strictMono s₀
  have htraj_Tk : ∀ k, p.hybridTrajectory s₀ (T k) = (p.eventStep s₀ k).2 := by
    intro k
    have hTk0 : 0 ≤ T k := by rw [← hT0]; exact hT_mono.monotone (Nat.zero_le k)
    rw [p.hybridTrajectory_on_interval s₀ hTk0 le_rfl (hT_mono (Nat.lt_succ_self k))]
    ext i
    · rw [freeFlowState_x, sub_self, freeFlowX_zero]
    · rw [freeFlowState_y, sub_self, freeFlowY_zero]
  have htraj0 : p.hybridTrajectory s₀ 0 = p.resetState s₀ := by
    rw [← hT0, htraj_Tk 0]; rfl
  refine ⟨T, hT0, hT_mono, p.tendsto_eventStep_time s₀, htraj0, fun k ↦ ⟨?_, ?_⟩⟩
  · intro t htk htk1
    have ht0 : 0 ≤ t := le_trans (by rw [← hT0]; exact hT_mono.monotone (Nat.zero_le k)) htk
    have hT_succ : T (k + 1) = T k + p.nextStepDelta (p.eventStep s₀ k).2 := by
      simp only [T, p.eventStep_succ]
    refine ⟨sub_nonneg.mpr htk, ?_, ?_⟩
    · rw [p.hybridTrajectory_on_interval s₀ ht0 htk htk1, htraj_Tk k]
    · rw [p.hybridTrajectory_on_interval s₀ ht0 htk htk1]
      intro i
      rw [freeFlowState_x]
      exact (p.nextStepDelta_spec (p.eventStep_state_lt_τ s₀ k)).1 (t - T k)
        (sub_nonneg.mpr htk) (by linarith) i
  · rw [htraj_Tk (k + 1), htraj_Tk k]
    have hT_succ : T (k + 1) - T k = p.nextStepDelta (p.eventStep s₀ k).2 := by
      have : T (k + 1) = T k + p.nextStepDelta (p.eventStep s₀ k).2 := by
        simp only [T, p.eventStep_succ]
      linarith
    have hreset : (p.eventStep s₀ (k + 1)).2 =
        p.resetState (p.freeFlowState (p.eventStep s₀ k).2
          (sub_nonneg.mpr (le_of_lt (hT_mono (Nat.lt_succ_self k))))) := by
      rw [p.eventStep_succ s₀ k]; dsimp only [T]; congr 2; exact hT_succ.symm
    refine ⟨hreset, ?_⟩
    rcases (p.nextStepDelta_spec (p.eventStep_state_lt_τ s₀ k)).2 with ⟨i, hi⟩ | ⟨h1, hnever⟩
    · refine Or.inl ⟨i, ?_⟩
      rw [freeFlowState_x, hT_succ]
      exact hi
    · exact Or.inr ⟨by linarith, fun i t ht ↦ hnever i (t - T k) (sub_nonneg.mpr ht)⟩

/-- Sub-threshold intention bound along any global hybrid trajectory on $[0, \infty)$:
$x_i(t) < \tau$ for all $t \ge 0$ and every individual $i$. -/
theorem isHybridTrajectory_x_lt_τ {n : ℕ} {p : TPBParams n} {s₀ : TPBState n}
    {traj : ℝ → TPBState n} (htraj : p.IsHybridTrajectory s₀ traj) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin n) : (traj t).x i < p.τ := by
  classical
  obtain ⟨T, hT0, _, hT_top, _, hstep⟩ := htraj
  have hex : ∃ m : ℕ, t < T m := by
    obtain ⟨m, hm⟩ := (tendsto_atTop_atTop.mp hT_top) (t + 1)
    exact ⟨m, by linarith [hm m le_rfl]⟩
  let m₀ := Nat.find hex
  have hm₀ : t < T m₀ := Nat.find_spec hex
  have hm₀_pos : 0 < m₀ := by
    by_contra h0
    have heq0 : m₀ = 0 := by omega
    rw [heq0, hT0] at hm₀
    linarith
  have htk : T (m₀ - 1) ≤ t := by
    by_contra hgt
    push Not at hgt
    exact Nat.find_min hex (Nat.sub_lt hm₀_pos zero_lt_one) hgt
  have htk1 : t < T (m₀ - 1 + 1) := by rwa [Nat.sub_add_cancel hm₀_pos]
  obtain ⟨_, _, hlt⟩ := (hstep (m₀ - 1)).1 t htk htk1
  exact hlt i

/-- Inter-event $C^\infty$ smoothness along any global hybrid trajectory: every hybrid trajectory
partitions $[0, \infty)$ into intervals $[T_k, T_{k+1})$ on which each behavioral intention
coordinate $x_i$ is $C^\infty$. -/
theorem exists_partition_contDiffOn_of_isHybridTrajectory {n : ℕ} {p : TPBParams n}
    {s₀ : TPBState n} {traj : ℝ → TPBState n} (htraj : p.IsHybridTrajectory s₀ traj) :
    ∃ T : ℕ → ℝ, T 0 = 0 ∧ StrictMono T ∧ Tendsto T atTop atTop ∧
      ∀ k i, ContDiffOn ℝ ⊤ (fun t ↦ (traj t).x i) (Ico (T k) (T (k + 1))) := by
  obtain ⟨T, hT0, hT_mono, hT_top, _, hstep⟩ := htraj
  refine ⟨T, hT0, hT_mono, hT_top, fun k i ↦
    ((p.contDiff_freeFlowX (traj (T k)) i).comp
      (contDiff_id.sub (contDiff_const (c := T k)))).contDiffOn.congr fun t ht ↦ ?_⟩
  obtain ⟨_, hflow, _⟩ := (hstep k).1 t ht.1 ht.2
  rw [hflow, freeFlowState_x]; rfl

end TPBParams

/-- Non-vacuity witness showing the standing parameter and initial-state hypotheses of the
two-person TPB model are jointly satisfiable. -/
theorem standing_hypotheses_nonempty :
    ∃ (p : TPBParams 2) (s₀ : TPBState 2),
      0 < p.r ∧ 0 < p.σA ∧ 0 < p.σS ∧ 0 < p.σC ∧ 0 < p.μS ∧ p.μS < 1 ∧ 0 < p.μC ∧
      0 < p.σA * p.α 0 - p.σS * p.μS ∧ p.σA * p.α 1 - p.σS * p.μS < 0 ∧
      (s₀.x 0 = 0 ∧ s₀.y 0 = 0 ∧ s₀.y 1 = 0) ∧ s₀.x 1 < p.τ := by
  refine ⟨{
    r := 1, hr := by norm_num, τ := 1 / 2, hτ_pos := by norm_num, hτ_lt_one := by norm_num,
    α := ![1 / 2, 0],
    hα_gt := fun i ↦ by fin_cases i <;> norm_num,
    hα_lt := fun i ↦ by fin_cases i <;> norm_num,
    σA := 2, hσA := by norm_num, σS := 1, hσS := by norm_num, σC := 1, hσC := by norm_num,
    μS := 1 / 2, hμS_nonneg := by norm_num, hμS_le_one := by norm_num,
    μC := 1 / 2, hμC := by norm_num
  }, {
    x := ![0, 0],
    hx_gt := fun i ↦ by fin_cases i <;> norm_num,
    hx_lt := fun i ↦ by fin_cases i <;> norm_num,
    y := ![0, 0],
    hy_nonneg := fun i ↦ by fin_cases i <;> norm_num,
    hy_le_one := fun i ↦ by fin_cases i <;> norm_num
  }, ?_⟩
  norm_num

end Papers.arxiv_2601_11804
