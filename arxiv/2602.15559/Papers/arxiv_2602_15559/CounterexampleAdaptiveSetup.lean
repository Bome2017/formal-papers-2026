module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Saco, "Fixed-Horizon
   Self-Normalized Inference for Adaptive Experiments via Martingale AIPW/DML with Logged
   Propensities", arXiv:2602.15559 (v1), https://arxiv.org/abs/2602.15559. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15559.CounterexampleAdaptiveHelpers
public import Papers.arxiv_2602_15559.Variance

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Independence.Conditional
import TauCeti.Probability.Independence.InfinitePi

/-!
# Experiment Construction and Standing Assumptions for Adaptive Counterexample

This module constructs the adaptive experiment `(P_ex, Xn_ex, An_ex, Yn_ex, pin_ex, Ypotn_ex,
m0_ex, Tn_ex, hn_ex)` on `SpaceΩ₀ := WienerSeq × RadSeq` and verifies all standing adaptive
assumptions wrt `dataFiltration` (`ex_standing_assumptions`) together with failure of filtration
nesting (`ex_not_nested_dataFiltration`).

## Main declarations

* `Papers.«arxiv-2602.15559».pExp`, `Papers.«arxiv-2602.15559».tGrid`,
  `Papers.«arxiv-2602.15559».wProc`, `Papers.«arxiv-2602.15559».dW`,
  `Papers.«arxiv-2602.15559».eta`, `Papers.«arxiv-2602.15559».bBit`,
  `Papers.«arxiv-2602.15559».P_Rad`, `Papers.«arxiv-2602.15559».P_ex`: underlying Brownian and
  14-bit Rademacher product construction.
* `Papers.«arxiv-2602.15559».Xn_ex`, `Papers.«arxiv-2602.15559».An_ex`,
  `Papers.«arxiv-2602.15559».pin_ex`, `Papers.«arxiv-2602.15559».Ypotn_ex`,
  `Papers.«arxiv-2602.15559».Yn_ex`, `Papers.«arxiv-2602.15559».m0_ex`,
  `Papers.«arxiv-2602.15559».hn_ex`, `Papers.«arxiv-2602.15559».Tn_ex`: experiment sequence.
* `Papers.«arxiv-2602.15559».ex_standing_assumptions`: proof that all standing assumptions hold.
* `Papers.«arxiv-2602.15559».ex_not_nested_dataFiltration`: proof that `dataFiltration` fails
  row-wise nesting `ℱ_n(j) ≤ ℱ_{n+1}(j)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2602_15559

/-! ### Construction of the Adaptive Experiment and Probability Laws -/

section ExperimentConstruction

/-- Rare-arm overlap propensity `2 ^ (-14) = 1 / 16384` used in Phase 2 when `W_1 > 0`. -/
noncomputable def pExp : ℝ := (2 : ℝ)⁻¹ ^ 14

/-- Definitional expansion of `pExp`. -/
theorem pExp_def : pExp = (2 : ℝ)⁻¹ ^ 14 := by rfl

/-- Positivity of `pExp`. -/
theorem pExp_pos : 0 < pExp := by dsimp [pExp]; positivity

/-- Strict upper bound `pExp < 1 / 2`. -/
theorem pExp_lt_half : pExp < 1 / 2 := by dsimp [pExp]; norm_num

/-- Uniform dyadic time grid `t / (n + 1)` on `[0, 2]` for `t ≤ 2 (n + 1)`. -/
noncomputable def tGrid (n t : ℕ) : ℝ≥0 := (t : ℝ≥0) / ((n : ℝ≥0) + 1)

/-- Monotonicity of `tGrid n`. -/
theorem tGrid_mono (n : ℕ) : Monotone (tGrid n) := fun _ _ hab ↦
  div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (by positivity)

/-- Initial grid point `tGrid n 0 = 0`. -/
theorem tGrid_zero (n : ℕ) : tGrid n 0 = 0 := by simp [tGrid]

/-- Midpoint grid value `tGrid n (n + 1) = 1`. -/
theorem tGrid_mid (n : ℕ) : tGrid n (n + 1) = 1 := by
  dsimp only [tGrid]; push_cast; exact div_self (by positivity)

/-- Terminal grid value `tGrid n (2 * (n + 1)) = 2`. -/
theorem tGrid_end (n : ℕ) : tGrid n (2 * (n + 1)) = 2 := by
  dsimp only [tGrid]
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one,
    mul_div_cancel_right₀ _ (by positivity)]

/-- Constant grid increment `tGrid n t - tGrid n (t - 1) = 1 / (n + 1)` for `1 ≤ t`. -/
theorem tGrid_sub_pred {n t : ℕ} (ht : 1 ≤ t) :
    tGrid n t - tGrid n (t - 1) = (1 : ℝ≥0) / ((n : ℝ≥0) + 1) := by
  ext; rw [NNReal.coe_sub (tGrid_mono n (Nat.sub_le t 1))]
  dsimp only [tGrid]
  rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_natCast,
    NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, Nat.cast_sub ht, Nat.cast_one]
  ring

/-- Standard Brownian motion lifted to `SpaceΩ₀` via the first coordinate. -/
noncomputable def wProc (u : ℝ≥0) (ω : SpaceΩ₀) : ℝ := gluedWienerProcess u ω.1

/-- Definitional expansion of `wProc`. -/
theorem wProc_def (u : ℝ≥0) : wProc u = fun ω : SpaceΩ₀ ↦ gluedWienerProcess u ω.1 := by rfl

/-- Evaluation equation for `wProc`. -/
@[simp, grind =]
theorem wProc_apply (u : ℝ≥0) (ω : SpaceΩ₀) : wProc u ω = gluedWienerProcess u ω.1 := by rfl

/-- Grid Brownian increment `W(t / (n + 1)) - W((t - 1) / (n + 1))`. -/
noncomputable def dW (n t : ℕ) (ω : SpaceΩ₀) : ℝ :=
  wProc (tGrid n t) ω - wProc (tGrid n (t - 1)) ω

/-- Definitional expansion of `dW`. -/
theorem dW_def (n t : ℕ) :
    dW n t = fun ω : SpaceΩ₀ ↦ wProc (tGrid n t) ω - wProc (tGrid n (t - 1)) ω := by rfl

/-- Evaluation equation for `dW`. -/
@[simp, grind =]
theorem dW_apply (n t : ℕ) (ω : SpaceΩ₀) :
    dW n t ω = wProc (tGrid n t) ω - wProc (tGrid n (t - 1)) ω := by rfl

/-- Normalized unit innovation `√(n + 1) * dW n t`. -/
noncomputable def eta (n t : ℕ) (ω : SpaceΩ₀) : ℝ := √((n : ℝ) + 1) * dW n t ω

/-- Definitional expansion of `eta`. -/
theorem eta_def (n t : ℕ) : eta n t = fun ω : SpaceΩ₀ ↦ √((n : ℝ) + 1) * dW n t ω := by rfl

/-- Evaluation equation for `eta`. -/
@[simp, grind =]
theorem eta_apply (n t : ℕ) (ω : SpaceΩ₀) : eta n t ω = √((n : ℝ) + 1) * dW n t ω := by rfl

private noncomputable def uBitEval (x : Fin 14 → ℝ) : Bool := by
  classical exact decide (x 0 = 1)

private noncomputable def bBitEval (x : Fin 14 → ℝ) : Bool := by
  classical exact decide (∀ i : Fin 14, x i = 1)

private lemma measurable_uBitEval : Measurable uBitEval := by
  refine measurable_bool_of_preimage_true ?_
  have hset : {x : Fin 14 → ℝ | uBitEval x = true} = (fun x : Fin 14 → ℝ ↦ x 0) ⁻¹' {(1 : ℝ)} := by
    ext x; simp [uBitEval]
  rw [hset]; exact (measurable_pi_apply 0) (measurableSet_singleton 1)

private lemma measurable_bBitEval : Measurable bBitEval := by
  refine measurable_bool_of_preimage_true ?_
  have hset : {x : Fin 14 → ℝ | bBitEval x = true} = Set.univ.pi fun _ ↦ {(1 : ℝ)} := by
    ext x; simp [bBitEval]
  rw [hset]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton 1

private noncomputable def uBit (t : ℕ) (ω_R : RadSeq) : Bool := uBitEval (ω_R t)

/-- Rare-treatment Bernoulli(`2 ^ (-14)`) indicator built from 14 Rademacher coordinates. -/
noncomputable def bBit (t : ℕ) (ω_R : RadSeq) : Bool := bBitEval (ω_R t)

private noncomputable def rhoR : Measure ℝ := TauCeti.Probability.rademacherMeasure

private noncomputable def rho14 : Measure (Fin 14 → ℝ) := Measure.pi (fun _ : Fin 14 ↦ rhoR)

/-- Countable product measure of 14-coordinate Rademacher vectors on `RadSeq`. -/
noncomputable def P_Rad : Measure RadSeq := Measure.infinitePi (fun _ : ℕ ↦ rho14)

/-- Product probability measure `stdWienerInfinitePi × P_Rad` on `SpaceΩ₀`. -/
noncomputable def P_ex : Measure SpaceΩ₀ := stdWienerInfinitePi.prod P_Rad

/-- Definitional expansion of `P_ex`. -/
theorem P_ex_def : P_ex = stdWienerInfinitePi.prod P_Rad := by rfl

private lemma isProbabilityMeasure_rhoR : IsProbabilityMeasure rhoR := by
  dsimp only [rhoR]; infer_instance

private lemma isProbabilityMeasure_rho14 : IsProbabilityMeasure rho14 := by
  have := isProbabilityMeasure_rhoR; dsimp only [rho14]; infer_instance

/-- `P_Rad` is a probability measure on `RadSeq`. -/
instance isProbabilityMeasure_P_Rad : IsProbabilityMeasure P_Rad := by
  have := isProbabilityMeasure_rho14; dsimp only [P_Rad]; infer_instance

/-- `P_ex` is a probability measure on `SpaceΩ₀`. -/
instance isProbabilityMeasure_P_ex : IsProbabilityMeasure P_ex := by
  have := isProbabilityMeasure_P_Rad; dsimp only [P_ex]; infer_instance

/-- Trivial `Unit`-valued covariates `X_{n,t}`. -/
noncomputable def Xn_ex : ℕ → ℕ → SpaceΩ₀ → Unit := fun _ _ _ ↦ ()

/-- Adaptive treatment assignment `A_{n,t}` switching to `bBit t` in Phase 2 when `W_1 > 0`. -/
noncomputable def An_ex (n t : ℕ) (ω : SpaceΩ₀) : Bool :=
  if t ≤ n + 1 then uBit t ω.2 else if wProc 1 ω ≤ 0 then uBit t ω.2 else bBit t ω.2

/-- Executed propensity `π_{n,t}` matching `P(A_{n,t} = 1 | 𝒢_{n,t})`. -/
noncomputable def pin_ex (n t : ℕ) (ω : SpaceΩ₀) : ℝ :=
  if t ≤ n + 1 then 1 / 2 else if wProc 1 ω ≤ 0 then 1 / 2 else pExp

/-- Potential outcome `Y_{n,t}(b) = ± (1 / 2) η_{n,t}`. -/
noncomputable def Ypotn_ex (n t : ℕ) (b : Bool) (ω : SpaceΩ₀) : ℝ :=
  if b then (1 / 2 : ℝ) * eta n t ω else -(1 / 2 : ℝ) * eta n t ω

/-- Realized outcome `Y_{n,t}(A_{n,t})`. -/
noncomputable def Yn_ex (n t : ℕ) (ω : SpaceΩ₀) : ℝ :=
  realizedOutcome (An_ex n t) (Ypotn_ex n t) ω

/-- Zero nuisance regression estimator `m̂ = 0`. -/
noncomputable def m0_ex : ℕ → ℕ → SpaceΩ₀ → Unit → ℝ := fun _ _ _ _ ↦ 0

/-- Horizon length `h_n = 2 (n + 1)`. -/
def hn_ex : ℕ → ℕ := fun n ↦ 2 * (n + 1)

/-- Deterministic scored index set `𝒯_n = {1, ..., 2 (n + 1)}`. -/
def Tn_ex : ℕ → Finset ℕ := fun n ↦ Finset.Icc 1 (2 * (n + 1))

/-- Phase-2 treatment identity `A_{n,t} ω = bBit t ω.2` when `n + 1 < t` and `0 < wProc 1 ω`. -/
theorem An_ex_eq_bBit {n t : ℕ} {ω : SpaceΩ₀} (ht : n + 1 < t) (hW : 0 < wProc 1 ω) :
    An_ex n t ω = bBit t ω.2 := by
  dsimp only [An_ex]
  split_ifs with h1 h2
  · exact absurd h1 (not_le.mpr ht)
  · exact absurd h2 (not_le.mpr hW)
  · rfl

/-- Evaluation equation for `pin_ex`. -/
theorem pin_ex_apply (n t : ℕ) (ω : SpaceΩ₀) :
    pin_ex n t ω = if t ≤ n + 1 then 1 / 2 else if wProc 1 ω ≤ 0 then 1 / 2 else pExp := by rfl

/-- Evaluation equation for `Ypotn_ex`. -/
theorem Ypotn_ex_apply (n t : ℕ) (b : Bool) (ω : SpaceΩ₀) :
    Ypotn_ex n t b ω = if b then (1 / 2 : ℝ) * eta n t ω else -(1 / 2 : ℝ) * eta n t ω := by rfl

/-- Evaluation equation for `Yn_ex`. -/
theorem Yn_ex_apply (n t : ℕ) (ω : SpaceΩ₀) :
    Yn_ex n t ω = realizedOutcome (An_ex n t) (Ypotn_ex n t) ω := by rfl

/-- Evaluation equation for `m0_ex`. -/
theorem m0_ex_apply (n t : ℕ) (ω : SpaceΩ₀) (x : Unit) : m0_ex n t ω x = 0 := by rfl

/-- Definitional equation for `Tn_ex`. -/
theorem Tn_ex_def (n : ℕ) : Tn_ex n = Finset.Icc 1 (2 * (n + 1)) := by rfl

/-- Definitional equation for `hn_ex`. -/
theorem hn_ex_def (n : ℕ) : hn_ex n = 2 * (n + 1) := by rfl

/-- Measurability of `wProc u`. -/
theorem measurable_wProc (u : ℝ≥0) : Measurable (wProc u) :=
  (measurable_gluedWienerProcess u).comp measurable_fst

private lemma measurable_dW (n t : ℕ) : Measurable (dW n t) :=
  (measurable_wProc _).sub (measurable_wProc _)

private lemma measurable_eta (n t : ℕ) : Measurable (eta n t) :=
  measurable_const.mul (measurable_dW n t)

/-- Measurability of `bBit t` on `RadSeq`. -/
theorem measurable_bBit_rad (t : ℕ) : Measurable (bBit t) :=
  measurable_bBitEval.comp (measurable_pi_apply t)

private lemma measurable_uBit_rad (t : ℕ) : Measurable (uBit t) :=
  measurable_uBitEval.comp (measurable_pi_apply t)

private lemma measurable_uBit (t : ℕ) : Measurable (fun ω : SpaceΩ₀ ↦ uBit t ω.2) :=
  (measurable_uBit_rad t).comp measurable_snd

private lemma measurable_bBit (t : ℕ) : Measurable (fun ω : SpaceΩ₀ ↦ bBit t ω.2) :=
  (measurable_bBit_rad t).comp measurable_snd

/-- Measurability of `Xn_ex n s`. -/
theorem measurable_Xn_ex (n s : ℕ) : Measurable (Xn_ex n s) := measurable_const

/-- Measurability of `An_ex n t`. -/
theorem measurable_An_ex (n t : ℕ) : Measurable (An_ex n t) := by
  have heq : An_ex n t = fun ω ↦
      if t ≤ n + 1 then uBit t ω.2 else if wProc 1 ω ≤ 0 then uBit t ω.2 else bBit t ω.2 := rfl
  rw [heq]; split_ifs
  · exact measurable_uBit t
  · exact Measurable.ite ((measurable_wProc 1) measurableSet_Iic) (measurable_uBit t)
      (measurable_bBit t)

/-- Measurability of `pin_ex n t`. -/
theorem measurable_pin_ex (n t : ℕ) : Measurable (pin_ex n t) := by
  have heq : pin_ex n t = fun ω ↦
      if t ≤ n + 1 then 1 / 2 else if wProc 1 ω ≤ 0 then 1 / 2 else pExp := rfl
  rw [heq]; split_ifs
  · exact measurable_const
  · exact Measurable.ite ((measurable_wProc 1) measurableSet_Iic) measurable_const measurable_const

private lemma measurable_Ypotn_ex (n s : ℕ) (a : Bool) : Measurable (Ypotn_ex n s a) := by
  cases a
  · exact measurable_const.mul (measurable_eta n s)
  · exact measurable_const.mul (measurable_eta n s)

/-- Measurability of `Yn_ex n s`. -/
theorem measurable_Yn_ex (n s : ℕ) : Measurable (Yn_ex n s) :=
  (measurable_An_ex n s).realizedOutcome (measurable_Ypotn_ex n s false)
    (measurable_Ypotn_ex n s true)

private lemma measure_uBit_true (t : ℕ) : P_Rad {ω_R : RadSeq | uBit t ω_R = true} = 1 / 2 := by
  have := isProbabilityMeasure_rho14
  have := isProbabilityMeasure_rhoR
  have hmp : MeasurePreserving (fun ω_R : RadSeq ↦ ω_R t 0) P_Rad rhoR :=
    (measurePreserving_eval (fun _ : Fin 14 ↦ rhoR) 0).comp
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ rho14) t)
  have hset : {ω_R : RadSeq | uBit t ω_R = true} =
      (fun ω_R : RadSeq ↦ ω_R t 0) ⁻¹' {(1 : ℝ)} := by
    ext ω_R; simp [uBit, uBitEval]
  rw [hset, hmp.measure_preimage (measurableSet_singleton 1).nullMeasurableSet, rhoR,
    TauCeti.Probability.rademacherMeasure_singleton]
  simp

/-- Probability `P_Rad(bBit t = true) = pExp`. -/
theorem measure_bBit_true (t : ℕ) :
    P_Rad {ω_R : RadSeq | bBit t ω_R = true} = ENNReal.ofReal pExp := by
  have := isProbabilityMeasure_rho14
  have := isProbabilityMeasure_rhoR
  have hmp : MeasurePreserving (fun ω_R : RadSeq ↦ ω_R t) P_Rad rho14 :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ rho14) t
  have hset : {ω_R : RadSeq | bBit t ω_R = true} =
      (fun ω_R : RadSeq ↦ ω_R t) ⁻¹' (Set.univ.pi fun _ ↦ {(1 : ℝ)}) := by
    ext ω_R; simp [bBit, bBitEval]
  rw [hset, hmp.measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton 1).nullMeasurableSet,
    rho14, Measure.pi_pi]
  have h1 : rhoR {(1 : ℝ)} = (1 / 2 : ℝ≥0∞) := by
    simp [rhoR, TauCeti.Probability.rademacherMeasure_singleton]
  simp_rw [h1, Finset.prod_const, Finset.card_fin, pExp]
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat, one_div]

/-- Mutual independence of `(bBit t)_t` under `P_Rad`. -/
theorem iIndepFun_bBit : iIndepFun bBit P_Rad := by
  have := isProbabilityMeasure_rho14
  have hcomp := (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ rho14)).comp
    (fun _ ↦ bBitEval) fun _ ↦ measurable_bBitEval
  rw [show P_Rad = Measure.infinitePi (fun _ : ℕ ↦ rho14) from rfl,
    show bBit = fun t ↦ bBitEval ∘ (fun ω_R : RadSeq ↦ ω_R t) from rfl]
  exact hcomp

private lemma indepFun_comp_measurePreserving {Ω Ω' β γ : Type*}
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {mβ : MeasurableSpace β} {mγ : MeasurableSpace γ}
    {P : Measure Ω} {P' : Measure Ω'} {m : Ω → Ω'} {f : Ω' → β} {g : Ω' → γ}
    (hmp : MeasurePreserving m P P') (hf : Measurable f) (hg : Measurable g)
    (hind : IndepFun f g P') : IndepFun (f ∘ m) (g ∘ m) P := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have hpre : (f ∘ m) ⁻¹' s ∩ (g ∘ m) ⁻¹' t = m ⁻¹' (f ⁻¹' s ∩ g ⁻¹' t) := rfl
  rw [hpre, Set.preimage_comp, Set.preimage_comp,
    hmp.measure_preimage ((hf hs).inter (hg ht)).nullMeasurableSet,
    hmp.measure_preimage (hf hs).nullMeasurableSet,
    hmp.measure_preimage (hg ht).nullMeasurableSet]
  exact hind.measure_inter_preimage_eq_mul s t hs ht

@[instance_reducible]
private noncomputable def mW_le (u : ℝ≥0) : MeasurableSpace SpaceΩ₀ :=
  MeasurableSpace.comap (fun ω : SpaceΩ₀ ↦ fun x : Set.Iic u ↦ wProc x ω) inferInstance

@[instance_reducible]
private noncomputable def mW_all : MeasurableSpace SpaceΩ₀ :=
  MeasurableSpace.comap (fun ω : SpaceΩ₀ ↦ ω.1) inferInstance

@[instance_reducible]
private noncomputable def mR_lt (t : ℕ) : MeasurableSpace SpaceΩ₀ :=
  MeasurableSpace.comap (fun ω : SpaceΩ₀ ↦ fun s : {s : ℕ // s < t} ↦ ω.2 s) inferInstance

@[instance_reducible]
private noncomputable def mR_eq (t : ℕ) : MeasurableSpace SpaceΩ₀ :=
  MeasurableSpace.comap (fun ω : SpaceΩ₀ ↦ ω.2 t) inferInstance

@[instance_reducible]
private noncomputable def mR_all : MeasurableSpace SpaceΩ₀ :=
  MeasurableSpace.comap (fun ω : SpaceΩ₀ ↦ ω.2) inferInstance

private lemma mW_le_le_mW_all (u : ℝ≥0) : mW_le u ≤ mW_all := by
  have hfact : (fun ω : SpaceΩ₀ ↦ fun x : Set.Iic u ↦ wProc x ω) =
      (fun (ω_W : WienerSeq) (x : Set.Iic u) ↦ gluedWienerProcess x.1 ω_W) ∘ Prod.fst := rfl
  rw [mW_le, hfact, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono
    (Measurable.of_eval (f := fun (ω_W : WienerSeq) (x : Set.Iic u) ↦
      gluedWienerProcess x.1 ω_W) fun x ↦ measurable_gluedWienerProcess x.1).comap_le

private lemma mW_all_le : mW_all ≤ (inferInstance : MeasurableSpace SpaceΩ₀) :=
  (measurable_fst : Measurable (Prod.fst : SpaceΩ₀ → WienerSeq)).comap_le

private lemma mR_all_le : mR_all ≤ (inferInstance : MeasurableSpace SpaceΩ₀) :=
  (measurable_snd : Measurable (Prod.snd : SpaceΩ₀ → RadSeq)).comap_le

private lemma mR_lt_le_mR_all (t : ℕ) : mR_lt t ≤ mR_all := by
  have hfact : (fun ω : SpaceΩ₀ ↦ fun s : {s : ℕ // s < t} ↦ ω.2 s) =
      (fun (ω_R : RadSeq) (s : {s : ℕ // s < t}) ↦ ω_R s) ∘ Prod.snd := rfl
  rw [mR_lt, hfact, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono
    (Measurable.of_eval (f := fun (ω_R : RadSeq) (s : {s : ℕ // s < t}) ↦ ω_R s)
      fun s ↦ measurable_pi_apply s.1).comap_le

private lemma mR_eq_le_mR_all (t : ℕ) : mR_eq t ≤ mR_all := by
  have hfact : (fun ω : SpaceΩ₀ ↦ ω.2 t) = (fun (ω_R : RadSeq) ↦ ω_R t) ∘ Prod.snd := rfl
  rw [mR_eq, hfact, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply t).comap_le

private lemma indep_mW_all_mR_all : Indep mW_all mR_all P_ex := by
  rw [Indep_iff]
  rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
  have hinter : Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' B = A ×ˢ B := rfl
  have hfst : P_ex (Prod.fst ⁻¹' A) = stdWienerInfinitePi A :=
    measurePreserving_fst.measure_preimage hA.nullMeasurableSet
  have hsnd : P_ex (Prod.snd ⁻¹' B) = P_Rad B :=
    measurePreserving_snd.measure_preimage hB.nullMeasurableSet
  change P_ex (Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' B) = P_ex (Prod.fst ⁻¹' A) * P_ex (Prod.snd ⁻¹' B)
  rw [hinter, hfst, hsnd, P_ex, Measure.prod_prod]

private lemma indep_dW_past {n t : ℕ} (_ht : 1 ≤ t) :
    Indep (MeasurableSpace.comap (dW n t) inferInstance)
      (mW_le (tGrid n (t - 1)) ⊔ mR_all) P_ex := by
  let u : ℝ≥0 := tGrid n (t - 1)
  let δ : ℝ≥0 := tGrid n t - u
  have huδ : u + δ = tGrid n t := add_tsub_cancel_of_le (tGrid_mono n (Nat.sub_le t 1))
  have hind_W : IndepFun
      (fun ω_W : WienerSeq ↦ gluedWienerProcess (tGrid n t) ω_W - gluedWienerProcess u ω_W)
      (fun ω_W : WienerSeq ↦ fun x : Set.Iic u ↦ gluedWienerProcess x.1 ω_W)
      stdWienerInfinitePi := by
    simpa only [Function.comp_def, id_eq, huδ] using
      (isPreBrownianReal_gluedWienerProcess.indepFun_shift u).comp
        (measurable_pi_apply δ) measurable_id
  have hmp_fst : MeasurePreserving (Prod.fst : SpaceΩ₀ → WienerSeq) P_ex stdWienerInfinitePi :=
    measurePreserving_fst
  have hind_ex : IndepFun (dW n t) (fun ω : SpaceΩ₀ ↦ fun x : Set.Iic u ↦ wProc x ω) P_ex := by
    have hcomp := indepFun_comp_measurePreserving hmp_fst
      ((measurable_gluedWienerProcess _).sub (measurable_gluedWienerProcess _))
      (Measurable.of_eval fun x : Set.Iic u ↦ measurable_gluedWienerProcess x.1) hind_W
    rw [show dW n t = (fun ω_W : WienerSeq ↦
        gluedWienerProcess (tGrid n t) ω_W - gluedWienerProcess u ω_W) ∘ Prod.fst from rfl,
      show (fun ω : SpaceΩ₀ ↦ fun x : Set.Iic u ↦ wProc x ω) =
        (fun ω_W : WienerSeq ↦ fun x : Set.Iic u ↦ gluedWienerProcess x.1 ω_W) ∘ Prod.fst
        from rfl]
    exact hcomp
  rw [IndepFun_iff_Indep] at hind_ex
  have hdW_le_W : MeasurableSpace.comap (dW n t) inferInstance ≤ mW_all := by
    have hfact : dW n t = (fun ω_W : WienerSeq ↦
        gluedWienerProcess (tGrid n t) ω_W - gluedWienerProcess u ω_W) ∘ Prod.fst := rfl
    rw [hfact, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      ((measurable_gluedWienerProcess _).sub (measurable_gluedWienerProcess _)).comap_le
  have hsup_le : MeasurableSpace.comap (dW n t) inferInstance ⊔ mW_le u ≤ mW_all :=
    sup_le hdW_le_W (mW_le_le_mW_all u)
  have h123 : Indep (MeasurableSpace.comap (dW n t) inferInstance ⊔ mW_le u) mR_all P_ex :=
    indep_of_indep_of_le_left indep_mW_all_mR_all hsup_le
  exact indep_sup_right_of_indep_of_sup_indep (hdW_le_W.trans mW_all_le)
    ((mW_le_le_mW_all u).trans mW_all_le) mR_all_le hind_ex h123

private lemma indep_mR_eq_W_lt (t : ℕ) :
    Indep (mR_eq t) (mW_all ⊔ mR_lt t) P_ex := by
  have := isProbabilityMeasure_rho14
  have hdisj : Disjoint ({t} : Set ℕ) {s : ℕ | s < t} :=
    Set.disjoint_left.mpr fun s hs1 hs2 ↦ by
      rcases Set.mem_singleton_iff.mp hs1 with rfl; exact Nat.lt_irrefl _ hs2
  have hind_dom := TauCeti.Probability.indepFun_domRestrict_infinitePi
    (fun _ : ℕ ↦ rho14) hdisj
  have hmp_snd : MeasurePreserving (Prod.snd : SpaceΩ₀ → RadSeq) P_ex P_Rad :=
    measurePreserving_snd
  have hf1 : Measurable (fun (g : ({t} : Set ℕ) → Fin 14 → ℝ) ↦ g ⟨t, rfl⟩) :=
    measurable_pi_apply (⟨t, rfl⟩ : ({t} : Set ℕ))
  have hf2 : Measurable (fun (g : ({s : ℕ | s < t} : Set ℕ) → Fin 14 → ℝ)
      (s : {s : ℕ // s < t}) ↦ g ⟨s.1, s.2⟩) :=
    Measurable.of_eval fun s : {s : ℕ // s < t} ↦
      measurable_pi_apply (⟨s.1, s.2⟩ : ({s : ℕ | s < t} : Set ℕ))
  have hind_rad : IndepFun (fun ω_R : RadSeq ↦ ω_R t)
      (fun ω_R : RadSeq ↦ fun s : {s : ℕ // s < t} ↦ ω_R s) P_Rad :=
    hind_dom.comp hf1 hf2
  have hind_ex : Indep (mR_eq t) (mR_lt t) P_ex := by
    have hcomp := indepFun_comp_measurePreserving hmp_snd (measurable_pi_apply t)
      (Measurable.of_eval fun s : {s : ℕ // s < t} ↦ measurable_pi_apply s.1) hind_rad
    rw [IndepFun_iff_Indep] at hcomp; exact hcomp
  have h123 : Indep (mR_eq t ⊔ mR_lt t) mW_all P_ex :=
    indep_of_indep_of_le_left indep_mW_all_mR_all.symm
      (sup_le (mR_eq_le_mR_all t) (mR_lt_le_mR_all t))
  simpa only [sup_comm (mR_lt t) mW_all] using
    indep_sup_right_of_indep_of_sup_indep ((mR_eq_le_mR_all t).trans mR_all_le)
      ((mR_lt_le_mR_all t).trans mR_all_le) mW_all_le hind_ex h123

private lemma measurable_wProc_mW_le {u v : ℝ≥0} (huv : u ≤ v) :
    Measurable[mW_le v] (wProc u) := by
  have hfact : wProc u = (fun (f : Set.Iic v → ℝ) ↦ f ⟨u, huv⟩) ∘
      (fun ω : SpaceΩ₀ ↦ fun x : Set.Iic v ↦ wProc x ω) := rfl
  rw [hfact]
  exact (measurable_pi_apply ⟨u, huv⟩).comp
    (comap_measurable (fun ω : SpaceΩ₀ ↦ fun x : Set.Iic v ↦ wProc x ω))

private lemma measurable_wProc_mW_all (u : ℝ≥0) :
    Measurable[mW_all] (wProc u) :=
  (measurable_gluedWienerProcess u).comp (comap_measurable Prod.fst)

private lemma measurable_uBit_mR_all (t : ℕ) : Measurable[mR_all] (fun ω : SpaceΩ₀ ↦ uBit t ω.2) :=
  (measurable_uBit_rad t).comp (comap_measurable Prod.snd)

private lemma measurable_bBit_mR_all (t : ℕ) : Measurable[mR_all] (fun ω : SpaceΩ₀ ↦ bBit t ω.2) :=
  (measurable_bBit_rad t).comp (comap_measurable Prod.snd)

private lemma measurable_uBit_mR_lt {s t : ℕ} (hst : s < t) :
    Measurable[mR_lt t] (fun ω : SpaceΩ₀ ↦ uBit s ω.2) :=
  measurable_uBitEval.comp ((measurable_pi_apply (⟨s, hst⟩ : {r : ℕ // r < t})).comp
    (comap_measurable (fun ω : SpaceΩ₀ ↦ fun r : {r : ℕ // r < t} ↦ ω.2 r)))

private lemma measurable_bBit_mR_lt {s t : ℕ} (hst : s < t) :
    Measurable[mR_lt t] (fun ω : SpaceΩ₀ ↦ bBit s ω.2) :=
  measurable_bBitEval.comp ((measurable_pi_apply (⟨s, hst⟩ : {r : ℕ // r < t})).comp
    (comap_measurable (fun ω : SpaceΩ₀ ↦ fun r : {r : ℕ // r < t} ↦ ω.2 r)))

private lemma dataFiltration_ex_le_past {n t : ℕ} :
    dataFiltration (Xn_ex n) (An_ex n) (Yn_ex n) (pin_ex n)
      (measurable_Xn_ex n) (measurable_An_ex n) (measurable_Yn_ex n) (measurable_pin_ex n)
      (t - 1) ≤ mW_le (tGrid n (t - 1)) ⊔ mR_all := by
  by_cases ht1 : t - 1 = 0
  · simp [dataFiltration_def, ht1]
  · simp only [dataFiltration_def, ht1, ↓reduceIte]
    refine iSup₂_le fun s hs ↦ ?_
    rcases Finset.mem_Icc.mp hs with ⟨_, hst⟩
    let M := mW_le (tGrid n (t - 1)) ⊔ mR_all
    have hm_W1 : ∀ hs_gt : ¬ s ≤ n + 1, Measurable[M] (wProc 1) := fun _ ↦ by
      have h1_le : 1 ≤ tGrid n (t - 1) := by
        rw [← tGrid_mid n]; exact tGrid_mono n (by omega)
      exact (measurable_wProc_mW_le h1_le).mono le_sup_left le_rfl
    have hm_X : Measurable[M] (Xn_ex n s) := measurable_const
    have hm_A : Measurable[M] (An_ex n s) := by
      have heq : An_ex n s = fun ω ↦
          if s ≤ n + 1 then uBit s ω.2
          else if wProc 1 ω ≤ 0 then uBit s ω.2 else bBit s ω.2 := rfl
      rw [heq]; split_ifs with hsn
      · exact (measurable_uBit_mR_all s).mono le_sup_right le_rfl
      · exact Measurable.ite ((hm_W1 hsn) measurableSet_Iic)
          ((measurable_uBit_mR_all s).mono le_sup_right le_rfl)
          ((measurable_bBit_mR_all s).mono le_sup_right le_rfl)
    have hm_pi : Measurable[M] (pin_ex n s) := by
      have heq : pin_ex n s = fun ω ↦
          if s ≤ n + 1 then 1 / 2 else if wProc 1 ω ≤ 0 then 1 / 2 else pExp := rfl
      rw [heq]; split_ifs with hsn
      · exact measurable_const
      · exact Measurable.ite ((hm_W1 hsn) measurableSet_Iic) measurable_const measurable_const
    have hm_Y : Measurable[M] (Yn_ex n s) := by
      have hds : Measurable[M] (dW n s) :=
        ((measurable_wProc_mW_le (tGrid_mono n hst)).mono le_sup_left le_rfl).sub
          ((measurable_wProc_mW_le (tGrid_mono n ((Nat.sub_le s 1).trans hst))).mono
            le_sup_left le_rfl)
      have hm_eta : Measurable[M] (eta n s) := measurable_const.mul hds
      exact hm_A.realizedOutcome (measurable_const.mul hm_eta) (measurable_const.mul hm_eta)
    rw [dataRecord_def]
    exact (hm_X.prodMk (hm_A.prodMk (hm_Y.prodMk hm_pi))).comap_le

private lemma dataFiltration_ex_le_lt {n t : ℕ} :
    dataFiltration (Xn_ex n) (An_ex n) (Yn_ex n) (pin_ex n)
      (measurable_Xn_ex n) (measurable_An_ex n) (measurable_Yn_ex n) (measurable_pin_ex n)
      (t - 1) ≤ mW_all ⊔ mR_lt t := by
  by_cases ht1 : t - 1 = 0
  · simp [dataFiltration_def, ht1]
  · simp only [dataFiltration_def, ht1, ↓reduceIte]
    refine iSup₂_le fun s hs ↦ ?_
    rcases Finset.mem_Icc.mp hs with ⟨_, hst⟩
    have hst_lt : s < t := by omega
    let M := mW_all ⊔ mR_lt t
    have hm_X : Measurable[M] (Xn_ex n s) := measurable_const
    have hm_A : Measurable[M] (An_ex n s) := by
      have heq : An_ex n s = fun ω ↦
          if s ≤ n + 1 then uBit s ω.2
          else if wProc 1 ω ≤ 0 then uBit s ω.2 else bBit s ω.2 := rfl
      rw [heq]; split_ifs
      · exact (measurable_uBit_mR_lt hst_lt).mono le_sup_right le_rfl
      · exact Measurable.ite
          (((measurable_wProc_mW_all 1).mono le_sup_left le_rfl) measurableSet_Iic)
          ((measurable_uBit_mR_lt hst_lt).mono le_sup_right le_rfl)
          ((measurable_bBit_mR_lt hst_lt).mono le_sup_right le_rfl)
    have hm_pi : Measurable[M] (pin_ex n s) := by
      have heq : pin_ex n s = fun ω ↦
          if s ≤ n + 1 then 1 / 2 else if wProc 1 ω ≤ 0 then 1 / 2 else pExp := rfl
      rw [heq]; split_ifs
      · exact measurable_const
      · exact Measurable.ite
          (((measurable_wProc_mW_all 1).mono le_sup_left le_rfl) measurableSet_Iic)
          measurable_const measurable_const
    have hm_Y : Measurable[M] (Yn_ex n s) := by
      have hm_eta : Measurable[M] (eta n s) := measurable_const.mul
        (((measurable_wProc_mW_all _).mono le_sup_left le_rfl).sub
          ((measurable_wProc_mW_all _).mono le_sup_left le_rfl))
      exact hm_A.realizedOutcome (measurable_const.mul hm_eta) (measurable_const.mul hm_eta)
    rw [dataRecord_def]
    exact (hm_X.prodMk (hm_A.prodMk (hm_Y.prodMk hm_pi))).comap_le

private lemma preTreat_le_past {n t : ℕ} :
    preTreatSigma (dataFiltration (Xn_ex n) (An_ex n) (Yn_ex n) (pin_ex n)
        (measurable_Xn_ex n) (measurable_An_ex n) (measurable_Yn_ex n) (measurable_pin_ex n))
      (Xn_ex n) (pin_ex n) t ≤ mW_le (tGrid n (t - 1)) ⊔ mR_all := by
  let M := mW_le (tGrid n (t - 1)) ⊔ mR_all
  change preTreatSigma _ (Xn_ex n) (pin_ex n) t ≤ M
  rw [preTreatSigma_def]
  refine sup_le (sup_le dataFiltration_ex_le_past ?_) ?_
  · have hm : Measurable[M] (Xn_ex n t) := measurable_const
    exact hm.comap_le
  · have heq : pin_ex n t = fun ω ↦
        if t ≤ n + 1 then 1 / 2 else if wProc 1 ω ≤ 0 then 1 / 2 else pExp := rfl
    rw [heq]; split_ifs with htn
    · have hm : Measurable[M] (fun _ : SpaceΩ₀ ↦ (1 / 2 : ℝ)) := measurable_const
      exact hm.comap_le
    · have h1_le : 1 ≤ tGrid n (t - 1) := by
        rw [← tGrid_mid n]; exact tGrid_mono n (by omega)
      have hW1 : Measurable[M] (wProc 1) :=
        (measurable_wProc_mW_le h1_le).mono le_sup_left le_rfl
      have hm : Measurable[M] (fun ω ↦ if wProc 1 ω ≤ 0 then (1 / 2 : ℝ) else pExp) :=
        Measurable.ite (hW1 measurableSet_Iic) measurable_const measurable_const
      exact hm.comap_le

private lemma comap_An_ex_le_past {n t : ℕ} :
    MeasurableSpace.comap (An_ex n t) inferInstance ≤ mW_le (tGrid n (t - 1)) ⊔ mR_all := by
  let M := mW_le (tGrid n (t - 1)) ⊔ mR_all
  change MeasurableSpace.comap (An_ex n t) inferInstance ≤ M
  have heq : An_ex n t = fun ω ↦
      if t ≤ n + 1 then uBit t ω.2 else if wProc 1 ω ≤ 0 then uBit t ω.2 else bBit t ω.2 := rfl
  rw [heq]; split_ifs with htn
  · have hm : Measurable[M] (fun ω : SpaceΩ₀ ↦ uBit t ω.2) :=
      (measurable_uBit_mR_all t).mono le_sup_right le_rfl
    exact hm.comap_le
  · have h1_le : 1 ≤ tGrid n (t - 1) := by
      rw [← tGrid_mid n]; exact tGrid_mono n (by omega)
    have hW1 : Measurable[M] (wProc 1) :=
      (measurable_wProc_mW_le h1_le).mono le_sup_left le_rfl
    have hm : Measurable[M] (fun ω : SpaceΩ₀ ↦
        if wProc 1 ω ≤ 0 then uBit t ω.2 else bBit t ω.2) :=
      Measurable.ite (hW1 measurableSet_Iic)
        ((measurable_uBit_mR_all t).mono le_sup_right le_rfl)
        ((measurable_bBit_mR_all t).mono le_sup_right le_rfl)
    exact hm.comap_le

private lemma preTreat_le_lt {n t : ℕ} :
    preTreatSigma (dataFiltration (Xn_ex n) (An_ex n) (Yn_ex n) (pin_ex n)
        (measurable_Xn_ex n) (measurable_An_ex n) (measurable_Yn_ex n) (measurable_pin_ex n))
      (Xn_ex n) (pin_ex n) t ≤ mW_all ⊔ mR_lt t := by
  let M := mW_all ⊔ mR_lt t
  change preTreatSigma _ (Xn_ex n) (pin_ex n) t ≤ M
  rw [preTreatSigma_def]
  refine sup_le (sup_le dataFiltration_ex_le_lt ?_) ?_
  · have hm : Measurable[M] (Xn_ex n t) := measurable_const
    exact hm.comap_le
  · have heq : pin_ex n t = fun ω ↦
        if t ≤ n + 1 then 1 / 2 else if wProc 1 ω ≤ 0 then 1 / 2 else pExp := rfl
    rw [heq]; split_ifs
    · have hm : Measurable[M] (fun _ : SpaceΩ₀ ↦ (1 / 2 : ℝ)) := measurable_const
      exact hm.comap_le
    · have hm : Measurable[M] (fun ω : SpaceΩ₀ ↦
          if wProc 1 ω ≤ 0 then (1 / 2 : ℝ) else pExp) :=
        Measurable.ite
          (((measurable_wProc_mW_all 1).mono le_sup_left le_rfl) measurableSet_Iic)
          measurable_const measurable_const
      exact hm.comap_le

private lemma hasLaw_eta (n : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    HasLaw (eta n t) (gaussianReal 0 1) P_ex := by
  have hdW_W : HasLaw (fun ω_W : WienerSeq ↦
      gluedWienerProcess (tGrid n t) ω_W - gluedWienerProcess (tGrid n (t - 1)) ω_W)
      (gaussianReal 0 ((1 : ℝ≥0) / ((n : ℝ≥0) + 1))) stdWienerInfinitePi := by
    have hraw := hasLaw_sub_gluedWienerProcess (tGrid_mono n (Nat.sub_le t 1))
    rw [tGrid_sub_pred ht] at hraw
    exact hraw
  have hdW_ex : HasLaw (dW n t) (gaussianReal 0 ((1 : ℝ≥0) / ((n : ℝ≥0) + 1))) P_ex := by
    have hcomp := hdW_W.comp (measurePreserving_fst :
      MeasurePreserving (Prod.fst : SpaceΩ₀ → WienerSeq) P_ex stdWienerInfinitePi).hasLaw
    exact hcomp
  have hscaled := gaussianReal_const_mul hdW_ex (√((n : ℝ) + 1))
  have hm0 : √((n : ℝ) + 1) * 0 = 0 := by ring
  have hv1 : NNReal.mk (√((n : ℝ) + 1) ^ 2) (sq_nonneg _) *
      ((1 : ℝ≥0) / ((n : ℝ≥0) + 1)) = 1 := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_one, NNReal.coe_add, NNReal.coe_natCast,
      NNReal.coe_mk, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    have hn0 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn0]
  rw [hm0, hv1] at hscaled
  exact hscaled

private lemma hasLaw_Ypotn_ex (n : ℕ) (a : Bool) :
    HasLaw (Ypotn_ex n 1 a) (gaussianReal 0 (1 / 4)) P_ex := by
  have hmul := gaussianReal_const_mul (hasLaw_eta n le_rfl) (if a then (1 / 2 : ℝ) else -(1 / 2))
  have hv : NNReal.mk ((if a then (1 / 2 : ℝ) else -(1 / 2)) ^ 2) (sq_nonneg _) * 1 =
      (1 / 4 : ℝ≥0) := by
    ext; cases a <;> norm_num
  rw [mul_zero, hv] at hmul
  convert hmul using 2 with ω; cases a <;> rfl

/-- Superpopulation target ATE vanishes identically: `targetATE (Ypotn_ex n) P_ex = 0`. -/
theorem targetATE_ex_eq_zero (n : ℕ) : targetATE (Ypotn_ex n) P_ex = 0 := by
  have hint (a : Bool) : Integrable (Ypotn_ex n 1 a) P_ex := by
    refine (integrable_map_measure measurable_id.aestronglyMeasurable
      (measurable_Ypotn_ex n 1 a).aemeasurable).mp ?_
    rw [(hasLaw_Ypotn_ex n a).map_eq]; exact (memLp_id_gaussianReal 1).integrable le_rfl
  have h0 (a : Bool) : ∫ ω, Ypotn_ex n 1 a ω ∂P_ex = 0 := by
    have hm := integral_map (μ := P_ex) (measurable_Ypotn_ex n 1 a).aemeasurable
      (f := fun x : ℝ ↦ x) measurable_id.aestronglyMeasurable
    rw [(hasLaw_Ypotn_ex n a).map_eq, integral_id_gaussianReal] at hm
    exact hm.symm
  rw [targetATE_def, avgTreatmentEffect_eq_sub (hint false) (hint true), h0 true, h0 false,
    sub_zero]

end ExperimentConstruction

/-! ### Verification of Standing Assumptions and Non-Nestedness -/

section StandingAndNonNested

/-- The constructed adaptive experiment satisfies ALL standing assumptions wrt `dataFiltration`.
-/
theorem ex_standing_assumptions :
    IsDeterministicScoredSet Tn_ex hn_ex ∧
    (∀ n, IsSUTVA (An_ex n) (Yn_ex n) (Ypotn_ex n) P_ex (Tn_ex n)) ∧
    (∀ n, IsIIDArrivals (dataFiltration (Xn_ex n) (An_ex n) (Yn_ex n) (pin_ex n)
      (measurable_Xn_ex n) (measurable_An_ex n) (measurable_Yn_ex n) (measurable_pin_ex n))
      (Xn_ex n) (Ypotn_ex n) P_ex (Tn_ex n)) ∧
    (∀ n, IsLoggingIntegrity (dataFiltration (Xn_ex n) (An_ex n) (Yn_ex n) (pin_ex n)
      (measurable_Xn_ex n) (measurable_An_ex n) (measurable_Yn_ex n) (measurable_pin_ex n))
      (Xn_ex n) (An_ex n) (pin_ex n) P_ex (Tn_ex n)) ∧
    (∀ n, IsExogenousPropensity (dataFiltration (Xn_ex n) (An_ex n) (Yn_ex n) (pin_ex n)
      (measurable_Xn_ex n) (measurable_An_ex n) (measurable_Yn_ex n) (measurable_pin_ex n))
      (Xn_ex n) (Ypotn_ex n) (pin_ex n) P_ex (measurable_Xn_ex n) (Tn_ex n)) ∧
    (∀ n, IsSeqRandomized (dataFiltration (Xn_ex n) (An_ex n) (Yn_ex n) (pin_ex n)
      (measurable_Xn_ex n) (measurable_An_ex n) (measurable_Yn_ex n) (measurable_pin_ex n))
      (Xn_ex n) (An_ex n) (Ypotn_ex n) (pin_ex n) P_ex
      (fun s ↦ preTreatSigma_le _ (measurable_Xn_ex n s) (measurable_pin_ex n s)) (Tn_ex n)) ∧
    (∀ n, HasOverlap (pin_ex n) P_ex (Tn_ex n) pExp) ∧
    (∀ n, HasOutcomeMoments (Ypotn_ex n) P_ex) ∧
    (∀ (n : ℕ) (a : Bool), ∫ ω, |Ypotn_ex n 1 a ω| ^ (4 : ℕ) ∂P_ex ≤ 1) ∧
    (∀ n, IsPredictableNuis (dataFiltration (Xn_ex n) (An_ex n) (Yn_ex n) (pin_ex n)
      (measurable_Xn_ex n) (measurable_An_ex n) (measurable_Yn_ex n) (measurable_pin_ex n))
      (m0_ex n) (m0_ex n) (Tn_ex n)) ∧
    HasNuisStability Xn_ex m0_ex m0_ex (fun _ ↦ P_ex) Tn_ex 0 ∧
    HasVarGrowth (fun n ↦ dataFiltration (Xn_ex n) (An_ex n) (Yn_ex n) (pin_ex n)
      (measurable_Xn_ex n) (measurable_An_ex n) (measurable_Yn_ex n) (measurable_pin_ex n))
      (fun _ ↦ P_ex) Tn_ex (fun n ↦ centeredScore (scoredOutcome (An_ex n) (Xn_ex n) (Yn_ex n)
        (m0_ex n) (m0_ex n) (pin_ex n)) (targetATE (Ypotn_ex n) P_ex))
      ((1 / 2) / (1 - pExp)) := by
  have : StandardBorelSpace SpaceΩ₀ := inferInstance
  let ℱn : ℕ → Filtration ℕ inferInstance := fun n ↦
    dataFiltration (Xn_ex n) (An_ex n) (Yn_ex n) (pin_ex n)
      (measurable_Xn_ex n) (measurable_An_ex n) (measurable_Yn_ex n) (measurable_pin_ex n)
  have hDet : IsDeterministicScoredSet Tn_ex hn_ex :=
    (isDeterministicScoredSet_iff ..).mpr fun _ _ ht ↦ ht
  have hSUTVA : ∀ n, IsSUTVA (An_ex n) (Yn_ex n) (Ypotn_ex n) P_ex (Tn_ex n) :=
    fun _ ↦ (isSUTVA_iff ..).mpr fun _ _ ↦ EventuallyEq.rfl
  have hm_Ypot (n t : ℕ) :
      MeasurableSpace.comap (fun ω ↦ (Xn_ex n t ω, Ypotn_ex n t false ω, Ypotn_ex n t true ω))
        inferInstance ≤ MeasurableSpace.comap (dW n t) inferInstance := by
    have hcomp : (fun ω ↦ (Xn_ex n t ω, Ypotn_ex n t false ω, Ypotn_ex n t true ω)) =
        (fun x : ℝ ↦ ((), -(1 / 2 : ℝ) * (√((n : ℝ) + 1) * x),
          (1 / 2 : ℝ) * (√((n : ℝ) + 1) * x))) ∘ dW n t := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (measurable_const.prodMk ((measurable_const.mul (measurable_const.mul measurable_id)).prodMk
        (measurable_const.mul (measurable_const.mul measurable_id)))).comap_le
  have hIID : ∀ n, IsIIDArrivals (ℱn n) (Xn_ex n) (Ypotn_ex n) P_ex (Tn_ex n) := by
    intro n; rw [isIIDArrivals_iff]; intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    refine ⟨?_, ?_⟩
    · have hid : IdentDistrib (eta n t) (eta n 1) P_ex P_ex :=
        ⟨(measurable_eta n t).aemeasurable, (measurable_eta n 1).aemeasurable,
          (hasLaw_eta n ht1).map_eq.trans (hasLaw_eta n le_rfl).map_eq.symm⟩
      exact hid.comp (measurable_const.prodMk
        ((measurable_const.mul measurable_id).prodMk (measurable_const.mul measurable_id)))
    · exact indep_of_indep_of_le (indep_dW_past ht1) (hm_Ypot n t) dataFiltration_ex_le_past
  have hLog : ∀ n, IsLoggingIntegrity (ℱn n) (Xn_ex n) (An_ex n) (pin_ex n) P_ex (Tn_ex n) := by
    intro n; rw [isLoggingIntegrity_iff]; intro t _ht
    refine ⟨(comap_measurable (pin_ex n t)).mono
        (comap_pi_le_preTreatSigma (ℱn n) (Xn_ex n) (pin_ex n) t) le_rfl,
      .of_forall fun ω ↦ by
        dsimp only [pin_ex]; split_ifs
        · norm_num
        · norm_num
        · exact ⟨pExp_pos, by linarith [pExp_lt_half]⟩, ?_⟩
    rw [propensityScore_def]
    have hm_u : Measurable[mR_eq t] (fun ω : SpaceΩ₀ ↦ uBit t ω.2) :=
      measurable_uBitEval.comp (comap_measurable (fun ω : SpaceΩ₀ ↦ ω.2 t))
    have hm_b : Measurable[mR_eq t] (fun ω : SpaceΩ₀ ↦ bBit t ω.2) :=
      measurable_bBitEval.comp (comap_measurable (fun ω : SpaceΩ₀ ↦ ω.2 t))
    let indU : SpaceΩ₀ → ℝ := {ω | uBit t ω.2 = true}.indicator (fun _ ↦ (1 : ℝ))
    let indB : SpaceΩ₀ → ℝ := {ω | bBit t ω.2 = true}.indicator (fun _ ↦ (1 : ℝ))
    have hindU_sm : StronglyMeasurable[mR_eq t] indU :=
      stronglyMeasurable_const.indicator (hm_u (measurableSet_singleton true))
    have hindB_sm : StronglyMeasurable[mR_eq t] indB :=
      stronglyMeasurable_const.indicator (hm_b (measurableSet_singleton true))
    have hindU_int : Integrable indU P_ex :=
      (integrable_const (1 : ℝ)).indicator ((measurable_uBit t) (measurableSet_singleton true))
    have hindB_int : Integrable indB P_ex :=
      (integrable_const (1 : ℝ)).indicator ((measurable_bBit t) (measurableSet_singleton true))
    have hG_le : preTreatSigma (ℱn n) (Xn_ex n) (pin_ex n) t ≤
        (inferInstance : MeasurableSpace SpaceΩ₀) :=
      preTreatSigma_le _ (measurable_Xn_ex n t) (measurable_pin_ex n t)
    have hind_G : Indep (mR_eq t) (preTreatSigma (ℱn n) (Xn_ex n) (pin_ex n) t) P_ex :=
      indep_of_indep_of_le_right (indep_mR_eq_W_lt t) preTreat_le_lt
    have hU_prob : P_ex {ω : SpaceΩ₀ | uBit t ω.2 = true} = 1 / 2 := by
      change P_ex (Prod.snd ⁻¹' {ω_R : RadSeq | uBit t ω_R = true}) = 1 / 2
      have hms : MeasurableSet {ω_R : RadSeq | uBit t ω_R = true} :=
        (measurable_uBit_rad t) (measurableSet_singleton true)
      rw [P_ex_def, measurePreserving_snd.measure_preimage hms.nullMeasurableSet,
        measure_uBit_true t]
    have hB_prob : P_ex {ω : SpaceΩ₀ | bBit t ω.2 = true} = ENNReal.ofReal pExp := by
      change P_ex (Prod.snd ⁻¹' {ω_R : RadSeq | bBit t ω_R = true}) = ENNReal.ofReal pExp
      have hms : MeasurableSet {ω_R : RadSeq | bBit t ω_R = true} :=
        (measurable_bBit_rad t) (measurableSet_singleton true)
      rw [P_ex_def, measurePreserving_snd.measure_preimage hms.nullMeasurableSet,
        measure_bBit_true t]
    have hceU : P_ex[indU | preTreatSigma (ℱn n) (Xn_ex n) (pin_ex n) t] =ᵐ[P_ex]
        fun _ ↦ (1 / 2 : ℝ) := by
      refine (condExp_indep_eq ((mR_eq_le_mR_all t).trans mR_all_le) hG_le hindU_sm
        hind_G).trans (.of_eq (funext fun _ ↦ ?_))
      have hm_setU : MeasurableSet {ω : SpaceΩ₀ | uBit t ω.2 = true} :=
        (measurable_uBit t) (measurableSet_singleton true)
      dsimp only [indU]
      rw [integral_indicator hm_setU, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
        hU_prob]
      norm_num
    have hceB : P_ex[indB | preTreatSigma (ℱn n) (Xn_ex n) (pin_ex n) t] =ᵐ[P_ex]
        fun _ ↦ pExp := by
      refine (condExp_indep_eq ((mR_eq_le_mR_all t).trans mR_all_le) hG_le hindB_sm
        hind_G).trans (.of_eq (funext fun _ ↦ ?_))
      have hm_setB : MeasurableSet {ω : SpaceΩ₀ | bBit t ω.2 = true} :=
        (measurable_bBit t) (measurableSet_singleton true)
      dsimp only [indB]
      rw [integral_indicator hm_setB, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
        hB_prob, ENNReal.toReal_ofReal pExp_pos.le]
    by_cases htn : t ≤ n + 1
    · have hind_eq : {ω | An_ex n t ω = true}.indicator (fun _ ↦ (1 : ℝ)) = indU := by
        ext ω; simp [An_ex, htn, indU]
      have hpi_eq : pin_ex n t = fun _ ↦ (1 / 2 : ℝ) := by ext ω; simp [pin_ex, htn]
      rw [hind_eq, hpi_eq]; exact hceU
    · have hhalf_ne : (1 / 2 : ℝ) ≠ pExp := ne_of_gt pExp_lt_half
      have hm_set : MeasurableSet[preTreatSigma (ℱn n) (Xn_ex n) (pin_ex n) t]
          {ω | wProc 1 ω ≤ 0} := by
        have hpre : {ω | wProc 1 ω ≤ 0} = pin_ex n t ⁻¹' {(1 / 2 : ℝ)} := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, pin_ex,
            htn, ↓reduceIte]
          split_ifs with h
          · exact iff_of_true h rfl
          · exact iff_of_false h hhalf_ne.symm
        rw [hpre]
        exact ((comap_measurable (pin_ex n t)).mono
          (comap_pi_le_preTreatSigma (ℱn n) (Xn_ex n) (pin_ex n) t) le_rfl)
          (measurableSet_singleton (1 / 2))
      let iL : SpaceΩ₀ → ℝ := {ω | wProc 1 ω ≤ 0}.indicator (fun _ ↦ (1 : ℝ))
      let iR : SpaceΩ₀ → ℝ := {ω | wProc 1 ω ≤ 0}ᶜ.indicator (fun _ ↦ (1 : ℝ))
      have hiL_sm : StronglyMeasurable[preTreatSigma (ℱn n) (Xn_ex n) (pin_ex n) t] iL :=
        stronglyMeasurable_const.indicator hm_set
      have hiR_sm : StronglyMeasurable[preTreatSigma (ℱn n) (Xn_ex n) (pin_ex n) t] iR :=
        stronglyMeasurable_const.indicator hm_set.compl
      have hiL_bdd : ∀ᵐ ω ∂P_ex, ‖iL ω‖ ≤ 1 := .of_forall fun ω ↦ by
        simpa only [norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω
      have hiR_bdd : ∀ᵐ ω ∂P_ex, ‖iR ω‖ ≤ 1 := .of_forall fun ω ↦ by
        simpa only [norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω
      have hdecomp : {ω | An_ex n t ω = true}.indicator (fun _ ↦ (1 : ℝ)) =
          iL * indU + iR * indB := by
        ext ω
        simp only [Pi.add_apply, Pi.mul_apply, iL, iR, indU, indB, An_ex, htn, ↓reduceIte,
          Set.indicator_apply, Set.mem_compl_iff, Set.mem_ofPred_eq]
        by_cases h1 : wProc 1 ω ≤ 0
        · simp only [h1, ↓reduceIte, not_true_eq_false, one_mul, zero_mul, add_zero]
        · simp only [h1, ↓reduceIte, not_false_eq_true, zero_mul, one_mul, zero_add]
      rw [hdecomp]
      refine (condExp_add (hindU_int.bdd_mul (hiL_sm.mono hG_le).aestronglyMeasurable hiL_bdd)
        (hindB_int.bdd_mul (hiR_sm.mono hG_le).aestronglyMeasurable hiR_bdd) _).trans ?_
      filter_upwards [condExp_stronglyMeasurable_mul_of_bound hG_le hiL_sm hindU_int 1 hiL_bdd,
        condExp_stronglyMeasurable_mul_of_bound hG_le hiR_sm hindB_int 1 hiR_bdd,
        hceU, hceB] with ω h1 h0 hUω hBω
      change P_ex[iL * indU | preTreatSigma (ℱn n) (Xn_ex n) (pin_ex n) t] ω +
        P_ex[iR * indB | preTreatSigma (ℱn n) (Xn_ex n) (pin_ex n) t] ω = pin_ex n t ω
      rw [h1, h0]
      simp only [Pi.mul_apply, hUω, hBω, iL, iR, pin_ex, htn, ↓reduceIte,
        Set.indicator_apply, Set.mem_compl_iff, Set.mem_ofPred_eq]
      by_cases h : wProc 1 ω ≤ 0
      · simp only [h, ↓reduceIte, not_true_eq_false, one_mul, zero_mul, add_zero]
      · simp only [h, ↓reduceIte, not_false_eq_true, zero_mul, one_mul, zero_add]
  have hExog : ∀ n, IsExogenousPropensity (ℱn n) (Xn_ex n) (Ypotn_ex n) (pin_ex n) P_ex
      (measurable_Xn_ex n) (Tn_ex n) := by
    intro n; rw [isExogenousPropensity_iff]; intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hm_Y2 : MeasurableSpace.comap (fun ω ↦ (Ypotn_ex n t false ω, Ypotn_ex n t true ω))
        inferInstance ≤ MeasurableSpace.comap (dW n t) inferInstance := by
      have hcomp : (fun ω ↦ (Ypotn_ex n t false ω, Ypotn_ex n t true ω)) =
          (fun x : ℝ ↦ (-(1 / 2 : ℝ) * (√((n : ℝ) + 1) * x),
            (1 / 2 : ℝ) * (√((n : ℝ) + 1) * x))) ∘ dW n t := rfl
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        ((measurable_const.mul (measurable_const.mul measurable_id)).prodMk
          (measurable_const.mul (measurable_const.mul measurable_id))).comap_le
    refine condIndep_of_indep_sup (measurable_Xn_ex n t).comap_le
      ((measurable_Ypotn_ex n t false).prodMk (measurable_Ypotn_ex n t true)).comap_le
      (preTreatSigma_le _ (measurable_Xn_ex n t) (measurable_pin_ex n t)) ?_
    have hX_bot : MeasurableSpace.comap (Xn_ex n t) inferInstance = ⊥ :=
      MeasurableSpace.comap_const ()
    rw [hX_bot, bot_sup_eq]
    exact indep_of_indep_of_le (indep_dW_past ht1) hm_Y2 preTreat_le_past
  have hSeq : ∀ n, IsSeqRandomized (ℱn n) (Xn_ex n) (An_ex n) (Ypotn_ex n) (pin_ex n) P_ex
      (fun s ↦ preTreatSigma_le _ (measurable_Xn_ex n s) (measurable_pin_ex n s)) (Tn_ex n) := by
    intro n; rw [isSeqRandomized_iff]; intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    rw [isUnconfounded_iff]; apply CondIndep.symm
    have hm_Y2 : MeasurableSpace.comap (fun ω ↦ (Ypotn_ex n t false ω, Ypotn_ex n t true ω))
        inferInstance ≤ MeasurableSpace.comap (dW n t) inferInstance := by
      have hcomp : (fun ω ↦ (Ypotn_ex n t false ω, Ypotn_ex n t true ω)) =
          (fun x : ℝ ↦ (-(1 / 2 : ℝ) * (√((n : ℝ) + 1) * x),
            (1 / 2 : ℝ) * (√((n : ℝ) + 1) * x))) ∘ dW n t := rfl
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        ((measurable_const.mul (measurable_const.mul measurable_id)).prodMk
          (measurable_const.mul (measurable_const.mul measurable_id))).comap_le
    refine condIndep_of_indep_sup
      (preTreatSigma_le _ (measurable_Xn_ex n t) (measurable_pin_ex n t))
      ((measurable_Ypotn_ex n t false).prodMk (measurable_Ypotn_ex n t true)).comap_le
      (measurable_An_ex n t).comap_le ?_
    exact indep_of_indep_of_le (indep_dW_past ht1) hm_Y2
      (sup_le preTreat_le_past comap_An_ex_le_past)
  have hOverlap : ∀ n, HasOverlap (pin_ex n) P_ex (Tn_ex n) pExp := fun _ ↦
    (hasOverlap_iff ..).mpr ⟨pExp_pos, fun _ _ ↦ .of_forall fun _ ↦ by
      dsimp only [pin_ex]; split_ifs
      · exact ⟨pExp_lt_half.le, by linarith [pExp_lt_half]⟩
      · exact ⟨pExp_lt_half.le, by linarith [pExp_lt_half]⟩
      · exact ⟨le_rfl, by dsimp [pExp]; norm_num⟩⟩
  have hMom : ∀ n, HasOutcomeMoments (Ypotn_ex n) P_ex := fun n ↦
    (hasOutcomeMoments_iff ..).mpr fun a ↦
      (memLp_map_measure_iff measurable_id.aestronglyMeasurable
        (measurable_Ypotn_ex n 1 a).aemeasurable).mp
        ((hasLaw_Ypotn_ex n a).map_eq.symm ▸ memLp_id_gaussianReal 4)
  have hMY : ∀ (n : ℕ) (a : Bool), ∫ ω, |Ypotn_ex n 1 a ω| ^ (4 : ℕ) ∂P_ex ≤ 1 := fun n a ↦ by
    have hm := integral_map (μ := P_ex) (measurable_Ypotn_ex n 1 a).aemeasurable
      (f := fun x : ℝ ↦ x ^ 4) (measurable_id.pow_const 4).aestronglyMeasurable
    rw [(hasLaw_Ypotn_ex n a).map_eq] at hm
    have h4 := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 (1 / 4 : ℝ≥0)
    simp only [sub_zero, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h4
    have heq : (fun ω ↦ |Ypotn_ex n 1 a ω| ^ (4 : ℕ)) = fun ω ↦ Ypotn_ex n 1 a ω ^ 4 := by
      ext ω; rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
    rw [heq, ← hm, h4]; norm_num
  have hPred : ∀ n, IsPredictableNuis (ℱn n) (m0_ex n) (m0_ex n) (Tn_ex n) :=
    fun _ ↦ (isPredictableNuis_iff ..).mpr fun _ _ ↦
      ⟨stronglyMeasurable_const, stronglyMeasurable_const⟩
  have hNuis : HasNuisStability Xn_ex m0_ex m0_ex (fun _ ↦ P_ex) Tn_ex 0 := by
    rw [hasNuisStability_iff]
    exact ⟨le_rfl, fun _ _ _ ↦ ⟨⟨MemLp.zero, by simp [m0_ex]⟩, ⟨MemLp.zero, by simp [m0_ex]⟩⟩⟩
  have hNoise : ∀ n, HasNontrivialNoise (Xn_ex n) (Ypotn_ex n) P_ex (1 / 2) := fun n ↦ by
    rw [hasNontrivialNoise_iff]; refine ⟨by norm_num, ?_⟩
    have h_orac (a : Bool) :
        (fun ω ↦ oracleReg (Xn_ex n) (Ypotn_ex n) P_ex a (Xn_ex n 1 ω)) =ᵐ[P_ex] 0 := by
      have hbot : MeasurableSpace.comap (Xn_ex n 1) inferInstance = ⊥ :=
        MeasurableSpace.comap_const ()
      have hce0 : P_ex[Ypotn_ex n 1 a | MeasurableSpace.comap (Xn_ex n 1) inferInstance] =ᵐ[P_ex]
          fun _ ↦ ∫ ω, Ypotn_ex n 1 a ω ∂P_ex := by
        rw [hbot, condExp_bot' (Ypotn_ex n 1 a), probReal_univ, inv_one, one_smul]
      have hint0 : ∫ ω, Ypotn_ex n 1 a ω ∂P_ex = 0 := by
        have hm := integral_map (μ := P_ex) (measurable_Ypotn_ex n 1 a).aemeasurable
          (f := fun x : ℝ ↦ x) measurable_id.aestronglyMeasurable
        rw [(hasLaw_Ypotn_ex n a).map_eq, integral_id_gaussianReal] at hm; exact hm.symm
      rw [← oracleReg_comp_eq]; exact hce0.trans (.of_forall fun _ ↦ hint0)
    have hcov_int (a : Bool) :
        ∫ ω, condOutcomeVar (Xn_ex n) (Ypotn_ex n) P_ex a (Xn_ex n 1 ω) ∂P_ex = 1 / 4 := by
      rw [← condOutcomeVar_comp_eq, integral_condExp (measurable_Xn_ex n 1).comap_le]
      have hae : (fun ω ↦ (Ypotn_ex n 1 a ω -
          oracleReg (Xn_ex n) (Ypotn_ex n) P_ex a (Xn_ex n 1 ω)) ^ 2) =ᵐ[P_ex]
          fun ω ↦ Ypotn_ex n 1 a ω ^ 2 := (h_orac a).mono fun _ hω ↦ by simp [hω]
      rw [integral_congr_ae hae]
      have hm := integral_map (μ := P_ex) (measurable_Ypotn_ex n 1 a).aemeasurable
        (f := fun x : ℝ ↦ x ^ 2) (measurable_id.pow_const 2).aestronglyMeasurable
      rw [(hasLaw_Ypotn_ex n a).map_eq, TauCeti.Probability.integral_sq_gaussianReal] at hm
      simpa using hm.symm
    have hi (a : Bool) :
        Integrable (fun ω ↦ condOutcomeVar (Xn_ex n) (Ypotn_ex n) P_ex a (Xn_ex n 1 ω)) P_ex :=
      condOutcomeVar_comp_eq (Xn_ex n) (Ypotn_ex n) P_ex a ▸ integrable_condExp
    rw [integral_add (hi true) (hi false), hcov_int true, hcov_int false]; norm_num
  have hCard : Tendsto (fun n ↦ (Tn_ex n).card) atTop atTop := by
    have heq : (fun n ↦ (Tn_ex n).card) = fun n ↦ 2 * (n + 1) := by
      ext n; simp [Tn_ex, Nat.card_Icc]
    rw [heq]
    exact tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hVG := hasVarGrowth_of_hasNontrivialNoise hCard (fun n ↦ measurable_Xn_ex n)
    (fun n t _ ↦ measurable_An_ex n t) (fun n t _ ↦ measurable_pin_ex n t)
    (fun n ↦ measurable_Ypotn_ex n 1) (fun n t _ ↦ measurable_Ypotn_ex n t)
    (fun n s ↦ preTreatSigma_le _ (measurable_Xn_ex n s) (measurable_pin_ex n s))
    hSUTVA hIID hLog hExog hSeq hMom hOverlap hPred (fun _ _ _ ↦ MemLp.zero)
    (fun _ _ _ ↦ MemLp.zero) hNoise
  exact ⟨hDet, hSUTVA, hIID, hLog, hExog, hSeq, hOverlap, hMom, hMY, hPred, hNuis, hVG⟩

/-- Failure of row-wise filtration nesting `ℱ_n(j) ≤ ℱ_{n+1}(j)` in the constructed experiment.
-/
theorem ex_not_nested_dataFiltration :
    ¬ (∀ n j,
      dataFiltration (Xn_ex n) (An_ex n) (Yn_ex n) (pin_ex n)
        (measurable_Xn_ex n) (measurable_An_ex n) (measurable_Yn_ex n) (measurable_pin_ex n) j ≤
      dataFiltration (Xn_ex (n + 1)) (An_ex (n + 1)) (Yn_ex (n + 1)) (pin_ex (n + 1))
        (measurable_Xn_ex (n + 1)) (measurable_An_ex (n + 1)) (measurable_Yn_ex (n + 1))
        (measurable_pin_ex (n + 1)) j) := by
  intro hnest
  let ℱn : ℕ → Filtration ℕ inferInstance := fun n ↦
    dataFiltration (Xn_ex n) (An_ex n) (Yn_ex n) (pin_ex n)
      (measurable_Xn_ex n) (measurable_An_ex n) (measurable_Yn_ex n) (measurable_pin_ex n)
  have hW1_eq (ω : SpaceΩ₀) :
      wProc 1 ω = 2 * (if An_ex 0 1 ω then Yn_ex 0 1 ω else -Yn_ex 0 1 ω) := by
    have hη : eta 0 1 ω = wProc 1 ω := by
      simp [eta, dW, tGrid_mid, tGrid_zero, wProc, gluedWienerProcess_zero]
    rw [← hη]
    cases hA : An_ex 0 1 ω <;> simp [Yn_ex, realizedOutcome_apply, Ypotn_ex, hA]
  have hW1_m0 : Measurable[ℱn 0 1] (wProc 1) := by
    have hmA : Measurable[ℱn 0 1] (An_ex 0 1) :=
      measurable_A_dataFiltration (Xn_ex 0) (An_ex 0) (Yn_ex 0) (pin_ex 0)
        (measurable_Xn_ex 0) (measurable_An_ex 0) (measurable_Yn_ex 0) (measurable_pin_ex 0)
        le_rfl le_rfl
    have hmY : Measurable[ℱn 0 1] (Yn_ex 0 1) :=
      measurable_Y_dataFiltration (Xn_ex 0) (An_ex 0) (Yn_ex 0) (pin_ex 0)
        (measurable_Xn_ex 0) (measurable_An_ex 0) (measurable_Yn_ex 0) (measurable_pin_ex 0)
        le_rfl le_rfl
    rw [show wProc 1 = fun ω ↦ 2 * (if An_ex 0 1 ω = true then Yn_ex 0 1 ω else -Yn_ex 0 1 ω)
      from funext hW1_eq]
    exact measurable_const.mul (Measurable.ite (hmA (measurableSet_singleton true)) hmY hmY.neg)
  have hW1_past : Measurable[mW_le (1 / 2) ⊔ mR_all] (wProc 1) := by
    have ht11 : tGrid 1 1 = 1 / 2 := by dsimp only [tGrid]; norm_num
    exact hW1_m0.mono ((hnest 0 1).trans (by
      simpa only [Nat.add_sub_cancel, ht11] using dataFiltration_ex_le_past (n := 1) (t := 2)))
      le_rfl
  have hWhalf_past : Measurable[mW_le (1 / 2) ⊔ mR_all] (wProc (1 / 2)) :=
    (measurable_wProc_mW_le le_rfl).mono le_sup_left le_rfl
  let B : Set SpaceΩ₀ :=
    {ω | -(1 / 4 : ℝ) < wProc (1 / 2) ω ∧ wProc (1 / 2) ω < 1 / 4} ∩ {ω | 0 < wProc 1 ω}
  let C : Set SpaceΩ₀ := {ω | wProc 1 ω - wProc (1 / 2) ω < -(1 / 4 : ℝ)}
  have hB_meas : MeasurableSet[mW_le (1 / 2) ⊔ mR_all] B :=
    ((hWhalf_past measurableSet_Ioi).inter (hWhalf_past measurableSet_Iio)).inter
      (hW1_past measurableSet_Ioi)
  have hC_meas : MeasurableSet[MeasurableSpace.comap (dW 1 2) inferInstance] C := by
    have heq : dW 1 2 = fun ω ↦ wProc 1 ω - wProc (1 / 2) ω := by
      ext ω; dsimp only [dW]; congr 2
      · simpa using tGrid_mid 1
      · dsimp only [tGrid]; norm_num
    rw [heq]; exact ⟨Set.Iio (-(1 / 4 : ℝ)), measurableSet_Iio, rfl⟩
  have hCB_indep : P_ex (C ∩ B) = P_ex C * P_ex B := by
    have hind := indep_dW_past (n := 1) (t := 2) (by omega)
    rw [show tGrid 1 (2 - 1) = 1 / 2 by dsimp only [tGrid]; norm_num] at hind
    rw [Indep_iff] at hind; exact hind C B hC_meas hB_meas
  have hCB_empty : C ∩ B = ∅ := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      B, C]
    rintro ⟨hC, ⟨_, hlt⟩, hpos⟩; linarith
  rw [hCB_empty, measure_empty] at hCB_indep
  have hC_pos : 0 < P_ex C := by
    have hlaw : HasLaw (fun ω : SpaceΩ₀ ↦ wProc 1 ω - wProc (1 / 2) ω)
        (gaussianReal 0 (1 / 2)) P_ex := by
      have hW : HasLaw (fun ω_W : WienerSeq ↦
          gluedWienerProcess 1 ω_W - gluedWienerProcess (1 / 2) ω_W)
          (gaussianReal 0 (1 / 2)) stdWienerInfinitePi := by
        have h0 := hasLaw_sub_gluedWienerProcess (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
        rwa [show (1 : ℝ≥0) - 1 / 2 = 1 / 2 by ext; norm_num] at h0
      exact hW.comp (measurePreserving_fst :
        MeasurePreserving (Prod.fst : SpaceΩ₀ → WienerSeq) P_ex stdWienerInfinitePi).hasLaw
    have hm_diff : Measurable (fun ω : SpaceΩ₀ ↦ wProc 1 ω - wProc (1 / 2) ω) :=
      (measurable_wProc 1).sub (measurable_wProc (1 / 2))
    change 0 < P_ex ((fun ω : SpaceΩ₀ ↦ wProc 1 ω - wProc (1 / 2) ω) ⁻¹' Set.Iio (-(1 / 4 : ℝ)))
    rw [← Measure.map_apply hm_diff measurableSet_Iio, hlaw.map_eq]
    exact gaussianReal_Iio_pos (by norm_num) _
  have hB_zero : P_ex B = 0 := (mul_eq_zero.mp hCB_indep.symm).resolve_left hC_pos.ne'
  have hind_half : (fun ω : SpaceΩ₀ ↦ wProc (1 / 2) ω) ⟂ᵢ[P_ex]
      (fun ω : SpaceΩ₀ ↦ wProc 1 ω - wProc (1 / 2) ω) := by
    have hW := hasIndepIncrements_gluedWienerProcess.indepFun_eval_sub zero_le
      (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) (.of_forall gluedWienerProcess_zero)
    exact indepFun_comp_measurePreserving (measurePreserving_fst :
      MeasurePreserving (Prod.fst : SpaceΩ₀ → WienerSeq) P_ex stdWienerInfinitePi)
      (measurable_gluedWienerProcess (1 / 2))
      ((measurable_gluedWienerProcess 1).sub (measurable_gluedWienerProcess (1 / 2))) hW
  let B' : Set SpaceΩ₀ := {ω | wProc (1 / 2) ω ∈ Set.Ioo 0 (1 / 4)} ∩
      {ω | wProc 1 ω - wProc (1 / 2) ω ∈ Set.Ioi 0}
  have hB'_sub : B' ⊆ B := fun ω ⟨⟨h1, h2⟩, h3⟩ ↦ by
    change 0 < wProc 1 ω - wProc (1 / 2) ω at h3
    exact ⟨⟨show -(1 / 4 : ℝ) < wProc (1 / 2) ω by linarith, h2⟩, show 0 < wProc 1 ω by linarith⟩
  have hB'_eq : P_ex B' = P_ex {ω | wProc (1 / 2) ω ∈ Set.Ioo 0 (1 / 4)} *
      P_ex {ω | wProc 1 ω - wProc (1 / 2) ω ∈ Set.Ioi 0} :=
    hind_half.measure_inter_preimage_eq_mul _ _ measurableSet_Ioo measurableSet_Ioi
  have h1_pos : 0 < P_ex {ω | wProc (1 / 2) ω ∈ Set.Ioo 0 (1 / 4)} := by
    have hlaw : HasLaw (wProc (1 / 2)) (gaussianReal 0 (1 / 2)) P_ex := by
      have hW : HasLaw (gluedWienerProcess (1 / 2)) (gaussianReal 0 (1 / 2))
          stdWienerInfinitePi := by
        have h0 := hasLaw_sub_gluedWienerProcess (zero_le : 0 ≤ (1 / 2 : ℝ≥0))
        rwa [tsub_zero, show gluedWienerProcess (1 / 2) - gluedWienerProcess 0 =
          gluedWienerProcess (1 / 2) by ext ω; simp [gluedWienerProcess_zero]] at h0
      exact hW.comp (measurePreserving_fst :
        MeasurePreserving (Prod.fst : SpaceΩ₀ → WienerSeq) P_ex stdWienerInfinitePi).hasLaw
    change 0 < P_ex (wProc (1 / 2) ⁻¹' Set.Ioo 0 (1 / 4))
    rw [← Measure.map_apply (measurable_wProc (1 / 2)) measurableSet_Ioo, hlaw.map_eq]
    exact gaussianReal_Ioo_pos (by norm_num) (by norm_num)
  have h2_pos : 0 < P_ex {ω | wProc 1 ω - wProc (1 / 2) ω ∈ Set.Ioi 0} := by
    have hlaw : HasLaw (fun ω : SpaceΩ₀ ↦ wProc 1 ω - wProc (1 / 2) ω)
        (gaussianReal 0 (1 / 2)) P_ex := by
      have hW : HasLaw (fun ω_W : WienerSeq ↦
          gluedWienerProcess 1 ω_W - gluedWienerProcess (1 / 2) ω_W)
          (gaussianReal 0 (1 / 2)) stdWienerInfinitePi := by
        have h0 := hasLaw_sub_gluedWienerProcess (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
        rwa [show (1 : ℝ≥0) - 1 / 2 = 1 / 2 by ext; norm_num] at h0
      exact hW.comp (measurePreserving_fst :
        MeasurePreserving (Prod.fst : SpaceΩ₀ → WienerSeq) P_ex stdWienerInfinitePi).hasLaw
    have hm_diff : Measurable (fun ω : SpaceΩ₀ ↦ wProc 1 ω - wProc (1 / 2) ω) :=
      (measurable_wProc 1).sub (measurable_wProc (1 / 2))
    change 0 < P_ex ((fun ω : SpaceΩ₀ ↦ wProc 1 ω - wProc (1 / 2) ω) ⁻¹' Set.Ioi 0)
    rw [← Measure.map_apply hm_diff measurableSet_Ioi, hlaw.map_eq]
    exact gaussianReal_Ioi_pos (by norm_num) 0
  have hB_pos : 0 < P_ex B :=
    ((ENNReal.mul_pos h1_pos.ne' h2_pos.ne').trans_eq hB'_eq.symm).trans_le (measure_mono hB'_sub)
  exact absurd hB_zero hB_pos.ne'

end StandingAndNonNested

end Papers.arxiv_2602_15559

end
