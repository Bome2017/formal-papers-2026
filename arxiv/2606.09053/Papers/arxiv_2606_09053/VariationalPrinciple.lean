module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Belcheva, N. Zlateva, "Perturbation
   method for non-convex variational problems", arXiv:2606.09053,
   https://arxiv.org/abs/2606.09053. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09053.Defs
public import Papers.arxiv_2606_09053.Preliminaries
public import Papers.arxiv_2606_09053.Cantor
public import Papers.arxiv_2606_09053.TauCompactness
public import Papers.arxiv_2606_09053.PerturbationSpace
public import Papers.arxiv_2606_09053.PerturbationProperty

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Baire.Lemmas

/-!
# Variational Principle and Existence of Minimizers under Equivalent Norms

This module formalizes Sections 5, 6, and 1 of H. Belcheva and N. Zlateva, *Perturbation method
for non-convex variational
problems* (`arXiv:2606.09053`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_09053.variational_principle`: Deville–Godefroy–Zizler-type variational
  principle producing an arbitrarily small squared continuous seminorm `p` for
  which `H_p` attains its global minimum on `L²([0, 1], X)`.
- `Papers.arxiv_2606_09053.perturbedNorm_ge_norm`,
  `Papers.arxiv_2606_09053.perturbedNorm_le_one_add_mul_norm`,
  `Papers.arxiv_2606_09053.perturbedNorm_add_le`,
  `Papers.arxiv_2606_09053.perturbedNorm_smul`,
  `Papers.arxiv_2606_09053.perturbedNorm_eq_zero_iff`, and
  `Papers.arxiv_2606_09053.kinetic_eq_integral_perturbedNorm_sq`: Equivalent norm properties of
  `|x| = √(‖x‖² + p(x))` and identification of `K_p(v)` with `∫₀¹ |v(t)|² dt`.
- `exists_equivalent_norm_minimizer`: Main existence theorem for lower semicontinuous
  bounded-below potentials under an equivalent norm
  `‖·‖ ≤ |·| ≤ (1 + ε)‖·‖`.
- `ivanov_zlateva_convex_minimizer`: Convex coercive special case deduced directly from the main
  theorem.

## Source correspondence

- `PetrurbMethod_v2.tex`, Section 5 (, Theorem
  ), Section 6 (, Theorem , ), and
  Section 1.
-/

public section

namespace Papers.arxiv_2606_09053

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

section VariationalPrinciple

private noncomputable def coercivityRadius {X : Type*} [Zero X]
    (f : X → EReal) (c : ℝ) : ℝ :=
  max 1 (Real.sqrt (max 0 ((f 0).toReal - c + 1)))

private theorem coercivityRadius_pos {X : Type*} [Zero X]
    (f : X → EReal) (c : ℝ) :
    0 < coercivityRadius f c :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

private theorem f_zero_ne_bot {X : Type*} [Zero X]
    {f : X → EReal} {c : ℝ} (hc : ∀ x : X, (c : EReal) ≤ f x) :
    f 0 ≠ ⊥ := by
  intro hbot
  have hle := hc 0
  rw [hbot] at hle
  exact not_le_of_gt (EReal.bot_lt_coe c) hle

private theorem f_zero_add_one_le_coe_add_coercivityRadius_sq
    {X : Type*} [Zero X]
    {f : X → EReal} {c : ℝ} (hc : ∀ x : X, (c : EReal) ≤ f x) (hf0 : f 0 < ⊤) :
    f 0 + (1 : EReal) ≤ ((c + (coercivityRadius f c) ^ 2 : ℝ) : EReal) := by
  have h0_ne_bot : f 0 ≠ ⊥ := f_zero_ne_bot hc
  have h0_ne_top : f 0 ≠ ⊤ := hf0.ne
  have hsqrt_le : Real.sqrt (max 0 ((f 0).toReal - c + 1)) ≤ coercivityRadius f c :=
    le_max_right _ _
  have hsq : max 0 ((f 0).toReal - c + 1) ≤ (coercivityRadius f c) ^ 2 := by
    calc max 0 ((f 0).toReal - c + 1)
        = (Real.sqrt (max 0 ((f 0).toReal - c + 1))) ^ 2 :=
          (Real.sq_sqrt (le_max_left _ _)).symm
      _ ≤ (coercivityRadius f c) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  have hreal : (f 0).toReal + 1 ≤ c + (coercivityRadius f c) ^ 2 := by
    have h1 : (f 0).toReal - c + 1 ≤ (coercivityRadius f c) ^ 2 :=
      (le_max_right _ _).trans hsq
    linarith
  rw [← EReal.coe_toReal h0_ne_top h0_ne_bot, ← EReal.coe_one, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  exact hreal

private theorem coe_norm_sq_add_le_objective
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → EReal} {c : ℝ} (hc : ∀ x : X, (c : EReal) ≤ f x)
    (p : SquaredSeminorm X) (v : L2Unit X) :
    ((‖v‖ ^ 2 + c : ℝ) : EReal) ≤ objective f p v := by
  have hk_ge : ‖v‖ ^ 2 ≤ kinetic p v := by
    rw [kinetic_eq_norm_sq_add_lifted]
    exact le_add_of_nonneg_right (LiftedSquaredSeminorm.nonneg ⟨p⟩ v)
  rw [objective_def, EReal.coe_add]
  exact add_le_add (EReal.coe_le_coe_iff.mpr hk_ge) (coe_le_potential hc v)

private theorem objective_zero_lt_of_notMem_closedBall
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → EReal} {c : ℝ} (hc : ∀ x : X, (c : EReal) ≤ f x) (hf0 : f 0 < ⊤)
    (p : SquaredSeminorm X) {v : L2Unit X}
    (hv : v ∉ Metric.closedBall (0 : L2Unit X) (coercivityRadius f c)) :
    objective f p 0 < objective f p v := by
  set r := coercivityRadius f c
  have hr_pos : 0 < r := coercivityRadius_pos f c
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hv
  have hr_sq : r ^ 2 < ‖v‖ ^ 2 := pow_lt_pow_left₀ hv hr_pos.le (by norm_num)
  have h0_ne_bot : f 0 ≠ ⊥ := f_zero_ne_bot hc
  have h0_lt_add1 : f 0 < f 0 + (1 : EReal) := by
    rw [← EReal.coe_toReal hf0.ne h0_ne_bot, ← EReal.coe_one, ← EReal.coe_add,
      EReal.coe_lt_coe_iff]
    linarith
  rw [objective_zero_arg hc p]
  calc f 0 < f 0 + (1 : EReal) := h0_lt_add1
    _ ≤ ((c + r ^ 2 : ℝ) : EReal) := f_zero_add_one_le_coe_add_coercivityRadius_sq hc hf0
    _ < ((‖v‖ ^ 2 + c : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
    _ ≤ objective f p v := coe_norm_sq_add_le_objective hc p v

private theorem sInf_objective_image_closedBall_eq_univ
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → EReal} {c : ℝ} (hc : ∀ x : X, (c : EReal) ≤ f x) (hf0 : f 0 < ⊤)
    (p : SquaredSeminorm X) :
    sInf (objective f p '' Metric.closedBall (0 : L2Unit X) (coercivityRadius f c)) =
      sInf (objective f p '' univ) := by
  set S := Metric.closedBall (0 : L2Unit X) (coercivityRadius f c)
  have h0S : (0 : L2Unit X) ∈ S := Metric.mem_closedBall_self (coercivityRadius_pos f c).le
  apply le_antisymm
  · refine le_sInf ?_
    rintro _ ⟨v, _, rfl⟩
    by_cases hv : v ∈ S
    · exact sInf_le ⟨v, hv, rfl⟩
    · exact (sInf_le (mem_image_of_mem (objective f p) h0S)).trans
        (objective_zero_lt_of_notMem_closedBall hc hf0 p hv).le
  · exact sInf_le_sInf (image_mono (subset_univ S))

private theorem isMinOn_univ_of_isMinOn_closedBall
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → EReal} {c : ℝ} (hc : ∀ x : X, (c : EReal) ≤ f x) (hf0 : f 0 < ⊤)
    (p : SquaredSeminorm X) {v_min : L2Unit X}
    (hmin : IsMinOn (objective f p)
      (Metric.closedBall (0 : L2Unit X) (coercivityRadius f c)) v_min) :
    IsMinOn (objective f p) univ v_min := by
  set S := Metric.closedBall (0 : L2Unit X) (coercivityRadius f c)
  have h0S : (0 : L2Unit X) ∈ S := Metric.mem_closedBall_self (coercivityRadius_pos f c).le
  intro v _
  by_cases hv : v ∈ S
  · exact hmin hv
  · exact (hmin h0S).trans (objective_zero_lt_of_notMem_closedBall hc hf0 p hv).le

private theorem sInf_objective_image_closedBall_eq_coe
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → EReal} {c : ℝ} (hc : ∀ x : X, (c : EReal) ≤ f x) (hf0 : f 0 < ⊤)
    (p : SquaredSeminorm X) :
    ∃ m : ℝ, sInf (objective f p '' Metric.closedBall (0 : L2Unit X) (coercivityRadius f c)) =
      (m : EReal) := by
  set S := Metric.closedBall (0 : L2Unit X) (coercivityRadius f c)
  have h0S : (0 : L2Unit X) ∈ S := Metric.mem_closedBall_self (coercivityRadius_pos f c).le
  have h_ne_bot : sInf (objective f p '' S) ≠ ⊥ := by
    intro hbot
    have hle : (c : EReal) ≤ sInf (objective f p '' S) := by
      refine le_sInf ?_
      rintro _ ⟨v, _, rfl⟩
      have hk : (0 : EReal) ≤ (kinetic p v : EReal) :=
        EReal.coe_nonneg.mpr (kinetic_nonneg p v)
      calc (c : EReal) = (0 : EReal) + (c : EReal) := (zero_add _).symm
        _ ≤ (kinetic p v : EReal) + potential f v := add_le_add hk (coe_le_potential hc v)
        _ = objective f p v := rfl
    rw [hbot] at hle
    exact not_le_of_gt (EReal.bot_lt_coe c) hle
  have h_ne_top : sInf (objective f p '' S) ≠ ⊤ := by
    intro htop
    have hle : sInf (objective f p '' S) ≤ objective f p 0 := sInf_le ⟨0, h0S, rfl⟩
    rw [htop, objective_zero_arg hc p] at hle
    exact not_lt_of_ge hle hf0
  exact ⟨(sInf (objective f p '' S)).toReal, (EReal.coe_toReal h_ne_top h_ne_bot).symm⟩

private theorem deltaArgmin_objective_closedBall_nonempty
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → EReal} {c : ℝ} (hc : ∀ x : X, (c : EReal) ≤ f x) (hf0 : f 0 < ⊤)
    (p : SquaredSeminorm X) {δ : ℝ} (hδ : 0 < δ) :
    (deltaArgmin (objective f p)
      (Metric.closedBall (0 : L2Unit X) (coercivityRadius f c)) δ).Nonempty := by
  set S := Metric.closedBall (0 : L2Unit X) (coercivityRadius f c)
  obtain ⟨m, hm⟩ := sInf_objective_image_closedBall_eq_coe hc hf0 p
  have hlt : sInf (objective f p '' S) < sInf (objective f p '' S) + (δ : EReal) := by
    rw [hm, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    linarith
  rcases sInf_lt_iff.mp hlt with ⟨_, ⟨v, hvS, rfl⟩, hv_lt⟩
  exact ⟨v, hvS, hv_lt.le⟩

private theorem abs_lifted_sub_apply_le_dist_mul_radius_sq
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (𝔮 𝔭 : LiftedSquaredSeminorm X) {r : ℝ}
    {v : L2Unit X} (hv : v ∈ Metric.closedBall (0 : L2Unit X) r) :
    |𝔮 v - 𝔭 v| ≤ dist 𝔮 𝔭 * r ^ 2 := by
  have hpt_x : ∀ x : X, |𝔮.base x - 𝔭.base x| ≤ dist 𝔮.base 𝔭.base * ‖x‖ ^ 2 := by
    intro x
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hu : ‖x‖⁻¹ • x ∈ Metric.closedBall (0 : X) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hnx), inv_mul_cancel₀ hnx.ne']
      have hdiff_u : |𝔮.base (‖x‖⁻¹ • x) - 𝔭.base (‖x‖⁻¹ • x)| ≤ dist 𝔮.base 𝔭.base :=
        𝔮.base.abs_sub_le_dist 𝔭.base hu
      have hx_eq : x = ‖x‖ • (‖x‖⁻¹ • x) := by
        rw [smul_smul, mul_inv_cancel₀ hnx.ne', one_smul]
      have heq : 𝔮.base x - 𝔭.base x =
          ‖x‖ ^ 2 * (𝔮.base (‖x‖⁻¹ • x) - 𝔭.base (‖x‖⁻¹ • x)) := by
        conv_lhs => rw [hx_eq]
        rw [𝔮.base.map_smul ‖x‖ _, 𝔭.base.map_smul ‖x‖ _, mul_sub]
      rw [heq, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_right hdiff_u (sq_nonneg _)
  rw [LiftedSquaredSeminorm.apply_def, LiftedSquaredSeminorm.apply_def,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  have hint_q : Integrable (fun t => 𝔮.base ((v : ℝ → X) t)) unitIntervalMeasure :=
    integrableOn_squaredSeminorm_comp 𝔮.base v
  have hint_p : Integrable (fun t => 𝔭.base ((v : ℝ → X) t)) unitIntervalMeasure :=
    integrableOn_squaredSeminorm_comp 𝔭.base v
  have hint_n : Integrable (fun t => ‖(v : ℝ → X) t‖ ^ 2) unitIntervalMeasure :=
    (Lp.memLp v).integrable_norm_pow (by norm_num)
  have hint_norm_sq : ∫ t, ‖(v : ℝ → X) t‖ ^ 2 ∂unitIntervalMeasure = ‖v‖ ^ 2 := by
    have h0 := kinetic_eq_norm_sq_add_lifted (0 : SquaredSeminorm X) v
    simp only [kinetic_def, SquaredSeminorm.zero_apply, intervalIntegral.integral_zero,
      add_zero] at h0
    change _ = ‖v‖ ^ 2 + (0 : LiftedSquaredSeminorm X) v at h0
    rw [LiftedSquaredSeminorm.zero_apply, add_zero, intervalIntegral.integral_of_le zero_le_one]
      at h0
    exact h0
  have hv_norm : ‖v‖ ≤ r := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hv
  have hv_sq : ‖v‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hv_norm 2
  have hdist_eq : dist 𝔮.base 𝔭.base = dist 𝔮 𝔭 := rfl
  change |∫ t, 𝔮.base ((v : ℝ → X) t) ∂unitIntervalMeasure -
    ∫ t, 𝔭.base ((v : ℝ → X) t) ∂unitIntervalMeasure| ≤ dist 𝔮 𝔭 * r ^ 2
  rw [← integral_sub hint_q hint_p, ← Real.norm_eq_abs]
  calc ‖∫ t, (𝔮.base ((v : ℝ → X) t) - 𝔭.base ((v : ℝ → X) t)) ∂unitIntervalMeasure‖
      ≤ ∫ t, ‖𝔮.base ((v : ℝ → X) t) - 𝔭.base ((v : ℝ → X) t)‖ ∂unitIntervalMeasure :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t, dist 𝔮.base 𝔭.base * ‖(v : ℝ → X) t‖ ^ 2 ∂unitIntervalMeasure :=
        integral_mono_ae (hint_q.sub hint_p).norm (hint_n.const_mul _)
          (Filter.Eventually.of_forall fun t => by
            dsimp only
            rw [Real.norm_eq_abs]
            exact hpt_x _)
    _ = dist 𝔮.base 𝔭.base * ∫ t, ‖(v : ℝ → X) t‖ ^ 2 ∂unitIntervalMeasure :=
        integral_const_mul _ _
    _ = dist 𝔮 𝔭 * ‖v‖ ^ 2 := by rw [hdist_eq, hint_norm_sq]
    _ ≤ dist 𝔮 𝔭 * r ^ 2 := mul_le_mul_of_nonneg_left hv_sq dist_nonneg

private noncomputable def goodPerturbationSet
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → EReal) (S : Set (L2Unit X)) (n : ℕ) :
    Set (LiftedSquaredSeminorm X) :=
  {𝔭 | ∃ t : ℝ, 0 < t ∧
    seqNoncompactness (tauTopology X) dist (deltaArgmin (objective f 𝔭.base) S t) <
      ENNReal.ofReal (1 / ((n : ℝ) + 1))}

private theorem objective_le_objective_add_of_lifted_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → EReal) (𝔭 𝔮 : LiftedSquaredSeminorm X) (v : L2Unit X)
    {δ : ℝ} (hdiff : 𝔮 v ≤ 𝔭 v + δ) :
    objective f 𝔮.base v ≤ objective f 𝔭.base v + (δ : EReal) := by
  have hk_le : kinetic 𝔮.base v ≤ kinetic 𝔭.base v + δ := by
    rw [kinetic_eq_norm_sq_add_lifted, kinetic_eq_norm_sq_add_lifted]
    change ‖v‖ ^ 2 + 𝔮 v ≤ ‖v‖ ^ 2 + 𝔭 v + δ
    linarith
  calc objective f 𝔮.base v
      = (kinetic 𝔮.base v : EReal) + potential f v := rfl
    _ ≤ ((kinetic 𝔭.base v + δ : ℝ) : EReal) + potential f v :=
        add_le_add (EReal.coe_le_coe_iff.mpr hk_le) le_rfl
    _ = ((kinetic 𝔭.base v : EReal) + (δ : EReal)) + potential f v := by
        rw [EReal.coe_add]
    _ = objective f 𝔭.base v + (δ : EReal) := by
        rw [objective_def]
        ac_rfl

private theorem isOpen_goodPerturbationSet
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → EReal} {c : ℝ} (hc : ∀ x : X, (c : EReal) ≤ f x) (hf0 : f 0 < ⊤) (n : ℕ) :
    IsOpen (goodPerturbationSet f
      (Metric.closedBall (0 : L2Unit X) (coercivityRadius f c)) n) := by
  set r := coercivityRadius f c
  set S := Metric.closedBall (0 : L2Unit X) r
  have hr_pos : 0 < r := coercivityRadius_pos f c
  have hr_sq_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
  rw [Metric.isOpen_iff]
  rintro 𝔭 ⟨t, ht_pos, ht_lt⟩
  let β : ℝ := t / 3
  have hβ_pos : 0 < β := by
    dsimp only [β]
    linarith
  let η : ℝ := β / (2 * r ^ 2)
  have hη_pos : 0 < η := div_pos hβ_pos (by positivity)
  refine ⟨η, hη_pos, fun 𝔮 h𝔮 => ?_⟩
  rw [Metric.mem_ball] at h𝔮
  have h_unif : ∀ v ∈ S, |𝔮 v - 𝔭 v| ≤ β / 2 := by
    intro v hv
    have h1 := abs_lifted_sub_apply_le_dist_mul_radius_sq 𝔮 𝔭 hv
    have h2 : dist 𝔮 𝔭 * r ^ 2 < η * r ^ 2 := mul_lt_mul_of_pos_right h𝔮 hr_sq_pos
    have h3 : η * r ^ 2 = β / 2 := by
      dsimp only [η]
      field_simp [hr_sq_pos.ne']
    linarith
  have h_obj_qp : ∀ v ∈ S, objective f 𝔮.base v ≤ objective f 𝔭.base v + ((β / 2 : ℝ) : EReal) := by
    intro v hv
    have hle : 𝔮 v ≤ 𝔭 v + β / 2 := by
      have := (abs_le.mp (h_unif v hv)).2
      linarith
    exact objective_le_objective_add_of_lifted_le f 𝔭 𝔮 v hle
  have h_obj_pq : ∀ v ∈ S, objective f 𝔭.base v ≤ objective f 𝔮.base v + ((β / 2 : ℝ) : EReal) := by
    intro v hv
    have hle : 𝔭 v ≤ 𝔮 v + β / 2 := by
      have := (abs_le.mp (h_unif v hv)).1
      linarith
    exact objective_le_objective_add_of_lifted_le f 𝔮 𝔭 v hle
  obtain ⟨mp, hmp⟩ := sInf_objective_image_closedBall_eq_coe hc hf0 𝔭.base
  obtain ⟨mq, hmq⟩ := sInf_objective_image_closedBall_eq_coe hc hf0 𝔮.base
  have hinf_le : sInf (objective f 𝔮.base '' S) ≤ (mp : EReal) + ((β / 2 : ℝ) : EReal) := by
    rw [hmq, ← EReal.coe_add, EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε' hε' => ?_
    have hlt : sInf (objective f 𝔭.base '' S) < ((mp + ε' : ℝ) : EReal) := by
      rw [hmp, EReal.coe_lt_coe_iff]
      linarith
    rcases sInf_lt_iff.mp hlt with ⟨_, ⟨v, hvS, rfl⟩, hv_lt⟩
    have hv_le : objective f 𝔮.base v ≤ ((mp + ε' + β / 2 : ℝ) : EReal) := by
      calc objective f 𝔮.base v
          ≤ objective f 𝔭.base v + ((β / 2 : ℝ) : EReal) := h_obj_qp v hvS
        _ ≤ ((mp + ε' : ℝ) : EReal) + ((β / 2 : ℝ) : EReal) := add_le_add hv_lt.le le_rfl
        _ = ((mp + ε' + β / 2 : ℝ) : EReal) := (EReal.coe_add _ _).symm
    have hinf_v : sInf (objective f 𝔮.base '' S) ≤ ((mp + ε' + β / 2 : ℝ) : EReal) :=
      (sInf_le (mem_image_of_mem (objective f 𝔮.base) hvS)).trans hv_le
    rw [hmq, EReal.coe_le_coe_iff] at hinf_v
    linarith
  have hsub : deltaArgmin (objective f 𝔮.base) S β ⊆ deltaArgmin (objective f 𝔭.base) S t := by
    intro v hv
    rw [mem_deltaArgmin_iff] at hv ⊢
    refine ⟨hv.1, ?_⟩
    have ht_eq : t = 2 * β + β := by
      dsimp only [β]
      ring
    calc objective f 𝔭.base v
        ≤ objective f 𝔮.base v + ((β / 2 : ℝ) : EReal) := h_obj_pq v hv.1
      _ ≤ (sInf (objective f 𝔮.base '' S) + (β : EReal)) + ((β / 2 : ℝ) : EReal) :=
          add_le_add hv.2 le_rfl
      _ ≤ ((mp : EReal) + ((β / 2 : ℝ) : EReal) + (β : EReal)) + ((β / 2 : ℝ) : EReal) :=
          add_le_add (add_le_add hinf_le le_rfl) le_rfl
      _ = (mp : EReal) + ((2 * β : ℝ) : EReal) := by
          rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add]
          congr 1
          ring
      _ ≤ (mp : EReal) + ((2 * β + β : ℝ) : EReal) :=
          add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (by linarith))
      _ = sInf (objective f 𝔭.base '' S) + (t : EReal) := by rw [hmp, ht_eq]
  refine ⟨β, hβ_pos, (seqNoncompactness_mono hsub).trans_lt ht_lt⟩

private theorem dense_goodPerturbationSet
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {f : X → EReal} {c : ℝ} (hc : ∀ x : X, (c : EReal) ≤ f x) (hf0 : f 0 < ⊤) (n : ℕ) :
    Dense (goodPerturbationSet f
      (Metric.closedBall (0 : L2Unit X) (coercivityRadius f c)) n) := by
  set S := Metric.closedBall (0 : L2Unit X) (coercivityRadius f c)
  have h0S : (0 : L2Unit X) ∈ S := Metric.mem_closedBall_self (coercivityRadius_pos f c).le
  rw [Metric.dense_iff]
  intro 𝔥 ε' hε'
  let ε₁ : ℝ := min (min ε' (1 / ((n : ℝ) + 1))) 1
  have hε₁_pos : 0 < ε₁ := lt_min (lt_min hε' (by positivity)) zero_lt_one
  have hε₁_le_ε' : ε₁ ≤ ε' := (min_le_left _ _).trans (min_le_left _ _)
  have hε₁_le_n : ε₁ ≤ 1 / ((n : ℝ) + 1) := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨δ, hδ_pos, hpert⟩ := exists_perturbation_small_deltaArgmin (X := X) hε₁_pos
  obtain ⟨v₀, hv₀_h⟩ := deltaArgmin_objective_closedBall_nonempty hc hf0 𝔥.base hδ_pos
  obtain ⟨𝔭, h𝔭_dist, hv₀_p_univ, h𝔭_mu⟩ := hpert v₀
  have hinf_pS : sInf ((fun v => (𝔭 v : EReal)) '' S) = 0 := by
    apply le_antisymm
    · calc sInf ((fun v => (𝔭 v : EReal)) '' S)
          ≤ (𝔭 0 : EReal) := sInf_le ⟨0, h0S, rfl⟩
        _ = 0 := by simp
    · refine le_sInf ?_
      rintro _ ⟨v, _, rfl⟩
      exact EReal.coe_nonneg.mpr (𝔭.nonneg v)
  have hv₀_p_S : v₀ ∈ deltaArgmin (fun v => (𝔭 v : EReal)) S δ := by
    rw [mem_deltaArgmin_iff, hinf_pS, zero_add]
    rw [mem_deltaArgmin_liftedSquaredSeminorm_iff] at hv₀_p_univ
    exact ⟨hv₀_h.1, EReal.coe_le_coe_iff.mpr hv₀_p_univ⟩
  have hsub_add :
      deltaArgmin (fun v => objective f 𝔥.base v + (𝔭 v : EReal)) S δ ⊆
        deltaArgmin (objective f 𝔥.base) S (3 * δ) ∩
          deltaArgmin (fun v => (𝔭 v : EReal)) S (3 * δ) :=
    deltaArgmin_add_subset
      ⟨c, fun v _ => by
        calc (c : EReal) = (0 : EReal) + (c : EReal) := (zero_add _).symm
          _ ≤ (kinetic 𝔥.base v : EReal) + potential f v :=
              add_le_add (EReal.coe_nonneg.mpr (kinetic_nonneg 𝔥.base v)) (coe_le_potential hc v)⟩
      ⟨0, fun v _ => EReal.coe_nonneg.mpr (𝔭.nonneg v)⟩
      ⟨0, h0S, by simpa [objective_zero_arg hc 𝔥.base] using hf0⟩
      ⟨0, h0S, by simp⟩
      ⟨v₀, hv₀_h, hv₀_p_S⟩
  have hobj_eq : (fun v => objective f 𝔥.base v + (𝔭 v : EReal)) =
      objective f (𝔥 + 𝔭).base := by
    ext v
    exact (objective_add_squaredSeminorm f 𝔥.base 𝔭.base v).symm
  have hsub_univ :
      deltaArgmin (objective f (𝔥 + 𝔭).base) S δ ⊆
        deltaArgmin (fun v => (𝔭 v : EReal)) univ (3 * δ) := by
    intro v hv
    rw [← hobj_eq] at hv
    have hvS := (hsub_add hv).2
    rw [mem_deltaArgmin_iff, hinf_pS, zero_add, EReal.coe_le_coe_iff] at hvS
    exact (mem_deltaArgmin_liftedSquaredSeminorm_iff 𝔭).mpr hvS.2
  have hmem_D : 𝔥 + 𝔭 ∈ goodPerturbationSet f S n := by
    refine ⟨δ, hδ_pos, ?_⟩
    calc seqNoncompactness (tauTopology X) dist (deltaArgmin (objective f (𝔥 + 𝔭).base) S δ)
        ≤ seqNoncompactness (tauTopology X) dist
            (deltaArgmin (fun v => (𝔭 v : EReal)) univ (3 * δ)) :=
          seqNoncompactness_mono hsub_univ
      _ < ENNReal.ofReal ε₁ := h𝔭_mu
      _ ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := ENNReal.ofReal_le_ofReal hε₁_le_n
  have hdist_lt : dist (𝔥 + 𝔭) 𝔥 < ε' := by
    calc dist (𝔥 + 𝔭) 𝔥 = dist (𝔥 + 𝔭) (𝔥 + 0) := by rw [add_zero]
      _ = dist 𝔭 0 := LiftedSquaredSeminorm.dist_add_left 𝔥 𝔭 0
      _ < ε₁ := h𝔭_dist
      _ ≤ ε' := hε₁_le_ε'
  exact ⟨𝔥 + 𝔭, Metric.mem_ball.mpr hdist_lt, hmem_D⟩

private noncomputable def decreasingSubseq (t : ℕ → ℝ) : ℕ → ℝ
  | 0 => min (t 0) (1 / 2)
  | n + 1 => min (decreasingSubseq t n / 2) (t (n + 1))

private theorem decreasingSubseq_pos {t : ℕ → ℝ} (ht : ∀ n : ℕ, 0 < t n) :
    ∀ n : ℕ, 0 < decreasingSubseq t n
  | 0 => lt_min (ht 0) (by norm_num)
  | n + 1 => lt_min (half_pos (decreasingSubseq_pos ht n)) (ht (n + 1))

private theorem decreasingSubseq_antitone {t : ℕ → ℝ} (ht : ∀ n : ℕ, 0 < t n) :
    Antitone (decreasingSubseq t) := by
  refine antitone_nat_of_succ_le fun n => ?_
  dsimp only [decreasingSubseq]
  exact (min_le_left _ _).trans (half_le_self (decreasingSubseq_pos ht n).le)

private theorem decreasingSubseq_le (t : ℕ → ℝ) :
    ∀ n : ℕ, decreasingSubseq t n ≤ t n
  | 0 => min_le_left _ _
  | _ + 1 => min_le_right _ _

private theorem decreasingSubseq_le_half_pow (t : ℕ → ℝ) :
    ∀ n : ℕ, decreasingSubseq t n ≤ (1 / 2 : ℝ) ^ (n + 1)
  | 0 => by
    dsimp only [decreasingSubseq]
    exact (min_le_right (t 0) (1 / 2)).trans_eq (pow_one (1 / 2 : ℝ)).symm
  | n + 1 => by
    have h1 : decreasingSubseq t (n + 1) ≤ decreasingSubseq t n / 2 := min_le_left _ _
    have h2 : decreasingSubseq t n ≤ (1 / 2 : ℝ) ^ (n + 1) := decreasingSubseq_le_half_pow t n
    calc decreasingSubseq t (n + 1)
        ≤ decreasingSubseq t n / 2 := h1
      _ ≤ (1 / 2 : ℝ) ^ (n + 1) / 2 := div_le_div_of_nonneg_right h2 zero_le_two
      _ = (1 / 2 : ℝ) ^ (n + 2) := by ring

private theorem decreasingSubseq_tendsto_zero {t : ℕ → ℝ} (ht : ∀ n : ℕ, 0 < t n) :
    Tendsto (decreasingSubseq t) atTop (nhds 0) := by
  have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
    (fun n => (decreasingSubseq_pos ht n).le) (decreasingSubseq_le_half_pow t)

/-- **Variational principle**: For every proper, lower semicontinuous,
bounded-below potential `f : X → EReal` with `f 0 < ⊤` on a Banach space `X` and every `ε > 0`,
there exists a squared continuous seminorm `p` with `dist p 0 < ε` such that the perturbed action
`H_p(v) = K_p(v) + F(v)` attains its global minimum on `L²([0, 1], X)`. -/
theorem variational_principle
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {f : X → EReal} (hf_lsc : LowerSemicontinuous f)
    (hf_bdd : ∃ c : ℝ, ∀ x : X, (c : EReal) ≤ f x)
    (hf0 : f 0 < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : SquaredSeminorm X, dist p 0 < ε ∧
      ∃ v_min : L2Unit X, IsMinOn (objective f p) univ v_min := by
  obtain ⟨c, hc⟩ := hf_bdd
  set r := coercivityRadius f c
  set S := Metric.closedBall (0 : L2Unit X) r
  have hr_pos : 0 < r := coercivityRadius_pos f c
  have hS_ne : S.Nonempty := ⟨0, Metric.mem_closedBall_self hr_pos.le⟩
  have hS_closed : IsClosed S := Metric.isClosed_closedBall
  have hbaire : Dense (⋂ n : ℕ, goodPerturbationSet f S n) :=
    dense_iInter_of_isOpen_nat
      (fun n => isOpen_goodPerturbationSet hc hf0 n)
      (fun n => dense_goodPerturbationSet hc hf0 n)
  obtain ⟨𝔭, h𝔭_ball, h𝔭_inter⟩ :=
    hbaire.inter_open_nonempty (Metric.ball (0 : LiftedSquaredSeminorm X) ε)
      Metric.isOpen_ball ⟨0, Metric.mem_ball_self hε⟩
  have h𝔭_n : ∀ n : ℕ, ∃ t : ℝ, 0 < t ∧
      seqNoncompactness (tauTopology X) dist (deltaArgmin (objective f 𝔭.base) S t) <
        ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    exact mem_iInter.mp h𝔭_inter n
  choose t ht_pos ht_mu using h𝔭_n
  let s : ℕ → ℝ := decreasingSubseq t
  have hs_pos : ∀ n : ℕ, 0 < s n := decreasingSubseq_pos ht_pos
  have hs_anti : Antitone s := decreasingSubseq_antitone ht_pos
  have hs_le_t : ∀ n : ℕ, s n ≤ t n := decreasingSubseq_le t
  have hs_tendsto : Tendsto s atTop (nhds 0) := decreasingSubseq_tendsto_zero ht_pos
  let A : ℕ → Set (L2Unit X) := fun n => deltaArgmin (objective f 𝔭.base) S (s n)
  have hAS : ∀ n : ℕ, A n ⊆ S := fun _ _ hv => hv.1
  have hAne : ∀ n : ℕ, (A n).Nonempty :=
    fun n => deltaArgmin_objective_closedBall_nonempty hc hf0 𝔭.base (hs_pos n)
  have hA_anti : Antitone A := by
    intro m n hmn v hv
    refine ⟨hv.1, hv.2.trans (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (hs_anti hmn)))⟩
  have hA_closed : ∀ n : ℕ, @IsSeqClosed _ (tauTopology X) (A n) :=
    fun n => isSeqClosed_tauTopology_deltaArgmin_objective hf_lsc hc 𝔭.base r (s n)
  have hA_mu : Tendsto (fun n => seqNoncompactness (tauTopology X) dist (A n)) atTop (nhds 0) := by
    have hupper : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (nhds 0) := by
      have h1 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa [Function.comp_def] using h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ => bot_le) fun n => ?_
    have hsub : A n ⊆ deltaArgmin (objective f 𝔭.base) S (t n) := by
      intro v hv
      exact ⟨hv.1, hv.2.trans (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (hs_le_t n)))⟩
    exact (seqNoncompactness_mono hsub).trans (ht_mu n).le
  obtain ⟨v_min, hv_min_inter⟩ :=
    cantor_lemma_tauTopology hS_ne hS_closed hAS hAne hA_anti hA_closed hA_mu
  obtain ⟨m, hm⟩ := sInf_objective_image_closedBall_eq_coe hc hf0 𝔭.base
  have hv_min_S : IsMinOn (objective f 𝔭.base) S v_min := by
    intro v hvS
    have hv_le : objective f 𝔭.base v_min ≤ (m : EReal) := by
      have hseq : ∀ n : ℕ, objective f 𝔭.base v_min ≤ ((m + s n : ℝ) : EReal) := by
        intro n
        have hmem := (mem_iInter.mp hv_min_inter n).2
        rwa [hm, ← EReal.coe_add] at hmem
      have hlim : Tendsto (fun n : ℕ => ((m + s n : ℝ) : EReal)) atTop (nhds (m : EReal)) := by
        have h1 : Tendsto (fun n : ℕ => m + s n) atTop (nhds m) := by
          simpa using tendsto_const_nhds.add hs_tendsto
        exact (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp h1
      exact ge_of_tendsto hlim (Filter.Eventually.of_forall hseq)
    exact hv_le.trans (hm ▸ sInf_le ⟨v, hvS, rfl⟩)
  have hdist_base : dist 𝔭.base 0 < ε := by
    simpa [LiftedSquaredSeminorm.dist_def, Metric.mem_ball] using h𝔭_ball
  exact ⟨𝔭.base, hdist_base, v_min, isMinOn_univ_of_isMinOn_closedBall hc hf0 𝔭.base hv_min_S⟩

end VariationalPrinciple

section EquivalentNormMain

/-- The perturbed norm `|x| = √(‖x‖² + p(x))` dominates the original norm `‖x‖`. -/
theorem perturbedNorm_ge_norm
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : SquaredSeminorm X) (x : X) :
    ‖x‖ ≤ (perturbedNorm p).norm x := by
  rw [perturbedNorm_apply]
  calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
    _ ≤ Real.sqrt (‖x‖ ^ 2 + p x) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (p.nonneg x))

/-- When `dist p 0 < ε` (`0 < ε`), the perturbed norm satisfies `|x| ≤ (1 + ε) * ‖x‖`. -/
theorem perturbedNorm_le_one_add_mul_norm
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p : SquaredSeminorm X} {ε : ℝ} (hε : 0 < ε) (hp : dist p 0 < ε) (x : X) :
    (perturbedNorm p).norm x ≤ (1 + ε) * ‖x‖ := by
  rw [perturbedNorm_apply]
  have hpx : p x ≤ ε * ‖x‖ ^ 2 :=
    (p.apply_le_dist_zero_mul_norm_sq x).trans (mul_le_mul_of_nonneg_right hp.le (sq_nonneg _))
  have hsq : ‖x‖ ^ 2 + p x ≤ ((1 + ε) * ‖x‖) ^ 2 := by
    nlinarith [sq_nonneg ‖x‖]
  calc Real.sqrt (‖x‖ ^ 2 + p x)
      ≤ Real.sqrt (((1 + ε) * ‖x‖) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = (1 + ε) * ‖x‖ := Real.sqrt_sq (mul_nonneg (by linarith) (norm_nonneg x))

/-- Triangle inequality for the perturbed norm `|x| = √(‖x‖² + p(x))`. -/
theorem perturbedNorm_add_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : SquaredSeminorm X) (x y : X) :
    (perturbedNorm p).norm (x + y) ≤ (perturbedNorm p).norm x + (perturbedNorm p).norm y := by
  simp only [perturbedNorm_apply]
  set q := p.toSeminorm
  have hqx : 0 ≤ q x := apply_nonneg q x
  have hqy : 0 ≤ q y := apply_nonneg q y
  have hq_tri : q (x + y) ≤ q x + q y := map_add_le_add q x y
  have hcs_sq : (‖x‖ * ‖y‖ + q x * q y) ^ 2 ≤ (‖x‖ ^ 2 + (q x) ^ 2) * (‖y‖ ^ 2 + (q y) ^ 2) := by
    have hdiff : 0 ≤ (‖x‖ * q y - ‖y‖ * q x) ^ 2 := sq_nonneg _
    have hid : (‖x‖ ^ 2 + (q x) ^ 2) * (‖y‖ ^ 2 + (q y) ^ 2) - (‖x‖ * ‖y‖ + q x * q y) ^ 2 =
        (‖x‖ * q y - ‖y‖ * q x) ^ 2 := by ring
    linarith
  have hcs : ‖x‖ * ‖y‖ + q x * q y ≤
      Real.sqrt (‖x‖ ^ 2 + (q x) ^ 2) * Real.sqrt (‖y‖ ^ 2 + (q y) ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le hcs_sq
  have hsq_sum : ‖x + y‖ ^ 2 + p (x + y) ≤
      (Real.sqrt (‖x‖ ^ 2 + p x) + Real.sqrt (‖y‖ ^ 2 + p y)) ^ 2 := by
    have hpx : p x = (q x) ^ 2 := (p.sq_toSeminorm x).symm
    have hpy : p y = (q y) ^ 2 := (p.sq_toSeminorm y).symm
    have hpxy : p (x + y) = (q (x + y)) ^ 2 := (p.sq_toSeminorm (x + y)).symm
    have hn_sq : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
    have hq_sq : (q (x + y)) ^ 2 ≤ (q x + q y) ^ 2 :=
      pow_le_pow_left₀ (apply_nonneg q _) hq_tri 2
    rw [hpx, hpy, hpxy]
    have hsqrt_sq : (Real.sqrt (‖x‖ ^ 2 + (q x) ^ 2) + Real.sqrt (‖y‖ ^ 2 + (q y) ^ 2)) ^ 2 =
        (‖x‖ ^ 2 + (q x) ^ 2) + (‖y‖ ^ 2 + (q y) ^ 2) +
          2 * (Real.sqrt (‖x‖ ^ 2 + (q x) ^ 2) * Real.sqrt (‖y‖ ^ 2 + (q y) ^ 2)) := by
      calc (Real.sqrt (‖x‖ ^ 2 + (q x) ^ 2) + Real.sqrt (‖y‖ ^ 2 + (q y) ^ 2)) ^ 2
          = (Real.sqrt (‖x‖ ^ 2 + (q x) ^ 2)) ^ 2 + (Real.sqrt (‖y‖ ^ 2 + (q y) ^ 2)) ^ 2 +
              2 * (Real.sqrt (‖x‖ ^ 2 + (q x) ^ 2) * Real.sqrt (‖y‖ ^ 2 + (q y) ^ 2)) := by ring
        _ = (‖x‖ ^ 2 + (q x) ^ 2) + (‖y‖ ^ 2 + (q y) ^ 2) +
              2 * (Real.sqrt (‖x‖ ^ 2 + (q x) ^ 2) * Real.sqrt (‖y‖ ^ 2 + (q y) ^ 2)) := by
            rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hexpand : (‖x‖ + ‖y‖) ^ 2 + (q x + q y) ^ 2 =
        (‖x‖ ^ 2 + (q x) ^ 2) + (‖y‖ ^ 2 + (q y) ^ 2) + 2 * (‖x‖ * ‖y‖ + q x * q y) := by ring
    linarith
  exact Real.sqrt_le_iff.mpr
    ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hsq_sum⟩

/-- Absolute homogeneity `|c • x| = |c| * |x|` for the perturbed norm. -/
theorem perturbedNorm_smul
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : SquaredSeminorm X) (c : ℝ) (x : X) :
    (perturbedNorm p).norm (c • x) = |c| * (perturbedNorm p).norm x := by
  simp only [perturbedNorm_apply, norm_smul, Real.norm_eq_abs, p.map_smul]
  have heq : (|c| * ‖x‖) ^ 2 + c ^ 2 * p x = |c| ^ 2 * (‖x‖ ^ 2 + p x) := by
    rw [mul_pow, sq_abs]
    ring
  rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg c)]

/-- Definiteness `|x| = 0 ↔ x = 0` for the perturbed norm. -/
theorem perturbedNorm_eq_zero_iff
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : SquaredSeminorm X) (x : X) :
    (perturbedNorm p).norm x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have hle : ‖x‖ ≤ 0 := (perturbedNorm_ge_norm p x).trans_eq hx
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg x))
  · rintro rfl
    simp [perturbedNorm_apply]

/-- The perturbed kinetic energy `K_p(v)` equals `∫₀¹ |v(t)|² dt` in the perturbed norm. -/
theorem kinetic_eq_integral_perturbedNorm_sq
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : SquaredSeminorm X) (v : L2Unit X) :
    kinetic p v = ∫ t in (0 : ℝ)..1, ((perturbedNorm p).norm ((v : ℝ → X) t)) ^ 2 := by
  have hpt : (fun t => ((perturbedNorm p).norm ((v : ℝ → X) t)) ^ 2) =
      fun t => ‖(v : ℝ → X) t‖ ^ 2 + p ((v : ℝ → X) t) := by
    ext t
    rw [perturbedNorm_apply, Real.sq_sqrt (add_nonneg (sq_nonneg _) (p.nonneg _))]
  have hint_n : IntervalIntegrable (fun t => ‖(v : ℝ → X) t‖ ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      ((Lp.memLp v).integrable_norm_pow (by norm_num))
  have hint_p : IntervalIntegrable (fun t => p ((v : ℝ → X) t)) volume 0 1 :=
    intervalIntegrable_squaredSeminorm_comp p v
  rw [hpt, intervalIntegral.integral_add hint_n hint_p, kinetic_def]

/-- **Main result**: For any Banach space `X`, any proper, lower semicontinuous,
bounded-below potential `f : X → EReal` with `f 0 < ⊤`, and any `ε > 0`, there exists an
equivalent norm `|·|` on `X` satisfying `‖·‖ ≤ |·| ≤ (1 + ε)‖·‖` for which the perturbed
variational problem `(P_{|·|})` admits a global minimizer on `L²([0, 1], X)`. -/
theorem exists_equivalent_norm_minimizer
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {f : X → EReal} (hf_lsc : LowerSemicontinuous f)
    (hf_bdd : ∃ c : ℝ, ∀ x : X, (c : EReal) ≤ f x)
    (hf0 : f 0 < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : SquaredSeminorm X,
      (∀ x : X, ‖x‖ ≤ (perturbedNorm p).norm x ∧
        (perturbedNorm p).norm x ≤ (1 + ε) * ‖x‖) ∧
      (∀ x y : X, (perturbedNorm p).norm (x + y) ≤
        (perturbedNorm p).norm x + (perturbedNorm p).norm y) ∧
      (∀ (c : ℝ) (x : X), (perturbedNorm p).norm (c • x) =
        |c| * (perturbedNorm p).norm x) ∧
      (∀ x : X, (perturbedNorm p).norm x = 0 ↔ x = 0) ∧
      ∃ v_min : L2Unit X, IsMinOn
        (fun v : L2Unit X =>
          ((∫ t in (0 : ℝ)..1, ((perturbedNorm p).norm ((v : ℝ → X) t)) ^ 2 : ℝ) : EReal) +
            potential f v)
        univ v_min := by
  obtain ⟨p, hp_dist, v_min, hv_min⟩ := variational_principle hf_lsc hf_bdd hf0 hε
  refine ⟨p,
    fun x => ⟨perturbedNorm_ge_norm p x, perturbedNorm_le_one_add_mul_norm hε hp_dist x⟩,
    perturbedNorm_add_le p,
    perturbedNorm_smul p,
    perturbedNorm_eq_zero_iff p,
    v_min, ?_⟩
  have heq : (fun v : L2Unit X =>
      ((∫ t in (0 : ℝ)..1, ((perturbedNorm p).norm ((v : ℝ → X) t)) ^ 2 : ℝ) : EReal) +
        potential f v) = objective f p := by
    ext v
    rw [← kinetic_eq_integral_perturbedNorm_sq p v, ← objective_def]
  rw [heq]
  exact hv_min

/-- **Ivanov–Zlateva convex theorem**: When `f : X → EReal` is proper, lower
semicontinuous, convex, and coercive (`f(x) ≥ k‖x‖` for some `k > 0`), for every `ε > 0` there is
an equivalent norm `‖·‖ ≤ |·| ≤ (1 + ε)‖·‖` on `X` for which `(P_{|·|})` has a solution. -/
theorem ivanov_zlateva_convex_minimizer
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {f : X → EReal} (hf_lsc : LowerSemicontinuous f)
    (hf_conv : ∀ (x y : X) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a • x + b • y) ≤ (a : EReal) * f x + (b : EReal) * f y)
    (hf0 : f 0 < ⊤)
    (hf_coercive : ∃ k : ℝ, 0 < k ∧ ∀ x : X, ((k * ‖x‖ : ℝ) : EReal) ≤ f x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : SquaredSeminorm X,
      (∀ x : X, ‖x‖ ≤ (perturbedNorm p).norm x ∧
        (perturbedNorm p).norm x ≤ (1 + ε) * ‖x‖) ∧
      (∀ x y : X, (perturbedNorm p).norm (x + y) ≤
        (perturbedNorm p).norm x + (perturbedNorm p).norm y) ∧
      (∀ (c : ℝ) (x : X), (perturbedNorm p).norm (c • x) =
        |c| * (perturbedNorm p).norm x) ∧
      (∀ x : X, (perturbedNorm p).norm x = 0 ↔ x = 0) ∧
      ∃ v_min : L2Unit X, IsMinOn
        (fun v : L2Unit X =>
          ((∫ t in (0 : ℝ)..1, ((perturbedNorm p).norm ((v : ℝ → X) t)) ^ 2 : ℝ) : EReal) +
            potential f v)
        univ v_min := by
  obtain ⟨k, hk_pos, hk_le⟩ := hf_coercive
  have hf_bdd : ∃ c : ℝ, ∀ x : X, (c : EReal) ≤ f x := by
    refine ⟨0, fun x => ?_⟩
    have hx_mid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x = x := by module
    have hconv_x : f x ≤ ((1 / 2 : ℝ) : EReal) * f x + ((1 / 2 : ℝ) : EReal) * f x := by
      have h := hf_conv x x (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
      rwa [hx_mid] at h
    have hhalf : ((1 / 2 : ℝ) : EReal) * f x + ((1 / 2 : ℝ) : EReal) * f x = f x := by
      cases hfx : f x using EReal.rec with
      | bot =>
        exfalso
        exact not_le_of_gt (EReal.bot_lt_coe (k * ‖x‖)) (hfx ▸ hk_le x)
      | top =>
        rw [EReal.coe_mul_top_of_pos (by norm_num), EReal.top_add_top]
      | coe r =>
        rw [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]
        ring
    calc (0 : EReal) ≤ ((k * ‖x‖ : ℝ) : EReal) :=
          EReal.coe_nonneg.mpr (mul_nonneg hk_pos.le (norm_nonneg x))
      _ ≤ f x := hk_le x
      _ ≤ ((1 / 2 : ℝ) : EReal) * f x + ((1 / 2 : ℝ) : EReal) * f x := hconv_x
      _ = f x := hhalf
  exact exists_equivalent_norm_minimizer hf_lsc hf_bdd hf0 hε

end EquivalentNormMain

end Papers.arxiv_2606_09053
