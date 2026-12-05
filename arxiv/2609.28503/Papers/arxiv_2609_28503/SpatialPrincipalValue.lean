module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Ru Pei, "Uniform displacement bounds
   and Gibbs limits for periodic one-dimensional Riesz gases", arXiv:2609.28503 (v1),
   https://arxiv.org/abs/2609.28503. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMeasure.CountingMeasure
public import Papers.arxiv_2609_28503.FullPotentialLimit
public import Papers.arxiv_2609_28503.LogConcaveMoments

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.MeasureTheory.Measure.IntegerValued.Basic

/-!
# Spatial Principal Values and Logarithmic Displacement Envelopes

Section 5.1 and Figure `fig:crossings` of Yan Ru Pei, "Uniform displacement bounds and Gibbs
limits for periodic
one-dimensional Riesz gases" (`arXiv:2609.28503v1`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2609_28503

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Interval

/-! ### 1. Far-field kernel and derivative bounds -/

private lemma tendsto_zero_of_nonneg_le {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : Tendsto g l (𝓝 0)) (hle : ∀ᶠ x in l, f x ≤ g x) :
    Tendsto f l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg (Eventually.of_forall hf) hle

private lemma abs_sub_ge_half_of_far {R y v : ℝ} (hR : 0 ≤ R) (hy : 2 * R + 1 ≤ |y|)
    (hv : |v| ≤ R) : |y| / 2 ≤ |v - y| ∧ 0 < |v - y| := by
  have h := abs_sub_abs_le_abs_sub y v; rw [abs_sub_comm] at h; exact ⟨by linarith, by linarith⟩

private lemma rpow_abs_sub_le_of_far {R y v p : ℝ} (hR : 0 ≤ R) (hy : 2 * R + 1 ≤ |y|)
    (hv : |v| ≤ R) (hp : p ≤ 0) : |v - y| ^ p ≤ (1 / 2 : ℝ) ^ p * |y| ^ p := by
  have hpow := Real.rpow_le_rpow_of_nonpos (by linarith) (abs_sub_ge_half_of_far hR hy hv).1 hp
  rwa [div_eq_mul_inv, ← one_div, Real.mul_rpow (by linarith) (by positivity), mul_comm] at hpow

private lemma abs_sub_le_of_deriv_Icc {A B C : ℝ} {F F' : ℝ → ℝ} {x x' : ℝ}
    (hx : x ∈ Icc A B) (hx' : x' ∈ Icc A B) (hC : 0 ≤ C)
    (hd : ∀ v ∈ uIcc x x', HasDerivAt F (F' v) v ∧ ‖F' v‖ ≤ C) :
    |F x - F x'| ≤ (B - A) * C := by
  have hmvt := (convex_uIcc x x').norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v hv ↦ (hd v hv).1.hasDerivWithinAt) (fun v hv ↦ (hd v hv).2)
    left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm (F x'), abs_sub_comm x' x] at hmvt
  exact hmvt.trans ((mul_le_mul_of_nonneg_left (abs_le.mpr
    ⟨by linarith [hx.1, hx'.2], by linarith [hx.2, hx'.1]⟩) hC).trans_eq (mul_comm C _))

/-- Far-field uniform bound on $\delta(\cdot, \cdot; y)$. -/
theorem rectSupNorm_deltaLine_le_of_far {a R y : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hR : 0 ≤ R)
    (hy : 2 * R + 1 ≤ |y|) :
    rectSupNorm R (fun x x' ↦ deltaLine a x x' y) ≤
      2 * R * a * (1 / 2 : ℝ) ^ (a - 1) * |y| ^ (a - 1) := by
  set C : ℝ := a * (1 / 2 : ℝ) ^ (a - 1) * |y| ^ (a - 1); simp only [deltaLine_def]
  refine (rectSupNorm_le (mul_nonneg (by linarith) (by positivity))
    fun x hx x' hx' ↦ abs_sub_le_of_deriv_Icc hx hx' (by positivity : 0 ≤ C)
      (F := fun t ↦ lineKernel a (t - y))
      (F' := fun t ↦ if 0 < t - y then -a * (t - y) ^ (a - 1) else a * (-(t - y)) ^ (a - 1))
      fun v hv ↦ ?_).trans_eq (by dsimp [C]; ring)
  have hvR := abs_le.mpr (uIcc_subset_Icc hx hx' hv)
  have hne : v - y ≠ 0 := abs_pos.mp (abs_sub_ge_half_of_far hR hy hvR).2
  have hd := (hasDerivAt_lineKernel (a := a) hne).comp v ((hasDerivAt_id v).sub_const y)
  rw [mul_one] at hd
  have hm : a * |v - y| ^ (a - 1) ≤ C := (mul_le_mul_of_nonneg_left
    (rpow_abs_sub_le_of_far hR hy hvR (by linarith)) ha0.le).trans_eq (by dsimp [C]; ring)
  refine ⟨hd, ?_⟩; rw [Real.norm_eq_abs]; split_ifs with hp
  · rwa [abs_mul, abs_neg, abs_of_pos ha0, abs_of_nonneg (Real.rpow_nonneg hp.le _),
      ← abs_of_pos hp]
  · have hneg : v - y < 0 := lt_of_le_of_ne (not_lt.mp hp) hne
    rwa [abs_mul, abs_of_pos ha0, abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
      ← abs_of_neg hneg]

/-- Derivative of $y \mapsto \delta(x, x'; y)$ away from collisions $x \ne y$ and $x' \ne y$. -/
theorem hasDerivAt_deltaLine_snd {a x x' y : ℝ} (hx : x ≠ y) (hx' : x' ≠ y) :
    HasDerivAt (fun z : ℝ ↦ deltaLine a x x' z)
      (deriv (lineKernel a) (x' - y) - deriv (lineKernel a) (x - y)) y := by
  have hd : ∀ u, u ≠ y → HasDerivAt (fun z ↦ lineKernel a (u - z))
      (deriv (lineKernel a) (u - y) * (-1)) y := fun u hu ↦ by
    have h := (hasDerivAt_lineKernel (a := a) (sub_ne_zero.mpr hu)).comp y
      ((hasDerivAt_id y).const_sub u)
    rwa [← (hasDerivAt_lineKernel (a := a) (sub_ne_zero.mpr hu)).deriv] at h
  exact (((hd x hx).sub (hd x' hx')).congr_deriv (by ring)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ deltaLine_def _ _ _ _)

/-- Far-field uniform bound on $\partial_y \delta(\cdot, \cdot; y)$. -/
theorem rectSupNorm_deriv_deltaLine_le_of_far {a R y : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hR : 0 ≤ R) (hy : 2 * R + 1 ≤ |y|) :
    rectSupNorm R (fun x x' ↦ deriv (fun z ↦ deltaLine a x x' z) y) ≤
      2 * R * a * (1 - a) * (1 / 2 : ℝ) ^ (a - 2) * |y| ^ (a - 2) := by
  have h1a : 0 ≤ 1 - a := by linarith
  set C : ℝ := a * (1 - a) * (1 / 2 : ℝ) ^ (a - 2) * |y| ^ (a - 2)
  have hne : ∀ u ∈ Icc (-R) R, u ≠ y := fun u hu h ↦ by have := abs_le.mpr hu; subst h; linarith
  rw [(by
    simp only [rectSupNorm_def]; refine congrArg sSup (Set.image_congr fun p hp ↦ ?_)
    rw [(hasDerivAt_deltaLine_snd (a := a) (hne _ hp.1) (hne _ hp.2)).deriv, abs_sub_comm] :
      rectSupNorm R (fun x x' ↦ deriv (fun z ↦ deltaLine a x x' z) y) = rectSupNorm R
        (fun x x' ↦ deriv (lineKernel a) (x - y) - deriv (lineKernel a) (x' - y)))]
  refine (rectSupNorm_le (mul_nonneg (by linarith) (by positivity))
    fun x hx x' hx' ↦ abs_sub_le_of_deriv_Icc hx hx' (by positivity : 0 ≤ C)
      (F := fun t ↦ deriv (lineKernel a) (t - y))
      (F' := fun t ↦ a * (1 - a) * |t - y| ^ (a - 2)) fun v hv ↦ ?_).trans_eq
    (by dsimp [C]; ring)
  have hvR := abs_le.mpr (uIcc_subset_Icc hx hx' hv)
  have hd := (deriv2_lineKernel_eq (a := a)
    (abs_pos.mp (abs_sub_ge_half_of_far hR hy hvR).2)).comp v ((hasDerivAt_id v).sub_const y)
  simp only [Function.comp_def, id_eq, mul_one] at hd; rw [Real.norm_of_nonneg (by positivity)]
  exact ⟨hd, (mul_le_mul_of_nonneg_left (rpow_abs_sub_le_of_far hR hy hvR (by linarith))
    (by positivity)).trans_eq (by dsimp [C]; ring)⟩

private lemma log_two_add_abs_nonneg (j : ℤ) : 0 ≤ Real.log (2 + |(j : ℝ)|) :=
  Real.log_nonneg (by linarith [abs_nonneg (j : ℝ)])

private lemma log_add_two_mul_le_rpow {k p x : ℝ} (hk : 0 ≤ k) (hp : 0 < p) (hx : 1 ≤ x) :
    Real.log (2 + k * x) ≤ ((2 + k) ^ p / p) * x ^ p := by
  have hpos : 0 < 2 + k * x := by positivity
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos p); rw [Real.log_rpow hpos] at h
  have h2 := Real.rpow_le_rpow hpos.le (by nlinarith : 2 + k * x ≤ (2 + k) * x) hp.le
  rw [Real.mul_rpow (by linarith) (by linarith)] at h2
  exact ((le_div_iff₀ hp).mpr (by linarith)).trans
    ((div_le_div_of_nonneg_right h2 hp.le).trans_eq (by ring))

private lemma log_envelope_le_max {B b x : ℝ} (hx : 0 ≤ x) :
    B + b * Real.log (2 + x) ≤ max B 0 + max b 0 * Real.log (2 + 2 * x) :=
  add_le_add (le_max_left B 0) ((mul_le_mul_of_nonneg_right (le_max_left b 0)
    (Real.log_nonneg (by linarith))).trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by linarith) (by linarith)) (le_max_right b 0)))

private lemma tendsto_aff_log_mul_rpow_neg_atTop (c d : ℝ) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ ↦ (c + d * Real.log (2 + 2 * x)) * x ^ (-p)) atTop (𝓝 0) := by
  set C : ℝ := |d| * (4 ^ (p / 2) / (p / 2))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_zero_of_nonneg_le
    (fun _ ↦ norm_nonneg _) (by
      simpa only [mul_zero, add_zero] using ((tendsto_rpow_neg_atTop hp).const_mul |c|).add
        ((tendsto_rpow_neg_atTop (half_pos hp)).const_mul C)) ?_)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hlog := log_add_two_mul_le_rpow zero_le_two (half_pos hp) hx
  rw [show (2 + 2 : ℝ) = 4 by norm_num] at hlog
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  have h1 : |c + d * Real.log (2 + 2 * x)| ≤ |c| + C * x ^ (p / 2) := (abs_add_le _ _).trans
    (add_le_add le_rfl (by
      rw [abs_mul, abs_of_nonneg (Real.log_nonneg (by linarith)), mul_assoc]; gcongr))
  refine (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by linarith) _)).trans_eq ?_
  rw [add_mul, mul_assoc C, ← Real.rpow_add (by linarith), show p / 2 + -p = -(p / 2) by ring]

private lemma tendsto_abs_int_cofinite_atTop : Tendsto (fun j : ℤ ↦ |(j : ℝ)|) cofinite atTop := by
  refine tendsto_atTop.mpr fun M ↦ ?_; obtain ⟨N, hN⟩ := exists_nat_ge M
  refine Filter.eventually_cofinite.mpr
    ((Finset.finite_toSet (Finset.Icc (-(N : ℤ)) N)).subset fun j hj ↦ ?_)
  rw [Finset.mem_coe, Finset.mem_Icc, ← abs_le]; by_contra hnot
  exact hj (hN.trans (by rw [← Int.cast_abs]; exact_mod_cast le_of_not_ge hnot))

private lemma prop_of_sup_natAbs_lt {P : ℤ → Prop} (hfin : {j : ℤ | ¬P j}.Finite)
    {j : ℤ} (hj : ((hfin.toFinset.sup Int.natAbs : ℕ) : ℤ) < |j|) : P j := by
  by_contra hnot; have hle := Int.ofNat_le.mpr (Finset.le_sup (f := Int.natAbs)
    (hfin.mem_toFinset.mpr hnot)); rw [← Int.abs_eq_natAbs] at hle; exact hj.not_ge hle

private lemma eventually_log_envelope_le_quarter {B b : ℝ} :
    ∀ᶠ j : ℤ in cofinite, B + b * Real.log (2 + |(j : ℝ)|) ≤ |(j : ℝ)| / 4 := by
  filter_upwards [((tendsto_aff_log_mul_rpow_neg_atTop (max B 0) (max b 0) one_pos).comp
      tendsto_abs_int_cofinite_atTop).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    tendsto_abs_int_cofinite_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with j hj_lt hj_ge
  have hj_pos : 0 < |(j : ℝ)| := by linarith
  dsimp [Function.comp_def] at hj_lt
  rw [Real.rpow_neg hj_pos.le, Real.rpow_one, ← div_eq_mul_inv, div_lt_iff₀ hj_pos] at hj_lt
  linarith [log_envelope_le_max (B := B) (b := b) hj_pos.le]

/-- Far-field logarithmic envelope bound for $\|D_j\|_R$. -/
theorem rectSupNorm_corrLine_le_log_envelope {a R U B b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hR : 0 ≤ R) (hU : U ∈ Icc 0 1) (hB : 0 ≤ B) (hb : 0 ≤ b) {q : ℤ → ℝ}
    (hq : ∀ j : ℤ, |q j| ≤ B + b * Real.log (2 + |(j : ℝ)|)) :
    ∃ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℤ, (M : ℤ) < |j| →
      rectSupNorm R (corrLine a ((j : ℝ) + U) (q j)) ≤
        C * Real.log (2 + |(j : ℝ)|) * |(j : ℝ)| ^ (a - 2) := by
  have hev := Filter.eventually_cofinite.mp
    ((tendsto_abs_int_cofinite_atTop.eventually (eventually_ge_atTop (16 * (R + 2)))).and
      ((eventually_log_envelope_le_quarter (B := B) (b := b)).mono fun j h ↦ (hq j).trans h))
  set M : ℕ := hev.toFinset.sup Int.natAbs
  set C : ℝ := 2 * R * a * (1 - a) * (2 : ℝ) ^ (2 - a) * (B / Real.log 2 + b)
  have h1a : 0 ≤ 1 - a := by linarith
  refine ⟨M, C, by dsimp [C]; positivity, fun j hj ↦ ?_⟩
  obtain ⟨hj_far, hq_q⟩ := prop_of_sup_natAbs_lt hev hj
  have hpow : (|(j : ℝ)| / 2) ^ (a - 2) = (2 : ℝ) ^ (2 - a) * |(j : ℝ)| ^ (a - 2) := by
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by norm_num), Real.inv_rpow zero_le_two,
      ← Real.rpow_neg zero_le_two, show -(a - 2) = 2 - a by ring, mul_comm]
  have hB_le : B ≤ (B / Real.log 2) * Real.log (2 + |(j : ℝ)|) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos one_lt_two)]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log zero_lt_two (by linarith)) hB
  have hq_log : |q j| ≤ (B / Real.log 2 + b) * Real.log (2 + |(j : ℝ)|) := by linarith [hq j]
  exact ((rectSupNorm_corrLine_le_of_far ha0 ha1 hR hj_far hU hq_q).trans_eq (by rw [hpow])).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_log (by positivity))
      (by positivity)).trans_eq (by dsimp [C]; ring))

/-- Summability of $\|D_j\|_R$ under a logarithmic displacement envelope. -/
theorem summable_rectSupNorm_corrLine_of_log_envelope {a R U B b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hR : 0 ≤ R) (hU : U ∈ Icc 0 1) (hB : 0 ≤ B) (hb : 0 ≤ b) {q : ℤ → ℝ}
    (hq : ∀ j : ℤ, |q j| ≤ B + b * Real.log (2 + |(j : ℝ)|)) :
    Summable fun j : ℤ ↦ rectSupNorm R (corrLine a ((j : ℝ) + U) (q j)) := by
  obtain ⟨M, C, hC, hbd⟩ := rectSupNorm_corrLine_le_log_envelope ha0 ha1 hR hU hB hb hq
  have hε : 0 < (1 - a) / 2 := half_pos (sub_pos.mpr ha1)
  set K : ℝ := 3 ^ ((1 - a) / 2) / ((1 - a) / 2)
  refine ((summable_int_tail_rpow_neg (by linarith : 1 < 2 - a - (1 - a) / 2) M).mul_left
    (C * K)).of_norm_bounded_eventually ((tendsto_abs_int_cofinite_atTop.eventually
      (eventually_ge_atTop ((M : ℝ) + 1))).mono fun j hj ↦ ?_)
  have hjM : (M : ℤ) < |j| := by rw [← Int.cast_lt (R := ℝ), Int.cast_abs]; push_cast; linarith
  have hlog : Real.log (2 + |(j : ℝ)|) ≤ K * |(j : ℝ)| ^ ((1 - a) / 2) := by
    simpa only [one_mul, show (2 : ℝ) + 1 = 3 by norm_num] using
      log_add_two_mul_le_rpow zero_le_one hε (by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)])
  rw [Real.norm_of_nonneg (rectSupNorm_nonneg _ _), ite_eq_left_iff.mpr fun h ↦ absurd hjM h]
  refine (hbd j hjM).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hC)
    (by positivity)).trans_eq ?_)
  rw [mul_assoc C, mul_assoc K, ← Real.rpow_add (by linarith), ← mul_assoc C K]; congr 2; ring

/-- Uniform convergence of the symmetric label sum to `fullLinePotential`. -/
theorem tendsto_rectSupNorm_symmetric_label_sum_of_log_envelope {a R U B b : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hR : 0 ≤ R) (hU : U ∈ Icc 0 1) (hB : 0 ≤ B) (hb : 0 ≤ b) {q : ℤ → ℝ}
    (hq : ∀ j : ℤ, |q j| ≤ B + b * Real.log (2 + |(j : ℝ)|)) :
    Tendsto (fun m : ℕ ↦ rectSupNorm R (fun x x' ↦
      (∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), deltaLine a x x' ((j : ℝ) + U + q j)) -
        fullLinePotential a U q x x')) atTop (𝓝 0) :=
  tendsto_rectSupNorm_symmetric_label_sum_of_summable ha0 ha1 U q
    (summable_rectSupNorm_corrLine_of_log_envelope ha0 ha1 hR hU hB hb hq)

/-! ### 2. Borel–Cantelli logarithmic envelope -/

/-- Borel–Cantelli logarithmic displacement envelope. -/
theorem ae_log_envelope_of_exp_tail {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {c b : ℝ} (hc : 0 < c) (hb : 1 / c < b) {q : ℤ → Ω → ℝ}
    (hq_tail : ∀ j : ℤ, ∀ t ≥ 0, ℙ.real {ω | t < |q j ω|} ≤ 2 * Real.exp (-c * t)) :
    ∀ᵐ ω ∂ℙ, ∃ B : ℝ, 0 ≤ B ∧ ∀ j : ℤ, |q j ω| ≤ B + b * Real.log (2 + |(j : ℝ)|) := by
  have hb_pos : 0 < b := lt_trans (one_div_pos.mpr hc) hb
  have hcb : 1 < c * b := by rw [one_div, inv_lt_iff_one_lt_mul₀ hc] at hb; linarith
  let E : ℤ → Set Ω := fun j ↦ {ω | b * Real.log (2 + |(j : ℝ)|) < |q j ω|}
  have hE_le : ∀ j : ℤ, ℙ.real (E j) ≤ 2 * (2 + |(j : ℝ)|) ^ (-(c * b)) := fun j ↦
    (hq_tail j _ (mul_nonneg hb_pos.le (log_two_add_abs_nonneg j))).trans_eq (by
      rw [show -c * (b * Real.log (2 + |(j : ℝ)|)) = Real.log (2 + |(j : ℝ)|) * -(c * b) by ring,
        ← Real.rpow_def_of_pos (by linarith [abs_nonneg (j : ℝ)])])
  have hsum_maj : Summable fun j : ℤ ↦ 2 * (2 + |(j : ℝ)|) ^ (-(c * b)) := by
    refine ((summable_int_tail_rpow_neg hcb 0).mul_left 2).of_norm_bounded_eventually
      ((tendsto_abs_int_cofinite_atTop.eventually (eventually_ge_atTop (1 : ℝ))).mono
        fun j hj ↦ ?_)
    have hj0 : ((0 : ℕ) : ℤ) < |j| := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
    rw [Real.norm_of_nonneg (by positivity), ite_eq_left_iff.mpr fun h ↦ absurd hj0 h]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)) zero_le_two
  have e : ℕ ≃ ℤ := Equiv.intEquivNat.symm
  have hsum_e : Summable fun n : ℕ ↦ ℙ.real (E (e n)) := (e.summable_iff (f := fun j ↦
    ℙ.real (E j))).mpr (hsum_maj.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hE_le)
  have hae_not : ∀ᵐ ω ∂ℙ, ω ∉ limsup (fun n : ℕ ↦ E (e n)) atTop := by
    rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using
      ProbabilityTheory.measure_limsup_eq_zero_of_summable_measureReal hsum_e
  filter_upwards [hae_not] with ω hω
  simp only [Filter.limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter, Set.iSup_eq_iUnion,
    Set.mem_iInter, Set.mem_iUnion, exists_prop, not_forall, not_exists, not_and] at hω
  obtain ⟨N, hN⟩ := hω; let bad : Finset ℤ := (Finset.range N).image e
  refine ⟨∑ j ∈ bad, |q j ω|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun j ↦ ?_⟩
  by_cases hlt : e.symm j < N
  · linarith [Finset.single_le_sum (f := fun i ↦ |q i ω|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_image.mpr ⟨e.symm j, Finset.mem_range.mpr hlt, e.apply_symm_apply j⟩),
      mul_nonneg hb_pos.le (log_two_add_abs_nonneg j)]
  · linarith [(show |q j ω| ≤ b * Real.log (2 + |(j : ℝ)|) from
        not_lt.mp ((e.apply_symm_apply j) ▸ hN (e.symm j) (not_lt.mp hlt))),
      Finset.sum_nonneg (s := bad) fun i _ ↦ abs_nonneg (q i ω)]

/-- Specialization of `ae_log_envelope_of_exp_tail` to slope $b = 2 \sigma / \kappa$. -/
theorem ae_log_envelope_of_sigma_exp_tail {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {σ : ℝ} (hσ : 0 < σ) {q : ℤ → Ω → ℝ}
    (hq_tail : ∀ j : ℤ, ∀ t ≥ 0,
      ℙ.real {ω | t < |q j ω|} ≤ 2 * Real.exp (-expTailRate * t / σ)) :
    ∀ᵐ ω ∂ℙ, ∃ B : ℝ, 0 ≤ B ∧ ∀ j : ℤ,
      |q j ω| ≤ B + (2 * σ / expTailRate) * Real.log (2 + |(j : ℝ)|) := by
  have hκ := expTailRate_pos; have hpos := div_pos hσ hκ
  refine ae_log_envelope_of_exp_tail (div_pos hκ hσ) (by
    rw [one_div_div, show 2 * σ / expTailRate = 2 * (σ / expTailRate) by ring]; linarith)
    fun j t ht ↦ (show -(expTailRate / σ) * t = -expTailRate * t / σ by ring) ▸ hq_tail j t ht

/-- Under a logarithmic envelope, $(j + U + q_j) / j \to 1$ as $|j| \to \infty$. -/
theorem tendsto_div_id_of_log_envelope {U B b : ℝ} {q : ℤ → ℝ}
    (hq : ∀ j : ℤ, |q j| ≤ B + b * Real.log (2 + |(j : ℝ)|)) :
    Tendsto (fun j : ℤ ↦ ((j : ℝ) + U + q j) / (j : ℝ)) cofinite (𝓝 1) := by
  refine tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_zero_of_nonneg_le (fun _ ↦ norm_nonneg _)
      ((tendsto_aff_log_mul_rpow_neg_atTop (|U| + max B 0) (max b 0) one_pos).comp
        tendsto_abs_int_cofinite_atTop) ?_))
  filter_upwards [tendsto_abs_int_cofinite_atTop.eventually (eventually_ge_atTop (1 : ℝ))]
    with j hj
  have hj_pos : 0 < |(j : ℝ)| := by linarith
  rw [show ((j : ℝ) + U + q j) / (j : ℝ) - 1 = (U + q j) / (j : ℝ) by
      have : (j : ℝ) ≠ 0 := abs_ne_zero.mp hj_pos.ne'; field_simp; ring,
    Function.comp_apply, Real.norm_eq_abs, abs_div, Real.rpow_neg hj_pos.le,
    Real.rpow_one, ← div_eq_mul_inv]
  refine div_le_div_of_nonneg_right ?_ hj_pos.le
  linarith [(abs_add_le U (q j)).trans (add_le_add le_rfl (hq j)),
    log_envelope_le_max (B := B) (b := b) hj_pos.le]

/-- Under a logarithmic envelope, $|j + U + q_j| \to \infty$ as $|j| \to \infty$. -/
theorem tendsto_abs_atTop_of_log_envelope {U B b : ℝ} {q : ℤ → ℝ}
    (hq : ∀ j : ℤ, |q j| ≤ B + b * Real.log (2 + |(j : ℝ)|)) :
    Tendsto (fun j : ℤ ↦ |(j : ℝ) + U + q j|) cofinite atTop := by
  have hdiv : ∀ᶠ j : ℤ in cofinite, (1 / 2 : ℝ) * |(j : ℝ)| ≤ |(j : ℝ) + U + q j| := by
    filter_upwards [(tendsto_div_id_of_log_envelope (U := U) hq).eventually
      (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      tendsto_abs_int_cofinite_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with j hj h1
    have habs : 1 / 2 ≤ |((j : ℝ) + U + q j) / (j : ℝ)| := hj.le.trans (le_abs_self _)
    rwa [abs_div, le_div_iff₀ (by linarith : 0 < |(j : ℝ)|)] at habs
  exact tendsto_atTop.mpr fun M ↦ (hdiv.and (tendsto_abs_int_cofinite_atTop.eventually
    (eventually_ge_atTop (2 * max M 0)))).mono fun j ⟨hj1, hj2⟩ ↦ by linarith [le_max_left M 0]

/-- Almost-sure asymptotic ratio $(j + U(\omega) + q_j(\omega)) / j \to 1$ under exponential
tails. -/
theorem ae_tendsto_div_id_of_exp_tail {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {c : ℝ} (hc : 0 < c) {U : Ω → ℝ} {q : ℤ → Ω → ℝ}
    (hq_tail : ∀ j : ℤ, ∀ t ≥ 0, ℙ.real {ω | t < |q j ω|} ≤ 2 * Real.exp (-c * t)) :
    ∀ᵐ ω ∂ℙ, Tendsto (fun j : ℤ ↦ ((j : ℝ) + U ω + q j ω) / (j : ℝ)) cofinite (𝓝 1) := by
  filter_upwards [ae_log_envelope_of_exp_tail hc
    (by rw [div_lt_div_iff_of_pos_right hc]; norm_num : 1 / c < 2 / c) hq_tail] with ω ⟨_, _, hω⟩
  exact tendsto_div_id_of_log_envelope hω

/-! ### 3. Cutoff labels, `CountingMeasure ℝ` equivalence, and all real cutoff radii -/

/-- Finite set of labels $j \in \mathbb{Z}$ with $y_j \in B$. -/
noncomputable def labelCutoffFinset (y : ℤ → ℝ) (B : Set ℝ) : Finset ℤ :=
  @dite _ ({j : ℤ | y j ∈ B}.Finite) (Classical.propDecidable _) (fun h ↦ h.toFinset) (fun _ ↦ ∅)

theorem labelCutoffFinset_def (y : ℤ → ℝ) (B : Set ℝ) :
    labelCutoffFinset y B = @dite _ ({j : ℤ | y j ∈ B}.Finite) (Classical.propDecidable _)
      (fun h ↦ h.toFinset) (fun _ ↦ ∅) := by rfl

theorem mem_labelCutoffFinset {y : ℤ → ℝ} {B : Set ℝ} (hfin : {j : ℤ | y j ∈ B}.Finite)
    {j : ℤ} : j ∈ labelCutoffFinset y B ↔ y j ∈ B := by
  rw [labelCutoffFinset_def]; split_ifs; exact hfin.mem_toFinset

theorem labelCutoffFinset_eq_of_forall {y : ℤ → ℝ} {B : Set ℝ} {s : Finset ℤ}
    (hs : ∀ j : ℤ, j ∈ s ↔ y j ∈ B) : labelCutoffFinset y B = s := by
  have hfin : {j : ℤ | y j ∈ B}.Finite := (s.finite_toSet).subset fun j hj ↦ (hs j).mpr hj
  ext j; rw [mem_labelCutoffFinset hfin, hs j]

theorem finite_labelSet_of_tendsto_abs {y : ℤ → ℝ}
    (hy : Tendsto (fun j : ℤ ↦ |y j|) cofinite atTop) {B : Set ℝ}
    (hB : Bornology.IsBounded B) : {j : ℤ | y j ∈ B}.Finite := by
  obtain ⟨R, hR⟩ := hB.subset_ball (0 : ℝ)
  refine (Filter.eventually_cofinite.mp (tendsto_atTop.mp hy R)).subset fun j hj ↦ ?_
  exact not_le.mpr (by simpa [Metric.mem_ball, dist_zero_right] using hR hj)

theorem finite_labelSet_of_isBounded_of_log_envelope {U B₀ b : ℝ} {q : ℤ → ℝ}
    (hq : ∀ j : ℤ, |q j| ≤ B₀ + b * Real.log (2 + |(j : ℝ)|)) {B : Set ℝ}
    (hB : Bornology.IsBounded B) : {j : ℤ | (j : ℝ) + U + q j ∈ B}.Finite :=
  finite_labelSet_of_tendsto_abs (tendsto_abs_atTop_of_log_envelope (U := U) hq) hB

/-- Counting measure $\xi = \sum_{j \in \mathbb{Z}} \delta_{y_j}$ in `CountingMeasure ℝ`. -/
noncomputable def matchingMeasure (y : ℤ → ℝ) : CountingMeasure ℝ :=
  CountingMeasure.ofMeasure (Measure.sum fun j : ℤ ↦ Measure.dirac (y j))

theorem matchingMeasure_def (y : ℤ → ℝ) :
    matchingMeasure y =
      CountingMeasure.ofMeasure (Measure.sum fun j : ℤ ↦ Measure.dirac (y j)) := by rfl

theorem isIntegerValued_sum_dirac (y : ℤ → ℝ) :
    (Measure.sum fun j : ℤ ↦ Measure.dirac (y j)).IsIntegerValued :=
  Measure.IsIntegerValued.sum fun j ↦ Measure.isIntegerValued_dirac (y j)

theorem isLocallyFiniteMeasure_sum_dirac_of_tendsto_abs {y : ℤ → ℝ}
    (hy : Tendsto (fun j : ℤ ↦ |y j|) cofinite atTop) :
    IsLocallyFiniteMeasure (Measure.sum fun j : ℤ ↦ Measure.dirac (y j)) := by
  refine ⟨fun x ↦ ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩⟩
  have hfin := finite_labelSet_of_tendsto_abs hy (Metric.isBounded_Ioo (x - 1) (x + 1))
  rw [Measure.sum_apply _ measurableSet_Ioo, (tsum_eq_sum fun j hj ↦ by
    rw [Measure.dirac_apply' _ measurableSet_Ioo, Set.indicator_of_notMem
      (s := Ioo (x - 1) (x + 1)) fun hm ↦ hj (hfin.mem_toFinset.mpr hm)])]
  exact ENNReal.sum_lt_top.mpr fun j _ ↦ (measure_mono (subset_univ _)).trans_lt (by simp)

theorem matchingMeasure_toMeasure {y : ℤ → ℝ}
    (hy : Tendsto (fun j : ℤ ↦ |y j|) cofinite atTop) :
    (matchingMeasure y : Measure ℝ) = Measure.sum fun j : ℤ ↦ Measure.dirac (y j) := by
  have := isLocallyFiniteMeasure_sum_dirac_of_tendsto_abs hy
  exact CountingMeasure.toMeasure_ofMeasure_of_isIntegerValued (isIntegerValued_sum_dirac y)

theorem matchingMeasure_singleton_le_one {y : ℤ → ℝ}
    (hy : Tendsto (fun j : ℤ ↦ |y j|) cofinite atTop) (hy_mono : StrictMono y) (r : ℝ) :
    (matchingMeasure y : Measure ℝ) {r} ≤ 1 := by
  rw [matchingMeasure_toMeasure hy, Measure.sum_apply _ (measurableSet_singleton r)]
  by_cases hr : ∃ j₀ : ℤ, y j₀ = r
  · obtain ⟨j₀, rfl⟩ := hr
    rw [(tsum_eq_single j₀ fun j hj ↦ by
      rw [Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_notMem (mt hy_mono.injective.eq_iff.mp hj)])]
    rw [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem rfl]; rfl
  · have hz (i : ℤ) : (Measure.dirac (y i)) {r} = 0 := by
      rw [Measure.dirac_apply' _ (measurableSet_singleton r),
        Set.indicator_of_notMem fun h ↦ hr ⟨i, h⟩]
    simp [hz]

/-- Integrating against `matchingMeasure y` on a bounded measurable set equals a finite label
sum. -/
theorem setIntegral_matchingMeasure_eq_sum {y : ℤ → ℝ}
    (hy : Tendsto (fun j : ℤ ↦ |y j|) cofinite atTop) {B : Set ℝ}
    (hB_meas : MeasurableSet B) (hB_bdd : Bornology.IsBounded B) (f : ℝ → ℝ) :
    ∫ r in B, f r ∂(matchingMeasure y : Measure ℝ) = ∑ j ∈ labelCutoffFinset y B, f (y j) := by
  classical
  have hfin := finite_labelSet_of_tendsto_abs hy hB_bdd
  have hmem : ∀ j : ℤ, j ∉ labelCutoffFinset y B → y j ∉ B :=
    fun j hj h ↦ hj ((mem_labelCutoffFinset hfin).mpr h)
  rw [matchingMeasure_toMeasure hy, Measure.restrict_sum _ hB_meas,
    integral_sum_measure (integrable_sum_measure
      (fun j ↦ (integrable_dirac eNorm_lt_top).restrict)
      (summable_of_ne_finset_zero (s := labelCutoffFinset y B) fun j hj ↦ by simp [hmem j hj])),
    (tsum_eq_sum (s := labelCutoffFinset y B) fun j hj ↦ by simp [hmem j hj])]
  exact Finset.sum_congr rfl fun j hj ↦ (setIntegral_dirac f (y j) B).trans
    (ite_eq_left_iff.mpr fun h ↦ absurd ((mem_labelCutoffFinset hfin).mp hj) h)

/-- Integrating against `(matchingMeasure y).restrict (Ioo b₀ c₀)ᶜ` subtracts the open-interval
labels. -/
theorem setIntegral_matchingMeasure_restrict_compl_eq_sum {y : ℤ → ℝ}
    (hy : Tendsto (fun j : ℤ ↦ |y j|) cofinite atTop) {B : Set ℝ}
    (hB_meas : MeasurableSet B) (hB_bdd : Bornology.IsBounded B) (b₀ c₀ : ℝ) (f : ℝ → ℝ) :
    ∫ r in B, f r ∂(((matchingMeasure y).restrict (Ioo b₀ c₀)ᶜ : CountingMeasure ℝ) :
        Measure ℝ) =
      ∑ j ∈ labelCutoffFinset y B \ labelCutoffFinset y (Ioo b₀ c₀), f (y j) := by
  have hB' : MeasurableSet (B ∩ (Ioo b₀ c₀)ᶜ) := hB_meas.inter measurableSet_Ioo.compl
  have hB'_bdd : Bornology.IsBounded (B ∩ (Ioo b₀ c₀)ᶜ) := hB_bdd.subset inter_subset_left
  rw [CountingMeasure.toMeasure_restrict, Measure.restrict_restrict hB_meas,
    setIntegral_matchingMeasure_eq_sum hy hB' hB'_bdd f]; congr 1; ext j
  simp only [Finset.mem_sdiff, mem_labelCutoffFinset (finite_labelSet_of_tendsto_abs hy hB'_bdd),
    mem_labelCutoffFinset (finite_labelSet_of_tendsto_abs hy hB_bdd),
    mem_labelCutoffFinset (finite_labelSet_of_tendsto_abs hy (Metric.isBounded_Ioo b₀ c₀)),
    mem_inter_iff, mem_compl_iff]

private lemma card_int_abs_between_le {A B : ℝ} (hAB : A ≤ B) :
    ∃ s : Finset ℤ, (∀ j : ℤ, j ∈ s ↔ A ≤ |(j : ℝ)| ∧ |(j : ℝ)| ≤ B) ∧
      (s.card : ℝ) ≤ 2 * (B - A) + 2 := by
  set K := Finset.Icc ⌈A⌉ ⌊B⌋; set S := K ∪ K.image Neg.neg
  refine ⟨S.filter fun j ↦ A ≤ |(j : ℝ)| ∧ |(j : ℝ)| ≤ B, fun j ↦ ?_, ?_⟩
  · rw [Finset.mem_filter, and_iff_right_iff_imp]; rintro ⟨h1, h2⟩
    have hnat : ((j.natAbs : ℤ) : ℝ) = |(j : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs]
    have hk : (j.natAbs : ℤ) ∈ K :=
      Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (hnat ▸ h1), Int.le_floor.mpr (hnat ▸ h2)⟩
    rcases Int.natAbs_eq j with h | h
    · exact Finset.mem_union_left _ (h.symm ▸ hk)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hk, h.symm⟩)
  · have hK : (K.card : ℝ) ≤ B - A + 1 := by
      rw [Int.card_Icc]; have := Int.floor_le B; have := Int.le_ceil A
      rcases le_or_gt 0 (⌊B⌋ + 1 - ⌈A⌉) with h | h
      · rw [← Int.cast_natCast, Int.toNat_of_nonneg h]; push_cast; linarith
      · rw [Int.toNat_of_nonpos h.le, Nat.cast_zero]; linarith
    have hS : S.card ≤ 2 * K.card := (Finset.card_union_le K (K.image Neg.neg)).trans
      (by linarith [Finset.card_image_le (f := Neg.neg) (s := K)])
    have hF := Nat.cast_le (α := ℝ).mpr ((Finset.card_filter_le S fun j ↦
      A ≤ |(j : ℝ)| ∧ |(j : ℝ)| ≤ B).trans hS); push_cast at hF; linarith

private lemma rectSupNorm_lt_of_dist_lt {R ε : ℝ} {f : ℝ → ℝ → ℝ}
    (h : dist (rectSupNorm R f) 0 < ε) : rectSupNorm R f < ε := by
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (rectSupNorm_nonneg R _)] at h

private lemma rectSupNorm_sum_sdiff_le {a R C : ℝ} (ha0 : 0 < a) (hC : 0 ≤ C) {y : ℤ → ℝ}
    {S₁ S₂ : Finset ℤ} (hb : ∀ j ∈ (S₁ \ S₂) ∪ (S₂ \ S₁),
      rectSupNorm R (fun x x' ↦ deltaLine a x x' (y j)) ≤ C) :
    rectSupNorm R (fun x x' ↦ (∑ j ∈ S₁, deltaLine a x x' (y j)) -
        (∑ j ∈ S₂, deltaLine a x x' (y j))) ≤ ((S₁ \ S₂).card + (S₂ \ S₁).card : ℝ) * C := by
  refine rectSupNorm_le (by positivity) fun x hx x' hx' ↦ ?_
  have hpart : ∀ T : Finset ℤ, (∀ j ∈ T, j ∈ (S₁ \ S₂) ∪ (S₂ \ S₁)) →
      |∑ j ∈ T, deltaLine a x x' (y j)| ≤ (T.card : ℝ) * C := fun T hT ↦
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j hj ↦
      (abs_le_rectSupNorm (continuous_deltaLine ha0 _).continuousOn hx hx').trans
        (hb j (hT j hj))).trans_eq (by simp))
  rw [← Finset.sum_sdiff_sub_sum_sdiff, add_mul]
  exact (abs_sub _ _).trans (add_le_add (hpart _ fun _ h ↦ Finset.mem_union_left _ h)
    (hpart _ fun _ h ↦ Finset.mem_union_right _ h))

private lemma continuousOn_finsetSum_deltaLine {a R : ℝ} (ha0 : 0 < a) (y : ℤ → ℝ)
    (S : Finset ℤ) : ContinuousOn (fun p : ℝ × ℝ ↦ ∑ j ∈ S, deltaLine a p.1 p.2 (y j))
      (Icc (-R) R ×ˢ Icc (-R) R) :=
  (continuous_finsetSum S fun _ _ ↦ continuous_deltaLine ha0 _).continuousOn

private lemma rectSupNorm_sub_full_lt_of_split {a R U ε : ℝ} (ha0 : 0 < a) {q : ℤ → ℝ}
    (hq_sum : Summable fun j : ℤ ↦ rectSupNorm R (corrLine a ((j : ℝ) + U) (q j)))
    {y : ℤ → ℝ} {S₁ S₂ : Finset ℤ}
    (hdiff : rectSupNorm R (fun x x' ↦ (∑ j ∈ S₁, deltaLine a x x' (y j)) -
      (∑ j ∈ S₂, deltaLine a x x' (y j))) < ε / 2)
    (hsym : rectSupNorm R (fun x x' ↦ (∑ j ∈ S₂, deltaLine a x x' (y j)) -
      fullLinePotential a U q x x') < ε / 2) :
    rectSupNorm R (fun x x' ↦ (∑ j ∈ S₁, deltaLine a x x' (y j)) -
      fullLinePotential a U q x x') < ε := by
  have hadd := rectSupNorm_add_le (R := R)
    (f := fun x x' ↦ (∑ j ∈ S₁, deltaLine a x x' (y j)) - (∑ j ∈ S₂, deltaLine a x x' (y j)))
    (g := fun x x' ↦ (∑ j ∈ S₂, deltaLine a x x' (y j)) - fullLinePotential a U q x x')
    ((continuousOn_finsetSum_deltaLine ha0 y S₁).sub (continuousOn_finsetSum_deltaLine ha0 y S₂))
    ((continuousOn_finsetSum_deltaLine ha0 y S₂).sub
      (continuousOn_fullLinePotential_of_summable ha0 U q hq_sum))
  simp_rw [sub_add_sub_cancel] at hadd; exact hadd.trans_lt (by linarith)

private lemma abs_cutoff_sub_full_le_rectSupNorm {a R U : ℝ} (ha0 : 0 < a) {q : ℤ → ℝ}
    (hq_sum : Summable fun j : ℤ ↦ rectSupNorm R (corrLine a ((j : ℝ) + U) (q j)))
    (S : Finset ℤ) {x x' : ℝ} (hx : x ∈ Icc (-R) R) (hx' : x' ∈ Icc (-R) R) :
    |(∑ j ∈ S, deltaLine a x x' ((j : ℝ) + U + q j)) - fullLinePotential a U q x x'| ≤
      rectSupNorm R (fun u v ↦ (∑ j ∈ S, deltaLine a u v ((j : ℝ) + U + q j)) -
        fullLinePotential a U q u v) :=
  abs_le_rectSupNorm (f := fun u v ↦
      (∑ j ∈ S, deltaLine a u v ((j : ℝ) + U + q j)) - fullLinePotential a U q u v)
    ((continuousOn_finsetSum_deltaLine ha0 (fun k ↦ (k : ℝ) + U + q k) S).sub
      (continuousOn_fullLinePotential_of_summable ha0 U q hq_sum)) hx hx'

/-- Deterministic discrepancy estimate (, Figure `fig:crossings`). -/
theorem spatialPV_tendsto_of_sandwiched {a R Z U B b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hR : 0 ≤ R) (hZ : 0 ≤ Z) (hU : U ∈ Icc 0 1) (hB : 0 ≤ B) (hb : 0 ≤ b) {q : ℤ → ℝ}
    (hq : ∀ j : ℤ, |q j| ≤ B + b * Real.log (2 + |(j : ℝ)|)) :
    ∀ ε > 0, ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ z ∈ Icc (-Z) Z, ∀ I : Set ℝ,
      Ioo (z - L) (z + L) ⊆ I → I ⊆ Icc (z - L) (z + L) →
        rectSupNorm R (fun x x' ↦
          (∑ j ∈ labelCutoffFinset (fun k ↦ (k : ℝ) + U + q k) I,
            deltaLine a x x' ((j : ℝ) + U + q j)) - fullLinePotential a U q x x') < ε := by
  intro ε hε; let y : ℤ → ℝ := fun k ↦ (k : ℝ) + U + q k
  have hq_sum := summable_rectSupNorm_corrLine_of_log_envelope ha0 ha1 hR hU hB hb hq
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp
    (tendsto_rectSupNorm_symmetric_label_sum_of_log_envelope ha0 ha1 hR hU hB hb hq)
    (ε / 2) (half_pos hε))
  have hlog_ev :=
    Filter.eventually_cofinite.mp (eventually_log_envelope_le_quarter (B := B) (b := b))
  set J₀ : ℕ := hlog_ev.toFinset.sup Int.natAbs; set C₀ : ℝ := 2 * R * a * (1 / 2 : ℝ) ^ (a - 1)
  have ht0 := (tendsto_aff_log_mul_rpow_neg_atTop (4 * (1 + Z + B) + 2) (4 * b)
    (by linarith : 0 < 1 - a)).const_mul (C₀ * (1 / 2 : ℝ) ^ (a - 1)); rw [mul_zero] at ht0
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp ((tendsto_aff_log_mul_rpow_neg_atTop (1 + Z + B) b
    one_pos).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  obtain ⟨L₂, hL₂⟩ := eventually_atTop.mp (ht0.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨max (max (max 2 (M₁ : ℝ)) (max (J₀ : ℝ) (4 * (1 + Z) + 4 * R + 2))) (max L₁ L₂),
    fun L hL z hz I hsub_lo hsub_hi ↦ ?_⟩
  simp only [max_le_iff] at hL; rcases hL with ⟨⟨⟨hL2, hLM₁⟩, ⟨hLJ₀, hLZR⟩⟩, ⟨hLL₁, hLL₂⟩⟩
  have hL_pos : 0 < L := by linarith
  set b_L : ℝ := 1 + Z + B + b * Real.log (2 + 2 * L)
  have hbL_quarter : b_L ≤ L / 4 := by
    have ht := hL₁ L hLL₁; rw [Real.rpow_neg hL_pos.le, Real.rpow_one, ← div_eq_mul_inv] at ht
    linarith [(div_lt_iff₀ hL_pos).mp ht]
  have hfinI := finite_labelSet_of_tendsto_abs (tendsto_abs_atTop_of_log_envelope (U := U) hq)
    ((Metric.isBounded_Icc (z - L) (z + L)).subset hsub_hi)
  set m : ℕ := ⌊L⌋₊; set S₁ := labelCutoffFinset y I; set S₂ := Finset.Icc (-(m : ℤ)) (m : ℤ)
  have hmemS₂ : ∀ j : ℤ, j ∈ S₂ ↔ |(j : ℝ)| ≤ L := fun j ↦ by
    rw [Finset.mem_Icc, ← abs_le, Int.abs_eq_natAbs, Int.ofNat_le,
      Nat.le_floor_iff hL_pos.le, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hj_diff : ∀ j : ℤ, |(j : ℝ)| ≤ 2 * L →
      |(y j - z) - (j : ℝ)| ≤ b_L ∧ |y j - (j : ℝ)| ≤ b_L := fun j hj2L ↦ by
    have h1 : |U + q j| ≤ 1 + (B + b * Real.log (2 + 2 * L)) := (abs_add_le U (q j)).trans
      (add_le_add (abs_le.mpr ⟨by linarith [hU.1], hU.2⟩) ((hq j).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) hb))))
    rw [show (y j - z) - (j : ℝ) = U + q j - z by dsimp [y]; ring,
      show y j - (j : ℝ) = U + q j by dsimp [y]; ring]
    exact ⟨(abs_sub _ _).trans (by dsimp [b_L]; linarith [abs_le.mpr hz]),
      by dsimp [b_L]; linarith⟩
  have hstrip : ∀ j ∈ (S₁ \ S₂) ∪ (S₂ \ S₁), L - b_L ≤ |(j : ℝ)| ∧ |(j : ℝ)| ≤ L + b_L := by
    intro j hj; rcases Finset.mem_union.mp hj with h12 | h21
    · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp h12
      have hgt : L < |(j : ℝ)| := not_le.mp fun hle ↦ h2 ((hmemS₂ j).mpr hle)
      have hm := hsub_hi ((mem_labelCutoffFinset hfinI).mp h1)
      have hyz : |y j - z| ≤ L := abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩
      have hj2L : |(j : ℝ)| ≤ 2 * L := by
        by_contra hlt; push Not at hlt
        have hq_q := (hq j).trans (prop_of_sup_natAbs_lt hlog_ev (j := j)
          (by rw [← Int.cast_lt (R := ℝ), Int.cast_abs]; push_cast; linarith))
        have h1' := (abs_sub (y j) (U + q j)).trans (add_le_add
          ((abs_add_le (y j - z) z).trans_eq' (by rw [sub_add_cancel])) (abs_add_le U (q j)))
        rw [show y j - (U + q j) = (j : ℝ) by dsimp [y]; ring] at h1'
        linarith [abs_le.mpr hz, abs_le.mpr ⟨by linarith [hU.1], hU.2⟩]
      have hrev := (abs_sub_abs_le_abs_sub (j : ℝ) (y j - z)).trans
        ((abs_sub_comm _ _).trans_le (hj_diff j hj2L).1)
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨h2, h1⟩ := Finset.mem_sdiff.mp h21; have hle : |(j : ℝ)| ≤ L := (hmemS₂ j).mp h2
      have hyz : L ≤ |y j - z| := not_lt.mp fun hlt ↦ h1 ((mem_labelCutoffFinset hfinI).mpr
        (hsub_lo ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩))
      have hrev := (abs_sub_abs_le_abs_sub (y j - z) (j : ℝ)).trans (hj_diff j (by linarith)).1
      exact ⟨by linarith, by linarith⟩
  obtain ⟨S_strip, hmem_strip, hcard_strip⟩ := card_int_abs_between_le (A := L - b_L)
    (B := L + b_L) (by
      dsimp [b_L]; linarith [mul_nonneg hb (Real.log_nonneg (by linarith : 1 ≤ 2 + 2 * L))])
  have hcard_sum : ((S₁ \ S₂).card : ℝ) + ((S₂ \ S₁).card : ℝ) ≤ 4 * b_L + 2 := by
    rw [← Nat.cast_add, ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun j h1 h2 ↦
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1)]
    exact (Nat.cast_le.mpr (Finset.card_le_card fun j hj ↦
      (hmem_strip j).mpr (hstrip j hj))).trans (by linarith)
  have hterm_bd : ∀ j ∈ (S₁ \ S₂) ∪ (S₂ \ S₁),
      rectSupNorm R (fun x x' ↦ deltaLine a x x' (y j)) ≤ C₀ * (L / 2) ^ (a - 1) := fun j hj ↦ by
    have hs := hstrip j hj; have hd := (hj_diff j (by linarith [hs.1, hs.2])).2
    have hrev := abs_sub_abs_le_abs_sub (j : ℝ) (y j); rw [abs_sub_comm (j : ℝ)] at hrev
    exact (rectSupNorm_deltaLine_le_of_far ha0 ha1 hR (by linarith [hs.1])).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
        (by linarith) (by linarith [hs.1]) (by linarith)) (by positivity))
  refine rectSupNorm_sub_full_lt_of_split ha0 hq_sum ((rectSupNorm_sum_sdiff_le ha0 (by positivity)
    hterm_bd).trans_lt ((mul_le_mul_of_nonneg_right hcard_sum (by positivity)).trans_lt ?_))
    (rectSupNorm_lt_of_dist_lt (hM₁ m (Nat.le_floor hLM₁)))
  refine lt_of_eq_of_lt ?_ (hL₂ L hLL₂)
  rw [(show (L / 2) ^ (a - 1) = (1 / 2 : ℝ) ^ (a - 1) * L ^ (-(1 - a)) by
    rw [div_eq_mul_inv, one_div, Real.mul_rpow hL_pos.le (by positivity), mul_comm,
      show -(1 - a) = a - 1 by ring])]
  dsimp [b_L]; ring

private lemma tendsto_sSup_sandwiched {a R Z U B b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hR : 0 ≤ R) (hZ : 0 ≤ Z) (hU : U ∈ Icc 0 1) (hB : 0 ≤ B) (hb : 0 ≤ b) {q : ℤ → ℝ}
    (hq : ∀ j : ℤ, |q j| ≤ B + b * Real.log (2 + |(j : ℝ)|)) (I_fn : ℝ → ℝ → Set ℝ)
    (hI_lo : ∀ z L : ℝ, Ioo (z - L) (z + L) ⊆ I_fn z L)
    (hI_hi : ∀ z L : ℝ, I_fn z L ⊆ Icc (z - L) (z + L)) :
    Tendsto (fun L : ℝ ↦ sSup ((fun p : ℝ × ℝ × ℝ ↦
      |(∑ j ∈ labelCutoffFinset (fun k ↦ (k : ℝ) + U + q k) (I_fn p.2.2 L),
          deltaLine a p.1 p.2.1 ((j : ℝ) + U + q j)) -
        fullLinePotential a U q p.1 p.2.1|) ''
      (Icc (-R) R ×ˢ Icc (-R) R ×ˢ Icc (-Z) Z))) atTop (𝓝 0) := by
  have hq_sum := summable_rectSupNorm_corrLine_of_log_envelope ha0 ha1 hR hU hB hb hq
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨L₀, hL₀⟩ :=
    spatialPV_tendsto_of_sandwiched ha0 ha1 hR hZ hU hB hb hq (ε / 2) (half_pos hε)
  refine eventually_atTop.mpr ⟨L₀, fun L hL ↦ ?_⟩
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _))]
  refine (Real.sSup_le ?_ (half_pos hε).le).trans_lt (half_lt_self hε)
  rintro _ ⟨⟨x, x', z⟩, ⟨hx, hx', hz⟩, rfl⟩
  exact (abs_cutoff_sub_full_le_rectSupNorm ha0 hq_sum _ hx hx').trans
    (hL₀ L hL z hz (I_fn z L) (hI_lo z L) (hI_hi z L)).le

/-- Uniform spatial principal value convergence for closed cutoffs. -/
theorem spatialPV_sSup_tendsto {a R Z U B b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hR : 0 ≤ R) (hZ : 0 ≤ Z) (hU : U ∈ Icc 0 1) (hB : 0 ≤ B) (hb : 0 ≤ b) {q : ℤ → ℝ}
    (hq : ∀ j : ℤ, |q j| ≤ B + b * Real.log (2 + |(j : ℝ)|)) :
    Tendsto (fun L : ℝ ↦ sSup ((fun p : ℝ × ℝ × ℝ ↦
      |(∑ j ∈ labelCutoffFinset (fun k ↦ (k : ℝ) + U + q k) (Icc (p.2.2 - L) (p.2.2 + L)),
          deltaLine a p.1 p.2.1 ((j : ℝ) + U + q j)) -
        fullLinePotential a U q p.1 p.2.1|) ''
      (Icc (-R) R ×ˢ Icc (-R) R ×ˢ Icc (-Z) Z))) atTop (𝓝 0) :=
  tendsto_sSup_sandwiched ha0 ha1 hR hZ hU hB hb hq (fun z L ↦ Icc (z - L) (z + L))
    (fun _ _ ↦ Ioo_subset_Icc_self) (fun _ _ ↦ Subset.rfl)

/-- Endpoint convention independence: open cutoffs $|y_j - z| < L$. -/
theorem spatialPV_sSup_strict_tendsto {a R Z U B b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hR : 0 ≤ R) (hZ : 0 ≤ Z) (hU : U ∈ Icc 0 1) (hB : 0 ≤ B) (hb : 0 ≤ b) {q : ℤ → ℝ}
    (hq : ∀ j : ℤ, |q j| ≤ B + b * Real.log (2 + |(j : ℝ)|)) :
    Tendsto (fun L : ℝ ↦ sSup ((fun p : ℝ × ℝ × ℝ ↦
      |(∑ j ∈ labelCutoffFinset (fun k ↦ (k : ℝ) + U + q k) (Ioo (p.2.2 - L) (p.2.2 + L)),
          deltaLine a p.1 p.2.1 ((j : ℝ) + U + q j)) -
        fullLinePotential a U q p.1 p.2.1|) ''
      (Icc (-R) R ×ˢ Icc (-R) R ×ˢ Icc (-Z) Z))) atTop (𝓝 0) :=
  tendsto_sSup_sandwiched ha0 ha1 hR hZ hU hB hb hq (fun z L ↦ Ioo (z - L) (z + L))
    (fun _ _ ↦ Subset.rfl) (fun _ _ ↦ Ioo_subset_Icc_self)

/-- Finite-shift invariance of spatial cutoffs under reindexing $k \mapsto k + k_0$. -/
theorem spatialPV_shift_invariant_cutoff {y : ℤ → ℝ} {I : Set ℝ}
    (hfin : {j : ℤ | y j ∈ I}.Finite) (k₀ : ℤ) (f : ℝ → ℝ) :
    ∑ j ∈ labelCutoffFinset (fun k ↦ y (k + k₀)) I, f (y (j + k₀)) =
      ∑ j ∈ labelCutoffFinset y I, f (y j) := by
  have hfin' : {k : ℤ | y (k + k₀) ∈ I}.Finite :=
    hfin.preimage (f := fun k : ℤ ↦ k + k₀) (add_left_injective k₀).injOn
  refine Finset.sum_bij (fun k _ ↦ k + k₀)
    (fun k hk ↦ (mem_labelCutoffFinset hfin).mpr ((mem_labelCutoffFinset hfin').mp hk))
    (fun _ _ _ _ h ↦ by omega) (fun j hj ↦ ⟨j - k₀, (mem_labelCutoffFinset hfin').mpr
      (by simpa [sub_add_cancel] using (mem_labelCutoffFinset hfin).mp hj), by ring⟩)
    (fun _ _ ↦ rfl)

/-- Shifted symmetric label cutoffs $[-m + k_0, m + k_0] \cap \mathbb{Z}$ converge uniformly. -/
theorem spatialPV_shift_invariant_symmetric_label_sum {a R U B b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hR : 0 ≤ R) (hU : U ∈ Icc 0 1) (hB : 0 ≤ B) (hb : 0 ≤ b) {q : ℤ → ℝ}
    (hq : ∀ j : ℤ, |q j| ≤ B + b * Real.log (2 + |(j : ℝ)|)) (k₀ : ℤ) :
    Tendsto (fun m : ℕ ↦ rectSupNorm R (fun x x' ↦
      (∑ j ∈ Finset.Icc (-(m : ℤ) + k₀) ((m : ℤ) + k₀), deltaLine a x x' ((j : ℝ) + U + q j)) -
        fullLinePotential a U q x x')) atTop (𝓝 0) := by
  let y : ℤ → ℝ := fun k ↦ (k : ℝ) + U + q k
  have hy_abs := tendsto_abs_atTop_of_log_envelope (U := U) hq
  have hq_sum := summable_rectSupNorm_corrLine_of_log_envelope ha0 ha1 hR hU hB hb hq
  have hterm : Tendsto (fun j : ℤ ↦ rectSupNorm R (fun x x' ↦ deltaLine a x x' (y j)))
      cofinite (𝓝 0) :=
    tendsto_zero_of_nonneg_le (fun _ ↦ rectSupNorm_nonneg R _) (by
      simpa only [Function.comp_def, show -(1 - a) = a - 1 by ring, mul_zero] using
        ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - a)).comp hy_abs).const_mul
          (2 * R * a * (1 / 2 : ℝ) ^ (a - 1)))
      ((hy_abs.eventually (eventually_ge_atTop (2 * R + 1))).mono fun _ h ↦
        rectSupNorm_deltaLine_le_of_far ha0 ha1 hR h)
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp
    (tendsto_rectSupNorm_symmetric_label_sum_of_log_envelope ha0 ha1 hR hU hB hb hq)
    (ε / 2) (half_pos hε))
  set K₀ : ℕ := k₀.natAbs; set δ : ℝ := (ε / 2) / (8 * (K₀ : ℝ) + 5)
  have hδ : 0 < δ := div_pos (half_pos hε) (by positivity)
  have hsmall := Filter.eventually_cofinite.mp ((Metric.tendsto_nhds.mp hterm) δ hδ)
  set M₂ : ℕ := hsmall.toFinset.sup Int.natAbs + K₀ + 1
  refine eventually_atTop.mpr ⟨max M₁ M₂, fun m hm ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (rectSupNorm_nonneg R _)]
  set S_m := Finset.Icc (-(m : ℤ) + k₀) ((m : ℤ) + k₀); set T_m := Finset.Icc (-(m : ℤ)) (m : ℤ)
  have hk_abs : -(K₀ : ℤ) ≤ k₀ ∧ k₀ ≤ (K₀ : ℤ) := abs_le.mp (by rw [Int.abs_eq_natAbs])
  have hbd_end : ∀ j ∈ (S_m \ T_m) ∪ (T_m \ S_m),
      rectSupNorm R (fun x x' ↦ deltaLine a x x' (y j)) ≤ δ := fun j hj ↦ by
    have hj_ge : (m : ℤ) - (K₀ : ℤ) < |j| := by
      rcases Finset.mem_union.mp hj with h1 | h2 <;>
        [obtain ⟨hs, ht⟩ := Finset.mem_sdiff.mp h1; obtain ⟨ht, hs⟩ := Finset.mem_sdiff.mp h2] <;>
        rw [Finset.mem_Icc] at hs ht <;> (rcases abs_cases j with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
    exact (rectSupNorm_lt_of_dist_lt (prop_of_sup_natAbs_lt hsmall (j := j) (by
      have := Int.ofNat_le.mpr ((le_max_right M₁ M₂).trans hm); omega))).le
  have hcard : ((S_m \ T_m).card : ℝ) + ((T_m \ S_m).card : ℝ) ≤ 8 * (K₀ : ℝ) + 4 := by
    let B_m := Finset.Icc (-(m : ℤ) - K₀) (-(m : ℤ) + K₀) ∪
      Finset.Icc ((m : ℤ) - K₀) ((m : ℤ) + K₀)
    have hB : B_m.card ≤ 4 * K₀ + 2 :=
      (Finset.card_union_le _ _).trans (by rw [Int.card_Icc, Int.card_Icc]; omega)
    have hsub : S_m \ T_m ⊆ B_m ∧ T_m \ S_m ⊆ B_m := by
      constructor <;> intro j hj <;> obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hj <;>
        simp only [B_m, S_m, T_m, Finset.mem_union, Finset.mem_Icc] at h1 h2 ⊢ <;> omega
    rw [← Nat.cast_add]; exact_mod_cast (add_le_add ((Finset.card_le_card hsub.1).trans hB)
      ((Finset.card_le_card hsub.2).trans hB)).trans (by omega)
  exact rectSupNorm_sub_full_lt_of_split ha0 hq_sum ((rectSupNorm_sum_sdiff_le ha0 hδ.le
    hbd_end).trans_lt ((mul_le_mul_of_nonneg_right hcard hδ.le).trans_lt
      ((mul_lt_mul_of_pos_right
        (by linarith : 8 * (K₀ : ℝ) + 4 < 8 * (K₀ : ℝ) + 5)
        hδ).trans_eq (mul_div_cancel₀ (ε / 2) (by positivity)))))
    (rectSupNorm_lt_of_dist_lt (hM₁ m ((le_max_left _ _).trans hm)))

/-- Finite deletion: removing $S$ subtracts its finite sum. -/
theorem spatialPV_sdiff_tendsto {a R Z U B b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hR : 0 ≤ R) (hZ : 0 ≤ Z) (hU : U ∈ Icc 0 1) (hB : 0 ≤ B) (hb : 0 ≤ b) {q : ℤ → ℝ}
    (hq : ∀ j : ℤ, |q j| ≤ B + b * Real.log (2 + |(j : ℝ)|)) (S : Finset ℤ) :
    Tendsto (fun L : ℝ ↦ sSup ((fun p : ℝ × ℝ × ℝ ↦
      |(∑ j ∈ labelCutoffFinset (fun k ↦ (k : ℝ) + U + q k) (Icc (p.2.2 - L) (p.2.2 + L)) \ S,
          deltaLine a p.1 p.2.1 ((j : ℝ) + U + q j)) -
        (fullLinePotential a U q p.1 p.2.1 -
          ∑ j ∈ S, deltaLine a p.1 p.2.1 ((j : ℝ) + U + q j))|) ''
      (Icc (-R) R ×ˢ Icc (-R) R ×ˢ Icc (-Z) Z))) atTop (𝓝 0) := by
  let y : ℤ → ℝ := fun k ↦ (k : ℝ) + U + q k
  refine (spatialPV_sSup_tendsto ha0 ha1 hR hZ hU hB hb hq).congr'
    (eventually_atTop.mpr ⟨1 + Z + ∑ j ∈ S, |y j|, fun L hL ↦
      congrArg sSup (Set.image_congr fun ⟨x, x', z⟩ hp ↦ ?_)⟩)
  have hs : S ⊆ labelCutoffFinset y (Icc (z - L) (z + L)) := fun j hj ↦
    (mem_labelCutoffFinset (finite_labelSet_of_tendsto_abs
      (tendsto_abs_atTop_of_log_envelope (U := U) hq) (Metric.isBounded_Icc (z - L) (z + L)))).mpr
      (have hyj := abs_le.mp ((Finset.single_le_sum (f := fun i ↦ |y i|)
        (fun _ _ ↦ abs_nonneg _) hj).trans (by linarith : (∑ i ∈ S, |y i|) ≤ L - Z));
      ⟨by linarith [hyj.1, hp.2.2.2], by linarith [hyj.2, hp.2.2.1]⟩)
  dsimp only [y] at hs; rw [Finset.sum_sdiff_eq_sub hs, sub_sub_sub_cancel_right]

/-- `CountingMeasure ℝ` equivalence for spatial cutoffs. -/
theorem spatialPV_countingMeasure_tendsto {a R Z U B b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hR : 0 ≤ R) (hZ : 0 ≤ Z) (hU : U ∈ Icc 0 1) (hB : 0 ≤ B) (hb : 0 ≤ b) {q : ℤ → ℝ}
    (hq : ∀ j : ℤ, |q j| ≤ B + b * Real.log (2 + |(j : ℝ)|)) :
    Tendsto (fun L : ℝ ↦ sSup ((fun p : ℝ × ℝ × ℝ ↦
      |(∫ r in Icc (p.2.2 - L) (p.2.2 + L), deltaLine a p.1 p.2.1 r
          ∂(matchingMeasure (fun k ↦ (k : ℝ) + U + q k) : Measure ℝ)) -
        fullLinePotential a U q p.1 p.2.1|) ''
      (Icc (-R) R ×ˢ Icc (-R) R ×ˢ Icc (-Z) Z))) atTop (𝓝 0) := by
  refine (spatialPV_sSup_tendsto ha0 ha1 hR hZ hU hB hb hq).congr fun L ↦
    congrArg sSup (Set.image_congr fun ⟨x, x', z⟩ _ ↦ ?_)
  rw [setIntegral_matchingMeasure_eq_sum (tendsto_abs_atTop_of_log_envelope (U := U) hq)
    measurableSet_Icc (Metric.isBounded_Icc (z - L) (z + L)) (deltaLine a x x')]

/-- `CountingMeasure ℝ` spatial cutoff convergence with open interval $(b_0, c_0)$ deleted. -/
theorem spatialPV_countingMeasure_restrict_compl_tendsto {a R Z U B b : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hR : 0 ≤ R) (hZ : 0 ≤ Z) (hU : U ∈ Icc 0 1) (hB : 0 ≤ B) (hb : 0 ≤ b)
    {q : ℤ → ℝ} (hq : ∀ j : ℤ, |q j| ≤ B + b * Real.log (2 + |(j : ℝ)|)) (b₀ c₀ : ℝ) :
    Tendsto (fun L : ℝ ↦ sSup ((fun p : ℝ × ℝ × ℝ ↦
      |(∫ r in Icc (p.2.2 - L) (p.2.2 + L), deltaLine a p.1 p.2.1 r
          ∂(((matchingMeasure (fun k ↦ (k : ℝ) + U + q k)).restrict (Ioo b₀ c₀)ᶜ :
            CountingMeasure ℝ) : Measure ℝ)) -
        (fullLinePotential a U q p.1 p.2.1 -
          ∑ j ∈ labelCutoffFinset (fun k ↦ (k : ℝ) + U + q k) (Ioo b₀ c₀),
            deltaLine a p.1 p.2.1 ((j : ℝ) + U + q j))|) ''
      (Icc (-R) R ×ˢ Icc (-R) R ×ˢ Icc (-Z) Z))) atTop (𝓝 0) := by
  refine (spatialPV_sdiff_tendsto ha0 ha1 hR hZ hU hB hb hq
    (labelCutoffFinset (fun k ↦ (k : ℝ) + U + q k) (Ioo b₀ c₀))).congr fun L ↦
      congrArg sSup (Set.image_congr fun ⟨x, x', z⟩ _ ↦ ?_)
  rw [setIntegral_matchingMeasure_restrict_compl_eq_sum
    (tendsto_abs_atTop_of_log_envelope (U := U) hq) measurableSet_Icc
    (Metric.isBounded_Icc (z - L) (z + L)) b₀ c₀ (deltaLine a x x')]

/-- Single probability-one spatial principal value event holding simultaneously for all finite
$R, Z \ge 0$, endpoint conventions,
finite shifts $k_0 \in \mathbb{Z}$, and finite deletions $S \subseteq \mathbb{Z}$. -/
theorem ae_spatialPV_all_radii {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {a c : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hc : 0 < c)
    {U : Ω → ℝ} (hU_mem : ∀ᵐ ω ∂ℙ, U ω ∈ Icc 0 1) {q : ℤ → Ω → ℝ}
    (hq_tail : ∀ j : ℤ, ∀ t ≥ 0, ℙ.real {ω | t < |q j ω|} ≤ 2 * Real.exp (-c * t)) :
    ∀ᵐ ω ∂ℙ, ∀ (R Z : ℝ), 0 ≤ R → 0 ≤ Z →
      Tendsto (fun L : ℝ ↦ sSup ((fun p : ℝ × ℝ × ℝ ↦
        |(∑ j ∈ labelCutoffFinset (fun k ↦ (k : ℝ) + U ω + q k ω) (Icc (p.2.2 - L) (p.2.2 + L)),
            deltaLine a p.1 p.2.1 ((j : ℝ) + U ω + q j ω)) -
          fullLinePotential a (U ω) (q · ω) p.1 p.2.1|) ''
        (Icc (-R) R ×ˢ Icc (-R) R ×ˢ Icc (-Z) Z))) atTop (𝓝 0) ∧
      Tendsto (fun L : ℝ ↦ sSup ((fun p : ℝ × ℝ × ℝ ↦
        |(∑ j ∈ labelCutoffFinset (fun k ↦ (k : ℝ) + U ω + q k ω) (Ioo (p.2.2 - L) (p.2.2 + L)),
            deltaLine a p.1 p.2.1 ((j : ℝ) + U ω + q j ω)) -
          fullLinePotential a (U ω) (q · ω) p.1 p.2.1|) ''
        (Icc (-R) R ×ˢ Icc (-R) R ×ˢ Icc (-Z) Z))) atTop (𝓝 0) ∧
      (∀ (k₀ : ℤ), Tendsto (fun m : ℕ ↦ rectSupNorm R (fun x x' ↦
        (∑ j ∈ Finset.Icc (-(m : ℤ) + k₀) ((m : ℤ) + k₀),
          deltaLine a x x' ((j : ℝ) + U ω + q j ω)) -
        fullLinePotential a (U ω) (q · ω) x x')) atTop (𝓝 0)) ∧
      (∀ (S : Finset ℤ), Tendsto (fun L : ℝ ↦ sSup ((fun p : ℝ × ℝ × ℝ ↦
        |(∑ j ∈ labelCutoffFinset (fun k ↦ (k : ℝ) + U ω + q k ω)
              (Icc (p.2.2 - L) (p.2.2 + L)) \ S,
            deltaLine a p.1 p.2.1 ((j : ℝ) + U ω + q j ω)) -
          (fullLinePotential a (U ω) (q · ω) p.1 p.2.1 -
            ∑ j ∈ S, deltaLine a p.1 p.2.1 ((j : ℝ) + U ω + q j ω))|) ''
        (Icc (-R) R ×ˢ Icc (-R) R ×ˢ Icc (-Z) Z))) atTop (𝓝 0)) := by
  filter_upwards [hU_mem, ae_log_envelope_of_exp_tail hc
    (by rw [div_lt_div_iff_of_pos_right hc]; norm_num : 1 / c < 2 / c) hq_tail] with
    ω hUω ⟨B, hB, hqω⟩
  exact fun R Z hR hZ ↦
    ⟨spatialPV_sSup_tendsto ha0 ha1 hR hZ hUω hB (by positivity) hqω,
     spatialPV_sSup_strict_tendsto ha0 ha1 hR hZ hUω hB (by positivity) hqω,
     fun k₀ ↦ spatialPV_shift_invariant_symmetric_label_sum ha0 ha1 hR hUω hB (by positivity)
       hqω k₀,
     fun S ↦ spatialPV_sdiff_tendsto ha0 ha1 hR hZ hUω hB (by positivity) hqω S⟩

/-! ### 4. Potential cocycle and uniform background -/

private lemma continuous_lineKernel {a : ℝ} (ha0 : 0 < a) : Continuous (lineKernel a) := by
  rw [show lineKernel a = fun t ↦ -|t| ^ a from funext (lineKernel_def a)]
  exact (continuous_abs.rpow_const fun _ ↦ Or.inr ha0.le).neg

/-- Spatial principal value relative potential $W_\eta(x; x_0)$. -/
noncomputable def spatialPVPotential (a : ℝ) (η : CountingMeasure ℝ) (x x₀ : ℝ) : ℝ :=
  limUnder atTop fun L : ℝ ↦ ∫ y in Icc (-L) L, deltaLine a x x₀ y ∂(η : Measure ℝ)

theorem spatialPVPotential_def (a : ℝ) (η : CountingMeasure ℝ) (x x₀ : ℝ) :
    spatialPVPotential a η x x₀ =
      limUnder atTop fun L : ℝ ↦ ∫ y in Icc (-L) L, deltaLine a x x₀ y ∂(η : Measure ℝ) := by rfl

theorem spatialPVPotential_eq_of_tendsto {a : ℝ} {η : CountingMeasure ℝ} {x x₀ w : ℝ}
    (hw : Tendsto (fun L : ℝ ↦ ∫ y in Icc (-L) L, deltaLine a x x₀ y ∂(η : Measure ℝ))
      atTop (𝓝 w)) : spatialPVPotential a η x x₀ = w := hw.limUnder_eq

private lemma tendsto_integral_matchingMeasure_of_log_envelope {a U B b : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hU : U ∈ Icc 0 1) (hB : 0 ≤ B) (hb : 0 ≤ b) {q : ℤ → ℝ}
    (hq : ∀ j : ℤ, |q j| ≤ B + b * Real.log (2 + |(j : ℝ)|)) (x x₀ : ℝ) :
    Tendsto (fun L : ℝ ↦ ∫ y in Icc (-L) L, deltaLine a x x₀ y
      ∂(matchingMeasure (fun k ↦ (k : ℝ) + U + q k) : Measure ℝ))
      atTop (𝓝 (fullLinePotential a U q x x₀)) := by
  set R := max |x| |x₀|
  have hq_sum := summable_rectSupNorm_corrLine_of_log_envelope (R := R) ha0 ha1
    (by positivity) hU hB hb hq
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨L₀, hL₀⟩ := spatialPV_tendsto_of_sandwiched (R := R) ha0 ha1 (by positivity) le_rfl
    hU hB hb hq ε hε
  refine eventually_atTop.mpr ⟨L₀, fun L hL ↦ ?_⟩
  rw [setIntegral_matchingMeasure_eq_sum (tendsto_abs_atTop_of_log_envelope (U := U) hq)
    measurableSet_Icc (Metric.isBounded_Icc (-L) L) (deltaLine a x x₀), Real.dist_eq]
  exact (abs_cutoff_sub_full_le_rectSupNorm ha0 hq_sum _ (abs_le.mp (le_max_left |x| |x₀|))
    (abs_le.mp (le_max_right |x| |x₀|))).trans_lt (by
    simpa using hL₀ L hL 0 ⟨neg_zero.le, le_rfl⟩ (Icc (0 - L) (0 + L))
      Ioo_subset_Icc_self Subset.rfl)

theorem spatialPVPotential_eq_fullLinePotential_of_log_envelope {a U B b : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hU : U ∈ Icc 0 1) (hB : 0 ≤ B) (hb : 0 ≤ b) {q : ℤ → ℝ}
    (hq : ∀ j : ℤ, |q j| ≤ B + b * Real.log (2 + |(j : ℝ)|)) (x x₀ : ℝ) :
    spatialPVPotential a (matchingMeasure (fun k ↦ (k : ℝ) + U + q k)) x x₀ =
      fullLinePotential a U q x x₀ :=
  spatialPVPotential_eq_of_tendsto
    (tendsto_integral_matchingMeasure_of_log_envelope ha0 ha1 hU hB hb hq x x₀)

@[simp]
theorem spatialPVPotential_self (a : ℝ) (η : CountingMeasure ℝ) (x : ℝ) :
    spatialPVPotential a η x x = 0 :=
  spatialPVPotential_eq_of_tendsto (by simp [deltaLine_self])

theorem spatialPVPotential_swap {a : ℝ} {η : CountingMeasure ℝ} {x x₀ w : ℝ}
    (hw : Tendsto (fun L : ℝ ↦ ∫ y in Icc (-L) L, deltaLine a x x₀ y ∂(η : Measure ℝ))
      atTop (𝓝 w)) :
    spatialPVPotential a η x₀ x = -spatialPVPotential a η x x₀ := by
  rw [spatialPVPotential_eq_of_tendsto hw,
    spatialPVPotential_eq_of_tendsto (hw.neg.congr fun L ↦ by
      simp_rw [deltaLine_swap a x x₀]; exact (integral_neg _).symm)]

/-- Potential cocycle identity. -/
theorem spatialPVPotential_cocycle {a : ℝ} (ha0 : 0 < a) (η : CountingMeasure ℝ)
    {x x₁ x₂ w₁ w₂ : ℝ}
    (hw₁ : Tendsto (fun L : ℝ ↦ ∫ y in Icc (-L) L, deltaLine a x x₂ y ∂(η : Measure ℝ))
      atTop (𝓝 w₁))
    (hw₂ : Tendsto (fun L : ℝ ↦ ∫ y in Icc (-L) L, deltaLine a x₂ x₁ y ∂(η : Measure ℝ))
      atTop (𝓝 w₂)) :
    spatialPVPotential a η x x₁ =
      spatialPVPotential a η x x₂ + spatialPVPotential a η x₂ x₁ := by
  have hc : ∀ u v, Continuous fun y : ℝ ↦ deltaLine a u v y := fun u v ↦ by
    simp_rw [deltaLine_def]
    exact ((continuous_lineKernel ha0).comp (continuous_const.sub continuous_id)).sub
      ((continuous_lineKernel ha0).comp (continuous_const.sub continuous_id))
  rw [spatialPVPotential_eq_of_tendsto hw₁, spatialPVPotential_eq_of_tendsto hw₂]
  refine spatialPVPotential_eq_of_tendsto ((hw₁.add hw₂).congr fun L ↦ ?_)
  rw [← integral_add ((hc x x₂).continuousOn.integrableOn_compact isCompact_Icc)
    ((hc x₂ x₁).continuousOn.integrableOn_compact isCompact_Icc)]
  exact setIntegral_congr_fun measurableSet_Icc fun y _ ↦ by simp only [deltaLine_def]; ring

/-- Cocycle identity specialized to a particle configuration satisfying a logarithmic envelope. -/
theorem spatialPVPotential_cocycle_of_log_envelope {a U B b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hU : U ∈ Icc 0 1) (hB : 0 ≤ B) (hb : 0 ≤ b) {q : ℤ → ℝ}
    (hq : ∀ j : ℤ, |q j| ≤ B + b * Real.log (2 + |(j : ℝ)|)) (x x₁ x₂ : ℝ) :
    spatialPVPotential a (matchingMeasure (fun k ↦ (k : ℝ) + U + q k)) x x₁ =
      spatialPVPotential a (matchingMeasure (fun k ↦ (k : ℝ) + U + q k)) x x₂ +
        spatialPVPotential a (matchingMeasure (fun k ↦ (k : ℝ) + U + q k)) x₂ x₁ :=
  spatialPVPotential_cocycle ha0 _
    (tendsto_integral_matchingMeasure_of_log_envelope ha0 ha1 hU hB hb hq x x₂)
    (tendsto_integral_matchingMeasure_of_log_envelope ha0 ha1 hU hB hb hq x₂ x₁)

/-- Explicit evaluation of the symmetric background integral. -/
theorem integral_Icc_lineKernel_eq {a L x : ℝ} (ha0 : 0 < a) (hx : x ∈ Icc (-L) L) :
    ∫ y in Icc (-L) L, lineKernel a (x - y) ∂volume =
      -((L + x) ^ (a + 1) + (L - x) ^ (a + 1)) / (a + 1) := by
  have hc := continuous_lineKernel ha0
  have hpos : ∀ {c : ℝ}, 0 ≤ c →
      ∫ t in (0 : ℝ)..c, lineKernel a t = -(c ^ (a + 1)) / (a + 1) := fun hc0 ↦ by
    rw [intervalIntegral.integral_congr (g := fun t : ℝ ↦ -(t ^ a)) fun t ht ↦ by
        rw [uIcc_of_le hc0] at ht; simp only [lineKernel_def, abs_of_nonneg ht.1],
      intervalIntegral.integral_neg, integral_rpow (Or.inl (by linarith)),
      Real.zero_rpow (by linarith), sub_zero, neg_div]
  have hneg : ∫ t in (x - L)..0, lineKernel a t = ∫ t in (0 : ℝ)..(L - x), lineKernel a t := by
    simpa only [lineKernel_def, abs_neg, neg_zero, show -(L - x) = x - L by ring] using
      (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := L - x) (lineKernel a)).symm
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [hx.1, hx.2]),
    intervalIntegral.integral_comp_sub_left (lineKernel a) x,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (x - L) 0) (hc.intervalIntegrable 0 (x - -L)),
    hneg, show x - -L = L + x by ring, hpos (by linarith [hx.2]), hpos (by linarith [hx.1])]
  ring

private lemma abs_integral_Icc_deltaLine_le {a R L x x' : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hR : 0 ≤ R) (hRL : 2 * R + 1 ≤ L) (hx : x ∈ Icc (-R) R) (hx' : x' ∈ Icc (-R) R) :
    |∫ y in Icc (-L) L, deltaLine a x x' y ∂volume| ≤ 4 * R ^ 2 * a * (L / 2) ^ (a - 1) := by
  have hL2 : 0 < L / 2 := by linarith
  have hint (u) : IntegrableOn (fun y ↦ lineKernel a (u - y)) (Icc (-L) L) volume :=
    ((continuous_lineKernel ha0).comp
      (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact isCompact_Icc
  simp_rw [deltaLine_def]
  rw [integral_sub (hint x) (hint x'),
    integral_Icc_lineKernel_eq ha0 ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    integral_Icc_lineKernel_eq ha0 ⟨by linarith [hx'.1], by linarith [hx'.2]⟩]
  refine (abs_sub_le_of_deriv_Icc (C := 2 * R * a * (L / 2) ^ (a - 1))
    (F := fun v ↦ -((L + v) ^ (a + 1) + (L - v) ^ (a + 1)) / (a + 1))
    (F' := fun v ↦ (L - v) ^ a - (L + v) ^ a) hx hx'
    (mul_nonneg (by positivity) (Real.rpow_nonneg hL2.le _)) fun v hv ↦ ?_).trans_eq (by ring)
  have hvR := uIcc_subset_Icc hx hx' hv
  refine ⟨((((Real.hasDerivAt_rpow_const (p := a + 1)
      (Or.inl (by linarith [hvR.1] : L + v ≠ 0))).comp v ((hasDerivAt_id v).const_add L)).add
    ((Real.hasDerivAt_rpow_const (p := a + 1) (Or.inl (by linarith [hvR.2] : L - v ≠ 0))).comp v
      ((hasDerivAt_id v).const_sub L))).neg.div_const (a + 1)).congr_deriv
    (by rw [show a + 1 - 1 = a by ring]; field_simp [(by linarith : a + 1 ≠ 0)]; ring), ?_⟩
  rw [Real.norm_eq_abs]
  refine (abs_sub_le_of_deriv_Icc (A := L - R) (B := L + R) (C := a * (L / 2) ^ (a - 1))
    (F := fun t ↦ t ^ a) (F' := fun t ↦ a * t ^ (a - 1))
    ⟨by linarith [hvR.2], by linarith [hvR.1]⟩ ⟨by linarith [hvR.1], by linarith [hvR.2]⟩
    (mul_nonneg ha0.le (Real.rpow_nonneg hL2.le _)) fun t ht ↦ ?_).trans_eq (by ring)
  have ht_ge : L / 2 ≤ t := (mem_uIcc.mp ht).elim
    (fun h ↦ by linarith [h.1, hvR.2]) (fun h ↦ by linarith [h.1, hvR.1])
  exact ⟨Real.hasDerivAt_rpow_const (Or.inl (by linarith : t ≠ 0)),
    (Real.norm_of_nonneg (mul_nonneg ha0.le (Real.rpow_nonneg (hL2.le.trans ht_ge) _))).trans_le
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hL2 ht_ge (by linarith))
        ha0.le)⟩

/-- Quantitative decay bound for the symmetric background difference integral. -/
theorem rectSupNorm_background_integral_le {a R L : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hR : 0 ≤ R) (hRL : 2 * R + 1 ≤ L) :
    rectSupNorm R (fun x x' ↦ ∫ y in Icc (-L) L, deltaLine a x x' y ∂volume) ≤
      4 * R ^ 2 * a * (L / 2) ^ (a - 1) :=
  rectSupNorm_le (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _))
    fun _ hx _ hx' ↦ abs_integral_Icc_deltaLine_le ha0 ha1 hR hRL hx hx'

/-- Uniform symmetric background cancellation for any fixed center
$z \in \mathbb{R}$. -/
theorem tendsto_rectSupNorm_background_integral {a R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hR : 0 ≤ R) (z : ℝ) :
    Tendsto (fun L : ℝ ↦
      rectSupNorm R (fun x x' ↦ ∫ y in Icc (z - L) (z + L), deltaLine a x x' y ∂volume))
      atTop (𝓝 0) := by
  set R' : ℝ := R + |z|; have hR' : 0 ≤ R' := by positivity
  refine tendsto_zero_of_nonneg_le (fun _ ↦ rectSupNorm_nonneg R _)
    (by simpa only [Function.comp_def, id_eq, show -(1 - a) = a - 1 by ring, mul_zero] using
      ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - a)).comp
        (tendsto_id.atTop_div_const zero_lt_two)).const_mul (4 * R' ^ 2 * a))
    ((eventually_ge_atTop (2 * R' + 1)).mono fun L hL ↦
      rectSupNorm_le (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _))
        fun x hx x' hx' ↦ ?_)
  have hshift : ∫ y in Icc (z - L) (z + L), deltaLine a x x' y ∂volume =
      ∫ u in Icc (-L) L, deltaLine a (x - z) (x' - z) u ∂volume := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      show z - L = -L + z by ring, show z + L = L + z by ring,
      ← intervalIntegral.integral_comp_add_right (deltaLine a x x') z,
      intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    simp only [deltaLine_def, sub_add_eq_sub_sub, sub_right_comm]
  exact hshift ▸ abs_integral_Icc_deltaLine_le ha0 ha1 hR' hL
    (abs_le.mp ((abs_sub x z).trans (add_le_add (abs_le.mpr hx) le_rfl)))
    (abs_le.mp ((abs_sub x' z).trans (add_le_add (abs_le.mpr hx') le_rfl)))

end Papers.arxiv_2609_28503
