module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armen Edigarian, "A two-dimensional
   counterexample for Kobayashi completeness of balanced domains", arXiv:2609.07697,
   https://arxiv.org/abs/2609.07697. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.ProperSpace
public import Papers.arxiv_2609_07697.BalancedDomain

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Finite Kobayashi-Length Chain and Kobayashi Incompleteness

Formalizes Section 4 ("A finite Kobayashi-length chain": Lemma `lem:radial`, Lemma `lem:horizontal`,
and Theorem `thm:main`) of Armen Edigarian's paper *A two-dimensional counterexample for Kobayashi
completeness of balanced domains* (`arXiv:2609.07697`).

## Main declarations

* `Papers.arxiv_2609_07697.kobayashiDistOn_radial_le`: radial Kobayashi distance upper bound
  `kobayashiDistOn G ![a, 1] (Real.exp (-t) • ![a, 1]) ≤ t / s` along complex lines through `0`.
* `Papers.arxiv_2609_07697.kobayashiDistOn_horizontal_le`: horizontal Kobayashi distance upper
  bound `kobayashiDistOn G (Real.exp (-t) • ![a, 1]) (Real.exp (-t) • ![b, 1]) ≤ C * ‖a - b‖ / R`
  on sublevel discs `Metric.ball 0 R ⊆ {ζ | u ζ < t}`.
* `Papers.arxiv_2609_07697.P`, `Papers.arxiv_2609_07697.P_mem_G`,
  `Papers.arxiv_2609_07697.tendsto_P`, `Papers.arxiv_2609_07697.limit_not_mem_G`: boundary
  sequence `P j = ![(seqA j : ℂ), 1]` inside `G` converging in `ℂ²` to `![0, 1] ∉ G`.
* `Papers.arxiv_2609_07697.kobayashiDistOn_P_succ_le`: summable consecutive Kobayashi distance
  bound `kobayashiDistOn G (P k) (P (k + 1)) ≤ M * seqD k` for `k ≥ 4`.
* `Papers.arxiv_2609_07697.not_completeSpace_kobayashiDomain_G`,
  `Papers.arxiv_2609_07697.not_properSpace_kobayashiDomain_G`,
  `Papers.arxiv_2609_07697.thm_main`: `G` is a bounded connected balanced pseudoconvex domain
  of holomorphy in `ℂ²` with continuous Minkowski function whose Kobayashi metric space is neither
  complete nor proper.

## Source correspondence

In `main-50_keywords_address.tex`, Section 4 and Section 1:

* `\label{lem:radial}`: `kobayashiDistOn_radial_le`.
* `\label{lem:horizontal}`: `kobayashiDistOn_horizontal_le`.
* `\label{thm:main}`: `P`, `P_mem_G`, `tendsto_P`, `limit_not_mem_G`,
  `kobayashiDistOn_P_succ_le`, `not_completeSpace_kobayashiDomain_G`,
  `not_properSpace_kobayashiDomain_G`, `thm_main`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Topology

namespace Papers.arxiv_2609_07697

private lemma seqA_eq (j : ℕ) : seqA j = (4 : ℝ)⁻¹ ^ (j + 1) := rfl
private lemma seqR_eq (j : ℕ) : seqR j = (2 : ℝ)⁻¹ ^ (j + 1) := rfl
private lemma seqD_eq (j : ℕ) : seqD j = (Real.sqrt 2)⁻¹ ^ (j + 1) := rfl
private lemma u_eq (ζ : ℂ) :
    u ζ = (7 / 15 : ℝ) * Real.log (1 + ‖ζ‖ ^ 2) + ∑' j : ℕ, psi j ζ := rfl

/-! ### Elementary real analytic and metric helpers -/

section Helpers

private lemma two_mul_le_exp_sub_exp_neg {s : ℝ} (hs : 0 ≤ s) :
    2 * s ≤ Real.exp s - Real.exp (-s) := by
  let φ : ℝ → ℝ := fun x ↦ Real.exp x - Real.exp (-x) - 2 * x
  have hderiv : ∀ x : ℝ, 0 ≤ deriv φ x := by
    intro x
    have h1 : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
      (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    have h3 : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    have hφ : HasDerivAt φ (Real.exp x - Real.exp (-x) * (-1) - 2) x := (h1.sub h2).sub h3
    rw [hφ.deriv]
    have ha : Real.exp x = Real.exp (x / 2) ^ 2 := by
      rw [sq, ← Real.exp_add]
      ring_nf
    have hb : Real.exp (-x) = Real.exp (-(x / 2)) ^ 2 := by
      rw [sq, ← Real.exp_add]
      ring_nf
    have hab : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [sq_nonneg (Real.exp (x / 2) - Real.exp (-(x / 2)))]
  have hmono : MonotoneOn φ (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) (by fun_prop) (by fun_prop)
      fun x _ ↦ hderiv x
  have h0 : φ 0 ≤ φ s := hmono (by simp) hs hs
  have hφ0 : φ 0 = 0 := by simp [φ]
  dsimp only [φ] at h0
  linarith

private lemma artanh_le_two_mul {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) :
    Real.artanh q ≤ 2 * q := by
  refine (Real.artanh_le_self_div_one_sub_sq hq0 (by linarith)).trans ?_
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

private lemma artanh_le_five_mul {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 4 / 5) :
    Real.artanh q ≤ 5 * q := by
  refine (Real.artanh_le_self_div_one_sub_sq hq0 (by linarith)).trans ?_
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

private lemma cauchySeq_of_dist_succ_le_of_summable {α : Type*} [PseudoMetricSpace α]
    (x : ℕ → α) (f : ℕ → ℝ) (hf_nn : ∀ n, 0 ≤ f n) (hf_sum : Summable f)
    (hsucc : ∀ n, dist (x n) (x (n + 1)) ≤ f n) : CauchySeq x := by
  let b : ℕ → ℝ := fun n ↦ ∑' i : ℕ, f (i + n)
  have hb_tend : Tendsto b atTop (𝓝 0) := by
    have hsum_tend := hf_sum.hasSum.tendsto_sum_nat
    have hsub : Tendsto (fun n : ℕ ↦ (∑' i : ℕ, f i) - ∑ i ∈ Finset.range n, f i) atTop
        (𝓝 ((∑' i : ℕ, f i) - ∑' i : ℕ, f i)) :=
      tendsto_const_nhds.sub hsum_tend
    rw [sub_self] at hsub
    refine hsub.congr fun n ↦ ?_
    have hsplit := hf_sum.sum_add_tsum_nat_add n
    dsimp only [b]
    linarith
  refine cauchySeq_of_le_tendsto_0' b (fun n m hnm ↦ ?_) hb_tend
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  clear hnm
  have hfin : dist (x n) (x (n + d)) ≤ ∑ i ∈ Finset.range d, f (i + n) := by
    induction d with
    | zero => simp
    | succ d ih =>
      calc
        dist (x n) (x (n + (d + 1)))
          ≤ dist (x n) (x (n + d)) + dist (x (n + d)) (x (n + d + 1)) := dist_triangle _ _ _
        _ ≤ (∑ i ∈ Finset.range d, f (i + n)) + f (n + d) := add_le_add ih (hsucc (n + d))
        _ = ∑ i ∈ Finset.range (d + 1), f (i + n) := by
          rw [Finset.sum_range_succ, add_comm d n]
  have hshift : Summable fun i : ℕ ↦ f (i + n) :=
    hf_sum.comp_injective fun i j hij ↦ by omega
  exact hfin.trans (hshift.sum_le_tsum (Finset.range d) fun i _ ↦ hf_nn (i + n))

end Helpers

/-! ### Radial and horizontal Kobayashi distance estimates -/

section GeometricEstimates

/-- Radial Kobayashi distance estimate along the complex line through `![a, 1]` inside `G`. -/
theorem kobayashiDistOn_radial_le {a : ℂ} {s t : ℝ} (hs : s = -u a) (hs_pos : 0 < s)
    (ht_pos : 0 < t) (hts : t ≤ s) :
    Complex.kobayashiDistOn G ![a, 1] (Real.exp (-t) • ![a, 1]) ≤ t / s := by
  let f : ℂ → Fin 2 → ℂ := fun ζ ↦ ((Real.exp s : ℂ) * ζ) • ![a, 1]
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) :=
    (((differentiable_const (Real.exp s : ℂ)).mul differentiable_id).smul_const
      ![a, 1]).differentiableOn
  have hf_maps : Set.MapsTo f (Metric.ball (0 : ℂ) 1) G := by
    intro ζ hζ
    rw [mem_ball_zero_iff] at hζ
    rw [mem_G_iff, h_smul, h_apply_one, norm_mul, Complex.norm_of_nonneg (Real.exp_pos s).le]
    have hua : u a = -s := by linarith
    have hexp1 : Real.exp s * Real.exp (u a) = 1 := by
      rw [hua, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      Real.exp s * ‖ζ‖ * Real.exp (u a) = ‖ζ‖ * (Real.exp s * Real.exp (u a)) := by ring
      _ = ‖ζ‖ := by rw [hexp1, mul_one]
      _ < 1 := hζ
  let z : ℂ := (Real.exp (-s) : ℝ)
  let w : ℂ := (Real.exp (-(s + t)) : ℝ)
  have hz_mem : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    linarith
  have hw_mem : w ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    linarith
  have hfz : f z = ![a, 1] := by
    have hmul : (Real.exp s : ℂ) * z = 1 := by
      dsimp [z]
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
    dsimp only [f]
    rw [hmul, one_smul]
  have hfw : f w = Real.exp (-t) • ![a, 1] := by
    have hmul : (Real.exp s : ℂ) * w = (Real.exp (-t) : ℂ) := by
      dsimp [w]
      rw [← Complex.ofReal_mul, ← Real.exp_add, show s + -(s + t) = -t by ring]
    dsimp only [f]
    rw [hmul, Complex.coe_smul]
  obtain ⟨c, -⟩ := Complex.exists_kobayashiChain_unitDisc hz_mem hw_mem
  have hcontr := Complex.kobayashiDistOn_map_le hf_diff hf_maps ⟨c⟩
  rw [hfz, hfw, Complex.kobayashiDistOn_unitDisc hz_mem hw_mem, TauCeti.hyperbolicDist_def]
    at hcontr
  let q : ℝ := TauCeti.pseudoHyperbolicExpr z w
  have hq0 : 0 ≤ q := TauCeti.pseudoHyperbolicExpr_nonneg z w
  have hnum_pos : 0 < Real.exp (-s) - Real.exp (-(s + t)) :=
    sub_pos.mpr (Real.exp_strictMono (by linarith))
  have hden_pos : 0 < 1 - Real.exp (-(2 * s + t)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hq_eq : q = (Real.exp (-s) - Real.exp (-(s + t))) / (1 - Real.exp (-(2 * s + t))) := by
    dsimp [q]
    rw [TauCeti.pseudoHyperbolicExpr_def]
    have hconj : starRingEnd ℂ w * z = ((Real.exp (-(2 * s + t)) : ℝ) : ℂ) := by
      dsimp [z, w]
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.exp_add,
        show -(s + t) + -s = -(2 * s + t) by ring]
    have hquot : (z - w) / (1 - starRingEnd ℂ w * z) =
        (((Real.exp (-s) - Real.exp (-(s + t))) / (1 - Real.exp (-(2 * s + t))) : ℝ) : ℂ) := by
      rw [hconj]
      dsimp [z, w]
      push_cast
      rfl
    rw [hquot, Complex.norm_of_nonneg (div_nonneg hnum_pos.le hden_pos.le)]
  have hnum_le : Real.exp (-s) - Real.exp (-(s + t)) ≤ Real.exp (-s) * t := by
    have h1 : Real.exp (-(s + t)) = Real.exp (-s) * Real.exp (-t) := by
      rw [← Real.exp_add, show -s + -t = -(s + t) by ring]
    have h2 : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
    rw [h1]
    nlinarith [Real.exp_pos (-s)]
  have hden2s_pos : 0 < 1 - Real.exp (-2 * s) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hden_ge : 1 - Real.exp (-2 * s) ≤ 1 - Real.exp (-(2 * s + t)) := by
    linarith [Real.exp_le_exp.mpr (by linarith : -(2 * s + t) ≤ -2 * s)]
  have hq_div1 : q ≤ (Real.exp (-s) * t) / (1 - Real.exp (-2 * s)) := by
    rw [hq_eq]
    exact div_le_div₀ (by positivity) hnum_le hden2s_pos hden_ge
  have hdiv_eq : (Real.exp (-s) * t) / (1 - Real.exp (-2 * s)) =
      t / (Real.exp s - Real.exp (-s)) := by
    rw [← mul_div_mul_left _ _ (Real.exp_pos s).ne']
    have hs1 : Real.exp s * Real.exp (-s) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hs2 : Real.exp s * Real.exp (-2 * s) = Real.exp (-s) := by
      rw [← Real.exp_add, show s + -2 * s = -s by ring]
    have hnum_id : Real.exp s * (Real.exp (-s) * t) = t := by
      rw [← mul_assoc, hs1, one_mul]
    have hden_id : Real.exp s * (1 - Real.exp (-2 * s)) = Real.exp s - Real.exp (-s) := by
      rw [mul_sub, mul_one, hs2]
    rw [hnum_id, hden_id]
  have hsinh : 2 * s ≤ Real.exp s - Real.exp (-s) := two_mul_le_exp_sub_exp_neg hs_pos.le
  have hq_le_ts : q ≤ t / (2 * s) := by
    refine hq_div1.trans (hdiv_eq ▸ ?_)
    exact div_le_div_of_nonneg_left ht_pos.le (by positivity) hsinh
  have hq_half : q ≤ 1 / 2 := by
    refine hq_le_ts.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  calc
    Complex.kobayashiDistOn G ![a, 1] (Real.exp (-t) • ![a, 1])
      ≤ Real.artanh q := hcontr
    _ ≤ 2 * q := artanh_le_two_mul hq0 hq_half
    _ ≤ 2 * (t / (2 * s)) := mul_le_mul_of_nonneg_left hq_le_ts (by norm_num)
    _ = t / s := by ring

/-- Horizontal Kobayashi distance estimate across sublevel discs `Metric.ball 0 R ⊆ {ζ | u ζ < t}`
inside `G`. -/
theorem kobayashiDistOn_horizontal_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {R t : ℝ} {a b : ℂ}, 0 < R →
      Metric.ball (0 : ℂ) R ⊆ {ζ : ℂ | u ζ < t} →
      ‖a‖ ≤ R / 2 → ‖b‖ ≤ R / 2 →
      Complex.kobayashiDistOn G (Real.exp (-t) • ![a, 1]) (Real.exp (-t) • ![b, 1]) ≤
        C * ‖a - b‖ / R := by
  refine ⟨20 / 3, by norm_num, fun {R t a b} hR hsub ha hb ↦ ?_⟩
  let f : ℂ → Fin 2 → ℂ := fun ζ ↦ Real.exp (-t) • ![(R : ℂ) * ζ, 1]
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) := by
    have hf_eq : f = fun ζ : ℂ ↦ ((Real.exp (-t) : ℝ) : ℂ) • ![(R : ℂ) * ζ, 1] := by
      ext ζ i
      simp only [f, Complex.coe_smul]
    rw [hf_eq]
    have hg : Differentiable ℂ fun ζ : ℂ ↦ ![(R : ℂ) * ζ, (1 : ℂ)] := by
      rw [differentiable_pi]
      intro i
      fin_cases i
      · dsimp
        exact (differentiable_const (R : ℂ)).mul differentiable_id
      · dsimp
        exact differentiable_const (1 : ℂ)
    exact (hg.const_smul ((Real.exp (-t) : ℝ) : ℂ)).differentiableOn
  have hf_maps : Set.MapsTo f (Metric.ball (0 : ℂ) 1) G := by
    intro ζ hζ
    rw [mem_ball_zero_iff] at hζ
    have hRζ_mem : (R : ℂ) * ζ ∈ Metric.ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hR.le]
      nlinarith
    have hu_lt : u ((R : ℂ) * ζ) < t := hsub hRζ_mem
    rw [mem_G_iff, h_real_smul, abs_of_pos (Real.exp_pos (-t)), h_apply_one, ← Real.exp_add,
      Real.exp_lt_one_iff]
    linarith
  let z : ℂ := a / (R : ℂ)
  let w : ℂ := b / (R : ℂ)
  have hz_norm : ‖z‖ ≤ 1 / 2 := by
    dsimp [z]
    rw [norm_div, Complex.norm_of_nonneg hR.le, div_le_iff₀ hR]
    linarith
  have hw_norm : ‖w‖ ≤ 1 / 2 := by
    dsimp [w]
    rw [norm_div, Complex.norm_of_nonneg hR.le, div_le_iff₀ hR]
    linarith
  have hz_mem : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
  have hw_mem : w ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hfz : f z = Real.exp (-t) • ![a, 1] := by simp [f, z, mul_div_cancel₀ _ hR_ne]
  have hfw : f w = Real.exp (-t) • ![b, 1] := by simp [f, w, mul_div_cancel₀ _ hR_ne]
  obtain ⟨c, -⟩ := Complex.exists_kobayashiChain_unitDisc hz_mem hw_mem
  have hcontr := Complex.kobayashiDistOn_map_le hf_diff hf_maps ⟨c⟩
  rw [hfz, hfw, Complex.kobayashiDistOn_unitDisc hz_mem hw_mem, TauCeti.hyperbolicDist_def]
    at hcontr
  let q : ℝ := TauCeti.pseudoHyperbolicExpr z w
  have hq0 : 0 ≤ q := TauCeti.pseudoHyperbolicExpr_nonneg z w
  have hq_eq : q = ‖z - w‖ / ‖1 - starRingEnd ℂ w * z‖ :=
    TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm z w
  have hmul_norm : ‖starRingEnd ℂ w * z‖ ≤ 1 / 4 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg w, norm_nonneg z]
  have hden_ge : 3 / 4 ≤ ‖1 - starRingEnd ℂ w * z‖ := by
    have hrev := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ w * z)
    rw [norm_one] at hrev
    linarith
  have hden_le : ‖1 - starRingEnd ℂ w * z‖ ≤ 5 / 4 := by
    have htri := norm_sub_le (1 : ℂ) (starRingEnd ℂ w * z)
    rw [norm_one] at htri
    linarith
  have hden_pos : 0 < ‖1 - starRingEnd ℂ w * z‖ := by linarith
  have hdef_id := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub z w
  have hz_sq : ‖z‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg z]
  have hw_sq : ‖w‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg w]
  have hden_sq : ‖1 - starRingEnd ℂ w * z‖ ^ 2 ≤ 25 / 16 := by nlinarith
  have hsq_ineq : (5 * ‖z - w‖) ^ 2 ≤ (4 * ‖1 - starRingEnd ℂ w * z‖) ^ 2 := by nlinarith
  have hlin_ineq : 5 * ‖z - w‖ ≤ 4 * ‖1 - starRingEnd ℂ w * z‖ :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp hsq_ineq
  have hq_le_four_fifths : q ≤ 4 / 5 := by
    rw [hq_eq, div_le_iff₀ hden_pos]
    linarith
  have hzw_norm : ‖z - w‖ = ‖a - b‖ / R := by
    dsimp [z, w]
    rw [← sub_div, norm_div, Complex.norm_of_nonneg hR.le]
  have hq_le_ab : q ≤ (4 / 3 : ℝ) * (‖a - b‖ / R) := by
    rw [hq_eq, hzw_norm]
    calc
      (‖a - b‖ / R) / ‖1 - starRingEnd ℂ w * z‖
        ≤ (‖a - b‖ / R) / (3 / 4 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge
      _ = (4 / 3 : ℝ) * (‖a - b‖ / R) := by ring
  calc
    Complex.kobayashiDistOn G (Real.exp (-t) • ![a, 1]) (Real.exp (-t) • ![b, 1])
      ≤ Real.artanh q := hcontr
    _ ≤ 5 * q := artanh_le_five_mul hq0 hq_le_four_fifths
    _ ≤ 5 * ((4 / 3 : ℝ) * (‖a - b‖ / R)) := mul_le_mul_of_nonneg_left hq_le_ab (by norm_num)
    _ = (20 / 3 : ℝ) * ‖a - b‖ / R := by ring

end GeometricEstimates

/-! ### Finite-length chain, non-completeness, and main theorem -/

section MainTheorem

/-- Sequence of points `P j = ![(seqA j : ℂ), 1]` inside `G` approaching the boundary point
`![0, 1]`. -/
noncomputable def P (j : ℕ) : Fin 2 → ℂ := ![(seqA j : ℂ), 1]

theorem P_def (j : ℕ) : P j = ![(seqA j : ℂ), 1] := rfl

private lemma u_seqA_le (j : ℕ) : u (seqA j : ℂ) ≤ -(1 / 2 : ℝ) * seqD j := by
  have hAj : 0 < seqA j := seqA_pos j
  have hMj : 0 < seqM j := seqM_pos j
  have hDj : 0 < seqD j := seqD_pos j
  have hlog1 : Real.log (1 + ‖(seqA j : ℂ)‖ ^ 2) ≤ seqM j := by
    rw [Complex.norm_of_nonneg hAj.le, seqA_sq]
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + seqM j)]
  let g : ℕ → ℝ := fun k ↦
    if k < j then 0 else if k = j then -seqD j else seqA k * seqA j
  have hpsi_le_g : ∀ k : ℕ, psi k (seqA j : ℂ) ≤ g k := by
    intro k
    have hAk : 0 < seqA k := seqA_pos k
    have hMk : 0 < seqM k := seqM_pos k
    have htauk : 0 < seqTau k := seqTau_pos k
    dsimp only [g]
    split_ifs with hlt heq
    · have hA_lt : seqA j < seqA k := by
        rw [seqA_eq, seqA_eq]
        exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
      have hdiv_lt : seqA j / seqA k < 1 := (div_lt_one hAk).mpr hA_lt
      have hdiv_pos : 0 < seqA j / seqA k := div_pos hAj hAk
      have hnorm_lt : ‖(seqA j : ℂ) / (seqA k : ℂ) - 1‖ < 1 := by
        have heq' : (seqA j : ℂ) / (seqA k : ℂ) - 1 = ((seqA j / seqA k - 1 : ℝ) : ℂ) := by
          push_cast; ring
        rw [heq', Complex.norm_real, Real.norm_eq_abs, abs_lt]
        constructor <;> linarith
      have hsq_lt : ‖(seqA j : ℂ) / (seqA k : ℂ) - 1‖ ^ 2 < 1 := by
        nlinarith [norm_nonneg ((seqA j : ℂ) / (seqA k : ℂ) - 1)]
      have harg_le : (‖(seqA j : ℂ) / (seqA k : ℂ) - 1‖ ^ 2 + seqTau k ^ 2) /
          (1 + seqTau k ^ 2) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith)
      have hlog_le : Real.log ((‖(seqA j : ℂ) / (seqA k : ℂ) - 1‖ ^ 2 + seqTau k ^ 2) /
          (1 + seqTau k ^ 2)) ≤ 0 := Real.log_nonpos (by positivity) harg_le
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog_le
    · subst heq
      exact psi_seqA_le k
    · refine (psi_le (seqA j : ℂ) k).trans ?_
      rw [Complex.norm_of_nonneg hAj.le]
      have hdiv : seqM k / (seqA k * (1 + seqTau k ^ 2)) ≤ seqM k / seqA k :=
        div_le_div_of_nonneg_left hMk.le hAk (by nlinarith)
      rw [seqM_div_seqA k] at hdiv
      exact mul_le_mul_of_nonneg_right hdiv hAj.le
  have htsum_seqA : (∑' m : ℕ, seqA m) = 1 / 3 := by
    simpa only [seqM_div_seqA] using tsum_seqM_div_seqA
  have hg_tail : ∀ m : ℕ, g (m + (j + 1)) = seqM j * seqA m := by
    intro m
    have hnot_lt : ¬ (m + (j + 1) < j) := by omega
    have hne : m + (j + 1) ≠ j := by omega
    dsimp only [g]
    split_ifs
    have hpow : seqA (m + (j + 1)) = seqA j * seqA m := by
      rw [seqA_eq, seqA_eq, seqA_eq, show m + (j + 1) + 1 = (j + 1) + (m + 1) by omega, pow_add]
    rw [hpow, mul_right_comm, ← sq, seqA_sq]
  have hg_sum : Summable g := by
    rw [← summable_nat_add_iff (j + 1)]
    simpa [hg_tail] using summable_seqA.mul_left (seqM j)
  have htsum_g : (∑' k : ℕ, g k) = -seqD j + (1 / 3 : ℝ) * seqM j := by
    rw [← hg_sum.sum_add_tsum_nat_add (j + 1)]
    have hhead : (∑ k ∈ Finset.range (j + 1), g k) = -seqD j := by
      rw [Finset.sum_range_succ]
      have hzero : (∑ k ∈ Finset.range j, g k) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        simp [g, Finset.mem_range.mp hk]
      simp [g, hzero]
    have htail : (∑' m : ℕ, g (m + (j + 1))) = (1 / 3 : ℝ) * seqM j := by
      simp_rw [hg_tail]
      rw [tsum_mul_left, htsum_seqA, mul_comm]
    rw [hhead, htail]
  have htsum_psi : (∑' k : ℕ, psi k (seqA j : ℂ)) ≤ -seqD j + (1 / 3 : ℝ) * seqM j :=
    ((summable_psi (seqA j : ℂ)).tsum_le_tsum hpsi_le_g hg_sum).trans_eq htsum_g
  have hu_bound : u (seqA j : ℂ) ≤ -seqD j + (4 / 5 : ℝ) * seqM j := by
    calc
      u (seqA j : ℂ) = (7 / 15 : ℝ) * Real.log (1 + ‖(seqA j : ℂ)‖ ^ 2) +
          ∑' k : ℕ, psi k (seqA j : ℂ) := u_eq _
      _ ≤ (7 / 15 : ℝ) * seqM j + (-seqD j + (1 / 3 : ℝ) * seqM j) :=
        add_le_add (mul_le_mul_of_nonneg_left hlog1 (by norm_num)) htsum_psi
      _ = -seqD j + (4 / 5 : ℝ) * seqM j := by ring
  have hM_eq : seqM j = seqD j ^ 7 * seqD j := by
    rw [← seqA_sq, ← seqR_sq, ← seqD_sq]
    ring
  have hD7 : seqD j ^ 7 ≤ 1 / 2 := by
    have hD2 : seqD j ^ 2 ≤ 1 / 2 := by
      rw [seqD_sq, seqR_eq]
      calc
        (2 : ℝ)⁻¹ ^ (j + 1) ≤ (2 : ℝ)⁻¹ ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 2 := by norm_num
    have hD5 : seqD j ^ 5 ≤ 1 := pow_le_one₀ hDj.le (seqD_le_one j)
    calc
      seqD j ^ 7 = seqD j ^ 2 * seqD j ^ 5 := by ring
      _ ≤ (1 / 2) * 1 := mul_le_mul hD2 hD5 (by positivity) (by norm_num)
      _ = 1 / 2 := mul_one _
  have hM_le : (4 / 5 : ℝ) * seqM j ≤ (1 / 2 : ℝ) * seqD j := by
    rw [hM_eq]
    nlinarith
  linarith

/-- Every point `P j` lies in the balanced domain `G`. -/
theorem P_mem_G (j : ℕ) : P j ∈ G := by
  rw [P_def, mem_G_apply_one_iff]
  have hu : u (seqA j : ℂ) ≤ -(1 / 2 : ℝ) * seqD j := u_seqA_le j
  have hD : 0 < seqD j := seqD_pos j
  linarith

/-- The sequence `P j` converges in `ℂ²` to `![0, 1]`. -/
theorem tendsto_P : Tendsto P atTop (𝓝 (![0, 1] : Fin 2 → ℂ)) := by
  have hseqA_tend : Tendsto seqA atTop (𝓝 0) := by
    have hpow : Tendsto (fun j : ℕ ↦ (4 : ℝ)⁻¹ ^ j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hmul : Tendsto (fun j : ℕ ↦ (4 : ℝ)⁻¹ * (4 : ℝ)⁻¹ ^ j) atTop (𝓝 ((4 : ℝ)⁻¹ * 0)) :=
      hpow.const_mul (4 : ℝ)⁻¹
    rw [mul_zero] at hmul
    exact hmul.congr fun j ↦ (pow_succ' (4 : ℝ)⁻¹ j).symm
  have hseqA_tend_C : Tendsto (fun j : ℕ ↦ (seqA j : ℂ)) atTop (𝓝 0) := by
    have hc := (Complex.continuous_ofReal.tendsto 0).comp hseqA_tend
    rwa [Complex.ofReal_zero] at hc
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  · simpa [P] using hseqA_tend_C
  · simp [P]

/-- The Euclidean limit `![0, 1]` of `P` does not belong to `G`. -/
theorem limit_not_mem_G : (![0, 1] : Fin 2 → ℂ) ∉ G := by
  rw [mem_G_apply_one_iff, u_zero]
  exact lt_irrefl 0

private lemma seqA_succ (j : ℕ) : seqA (j + 1) = (4 : ℝ)⁻¹ * seqA j := by
  rw [seqA_eq, seqA_eq, pow_succ']

private lemma seqD_succ (j : ℕ) : seqD (j + 1) = (Real.sqrt 2)⁻¹ * seqD j := by
  rw [seqD_eq, seqD_eq, pow_succ']

private lemma seqD_succ_le (j : ℕ) : seqD (j + 1) ≤ seqD j := by
  rw [seqD_succ]
  have hle1 : (Real.sqrt 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by norm_num))
  exact mul_le_of_le_one_left (seqD_pos j).le hle1

private lemma eight_fifths_seqR_le_half_seqD_succ {k : ℕ} (hk : 4 ≤ k) :
    (8 / 5 : ℝ) * seqR k ≤ (1 / 2 : ℝ) * seqD (k + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hR_eq : seqR (m + 4) = (1 / 32 : ℝ) * (2 : ℝ)⁻¹ ^ m := by
    rw [seqR_eq, show m + 4 + 1 = 5 + m by omega, pow_add]
    norm_num
  have hsqrt_sq : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsqrt_six : (Real.sqrt 2)⁻¹ ^ 6 = 1 / 8 := by
    have h6 : (Real.sqrt 2)⁻¹ ^ 6 = ((Real.sqrt 2)⁻¹ ^ 2) ^ 3 := by ring
    rw [h6, hsqrt_sq]
    norm_num
  have hD_eq : seqD (m + 4 + 1) = (1 / 8 : ℝ) * (Real.sqrt 2)⁻¹ ^ m := by
    rw [seqD_eq, show m + 4 + 1 + 1 = 6 + m by omega, pow_add, hsqrt_six]
  have hinv_le : (2 : ℝ)⁻¹ ≤ (Real.sqrt 2)⁻¹ := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    have h2 : Real.sqrt 2 ≤ 2 := by
      calc
        Real.sqrt 2 ≤ Real.sqrt 2 * Real.sqrt 2 := le_mul_of_one_le_right (by positivity) h1
        _ = 2 := Real.mul_self_sqrt (by norm_num)
    exact inv_anti₀ (by positivity) h2
  have hpow_le : (2 : ℝ)⁻¹ ^ m ≤ (Real.sqrt 2)⁻¹ ^ m :=
    pow_le_pow_left₀ (by positivity) hinv_le m
  calc
    (8 / 5 : ℝ) * seqR (m + 4)
      = (1 / 20 : ℝ) * (2 : ℝ)⁻¹ ^ m := by rw [hR_eq]; ring
    _ ≤ (1 / 16 : ℝ) * (2 : ℝ)⁻¹ ^ m :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ (1 / 16 : ℝ) * (Real.sqrt 2)⁻¹ ^ m :=
      mul_le_mul_of_nonneg_left hpow_le (by norm_num)
    _ = (1 / 2 : ℝ) * seqD (m + 4 + 1) := by rw [hD_eq]; ring

/-- Consecutive points `P k` and `P (k + 1)` have Kobayashi distance bounded by a constant
multiple of `seqD k` for all `k ≥ 4`. -/
theorem kobayashiDistOn_P_succ_le :
    ∃ M : ℝ, 0 < M ∧ ∀ k ≥ 4, Complex.kobayashiDistOn G (P k) (P (k + 1)) ≤ M * seqD k := by
  obtain ⟨C, hC_pos, hC_horiz⟩ := kobayashiDistOn_horizontal_le
  let M : ℝ := 16 / 5 + C * (3 / 4) + (16 / 5) * Real.sqrt 2
  have hM_pos : 0 < M := by positivity
  refine ⟨M, hM_pos, fun k hk ↦ ?_⟩
  have hDk_pos : 0 < seqD k := seqD_pos k
  have hDk1_pos : 0 < seqD (k + 1) := seqD_pos (k + 1)
  have hRk_pos : 0 < seqR k := seqR_pos k
  have hAk_pos : 0 < seqA k := seqA_pos k
  let s₁ : ℝ := -u (seqA k : ℂ)
  let s₂ : ℝ := -u (seqA (k + 1) : ℂ)
  let t : ℝ := (8 / 5 : ℝ) * seqR k
  have hs₁_ge : (1 / 2 : ℝ) * seqD k ≤ s₁ := by linarith [u_seqA_le k]
  have hs₂_ge : (1 / 2 : ℝ) * seqD (k + 1) ≤ s₂ := by linarith [u_seqA_le (k + 1)]
  have hs₁_pos : 0 < s₁ := lt_of_lt_of_le (by positivity) hs₁_ge
  have hs₂_pos : 0 < s₂ := lt_of_lt_of_le (by positivity) hs₂_ge
  have ht_pos : 0 < t := by positivity
  have hts₂ : t ≤ s₂ := (eight_fifths_seqR_le_half_seqD_succ hk).trans hs₂_ge
  have hts₁ : t ≤ s₁ := by
    have h1 : (1 / 2 : ℝ) * seqD (k + 1) ≤ (1 / 2 : ℝ) * seqD k :=
      mul_le_mul_of_nonneg_left (seqD_succ_le k) (by norm_num)
    exact (eight_fifths_seqR_le_half_seqD_succ hk).trans (h1.trans hs₁_ge)
  have hr1 : Complex.kobayashiDistOn G (P k) (Real.exp (-t) • P k) ≤ (16 / 5 : ℝ) * seqD k := by
    have hrad := kobayashiDistOn_radial_le (a := (seqA k : ℂ)) rfl hs₁_pos ht_pos hts₁
    have hdiv : t / s₁ ≤ t / ((1 / 2 : ℝ) * seqD k) :=
      div_le_div_of_nonneg_left ht_pos.le (by positivity) hs₁_ge
    have heq : t / ((1 / 2 : ℝ) * seqD k) = (16 / 5 : ℝ) * seqD k := by
      dsimp only [t]
      rw [← seqD_sq k]
      field_simp [hDk_pos.ne']
      ring
    exact hrad.trans (hdiv.trans_eq heq)
  have hr2 : Complex.kobayashiDistOn G (Real.exp (-t) • P (k + 1)) (P (k + 1)) ≤
      (16 / 5 : ℝ) * Real.sqrt 2 * seqD k := by
    rw [Complex.kobayashiDistOn_comm]
    have hrad := kobayashiDistOn_radial_le (a := (seqA (k + 1) : ℂ)) rfl hs₂_pos ht_pos hts₂
    have hdiv : t / s₂ ≤ t / ((1 / 2 : ℝ) * seqD (k + 1)) :=
      div_le_div_of_nonneg_left ht_pos.le (by positivity) hs₂_ge
    have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have heq : t / ((1 / 2 : ℝ) * seqD (k + 1)) = (16 / 5 : ℝ) * Real.sqrt 2 * seqD k := by
      dsimp only [t]
      rw [← seqD_sq k, seqD_succ k]
      field_simp [hsqrt_ne, hDk_pos.ne']
      ring
    exact hrad.trans (hdiv.trans_eq heq)
  have hsub : Metric.ball (0 : ℂ) (seqR k) ⊆ {ζ : ℂ | u ζ < t} := by
    intro ζ hζ
    rw [mem_ball_zero_iff] at hζ
    rw [mem_ofPred_eq]
    have hu_le := u_le ζ
    have hmul : (4 / 5 : ℝ) * ‖ζ‖ < (4 / 5 : ℝ) * seqR k :=
      mul_lt_mul_of_pos_left hζ (by norm_num)
    have hlt : (4 / 5 : ℝ) * seqR k < t := by
      dsimp only [t]
      linarith
    linarith
  have hR_le_half : seqR k ≤ 1 / 2 := by
    rw [seqR_eq]
    calc
      (2 : ℝ)⁻¹ ^ (k + 1) ≤ (2 : ℝ)⁻¹ ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 2 := by norm_num
  have ha_norm : ‖(seqA k : ℂ)‖ ≤ seqR k / 2 := by
    rw [Complex.norm_of_nonneg hAk_pos.le, ← seqR_sq k, sq]
    nlinarith
  have hb_norm : ‖(seqA (k + 1) : ℂ)‖ ≤ seqR k / 2 := by
    rw [Complex.norm_of_nonneg (seqA_pos (k + 1)).le, seqA_succ k]
    have ha' : seqA k ≤ seqR k / 2 := by
      rw [← seqR_sq k, sq]
      nlinarith
    linarith
  have hhoriz : Complex.kobayashiDistOn G (Real.exp (-t) • P k) (Real.exp (-t) • P (k + 1)) ≤
      C * (3 / 4 : ℝ) * seqD k := by
    have hh := hC_horiz hRk_pos hsub ha_norm hb_norm
    change Complex.kobayashiDistOn G (Real.exp (-t) • P k) (Real.exp (-t) • P (k + 1)) ≤
      C * ‖(seqA k : ℂ) - (seqA (k + 1) : ℂ)‖ / seqR k at hh
    have hdiff_norm : ‖(seqA k : ℂ) - (seqA (k + 1) : ℂ)‖ = (3 / 4 : ℝ) * seqR k ^ 2 := by
      have hsub_eq : (seqA k : ℂ) - (seqA (k + 1) : ℂ) = (((3 / 4 : ℝ) * seqA k : ℝ) : ℂ) := by
        rw [seqA_succ k]
        push_cast
        ring
      rw [hsub_eq, Complex.norm_of_nonneg (mul_nonneg (by norm_num) hAk_pos.le), seqR_sq k]
    have hdiv_eq : C * ‖(seqA k : ℂ) - (seqA (k + 1) : ℂ)‖ / seqR k =
        C * (3 / 4 : ℝ) * seqD k ^ 2 := by
      rw [hdiff_norm, ← seqD_sq k]
      field_simp [hRk_pos.ne']
    have hD_sq_le : seqD k ^ 2 ≤ seqD k := by
      rw [sq]
      exact mul_le_of_le_one_right hDk_pos.le (seqD_le_one k)
    exact hh.trans
      (hdiv_eq ▸ mul_le_mul_of_nonneg_left hD_sq_le (mul_nonneg hC_pos.le (by norm_num)))
  have hscaled_mem : ∀ Z ∈ G, Real.exp (-t) • Z ∈ G := by
    intro Z hZ
    rw [mem_G_iff] at hZ ⊢
    rw [h_real_smul, abs_of_pos (Real.exp_pos (-t))]
    have hexp_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    calc
      Real.exp (-t) * h Z ≤ 1 * h Z := mul_le_mul_of_nonneg_right hexp_lt.le (h_nonneg Z)
      _ = h Z := one_mul _
      _ < 1 := hZ
  have hQ₁_mem : Real.exp (-t) • P k ∈ G := hscaled_mem (P k) (P_mem_G k)
  have hQ₂_mem : Real.exp (-t) • P (k + 1) ∈ G := hscaled_mem (P (k + 1)) (P_mem_G (k + 1))
  have hc1 := nonempty_kobayashiChain_of_balanced isOpen_G balanced_G ⟨0, zero_mem_G⟩
    (P_mem_G k) hQ₁_mem
  have hc2 := nonempty_kobayashiChain_of_balanced isOpen_G balanced_G ⟨0, zero_mem_G⟩
    hQ₁_mem hQ₂_mem
  have hc3 := nonempty_kobayashiChain_of_balanced isOpen_G balanced_G ⟨0, zero_mem_G⟩
    hQ₂_mem (P_mem_G (k + 1))
  have htri1 := Complex.kobayashiDistOn_triangle hc1 hc2
  have hc12 := nonempty_kobayashiChain_of_balanced isOpen_G balanced_G ⟨0, zero_mem_G⟩
    (P_mem_G k) hQ₂_mem
  have htri2 := Complex.kobayashiDistOn_triangle hc12 hc3
  calc
    Complex.kobayashiDistOn G (P k) (P (k + 1))
      ≤ Complex.kobayashiDistOn G (P k) (Real.exp (-t) • P (k + 1)) +
          Complex.kobayashiDistOn G (Real.exp (-t) • P (k + 1)) (P (k + 1)) := htri2
    _ ≤ (Complex.kobayashiDistOn G (P k) (Real.exp (-t) • P k) +
          Complex.kobayashiDistOn G (Real.exp (-t) • P k) (Real.exp (-t) • P (k + 1))) +
          Complex.kobayashiDistOn G (Real.exp (-t) • P (k + 1)) (P (k + 1)) :=
        add_le_add htri1 le_rfl
    _ ≤ (16 / 5 : ℝ) * seqD k + C * (3 / 4 : ℝ) * seqD k +
          (16 / 5 : ℝ) * Real.sqrt 2 * seqD k :=
        add_le_add (add_le_add hr1 hhoriz) hr2
    _ = M * seqD k := by
        dsimp only [M]
        ring

/-- The Kobayashi metric space `Complex.KobayashiDomain G` is not complete. -/
theorem not_completeSpace_kobayashiDomain_G
    (hG_open : IsOpen G) (hG_bal : Balanced ℂ G) (hG_bdd : Bornology.IsBounded G) :
    let _ : MetricSpace (Complex.KobayashiDomain G) :=
      kobayashiDomainMetricSpaceOfBalanced hG_open hG_bal hG_bdd
    ¬ CompleteSpace (Complex.KobayashiDomain G) := by
  intro _ hcomp
  have : CompleteSpace (Complex.KobayashiDomain G) := hcomp
  obtain ⟨M, hM_pos, hM_le⟩ := kobayashiDistOn_P_succ_le
  let x : ℕ → Complex.KobayashiDomain G :=
    fun j ↦ Complex.KobayashiDomain.ofSubtype ⟨P (j + 4), P_mem_G (j + 4)⟩
  have hx_cauchy : CauchySeq x := by
    refine cauchySeq_of_dist_succ_le_of_summable x (fun j ↦ M * seqD (j + 4))
      (fun j ↦ mul_nonneg hM_pos.le (seqD_pos (j + 4)).le)
      ((summable_seqD.comp_injective (fun a b hab ↦ by omega)).mul_left M) fun j ↦ ?_
    rw [kobayashiDomainMetricSpaceOfBalanced_dist_eq]
    exact hM_le (j + 4) (by omega)
  obtain ⟨y, hy_tend⟩ := cauchySeq_tendsto_of_complete hx_cauchy
  let e := kobayashiDomainHomeomorphSubtypeOfBalanced hG_open hG_bal hG_bdd
  have he_tend : Tendsto (fun j ↦ e (x j)) atTop (𝓝 (e y)) :=
    e.continuous.continuousAt.tendsto.comp hy_tend
  have hsub_tend : Tendsto (fun j ↦ (⟨P (j + 4), P_mem_G (j + 4)⟩ : {Z : Fin 2 → ℂ // Z ∈ G}))
      atTop (𝓝 y.toSubtype) := by
    simpa [e, x] using he_tend
  have hval_tend : Tendsto (fun j ↦ P (j + 4)) atTop (𝓝 y.val) :=
    continuous_subtype_val.continuousAt.tendsto.comp hsub_tend
  have hP_shift_tend : Tendsto (fun j ↦ P (j + 4)) atTop (𝓝 (![0, 1] : Fin 2 → ℂ)) :=
    tendsto_P.comp (tendsto_add_atTop_nat 4)
  have hy_eq : y.val = ![0, 1] := tendsto_nhds_unique hval_tend hP_shift_tend
  exact limit_not_mem_G (hy_eq ▸ y.property)

/-- The Kobayashi metric space `Complex.KobayashiDomain G` is not proper (not finitely compact). -/
theorem not_properSpace_kobayashiDomain_G
    (hG_open : IsOpen G) (hG_bal : Balanced ℂ G) (hG_bdd : Bornology.IsBounded G) :
    let _ : MetricSpace (Complex.KobayashiDomain G) :=
      kobayashiDomainMetricSpaceOfBalanced hG_open hG_bal hG_bdd
    ¬ ProperSpace (Complex.KobayashiDomain G) := by
  intro _ hprop
  have hcomp : CompleteSpace (Complex.KobayashiDomain G) := @complete_of_proper _ _ hprop
  exact not_completeSpace_kobayashiDomain_G hG_open hG_bal hG_bdd hcomp

/-- There exists a bounded connected balanced pseudoconvex domain of holomorphy `G ⊆ ℂ²` with
continuous Minkowski function whose Kobayashi metric space is neither complete nor proper. -/
theorem thm_main :
    ∃ G : Set (Fin 2 → ℂ),
      IsOpen G ∧
      IsConnected G ∧
      Bornology.IsBounded G ∧
      Balanced ℂ G ∧
      Complex.IsPseudoconvex G ∧
      Complex.IsDomainOfHolomorphy G ∧
      Continuous (gauge G) ∧
      (∀ (hG_open : IsOpen G) (hG_bal : Balanced ℂ G) (hG_bdd : Bornology.IsBounded G),
        let _ : MetricSpace (Complex.KobayashiDomain G) :=
          kobayashiDomainMetricSpaceOfBalanced hG_open hG_bal hG_bdd
        ¬ CompleteSpace (Complex.KobayashiDomain G) ∧
          ¬ ProperSpace (Complex.KobayashiDomain G)) :=
  ⟨G, isOpen_G, isConnected_G, isBounded_G, balanced_G, isPseudoconvex_G,
    isDomainOfHolomorphy_G, continuous_gauge_G, fun hG_open hG_bal hG_bdd ↦
      ⟨not_completeSpace_kobayashiDomain_G hG_open hG_bal hG_bdd,
        not_properSpace_kobayashiDomain_G hG_open hG_bal hG_bdd⟩⟩

end MainTheorem

end Papers.arxiv_2609_07697
