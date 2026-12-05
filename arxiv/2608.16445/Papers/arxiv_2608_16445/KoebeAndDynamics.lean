module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joanna Horbaczewska, Radosław Opoka,
   Łukasz Pawelec, "Dimension of the accumulation set of any hair for the exponential map",
   arXiv:2608.16445, https://arxiv.org/abs/2608.16445. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16445.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Set.Card
import TauCeti.Analysis.Complex.Conformal.Poincare.SchwarzPick
import TauCeti.Analysis.Complex.Conformal.Poincare.Topology

/-!
# Symbolic Itinerary Nonemptiness, Escaping Rays, and Bounded-Orbit Cardinality

This module proves the two dynamical pillars from Sections 1 and 3 of `arXiv:2608.16445`:

1. **Devaney--Krych / Schleicher--Zimmer Nonemptiness and Dimension Lower Bound** (Section 1):
   * `itineraryEscapingSet_nonempty_of_isExpBounded` and `itinerarySet_nonempty_iff_isExpBounded`:
     $\Lambda_{\mathbf{c}} \neq \emptyset$ if and only if $\mathbf{c}$ is exponentially bounded,
     and when so, $\Lambda_{\mathbf{c}}^{\infty}$ meets every vertical line $\mathrm{Re}(z)
     = t$ for sufficiently large $t \in \mathbb{R}$.
   * `one_le_dimH_itinerarySet`: for every exponentially bounded itinerary $\mathbf{c}$,
     $1 \le \dim_H(\Lambda_{\mathbf{c}})$.
2. **Bounded-Orbit Cardinality Bound** (Section 3, lines 172--175):
   * `ncard_itineraryBoundedSet_le_two`: for every itinerary $\mathbf{c}$, the bounded-orbit set
     $\Lambda_{\mathbf{c}}^{\mathrm{bd}}$ has at most $2$ points
     (`(itineraryBoundedSet c).ncard ≤ 2` and `(itineraryBoundedSet c).Finite`), hence
     $\dim_H(\Lambda_{\mathbf{c}}^{\mathrm{bd}}) = 0$ (`dimH_itineraryBoundedSet_eq_zero`), and
     every point of $\Lambda_{\mathbf{c}} \setminus \Lambda_{\mathbf{c}}^{\mathrm{bd}}$ has an
     unbounded orbit entering $H_M^+$ for every $M \ge 0$.

## Source correspondence

In `final.tex` (`arXiv:2608.16445`):

* Section 1 (lines 106--110, 127, 136--139): `itinerarySet_nonempty_iff_isExpBounded`,
  `one_le_dimH_itinerarySet`.
* Section 3 (lines 172--175, 199): `ncard_itineraryBoundedSet_le_two`,
  `dimH_itineraryBoundedSet_eq_zero`, `exists_iterExp_mem_closedRightHalfPlane_of_unbounded`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_16445

open Complex Metric Set Filter Topology
open scoped ENNReal NNReal

/-! ### Nonemptiness and Dimension Lower Bound for $\Lambda_{\mathbf{c}}$ -/

private noncomputable def escapeSeq (t₀ : ℝ) : ℕ → ℝ
  | 0 => t₀
  | n + 1 => (1 / 2 : ℝ) * Real.exp (escapeSeq t₀ n)

private lemma escapeSeq_ge_twenty {t₀ : ℝ} (ht : 20 ≤ t₀) (n : ℕ) : 20 ≤ escapeSeq t₀ n := by
  induction n with
  | zero => exact ht
  | succ n ih =>
    rw [escapeSeq]
    have hexp : (40 : ℝ) ≤ Real.exp (escapeSeq t₀ n) := by
      have h1 : escapeSeq t₀ n + 1 ≤ Real.exp (escapeSeq t₀ n) := Real.add_one_le_exp _
      have h2 : (21 : ℝ) ≤ Real.exp (escapeSeq t₀ n) := by linarith
      have h3 : Real.exp (escapeSeq t₀ n) =
          Real.exp (escapeSeq t₀ n - 1) * Real.exp 1 := by
        rw [← Real.exp_add, sub_add_cancel]
      have h4 : (20 : ℝ) ≤ Real.exp (escapeSeq t₀ n - 1) := by
        linarith [Real.add_one_le_exp (escapeSeq t₀ n - 1)]
      have h5 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [h3]
      nlinarith
    linarith

private lemma escapeSeq_add_two_le_succ {t₀ : ℝ} (ht : 20 ≤ t₀) (n : ℕ) :
    escapeSeq t₀ n + 2 ≤ escapeSeq t₀ (n + 1) := by
  rw [escapeSeq]
  have hn : 20 ≤ escapeSeq t₀ n := escapeSeq_ge_twenty ht n
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 : escapeSeq t₀ n - 1 ≤ Real.exp (escapeSeq t₀ n - 2) := by
    linarith [Real.add_one_le_exp (escapeSeq t₀ n - 2)]
  have h3 : Real.exp (escapeSeq t₀ n) =
      Real.exp (escapeSeq t₀ n - 2) * (Real.exp 1 * Real.exp 1) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  have h1sq : (4 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith
  have hprod : (escapeSeq t₀ n - 1) * 4 ≤
      Real.exp (escapeSeq t₀ n - 2) * (Real.exp 1 * Real.exp 1) := by nlinarith
  linarith

private lemma tendsto_escapeSeq_atTop {t₀ : ℝ} (ht : 20 ≤ t₀) :
    Filter.Tendsto (escapeSeq t₀) Filter.atTop Filter.atTop := by
  have hge : ∀ n : ℕ, t₀ + 2 * (n : ℝ) ≤ escapeSeq t₀ n := by
    intro n
    induction n with
    | zero => simp [escapeSeq]
    | succ n ih =>
      push_cast
      linarith [escapeSeq_add_two_le_succ ht n]
  refine tendsto_atTop_mono hge ?_
  exact tendsto_atTop_add_const_left Filter.atTop t₀
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))

private lemma iterRealExp_add_four_le_escapeSeq {x₀ t₀ : ℝ}
    (ht : max x₀ 10 + 10 ≤ t₀) (n : ℕ) :
    iterRealExp n x₀ + 4 ≤ escapeSeq t₀ n := by
  have ht20 : 20 ≤ t₀ := by linarith [le_max_right x₀ 10]
  induction n with
  | zero =>
    rw [iterRealExp_zero, escapeSeq]
    linarith [le_max_left x₀ 10]
  | succ n ih =>
    rw [iterRealExp_succ, escapeSeq]
    have hsn : 20 ≤ escapeSeq t₀ n := escapeSeq_ge_twenty ht20 n
    have hexp_le : Real.exp (iterRealExp n x₀) ≤ Real.exp (escapeSeq t₀ n - 4) :=
      Real.exp_le_exp.mpr (by linarith)
    have hsplit : Real.exp (escapeSeq t₀ n) = Real.exp (escapeSeq t₀ n - 4) * Real.exp 4 := by
      rw [← Real.exp_add, sub_add_cancel]
    have hexp4 : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    have hexp_sn : (20 : ℝ) ≤ Real.exp (escapeSeq t₀ n) := by
      linarith [Real.add_one_le_exp (escapeSeq t₀ n)]
    have hpart1 : Real.exp (iterRealExp n x₀) ≤ (1 / 5 : ℝ) * Real.exp (escapeSeq t₀ n) := by
      rw [hsplit]
      nlinarith [Real.exp_pos (escapeSeq t₀ n - 4)]
    linarith

private lemma cos_ge_half_of_abs_sub_le_pi_div_three {v : ℝ} {k : ℤ}
    (hv : |v - (2 * k : ℝ) * Real.pi| ≤ Real.pi / 3) :
    (1 / 2 : ℝ) ≤ Real.cos v := by
  let θ : ℝ := v - (2 * k : ℝ) * Real.pi
  have hv_eq : v = θ + (k : ℤ) * (2 * Real.pi) := by dsimp [θ]; ring
  rw [hv_eq, Real.cos_add_int_mul_two_pi]
  have hcos_eq : Real.cos θ = Real.cos |θ| := (Real.cos_abs θ).symm
  rw [hcos_eq]
  have hcos_ge : Real.cos (Real.pi / 3) ≤ Real.cos |θ| :=
    Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg θ, by linarith [hv, Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hv
  simpa [Real.cos_pi_div_three] using hcos_ge

private lemma sin_lower_of_eq_add_pi_div_three {v : ℝ} {k : ℤ}
    (hv : v = (2 * k : ℝ) * Real.pi + Real.pi / 3) :
    (3 / 4 : ℝ) ≤ Real.sin v := by
  have hv_eq : v = Real.pi / 3 + (k : ℤ) * (2 * Real.pi) := by rw [hv]; ring
  rw [hv_eq, Real.sin_add_int_mul_two_pi, Real.sin_pi_div_three]
  have h3 : (3 / 2 : ℝ) ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  linarith

private lemma sin_upper_of_eq_sub_pi_div_three {v : ℝ} {k : ℤ}
    (hv : v = (2 * k : ℝ) * Real.pi - Real.pi / 3) :
    Real.sin v ≤ -(3 / 4 : ℝ) := by
  have hv_eq : v = -(Real.pi / 3) + (k : ℤ) * (2 * Real.pi) := by rw [hv]; ring
  rw [hv_eq, Real.sin_add_int_mul_two_pi, Real.sin_neg, Real.sin_pi_div_three]
  have h3 : (3 / 2 : ℝ) ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  linarith

private noncomputable def orbitCurve (t₀ : ℝ) (n : ℕ) (y : ℝ) : ℂ := iterExp n ⟨t₀, y⟩

private lemma continuous_orbitCurve (t₀ : ℝ) (n : ℕ) : Continuous (orbitCurve t₀ n) :=
  (differentiable_iterExp n).continuous.comp
    (((continuous_const : Continuous fun _ : ℝ ↦ (t₀ : ℂ)).add
      (Complex.continuous_ofReal.mul
        (continuous_const : Continuous fun _ : ℝ ↦ Complex.I))).congr fun _ ↦
      Complex.ext (by simp) (by simp))

private structure NestedBandState (c : Itinerary) (t₀ : ℝ) (n : ℕ) where
  lo : ℝ
  hi : ℝ
  lt : lo < hi
  re_ge : ∀ y ∈ Set.Icc lo hi, escapeSeq t₀ n ≤ (orbitCurve t₀ n y).re
  im_mem : ∀ y ∈ Set.Icc lo hi,
    (orbitCurve t₀ n y).im ∈ Set.Icc ((2 * c n : ℝ) * Real.pi - Real.pi / 3)
      ((2 * c n : ℝ) * Real.pi + Real.pi / 3)
  im_lo : (orbitCurve t₀ n lo).im = (2 * c n : ℝ) * Real.pi - Real.pi / 3
  im_hi : (orbitCurve t₀ n hi).im = (2 * c n : ℝ) * Real.pi + Real.pi / 3

private noncomputable def nextNestedBand {c : Itinerary} {x₀ t₀ : ℝ}
    (hc : ∀ n : ℕ, 2 * Real.pi * |(c n : ℝ)| ≤ iterRealExp n x₀)
    (ht : max x₀ 10 + 10 ≤ t₀) (n : ℕ) (st : NestedBandState c t₀ n) :
    {st' : NestedBandState c t₀ (n + 1) // Set.Icc st'.lo st'.hi ⊆ Set.Icc st.lo st.hi} := by
  have ht20 : 20 ≤ t₀ := by linarith [le_max_right x₀ 10]
  let v : ℝ → ℝ := fun y ↦ (orbitCurve t₀ (n + 1) y).im
  have hv_cont : Continuous v := Complex.continuous_im.comp (continuous_orbitCurve t₀ (n + 1))
  let A : ℝ := (2 * c (n + 1) : ℝ) * Real.pi - Real.pi / 3
  let B : ℝ := (2 * c (n + 1) : ℝ) * Real.pi + Real.pi / 3
  have hAB : A < B := by dsimp [A, B]; linarith [Real.pi_pos]
  have hbound : max |A| |B| ≤ (1 / 2 : ℝ) * Real.exp (escapeSeq t₀ n) := by
    have hcn := hc (n + 1)
    have hseq := iterRealExp_add_four_le_escapeSeq ht (n + 1)
    rw [escapeSeq] at hseq
    have hpi4 : Real.pi / 3 ≤ 2 := by linarith [Real.pi_lt_four]
    have hmul_abs : |(2 * (c (n + 1) : ℝ)) * Real.pi| = 2 * Real.pi * |(c (n + 1) : ℝ)| := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]; ring
    have hA : |A| ≤ 2 * Real.pi * |(c (n + 1) : ℝ)| + Real.pi / 3 := by
      dsimp [A]
      calc |(2 * (c (n + 1) : ℝ)) * Real.pi - Real.pi / 3|
          ≤ |(2 * (c (n + 1) : ℝ)) * Real.pi| + |Real.pi / 3| := abs_sub _ _
        _ = 2 * Real.pi * |(c (n + 1) : ℝ)| + Real.pi / 3 := by
            rw [hmul_abs, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 3)]
    have hB : |B| ≤ 2 * Real.pi * |(c (n + 1) : ℝ)| + Real.pi / 3 := by
      dsimp [B]
      calc |(2 * (c (n + 1) : ℝ)) * Real.pi + Real.pi / 3|
          ≤ |(2 * (c (n + 1) : ℝ)) * Real.pi| + |Real.pi / 3| := abs_add_le _ _
        _ = 2 * Real.pi * |(c (n + 1) : ℝ)| + Real.pi / 3 := by
            rw [hmul_abs, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 3)]
    exact max_le (by linarith) (by linarith)
  have hv_lo : v st.lo < A := by
    have hre := st.re_ge st.lo (left_mem_Icc.mpr st.lt.le)
    have hsin := sin_upper_of_eq_sub_pi_div_three st.im_lo
    have hv_eq : v st.lo =
        Real.exp (orbitCurve t₀ n st.lo).re * Real.sin (orbitCurve t₀ n st.lo).im := by
      simp [v, orbitCurve, iterExp_succ, Complex.exp_im]
    have hle1 : v st.lo ≤ -(3 / 4 : ℝ) * Real.exp (escapeSeq t₀ n) := by
      rw [hv_eq]; nlinarith [Real.exp_le_exp.mpr hre, (Real.exp_pos (escapeSeq t₀ n)).le]
    have hA_ge : -(1 / 2 : ℝ) * Real.exp (escapeSeq t₀ n) ≤ A := by
      linarith [(abs_le.mp ((le_max_left |A| |B|).trans hbound)).1]
    linarith [Real.exp_pos (escapeSeq t₀ n)]
  have hv_hi : B < v st.hi := by
    have hre := st.re_ge st.hi (right_mem_Icc.mpr st.lt.le)
    have hsin := sin_lower_of_eq_add_pi_div_three st.im_hi
    have hv_eq : v st.hi =
        Real.exp (orbitCurve t₀ n st.hi).re * Real.sin (orbitCurve t₀ n st.hi).im := by
      simp [v, orbitCurve, iterExp_succ, Complex.exp_im]
    have hge1 : (3 / 4 : ℝ) * Real.exp (escapeSeq t₀ n) ≤ v st.hi := by
      rw [hv_eq]; nlinarith [Real.exp_le_exp.mpr hre, (Real.exp_pos (escapeSeq t₀ n)).le]
    have hB_le : B ≤ (1 / 2 : ℝ) * Real.exp (escapeSeq t₀ n) :=
      (abs_le.mp ((le_max_right |A| |B|).trans hbound)).2
    linarith [Real.exp_pos (escapeSeq t₀ n)]
  let S₁ : Set ℝ := {y ∈ Set.Icc st.lo st.hi | v y ≤ A}
  have hS₁_ne : S₁.Nonempty := ⟨st.lo, left_mem_Icc.mpr st.lt.le, hv_lo.le⟩
  have hS₁_bdd : BddAbove S₁ := ⟨st.hi, fun _ hy ↦ hy.1.2⟩
  have hS₁_closed : IsClosed S₁ := isClosed_Icc.inter (isClosed_Iic.preimage hv_cont)
  let lo' : ℝ := sSup S₁
  have hlo'_mem : lo' ∈ S₁ := hS₁_closed.csSup_mem hS₁_ne hS₁_bdd
  have hv_lo'_eq : v lo' = A := by
    refine le_antisymm hlo'_mem.2 ?_
    by_contra hlt_A
    push Not at hlt_A
    have hlo'_lt_hi : lo' < st.hi := lt_of_le_of_ne hlo'_mem.1.2 fun heq ↦ by
      rw [heq] at hlt_A; linarith
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hv_cont.continuousAt
      (A - v lo') (by linarith)
    let y' : ℝ := min st.hi (lo' + δ / 2)
    have hy'_gt : lo' < y' := lt_min hlo'_lt_hi (by linarith)
    have hy'_dist : dist y' lo' < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy'_gt)]
      linarith [min_le_right st.hi (lo' + δ / 2)]
    have hvy' : v y' ≤ A := by
      have hd := hδ_ball hy'_dist
      rw [Real.dist_eq, abs_lt] at hd; linarith
    have hy'_le_sup : y' ≤ lo' :=
      le_csSup hS₁_bdd ⟨⟨hlo'_mem.1.1.trans hy'_gt.le, min_le_left _ _⟩, hvy'⟩
    linarith
  have hlo'_lt_hi : lo' < st.hi := lt_of_le_of_ne hlo'_mem.1.2 fun heq ↦ by
    rw [heq] at hv_lo'_eq; linarith
  let S₂ : Set ℝ := {y ∈ Set.Icc lo' st.hi | B ≤ v y}
  have hS₂_ne : S₂.Nonempty := ⟨st.hi, right_mem_Icc.mpr hlo'_lt_hi.le, hv_hi.le⟩
  have hS₂_bdd : BddBelow S₂ := ⟨lo', fun _ hy ↦ hy.1.1⟩
  have hS₂_closed : IsClosed S₂ := isClosed_Icc.inter (isClosed_Ici.preimage hv_cont)
  let hi' : ℝ := sInf S₂
  have hhi'_mem : hi' ∈ S₂ := hS₂_closed.csInf_mem hS₂_ne hS₂_bdd
  have hv_hi'_eq : v hi' = B := by
    refine le_antisymm ?_ hhi'_mem.2
    by_contra hgt_B
    push Not at hgt_B
    have hlo'_lt_hi' : lo' < hi' := lt_of_le_of_ne hhi'_mem.1.1 fun heq ↦ by
      rw [← heq] at hgt_B; linarith
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hv_cont.continuousAt
      (v hi' - B) (by linarith)
    let y' : ℝ := max lo' (hi' - δ / 2)
    have hy'_lt : y' < hi' := max_lt hlo'_lt_hi' (by linarith)
    have hy'_dist : dist y' hi' < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy'_lt), neg_sub]
      linarith [le_max_right lo' (hi' - δ / 2)]
    have hvy' : B ≤ v y' := by
      have hd := hδ_ball hy'_dist
      rw [Real.dist_eq, abs_lt] at hd; linarith
    have hinf_le_y' : hi' ≤ y' :=
      csInf_le hS₂_bdd ⟨⟨le_max_left _ _, hy'_lt.le.trans hhi'_mem.1.2⟩, hvy'⟩
    linarith
  have hlt' : lo' < hi' := lt_of_le_of_ne hhi'_mem.1.1 fun heq ↦ by
    rw [← heq, hv_lo'_eq] at hv_hi'_eq; linarith
  have hsub' : Set.Icc lo' hi' ⊆ Set.Icc st.lo st.hi :=
    Set.Icc_subset_Icc hlo'_mem.1.1 hhi'_mem.1.2
  have hre' : ∀ y ∈ Set.Icc lo' hi', escapeSeq t₀ (n + 1) ≤ (orbitCurve t₀ (n + 1) y).re := by
    intro y hy
    have hy_st := hsub' hy
    have hre_n := st.re_ge y hy_st
    have him_n := st.im_mem y hy_st
    have hcos : (1 / 2 : ℝ) ≤ Real.cos (orbitCurve t₀ n y).im :=
      cos_ge_half_of_abs_sub_le_pi_div_three (k := c n)
        (abs_sub_le_iff.mpr ⟨by linarith [him_n.2], by linarith [him_n.1]⟩)
    rw [escapeSeq, show (orbitCurve t₀ (n + 1) y).re =
        Real.exp (orbitCurve t₀ n y).re * Real.cos (orbitCurve t₀ n y).im by
      simp [orbitCurve, iterExp_succ, Complex.exp_re]]
    nlinarith [Real.exp_le_exp.mpr hre_n, (Real.exp_pos (escapeSeq t₀ n)).le]
  have him' : ∀ y ∈ Set.Icc lo' hi', (orbitCurve t₀ (n + 1) y).im ∈ Set.Icc A B := by
    intro y hy
    rcases hy with ⟨hy1, hy2⟩
    constructor
    · by_contra hlt_A
      push Not at hlt_A
      have hy_le : y ≤ lo' := le_csSup hS₁_bdd ⟨hsub' ⟨hy1, hy2⟩, show v y ≤ A from hlt_A.le⟩
      have hv_eq : v y = A := by rw [le_antisymm hy_le hy1, hv_lo'_eq]
      exact absurd hlt_A (not_lt.mpr hv_eq.ge)
    · by_contra hgt_B
      push Not at hgt_B
      have hhi'_le : hi' ≤ y :=
        csInf_le hS₂_bdd ⟨⟨hy1, (hsub' ⟨hy1, hy2⟩).2⟩, show B ≤ v y from hgt_B.le⟩
      have hv_eq : v y = B := by rw [le_antisymm hy2 hhi'_le, hv_hi'_eq]
      exact absurd hgt_B (not_lt.mpr hv_eq.le)
  exact ⟨⟨lo', hi', hlt', hre', him', hv_lo'_eq, hv_hi'_eq⟩, hsub'⟩

/-- If $\mathbf{c}$ is exponentially bounded, then for every sufficiently large
$t_0 \in \mathbb{R}$, there exists $y \in \mathbb{R}$ such that
$t_0 + i y \in \Lambda_{\mathbf{c}}^{\infty}$. -/
theorem exists_mem_itineraryEscapingSet_re_eq {c : Itinerary} (hc : IsExpBounded c) :
    ∃ R₀ : ℝ, ∀ t₀ ≥ R₀, ∃ y : ℝ, (⟨t₀, y⟩ : ℂ) ∈ itineraryEscapingSet c := by
  obtain ⟨x₀, hx₀⟩ := (isExpBounded_iff_isDevaneyKrychBounded c).mp hc
  refine ⟨max x₀ 10 + 10, fun t₀ ht₀ ↦ ?_⟩
  have ht20 : 20 ≤ t₀ := by linarith [le_max_right x₀ 10]
  let st₀ : NestedBandState c t₀ 0 := {
    lo := (2 * c 0 : ℝ) * Real.pi - Real.pi / 3
    hi := (2 * c 0 : ℝ) * Real.pi + Real.pi / 3
    lt := by linarith [Real.pi_pos]
    re_ge := fun y _ ↦ by simp [orbitCurve, escapeSeq]
    im_mem := fun y hy ↦ by simpa [orbitCurve] using hy
    im_lo := by simp [orbitCurve]
    im_hi := by simp [orbitCurve] }
  let seq : (n : ℕ) → NestedBandState c t₀ n :=
    Nat.rec st₀ (fun n st ↦ (nextNestedBand hx₀ ht₀ n st).1)
  have hsub : ∀ n : ℕ, Set.Icc (seq (n + 1)).lo (seq (n + 1)).hi ⊆
      Set.Icc (seq n).lo (seq n).hi :=
    fun n ↦ (nextNestedBand hx₀ ht₀ n (seq n)).2
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n ↦ Set.Icc (seq n).lo (seq n).hi) hsub
    (fun n ↦ ⟨(seq n).lo, left_mem_Icc.mpr (seq n).lt.le⟩)
    isCompact_Icc (fun _ ↦ isClosed_Icc)
  rw [Set.mem_iInter] at hy
  refine ⟨y, ?_, ?_⟩
  · intro n
    rw [mem_strip_iff]
    have him := (seq n).im_mem y (hy n)
    dsimp [orbitCurve] at him
    have him1 := him.1
    have him2 := him.2
    push_cast
    ring_nf at him1 him2 ⊢
    constructor <;> linarith [Real.pi_pos]
  · refine tendsto_atTop_mono (fun n ↦ ?_) (tendsto_escapeSeq_atTop ht20)
    have hre := (seq n).re_ge y (hy n)
    exact hre.trans (Complex.re_le_norm _)

theorem itineraryEscapingSet_nonempty_of_isExpBounded {c : Itinerary} (hc : IsExpBounded c) :
    (itineraryEscapingSet c).Nonempty := by
  obtain ⟨R₀, hR₀⟩ := exists_mem_itineraryEscapingSet_re_eq hc
  obtain ⟨y, hy⟩ := hR₀ R₀ le_rfl
  exact ⟨⟨R₀, y⟩, hy⟩

theorem isExpBounded_of_itinerarySet_nonempty {c : Itinerary}
    (hne : (itinerarySet c).Nonempty) : IsExpBounded c := by
  rw [isExpBounded_iff_isDevaneyKrychBounded]
  obtain ⟨z, hz⟩ := hne
  let x₀ : ℝ := max (‖z‖ + Real.pi) 6
  refine ⟨x₀, fun n ↦ ?_⟩
  have hge6 : ∀ k : ℕ, 6 ≤ iterRealExp k x₀ := by
    intro k
    induction k with
    | zero => exact le_max_right _ _
    | succ k ih =>
      rw [iterRealExp_succ]
      linarith [Real.add_one_le_exp (iterRealExp k x₀)]
  have hnorm : ‖iterExp n z‖ + Real.pi ≤ iterRealExp n x₀ := by
    induction n with
    | zero =>
      rw [iterExp_zero, iterRealExp_zero]
      exact le_max_left _ _
    | succ n ih =>
      rw [iterExp_succ, iterRealExp_succ, Complex.norm_exp]
      have hre_le : (iterExp n z).re ≤ ‖iterExp n z‖ := Complex.re_le_norm _
      have hexp1 : Real.exp (iterRealExp n x₀) =
          Real.exp (iterRealExp n x₀ - Real.pi) * Real.exp Real.pi := by
        rw [← Real.exp_add, sub_add_cancel]
      have hpi2 : (2 : ℝ) ≤ Real.exp Real.pi := by
        linarith [Real.add_one_le_exp Real.pi, Real.two_le_pi]
      have hge_2pi : 2 * Real.pi ≤ Real.exp (iterRealExp n x₀) := by
        linarith [Real.add_one_le_exp (iterRealExp n x₀), hge6 n, Real.pi_lt_d2]
      have hexp_mon : Real.exp (iterExp n z).re ≤ Real.exp (iterRealExp n x₀ - Real.pi) :=
        Real.exp_le_exp.mpr (by linarith)
      have hmul : 2 * Real.exp (iterExp n z).re ≤
          Real.exp (iterRealExp n x₀ - Real.pi) * Real.exp Real.pi := by
        nlinarith [Real.exp_pos (iterExp n z).re]
      linarith
  have hstrip := hz n
  rw [mem_strip_iff] at hstrip
  push_cast at hstrip
  have him_abs : |(iterExp n z).im| ≤ ‖iterExp n z‖ := Complex.abs_im_le_norm _
  rcases le_total 0 (c n) with hc0 | hc0
  · have hc_nonneg : (0 : ℝ) ≤ c n := by exact_mod_cast hc0
    rw [abs_of_nonneg hc_nonneg]
    have hs1 : 2 * Real.pi * (c n : ℝ) - Real.pi < (iterExp n z).im := by linarith [hstrip.1]
    linarith [le_abs_self (iterExp n z).im]
  · have hc_nonpos : (c n : ℝ) ≤ 0 := by exact_mod_cast hc0
    rw [abs_of_nonpos hc_nonpos]
    have hs2 : (iterExp n z).im ≤ 2 * Real.pi * (c n : ℝ) + Real.pi := by linarith [hstrip.2]
    linarith [neg_le_abs (iterExp n z).im]

/-- **Devaney--Krych / Schleicher--Zimmer Nonemptiness Characterization**: $\Lambda_{\mathbf{c}}$
is nonempty if and only if $\mathbf{c}$ is exponentially bounded. -/
theorem itinerarySet_nonempty_iff_isExpBounded (c : Itinerary) :
    (itinerarySet c).Nonempty ↔ IsExpBounded c :=
  ⟨isExpBounded_of_itinerarySet_nonempty,
    fun hc ↦ (itineraryEscapingSet_nonempty_of_isExpBounded hc).mono
      (itineraryEscapingSet_subset c)⟩

/-- Whenever $\mathbf{c}$ is exponentially bounded, $1 \le \dim_H(\Lambda_{\mathbf{c}})$. -/
theorem one_le_dimH_itinerarySet {c : Itinerary} (hc : IsExpBounded c) :
    (1 : ℝ≥0∞) ≤ dimH (itinerarySet c) := by
  obtain ⟨R₀, hR₀⟩ := exists_mem_itineraryEscapingSet_re_eq hc
  have hIci_sub : Set.Ici R₀ ⊆ Complex.re '' itinerarySet c := by
    intro t ht
    obtain ⟨y, hy⟩ := hR₀ t ht
    exact ⟨⟨t, y⟩, hy.1, rfl⟩
  have h1_le_Ici : (1 : ℝ≥0∞) ≤ dimH (Set.Ici R₀) := by
    have hint : (interior (Set.Ici R₀)).Nonempty :=
      ⟨R₀ + 1, by rw [interior_Ici]; simp⟩
    have hdim := Real.dimH_of_nonempty_interior hint
    simpa using hdim.ge
  have hIci_le_img : dimH (Set.Ici R₀) ≤ dimH (Complex.re '' itinerarySet c) :=
    dimH_mono hIci_sub
  have hlip : LipschitzWith 1 Complex.re :=
    LipschitzWith.of_dist_le_mul fun z w ↦ by
      simpa [Real.dist_eq, Complex.dist_eq] using Complex.abs_re_le_norm (z - w)
  have himg_le : dimH (Complex.re '' itinerarySet c) ≤ dimH (itinerarySet c) := by
    simpa using hlip.dimH_image_le (itinerarySet c)
  exact h1_le_Ici.trans (hIci_le_img.trans himg_le)

/-! ### Bounded-Orbit Cardinality Bound (`#Λ_c^bd ≤ 2`) -/

private lemma real_escapes_atTop (x : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ iterRealExp n x) Filter.atTop Filter.atTop := by
  have hstep : ∀ n : ℕ, x + (n : ℝ) ≤ iterRealExp n x := by
    intro n
    induction n with
    | zero => simp [iterRealExp_def]
    | succ n ih =>
      rw [iterRealExp_succ]
      push_cast
      linarith [Real.add_one_le_exp (iterRealExp n x)]
  exact tendsto_atTop_mono hstep (tendsto_atTop_add_const_left Filter.atTop x
    tendsto_natCast_atTop_atTop)

private lemma exists_im_pos_lower_of_bounded {c : Itinerary} {z : ℂ}
    (hz : z ∈ itineraryBoundedSet c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, δ ≤ |(iterExp n z).im| := by
  obtain ⟨R, hR⟩ := hz.2.exists_norm_le
  obtain ⟨M, hM⟩ := (Filter.tendsto_atTop.mp (real_escapes_atTop (-R)) (R + 1)).exists
  let F : Set ℂ := Metric.closedBall (0 : ℂ) R ∩ {w : ℂ | (iterExp M w).re ≤ R}
  have hF_compact : IsCompact F :=
    (isCompact_closedBall (0 : ℂ) R).inter_right
      (isClosed_le (Complex.continuous_re.comp (differentiable_iterExp M).continuous)
        continuous_const)
  have hF_ne : F.Nonempty :=
    ⟨z, by simpa [Metric.mem_closedBall, dist_zero_right] using hR z ⟨0, rfl⟩,
      (Complex.re_le_norm _).trans (hR (iterExp M z) ⟨M, rfl⟩)⟩
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
    hF_compact.exists_isMinOn hF_ne (continuous_abs.comp Complex.continuous_im).continuousOn
  have hw₀_im_ne : w₀.im ≠ 0 := by
    intro him
    have hw₀_real : w₀ = (w₀.re : ℂ) := Complex.ext rfl him
    have hw₀_norm : ‖w₀‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hw₀_mem.1
    have hnegR_le : -R ≤ w₀.re := (abs_le.mp ((Complex.abs_re_le_norm w₀).trans hw₀_norm)).1
    have hre_le : iterRealExp M (-R) ≤ (iterExp M w₀).re := by
      rw [hw₀_real, iterExp_ofReal, Complex.ofReal_re]
      exact iterRealExp_mono M hnegR_le
    have hw₀_re : (iterExp M w₀).re ≤ R := hw₀_mem.2
    linarith
  refine ⟨|w₀.im|, abs_pos.mpr hw₀_im_ne, fun n ↦ hw₀_min ⟨?_, ?_⟩⟩
  · simpa [Metric.mem_closedBall, dist_zero_right] using hR (iterExp n z) ⟨n, rfl⟩
  · rw [Set.mem_ofPred_eq, ← iterExp_add]
    exact (Complex.re_le_norm _).trans (hR (iterExp (M + n) z) ⟨M + n, rfl⟩)

private lemma iterExp_im_ne_zero_of_mem_itineraryBoundedSet {c : Itinerary} {z : ℂ}
    (hz : z ∈ itineraryBoundedSet c) (n : ℕ) : (iterExp n z).im ≠ 0 := by
  obtain ⟨δ, hδ, hlow⟩ := exists_im_pos_lower_of_bounded hz
  exact abs_pos.mp (lt_of_lt_of_le hδ (hlow n))

private noncomputable def imSign (w : ℂ) : Bool := by
  classical
  exact decide (0 < w.im)

private lemma imSign_true_iff {w : ℂ} : imSign w = true ↔ 0 < w.im := by
  classical
  simp [imSign]

private lemma imSign_false_iff {w : ℂ} (hw : w.im ≠ 0) : imSign w = false ↔ w.im < 0 := by
  classical
  simp only [imSign, decide_eq_false_iff_not, not_lt]
  exact ⟨fun h ↦ lt_of_le_of_ne h hw, fun h ↦ h.le⟩

private lemma imSign_eq_true_of_strip_pos {k : ℤ} {w : ℂ} (hw : w ∈ strip k) (hk : 1 ≤ k) :
    imSign w = true := by
  rw [imSign_true_iff]
  rw [mem_strip_iff] at hw
  have h1 : (1 : ℝ) ≤ (2 * k - 1 : ℤ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ 2 * k - 1)
  nlinarith [Real.pi_pos, hw.1]

private lemma imSign_eq_false_of_strip_neg {k : ℤ} {w : ℂ} (hw : w ∈ strip k)
    (him : w.im ≠ 0) (hk : k ≤ -1) : imSign w = false := by
  rw [imSign_false_iff him]
  rw [mem_strip_iff] at hw
  have h1 : ((2 * k + 1 : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : 2 * k + 1 ≤ -1)
  nlinarith [Real.pi_pos, hw.2]

private lemma imSign_step_eq_of_eq_zero {c : Itinerary} {z : ℂ}
    (hz : z ∈ itineraryBoundedSet c) {m : ℕ} (hm : c m = 0) :
    imSign (iterExp m z) = imSign (iterExp (m + 1) z) := by
  have him_m : (iterExp m z).im ≠ 0 := iterExp_im_ne_zero_of_mem_itineraryBoundedSet hz m
  have him_next : (iterExp (m + 1) z).im ≠ 0 :=
    iterExp_im_ne_zero_of_mem_itineraryBoundedSet hz (m + 1)
  have hs := hz.1 m
  rw [hm, mem_strip_iff] at hs
  push_cast at hs
  have hlt_pi : (iterExp m z).im < Real.pi := by
    refine lt_of_le_of_ne (by linarith [hs.2]) fun heq ↦ him_next ?_
    rw [iterExp_succ, Complex.exp_im, heq, Real.sin_pi, mul_zero]
  rw [iterExp_succ]
  rcases lt_or_gt_of_ne him_m with hneg | hpos
  · have hb1 : imSign (iterExp m z) = false := (imSign_false_iff him_m).mpr hneg
    have hsin : Real.sin (iterExp m z).im < 0 := by
      have h1 : Real.sin (-(iterExp m z).im) > 0 :=
        Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hneg) (by linarith [hs.1])
      rw [Real.sin_neg] at h1
      linarith
    have hneg2 : (Complex.exp (iterExp m z)).im < 0 := by
      rw [Complex.exp_im]
      exact mul_neg_of_pos_of_neg (Real.exp_pos _) hsin
    rw [hb1, Eq.comm, imSign_false_iff (by simpa [iterExp_succ] using him_next)]
    exact hneg2
  · have hb1 : imSign (iterExp m z) = true := imSign_true_iff.mpr hpos
    have hsin : 0 < Real.sin (iterExp m z).im := Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi
    have hpos2 : 0 < (Complex.exp (iterExp m z)).im := by
      rw [Complex.exp_im]
      exact mul_pos (Real.exp_pos _) hsin
    rw [hb1, Eq.comm, imSign_true_iff]
    exact hpos2

private lemma exists_pair_forall_imSign_eq {c : Itinerary} {z₁ z₂ z₃ : ℂ}
    (hz₁ : z₁ ∈ itineraryBoundedSet c) (hz₂ : z₂ ∈ itineraryBoundedSet c)
    (hz₃ : z₃ ∈ itineraryBoundedSet c) :
    (∀ n : ℕ, imSign (iterExp n z₁) = imSign (iterExp n z₂)) ∨
    (∀ n : ℕ, imSign (iterExp n z₂) = imSign (iterExp n z₃)) ∨
    (∀ n : ℕ, imSign (iterExp n z₁) = imSign (iterExp n z₃)) := by
  by_contra hnot
  simp only [not_or, not_forall] at hnot
  rcases hnot with ⟨⟨m12, hm12⟩, ⟨m23, hm23⟩, ⟨m13, hm13⟩⟩
  have hprop : ∀ u v : ℂ, u ∈ itineraryBoundedSet c → v ∈ itineraryBoundedSet c →
      ∀ m : ℕ, imSign (iterExp m u) ≠ imSign (iterExp m v) →
      ∀ d : ℕ, imSign (iterExp (m + d) u) ≠ imSign (iterExp (m + d) v) := by
    intro u v hu hv m hm d
    induction d with
    | zero => simpa using hm
    | succ d ih =>
      have hne_md : imSign (iterExp (m + d) u) ≠ imSign (iterExp (m + d) v) := ih
      have hcm0 : c (m + d) = 0 := by
        by_contra hc_ne
        rcases lt_or_gt_of_ne hc_ne with hlt | hgt
        · have h1 := imSign_eq_false_of_strip_neg (hu.1 (m + d))
            (iterExp_im_ne_zero_of_mem_itineraryBoundedSet hu (m + d)) (by omega)
          have h2 := imSign_eq_false_of_strip_neg (hv.1 (m + d))
            (iterExp_im_ne_zero_of_mem_itineraryBoundedSet hv (m + d)) (by omega)
          exact hne_md (h1.trans h2.symm)
        · have h1 := imSign_eq_true_of_strip_pos (hu.1 (m + d)) (by omega)
          have h2 := imSign_eq_true_of_strip_pos (hv.1 (m + d)) (by omega)
          exact hne_md (h1.trans h2.symm)
      rw [← add_assoc, ← imSign_step_eq_of_eq_zero hu hcm0, ← imSign_step_eq_of_eq_zero hv hcm0]
      exact hne_md
  let M : ℕ := max m12 (max m23 m13)
  have h12 : imSign (iterExp M z₁) ≠ imSign (iterExp M z₂) := by
    have := hprop z₁ z₂ hz₁ hz₂ m12 hm12 (M - m12)
    rwa [Nat.add_sub_cancel' (le_max_left _ _)] at this
  have h23 : imSign (iterExp M z₂) ≠ imSign (iterExp M z₃) := by
    have := hprop z₂ z₃ hz₂ hz₃ m23 hm23 (M - m23)
    rwa [Nat.add_sub_cancel' ((le_max_left _ _).trans (le_max_right _ _))] at this
  have h13 : imSign (iterExp M z₁) ≠ imSign (iterExp M z₃) := by
    have := hprop z₁ z₃ hz₁ hz₃ m13 hm13 (M - m13)
    rwa [Nat.add_sub_cancel' ((le_max_right _ _).trans (le_max_right _ _))] at this
  cases h1 : imSign (iterExp M z₁) <;> cases h2 : imSign (iterExp M z₂) <;>
    cases h3 : imSign (iterExp M z₃) <;> simp_all

private noncomputable def cayleyUpper (z : ℂ) : ℂ :=
  Complex.I * (1 + z) / (1 - z)

private noncomputable def cayleyUpperInv (w : ℂ) : ℂ :=
  (w - Complex.I) / (w + Complex.I)

private noncomputable def cayleyRight (z : ℂ) : ℂ :=
  -Complex.I * cayleyUpper z

private noncomputable def cayleyRightInv (w : ℂ) : ℂ :=
  cayleyUpperInv (Complex.I * w)

private lemma cayley_one_sub_ne {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 - z ≠ 0 := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  intro h0
  have : z = 1 := (sub_eq_zero.mp h0).symm
  rw [this, norm_one] at hz
  linarith

private lemma cayley_add_I_ne {w : ℂ} (hw : 0 < w.im) : w + Complex.I ≠ 0 := by
  intro h0
  have : (w + Complex.I).im = 0 := by rw [h0, Complex.zero_im]
  simp at this
  linarith

private lemma cayleyUpper_im_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (cayleyUpper z).im := by
  have hnorm_sq : ‖z‖ ^ 2 < 1 := by
    rw [Metric.mem_ball, dist_zero_right] at hz
    nlinarith [norm_nonneg z]
  have hden : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.mpr (cayley_one_sub_ne hz)
  have him : (cayleyUpper z).im = (1 - (z.re ^ 2 + z.im ^ 2)) / Complex.normSq (1 - z) := by
    rw [cayleyUpper, Complex.div_im, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    ring
  rw [him]
  refine div_pos ?_ hden
  rw [Complex.sq_norm, Complex.normSq_apply] at hnorm_sq
  linarith

private lemma cayleyRight_re_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (cayleyRight z).re := by
  rw [cayleyRight]
  simpa using cayleyUpper_im_pos hz

private lemma cayleyUpperInv_mem_ball {w : ℂ} (hw : 0 < w.im) :
    cayleyUpperInv w ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, cayleyUpperInv, norm_div,
    div_lt_one (norm_pos_iff.mpr (cayley_add_I_ne hw))]
  have hlt : Complex.normSq (w - Complex.I) < Complex.normSq (w + Complex.I) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.I_re, Complex.I_im]
    linarith
  rw [← Complex.sq_norm, ← Complex.sq_norm] at hlt
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hlt

private lemma cayleyRightInv_mem_ball {w : ℂ} (hw : 0 < w.re) :
    cayleyRightInv w ∈ Metric.ball (0 : ℂ) 1 :=
  cayleyUpperInv_mem_ball (by simpa using hw)

private lemma cayleyUpper_cayleyUpperInv {w : ℂ} (hw : 0 < w.im) :
    cayleyUpper (cayleyUpperInv w) = w := by
  have hden := cayley_add_I_ne hw
  have h1 : 1 - cayleyUpperInv w = (2 * Complex.I) / (w + Complex.I) := by
    rw [cayleyUpperInv]; field_simp [hden]; ring
  have h2 : 1 + cayleyUpperInv w = (2 * w) / (w + Complex.I) := by
    rw [cayleyUpperInv]; field_simp [hden]; ring
  rw [cayleyUpper, h1, h2]
  have hi : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  field_simp [hden, hi]

private lemma cayleyRight_cayleyRightInv {w : ℂ} (hw : 0 < w.re) :
    cayleyRight (cayleyRightInv w) = w := by
  rw [cayleyRight, cayleyRightInv, cayleyUpper_cayleyUpperInv (by simpa using hw)]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma cayleyRightInv_eq (w : ℂ) : cayleyRightInv w = (w - 1) / (w + 1) := by
  dsimp [cayleyRightInv, cayleyUpperInv]
  have hi : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hi]

private lemma differentiableOn_cayleyUpper :
    DifferentiableOn ℂ cayleyUpper (Metric.ball (0 : ℂ) 1) := fun _ hz ↦
  ((differentiableAt_id.const_add 1).const_mul Complex.I |>.div
    (differentiableAt_id.const_sub 1) (cayley_one_sub_ne hz)).differentiableWithinAt

private lemma differentiableOn_cayleyRight :
    DifferentiableOn ℂ cayleyRight (Metric.ball (0 : ℂ) 1) :=
  differentiableOn_cayleyUpper.const_mul (-Complex.I)

private lemma differentiableOn_cayleyUpperInv :
    DifferentiableOn ℂ cayleyUpperInv {w : ℂ | 0 < w.im} := fun _ hw ↦
  ((differentiableAt_id.sub_const Complex.I).div
    (differentiableAt_id.add_const Complex.I) (cayley_add_I_ne hw)).differentiableWithinAt

private lemma differentiableOn_cayleyRightInv :
    DifferentiableOn ℂ cayleyRightInv {w : ℂ | 0 < w.re} :=
  differentiableOn_cayleyUpperInv.comp
    (differentiable_id.const_mul Complex.I).differentiableOn fun w (hw : 0 < w.re) ↦ by
      simpa using hw

private lemma log_im_mem_Ioo_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    0 < (Complex.log w).im ∧ (Complex.log w).im < Real.pi := by
  have hslit : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hw.ne')
  have hexp : Complex.exp (Complex.log w) = w := Complex.exp_log (Complex.slitPlane_ne_zero hslit)
  have hsin_pos : 0 < Real.sin (Complex.log w).im := by
    have him : Real.exp (Complex.log w).re * Real.sin (Complex.log w).im = w.im := by
      simpa [Complex.exp_im] using congrArg Complex.im hexp
    exact pos_of_mul_pos_right (him ▸ hw) (Real.exp_pos _).le
  constructor
  · by_contra hle
    push Not at hle
    have hsin_le := Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (Complex.neg_pi_lt_log_im w).le
    linarith
  · refine lt_of_le_of_ne (Complex.log_im_le_pi w) fun heq ↦ ?_
    rw [heq, Real.sin_pi] at hsin_pos
    exact lt_irrefl 0 hsin_pos

private lemma log_im_mem_Ioo_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    -(Real.pi / 2) < (Complex.log w).im ∧ (Complex.log w).im < Real.pi / 2 := by
  rw [Complex.log_im]
  exact abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw))

private noncomputable def discStepZero (ζ : ℂ) : ℂ :=
  cayleyUpperInv (Complex.log (cayleyUpper ζ))

private noncomputable def discStepSucc (k : ℕ) (ζ : ℂ) : ℂ :=
  cayleyUpperInv (2 * Complex.log (cayleyRight ζ) + (2 * (k : ℝ) * Real.pi) * Complex.I)

private noncomputable def discHalfToFull (ζ : ℂ) : ℂ :=
  cayleyRightInv (Complex.exp ((1 / 2 : ℂ) * Complex.log (cayleyUpper ζ)))

private lemma exp_half_log_re_pos {w : ℂ} (hw : 0 < w.im) :
    0 < (Complex.exp ((1 / 2 : ℂ) * Complex.log w)).re := by
  have him := log_im_mem_Ioo_of_im_pos hw
  have him_half : ((1 / 2 : ℂ) * Complex.log w).im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    have heq : ((1 / 2 : ℂ) * Complex.log w).im = (Complex.log w).im / 2 := by simp; ring
    rw [heq]
    constructor <;> linarith [Real.pi_pos]
  rw [Complex.exp_re]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo him_half)

private lemma discStepZero_mem_ball {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    discStepZero ζ ∈ Metric.ball (0 : ℂ) 1 :=
  cayleyUpperInv_mem_ball (log_im_mem_Ioo_of_im_pos (cayleyUpper_im_pos hζ)).1

private lemma discStepSucc_mem_ball {k : ℕ} (hk : 1 ≤ k) {ζ : ℂ}
    (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    discStepSucc k ζ ∈ Metric.ball (0 : ℂ) 1 := by
  have him := log_im_mem_Ioo_of_re_pos (cayleyRight_re_pos hζ)
  refine cayleyUpperInv_mem_ball ?_
  have him_eq : (2 * Complex.log (cayleyRight ζ) +
      (2 * (k : ℝ) * Real.pi) * Complex.I).im =
      2 * (Complex.log (cayleyRight ζ)).im + 2 * (k : ℝ) * Real.pi := by simp
  rw [him_eq]
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith [Real.pi_pos]

private lemma discHalfToFull_mem_ball {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    discHalfToFull ζ ∈ Metric.ball (0 : ℂ) 1 :=
  cayleyRightInv_mem_ball (exp_half_log_re_pos (cayleyUpper_im_pos hζ))

private lemma differentiableOn_discStepZero :
    DifferentiableOn ℂ discStepZero (Metric.ball (0 : ℂ) 1) := by
  intro ζ hζ
  have hu_pos := cayleyUpper_im_pos hζ
  have h1 := (differentiableOn_cayleyUpper ζ hζ).differentiableAt (Metric.isOpen_ball.mem_nhds hζ)
  have h2 := Complex.differentiableAt_log (Complex.mem_slitPlane_iff.mpr (Or.inr hu_pos.ne'))
  have hlog_pos := (log_im_mem_Ioo_of_im_pos hu_pos).1
  have h3 := (differentiableOn_cayleyUpperInv _ hlog_pos).differentiableAt
    ((isOpen_Ioi.preimage Complex.continuous_im).mem_nhds hlog_pos)
  exact (h3.comp ζ (h2.comp ζ h1)).differentiableWithinAt

private lemma differentiableOn_discStepSucc {k : ℕ} (hk : 1 ≤ k) :
    DifferentiableOn ℂ (discStepSucc k) (Metric.ball (0 : ℂ) 1) := by
  intro ζ hζ
  have hr_pos := cayleyRight_re_pos hζ
  have h1 := (differentiableOn_cayleyRight ζ hζ).differentiableAt (Metric.isOpen_ball.mem_nhds hζ)
  have h2 := Complex.differentiableAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hr_pos))
  have haff : DifferentiableAt ℂ
      (fun u : ℂ ↦ 2 * u + (2 * (k : ℝ) * Real.pi) * Complex.I)
      (Complex.log (cayleyRight ζ)) :=
    (differentiableAt_id.const_mul 2).add_const _
  have him_pos : 0 < (2 * Complex.log (cayleyRight ζ) +
      (2 * (k : ℝ) * Real.pi) * Complex.I).im := by
    have him := log_im_mem_Ioo_of_re_pos hr_pos
    have him_eq : (2 * Complex.log (cayleyRight ζ) +
        (2 * (k : ℝ) * Real.pi) * Complex.I).im =
        2 * (Complex.log (cayleyRight ζ)).im + 2 * (k : ℝ) * Real.pi := by simp
    rw [him_eq]
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [Real.pi_pos]
  have h3 := (differentiableOn_cayleyUpperInv _ him_pos).differentiableAt
    ((isOpen_Ioi.preimage Complex.continuous_im).mem_nhds him_pos)
  exact (h3.comp ζ (haff.comp ζ (h2.comp ζ h1))).differentiableWithinAt

private lemma differentiableOn_discHalfToFull :
    DifferentiableOn ℂ discHalfToFull (Metric.ball (0 : ℂ) 1) := by
  intro ζ hζ
  have hu_pos := cayleyUpper_im_pos hζ
  have h1 := (differentiableOn_cayleyUpper ζ hζ).differentiableAt (Metric.isOpen_ball.mem_nhds hζ)
  have h2 := Complex.differentiableAt_log (Complex.mem_slitPlane_iff.mpr (Or.inr hu_pos.ne'))
  have hhalf : DifferentiableAt ℂ (fun u : ℂ ↦ (1 / 2 : ℂ) * u) (Complex.log (cayleyUpper ζ)) :=
    differentiableAt_id.const_mul (1 / 2 : ℂ)
  have h3 := (differentiableOn_cayleyRightInv _ (exp_half_log_re_pos hu_pos)).differentiableAt
    ((isOpen_Ioi.preimage Complex.continuous_re).mem_nhds (exp_half_log_re_pos hu_pos))
  exact (h3.comp ζ (Complex.differentiableAt_exp.comp ζ
    (hhalf.comp ζ (h2.comp ζ h1)))).differentiableWithinAt

private noncomputable def toPoincareOfBall {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    TauCeti.PoincareDisc :=
  Complex.UnitDisc.toPoincare (Complex.UnitDisc.mk w (mem_ball_zero_iff.mp hw))

@[simp]
private lemma coe_toUnitDisc_toPoincareOfBall {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    (TauCeti.PoincareDisc.toUnitDisc (toPoincareOfBall hw) : ℂ) = w := by
  simp [toPoincareOfBall]

private noncomputable def poincareStepZero (q : TauCeti.PoincareDisc) : TauCeti.PoincareDisc :=
  toPoincareOfBall (discStepZero_mem_ball (TauCeti.PoincareDisc.coe_mem_ball q))

private noncomputable def poincareStepSucc (k : ℕ) (hk : 1 ≤ k)
    (q : TauCeti.PoincareDisc) : TauCeti.PoincareDisc :=
  toPoincareOfBall (discStepSucc_mem_ball hk (TauCeti.PoincareDisc.coe_mem_ball q))

private noncomputable def poincareHalfToFull (q : TauCeti.PoincareDisc) : TauCeti.PoincareDisc :=
  toPoincareOfBall (discHalfToFull_mem_ball (TauCeti.PoincareDisc.coe_mem_ball q))

private lemma rep_poincareStepZero :
    ∀ q : TauCeti.PoincareDisc,
      (TauCeti.PoincareDisc.toUnitDisc (poincareStepZero q) : ℂ) =
        discStepZero (TauCeti.PoincareDisc.toUnitDisc q : ℂ) :=
  fun _ ↦ rfl

private lemma rep_poincareStepSucc {k : ℕ} (hk : 1 ≤ k) :
    ∀ q : TauCeti.PoincareDisc,
      (TauCeti.PoincareDisc.toUnitDisc (poincareStepSucc k hk q) : ℂ) =
        discStepSucc k (TauCeti.PoincareDisc.toUnitDisc q : ℂ) :=
  fun _ ↦ rfl

private lemma rep_poincareHalfToFull :
    ∀ q : TauCeti.PoincareDisc,
      (TauCeti.PoincareDisc.toUnitDisc (poincareHalfToFull q) : ℂ) =
        discHalfToFull (TauCeti.PoincareDisc.toUnitDisc q : ℂ) :=
  fun _ ↦ rfl

private lemma not_isometry_of_rep_miss {F : TauCeti.PoincareDisc → TauCeti.PoincareDisc}
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hrep : ∀ q : TauCeti.PoincareDisc,
      (TauCeti.PoincareDisc.toUnitDisc (F q) : ℂ) = f (TauCeti.PoincareDisc.toUnitDisc q : ℂ))
    (hmiss : ∃ ξ ∈ Metric.ball (0 : ℂ) 1, ∀ ζ ∈ Metric.ball (0 : ℂ) 1, f ζ ≠ ξ) :
    ¬ Isometry F := by
  intro hF
  obtain ⟨ξ, hξ_ball, hξ_miss⟩ := hmiss
  obtain ⟨u, a, hua⟩ :=
    (TauCeti.PoincareDisc.isometry_iff_exists_eq_unitDiscStandardAutomorphismIsometryEquiv
      hf hrep).mp hF
  let qξ : TauCeti.PoincareDisc := toPoincareOfBall hξ_ball
  let q₀ : TauCeti.PoincareDisc :=
    (TauCeti.PoincareDisc.unitDiscStandardAutomorphismIsometryEquiv u a).symm qξ
  have hq : F q₀ = qξ := by
    rw [hua q₀]
    exact (TauCeti.PoincareDisc.unitDiscStandardAutomorphismIsometryEquiv u a).apply_symm_apply qξ
  have hcoe : (TauCeti.PoincareDisc.toUnitDisc (F q₀) : ℂ) = ξ := by
    rw [hq, coe_toUnitDisc_toPoincareOfBall]
  rw [hrep q₀] at hcoe
  exact hξ_miss (TauCeti.PoincareDisc.toUnitDisc q₀ : ℂ)
    (TauCeti.PoincareDisc.coe_mem_ball q₀) hcoe

private lemma dist_poincareStepZero_lt {p q : TauCeti.PoincareDisc} (hne : p ≠ q) :
    dist (poincareStepZero p) (poincareStepZero q) < dist p q := by
  have hnot : ¬ Isometry poincareStepZero := by
    refine not_isometry_of_rep_miss differentiableOn_discStepZero rep_poincareStepZero ?_
    let w₀ : ℂ := (2 * Real.pi : ℝ) * Complex.I
    have him2pi : 0 < w₀.im := by simpa [w₀] using Real.two_pi_pos
    refine ⟨cayleyUpperInv w₀, cayleyUpperInv_mem_ball him2pi, fun ζ hζ heq ↦ ?_⟩
    have hu_pos : 0 < (cayleyUpper ζ).im := cayleyUpper_im_pos hζ
    have hlog_im := log_im_mem_Ioo_of_im_pos hu_pos
    have hinv := congrArg cayleyUpper heq
    dsimp [discStepZero] at hinv
    rw [cayleyUpper_cayleyUpperInv hlog_im.1, cayleyUpper_cayleyUpperInv him2pi] at hinv
    have him_eq := congrArg Complex.im hinv
    simp only [w₀, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, add_zero, mul_one] at him_eq
    linarith [Real.pi_pos, hlog_im.2]
  exact (TauCeti.PoincareDisc.forall_dist_lt_or_isometry differentiableOn_discStepZero
    rep_poincareStepZero).resolve_right hnot p q hne

private lemma dist_poincareStepSucc_lt {k : ℕ} (hk : 1 ≤ k) {p q : TauCeti.PoincareDisc}
    (hne : p ≠ q) :
    dist (poincareStepSucc k hk p) (poincareStepSucc k hk q) < dist p q := by
  have hnot : ¬ Isometry (poincareStepSucc k hk) := by
    refine not_isometry_of_rep_miss (differentiableOn_discStepSucc hk)
      (rep_poincareStepSucc hk) ?_
    let w₀ : ℂ := (Real.pi / 2 : ℝ) * Complex.I
    have him_half : 0 < w₀.im := by simp [w₀, Real.pi_pos]
    refine ⟨cayleyUpperInv w₀, cayleyUpperInv_mem_ball him_half, fun ζ hζ heq ↦ ?_⟩
    have hr_pos : 0 < (cayleyRight ζ).re := cayleyRight_re_pos hζ
    have hlog_im := log_im_mem_Ioo_of_re_pos hr_pos
    have hinv : cayleyUpper (discStepSucc k ζ) = cayleyUpper (cayleyUpperInv w₀) :=
      congrArg cayleyUpper heq
    rw [discStepSucc, cayleyUpper_cayleyUpperInv (by
      have him_eq : (2 * Complex.log (cayleyRight ζ) +
          (2 * (k : ℝ) * Real.pi) * Complex.I).im =
          2 * (Complex.log (cayleyRight ζ)).im + 2 * (k : ℝ) * Real.pi := by simp
      rw [him_eq]
      have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith [Real.pi_pos]), cayleyUpper_cayleyUpperInv him_half] at hinv
    have him_eq : 2 * (Complex.log (cayleyRight ζ)).im + 2 * (k : ℝ) * Real.pi =
        Real.pi / 2 := by
      simpa [w₀] using congrArg Complex.im hinv
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [Real.pi_pos, hlog_im.1]
  exact (TauCeti.PoincareDisc.forall_dist_lt_or_isometry (differentiableOn_discStepSucc hk)
    (rep_poincareStepSucc hk)).resolve_right hnot p q hne

private noncomputable def poincareStepOp (k : ℕ) (τ : Bool) (q : TauCeti.PoincareDisc) :
    TauCeti.PoincareDisc :=
  if hk : 1 ≤ k then
    if τ then poincareStepSucc k hk (poincareHalfToFull q)
    else poincareStepSucc k hk (TauCeti.PoincareDisc.starIsometryEquiv (poincareHalfToFull q))
  else poincareStepZero q

private lemma dist_poincareStepOp_lt (k : ℕ) (τ : Bool) {p q : TauCeti.PoincareDisc}
    (hne : p ≠ q) :
    dist (poincareStepOp k τ p) (poincareStepOp k τ q) < dist p q := by
  by_cases hk : 1 ≤ k
  · have hp_le : dist (poincareHalfToFull p) (poincareHalfToFull q) ≤ dist p q :=
      TauCeti.PoincareDisc.dist_map_le differentiableOn_discHalfToFull rep_poincareHalfToFull p q
    cases τ
    · simp only [poincareStepOp, hk, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      by_cases heq : poincareHalfToFull p = poincareHalfToFull q
      · rw [heq, dist_self]
        exact dist_pos.mpr hne
      · have hne' : TauCeti.PoincareDisc.starIsometryEquiv (poincareHalfToFull p) ≠
            TauCeti.PoincareDisc.starIsometryEquiv (poincareHalfToFull q) :=
          fun h ↦ heq (TauCeti.PoincareDisc.starIsometryEquiv.injective h)
        have hlt := dist_poincareStepSucc_lt hk hne'
        rw [TauCeti.PoincareDisc.starIsometryEquiv.dist_eq] at hlt
        exact lt_of_lt_of_le hlt hp_le
    · simp only [poincareStepOp, hk, ↓reduceDIte, ↓reduceIte]
      by_cases heq : poincareHalfToFull p = poincareHalfToFull q
      · rw [heq, dist_self]
        exact dist_pos.mpr hne
      · exact lt_of_lt_of_le (dist_poincareStepSucc_lt hk heq) hp_le
  · simp only [poincareStepOp, hk, ↓reduceDIte]
    exact dist_poincareStepZero_lt hne

private lemma dist_poincareStepOp_le (k : ℕ) (τ : Bool) (p q : TauCeti.PoincareDisc) :
    dist (poincareStepOp k τ p) (poincareStepOp k τ q) ≤ dist p q := by
  rcases eq_or_ne p q with rfl | hne
  · simp
  · exact (dist_poincareStepOp_lt k τ hne).le

private lemma lipschitzWith_poincareStepOp (k : ℕ) (τ : Bool) :
    LipschitzWith 1 (poincareStepOp k τ) :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by
    simpa using dist_poincareStepOp_le k τ p q

private noncomputable def upperFold (w : ℂ) : ℂ :=
  if 0 < w.im then w else starRingEnd ℂ w

private lemma upperFold_of_im_pos {w : ℂ} (hw : 0 < w.im) : upperFold w = w := by
  simp only [upperFold, hw, ↓reduceIte]

private lemma upperFold_of_im_neg {w : ℂ} (hw : w.im < 0) :
    upperFold w = starRingEnd ℂ w := by
  simp only [upperFold, not_lt.mpr hw.le, ↓reduceIte]

private lemma upperFold_im_eq {w : ℂ} (hw : w.im ≠ 0) :
    0 < (upperFold w).im ∧ (upperFold w).im = |w.im| := by
  rcases lt_or_gt_of_ne hw with hneg | hpos
  · rw [upperFold_of_im_neg hneg, Complex.conj_im, abs_of_neg hneg]
    exact ⟨neg_pos.mpr hneg, rfl⟩
  · rw [upperFold_of_im_pos hpos, abs_of_pos hpos]
    exact ⟨hpos, rfl⟩

private lemma norm_upperFold (w : ℂ) : ‖upperFold w‖ = ‖w‖ := by
  unfold upperFold
  split_ifs
  · rfl
  · exact Complex.norm_conj w

private noncomputable def orbitUpperPoint (z : ℂ) (n : ℕ) : ℂ :=
  upperFold (iterExp (n + 1) z)

private lemma orbitUpperPoint_im_pos {c : Itinerary} {z : ℂ}
    (hz : z ∈ itineraryBoundedSet c) (n : ℕ) :
    0 < (orbitUpperPoint z n).im :=
  (upperFold_im_eq (iterExp_im_ne_zero_of_mem_itineraryBoundedSet hz (n + 1))).1

private noncomputable def orbitPoincarePoint {c : Itinerary} {z : ℂ}
    (hz : z ∈ itineraryBoundedSet c) (n : ℕ) : TauCeti.PoincareDisc :=
  toPoincareOfBall (cayleyUpperInv_mem_ball (orbitUpperPoint_im_pos hz n))

private lemma orbitUpperPoint_log_im_half {c : Itinerary} {z : ℂ}
    (hz : z ∈ itineraryBoundedSet c) (n : ℕ) :
    0 < ((1 / 2 : ℂ) * Complex.log (orbitUpperPoint z n)).im ∧
    ((1 / 2 : ℂ) * Complex.log (orbitUpperPoint z n)).im < Real.pi / 2 := by
  have him := log_im_mem_Ioo_of_im_pos (orbitUpperPoint_im_pos hz n)
  have heq : ((1 / 2 : ℂ) * Complex.log (orbitUpperPoint z n)).im =
      (Complex.log (orbitUpperPoint z n)).im / 2 := by simp; ring
  rw [heq]
  exact ⟨by linarith [him.1], by linarith [him.2]⟩

private lemma orbitUpperPoint_exp_log {c : Itinerary} {z : ℂ}
    (hz : z ∈ itineraryBoundedSet c) (n : ℕ) :
    Complex.exp (Complex.log (orbitUpperPoint z n)) = orbitUpperPoint z n :=
  Complex.exp_log (Complex.slitPlane_ne_zero
    (Complex.mem_slitPlane_iff.mpr (Or.inr (orbitUpperPoint_im_pos hz n).ne')))

private lemma orbitUpperPoint_step_zero {c : Itinerary} {z : ℂ}
    (hz : z ∈ itineraryBoundedSet c) (n : ℕ) (hc0 : c (n + 1) = 0) :
    orbitUpperPoint z n = Complex.log (orbitUpperPoint z (n + 1)) := by
  have hsign := imSign_step_eq_of_eq_zero hz hc0
  have him1 := iterExp_im_ne_zero_of_mem_itineraryBoundedSet hz (n + 1)
  have him2 := iterExp_im_ne_zero_of_mem_itineraryBoundedSet hz (n + 2)
  have hs : iterExp (n + 1) z ∈ strip 0 := hc0 ▸ hz.1 (n + 1)
  rw [mem_strip_iff] at hs
  push_cast at hs
  rcases lt_or_gt_of_ne him1 with hneg1 | hpos1
  · have hneg2 := (imSign_false_iff him2).mp (hsign.symm.trans ((imSign_false_iff him1).mpr hneg1))
    have hexp_eq : Complex.exp (starRingEnd ℂ (iterExp (n + 1) z)) =
        orbitUpperPoint z (n + 1) := by
      rw [Complex.exp_conj, ← iterExp_succ (n + 1) z, ← upperFold_of_im_neg hneg2]
      rfl
    rw [← hexp_eq, Complex.log_exp (by rw [Complex.conj_im]; linarith [hs.2])
      (by rw [Complex.conj_im]; linarith [hs.1]), orbitUpperPoint, upperFold_of_im_neg hneg1]
  · have hpos2 := imSign_true_iff.mp (hsign.symm.trans (imSign_true_iff.mpr hpos1))
    have hexp_eq : Complex.exp (iterExp (n + 1) z) = orbitUpperPoint z (n + 1) := by
      rw [orbitUpperPoint, upperFold_of_im_pos hpos2, ← iterExp_succ (n + 1) z]
    rw [← hexp_eq, Complex.log_exp (by linarith [hs.1]) (by linarith [hs.2]),
      orbitUpperPoint, upperFold_of_im_pos hpos1]

private lemma orbitUpperPoint_step_succ {c : Itinerary} {z : ℂ}
    (hz : z ∈ itineraryBoundedSet c) (n : ℕ) :
    let u := if imSign (iterExp (n + 1) z) = imSign (iterExp (n + 2) z)
      then Complex.log (orbitUpperPoint z (n + 1))
      else starRingEnd ℂ (Complex.log (orbitUpperPoint z (n + 1)))
    orbitUpperPoint z n =
      u + (2 * ((Int.natAbs (c (n + 1)) : ℕ) : ℝ) * Real.pi) * Complex.I := by
  intro u
  have him1 := iterExp_im_ne_zero_of_mem_itineraryBoundedSet hz (n + 1)
  have him2 := iterExp_im_ne_zero_of_mem_itineraryBoundedSet hz (n + 2)
  have hs : iterExp (n + 1) z ∈ strip (c (n + 1)) := hz.1 (n + 1)
  have hlog2_im := log_im_mem_Ioo_of_im_pos (orbitUpperPoint_im_pos hz (n + 1))
  have hexp2 := orbitUpperPoint_exp_log hz (n + 1)
  have hper : Complex.exp ((2 * (c (n + 1) : ℝ) * Real.pi) * Complex.I) = 1 := by
    rw [show (2 * ((c (n + 1) : ℝ) : ℂ) * (Real.pi : ℂ) * Complex.I : ℂ) =
        (c (n + 1) : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  set L : ℂ := Complex.log (orbitUpperPoint z (n + 1))
  set w₂ : ℂ := if imSign (iterExp (n + 2) z) then L else starRingEnd ℂ L
  have hw₂_im : w₂.im ∈ Set.Ioo (-Real.pi) Real.pi := by
    rcases Bool.dichotomy (imSign (iterExp (n + 2) z)) with hb2 | hb2
    · dsimp only [w₂, L]; rw [hb2]; simp only [Bool.false_eq_true, ↓reduceIte, Complex.conj_im]
      exact ⟨by linarith [hlog2_im.2], by linarith [hlog2_im.1, Real.pi_pos]⟩
    · dsimp only [w₂, L]; rw [hb2]; simp only [↓reduceIte]
      exact ⟨by linarith [hlog2_im.1, Real.pi_pos], hlog2_im.2⟩
  have hw₂_strip : w₂ + (2 * (c (n + 1) : ℝ) * Real.pi) * Complex.I ∈ strip (c (n + 1)) := by
    rw [mem_strip_iff]
    have him : (w₂ + (2 * (c (n + 1) : ℝ) * Real.pi) * Complex.I).im =
        w₂.im + 2 * (c (n + 1) : ℝ) * Real.pi := by simp
    rw [him]; push_cast; constructor <;> linarith [hw₂_im.1, hw₂_im.2]
  have hw₂_exp : Complex.exp w₂ = iterExp (n + 2) z := by
    rcases Bool.dichotomy (imSign (iterExp (n + 2) z)) with hb2 | hb2
    · dsimp only [w₂, L]; rw [hb2]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Complex.exp_conj, hexp2, orbitUpperPoint,
        upperFold_of_im_neg ((imSign_false_iff him2).mp hb2), starRingEnd_self_apply]
    · dsimp only [w₂, L]; rw [hb2]; simp only [↓reduceIte]
      rw [hexp2, orbitUpperPoint, upperFold_of_im_pos (imSign_true_iff.mp hb2)]
  have hf_eq : iterExp (n + 1) z = w₂ + (2 * (c (n + 1) : ℝ) * Real.pi) * Complex.I := by
    refine (exp_bijOn_strip (c (n + 1))).injOn hs hw₂_strip ?_
    rw [Complex.exp_add, hper, mul_one, hw₂_exp, ← iterExp_succ]
  rcases Bool.dichotomy (imSign (iterExp (n + 1) z)) with hb1 | hb1
  · have hc_nonpos : c (n + 1) ≤ 0 := by
      by_contra hgt
      have ht := imSign_eq_true_of_strip_pos hs (by omega)
      rw [hb1] at ht
      exact Bool.false_ne_true ht
    have habs : ((Int.natAbs (c (n + 1)) : ℕ) : ℝ) = -(c (n + 1) : ℝ) := by
      rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hc_nonpos, Int.cast_neg]
    rw [orbitUpperPoint, upperFold_of_im_neg ((imSign_false_iff him1).mp hb1), hf_eq, habs]
    rcases Bool.dichotomy (imSign (iterExp (n + 2) z)) with hb2 | hb2
    · dsimp only [u, w₂, L]; rw [hb1, hb2]
      simp only [Bool.false_eq_true, ↓reduceIte, map_add, map_mul, map_ofNat, Complex.conj_ofReal,
        Complex.conj_I, starRingEnd_self_apply, Complex.ofReal_neg]
      ring
    · dsimp only [u, w₂, L]; rw [hb1, hb2]
      simp only [Bool.false_eq_true, ↓reduceIte, map_add, map_mul, map_ofNat, Complex.conj_ofReal,
        Complex.conj_I, Complex.ofReal_neg]
      ring
  · have hc_nonneg : 0 ≤ c (n + 1) := by
      by_contra hlt
      have hf := imSign_eq_false_of_strip_neg hs him1 (by omega)
      rw [hb1] at hf
      exact Bool.false_ne_true hf.symm
    have habs : ((Int.natAbs (c (n + 1)) : ℕ) : ℝ) = (c (n + 1) : ℝ) := by
      rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonneg hc_nonneg]
    rw [orbitUpperPoint, upperFold_of_im_pos (imSign_true_iff.mp hb1), hf_eq, habs]
    rcases Bool.dichotomy (imSign (iterExp (n + 2) z)) with hb2 | hb2
    · dsimp only [u, w₂, L]; rw [hb1, hb2]
      simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
    · dsimp only [u, w₂, L]; rw [hb1, hb2]
private lemma orbitPoincarePoint_step {c : Itinerary} {z : ℂ}
    (hz : z ∈ itineraryBoundedSet c) (n : ℕ) :
    orbitPoincarePoint hz n =
      poincareStepOp (Int.natAbs (c (n + 1)))
        (decide (imSign (iterExp (n + 1) z) = imSign (iterExp (n + 2) z)))
        (orbitPoincarePoint hz (n + 1)) := by
  classical
  apply TauCeti.PoincareDisc.toUnitDisc.injective
  apply Complex.UnitDisc.coe_injective
  set k : ℕ := Int.natAbs (c (n + 1))
  set τ : Bool := decide (imSign (iterExp (n + 1) z) = imSign (iterExp (n + 2) z))
  have hret := coe_toUnitDisc_toPoincareOfBall
    (cayleyUpperInv_mem_ball (orbitUpperPoint_im_pos hz n))
  by_cases hk : 1 ≤ k
  · have hhalf_im := orbitUpperPoint_log_im_half hz (n + 1)
    let v : ℂ := (1 / 2 : ℂ) * Complex.log (orbitUpperPoint z (n + 1))
    have hv_re : 0 < (Complex.exp v).re :=
      exp_half_log_re_pos (orbitUpperPoint_im_pos hz (n + 1))
    have hlog_v : Complex.log (Complex.exp v) = v :=
      Complex.log_exp (by linarith [hhalf_im.1, Real.pi_pos])
        (by linarith [hhalf_im.2, Real.pi_pos])
    have hstep := orbitUpperPoint_step_succ hz n
    have hhalf_eq : discHalfToFull (cayleyUpperInv (orbitUpperPoint z (n + 1))) =
        cayleyRightInv (Complex.exp v) := by
      dsimp [discHalfToFull, v]
      rw [cayleyUpper_cayleyUpperInv (orbitUpperPoint_im_pos hz (n + 1))]
    cases hτ : τ
    · have hne : imSign (iterExp (n + 1) z) ≠ imSign (iterExp (n + 2) z) := by
        simpa [τ] using hτ
      have harg_ne : (Complex.exp v).arg ≠ Real.pi := by
        rw [← Complex.log_im, hlog_v]
        exact ne_of_lt (by linarith [hhalf_im.2, Real.pi_pos])
      have hright : cayleyRight (starRingEnd ℂ (discHalfToFull
          (cayleyUpperInv (orbitUpperPoint z (n + 1))))) =
          starRingEnd ℂ (Complex.exp v) := by
        rw [hhalf_eq]
        have h1 : starRingEnd ℂ (cayleyRightInv (Complex.exp v)) =
            cayleyRightInv (starRingEnd ℂ (Complex.exp v)) := by
          rw [cayleyRightInv_eq, cayleyRightInv_eq]
          simp only [map_div₀, map_sub, map_add, map_one]
        rw [h1, cayleyRight_cayleyRightInv (by simpa using hv_re)]
      have hcomp : discStepSucc k (starRingEnd ℂ (discHalfToFull
          (cayleyUpperInv (orbitUpperPoint z (n + 1))))) =
          cayleyUpperInv (orbitUpperPoint z n) := by
        dsimp [discStepSucc]
        rw [hright, Complex.log_conj (Complex.exp v) harg_ne, hlog_v, show 2 * starRingEnd ℂ v =
          starRingEnd ℂ (Complex.log (orbitUpperPoint z (n + 1))) by
            dsimp [v]; rw [map_mul, map_div₀, map_one, map_ofNat]; ring]
        simp only [hstep, hne, ↓reduceIte]
        rfl
      have hcoe : (TauCeti.PoincareDisc.toUnitDisc
          (poincareStepOp k τ (orbitPoincarePoint hz (n + 1))) : ℂ) =
          discStepSucc k (starRingEnd ℂ (discHalfToFull
            (cayleyUpperInv (orbitUpperPoint z (n + 1))))) := by
        simp [poincareStepOp, hk, hτ, orbitPoincarePoint, poincareStepSucc,
          poincareHalfToFull, TauCeti.PoincareDisc.starIsometryEquiv_apply]
      rw [← hτ]
      exact hret.trans (hcomp.symm.trans hcoe.symm)
    · have heq : imSign (iterExp (n + 1) z) = imSign (iterExp (n + 2) z) := by
        simpa [τ] using hτ
      have hright : cayleyRight (discHalfToFull
          (cayleyUpperInv (orbitUpperPoint z (n + 1)))) = Complex.exp v := by
        rw [hhalf_eq, cayleyRight_cayleyRightInv hv_re]
      have hcomp : discStepSucc k (discHalfToFull
          (cayleyUpperInv (orbitUpperPoint z (n + 1)))) =
          cayleyUpperInv (orbitUpperPoint z n) := by
        dsimp [discStepSucc]
        rw [hright, hlog_v, show 2 * v = Complex.log (orbitUpperPoint z (n + 1)) by
          dsimp [v]; ring]
        simp only [hstep, heq, ↓reduceIte]
        rfl
      have hcoe : (TauCeti.PoincareDisc.toUnitDisc
          (poincareStepOp k τ (orbitPoincarePoint hz (n + 1))) : ℂ) =
          discStepSucc k (discHalfToFull (cayleyUpperInv (orbitUpperPoint z (n + 1)))) := by
        simp [poincareStepOp, hk, hτ, orbitPoincarePoint, poincareStepSucc, poincareHalfToFull]
      rw [← hτ]
      exact hret.trans (hcomp.symm.trans hcoe.symm)
  · have hc0 : c (n + 1) = 0 := Int.natAbs_eq_zero.mp (by omega)
    have hcomp : discStepZero (cayleyUpperInv (orbitUpperPoint z (n + 1))) =
        cayleyUpperInv (orbitUpperPoint z n) := by
      dsimp [discStepZero]
      rw [cayleyUpper_cayleyUpperInv (orbitUpperPoint_im_pos hz (n + 1)),
        ← orbitUpperPoint_step_zero hz n hc0]
    have hcoe : (TauCeti.PoincareDisc.toUnitDisc
        (poincareStepOp k τ (orbitPoincarePoint hz (n + 1))) : ℂ) =
        discStepZero (cayleyUpperInv (orbitUpperPoint z (n + 1))) := by
      simp [poincareStepOp, hk, orbitPoincarePoint, poincareStepZero]
    exact hret.trans (hcomp.symm.trans hcoe.symm)

private noncomputable def poincareOrigin : TauCeti.PoincareDisc :=
  toPoincareOfBall (Metric.mem_ball_self zero_lt_one)

private lemma orbitPoincarePoint_mem_closedBall_of_bounds {c : Itinerary} {z : ℂ}
    (hz : z ∈ itineraryBoundedSet c) {R δ : ℝ} (hδ : 0 < δ)
    (hR_bound : ∀ n : ℕ, ‖iterExp n z‖ ≤ R)
    (hδ_bound : ∀ n : ℕ, δ ≤ |(iterExp n z).im|) (n : ℕ) :
    orbitPoincarePoint hz n ∈
      Metric.closedBall poincareOrigin (Real.artanh (1 - (2 * δ) / (R + 1) ^ 2)) := by
  let w : ℂ := orbitUpperPoint z n
  have hw_im : δ ≤ w.im := by
    have him := upperFold_im_eq (iterExp_im_ne_zero_of_mem_itineraryBoundedSet hz (n + 1))
    dsimp [w, orbitUpperPoint]
    rw [him.2]
    exact hδ_bound (n + 1)
  have hw_norm : ‖w‖ ≤ R := by
    dsimp [w, orbitUpperPoint]
    rw [norm_upperFold]
    exact hR_bound (n + 1)
  have hR0 : ‖z‖ ≤ R := by simpa using hR_bound 0
  have hR_pos : 0 < R + 1 := by linarith [norm_nonneg z]
  have hδR : δ ≤ R :=
    hw_im.trans ((le_abs_self w.im).trans ((Complex.abs_im_le_norm w).trans hw_norm))
  let r₀ : ℝ := 1 - (2 * δ) / (R + 1) ^ 2
  have hr₀_gt : 0 < r₀ := by
    dsimp [r₀]
    rw [sub_pos, div_lt_one (sq_pos_of_pos hR_pos)]
    nlinarith [norm_nonneg z]
  have hr₀_lt : r₀ < 1 := by
    dsimp [r₀]
    linarith [div_pos (by positivity : 0 < 2 * δ) (sq_pos_of_pos hR_pos)]
  have hden_ne : w + Complex.I ≠ 0 := cayley_add_I_ne (by linarith)
  have hden_le : ‖w + Complex.I‖ ≤ R + 1 := by
    calc ‖w + Complex.I‖ ≤ ‖w‖ + ‖Complex.I‖ := norm_add_le _ _
      _ = ‖w‖ + 1 := by rw [Complex.norm_I]
      _ ≤ R + 1 := by linarith
  have hden_sq_pos : 0 < ‖w + Complex.I‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hden_ne)
  have hden_sq_le : ‖w + Complex.I‖ ^ 2 ≤ (R + 1) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hden_le 2
  have hdiff : 1 - ‖cayleyUpperInv w‖ ^ 2 = (4 * w.im) / ‖w + Complex.I‖ ^ 2 := by
    rw [cayleyUpperInv, norm_div, div_pow, one_sub_div hden_sq_pos.ne',
      Complex.sq_norm, Complex.sq_norm]
    congr 1
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.I_re, Complex.I_im]
    ring
  have hfrac_ge : (4 * δ) / (R + 1) ^ 2 ≤ (4 * w.im) / ‖w + Complex.I‖ ^ 2 :=
    div_le_div₀ (by linarith) (by linarith) hden_sq_pos hden_sq_le
  have hsq_le : ‖cayleyUpperInv w‖ ^ 2 ≤ r₀ ^ 2 := by
    have hr₀_sq : r₀ ^ 2 = 1 - (4 * δ) / (R + 1) ^ 2 + ((2 * δ) / (R + 1) ^ 2) ^ 2 := by
      dsimp [r₀]; ring
    have hsq_nonneg : 0 ≤ ((2 * δ) / (R + 1) ^ 2) ^ 2 := sq_nonneg _
    linarith
  have hnorm_le : ‖cayleyUpperInv w‖ ≤ r₀ :=
    (sq_le_sq₀ (norm_nonneg _) hr₀_gt.le).mp hsq_le
  rw [Metric.mem_closedBall, TauCeti.PoincareDisc.dist_eq, orbitPoincarePoint, poincareOrigin,
    coe_toUnitDisc_toPoincareOfBall, coe_toUnitDisc_toPoincareOfBall]
  rw [TauCeti.hyperbolicDist_zero_le_iff_norm_le_tanh
    (mem_ball_zero_iff.mp (cayleyUpperInv_mem_ball (orbitUpperPoint_im_pos hz n)))
    (Real.artanh r₀)]
  rwa [Real.tanh_artanh (Set.mem_Ioo.mpr ⟨by linarith, hr₀_lt⟩)]

private noncomputable def pairStepDist (kt : ℕ × Bool)
    (pq : TauCeti.PoincareDisc × TauCeti.PoincareDisc) : ℝ :=
  dist pq.1 pq.2 - dist (poincareStepOp kt.1 kt.2 pq.1) (poincareStepOp kt.1 kt.2 pq.2)

private lemma continuousOn_pairStepDist
    (C : Set (TauCeti.PoincareDisc × TauCeti.PoincareDisc)) (kt : ℕ × Bool) :
    ContinuousOn (pairStepDist kt) C :=
  ((continuous_fst.dist continuous_snd).sub
    (((lipschitzWith_poincareStepOp kt.1 kt.2).continuous.comp continuous_fst).dist
      ((lipschitzWith_poincareStepOp kt.1 kt.2).continuous.comp continuous_snd))).continuousOn

private noncomputable def pairStepGap (C : Set (TauCeti.PoincareDisc × TauCeti.PoincareDisc))
    (hC_compact : IsCompact C) (hC_ne : C.Nonempty) (kt : ℕ × Bool) : ℝ :=
  pairStepDist kt (hC_compact.exists_isMinOn hC_ne (continuousOn_pairStepDist C kt)).choose

private lemma pairStepGap_pos {C : Set (TauCeti.PoincareDisc × TauCeti.PoincareDisc)}
    (hC_compact : IsCompact C) (hC_ne : C.Nonempty) {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hC_sep : ∀ pq ∈ C, d₀ ≤ dist pq.1 pq.2) (kt : ℕ × Bool) :
    0 < pairStepGap C hC_compact hC_ne kt := by
  set pq := (hC_compact.exists_isMinOn hC_ne (continuousOn_pairStepDist C kt)).choose
  have hpq_mem :=
    (hC_compact.exists_isMinOn hC_ne (continuousOn_pairStepDist C kt)).choose_spec.1
  have hpq_ne : pq.1 ≠ pq.2 := dist_pos.mp (lt_of_lt_of_le hd₀ (hC_sep pq hpq_mem))
  exact sub_pos.mpr (dist_poincareStepOp_lt kt.1 kt.2 hpq_ne)

private lemma pairStepGap_le {C : Set (TauCeti.PoincareDisc × TauCeti.PoincareDisc)}
    (hC_compact : IsCompact C) (hC_ne : C.Nonempty) (kt : ℕ × Bool)
    {pq : TauCeti.PoincareDisc × TauCeti.PoincareDisc} (hpq : pq ∈ C) :
    pairStepGap C hC_compact hC_ne kt ≤ pairStepDist kt pq :=
  (hC_compact.exists_isMinOn hC_ne (continuousOn_pairStepDist C kt)).choose_spec.2 hpq

private lemma eq_of_forall_imSign_eq {c : Itinerary} {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ itineraryBoundedSet c) (hz₂ : z₂ ∈ itineraryBoundedSet c)
    (hsign : ∀ n : ℕ, imSign (iterExp n z₁) = imSign (iterExp n z₂)) :
    z₁ = z₂ := by
  by_contra hne
  have hq0_ne : orbitPoincarePoint hz₁ 0 ≠ orbitPoincarePoint hz₂ 0 := by
    intro heq
    have hcoe := congrArg (fun q : TauCeti.PoincareDisc ↦
      (TauCeti.PoincareDisc.toUnitDisc q : ℂ)) heq
    simp only [orbitPoincarePoint, coe_toUnitDisc_toPoincareOfBall] at hcoe
    have hu_eq : orbitUpperPoint z₁ 0 = orbitUpperPoint z₂ 0 := by
      have := congrArg cayleyUpper hcoe
      rwa [cayleyUpper_cayleyUpperInv (orbitUpperPoint_im_pos hz₁ 0),
        cayleyUpper_cayleyUpperInv (orbitUpperPoint_im_pos hz₂ 0)] at this
    have him1 := iterExp_im_ne_zero_of_mem_itineraryBoundedSet hz₁ 1
    have him2 := iterExp_im_ne_zero_of_mem_itineraryBoundedSet hz₂ 1
    have hexp_eq : Complex.exp z₁ = Complex.exp z₂ := by
      cases hb1 : imSign (iterExp 1 z₁)
      · have hb2 : imSign (iterExp 1 z₂) = false := (hsign 1).symm.trans hb1
        have hneg1 : (Complex.exp z₁).im < 0 := by
          simpa [iterExp_succ] using (imSign_false_iff him1).mp hb1
        have hneg2 : (Complex.exp z₂).im < 0 := by
          simpa [iterExp_succ] using (imSign_false_iff him2).mp hb2
        have hconj : starRingEnd ℂ (Complex.exp z₁) = starRingEnd ℂ (Complex.exp z₂) := by
          simpa [orbitUpperPoint, iterExp_succ, upperFold_of_im_neg hneg1,
            upperFold_of_im_neg hneg2] using hu_eq
        exact (starRingEnd ℂ).injective hconj
      · have hb2 : imSign (iterExp 1 z₂) = true := (hsign 1).symm.trans hb1
        have hpos1 : 0 < (Complex.exp z₁).im := by
          simpa [iterExp_succ] using imSign_true_iff.mp hb1
        have hpos2 : 0 < (Complex.exp z₂).im := by
          simpa [iterExp_succ] using imSign_true_iff.mp hb2
        simpa [orbitUpperPoint, iterExp_succ, upperFold_of_im_pos hpos1,
          upperFold_of_im_pos hpos2] using hu_eq
    exact hne ((exp_bijOn_strip (c 0)).injOn (hz₁.1 0) (hz₂.1 0) hexp_eq)
  obtain ⟨R₁, hR₁⟩ := hz₁.2.exists_norm_le
  obtain ⟨R₂, hR₂⟩ := hz₂.2.exists_norm_le
  obtain ⟨δ₁, hδ₁, hlow₁⟩ := exists_im_pos_lower_of_bounded hz₁
  obtain ⟨δ₂, hδ₂, hlow₂⟩ := exists_im_pos_lower_of_bounded hz₂
  let R : ℝ := max R₁ R₂
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hR₁_le : ∀ n : ℕ, ‖iterExp n z₁‖ ≤ R := fun n ↦ (hR₁ _ ⟨n, rfl⟩).trans (le_max_left _ _)
  have hR₂_le : ∀ n : ℕ, ‖iterExp n z₂‖ ≤ R := fun n ↦ (hR₂ _ ⟨n, rfl⟩).trans (le_max_right _ _)
  have hδ₁_le : ∀ n : ℕ, δ ≤ |(iterExp n z₁).im| := fun n ↦ (min_le_left _ _).trans (hlow₁ n)
  have hδ₂_le : ∀ n : ℕ, δ ≤ |(iterExp n z₂).im| := fun n ↦ (min_le_right _ _).trans (hlow₂ n)
  let R_disc : ℝ := Real.artanh (1 - (2 * δ) / (R + 1) ^ 2)
  have hq₁_ball : ∀ n : ℕ, orbitPoincarePoint hz₁ n ∈ Metric.closedBall poincareOrigin R_disc :=
    fun n ↦ orbitPoincarePoint_mem_closedBall_of_bounds hz₁ hδ hR₁_le hδ₁_le n
  have hq₂_ball : ∀ n : ℕ, orbitPoincarePoint hz₂ n ∈ Metric.closedBall poincareOrigin R_disc :=
    fun n ↦ orbitPoincarePoint_mem_closedBall_of_bounds hz₂ hδ hR₂_le hδ₂_le n
  obtain ⟨K, hK⟩ := exists_nat_gt ((R + Real.pi) / (2 * Real.pi))
  have hc_bound : ∀ m : ℕ, Int.natAbs (c m) ≤ K := by
    intro m
    have hs := hz₁.1 m
    rw [mem_strip_iff] at hs
    push_cast at hs
    have him_abs : |(iterExp m z₁).im| ≤ R := (Complex.abs_im_le_norm _).trans (hR₁_le m)
    have h2pi_mul : |(c m : ℝ) * (2 * Real.pi)| ≤ R + Real.pi := by
      rw [abs_le]
      constructor <;> linarith [abs_le.mp him_abs, hs.1, hs.2]
    rw [abs_mul, abs_of_pos Real.two_pi_pos] at h2pi_mul
    have hlt : |(c m : ℝ)| < K := lt_of_le_of_lt ((le_div_iff₀ Real.two_pi_pos).mpr h2pi_mul) hK
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, Nat.cast_lt] at hlt
    exact hlt.le
  let B : Set TauCeti.PoincareDisc := Metric.closedBall poincareOrigin R_disc
  let d₀ : ℝ := dist (orbitPoincarePoint hz₁ 0) (orbitPoincarePoint hz₂ 0)
  have hd₀_pos : 0 < d₀ := dist_pos.mpr hq0_ne
  let C : Set (TauCeti.PoincareDisc × TauCeti.PoincareDisc) :=
    (B ×ˢ B) ∩ {pq | d₀ ≤ dist pq.1 pq.2}
  have hC_compact : IsCompact C :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
      (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  have hC_ne : C.Nonempty := ⟨⟨orbitPoincarePoint hz₁ 0, orbitPoincarePoint hz₂ 0⟩,
    ⟨hq₁_ball 0, hq₂_ball 0⟩, show d₀ ≤ dist _ _ from le_rfl⟩
  let S : Finset (ℕ × Bool) := Finset.range (K + 1) ×ˢ (Finset.univ : Finset Bool)
  have hS_ne : S.Nonempty := ⟨⟨0, true⟩, Finset.mk_mem_product
    (Finset.mem_range.mpr (Nat.zero_lt_succ K)) (Finset.mem_univ true)⟩
  let gapFn := pairStepGap C hC_compact hC_ne
  let ε : ℝ := (S.image gapFn).min' (Finset.Nonempty.image hS_ne gapFn)
  have hε_pos : 0 < ε := (Finset.lt_min'_iff _ _).mpr fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨kt, _, rfl⟩
    exact pairStepGap_pos hC_compact hC_ne hd₀_pos (fun _ hpq ↦ hpq.2) kt
  have hgrowth : ∀ n : ℕ, d₀ + (n : ℝ) * ε ≤
      dist (orbitPoincarePoint hz₁ n) (orbitPoincarePoint hz₂ n) := by
    intro n
    induction n with
    | zero => simp [d₀]
    | succ n ih =>
      let k : ℕ := Int.natAbs (c (n + 1))
      let τ : Bool := decide (imSign (iterExp (n + 1) z₁) = imSign (iterExp (n + 2) z₁))
      have hkt_mem : (k, τ) ∈ S := Finset.mk_mem_product
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (hc_bound (n + 1)))) (Finset.mem_univ τ)
      have hstep₁ := orbitPoincarePoint_step hz₁ n
      have hstep₂ : orbitPoincarePoint hz₂ n =
          poincareStepOp k τ (orbitPoincarePoint hz₂ (n + 1)) := by
        have hτ2 : decide (imSign (iterExp (n + 1) z₂) = imSign (iterExp (n + 2) z₂)) = τ := by
          dsimp [τ]; rw [hsign (n + 1), hsign (n + 2)]
        rw [← hτ2]
        exact orbitPoincarePoint_step hz₂ n
      have hle_succ : dist (orbitPoincarePoint hz₁ n) (orbitPoincarePoint hz₂ n) ≤
          dist (orbitPoincarePoint hz₁ (n + 1)) (orbitPoincarePoint hz₂ (n + 1)) := by
        rw [hstep₁, hstep₂]
        exact dist_poincareStepOp_le k τ _ _
      have hpq_mem : (orbitPoincarePoint hz₁ (n + 1), orbitPoincarePoint hz₂ (n + 1)) ∈ C :=
        ⟨⟨hq₁_ball (n + 1), hq₂_ball (n + 1)⟩,
          ((le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hε_pos.le)).trans ih).trans
            hle_succ⟩
      have hε_le_gap : ε ≤ gapFn (k, τ) :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem gapFn hkt_mem)
      have hgap_step := pairStepGap_le hC_compact hC_ne (k, τ) hpq_mem
      change pairStepGap C hC_compact hC_ne (k, τ) ≤
        dist (orbitPoincarePoint hz₁ (n + 1)) (orbitPoincarePoint hz₂ (n + 1)) -
        dist (poincareStepOp k τ (orbitPoincarePoint hz₁ (n + 1)))
          (poincareStepOp k τ (orbitPoincarePoint hz₂ (n + 1))) at hgap_step
      rw [← hstep₁, ← hstep₂] at hgap_step
      push_cast
      linarith
  have hupper : ∀ n : ℕ,
      dist (orbitPoincarePoint hz₁ n) (orbitPoincarePoint hz₂ n) ≤ 2 * R_disc := fun n ↦ by
    have h1 : dist (orbitPoincarePoint hz₁ n) poincareOrigin ≤ R_disc :=
      Metric.mem_closedBall.mp (hq₁_ball n)
    have h2 : dist (orbitPoincarePoint hz₂ n) poincareOrigin ≤ R_disc :=
      Metric.mem_closedBall.mp (hq₂_ball n)
    linarith [dist_triangle_right (orbitPoincarePoint hz₁ n) (orbitPoincarePoint hz₂ n)
      poincareOrigin]
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * R_disc) / ε)
  have h1 : 2 * R_disc < (N : ℝ) * ε := (div_lt_iff₀ hε_pos).mp hN
  linarith [hgrowth N, hupper N]

private lemma exists_pair_superset_itineraryBoundedSet (c : Itinerary) :
    ∃ a b : ℂ, itineraryBoundedSet c ⊆ ({a, b} : Set ℂ) := by
  by_cases h1 : (itineraryBoundedSet c).Nonempty
  · obtain ⟨a, ha⟩ := h1
    by_cases h2 : (itineraryBoundedSet c \ {a}).Nonempty
    · obtain ⟨b, hb⟩ := h2
      refine ⟨a, b, fun z hz ↦ ?_⟩
      rcases exists_pair_forall_imSign_eq ha hb.1 hz with h12 | h23 | h13
      · exact (hb.2 (eq_of_forall_imSign_eq ha hb.1 h12).symm).elim
      · simp [eq_of_forall_imSign_eq hb.1 hz h23]
      · simp [eq_of_forall_imSign_eq ha hz h13]
    · rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h2
      exact ⟨a, a, fun z hz ↦ by simpa using h2 hz⟩
  · rw [Set.not_nonempty_iff_eq_empty] at h1
    exact ⟨0, 0, by simp [h1]⟩

/-- For every itinerary $\mathbf{c}$, the bounded-orbit set $\Lambda_{\mathbf{c}}^{\mathrm{bd}}$ is
finite. -/
theorem itineraryBoundedSet_finite (c : Itinerary) :
    (itineraryBoundedSet c).Finite := by
  obtain ⟨a, b, hsub⟩ := exists_pair_superset_itineraryBoundedSet c
  exact Set.Finite.subset (by simp : ({a, b} : Set ℂ).Finite) hsub

/-- For every itinerary $\mathbf{c}$, the bounded-orbit set $\Lambda_{\mathbf{c}}^{\mathrm{bd}}$
contains at most $2$ points. -/
theorem ncard_itineraryBoundedSet_le_two (c : Itinerary) :
    (itineraryBoundedSet c).ncard ≤ 2 := by
  obtain ⟨a, b, hsub⟩ := exists_pair_superset_itineraryBoundedSet c
  calc (itineraryBoundedSet c).ncard
      ≤ ({a, b} : Set ℂ).ncard := Set.ncard_le_ncard hsub (by simp)
    _ ≤ ({b} : Set ℂ).ncard + 1 := Set.ncard_insert_le a {b}
    _ = 2 := by simp

/-- For every itinerary $\mathbf{c}$, $\dim_H(\Lambda_{\mathbf{c}}^{\mathrm{bd}}) = 0$. -/
theorem dimH_itineraryBoundedSet_eq_zero (c : Itinerary) :
    dimH (itineraryBoundedSet c) = 0 :=
  (itineraryBoundedSet_finite c).countable.dimH_zero

/-- Every point $z \in \Lambda_{\mathbf{c}} \setminus \Lambda_{\mathbf{c}}^{\mathrm{bd}}$ with
unbounded orbit eventually enters $H_M^+$ for every $M \in \mathbb{R}$. -/
theorem exists_iterExp_mem_closedRightHalfPlane_of_unbounded {z : ℂ}
    (hubd : ¬ Bornology.IsBounded (Set.range fun n ↦ iterExp n z)) (M : ℝ) :
    ∃ k : ℕ, iterExp k z ∈ closedRightHalfPlane M := by
  by_contra hnot
  push Not at hnot
  have hre_lt : ∀ n : ℕ, (iterExp n z).re < M := fun n ↦ by
    have := hnot n
    rwa [mem_closedRightHalfPlane_iff, not_le] at this
  have hnorm_le : ∀ n : ℕ, ‖iterExp n z‖ ≤ max ‖z‖ (Real.exp M) := by
    intro n
    rcases n with _ | n
    · exact le_max_left _ _
    · rw [iterExp_succ, Complex.norm_exp]
      exact (Real.exp_lt_exp.mpr (hre_lt n)).le.trans (le_max_right _ _)
  exact hubd ((Metric.isBounded_iff_subset_closedBall 0).mpr ⟨max ‖z‖ (Real.exp M), by
    rintro _ ⟨n, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hnorm_le n⟩)

end Papers.arxiv_2608_16445

