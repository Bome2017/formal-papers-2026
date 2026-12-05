module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Fradelizi, Auttawich Manui,
   Cheikh Saliou Ndiaye, and Artem Zvavitch, "Volume and Projection Inequalities II: Determinants
   and $L_p$-Sums", arXiv:2608.24081, https://arxiv.org/abs/2608.24081. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Geometry.Convex.MixedVolume.SurfaceAreaMeasure
public import Papers.arxiv_2608_24081.PlanarCounterBodies

import PaperLib.Geometry.Convex.ConvexJoin
import PaperLib.Geometry.Convex.MixedVolume.Properties
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.Sign

/-!
# Vanishing of Surface Area Measure at $\pm e_1$ for the Planar Limit Body $K_0$

This module proves that the mixed surface area measure $S_{K_0}$ of the planar limit body
$K_0 = A \oplus_p B_0 \subset \mathbb{R}^2$ ($1 < p < 2$) assigns zero mass to the two
vertical unit normals $\pm e_1 = (0, \pm 1)$:

1. **`volume_real_convexJoin_singleton_sub_le`**: enlarging $K_0$ to
   $K_0' = \mathrm{conv}(K_0 \cup \{(1 + \varepsilon) e_1\})$ adds a boundary cap whose volume is
   $O(\varepsilon^{1 + 1/q})$, where $q = p / (p - 1)$ is the Hölder conjugate exponent.
2. **`mixedSurfaceAreaMeasure_planarCounterK_zero_pair_eq_zero`**: by monotonicity of mixed
   volumes, $\varepsilon S_{K_0}(\{e_1\}) \le 2(\mathrm{vol}_2(K_0') - \mathrm{vol}_2(K_0)) =
   O(\varepsilon^{1 + 1/q})$, so $S_{K_0}(\{e_1\}) = 0$, and $S_{K_0}(\{-e_1\}) = 0$ by
   central symmetry $K_0 = -K_0$.

## Main declarations

- `Papers.arxiv_2608_24081.mixedSurfaceAreaMeasure_planarCounterK_zero_pair_eq_zero`

## Source correspondence

- Section 2.1 (L620–682): `mixedSurfaceAreaMeasure_planarCounterK_zero_pair_eq_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped BigOperators ENNReal Matrix Pointwise RealInnerProductSpace

namespace Papers.arxiv_2608_24081

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private def e₁ : E2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

private lemma norm_e₁ : ‖e₁‖ = 1 := by simp [e₁]

private lemma rpow_rpow_inv {x p : ℝ} (hx : 0 ≤ x) (hp : 0 < p) : (x ^ (1 / p)) ^ p = x := by
  rw [← Real.rpow_mul hx, one_div_mul_cancel hp.ne', Real.rpow_one]

private lemma rpow_inv_rpow {x p : ℝ} (hx : 0 ≤ x) (hp : 0 < p) : (x ^ p) ^ (1 / p) = x := by
  rw [← Real.rpow_mul hx, mul_one_div_cancel hp.ne', Real.rpow_one]

private lemma mul_sign_self (x : ℝ) : x * Real.sign x = |x| := by
  rcases lt_trichotomy x 0 with h | rfl | h <;>
    simp [Real.sign_of_neg, Real.sign_of_pos, abs_of_neg, abs_of_pos, *]

private lemma eq_of_innerSupportFun_eq {K L : ConvexBody E2}
    (h : ∀ u : E2, K.innerSupportFun u = L.innerSupportFun u) : K = L := by
  apply ConvexBody.eq_iff_supportFun_eq.mpr
  ext φ
  set u : E2 := (InnerProductSpace.toDual ℝ E2).symm φ
  have hφ : φ = InnerProductSpace.toDual ℝ E2 u :=
    ((InnerProductSpace.toDual ℝ E2).apply_symm_apply φ).symm
  rw [hφ, ← ConvexBody.innerSupportFun_eq_supportFun_toDual,
    ← ConvexBody.innerSupportFun_eq_supportFun_toDual, h u]

private lemma mem_planarCounterK_zero_iff {p q : ℝ} (hp1 : 1 < p) (hpq : Real.HolderConjugate p q)
    (z : E2) :
    z ∈ planarCounterK hp1.le 0 ↔
      (3 : ℝ) ^ (-q / p) * |z 0| ^ q + |z 1| ^ q ≤ 1 := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hq_pos : 0 < q := hpq.symm.pos
  have hq1 : 1 < q := hpq.symm.lt
  rw [← SetLike.mem_coe, Convex.mem_iff_forall_inner_le_supportFun
    (planarCounterK hp1.le 0).isClosed (planarCounterK hp1.le 0).convex
    (planarCounterK hp1.le 0).nonempty (planarCounterK hp1.le 0).isCompact.isBounded]
  have hinner_eq : ∀ u : E2, (planarCounterK hp1.le 0).innerSupportFun u =
      (3 * |u 0| ^ p + |u 1| ^ p) ^ (1 / p) := by
    intro u
    rw [innerSupportFun_planarCounterK]
    simp only [zero_div, zero_mul, mul_zero, sub_zero, add_zero]
    congr 1; ring
  simp_rw [Convex.supportFun_eq_innerSupportFun, hinner_eq]
  constructor
  · intro hle
    let a : ℝ := (3 : ℝ) ^ (-1 / p) * |z 0|
    let b : ℝ := |z 1|
    have ha0 : 0 ≤ a := by positivity
    have hb0 : 0 ≤ b := abs_nonneg _
    let u : E2 := WithLp.toLp 2
      ![Real.sign (z 0) * (3 : ℝ) ^ (-1 / p) * a ^ (q - 1), Real.sign (z 1) * b ^ (q - 1)]
    have hinner : ⟪z, u⟫ = a ^ q + b ^ q := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [star_trivial, u, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hz0 : Real.sign (z 0) * (3 : ℝ) ^ (-1 / p) * a ^ (q - 1) * z 0 = a ^ q := by
        rw [show Real.sign (z 0) * (3 : ℝ) ^ (-1 / p) * a ^ (q - 1) * z 0 =
          ((3 : ℝ) ^ (-1 / p) * (z 0 * Real.sign (z 0))) * a ^ (q - 1) by ring, mul_sign_self]
        change a * a ^ (q - 1) = a ^ q
        rcases eq_or_ne a 0 with ha | ha
        · have ha' : a = 0 := ha; simp [ha', Real.zero_rpow hq_pos.ne']
        · rw [← Real.rpow_one_add' ha0 (by linarith : 1 + (q - 1) ≠ 0), add_sub_cancel]
      have hz1 : Real.sign (z 1) * b ^ (q - 1) * z 1 = b ^ q := by
        rw [show Real.sign (z 1) * b ^ (q - 1) * z 1 =
          (z 1 * Real.sign (z 1)) * b ^ (q - 1) by ring, mul_sign_self]
        rcases eq_or_ne b 0 with hb | hb
        · have hb' : b = 0 := hb
          have hz1_zero : z 1 = 0 := abs_eq_zero.mp hb'
          simp [hz1_zero, hb', Real.zero_rpow hq_pos.ne']
        · rw [← Real.rpow_one_add' hb0 (by linarith : 1 + (q - 1) ≠ 0), add_sub_cancel]
      rw [hz0, hz1]
    have hpow_u : 3 * |u 0| ^ p + |u 1| ^ p = a ^ q + b ^ q := by
      simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hup0 : 3 * |Real.sign (z 0) * (3 : ℝ) ^ (-1 / p) * a ^ (q - 1)| ^ p = a ^ q := by
        by_cases hz : z 0 = 0
        · simp [hz, a, Real.zero_rpow (by linarith : q - 1 ≠ 0), Real.zero_rpow hp_pos.ne',
            Real.zero_rpow hq_pos.ne']
        · have hs : |Real.sign (z 0)| = 1 := by
            rcases Real.sign_apply_eq_of_ne_zero (z 0) hz with h | h <;> simp [h]
          rw [abs_mul, abs_mul, hs, one_mul, abs_of_pos (by positivity : 0 < (3 : ℝ) ^ (-1 / p)),
            abs_of_nonneg (Real.rpow_nonneg ha0 _),
            Real.mul_rpow (by positivity) (Real.rpow_nonneg ha0 _),
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_mul ha0,
            hpq.symm.sub_one_mul_conj, show -1 / p * p = -1 by field_simp [hp_pos.ne'],
            Real.rpow_neg_one]
          ring
      have hup1 : |Real.sign (z 1) * b ^ (q - 1)| ^ p = b ^ q := by
        by_cases hz : z 1 = 0
        · simp [hz, b, Real.zero_rpow (by linarith : q - 1 ≠ 0), Real.zero_rpow hp_pos.ne',
            Real.zero_rpow hq_pos.ne']
        · have hs : |Real.sign (z 1)| = 1 := by
            rcases Real.sign_apply_eq_of_ne_zero (z 1) hz with h | h <;> simp [h]
          rw [abs_mul, hs, one_mul, abs_of_nonneg (Real.rpow_nonneg hb0 _),
            ← Real.rpow_mul hb0, hpq.symm.sub_one_mul_conj]
      rw [hup0, hup1]
    have htest := hle u
    rw [hinner, hpow_u] at htest
    have haq : a ^ q = (3 : ℝ) ^ (-q / p) * |z 0| ^ q := by
      dsimp [a]
      rw [Real.mul_rpow (by positivity) (abs_nonneg _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      ring_nf
    rw [← haq]; by_contra hgt; push Not at hgt
    have hlt := Real.rpow_lt_rpow_of_exponent_lt hgt (by rw [div_lt_one hp_pos]; exact hp1)
    rw [Real.rpow_one] at hlt; linarith
  · intro hsum u
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [star_trivial]
    have hhol := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) hpq.symm
      (fun i _ ↦ by
        fin_cases i
        · simp only [Fin.zero_eta, Matrix.cons_val_zero]; positivity
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; positivity)
      (fun i _ ↦ by
        fin_cases i
        · simp only [Fin.zero_eta, Matrix.cons_val_zero]; positivity
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; positivity)
      (f := ![(3 : ℝ) ^ (-1 / p) * |z 0|, |z 1|])
      (g := ![(3 : ℝ) ^ (1 / p) * |u 0|, |u 1|])
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hhol
    have h3 : (3 : ℝ) ^ (-1 / p) * (3 : ℝ) ^ (1 / p) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), neg_div, neg_add_cancel, Real.rpow_zero]
    have hprod0 : (3 : ℝ) ^ (-1 / p) * |z 0| * ((3 : ℝ) ^ (1 / p) * |u 0|) = |z 0| * |u 0| := by
      calc _ = ((3 : ℝ) ^ (-1 / p) * (3 : ℝ) ^ (1 / p)) * (|z 0| * |u 0|) := by ring
        _ = |z 0| * |u 0| := by rw [h3, one_mul]
    have hfq : ((3 : ℝ) ^ (-1 / p) * |z 0|) ^ q + |z 1| ^ q ≤ 1 := by
      rw [Real.mul_rpow (by positivity) (abs_nonneg _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      convert hsum using 2; ring_nf
    have hgp : ((3 : ℝ) ^ (1 / p) * |u 0|) ^ p + |u 1| ^ p = 3 * |u 0| ^ p + |u 1| ^ p := by
      rw [Real.mul_rpow (by positivity) (abs_nonneg _),
        rpow_rpow_inv (by norm_num : (0 : ℝ) ≤ 3) hp_pos]
    rw [hprod0, hgp] at hhol
    have hfq_le : (((3 : ℝ) ^ (-1 / p) * |z 0|) ^ q + |z 1| ^ q) ^ (1 / q) ≤ 1 :=
      Real.rpow_le_one (by positivity) hfq (by positivity)
    calc u 0 * z 0 + u 1 * z 1 ≤ |z 0| * |u 0| + |z 1| * |u 1| :=
          add_le_add ((le_abs_self _).trans_eq (by rw [abs_mul, mul_comm]))
            ((le_abs_self _).trans_eq (by rw [abs_mul, mul_comm]))
      _ ≤ 1 * (3 * |u 0| ^ p + |u 1| ^ p) ^ (1 / p) :=
          hhol.trans (mul_le_mul_of_nonneg_right hfq_le (by positivity))
      _ = (3 * |u 0| ^ p + |u 1| ^ p) ^ (1 / p) := one_mul _

private lemma rpow_sub_rpow_le_two_mul_q {q ε : ℝ} (hq1 : 1 < q) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / (4 * q)) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 + ε) :
    y ^ q - x ^ q ≤ 2 * q * (y - x) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq1
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  obtain ⟨c, hc, hmc⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ q)
    (fun s ↦ q * s ^ (q - 1)) hlt
    (fun s _ ↦ (Real.hasDerivAt_rpow_const (Or.inr hq1.le)).continuousAt.continuousWithinAt)
    (fun s _ ↦ Real.hasDerivAt_rpow_const (Or.inr hq1.le))
  have hc_le : c ^ (q - 1) ≤ (1 + ε) ^ (q - 1) :=
    Real.rpow_le_rpow (hx.trans hc.1.le) (hc.2.le.trans hy) (by linarith)
  have h1pe_le : (1 + ε) ^ (q - 1) ≤ (1 + ε) ^ q :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h1pe_q : (1 + ε) ^ q ≤ 2 := by
    obtain ⟨d, hd, hmd⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ q)
      (fun s ↦ q * s ^ (q - 1)) (by linarith : (1 : ℝ) < 1 + ε)
      (fun s _ ↦ (Real.hasDerivAt_rpow_const (Or.inr hq1.le)).continuousAt.continuousWithinAt)
      (fun s _ ↦ Real.hasDerivAt_rpow_const (Or.inr hq1.le))
    have hd_le : d ^ (q - 1) ≤ (1 + ε) ^ q :=
      (Real.rpow_le_rpow (by linarith [hd.1]) hd.2.le (by linarith)).trans h1pe_le
    have hsl1 : ((1 + ε) ^ q - 1) / ε ≤ q * (1 + ε) ^ q := by
      have h1 : ((1 + ε) ^ q - 1) / ε = q * d ^ (q - 1) := by
        simpa [Real.one_rpow, add_sub_cancel_left] using hmd.symm
      rw [h1]; exact mul_le_mul_of_nonneg_left hd_le hq_pos.le
    rw [div_le_iff₀ hε0] at hsl1
    have : q * ε ≤ 1 / 4 := by
      have := mul_le_mul_of_nonneg_left hε1 hq_pos.le
      have hq4 : q * (1 / (4 * q)) = 1 / 4 := by field_simp [hq_pos.ne']
      linarith
    nlinarith
  have hsl : (y ^ q - x ^ q) / (y - x) ≤ 2 * q := by rw [← hmc]; nlinarith
  rwa [div_le_iff₀ (sub_pos.mpr hlt)] at hsl

private lemma convexJoin_singleton_diff_strip {p q ε : ℝ} (hp1 : 1 < p)
    (hpq : Real.HolderConjugate p q) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / (4 * q))
    (hε3 : ε ≤ (2 : ℝ) ^ ((q - 1) / q) - 1)
    {w : E2}
    (hw : w ∈ (((planarCounterK hp1.le 0).convexJoin
      (ConvexBody.singleton ((1 + ε) • e₁)) : ConvexBody E2) : Set E2) \
      ((planarCounterK hp1.le 0 : ConvexBody E2) : Set E2)) :
    1 - (4 * q / (1 - (1 / 2 : ℝ) ^ (q - 1)) +
      4 * q / ((q - 1) * (1 / 2 : ℝ) ^ q) + 4) * ε ≤ w 1 ∧
      w 1 ≤ 1 + ε ∧ (3 : ℝ) ^ (-q / p) * |w 0| ^ q + |w 1| ^ q ≤ 1 + 2 * q * ε := by
  have hq_pos : 0 < q := hpq.symm.pos
  have hq1 : 1 < q := hpq.symm.lt
  let c₀ : ℝ := (3 : ℝ) ^ (-q / p)
  have hc₀_pos : 0 < c₀ := by positivity
  have hhalf_lt1 : (1 / 2 : ℝ) ^ (q - 1) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hhalf_pos : 0 < (1 / 2 : ℝ) ^ (q - 1) := by positivity
  let C₁ : ℝ := 4 * q / (1 - (1 / 2 : ℝ) ^ (q - 1)) +
    4 * q / ((q - 1) * (1 / 2 : ℝ) ^ q) + 4
  let K₀ : ConvexBody E2 := planarCounterK hp1.le 0
  let pε : E2 := (1 + ε) • e₁
  obtain ⟨hw', hw_not⟩ := hw
  change w ∈ ((K₀.convexJoin (ConvexBody.singleton pε) : ConvexBody E2) : Set E2) at hw'
  rw [ConvexBody.coe_convexJoin, ConvexBody.coe_singleton,
    K₀.convex.convexHull_union (convex_singleton pε) K₀.nonempty (singleton_nonempty pε)] at hw'
  obtain ⟨z, hz, hw_y⟩ := Set.mem_iUnion₂.mp hw'
  obtain ⟨y, hy, hw_seg⟩ := Set.mem_iUnion₂.mp hw_y
  rw [Set.mem_singleton_iff] at hy; subst hy
  rw [segment_eq_image] at hw_seg
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hw_seg
  have hz_mem := (mem_planarCounterK_zero_iff hp1 hpq z).mp hz
  have hz1_abs : |z 1| ≤ 1 := by
    by_contra hgt; push Not at hgt
    have h1 := Real.one_lt_rpow hgt hq_pos
    nlinarith [Real.rpow_nonneg (abs_nonneg (z 0)) q]
  have hw0_eq : ((1 - t) • z + t • pε) 0 = (1 - t) * z 0 := by simp [pε, e₁]
  have hw1_eq : ((1 - t) • z + t • pε) 1 = (1 - t) * z 1 + t * (1 + ε) := by simp [pε, e₁]
  have hw1_upper : ((1 - t) • z + t • pε) 1 ≤ 1 + ε := by
    rw [hw1_eq]; nlinarith [(abs_le.mp hz1_abs).2]
  have hnot_ineq : 1 < c₀ * |((1 - t) • z + t • pε) 0| ^ q + |((1 - t) • z + t • pε) 1| ^ q := by
    by_contra hle; push Not at hle
    exact hw_not ((mem_planarCounterK_zero_iff hp1 hpq _).mpr hle)
  have hw0_pow : c₀ * |((1 - t) • z + t • pε) 0| ^ q ≤ (1 - t) ^ q * (1 - |z 1| ^ q) := by
    rw [hw0_eq, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1),
      Real.mul_rpow (sub_nonneg.mpr ht1) (abs_nonneg _)]
    calc c₀ * ((1 - t) ^ q * |z 0| ^ q) = (1 - t) ^ q * (c₀ * |z 0| ^ q) := by ring
      _ ≤ (1 - t) ^ q * (1 - |z 1| ^ q) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (sub_nonneg.mpr ht1) _)
  have hw1_pos : 0 < ((1 - t) • z + t • pε) 1 := by
    by_contra hle; push Not at hle
    rw [hw1_eq] at hle
    have hz1_neg : z 1 ≤ 0 := by
      have ht_lt1 : t < 1 := by
        by_contra hge; push Not at hge
        have ht_eq : t = 1 := le_antisymm ht1 hge
        subst ht_eq; linarith
      have h1mt_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
      have ht1pe_nn : 0 ≤ t * (1 + ε) := by positivity
      by_contra hz1_pos; push Not at hz1_pos
      have : 0 < (1 - t) * z 1 := mul_pos h1mt_pos hz1_pos
      linarith
    have habs_w1 : |((1 - t) • z + t • pε) 1| ≤ (1 - t) * |z 1| := by
      rw [hw1_eq, abs_of_nonpos hle, abs_of_nonpos hz1_neg]
      linarith [show 0 ≤ t * (1 + ε) by positivity]
    have hsum_le : c₀ * |((1 - t) • z + t • pε) 0| ^ q + |((1 - t) • z + t • pε) 1| ^ q ≤ 1 := by
      calc _ ≤ (1 - t) ^ q * (1 - |z 1| ^ q) + ((1 - t) * |z 1|) ^ q :=
            add_le_add hw0_pow (Real.rpow_le_rpow (abs_nonneg _) habs_w1 hq_pos.le)
        _ = (1 - t) ^ q := by rw [Real.mul_rpow (sub_nonneg.mpr ht1) (abs_nonneg _)]; ring
        _ ≤ 1 := Real.rpow_le_one (sub_nonneg.mpr ht1) (by linarith) hq_pos.le
    linarith
  have hconv_base : ((1 - t) * |z 1| + t) ^ q ≤ (1 - t) * |z 1| ^ q + t := by
    simpa [smul_eq_mul] using (convexOn_rpow hq1.le).2 (mem_Ici.mpr (abs_nonneg (z 1)))
      (mem_Ici.mpr zero_le_one) (sub_nonneg.mpr ht1) ht0 (by ring)
  have hpow_w1 : (((1 - t) • z + t • pε) 1) ^ q ≤ (1 - t) * |z 1| ^ q + t + 2 * q * t * ε := by
    rcases le_total (((1 - t) • z + t • pε) 1) ((1 - t) * |z 1| + t) with hle_b | hgt_b
    · exact ((Real.rpow_le_rpow hw1_pos.le hle_b hq_pos.le).trans hconv_base).trans
        (by linarith [show 0 ≤ 2 * q * t * ε by positivity])
    · have hm := rpow_sub_rpow_le_two_mul_q hq1 hε0 hε1
        (by positivity : 0 ≤ (1 - t) * |z 1| + t) hgt_b hw1_upper
      rw [hw1_eq] at hm ⊢
      have hdiff : ((1 - t) * z 1 + t * (1 + ε)) - ((1 - t) * |z 1| + t) ≤ t * ε := by
        calc ((1 - t) * z 1 + t * (1 + ε)) - ((1 - t) * |z 1| + t) =
              (1 - t) * (z 1 - |z 1|) + t * ε := by ring
          _ ≤ 0 + t * ε := add_le_add_left
              (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1)
                (sub_nonpos.mpr (le_abs_self (z 1)))) _
          _ = t * ε := zero_add _
      have h2q : 2 * q * (((1 - t) * z 1 + t * (1 + ε)) - ((1 - t) * |z 1| + t)) ≤
          2 * q * t * ε := by
        calc 2 * q * (((1 - t) * z 1 + t * (1 + ε)) - ((1 - t) * |z 1| + t)) ≤
              2 * q * (t * ε) := mul_le_mul_of_nonneg_left hdiff (by positivity)
          _ = 2 * q * t * ε := by ring
      linarith [hm, hconv_base, h2q]
  have h_upper_t : c₀ * |((1 - t) • z + t • pε) 0| ^ q + |((1 - t) • z + t • pε) 1| ^ q ≤
      1 + 2 * q * t * ε - ((1 - t) - (1 - t) ^ q) * (1 - |z 1| ^ q) := by
    rw [abs_of_pos hw1_pos]
    calc _ ≤ (1 - t) ^ q * (1 - |z 1| ^ q) + ((1 - t) * |z 1| ^ q + t + 2 * q * t * ε) :=
          add_le_add hw0_pow hpow_w1
      _ = 1 + 2 * q * t * ε - ((1 - t) - (1 - t) ^ q) * (1 - |z 1| ^ q) := by ring
  have h_upper_q : c₀ * |((1 - t) • z + t • pε) 0| ^ q + |((1 - t) • z + t • pε) 1| ^ q ≤
      1 + 2 * q * ε := by
    have h1 : 0 ≤ ((1 - t) - (1 - t) ^ q) * (1 - |z 1| ^ q) :=
      mul_nonneg (sub_nonneg.mpr (Real.rpow_le_self_of_le_one (sub_nonneg.mpr ht1)
        (by linarith) hq1.le)) (sub_nonneg.mpr (Real.rpow_le_one (abs_nonneg _) hz1_abs hq_pos.le))
    have h2 : 2 * q * t * ε ≤ 2 * q * ε := by
      calc 2 * q * t * ε = (2 * q * ε) * t := by ring
        _ ≤ (2 * q * ε) * 1 := mul_le_mul_of_nonneg_left ht1 (by positivity)
        _ = 2 * q * ε := by ring
    linarith
  have hgap : ((1 - t) - (1 - t) ^ q) * (1 - |z 1| ^ q) < 2 * q * t * ε := by linarith
  have ht_pos : 0 < t := by
    by_contra hle; push Not at hle
    have ht_eq : t = 0 := le_antisymm hle ht0; subst ht_eq; simp at hgap
  have hz1_rpow_le : |z 1| ^ q ≤ |z 1| :=
    Real.rpow_le_self_of_le_one (abs_nonneg _) hz1_abs hq1.le
  refine ⟨?_, hw1_upper, h_upper_q⟩
  rw [hw1_eq]
  rcases le_or_gt (z 1) 0 with hz1_le0 | hz1_pos
  · have hw1_le_t : (1 - t) * z 1 + t * (1 + ε) ≤ t * (1 + ε) := by
      linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1) hz1_le0]
    rcases le_total t (1 / 2) with ht_half | ht_half
    · exfalso
      have h1pe_pow : (1 + ε) ^ q ≤ (2 : ℝ) ^ (q - 1) := by
        calc (1 + ε) ^ q ≤ ((2 : ℝ) ^ ((q - 1) / q)) ^ q :=
              Real.rpow_le_rpow (by positivity) (by linarith) hq_pos.le
          _ = (2 : ℝ) ^ (q - 1) := by
              rw [← Real.rpow_mul zero_le_two, div_mul_cancel₀ _ hq_pos.ne']
      have ht_pow_le : t ^ q ≤ (1 / 2 : ℝ) ^ (q - 1) * t := by
        calc t ^ q = t ^ (q - 1) * t := by
              rw [← Real.rpow_add_one' ht0 (by linarith)]; ring_nf
          _ ≤ (1 / 2 : ℝ) ^ (q - 1) * t :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht0 ht_half (by linarith)) ht0
      have hw1_q : |((1 - t) • z + t • pε) 1| ^ q ≤ t := by
        rw [abs_of_pos hw1_pos, hw1_eq]
        calc ((1 - t) * z 1 + t * (1 + ε)) ^ q ≤ (t * (1 + ε)) ^ q :=
              Real.rpow_le_rpow (by rw [← hw1_eq]; exact hw1_pos.le) hw1_le_t hq_pos.le
          _ = t ^ q * (1 + ε) ^ q := Real.mul_rpow ht0 (by positivity)
          _ ≤ ((1 / 2 : ℝ) ^ (q - 1) * t) * (2 : ℝ) ^ (q - 1) :=
              mul_le_mul ht_pow_le h1pe_pow (by positivity) (by positivity)
          _ = t * (((1 / 2 : ℝ) * 2) ^ (q - 1)) := by
              rw [Real.mul_rpow (by norm_num) zero_le_two]; ring
          _ = t := by norm_num
      have hw0_le : c₀ * |((1 - t) • z + t • pε) 0| ^ q ≤ (1 - t) ^ q :=
        hw0_pow.trans (mul_le_of_le_one_right (Real.rpow_nonneg (sub_nonneg.mpr ht1) _)
          (sub_le_self 1 (Real.rpow_nonneg (abs_nonneg _) _)))
      have h1mt_le : (1 - t) ^ q ≤ 1 - t :=
        Real.rpow_le_self_of_le_one (sub_nonneg.mpr ht1) (by linarith) hq1.le
      linarith
    · have hpow_le : (1 - t) ^ q ≤ (1 / 2 : ℝ) ^ (q - 1) * (1 - t) := by
        calc (1 - t) ^ q = (1 - t) ^ (q - 1) * (1 - t) := by
              rw [← Real.rpow_add_one' (sub_nonneg.mpr ht1) (by linarith)]; ring_nf
          _ ≤ (1 / 2 : ℝ) ^ (q - 1) * (1 - t) :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (sub_nonneg.mpr ht1) (by linarith) (by linarith))
                (sub_nonneg.mpr ht1)
      have ht_pow_le : t ^ q ≤ t := Real.rpow_le_self_of_le_one ht0 ht1 hq1.le
      have h1pe_q : (1 + ε) ^ q ≤ 1 + 2 * q * ε := by
        have hm := rpow_sub_rpow_le_two_mul_q hq1 hε0 hε1 zero_le_one
          (by linarith : (1 : ℝ) ≤ 1 + ε) le_rfl
        rw [Real.one_rpow, add_sub_cancel_left] at hm; linarith
      have hw1_q : |((1 - t) • z + t • pε) 1| ^ q ≤ t ^ q + 2 * q * ε := by
        rw [abs_of_pos hw1_pos, hw1_eq]
        have h1 : t ^ q * (1 + 2 * q * ε) = t ^ q + (2 * q * ε) * t ^ q := by ring
        have h2 : (2 * q * ε) * t ^ q ≤ (2 * q * ε) * 1 :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_one ht0 ht1 hq_pos.le) (by positivity)
        calc ((1 - t) * z 1 + t * (1 + ε)) ^ q ≤ (t * (1 + ε)) ^ q :=
              Real.rpow_le_rpow (by rw [← hw1_eq]; exact hw1_pos.le) hw1_le_t hq_pos.le
          _ = t ^ q * (1 + ε) ^ q := Real.mul_rpow ht0 (by positivity)
          _ ≤ t ^ q * (1 + 2 * q * ε) :=
              mul_le_mul_of_nonneg_left h1pe_q (Real.rpow_nonneg ht0 _)
          _ ≤ t ^ q + 2 * q * ε := by linarith
      have hw0_le : c₀ * |((1 - t) • z + t • pε) 0| ^ q ≤ (1 - t) ^ q :=
        hw0_pow.trans (mul_le_of_le_one_right (Real.rpow_nonneg (sub_nonneg.mpr ht1) _)
          (sub_le_self 1 (Real.rpow_nonneg (abs_nonneg _) _)))
      have hden_pos : 0 < 1 - (1 / 2 : ℝ) ^ (q - 1) := sub_pos.mpr hhalf_lt1
      have h1mt_bound : 1 - t ≤ (2 * q / (1 - (1 / 2 : ℝ) ^ (q - 1))) * ε := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
        have h1 : (1 - t) - (1 - t) ^ q < 2 * q * ε := by linarith
        have h2 : (1 - t) * (1 - (1 / 2 : ℝ) ^ (q - 1)) =
            (1 - t) - (1 / 2 : ℝ) ^ (q - 1) * (1 - t) := by ring
        linarith
      have hC1_ge : 4 * q / (1 - (1 / 2 : ℝ) ^ (q - 1)) ≤ C₁ := by
        dsimp [C₁]
        have hpos2 : 0 ≤ 4 * q / ((q - 1) * (1 / 2 : ℝ) ^ q) := by positivity
        linarith
      have hz1_ge_m1 : -1 ≤ z 1 := (abs_le.mp hz1_abs).1
      have h2_1mt : 2 * (1 - t) ≤ C₁ * ε := by
        have : 2 * (1 - t) ≤ (4 * q / (1 - (1 / 2 : ℝ) ^ (q - 1))) * ε := by
          calc 2 * (1 - t) ≤ 2 * ((2 * q / (1 - (1 / 2 : ℝ) ^ (q - 1))) * ε) :=
                mul_le_mul_of_nonneg_left h1mt_bound zero_le_two
            _ = (4 * q / (1 - (1 / 2 : ℝ) ^ (q - 1))) * ε := by ring
        exact this.trans (mul_le_mul_of_nonneg_right hC1_ge hε0.le)
      have h1 : (1 - t) * (-1) ≤ (1 - t) * z 1 :=
        mul_le_mul_of_nonneg_left hz1_ge_m1 (sub_nonneg.mpr ht1)
      have h2 : 0 ≤ t * ε := mul_nonneg ht0 hε0.le
      linarith
  · have hz_abs_eq : |z 1| = z 1 := abs_of_pos hz1_pos
    rcases le_total t (1 / 2) with ht_half | ht_half
    · obtain ⟨c, hc, hmc⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ (q - 1))
        (fun s ↦ (q - 1) * s ^ (q - 2)) (by linarith : 1 - t < 1)
        (fun s hs ↦ (Real.hasDerivAt_rpow_const
          (Or.inl (show s ≠ 0 by linarith [hs.1, ht_half]))).continuousAt.continuousWithinAt)
        (fun s hs ↦ by
          have hd := Real.hasDerivAt_rpow_const (p := q - 1)
            (Or.inl (show s ≠ 0 by linarith [hs.1, ht_half]))
          rwa [show q - 1 - 1 = q - 2 by ring] at hd)
      have hc_ge : (1 / 2 : ℝ) ^ (q - 1) ≤ c ^ (q - 2) := by
        rcases le_total 2 q with hq2 | hq2
        · exact (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
            (by linarith : q - 2 ≤ q - 1)).trans
            (Real.rpow_le_rpow (by positivity) (by linarith [hc.1, ht_half]) (by linarith))
        · have h1 : (1 : ℝ) ≤ c ^ (q - 2) := by
            have := Real.rpow_le_rpow_of_nonpos (by linarith [hc.1, ht_half]) hc.2.le
              (by linarith : q - 2 ≤ 0)
            rwa [Real.one_rpow] at this
          exact (Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)).trans h1
      have hc_pow : (1 / 2 : ℝ) ^ q ≤ (1 - t) * c ^ (q - 2) := by
        calc (1 / 2 : ℝ) ^ q = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (q - 1) := by
              rw [← Real.rpow_one_add' (by norm_num) (by linarith)]; ring_nf
          _ ≤ (1 - t) * c ^ (q - 2) :=
              mul_le_mul (by linarith) hc_ge (by positivity) (by positivity)
      have hslope : 1 - (1 - t) ^ (q - 1) = (q - 1) * c ^ (q - 2) * t := by
        have := (div_eq_iff (by linarith : 1 - (1 - t) ≠ 0)).mp hmc.symm
        simpa [Real.one_rpow] using this
      have hdiff_1mt : (q - 1) * (1 / 2 : ℝ) ^ q * t ≤ (1 - t) - (1 - t) ^ q := by
        have hq_split : (1 - t) ^ q = (1 - t) * (1 - t) ^ (q - 1) := by
          rw [← Real.rpow_one_add' (by linarith : 0 ≤ 1 - t) (by linarith : 1 + (q - 1) ≠ 0),
            add_sub_cancel]
        have hpow_eq : (1 - t) - (1 - t) ^ q = (1 - t) * (1 - (1 - t) ^ (q - 1)) := by
          rw [hq_split]; ring
        rw [hpow_eq, hslope]
        have h1 : (q - 1) * (1 / 2 : ℝ) ^ q ≤ (q - 1) * ((1 - t) * c ^ (q - 2)) :=
          mul_le_mul_of_nonneg_left hc_pow (by linarith)
        calc (q - 1) * (1 / 2 : ℝ) ^ q * t ≤
              (q - 1) * ((1 - t) * c ^ (q - 2)) * t :=
            mul_le_mul_of_nonneg_right h1 ht0
          _ = (1 - t) * ((q - 1) * c ^ (q - 2) * t) := by ring
      have hden_pos : 0 < (q - 1) * (1 / 2 : ℝ) ^ q := by positivity
      have hprod : ((q - 1) * (1 / 2 : ℝ) ^ q * (1 - z 1)) * t < (2 * q * ε) * t := by
        have h1 : (q - 1) * (1 / 2 : ℝ) ^ q * t * (1 - z 1) ≤
            ((1 - t) - (1 - t) ^ q) * (1 - |z 1| ^ q) :=
          mul_le_mul hdiff_1mt (by linarith [hz1_rpow_le, hz_abs_eq])
            (sub_nonneg.mpr (by linarith [hz1_abs, hz_abs_eq]))
            (sub_nonneg.mpr (Real.rpow_le_self_of_le_one (sub_nonneg.mpr ht1)
              (by linarith) hq1.le))
        linarith
      have hz1_gap : 1 - z 1 ≤ (2 * q / ((q - 1) * (1 / 2 : ℝ) ^ q)) * ε := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
        have h1 := lt_of_mul_lt_mul_right hprod ht0
        linarith [show (1 - z 1) * ((q - 1) * (1 / 2 : ℝ) ^ q) =
          (q - 1) * (1 / 2 : ℝ) ^ q * (1 - z 1) by ring]
      have hC1_ge : 2 * q / ((q - 1) * (1 / 2 : ℝ) ^ q) ≤ C₁ := by
        dsimp [C₁]
        have hpos : 0 ≤ 4 * q / (1 - (1 / 2 : ℝ) ^ (q - 1)) := by positivity
        have h24 : 2 * q / ((q - 1) * (1 / 2 : ℝ) ^ q) ≤
            4 * q / ((q - 1) * (1 / 2 : ℝ) ^ q) :=
          div_le_div_of_nonneg_right (by linarith) hden_pos.le
        linarith
      have hC1_eps : 1 - z 1 ≤ C₁ * ε :=
        hz1_gap.trans (mul_le_mul_of_nonneg_right hC1_ge hε0.le)
      have h1mt_le1 : 1 - t ≤ 1 := by linarith
      have hz1_le1 : z 1 ≤ 1 := by linarith [hz1_abs, hz_abs_eq]
      have hprod2 : (1 - t) * (1 - z 1) ≤ C₁ * ε :=
        (mul_le_of_le_one_left (sub_nonneg.mpr hz1_le1) h1mt_le1).trans hC1_eps
      linarith [mul_pos hq_pos hε0, mul_nonneg ht0 hε0.le]
    · have hpow_le : (1 - t) ^ q ≤ (1 / 2 : ℝ) ^ (q - 1) * (1 - t) := by
        calc (1 - t) ^ q = (1 - t) ^ (q - 1) * (1 - t) := by
              rw [← Real.rpow_add_one' (sub_nonneg.mpr ht1) (by linarith)]; ring_nf
          _ ≤ (1 / 2 : ℝ) ^ (q - 1) * (1 - t) :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (sub_nonneg.mpr ht1) (by linarith) (by linarith))
                (sub_nonneg.mpr ht1)
      have hden_pos : 0 < 1 - (1 / 2 : ℝ) ^ (q - 1) := sub_pos.mpr hhalf_lt1
      have hprod_le : (1 - t) * (1 - z 1) ≤ (2 * q / (1 - (1 / 2 : ℝ) ^ (q - 1))) * ε := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
        have hz1_le1 : z 1 ≤ 1 := by linarith [hz1_abs, hz_abs_eq]
        have h1 : (1 - t) * (1 - z 1) * (1 - (1 / 2 : ℝ) ^ (q - 1)) ≤
            ((1 - t) - (1 - t) ^ q) * (1 - |z 1| ^ q) := by
          have ha : (1 - t) * (1 - (1 / 2 : ℝ) ^ (q - 1)) ≤ (1 - t) - (1 - t) ^ q := by linarith
          have hb : 1 - z 1 ≤ 1 - |z 1| ^ q := by linarith [hz_abs_eq, hz1_rpow_le]
          have hc : 0 ≤ (1 - t) * (1 - (1 / 2 : ℝ) ^ (q - 1)) :=
            mul_nonneg (sub_nonneg.mpr ht1) hden_pos.le
          calc (1 - t) * (1 - z 1) * (1 - (1 / 2 : ℝ) ^ (q - 1)) =
                ((1 - t) * (1 - (1 / 2 : ℝ) ^ (q - 1))) * (1 - z 1) := by ring
            _ ≤ ((1 - t) - (1 - t) ^ q) * (1 - |z 1| ^ q) :=
                mul_le_mul ha hb (sub_nonneg.mpr hz1_le1) (hc.trans ha)
        have h2 : 2 * q * t * ε ≤ 2 * q * ε := by
          calc 2 * q * t * ε = (2 * q * ε) * t := by ring
            _ ≤ (2 * q * ε) * 1 := mul_le_mul_of_nonneg_left ht1 (by positivity)
            _ = 2 * q * ε := by ring
        linarith
      have hC1_ge : 2 * q / (1 - (1 / 2 : ℝ) ^ (q - 1)) ≤ C₁ := by
        dsimp [C₁]
        have hpos : 0 ≤ 4 * q / ((q - 1) * (1 / 2 : ℝ) ^ q) := by positivity
        have h24 : 2 * q / (1 - (1 / 2 : ℝ) ^ (q - 1)) ≤
            4 * q / (1 - (1 / 2 : ℝ) ^ (q - 1)) :=
          div_le_div_of_nonneg_right (by linarith) hden_pos.le
        linarith
      have hprod_C1 : (1 - t) * (1 - z 1) ≤ C₁ * ε :=
        hprod_le.trans (mul_le_mul_of_nonneg_right hC1_ge hε0.le)
      linarith [mul_nonneg ht0 hε0.le]

private lemma volume_real_convexJoin_singleton_sub_le {p q : ℝ} (hp1 : 1 < p)
    (hpq : Real.HolderConjugate p q) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      volume.real (((planarCounterK hp1.le 0).convexJoin
        (ConvexBody.singleton ((1 + ε) • e₁)) : ConvexBody E2) : Set E2) -
        volume.real ((planarCounterK hp1.le 0 : ConvexBody E2) : Set E2) ≤
          C * ε ^ (1 + 1 / q) := by
  have hq_pos : 0 < q := hpq.symm.pos
  have hq1 : 1 < q := hpq.symm.lt
  let c₀ : ℝ := (3 : ℝ) ^ (-q / p)
  have hc₀_pos : 0 < c₀ := by positivity
  have hhalf_lt1 : (1 / 2 : ℝ) ^ (q - 1) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hhalf_pos : 0 < (1 / 2 : ℝ) ^ (q - 1) := by positivity
  let C₁ : ℝ := 4 * q / (1 - (1 / 2 : ℝ) ^ (q - 1)) +
    4 * q / ((q - 1) * (1 / 2 : ℝ) ^ q) + 4
  have hC₁_pos : 0 < C₁ := by positivity
  let C₂ : ℝ := (q * (2 + C₁) / c₀) ^ (1 / q)
  have hε3_pos : 0 < (2 : ℝ) ^ ((q - 1) / q) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow one_lt_two (by positivity))
  refine ⟨min (min (1 / (4 * q)) (1 / (2 * C₁))) ((2 : ℝ) ^ ((q - 1) / q) - 1),
    by positivity, 2 * C₂ * (C₁ + 1), by positivity, fun ε hε0 hε_min ↦ ?_⟩
  have hε1 : ε ≤ 1 / (4 * q) := (hε_min.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hε2 : ε ≤ 1 / (2 * C₁) := (hε_min.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hε3 : ε ≤ (2 : ℝ) ^ ((q - 1) / q) - 1 := hε_min.trans (min_le_right _ _)
  let K₀ : ConvexBody E2 := planarCounterK hp1.le 0
  let pε : E2 := (1 + ε) • e₁
  let K₀' : ConvexBody E2 := K₀.convexJoin (ConvexBody.singleton pε)
  have hK₀_le : (K₀ : Set E2) ⊆ (K₀' : Set E2) := ConvexBody.le_convexJoin_left K₀ _
  change volume.real (K₀' : Set E2) - volume.real (K₀ : Set E2) ≤ _
  rw [← MeasureTheory.measureReal_sdiff hK₀_le
    K₀.isCompact.measurableSet K₀'.isCompact.measure_lt_top.ne]
  let rect : Set (Fin 2 → ℝ) := Set.univ.pi fun i : Fin 2 ↦
    if i = 0 then Set.Icc (-(C₂ * ε ^ (1 / q))) (C₂ * ε ^ (1 / q))
    else Set.Icc (1 - C₁ * ε) (1 + ε)
  have hsub_rect : (K₀' : Set E2) \ (K₀ : Set E2) ⊆ (WithLp.toLp 2 : (Fin 2 → ℝ) → E2) '' rect := by
    intro w hw
    obtain ⟨hw1_lo, hw1_hi, hw_q⟩ := convexJoin_singleton_diff_strip hp1 hpq hε0 hε1 hε3 hw
    refine ⟨w.ofLp, fun i _ ↦ ?_, rfl⟩
    fin_cases i
    · change w.ofLp 0 ∈ Set.Icc (-(C₂ * ε ^ (1 / q))) (C₂ * ε ^ (1 / q))
      rw [Set.mem_Icc, ← abs_le]
      have hw1_nn : 0 ≤ 1 - C₁ * ε := by
        have := mul_le_mul_of_nonneg_left hε2 hC₁_pos.le
        have h2 : C₁ * (1 / (2 * C₁)) = 1 / 2 := by field_simp [hC₁_pos.ne']
        linarith
      have h1_sub_pow : 1 - q * (C₁ * ε) ≤ (1 - C₁ * ε) ^ q := by
        obtain ⟨c, hc, hmc⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ q)
          (fun s ↦ q * s ^ (q - 1)) (by linarith [mul_pos hC₁_pos hε0] : 1 - C₁ * ε < 1)
          (fun s _ ↦ (Real.hasDerivAt_rpow_const (Or.inr hq1.le)).continuousAt.continuousWithinAt)
          (fun s _ ↦ Real.hasDerivAt_rpow_const (Or.inr hq1.le))
        have hc_le : q * c ^ (q - 1) ≤ q := mul_le_of_le_one_right hq_pos.le
          (Real.rpow_le_one (hw1_nn.trans hc.1.le) hc.2.le (by linarith))
        have hsl : (1 - (1 - C₁ * ε) ^ q) / (C₁ * ε) = q * c ^ (q - 1) := by
          simpa [Real.one_rpow, sub_sub_cancel] using hmc.symm
        rw [div_eq_iff (mul_pos hC₁_pos hε0).ne'] at hsl; nlinarith [mul_pos hC₁_pos hε0]
      have hw1_pow_ge : 1 - q * C₁ * ε ≤ |w 1| ^ q := by
        have h :=
          h1_sub_pow.trans (Real.rpow_le_rpow hw1_nn (hw1_lo.trans (le_abs_self _)) hq_pos.le)
        linarith
      have hw0_q_le : |w 0| ^ q ≤ (q * (2 + C₁) / c₀) * ε := by
        rw [← mul_div_right_comm, le_div_iff₀ hc₀_pos]; nlinarith [mul_pos hq_pos hε0]
      calc |w 0| = (|w 0| ^ q) ^ (1 / q) := (rpow_inv_rpow (abs_nonneg _) hq_pos).symm
        _ ≤ ((q * (2 + C₁) / c₀) * ε) ^ (1 / q) :=
            Real.rpow_le_rpow (by positivity) hw0_q_le (by positivity)
        _ = C₂ * ε ^ (1 / q) := by dsimp [C₂]; rw [Real.mul_rpow (by positivity) hε0.le]
    · change w.ofLp 1 ∈ Set.Icc (1 - C₁ * ε) (1 + ε)
      rw [Set.mem_Icc]
      exact ⟨hw1_lo, hw1_hi⟩
  have hmp := PiLp.volume_preserving_toLp (Fin 2)
  have hmeas_rect : MeasurableSet rect :=
    MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Icc
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have hvol_rect : volume.real ((WithLp.toLp 2 : (Fin 2 → ℝ) → E2) '' rect) =
      2 * C₂ * (C₁ + 1) * ε ^ (1 + 1 / q) := by
    have himg_eq : (WithLp.toLp 2 : (Fin 2 → ℝ) → E2) ⁻¹'
        ((WithLp.toLp 2 : (Fin 2 → ℝ) → E2) '' rect) = rect := by ext x; simp
    have hmeas_img : MeasurableSet ((WithLp.toLp 2 : (Fin 2 → ℝ) → E2) '' rect) :=
      ((PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin 2 ↦ ℝ)).symm.toHomeomorph.measurableEmbedding.measurableSet_image).mpr
        hmeas_rect
    rw [measureReal_def, ← hmp.measure_preimage hmeas_img.nullMeasurableSet,
      himg_eq, volume_pi, Measure.pi_pi, Fin.prod_univ_two]
    simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self, Real.volume_Icc,
      ENNReal.toReal_mul,
      ENNReal.toReal_ofReal
        (by linarith [mul_nonneg hC₂_nn (Real.rpow_nonneg hε0.le (1 / q))] :
          0 ≤ C₂ * ε ^ (1 / q) - -(C₂ * ε ^ (1 / q))),
      ENNReal.toReal_ofReal (by nlinarith [mul_pos hC₁_pos hε0] : 0 ≤ (1 + ε) - (1 - C₁ * ε))]
    rw [Real.rpow_one_add' hε0.le (by positivity)]; ring
  exact (measureReal_mono hsub_rect (by
    rw [measureReal_def] at hvol_rect; intro htop; rw [htop, ENNReal.toReal_top] at hvol_rect
    linarith [show 0 < 2 * C₂ * (C₁ + 1) * ε ^ (1 + 1 / q) by positivity])).trans_eq hvol_rect

/-- The mixed surface area measure of `planarCounterK hp1.le 0` vanishes on the pair of vertical
unit normals $\{\pm e_1\}$. -/
theorem mixedSurfaceAreaMeasure_planarCounterK_zero_pair_eq_zero {p : ℝ}
    (hp1 : 1 < p) (_hp2 : p < 2) :
    Convex.mixedSurfaceAreaMeasure (fun _ : Fin 1 ↦ planarCounterK hp1.le 0)
      ({(⟨EuclideanSpace.single (1 : Fin 2) (1 : ℝ),
          mem_sphere_zero_iff_norm.mpr (by simp)⟩ :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
        ⟨-(EuclideanSpace.single (1 : Fin 2) (1 : ℝ)),
          mem_sphere_zero_iff_norm.mpr (by rw [norm_neg]; simp)⟩} :
        Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) = 0 := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hpq : Real.HolderConjugate p (p / (p - 1)) := by
    rw [Real.holderConjugate_iff]; refine ⟨hp1, ?_⟩
    field_simp [show p - 1 ≠ 0 by linarith]; ring
  set q : ℝ := p / (p - 1)
  have hq_pos : 0 < q := hpq.symm.pos
  let S₀ : Measure (Metric.sphere (0 : E2) 1) :=
    Convex.mixedSurfaceAreaMeasure (fun _ : Fin 1 ↦ planarCounterK hp1.le 0)
  let uPlus : Metric.sphere (0 : E2) 1 := ⟨e₁, mem_sphere_zero_iff_norm.mpr norm_e₁⟩
  let uMinus : Metric.sphere (0 : E2) 1 :=
    ⟨-e₁, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg]; exact norm_e₁)⟩
  have huPlus_zero : S₀ {uPlus} = 0 := by
    suffices hreal : S₀.real {uPlus} = 0 by
      dsimp only [S₀] at hreal ⊢
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal
      exact hreal.resolve_right (measure_ne_top _ _)
    refine le_antisymm ?_ measureReal_nonneg
    obtain ⟨ε₀, hε₀, C, _, hvol_sub⟩ := volume_real_convexJoin_singleton_sub_le hp1 hpq
    have h_eps_le : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → S₀.real {uPlus} ≤ 2 * C * ε ^ (1 / q) := by
      intro ε hε hε_le
      let K₀ : ConvexBody E2 := planarCounterK hp1.le 0
      let K₀' : ConvexBody E2 := K₀.convexJoin (ConvexBody.singleton ((1 + ε) • e₁))
      have hK₀_le : K₀ ≤ K₀' := ConvexBody.le_convexJoin_left K₀ _
      let g : Metric.sphere (0 : E2) 1 → ℝ := fun u ↦
        K₀'.innerSupportFun u.1 - K₀.innerSupportFun u.1
      have hg_eq : g = fun u ↦ (Convex.supportFunOnSphere K₀') u -
          (Convex.supportFunOnSphere K₀) u :=
        funext fun u ↦ by simp only [g, Convex.supportFunOnSphere_apply]
      have hg_int : Integrable g S₀ := by
        rw [hg_eq]
        exact ((Convex.supportFunOnSphere K₀').continuous.sub
          (Convex.supportFunOnSphere K₀).continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      have hguPlus : g uPlus = ε := by
        dsimp only [g, uPlus, K₀', K₀]
        have hsing : (ConvexBody.singleton ((1 + ε) • e₁)).innerSupportFun e₁ = 1 + ε := by
          rw [ConvexBody.innerSupportFun_eq_supportFun_toDual, ConvexBody.supportFun_singleton]
          simp [e₁]
        rw [ConvexBody.innerSupportFun_convexJoin, hsing, innerSupportFun_planarCounterK]
        simp [e₁, Real.zero_rpow hp_pos.ne', max_eq_right (by linarith : (1 : ℝ) ≤ 1 + ε)]
      have hset_le : ε * S₀.real {uPlus} ≤ ∫ u, g u ∂S₀ := by
        have h1 := setIntegral_le_integral (s := {uPlus}) hg_int (Eventually.of_forall fun u ↦ by
          have h : K₀.innerSupportFun u.1 ≤ K₀'.innerSupportFun u.1 := by
            rw [← Convex.supportFunOnSphere_apply, ← Convex.supportFunOnSphere_apply]
            exact (Convex.supportFunOnSphere_le_iff (K := K₀) (L := K₀')).mpr hK₀_le u
          exact sub_nonneg.mpr h)
        rw [MeasureTheory.integral_singleton] at h1
        simpa [hguPlus, smul_eq_mul, mul_comm] using h1
      have hint_eq : ∫ u, g u ∂S₀ =
          2 * (ConvexBody.mixedVolume (Fin.cons K₀' (fun _ : Fin 1 ↦ K₀)) -
            ConvexBody.mixedVolume (Fin.cons K₀ (fun _ : Fin 1 ↦ K₀))) := by
        dsimp only [g, S₀]
        simp_rw [← Convex.supportFunOnSphere_apply]
        rw [integral_sub
          ((Convex.supportFunOnSphere K₀').continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          ((Convex.supportFunOnSphere K₀).continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))]
        simp_rw [Convex.supportFunOnSphere_apply]
        rw [Convex.integral_innerSupportFun_mixedSurfaceAreaMeasure K₀' (fun _ : Fin 1 ↦ K₀),
          Convex.integral_innerSupportFun_mixedSurfaceAreaMeasure K₀ (fun _ : Fin 1 ↦ K₀)]
        have hmv1 : Convex.mixedVolume (Fin.cons (K₀' : Set E2) (fun i : Fin 1 ↦ (K₀ : Set E2))) =
            ConvexBody.mixedVolume (Fin.cons K₀' (fun _ : Fin 1 ↦ K₀)) := by
          rw [Convex.mixedVolume_def, ConvexBody.mixedVolume_def, one_div]
          congr 1
        have hmv2 : Convex.mixedVolume (Fin.cons (K₀ : Set E2) (fun i : Fin 1 ↦ (K₀ : Set E2))) =
            ConvexBody.mixedVolume (Fin.cons K₀ (fun _ : Fin 1 ↦ K₀)) := by
          rw [Convex.mixedVolume_def, ConvexBody.mixedVolume_def, one_div]
          congr 1
        rw [hmv1, hmv2]; norm_num; ring
      have hmv_le : ConvexBody.mixedVolume (Fin.cons K₀' (fun _ : Fin 1 ↦ K₀)) ≤
          volume.real (K₀' : Set E2) := by
        have hm := ConvexBody.mixedVolume_mono
          (K₁ := Fin.cons K₀' (fun _ : Fin 1 ↦ K₀))
          (K₂ := Fin.cons K₀' (fun _ : Fin 1 ↦ K₀'))
          (fun i ↦ by fin_cases i <;> [exact le_rfl; exact hK₀_le])
        have hconst : (Fin.cons K₀' (fun _ : Fin 1 ↦ K₀') : Fin 2 → ConvexBody E2) =
            fun _ ↦ K₀' := by
          funext i; fin_cases i <;> rfl
        rwa [hconst, ConvexBody.mixedVolume_const (by norm_num)] at hm
      have hmv_eq : ConvexBody.mixedVolume (Fin.cons K₀ (fun _ : Fin 1 ↦ K₀)) =
          volume.real (K₀ : Set E2) := by
        have hconst : (Fin.cons K₀ (fun _ : Fin 1 ↦ K₀) : Fin 2 → ConvexBody E2) = fun _ ↦ K₀ := by
          funext i; fin_cases i <;> rfl
        rw [hconst, ConvexBody.mixedVolume_const (by norm_num)]
      have hbound_eps : ε * S₀.real {uPlus} ≤ 2 * C * ε ^ (1 + 1 / q) := by
        have hvol := hvol_sub ε hε hε_le; linarith
      rw [Real.rpow_add hε, Real.rpow_one] at hbound_eps
      exact le_of_mul_le_mul_right
        (by linarith : S₀.real {uPlus} * ε ≤ (2 * C * ε ^ (1 / q)) * ε) hε
    have hinv : Tendsto (fun k : ℕ ↦ min ε₀ (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← min_eq_right hε₀.le]
      exact tendsto_const_nhds.min (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hrpow_cont : ContinuousAt (fun x : ℝ ↦ x ^ (1 / q)) 0 :=
      Real.continuousAt_rpow_const (0 : ℝ) (1 / q) (Or.inr (by positivity))
    rw [ContinuousAt, Real.zero_rpow (by positivity)] at hrpow_cont
    have hlim : Tendsto (fun k : ℕ ↦ 2 * C * (min ε₀ (1 / ((k : ℝ) + 1))) ^ (1 / q))
        atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (hrpow_cont.comp hinv)
    exact ge_of_tendsto hlim (Eventually.of_forall fun k ↦
      h_eps_le _ (lt_min hε₀ (by positivity)) (min_le_left _ _))
  have huMinus_zero : S₀ {uMinus} = 0 := by
    let U : E2 ≃ₗᵢ[ℝ] E2 :=
      { toFun := Neg.neg, map_add' := neg_add, map_smul' := fun c x ↦ by simp,
        invFun := Neg.neg, left_inv := neg_neg, right_inv := neg_neg, norm_map' := norm_neg }
    have hK₀_symm : (planarCounterK hp1.le 0).map U.toContinuousLinearEquiv.toContinuousLinearMap =
        planarCounterK hp1.le 0 :=
      eq_of_innerSupportFun_eq fun u ↦ by
        rw [ConvexBody.innerSupportFun_def, ConvexBody.coe_map, ← Convex.supportFun_def]
        change Convex.supportFun ((U.toLinearEquiv.toLinearMap) ''
          ((planarCounterK hp1.le 0 : ConvexBody E2) : Set E2)) u = _
        rw [Convex.supportFun_image_linearMap, Convex.supportFun_eq_innerSupportFun]
        have hadj : LinearMap.adjoint U.toLinearEquiv.toLinearMap u = -u := by
          apply ext_inner_right ℝ; intro w
          rw [LinearMap.adjoint_inner_left]; simp [U, inner_neg_left, inner_neg_right]
        rw [hadj, innerSupportFun_planarCounterK, innerSupportFun_planarCounterK]
        simp [abs_neg]
    have hmap := Convex.mixedSurfaceAreaMeasure_map_linearIsometryEquiv U
      (fun _ : Fin 1 ↦ planarCounterK hp1.le 0)
    rw [show (fun _ : Fin 1 ↦
        (planarCounterK hp1.le 0).map U.toContinuousLinearEquiv.toContinuousLinearMap) =
        fun _ : Fin 1 ↦ planarCounterK hp1.le 0 from funext fun _ ↦ hK₀_symm] at hmap
    let fU : Metric.sphere (0 : E2) 1 → Metric.sphere (0 : E2) 1 := fun u ↦
      ⟨U u.1, by rw [mem_sphere_zero_iff_norm, U.norm_map, mem_sphere_zero_iff_norm.mp u.2]⟩
    have hmap' : Measure.map fU S₀ = S₀ := by
      simpa [fU, S₀, Function.comp_apply] using hmap
    have hpre : fU ⁻¹' {uMinus} = {uPlus} := by
      ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, fU, uMinus, uPlus]
      change -u.1 = -e₁ ↔ u.1 = e₁
      exact ⟨fun h ↦ neg_inj.mp h, fun h ↦ by rw [h]⟩
    have hfU : Measurable fU :=
      (Continuous.subtype_mk (U.continuous.comp continuous_subtype_val) _).measurable
    rw [← hmap', Measure.map_apply hfU (measurableSet_singleton uMinus), hpre, huPlus_zero]
  have hunion : ({uPlus, uMinus} : Set (Metric.sphere (0 : E2) 1)) = {uPlus} ∪ {uMinus} := by
    ext x; simp [or_comm]
  dsimp only [S₀, uPlus, uMinus, e₁] at huPlus_zero huMinus_zero hunion
  rw [hunion]
  exact nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans (by simp [huPlus_zero, huMinus_zero]))

end Papers.arxiv_2608_24081
