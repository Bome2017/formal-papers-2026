module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jay Jorgenson, Anders Karlsson, Lejla
   Smajlović, "Resultants, Recursive Formulas and Binet Formulas for $\textrm{SU}(N)$ Verlinde
   Sums", arXiv:2609.36088, https://arxiv.org/abs/2609.36088. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36088.Resultant

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Birthday-Ratio Asymptotics and Resultant Comparison for $\mathrm{SU}(N)$ Verlinde Sums

This module formalizes the birthday-problem asymptotic limit (`rem:rel_size`) and the Section 3.3
comparison with the twisted $\mathrm{SU}(3)$ resultant construction of `[JKS26]`
(`eq:resultant_comparisons`) from Jorgenson, Karlsson, and Smajlović (`arXiv:2609.36088`, `v1`),
verified under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2609.36088».piRatio`, `Papers.«arxiv-2609.36088».piRatio_eq_prod`,
  `Papers.«arxiv-2609.36088».tendsto_piRatio_exp`: the non-degenerate proportion $\pi_{N, m}$ and
  its limit $e^{-c^2/2}$ when $N(m) / \sqrt{m} \to c$.
* `Papers.«arxiv-2609.36088».jksTwistedPolyQ`, `Papers.«arxiv-2609.36088».jksAuxPolyW`,
  `Papers.«arxiv-2609.36088».evalJksAuxPolyW`, `Papers.«arxiv-2609.36088».jksRealRoot`,
  `Papers.«arxiv-2609.36088».twistedMuM`, `Papers.«arxiv-2609.36088».jkswidetildeD1`,
  `Papers.«arxiv-2609.36088».jksD1`: the twisted cyclotomic polynomial $Q(u) = u^m - i^m$,
  auxiliary polynomial $W(u, v, w)$, signed cosine root, and polynomials $\widetilde{D}^{(1)}(w)$
  and $D^{(1)}(w)$.
* `Papers.«arxiv-2609.36088».jksD1_eq_prod_alcove`,
  `Papers.«arxiv-2609.36088».verlindePoly_three_eq_jksD1`,
  `Papers.«arxiv-2609.36088».four_mul_jksRealRoot_sq`,
  `Papers.«arxiv-2609.36088».jkswidetildeD1_eq`: exact root-squaring correspondence $r_x = 4 r_j^2$
  and resultant identities comparing `[JKS26]` with $D_3(w)$.

## Source correspondence

* `JKS_SUN_26Sep_AK.tex`, Section 3.1 (`rem:rel_size`) and Section 3.3 (`eq:resultant_comparisons`),
  `arXiv:2609.36088`.
-/

public section

namespace Papers.arxiv_2609_36088

open Complex Polynomial

/-! ### Remark `rem:rel_size`: Asymptotics of the birthday ratio -/

section BirthdayAsymptotics

/-- The proportion $\pi_{N, m} = \frac{(N-1)! M_N(m)}{m^{N-1}}$ of non-degenerate tuples in
$\mu_m^{N-1}$ (`rem:rel_size`). -/
noncomputable def piRatio (N m : ℕ) : ℝ :=
  (((N - 1).factorial * alcoveCard N m : ℕ) : ℝ) / ((m : ℝ) ^ (N - 1))

theorem piRatio_def (N m : ℕ) :
    piRatio N m = (((N - 1).factorial * alcoveCard N m : ℕ) : ℝ) / ((m : ℝ) ^ (N - 1)) := by
  rfl

/-- Product formula $\pi_{N, m} = \prod_{k=1}^{N-1} (1 - k/m)$ for $N \ge 1$ and $m \ge 1$. -/
theorem piRatio_eq_prod {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    piRatio N m = ∏ k ∈ Finset.Icc 1 (N - 1), (1 - (k : ℝ) / (m : ℝ)) := by
  rw [piRatio_def, birthday_ratio_eq_prod hN hm]

private lemma sum_Icc_one_natCast (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ r ih =>
    have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) :=
      Finset.ext fun k ↦ by simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]; push_cast; ring

private lemma log_one_sub_ge {t : ℝ} (ht1 : t ≤ 1 / 2) :
    -t - 2 * t ^ 2 ≤ Real.log (1 - t) := by
  have hpos : 0 < 1 - t := by linarith
  have hlog : -Real.log (1 - t) ≤ (1 - t)⁻¹ - 1 := by
    rw [← Real.log_inv]; exact Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  have hid : (1 - t)⁻¹ - 1 = t + t ^ 2 / (1 - t) := by field_simp [ne_of_gt hpos]; ring
  have hbd : t ^ 2 / (1 - t) ≤ 2 * t ^ 2 := by
    rw [div_le_iff₀ hpos]; have hsq : 0 ≤ t ^ 2 := sq_nonneg t; nlinarith
  linarith

private lemma tendsto_inv_sqrt_nat :
    Filter.Tendsto (fun m : ℕ ↦ (Real.sqrt (m : ℝ))⁻¹) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨Nat.ceil (ε⁻¹ ^ 2) + 1, fun m hm ↦ ?_⟩
  have hlt : ε⁻¹ ^ 2 < (m : ℝ) := by
    have h1 : ε⁻¹ ^ 2 ≤ (Nat.ceil (ε⁻¹ ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (ε⁻¹ ^ 2) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hsqrt : ε⁻¹ < Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_sq (inv_nonneg.mpr (le_of_lt hε))]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := lt_trans (inv_pos.mpr hε) hsqrt
  rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hsqrt_pos)]
  simpa using inv_strictAnti₀ (inv_pos.mpr hε) hsqrt

/-- Birthday-problem asymptotic (`rem:rel_size`): if $N(m) \ge 1$ eventually and
$N(m) / \sqrt{m} \to c$, then $\pi_{N(m), m} \to e^{-c^2/2}$ as $m \to \infty$. -/
theorem tendsto_piRatio_exp {c : ℝ} {N : ℕ → ℕ}
    (hN : ∀ᶠ m in Filter.atTop, 1 ≤ N m)
    (hlim : Filter.Tendsto (fun m : ℕ ↦ (N m : ℝ) / Real.sqrt (m : ℝ)) Filter.atTop (nhds c)) :
    Filter.Tendsto (fun m : ℕ ↦ piRatio (N m) m) Filter.atTop (nhds (Real.exp (-(c ^ 2) / 2))) := by
  have hNm_div_m : Filter.Tendsto (fun m : ℕ ↦ (N m : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto
        (fun m : ℕ ↦ ((N m : ℝ) / Real.sqrt (m : ℝ)) * (Real.sqrt (m : ℝ))⁻¹)
        Filter.atTop (nhds (c * 0)) := hlim.mul tendsto_inv_sqrt_nat
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hm_pos)
    have hs_ne : Real.sqrt (m : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hm_pos
    field_simp [hs_ne, ne_of_gt hm_pos]; rw [hsq]
  have hhalf : ∀ᶠ m in Filter.atTop, (N m : ℝ) / (m : ℝ) < 1 / 2 :=
    hNm_div_m.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  let S1 : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.Icc 1 (N m - 1), (k : ℝ) / (m : ℝ)
  let S2 : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.Icc 1 (N m - 1), ((k : ℝ) / (m : ℝ)) ^ 2
  let L : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.Icc 1 (N m - 1), Real.log (1 - (k : ℝ) / (m : ℝ))
  have hS1_lim : Filter.Tendsto S1 Filter.atTop (nhds (c ^ 2 / 2)) := by
    have htar : Filter.Tendsto
        (fun m : ℕ ↦ (((N m : ℝ) / Real.sqrt (m : ℝ)) * ((N m : ℝ) / Real.sqrt (m : ℝ)) -
          (N m : ℝ) / (m : ℝ)) / 2) Filter.atTop (nhds ((c * c - 0) / 2)) :=
      ((hlim.mul hlim).sub hNm_div_m).div_const 2
    rw [sub_zero, ← sq] at htar
    refine htar.congr' ?_
    filter_upwards [hN, Filter.eventually_ge_atTop 1] with m hNm hm1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hm_pos)
    have hs_ne : Real.sqrt (m : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hm_pos
    simp only [S1]; simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, sum_Icc_one_natCast, Nat.cast_sub hNm, Nat.cast_one]
    field_simp [hs_ne, ne_of_gt hm_pos]; rw [hsq]; ring
  have hS2_lim : Filter.Tendsto S2 Filter.atTop (nhds 0) := by
    have hupp : Filter.Tendsto
        (fun m : ℕ ↦ ((N m : ℝ) / Real.sqrt (m : ℝ)) ^ 3 * (Real.sqrt (m : ℝ))⁻¹)
        Filter.atTop (nhds (c ^ 3 * 0)) := (hlim.pow 3).mul tendsto_inv_sqrt_nat
    rw [mul_zero] at hupp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp
      (Filter.Eventually.of_forall fun m ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hm_pos)
    have hs_ne : Real.sqrt (m : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hm_pos
    have hsum_le : S2 m ≤ ((N m - 1 : ℕ) : ℝ) * ((N m : ℝ) / (m : ℝ)) ^ 2 := by
      calc S2 m
          ≤ ∑ _k ∈ Finset.Icc 1 (N m - 1), ((N m : ℝ) / (m : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun k hk ↦ pow_le_pow_left₀ (by positivity) ?_ 2
            have hk_le : k ≤ N m := (Finset.mem_Icc.mp hk).2.trans (Nat.sub_le _ _)
            exact div_le_div_of_nonneg_right (by exact_mod_cast hk_le) (le_of_lt hm_pos)
        _ = ((N m - 1 : ℕ) : ℝ) * ((N m : ℝ) / (m : ℝ)) ^ 2 := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
    have hsub_le : ((N m - 1 : ℕ) : ℝ) ≤ (N m : ℝ) := by exact_mod_cast Nat.sub_le (N m) 1
    have hrhs : (N m : ℝ) * ((N m : ℝ) / (m : ℝ)) ^ 2 =
        ((N m : ℝ) / Real.sqrt (m : ℝ)) ^ 3 * (Real.sqrt (m : ℝ))⁻¹ := by
      field_simp [hs_ne, ne_of_gt hm_pos]
      rw [show Real.sqrt (m : ℝ) ^ 4 = (Real.sqrt (m : ℝ) ^ 2) ^ 2 by ring, hsq]
    exact hsum_le.trans ((mul_le_mul_of_nonneg_right hsub_le (sq_nonneg _)).trans_eq hrhs)
  have hL_lim : Filter.Tendsto L Filter.atTop (nhds (-(c ^ 2) / 2)) := by
    have hlow : Filter.Tendsto (fun m : ℕ ↦ -S1 m - 2 * S2 m) Filter.atTop
        (nhds (-(c ^ 2) / 2)) := by
      have h := hS1_lim.neg.sub (hS2_lim.const_mul 2)
      rw [mul_zero, sub_zero, ← neg_div] at h; exact h
    have hhigh : Filter.Tendsto (fun m : ℕ ↦ -S1 m) Filter.atTop (nhds (-(c ^ 2) / 2)) := by
      have h := hS1_lim.neg; rw [← neg_div] at h; exact h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
    · filter_upwards [hN, Filter.eventually_ge_atTop 1, hhalf] with m _ _ hm_half
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      calc -S1 m - 2 * S2 m
          = ∑ k ∈ Finset.Icc 1 (N m - 1), (-(k : ℝ) / (m : ℝ) - 2 * ((k : ℝ) / (m : ℝ)) ^ 2) := by
            simp only [S1, S2, Finset.sum_sub_distrib, ← Finset.sum_neg_distrib,
              ← Finset.mul_sum, neg_div]
        _ ≤ L m := Finset.sum_le_sum fun k hk ↦ by
            have hk_le : (k : ℝ) ≤ (N m : ℝ) :=
              by exact_mod_cast (Finset.mem_Icc.mp hk).2.trans (Nat.sub_le _ _)
            have ht1 : (k : ℝ) / (m : ℝ) ≤ 1 / 2 :=
              (div_le_div_of_nonneg_right hk_le (le_of_lt hm_pos)).trans (le_of_lt hm_half)
            simpa [neg_div] using log_one_sub_ge ht1
    · filter_upwards [hN, Filter.eventually_ge_atTop 1, hhalf] with m _ _ hm_half
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      calc L m
          ≤ ∑ k ∈ Finset.Icc 1 (N m - 1), -(k : ℝ) / (m : ℝ) := Finset.sum_le_sum fun k hk ↦ by
            have hk_le : (k : ℝ) ≤ (N m : ℝ) :=
              by exact_mod_cast (Finset.mem_Icc.mp hk).2.trans (Nat.sub_le _ _)
            have ht1 := (div_le_div_of_nonneg_right hk_le (le_of_lt hm_pos)).trans_lt hm_half
            linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - (k : ℝ) / (m : ℝ)),
              show -(k : ℝ) / (m : ℝ) = -((k : ℝ) / (m : ℝ)) by ring]
        _ = -S1 m := by simp only [S1, ← Finset.sum_neg_distrib, neg_div]
  refine ((Real.continuous_exp.tendsto _).comp hL_lim).congr' ?_
  filter_upwards [hN, Filter.eventually_ge_atTop 1, hhalf] with m hNm hm1 hm_half
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Function.comp_apply, piRatio_eq_prod hNm hm1, Real.exp_sum]
  refine Finset.prod_congr rfl fun k hk ↦ Real.exp_log ?_
  have hk_le : (k : ℝ) ≤ (N m : ℝ) :=
    by exact_mod_cast (Finset.mem_Icc.mp hk).2.trans (Nat.sub_le _ _)
  linarith [(div_le_div_of_nonneg_right hk_le (le_of_lt hm_pos)).trans_lt hm_half]

end BirthdayAsymptotics

/-! ### Section 3.3: Comparing with `[JKS26]` -/

section JKS26Comparison

/-- The twisted cyclotomic polynomial $Q^{(1)}(u) = u^m - i^m$ from `[JKS26]`. -/
noncomputable def jksTwistedPolyQ (m : ℕ) : ℂ[X] := X ^ m - C (Complex.I ^ m)

theorem jksTwistedPolyQ_def (m : ℕ) : jksTwistedPolyQ m = X ^ m - C (Complex.I ^ m) := by rfl

/-- `jksTwistedPolyQ m` is monic whenever $m \ge 1$. -/
theorem monic_jksTwistedPolyQ {m : ℕ} (hm : 1 ≤ m) : (jksTwistedPolyQ m).Monic := by
  rw [jksTwistedPolyQ_def]; exact Polynomial.monic_X_pow_sub_C _ (by omega)

/-- The `[JKS26]` auxiliary polynomial
$W(u, v, w) = i u^2 v^2 + u^2 v + u v^2 - 2 w u v + u + v - i$ in $\mathbb{C}[w][u, v]$. -/
noncomputable def jksAuxPolyW : MvPolynomial (Fin 2) ℂ[X] :=
  let u : MvPolynomial (Fin 2) ℂ[X] := MvPolynomial.X 0
  let v : MvPolynomial (Fin 2) ℂ[X] := MvPolynomial.X 1
  let w : MvPolynomial (Fin 2) ℂ[X] := MvPolynomial.C Polynomial.X
  let iC : MvPolynomial (Fin 2) ℂ[X] := MvPolynomial.C (Polynomial.C Complex.I)
  iC * u ^ 2 * v ^ 2 + u ^ 2 * v + u * v ^ 2 - 2 * w * u * v + u + v - iC

theorem jksAuxPolyW_def :
    jksAuxPolyW =
      MvPolynomial.C (Polynomial.C Complex.I) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 -
        2 * MvPolynomial.C Polynomial.X * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.X 0 + MvPolynomial.X 1 - MvPolynomial.C (Polynomial.C Complex.I) := by
  rfl

/-- Evaluation of $W(u, v, w) = i u^2 v^2 + u^2 v + u v^2 - 2 w u v + u + v - i$ at
$(u, v, w) \in \mathbb{C}^3$. -/
def evalJksAuxPolyW (u v w : ℂ) : ℂ :=
  Complex.I * u ^ 2 * v ^ 2 + u ^ 2 * v + u * v ^ 2 - 2 * w * u * v + u + v - Complex.I

theorem evalJksAuxPolyW_def (u v w : ℂ) :
    evalJksAuxPolyW u v w =
      Complex.I * u ^ 2 * v ^ 2 + u ^ 2 * v + u * v ^ 2 - 2 * w * u * v + u + v - Complex.I := by
  rfl

@[simp] theorem evalJksAuxPolyW_eq_eval (u v w : ℂ) :
    (MvPolynomial.eval ![Polynomial.C u, Polynomial.C v] jksAuxPolyW).eval w =
      evalJksAuxPolyW u v w := by
  let ev : MvPolynomial (Fin 2) ℂ[X] →+* ℂ :=
    (Polynomial.evalRingHom w).comp
      (MvPolynomial.eval₂Hom (RingHom.id ℂ[X]) ![Polynomial.C u, Polynomial.C v])
  change ev jksAuxPolyW = evalJksAuxPolyW u v w
  rw [jksAuxPolyW_def, evalJksAuxPolyW_def]; simp [ev]

/-- The signed cosine root $r_j = \mathrm{Re}(u) + \mathrm{Re}(v) + \mathrm{Re}(-i/(uv))$
associated to $W(u, v, w)$ in `[JKS26]`. -/
noncomputable def jksRealRoot (u v : ℂ) : ℝ := u.re + v.re + (-Complex.I / (u * v)).re

theorem jksRealRoot_def (u v : ℂ) :
    jksRealRoot u v = u.re + v.re + (-Complex.I / (u * v)).re := by rfl

private lemma star_eq_inv_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : (starRingEnd ℂ) z = z⁻¹ :=
  eq_inv_of_mul_eq_one_right (by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one])

private lemma two_mul_re_eq_add_star (z : ℂ) : (2 : ℂ) * (z.re : ℂ) = z + (starRingEnd ℂ) z := by
  apply Complex.ext <;> simp; ring

/-- Linear factorization of `evalJksAuxPolyW` on the unit torus: for $\|u\| = \|v\| = 1$,
$W(u, v, w) = -2 u v (w - r_j)$. -/
theorem evalJksAuxPolyW_eq_linear {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (w : ℂ) :
    evalJksAuxPolyW u v w = -2 * u * v * (w - (jksRealRoot u v : ℂ)) := by
  have hu0 : u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hu; exact zero_ne_one hu
  have hv0 : v ≠ 0 := fun h ↦ by rw [h, norm_zero] at hv; exact zero_ne_one hv
  have hsu : (starRingEnd ℂ) u = u⁻¹ := star_eq_inv_of_norm_one hu
  have hsv : (starRingEnd ℂ) v = v⁻¹ := star_eq_inv_of_norm_one hv
  have hconj : (starRingEnd ℂ) (-Complex.I / (u * v)) = Complex.I * u * v := by
    rw [map_div₀, map_neg, Complex.conj_I, map_mul, hsu, hsv]; field_simp [hu0, hv0]
  have h2r : (2 * jksRealRoot u v : ℂ) =
      (u + u⁻¹) + (v + v⁻¹) + (-Complex.I / (u * v) + Complex.I * u * v) := by
    rw [jksRealRoot_def]; push_cast
    rw [mul_add, mul_add, two_mul_re_eq_add_star u, two_mul_re_eq_add_star v,
      two_mul_re_eq_add_star (-Complex.I / (u * v)), hsu, hsv, hconj]
  rw [evalJksAuxPolyW_def,
    show -2 * u * v * (w - (jksRealRoot u v : ℂ)) =
      -2 * w * u * v + u * v * (2 * jksRealRoot u v : ℂ) by ring, h2r]
  field_simp [hu0, hv0]; ring

/-- The twisted $m$-th roots of unity $i \mu_m = \{i e^{2\pi i k / m} : 0 \le k < m\}$. -/
noncomputable def twistedMuM (m : ℕ) : Finset ℂ :=
  (Finset.range m).image fun k : ℕ ↦ Complex.I * circleRoot m (k : ℤ)

theorem twistedMuM_def (m : ℕ) :
    twistedMuM m = (Finset.range m).image fun k : ℕ ↦ Complex.I * circleRoot m (k : ℤ) := by rfl

private lemma twistedMuM_eq_image_muM (m : ℕ) :
    twistedMuM m = (muM m).image (Complex.I * ·) := by
  rw [twistedMuM_def, muM_def, Finset.image_image]; rfl

/-- Cardinality of `twistedMuM m` equals $m$ for $m \ge 1$. -/
theorem card_twistedMuM {m : ℕ} (hm : 1 ≤ m) : (twistedMuM m).card = m := by
  rw [twistedMuM_eq_image_muM,
    Finset.card_image_of_injective _ (mul_right_injective₀ Complex.I_ne_zero), card_muM hm]

/-- Factorization $u^m - i^m = \prod_{z \in i \mu_m} (u - z)$ in $\mathbb{C}[u]$ for $m \ge 1$. -/
theorem jksTwistedPolyQ_eq_prod {m : ℕ} (hm : 1 ≤ m) :
    jksTwistedPolyQ m = ∏ z ∈ twistedMuM m, (X - C z) := by
  have hcomp := congrArg (fun p : ℂ[X] ↦ C (Complex.I ^ m) * p.comp (C (-Complex.I) * X))
    (unitPolyQ_eq_prod_muM hm)
  have hLHS : C (Complex.I ^ m) * (unitPolyQ m ℂ).comp (C (-Complex.I) * X) =
      jksTwistedPolyQ m := by
    rw [unitPolyQ_def, Polynomial.sub_comp, Polynomial.X_pow_comp, Polynomial.one_comp, mul_pow,
      ← Polynomial.C_pow, jksTwistedPolyQ_def]
    have hmulI : Complex.I ^ m * (-Complex.I) ^ m = 1 := by rw [← mul_pow]; simp
    calc C (Complex.I ^ m) * (C ((-Complex.I) ^ m) * X ^ m - 1)
        = C (Complex.I ^ m * (-Complex.I) ^ m) * X ^ m - C (Complex.I ^ m) := by
          rw [mul_sub, ← mul_assoc, ← Polynomial.C_mul, mul_one]
      _ = X ^ m - C (Complex.I ^ m) := by rw [hmulI, map_one, one_mul]
  have hRHS : C (Complex.I ^ m) *
      (∏ z ∈ muM m, (X - C z)).comp (C (-Complex.I) * X) =
      ∏ z ∈ twistedMuM m, (X - C z) := by
    rw [Polynomial.prod_comp, show (Complex.I ^ m : ℂ) = ∏ _z ∈ muM m, Complex.I by
      rw [Finset.prod_const, card_muM hm], map_prod, ← Finset.prod_mul_distrib,
      twistedMuM_eq_image_muM,
      Finset.prod_image (fun _ _ _ _ h ↦ mul_right_injective₀ Complex.I_ne_zero h)]
    refine Finset.prod_congr rfl fun z _ ↦ ?_
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    calc C Complex.I * (C (-Complex.I) * X - C z)
        = C (Complex.I * (-Complex.I)) * X - C (Complex.I * z) := by
          rw [mul_sub, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul]
      _ = X - C (Complex.I * z) := by
          rw [show Complex.I * (-Complex.I) = 1 by simp, map_one, one_mul]
  exact hLHS.symm.trans (hcomp.trans hRHS)

/-- Membership in `twistedMuM m` characterizes roots of $z^m = i^m$ for $m \ge 1$. -/
@[simp] theorem mem_twistedMuM_iff {m : ℕ} (hm : 1 ≤ m) {z : ℂ} :
    z ∈ twistedMuM m ↔ z ^ m = Complex.I ^ m := by
  rw [twistedMuM_eq_image_muM, Finset.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩; rw [mul_pow, (mem_muM_iff hm).mp hw, mul_one]
  · intro hz; refine ⟨(-Complex.I) * z, (mem_muM_iff hm).mpr ?_, ?_⟩
    · rw [mul_pow, hz, ← mul_pow]; simp
    · rw [← mul_assoc, show Complex.I * (-Complex.I) = 1 by simp, one_mul]

/-- The iterated resultant $\widetilde{D}^{(1)}(w)$ of `[JKS26]`, eliminating $u, v$ against
$Q^{(1)}(u) = u^m - i^m$ on $W(u, v, w)$. -/
noncomputable def jkswidetildeD1 (m : ℕ) : ℂ[X] :=
  iteratedResultant (fun _ : Fin 2 ↦ jksTwistedPolyQ m) jksAuxPolyW

theorem jkswidetildeD1_def (m : ℕ) :
    jkswidetildeD1 m = iteratedResultant (fun _ : Fin 2 ↦ jksTwistedPolyQ m) jksAuxPolyW := by
  rfl

/-- The `[JKS26]` resultant polynomial $D^{(1)}(w) = 4^{-\binom{m-1}{2}} D_3(4 w^2)$
(`eq:resultant_comparisons`). -/
noncomputable def jksD1 (m : ℕ) : ℝ[X] :=
  C (1 / (4 : ℝ) ^ (m - 1).choose 2) * (verlindePoly m 3).comp (C 4 * X ^ 2)

theorem jksD1_def (m : ℕ) :
    jksD1 m = C (1 / (4 : ℝ) ^ (m - 1).choose 2) * (verlindePoly m 3).comp (C 4 * X ^ 2) := by
  rfl

/-- Factorization $D^{(1)}(w) = \prod_{x \in \mathcal{A}(m, 3)} (w^2 - r_x / 4)$ for $m \ge 1$. -/
theorem jksD1_eq_prod_alcove {m : ℕ} (hm : 1 ≤ m) :
    jksD1 m = ∏ x ∈ alcove m 3, (X ^ 2 - C (alcoveRoot m x / 4)) := by
  have hcard : (alcove m 3).card = (m - 1).choose 2 := by rw [card_alcove hm, alcoveCard_def]
  have h4 : (4 : ℝ) ^ (m - 1).choose 2 ≠ 0 := by positivity
  rw [jksD1_def, verlindePoly_def, Polynomial.prod_comp]
  have hprod : ∏ x ∈ alcove m 3, (X - C (alcoveRoot m x)).comp (C 4 * X ^ 2) =
      C ((4 : ℝ) ^ (m - 1).choose 2) * ∏ x ∈ alcove m 3, (X ^ 2 - C (alcoveRoot m x / 4)) := by
    rw [show (4 : ℝ) ^ (m - 1).choose 2 = ∏ _x ∈ alcove m 3, (4 : ℝ) by
      rw [Finset.prod_const, hcard], map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, mul_sub,
      ← Polynomial.C_mul]
    rw [mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
  rw [hprod, ← mul_assoc, ← Polynomial.C_mul, one_div_mul_cancel h4, map_one, one_mul]

/-- Pointwise comparison $D^{(1)}(w) = 4^{-\binom{m-1}{2}} D_3(4 w^2)$ (`eq:resultant_comparisons`).
-/
theorem jksD1_eval (m : ℕ) (w : ℝ) :
    (jksD1 m).eval w = 1 / (4 : ℝ) ^ (m - 1).choose 2 * (verlindePoly m 3).eval (4 * w ^ 2) := by
  simp [jksD1_def]

/-- Pointwise comparison $D_3(w) = 4^{\binom{m-1}{2}} D^{(1)}(\sqrt{w}/2)$ for $w \ge 0$
(`eq:resultant_comparisons`). -/
theorem verlindePoly_three_eq_jksD1 (m : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    (verlindePoly m 3).eval w =
      (4 : ℝ) ^ (m - 1).choose 2 * (jksD1 m).eval (Real.sqrt w / 2) := by
  have h4 : (4 : ℝ) ^ (m - 1).choose 2 ≠ 0 := by positivity
  have harg : 4 * (Real.sqrt w / 2) ^ 2 = w := by rw [div_pow, Real.sq_sqrt hw]; ring
  rw [jksD1_eval, harg, ← mul_assoc, mul_one_div_cancel h4, one_mul]

private lemma two_mul_jksRealRoot_unit {w₁ w₂ : ℂ} (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1) :
    (2 * jksRealRoot (Complex.I * w₁) (Complex.I * w₂) : ℂ) =
      Complex.I * (w₁ - w₁⁻¹ + w₂ - w₂⁻¹ + (w₁ * w₂)⁻¹ - w₁ * w₂) := by
  have hw₁0 : w₁ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hw₁; exact zero_ne_one hw₁
  have hw₂0 : w₂ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hw₂; exact zero_ne_one hw₂
  have hsu : (starRingEnd ℂ) (Complex.I * w₁) = (-Complex.I) * w₁⁻¹ := by
    rw [map_mul, Complex.conj_I, star_eq_inv_of_norm_one hw₁]
  have hsv : (starRingEnd ℂ) (Complex.I * w₂) = (-Complex.I) * w₂⁻¹ := by
    rw [map_mul, Complex.conj_I, star_eq_inv_of_norm_one hw₂]
  have hsuv : (starRingEnd ℂ) (-Complex.I / ((Complex.I * w₁) * (Complex.I * w₂))) =
      -Complex.I * w₁ * w₂ := by
    rw [map_div₀, map_neg, Complex.conj_I, map_mul, hsu, hsv]
    field_simp [hw₁0, hw₂0]; ring_nf; simp [Complex.I_sq]
  rw [jksRealRoot_def]; push_cast
  rw [mul_add, mul_add, two_mul_re_eq_add_star, two_mul_re_eq_add_star, two_mul_re_eq_add_star,
    hsu, hsv, hsuv]
  field_simp [hw₁0, hw₂0]; ring_nf; simp [Complex.I_sq]

private lemma vandermondeProd_three (f : Fin 3 → ℂ) :
    vandermondeProd f = (f 0 - f 1) * (f 0 - f 2) * (f 1 - f 2) := by
  rw [vandermondeProd_def, Fin.prod_univ_three,
    show Finset.Ioi (0 : Fin 3) = {1, 2} from by decide,
    show Finset.Ioi (1 : Fin 3) = {2} from by decide,
    show Finset.Ioi (2 : Fin 3) = ∅ from by decide]
  simp only [Finset.prod_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    Finset.prod_singleton, Finset.prod_empty, mul_one]

private lemma circleRoot_neg_eq_inv (m : ℕ) (z : ℤ) :
    circleRoot m (-z) = (circleRoot m z)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← circleRoot_add, add_neg_cancel, circleRoot_zero])

private lemma circleRoot_sub_nat_eq_inv (m : ℕ) (z : ℤ) :
    circleRoot m ((m : ℤ) - z) = (circleRoot m z)⁻¹ := by
  by_cases hm0 : m = 0
  · subst hm0; simpa using circleRoot_neg_eq_inv 0 z
  · have hm : circleRoot m (m : ℤ) = 1 := by
      rw [circleRoot_def, show 2 * (Real.pi : ℂ) * Complex.I * ((m : ℤ) : ℂ) / (m : ℂ) =
        2 * Real.pi * Complex.I by
        have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
        push_cast; field_simp [hmC]]
      exact Complex.exp_two_pi_mul_I
    rw [sub_eq_add_neg, circleRoot_add, hm, one_mul, circleRoot_neg_eq_inv]

/-- Root-squaring identity $4 r_j(i \zeta_m^a, i \zeta_m^b)^2 = r_{(a, a + b)}$ linking the signed
cosine root of `[JKS26]` to `alcoveRoot`. -/
theorem four_mul_jksRealRoot_sq (m : ℕ) (a b : ℤ) :
    4 * jksRealRoot (Complex.I * circleRoot m a) (Complex.I * circleRoot m b) ^ 2 =
      alcoveRoot m (N := 3) ![a, a + b] := by
  apply Complex.ofReal_injective
  let w₁ := circleRoot m a
  let w₂ := circleRoot m b
  have hw₁ : ‖w₁‖ = 1 := norm_circleRoot m a
  have hw₂ : ‖w₂‖ = 1 := norm_circleRoot m b
  have hw₁0 : w₁ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hw₁; exact zero_ne_one hw₁
  have hw₂0 : w₂ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hw₂; exact zero_ne_one hw₂
  have hLHS : (4 * jksRealRoot (Complex.I * w₁) (Complex.I * w₂) ^ 2 : ℂ) =
      -(w₁ - w₁⁻¹ + w₂ - w₂⁻¹ + (w₁ * w₂)⁻¹ - w₁ * w₂) ^ 2 := by
    have h2 := congrArg (· ^ 2) (two_mul_jksRealRoot_unit hw₁ hw₂)
    simp only [mul_pow, Complex.I_sq, neg_one_mul] at h2
    calc (4 * jksRealRoot (Complex.I * w₁) (Complex.I * w₂) ^ 2 : ℂ)
        = (2 * jksRealRoot (Complex.I * w₁) (Complex.I * w₂) : ℂ) ^ 2 := by ring
      _ = -(w₁ - w₁⁻¹ + w₂ - w₂⁻¹ + (w₁ * w₂)⁻¹ - w₁ * w₂) ^ 2 := by linear_combination h2
  have hrat : -(w₁ - w₁⁻¹ + w₂ - w₂⁻¹ + (w₁ * w₂)⁻¹ - w₁ * w₂) ^ 2 =
      (1 - w₁) * (1 - w₁ * w₂) * (w₁ - w₁ * w₂) *
        (1 - w₁⁻¹) * (1 - (w₁ * w₂)⁻¹) * (w₁⁻¹ - (w₁ * w₂)⁻¹) := by
    field_simp [hw₁0, hw₂0]; ring
  have hRHS : (alcoveRoot m (N := 3) ![a, a + b] : ℂ) =
      (1 - w₁) * (1 - w₁ * w₂) * (w₁ - w₁ * w₂) *
        (1 - w₁⁻¹) * (1 - (w₁ * w₂)⁻¹) * (w₁⁻¹ - (w₁ * w₂)⁻¹) := by
    rw [alcoveRoot_eq_normSq_vandermondeProd, Complex.normSq_eq_conj_mul_self, mul_comm,
      map_vandermondeProd, vandermondeProd_three, vandermondeProd_three]
    have h0 : alcoveTupleC m (N := 3) ![a, a + b] 0 = 1 := by
      rw [alcoveTupleC_apply, show (0 : Fin 3) = ⟨0, by decide⟩ from rfl,
        alcoveExtFin_zero (by decide), circleRoot_zero]
    have h1 : alcoveTupleC m (N := 3) ![a, a + b] 1 = w₁ := by
      rw [alcoveTupleC_apply, show (1 : Fin 3) = ⟨(0 : Fin 2).1 + 1, by decide⟩ from rfl,
        alcoveExtFin_succ (by decide) _ 0]; rfl
    have h2 : alcoveTupleC m (N := 3) ![a, a + b] 2 = w₁ * w₂ := by
      rw [alcoveTupleC_apply, show (2 : Fin 3) = ⟨(1 : Fin 2).1 + 1, by decide⟩ from rfl,
        alcoveExtFin_succ (by decide) _ 1]; exact circleRoot_add m a b
    have hs0 : (starRingEnd ℂ) (alcoveTupleC m (N := 3) ![a, a + b] 0) = 1 := by rw [h0, map_one]
    have hs1 : (starRingEnd ℂ) (alcoveTupleC m (N := 3) ![a, a + b] 1) = w₁⁻¹ := by
      rw [h1, star_eq_inv_of_norm_one hw₁]
    have hs2 : (starRingEnd ℂ) (alcoveTupleC m (N := 3) ![a, a + b] 2) = (w₁ * w₂)⁻¹ := by
      rw [h2, map_mul, star_eq_inv_of_norm_one hw₁, star_eq_inv_of_norm_one hw₂, mul_inv]
    rw [hs0, hs1, hs2, h0, h1, h2]; ring
  rw [show ((4 * jksRealRoot (Complex.I * w₁) (Complex.I * w₂) ^ 2 : ℝ) : ℂ) =
    (4 * jksRealRoot (Complex.I * w₁) (Complex.I * w₂) ^ 2 : ℂ) by push_cast; ring,
    hLHS, hrat, hRHS]

private lemma jksRealRoot_inv_circleRoot (m : ℕ) (a b : ℤ) :
    jksRealRoot (Complex.I * (circleRoot m a)⁻¹) (Complex.I * (circleRoot m b)⁻¹) =
      -jksRealRoot (Complex.I * circleRoot m a) (Complex.I * circleRoot m b) := by
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  have h1 := two_mul_jksRealRoot_unit (by simp : ‖(circleRoot m a)⁻¹‖ = 1)
    (by simp : ‖(circleRoot m b)⁻¹‖ = 1)
  have h2 := two_mul_jksRealRoot_unit (norm_circleRoot m a) (norm_circleRoot m b)
  simp only [inv_inv, ← mul_inv] at h1
  push_cast at h1 h2 ⊢; linear_combination h1 + h2

/-- Dual root-squaring identity $4 r_j(i \zeta_m^a, i \zeta_m^b)^2 = r_{(m-a, 2m-a-b)}$ for pairs
with $a + b > m$. -/
theorem four_mul_jksRealRoot_sq_neg (m : ℕ) (a b : ℤ) :
    4 * jksRealRoot (Complex.I * circleRoot m a) (Complex.I * circleRoot m b) ^ 2 =
      alcoveRoot m (N := 3) ![(m : ℤ) - a, 2 * (m : ℤ) - a - b] := by
  have hneg := four_mul_jksRealRoot_sq m ((m : ℤ) - a) ((m : ℤ) - b)
  rw [circleRoot_sub_nat_eq_inv, circleRoot_sub_nat_eq_inv, jksRealRoot_inv_circleRoot, neg_sq,
    show ((m : ℤ) - a) + ((m : ℤ) - b) = 2 * (m : ℤ) - a - b by ring] at hneg
  exact hneg

private lemma jksRealRoot_eq_zero_of_degenerate (m : ℕ) {a b : ℤ}
    (hdeg : a = 0 ∨ b = 0 ∨ a + b = (m : ℤ)) :
    jksRealRoot (Complex.I * circleRoot m a) (Complex.I * circleRoot m b) = 0 := by
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  have h2 := two_mul_jksRealRoot_unit (norm_circleRoot m a) (norm_circleRoot m b)
  push_cast at h2 ⊢; rw [mul_zero, h2]
  rcases hdeg with rfl | rfl | hab
  · simp
  · simp
  · have hmul : circleRoot m a * circleRoot m b = 1 := by
      rw [← circleRoot_add, hab]; simpa using circleRoot_sub_nat_eq_inv m 0
    have hinv : circleRoot m b = (circleRoot m a)⁻¹ := eq_inv_of_mul_eq_one_right hmul
    rw [hmul, hinv]; simp

private lemma prod_range_circleRoot_sq {m : ℕ} (hm : 1 ≤ m) :
    (∏ a ∈ Finset.range m, circleRoot m (a : ℤ)) ^ 2 = 1 := by
  have hprod : ∀ s : Finset ℕ,
      ∏ a ∈ s, circleRoot m (a : ℤ) = circleRoot m (∑ a ∈ s, (a : ℤ)) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, circleRoot_add]
  have hsum2 : (2 : ℤ) * ∑ a ∈ Finset.range m, (a : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
    have h' : ((2 * ∑ i ∈ Finset.range m, i : ℕ) : ℤ) = ((m * (m - 1) : ℕ) : ℤ) := by
      rw [mul_comm]; exact congrArg Int.ofNat (Finset.sum_range_id_mul_two m)
    push_cast [Nat.cast_sub hm] at h'; linarith
  rw [hprod, pow_two, ← circleRoot_add, ← two_mul, hsum2, circleRoot_def]
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (((m : ℤ) * ((m : ℤ) - 1) : ℤ) : ℂ) / (m : ℂ) =
      (((m : ℤ) - 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hmC]]
  exact Complex.exp_int_mul_two_pi_mul_I ((m : ℤ) - 1)

private lemma circleRoot_inj_range {m : ℕ} (hm : 1 ≤ m) {a b : ℕ} (ha : a < m) (hb : b < m)
    (heq : circleRoot m (a : ℤ) = circleRoot m (b : ℤ)) : a = b := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : circleRoot m ((a : ℤ) - (b : ℤ)) = 1 := by
    rw [sub_eq_add_neg, circleRoot_add, heq, ← circleRoot_add, add_neg_cancel, circleRoot_zero]
  rw [circleRoot_def, Complex.exp_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hn' : (a : ℤ) - (b : ℤ) = (m : ℤ) * n := by
    refine Int.cast_injective (mul_right_cancel₀ hpi ?_)
    have h' := congrArg ((m : ℂ) * ·) hn
    rw [mul_div_cancel₀ _ hmC] at h'
    push_cast [Int.cast_sub] at h' ⊢; linear_combination h'
  have hn0 : n = 0 := by nlinarith
  subst hn0; omega

private lemma mem_alcove_three_of_add_lt {m : ℕ} {a b : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b < (m : ℤ)) :
    ![a, a + b] ∈ alcove m 3 := by
  rw [mem_alcove_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)); dsimp; omega
  · fin_cases i <;> dsimp <;> omega

private lemma mem_alcove_three_of_lt_add {m : ℕ} {a b : ℤ}
    (ha : a < (m : ℤ)) (hb : b < (m : ℤ)) (hab : (m : ℤ) < a + b) :
    ![(m : ℤ) - a, 2 * (m : ℤ) - a - b] ∈ alcove m 3 := by
  rw [mem_alcove_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)); dsimp; omega
  · fin_cases i <;> dsimp <;> omega

private lemma prod_twistedMuM_eq_prod_range_sq {m : ℕ} (hm : 1 ≤ m) (F : ℂ → ℂ → ℂ[X]) :
    (∏ u ∈ Fintype.piFinset fun _ : Fin 2 ↦ (twistedMuM m).image Polynomial.C,
        F ((u 0).eval 0) ((u 1).eval 0)) =
      ∏ p ∈ Finset.range m ×ˢ Finset.range m,
        F (Complex.I * circleRoot m (p.1 : ℤ)) (Complex.I * circleRoot m (p.2 : ℤ)) := by
  classical
  symm
  refine Finset.prod_bij
    (fun p _ ↦ ![Polynomial.C (Complex.I * circleRoot m (p.1 : ℤ)),
      Polynomial.C (Complex.I * circleRoot m (p.2 : ℤ))])
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun u hu ↦ ?_) (fun p _ ↦ by simp)
  · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [Fintype.mem_piFinset]; intro i; fin_cases i
    · exact Finset.mem_image_of_mem _ (Finset.mem_image.mpr ⟨p.1, Finset.mem_range.mpr hp.1, rfl⟩)
    · exact Finset.mem_image_of_mem _ (Finset.mem_image.mpr ⟨p.2, Finset.mem_range.mpr hp.2, rfl⟩)
  · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
    have h0 := mul_right_injective₀ Complex.I_ne_zero (Polynomial.C_injective (congrFun h 0))
    have h1 := mul_right_injective₀ Complex.I_ne_zero (Polynomial.C_injective (congrFun h 1))
    exact Prod.ext (circleRoot_inj_range hm hp₁.1 hp₂.1 h0)
      (circleRoot_inj_range hm hp₁.2 hp₂.2 h1)
  · rw [Fintype.mem_piFinset] at hu
    obtain ⟨z0, hz0, hzu0⟩ := Finset.mem_image.mp (hu 0)
    obtain ⟨z1, hz1, hzu1⟩ := Finset.mem_image.mp (hu 1)
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (by rwa [twistedMuM_def] at hz0)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (by rwa [twistedMuM_def] at hz1)
    refine ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, funext fun i ↦ ?_⟩
    fin_cases i <;> simp [hzu0, hzu1]

private lemma card_sdeg_three {m : ℕ} (hm : 1 ≤ m) :
    ((Finset.range m ×ˢ Finset.range m).filter
      fun p ↦ p.1 = 0 ∨ p.2 = 0 ∨ p.1 + p.2 = m).card = 3 * m - 2 := by
  let A : Finset (ℕ × ℕ) := (Finset.range m).image fun b ↦ (0, b)
  let B : Finset (ℕ × ℕ) := (Finset.Ico 1 m).image fun a ↦ (a, 0)
  let Cset : Finset (ℕ × ℕ) := (Finset.Ico 1 m).image fun a ↦ (a, m - a)
  have hSdeg_eq : (Finset.range m ×ˢ Finset.range m).filter
      (fun p ↦ p.1 = 0 ∨ p.2 = 0 ∨ p.1 + p.2 = m) = A ∪ B ∪ Cset := by
    ext ⟨a, b⟩
    simp only [A, B, Cset, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨ha, hb⟩, h1 | h2 | h3⟩
      · exact Or.inl (Or.inl ⟨b, hb, by simp [h1]⟩)
      · by_cases ha0 : a = 0
        · exact Or.inl (Or.inl ⟨b, hb, by simp [ha0]⟩)
        · exact Or.inl (Or.inr ⟨a, ⟨by omega, ha⟩, by simp [h2]⟩)
      · by_cases ha0 : a = 0
        · exact Or.inl (Or.inl ⟨b, hb, by simp [ha0]⟩)
        · exact Or.inr ⟨a, ⟨by omega, ha⟩, by simp; omega⟩
    · rintro ((⟨b', hb', h⟩ | ⟨a', ha', h⟩) | ⟨a', ha', h⟩)
      · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; exact ⟨⟨hm, hb'⟩, Or.inl rfl⟩
      · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; exact ⟨⟨ha'.2, hm⟩, Or.inr (Or.inl rfl)⟩
      · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
        exact ⟨⟨ha'.2, by omega⟩, Or.inr (Or.inr (by omega))⟩
  have hdAB : Disjoint A B := Finset.disjoint_left.mpr fun _ hA hB ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hA; obtain ⟨a, ha, h⟩ := Finset.mem_image.mp hB
    simp only [Finset.mem_Ico, Prod.ext_iff] at ha h; omega
  have hdAC : Disjoint A Cset := Finset.disjoint_left.mpr fun _ hA hC ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hA; obtain ⟨a, ha, h⟩ := Finset.mem_image.mp hC
    simp only [Finset.mem_Ico, Prod.ext_iff] at ha h; omega
  have hdBC : Disjoint B Cset := Finset.disjoint_left.mpr fun _ hB hC ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hB; obtain ⟨a', ha', h⟩ := Finset.mem_image.mp hC
    simp only [Finset.mem_Ico, Prod.ext_iff] at ha' h; omega
  rw [hSdeg_eq, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdAC, hdBC⟩),
    Finset.card_union_of_disjoint hdAB,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2),
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).1),
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).1),
    Finset.card_range, Nat.card_Ico]; omega

/-- The exact resultant identity for `[JKS26]` (`eq:resultant_comparisons`): for $m \ge 1$,
$\widetilde{D}^{(1)}(w) = 2^{m^2} w^{3m - 2} D^{(1)}(w)$. -/
theorem jkswidetildeD1_eq {m : ℕ} (hm : 1 ≤ m) :
    jkswidetildeD1 m =
      C ((2 : ℂ) ^ (m ^ 2)) * X ^ (3 * m - 2) * (jksD1 m).map (algebraMap ℝ ℂ) := by
  classical
  have hsplit : ∀ _i : Fin 2, (jksTwistedPolyQ m).map (Polynomial.C : ℂ →+* ℂ[X]) =
      ∏ z ∈ (twistedMuM m).image Polynomial.C, (X - C z) := fun _ ↦ by
    rw [Finset.prod_image (fun _ _ _ _ h ↦ Polynomial.C_injective h)]
    have hq := congrArg (Polynomial.map Polynomial.C) (jksTwistedPolyQ_eq_prod hm)
    rw [Polynomial.map_prod] at hq; convert hq using 2 with z; simp
  have hmap := map_iteratedResultant_eq_prod_piFinset (Polynomial.C : ℂ →+* ℂ[X])
    (RingHom.id ℂ[X]) (fun _ ↦ rfl) (fun _ : Fin 2 ↦ jksTwistedPolyQ m)
    (fun _ ↦ monic_jksTwistedPolyQ hm) (fun _ ↦ (twistedMuM m).image Polynomial.C)
    hsplit jksAuxPolyW
  rw [RingHom.id_apply, ← jkswidetildeD1_def] at hmap
  let S : Finset (ℕ × ℕ) := Finset.range m ×ˢ Finset.range m
  let uOf : ℕ → ℂ := fun k ↦ Complex.I * circleRoot m (k : ℤ)
  let rOf : ℕ × ℕ → ℝ := fun p ↦ jksRealRoot (uOf p.1) (uOf p.2)
  have hpi : (∏ u ∈ Fintype.piFinset fun _ : Fin 2 ↦ (twistedMuM m).image Polynomial.C,
      MvPolynomial.eval₂ (RingHom.id ℂ[X]) u jksAuxPolyW) =
      ∏ p ∈ S, (C (-2 * uOf p.1 * uOf p.2) * (X - C (rOf p : ℂ))) := by
    have heq_pi : ∀ u ∈ Fintype.piFinset fun _ : Fin 2 ↦ (twistedMuM m).image Polynomial.C,
        MvPolynomial.eval₂ (RingHom.id ℂ[X]) u jksAuxPolyW =
          C (-2 * (u 0).eval 0 * (u 1).eval 0) *
            (X - C (jksRealRoot ((u 0).eval 0) ((u 1).eval 0) : ℂ)) := fun u hu ↦ by
      rw [Fintype.mem_piFinset] at hu
      obtain ⟨z0, hz0, hzu0⟩ := Finset.mem_image.mp (hu 0)
      obtain ⟨z1, hz1, hzu1⟩ := Finset.mem_image.mp (hu 1)
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (by rwa [twistedMuM_def] at hz0)
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (by rwa [twistedMuM_def] at hz1)
      have hu0 : u = ![Polynomial.C (uOf a), Polynomial.C (uOf b)] :=
        funext fun i ↦ by fin_cases i <;> simp [uOf, hzu0, hzu1]
      refine Polynomial.funext fun w ↦ ?_
      rw [hu0, MvPolynomial.eval₂_id, evalJksAuxPolyW_eq_eval,
        evalJksAuxPolyW_eq_linear (by simp [uOf]) (by simp [uOf])]; simp [uOf]
    rw [Finset.prod_congr rfl heq_pi]
    exact prod_twistedMuM_eq_prod_range_sq hm
      (fun α β ↦ C (-2 * α * β) * (X - C (jksRealRoot α β : ℂ)))
  rw [hmap, hpi, Finset.prod_mul_distrib]
  have hlead : (∏ p ∈ S, C (-2 * uOf p.1 * uOf p.2)) = C ((2 : ℂ) ^ (m ^ 2)) := by
    rw [← map_prod Polynomial.C]; congr 1
    have hterm : ∀ p ∈ S, -2 * uOf p.1 * uOf p.2 =
        (2 : ℂ) * circleRoot m (p.1 : ℤ) * circleRoot m (p.2 : ℤ) := fun p _ ↦ by
      calc -2 * (Complex.I * circleRoot m (p.1 : ℤ)) * (Complex.I * circleRoot m (p.2 : ℤ))
          = -2 * Complex.I ^ 2 * circleRoot m (p.1 : ℤ) * circleRoot m (p.2 : ℤ) := by ring
        _ = (2 : ℂ) * circleRoot m (p.1 : ℤ) * circleRoot m (p.2 : ℤ) := by
          rw [Complex.I_sq]; ring
    have hp1 : (∏ p ∈ S, circleRoot m (p.1 : ℤ)) =
        (∏ a ∈ Finset.range m, circleRoot m (a : ℤ)) ^ m := by
      rw [Finset.prod_product]; simp_rw [Finset.prod_const, Finset.card_range, Finset.prod_pow]
    have hp2 : (∏ p ∈ S, circleRoot m (p.2 : ℤ)) =
        (∏ b ∈ Finset.range m, circleRoot m (b : ℤ)) ^ m := by
      rw [Finset.prod_product, Finset.prod_comm]
      simp_rw [Finset.prod_const, Finset.card_range, Finset.prod_pow]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_product, Finset.card_range, ← sq, hp1, hp2, mul_assoc,
      ← pow_add, ← two_mul, pow_mul, prod_range_circleRoot_sq hm, one_pow, mul_one]
  let isDeg : ℕ × ℕ → Prop := fun p ↦ p.1 = 0 ∨ p.2 = 0 ∨ p.1 + p.2 = m
  let Sdeg := S.filter isDeg
  let Snondeg := S.filter fun p ↦ ¬ isDeg p
  have hS_split : (∏ p ∈ S, (X - C (rOf p : ℂ))) =
      (∏ p ∈ Sdeg, (X - C (rOf p : ℂ))) * (∏ p ∈ Snondeg, (X - C (rOf p : ℂ))) :=
    (Finset.prod_filter_mul_prod_filter_not S isDeg _).symm
  have hdeg_part : (∏ p ∈ Sdeg, (X - C (rOf p : ℂ))) = X ^ (3 * m - 2) := by
    have hzero : ∀ p ∈ Sdeg, X - C (rOf p : ℂ) = X := fun p hp ↦ by
      obtain ⟨_, hdeg⟩ := Finset.mem_filter.mp hp
      have hr0 : rOf p = 0 := jksRealRoot_eq_zero_of_degenerate m (by
        rcases hdeg with h1 | h2 | h3 <;> [exact Or.inl (by exact_mod_cast h1);
          exact Or.inr (Or.inl (by exact_mod_cast h2));
          exact Or.inr (Or.inr (by exact_mod_cast h3))])
      simp [hr0]
    rw [Finset.prod_congr rfl hzero, Finset.prod_const, card_sdeg_three hm]
  have hnondeg_part : (∏ p ∈ Snondeg, (X - C (rOf p : ℂ))) =
      (jksD1 m).map (algebraMap ℝ ℂ) := by
    let Slt := Snondeg.filter fun p ↦ p.1 + p.2 < m
    let Sgt := Snondeg.filter fun p ↦ m < p.1 + p.2
    have hsplit_nd : (∏ p ∈ Snondeg, (X - C (rOf p : ℂ))) =
        (∏ p ∈ Slt, (X - C (rOf p : ℂ))) * (∏ p ∈ Sgt, (X - C (rOf p : ℂ))) := by
      have hSgt_eq : Sgt = Snondeg.filter fun p ↦ ¬ (p.1 + p.2 < m) := by
        ext p; simp only [Sgt, Snondeg, isDeg, Finset.mem_filter]
        exact ⟨fun ⟨h, hgt⟩ ↦ ⟨h, by omega⟩, fun ⟨⟨hp, hnd⟩, hnlt⟩ ↦
          ⟨⟨hp, hnd⟩, by have : p.1 + p.2 ≠ m := fun h ↦ hnd (Or.inr (Or.inr h)); omega⟩⟩
      rw [hSgt_eq]
      exact (Finset.prod_filter_mul_prod_filter_not Snondeg (fun p ↦ p.1 + p.2 < m) _).symm
    have hlt_bij : (∏ p ∈ Slt, (X - C (rOf p : ℂ))) =
        ∏ x ∈ alcove m 3, (X - C (rOf ((x 0).toNat, (x 1 - x 0).toNat) : ℂ)) := by
      symm; refine Finset.prod_bij (fun x _ ↦ ((x 0).toNat, (x 1 - x 0).toNat))
        (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
      · obtain ⟨hmono, hbds⟩ := mem_alcove_iff.mp hx
        have hx01 := hmono (by decide : (0 : Fin 2) < 1); have h0 := hbds 0; have h1 := hbds 1
        simp only [Slt, Snondeg, S, isDeg, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
      · obtain ⟨hmono₁, hbds₁⟩ := mem_alcove_iff.mp hx₁
        obtain ⟨hmono₂, hbds₂⟩ := mem_alcove_iff.mp hx₂
        have hx01₁ := hmono₁ (by decide : (0 : Fin 2) < 1)
        have hx01₂ := hmono₂ (by decide : (0 : Fin 2) < 1)
        have h0₁ := hbds₁ 0; have h0₂ := hbds₂ 0
        rcases Prod.ext_iff.mp heq with ⟨ha, hb⟩; funext i; fin_cases i <;> dsimp <;> omega
      · simp only [Slt, Snondeg, S, isDeg, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range] at hp
        rcases hp with ⟨⟨⟨ha, hb⟩, hnd⟩, hlt⟩
        refine ⟨![(p.1 : ℤ), (p.1 : ℤ) + (p.2 : ℤ)],
          mem_alcove_three_of_add_lt (by omega) (by omega) (by exact_mod_cast hlt), ?_⟩
        ext <;> simp
    have hgt_bij : (∏ p ∈ Sgt, (X - C (rOf p : ℂ))) =
        ∏ x ∈ alcove m 3, (X - C (rOf (m - (x 0).toNat, m - (x 1 - x 0).toNat) : ℂ)) := by
      symm; refine Finset.prod_bij (fun x _ ↦ (m - (x 0).toNat, m - (x 1 - x 0).toNat))
        (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
      · obtain ⟨hmono, hbds⟩ := mem_alcove_iff.mp hx
        have hx01 := hmono (by decide : (0 : Fin 2) < 1); have h0 := hbds 0; have h1 := hbds 1
        simp only [Sgt, Snondeg, S, isDeg, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
      · obtain ⟨hmono₁, hbds₁⟩ := mem_alcove_iff.mp hx₁
        obtain ⟨hmono₂, hbds₂⟩ := mem_alcove_iff.mp hx₂
        have hx01₁ := hmono₁ (by decide : (0 : Fin 2) < 1)
        have hx01₂ := hmono₂ (by decide : (0 : Fin 2) < 1)
        have h0₁ := hbds₁ 0; have h1₁ := hbds₁ 1; have h0₂ := hbds₂ 0; have h1₂ := hbds₂ 1
        rcases Prod.ext_iff.mp heq with ⟨ha, hb⟩; funext i; fin_cases i <;> dsimp <;> omega
      · simp only [Sgt, Snondeg, S, isDeg, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range] at hp
        rcases hp with ⟨⟨⟨ha, hb⟩, hnd⟩, hgt⟩
        refine ⟨![(m : ℤ) - (p.1 : ℤ), 2 * (m : ℤ) - (p.1 : ℤ) - (p.2 : ℤ)],
          mem_alcove_three_of_lt_add (by omega) (by omega) (by exact_mod_cast hgt), ?_⟩
        ext <;> dsimp <;> omega
    rw [hsplit_nd, hlt_bij, hgt_bij, ← Finset.prod_mul_distrib, jksD1_eq_prod_alcove hm,
      Polynomial.map_prod]
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    obtain ⟨hmono, hbds⟩ := mem_alcove_iff.mp hx
    have hx01 := hmono (by decide : (0 : Fin 2) < 1); have h0 := hbds 0; have h1 := hbds 1
    let a := (x 0).toNat; let b := (x 1 - x 0).toNat
    have haZ : (a : ℤ) = x 0 := Int.toNat_of_nonneg (le_of_lt h0.1)
    have hbZ : (b : ℤ) = x 1 - x 0 := Int.toNat_of_nonneg (by omega)
    have hneg_root : rOf (m - a, m - b) = -rOf (a, b) := by
      simp only [rOf, uOf, Int.ofNat_sub (by omega : a ≤ m), Int.ofNat_sub (by omega : b ≤ m),
        circleRoot_sub_nat_eq_inv]
      exact jksRealRoot_inv_circleRoot m a b
    have hsq_root : 4 * rOf (a, b) ^ 2 = alcoveRoot m x := by
      have hx_eq : ![(a : ℤ), (a : ℤ) + (b : ℤ)] = x := by
        rw [haZ, hbZ]; funext i; fin_cases i <;> simp
      have h4 := four_mul_jksRealRoot_sq m (a : ℤ) (b : ℤ)
      rw [hx_eq] at h4; exact h4
    have hsq_eq : (rOf (a, b) : ℂ) ^ 2 = ((alcoveRoot m x / 4 : ℝ) : ℂ) := by
      exact_mod_cast (by linarith : rOf (a, b) ^ 2 = alcoveRoot m x / 4)
    rw [show ((x 0).toNat, (x 1 - x 0).toNat) = (a, b) from rfl,
      show (m - (x 0).toNat, m - (x 1 - x 0).toNat) = (m - a, m - b) from rfl, hneg_root]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      Complex.ofReal_neg, Complex.coe_algebraMap]
    rw [← hsq_eq, Polynomial.C_neg, Polynomial.C_pow]; ring
  rw [hlead, hS_split, hdeg_part, hnondeg_part, mul_assoc]

end JKS26Comparison

end Papers.arxiv_2609_36088
