module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krauthgamer, Nir Petruschka,
   "Towards Lower Bounds for Geometric Spanners in High Dimension", arXiv:2608.08706,
   https://arxiv.org/abs/2608.08706. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Papers.arxiv_2608_08706.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shifted Scaled Mazur Map (`arXiv:2608.08706`, Theorem 4.6)

This module formalizes **Theorem 4.6** (`mazur_embedding`, `main.tex:570-582`,
citing `[Benyamini–Lindenstrauss Ch. 9]` and `[KP25, Corollary 2.3]`):

For every `2 < p < ∞` and every subset `X ⊂ ℓ_p^d` of diameter at most `C₀ > 0`, the shifted and
scaled coordinatewise Mazur map `M_X : X → ℓ_2^d` satisfies
`(2 / p) (2 C₀)^{1 - p/2} ‖x - y‖_p^{p/2} ≤ ‖M_X(x) - M_X(y)‖_2 ≤ ‖x - y‖_p`
for all `x, y ∈ X`.
-/

public section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2608_08706

section MazurMap

/-- Signed power function `φ_q(u) = sign(u) |u|^q`. -/
private noncomputable def signedRpow (q u : ℝ) : ℝ :=
  (if 0 ≤ u then (1 : ℝ) else -1) * |u| ^ q

private lemma signedRpow_of_nonneg {q u : ℝ} (hu : 0 ≤ u) :
    signedRpow q u = u ^ q := by
  simp [signedRpow, hu, abs_of_nonneg hu]

private lemma signedRpow_of_nonpos {q u : ℝ} (hq : 0 < q) (hu : u ≤ 0) :
    signedRpow q u = -((-u) ^ q) := by
  by_cases h0 : u = 0
  · subst h0
    simp [signedRpow, Real.zero_rpow hq.ne']
  · have hlt : u < 0 := lt_of_le_of_ne hu h0
    have hnot : ¬ 0 ≤ u := not_le.mpr hlt
    simp [signedRpow, hnot, abs_of_neg hlt]

private lemma signedRpow_neg {q u : ℝ} (hq : 0 < q) :
    signedRpow q (-u) = -signedRpow q u := by
  by_cases hu : 0 ≤ u
  · rw [signedRpow_of_nonneg hu, signedRpow_of_nonpos hq (by linarith), neg_neg]
  · have hlt : u < 0 := lt_of_not_ge hu
    rw [signedRpow_of_nonpos hq hlt.le, signedRpow_of_nonneg (by linarith), neg_neg]

private lemma hasDerivAt_signedRpow {q : ℝ} (hq : 1 < q) (u : ℝ) :
    HasDerivAt (signedRpow q) (q * |u| ^ (q - 1)) u := by
  rcases lt_trichotomy u 0 with hneg | rfl | hpos
  · have hev : signedRpow q =ᶠ[nhds u] fun t ↦ -((-t) ^ q) := by
      filter_upwards [gt_mem_nhds hneg] with t ht
      exact signedRpow_of_nonpos (by linarith) ht.le
    have hneg_pos : 0 < -u := by linarith
    have h1 : HasDerivAt (fun t : ℝ ↦ (-t) ^ q) (q * (-u) ^ (q - 1) * (-1)) u := by
      have hpow := (hasDerivAt_neg u).rpow_const (p := q) (Or.inl hneg_pos.ne')
      convert hpow using 1
      ring
    have h2 : HasDerivAt (fun t : ℝ ↦ -((-t) ^ q)) (q * |u| ^ (q - 1)) u := by
      have := h1.neg
      rw [abs_of_neg hneg]
      convert this using 1
      ring
    exact h2.congr_of_eventuallyEq hev
  · rw [abs_zero, Real.zero_rpow (by linarith), mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Filter.Tendsto (fun t : ℝ ↦ |t| ^ (q - 1)) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hcont : Continuous fun t : ℝ ↦ |t| ^ (q - 1) :=
        continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
      have h0 := hcont.continuousAt (x := (0 : ℝ))
      rw [ContinuousAt, abs_zero, Real.zero_rpow (by linarith)] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htne : t ≠ 0 := ht
    have h0 : signedRpow q 0 = 0 := by
      rw [signedRpow_of_nonneg le_rfl, Real.zero_rpow (by linarith)]
    simp only [smul_eq_mul, zero_add, h0, sub_zero, Real.norm_eq_abs, abs_mul, abs_inv]
    have habs : |signedRpow q t| = |t| ^ q := by
      unfold signedRpow
      split_ifs <;> simp [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) q)]
    rw [habs]
    have hpos : 0 < |t| := abs_pos.mpr htne
    have hmul : |t|⁻¹ * |t| ^ q = |t| ^ (q - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hpos]
      ring_nf
    exact le_of_eq hmul
  · have hev : signedRpow q =ᶠ[nhds u] fun t ↦ t ^ q := by
      filter_upwards [lt_mem_nhds hpos] with t ht
      exact signedRpow_of_nonneg ht.le
    have hpow := Real.hasDerivAt_rpow_const (p := q) (x := u) (Or.inl hpos.ne')
    rw [abs_of_pos hpos]
    exact hpow.congr_of_eventuallyEq hev

/-- Elementary Cauchy–Schwarz on `[0, 1]`: `(∫_0^1 f)^2 ≤ ∫_0^1 f^2` for continuous `f`. -/
private lemma sq_integral_zero_one_le {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ s in (0 : ℝ)..1, f s) ^ 2 ≤ ∫ s in (0 : ℝ)..1, (f s) ^ 2 := by
  let I : ℝ := ∫ s in (0 : ℝ)..1, f s
  have hint_f : IntervalIntegrable f MeasureTheory.volume 0 1 := hf.intervalIntegrable 0 1
  have hint_f2 : IntervalIntegrable (fun s ↦ (f s) ^ 2) MeasureTheory.volume 0 1 :=
    (hf.pow 2).intervalIntegrable 0 1
  have hint_lin : IntervalIntegrable (fun s ↦ 2 * I * f s) MeasureTheory.volume 0 1 :=
    hint_f.const_mul (2 * I)
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ I ^ 2) MeasureTheory.volume 0 1 :=
    intervalIntegrable_const
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..1, (f s - I) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hexp : (fun s ↦ (f s - I) ^ 2) = fun s ↦ ((f s) ^ 2 - 2 * I * f s) + I ^ 2 := by
    ext s; ring
  rw [hexp, intervalIntegral.integral_add (hint_f2.sub hint_lin) hint_c,
    intervalIntegral.integral_sub hint_f2 hint_lin,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hnn
  simp only [sub_zero, one_smul] at hnn
  have hI : ∫ s in (0 : ℝ)..1, f s = I := rfl
  rw [hI] at hnn
  nlinarith

/-- Superadditivity `a^q + b^q ≤ (a + b)^q` for `a, b ≥ 0` and `q ≥ 1`. -/
private lemma rpow_add_rpow_le_add_rpow {q a b : ℝ} (hq : 1 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ q + b ^ q ≤ (a + b) ^ q := by
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0 hb0
    simp [Real.zero_rpow (by linarith : q ≠ 0)]
  · have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
    have hpow_pos : 0 < (a + b) ^ q := Real.rpow_pos_of_pos hab_pos q
    have hrpow_le : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x ^ q ≤ x := fun x hx0 hx1 ↦ by
      by_cases hx : x = 0
      · subst hx; simp [Real.zero_rpow (by linarith : q ≠ 0)]
      · have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
        exact (Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 hq).trans_eq (Real.rpow_one x)
    have h1 : (a / (a + b)) ^ q ≤ a / (a + b) :=
      hrpow_le _ (div_nonneg ha hab_pos.le) ((div_le_one hab_pos).mpr (by linarith))
    have h2 : (b / (a + b)) ^ q ≤ b / (a + b) :=
      hrpow_le _ (div_nonneg hb hab_pos.le) ((div_le_one hab_pos).mpr (by linarith))
    rw [Real.div_rpow ha hab_pos.le] at h1
    rw [Real.div_rpow hb hab_pos.le] at h2
    have hsum : a ^ q / (a + b) ^ q + b ^ q / (a + b) ^ q ≤ 1 := by
      calc
        a ^ q / (a + b) ^ q + b ^ q / (a + b) ^ q ≤ a / (a + b) + b / (a + b) :=
          add_le_add h1 h2
        _ = (a + b) / (a + b) := (add_div a b (a + b)).symm
        _ = 1 := div_self hab_pos.ne'
    rw [← add_div, div_le_one hpow_pos] at hsum
    exact hsum

/-- 1D Mazur lower bound: `2^(1 - q) * |u - v|^q ≤ |φ_q(u) - φ_q(v)|` for `q > 1`. -/
private lemma signedRpow_lower_bound {q : ℝ} (hq : 1 < q) (u v : ℝ) :
    (2 : ℝ) ^ (1 - q) * |u - v| ^ q ≤ |signedRpow q u - signedRpow q v| := by
  wlog huv : v ≤ u generalizing u v
  · have h := this v u (le_of_not_ge huv)
    rwa [abs_sub_comm v u, abs_sub_comm (signedRpow q v) (signedRpow q u)] at h
  have h2le1 : (2 : ℝ) ^ (1 - q) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  by_cases hv : 0 ≤ v
  · have hu : 0 ≤ u := hv.trans huv
    rw [signedRpow_of_nonneg hu, signedRpow_of_nonneg hv, abs_of_nonneg (by linarith : 0 ≤ u - v)]
    have hmono : v ^ q ≤ u ^ q := Real.rpow_le_rpow hv huv (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr hmono)]
    have hsup := rpow_add_rpow_le_add_rpow hq.le (sub_nonneg.mpr huv) hv
    rw [sub_add_cancel] at hsup
    calc
      (2 : ℝ) ^ (1 - q) * (u - v) ^ q ≤ 1 * (u - v) ^ q :=
        mul_le_mul_of_nonneg_right h2le1 (Real.rpow_nonneg (by linarith) q)
      _ = (u - v) ^ q := one_mul _
      _ ≤ u ^ q - v ^ q := by linarith
  · push Not at hv
    by_cases hu : 0 ≤ u
    · let w : ℝ := -v
      have hw : 0 ≤ w := by linarith
      rw [signedRpow_of_nonneg hu, signedRpow_of_nonpos (by linarith) hv.le, sub_neg_eq_add]
      have hdiff : |u - v| = u + w := by
        rw [abs_of_nonneg (by linarith : 0 ≤ u - v)]; dsimp only [w]; ring
      have hpos_sum : 0 ≤ u ^ q + w ^ q :=
        add_nonneg (Real.rpow_nonneg hu q) (Real.rpow_nonneg hw q)
      rw [hdiff, abs_of_nonneg hpos_sum]
      have hconv := (convexOn_rpow hq.le).2 (Set.mem_Ici.mpr hu) (Set.mem_Ici.mpr hw)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hconv
      have hlhs : ((1 / 2 : ℝ) * u + (1 / 2 : ℝ) * w) ^ q = (2 : ℝ) ^ (-q) * (u + w) ^ q := by
        have hEq : (1 / 2 : ℝ) * u + (1 / 2 : ℝ) * w = (2 : ℝ)⁻¹ * (u + w) := by ring
        rw [hEq, Real.mul_rpow (by norm_num) (by linarith), Real.inv_rpow (by norm_num),
          ← Real.rpow_neg (by norm_num)]
      rw [hlhs] at hconv
      have h2pow : (2 : ℝ) ^ (1 - q) = 2 * (2 : ℝ) ^ (-q) := by
        rw [show (1 - q : ℝ) = 1 + (-q) by ring, Real.rpow_add (by norm_num), Real.rpow_one]
      rw [h2pow]
      linarith
    · push Not at hu
      have h0 : 0 ≤ -u := by linarith
      have h1 : -u ≤ -v := by linarith
      rw [signedRpow_of_nonpos (by linarith) hu.le, signedRpow_of_nonpos (by linarith) hv.le]
      have hdiff : |u - v| = -v - (-u) := by rw [abs_of_nonneg (by linarith : 0 ≤ u - v)]; ring
      have hmono : (-u) ^ q ≤ (-v) ^ q := Real.rpow_le_rpow h0 h1 (by linarith)
      have hrhs : |-((-u) ^ q) - -((-v) ^ q)| = (-v) ^ q - (-u) ^ q := by
        rw [show -((-u) ^ q) - -((-v) ^ q) = (-v) ^ q - (-u) ^ q by ring,
          abs_of_nonneg (sub_nonneg.mpr hmono)]
      rw [hdiff, hrhs]
      have hsup := rpow_add_rpow_le_add_rpow hq.le (sub_nonneg.mpr h1) h0
      rw [sub_add_cancel] at hsup
      calc
        (2 : ℝ) ^ (1 - q) * (-v - -u) ^ q ≤ 1 * (-v - -u) ^ q :=
          mul_le_mul_of_nonneg_right h2le1 (Real.rpow_nonneg (by linarith) q)
        _ = (-v - -u) ^ q := one_mul _
        _ ≤ (-v) ^ q - (-u) ^ q := by linarith

/-- **Theorem 4.6** (`main.tex:570-582`, citing `[KP25, Corollary 2.3]`):
For `2 < p < ∞`, every finite subset `X ⊂ ℓ_p^d` with diameter at most `C₀ > 0` admits a shifted
scaled Mazur embedding `M : X → ℓ_2^d` satisfying
`(2 / p) (2 C₀)^{1 - p/2} ‖x - y‖_p^{p/2} ≤ ‖M(x) - M(y)‖_2 ≤ ‖x - y‖_p` for all `x, y ∈ X`. -/
theorem mazur_embedding {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : (2 : ℝ) < p.toReal)
    {d : ℕ} (X : Finset (PiLp p (fun _ : Fin d ↦ ℝ)))
    {C₀ : ℝ} (hC₀ : 0 < C₀) (hdiam : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ C₀) :
    ∃ M : X → EuclideanSpace ℝ (Fin d), ∀ x y : X,
      (2 / p.toReal) * (2 * C₀) ^ (1 - p.toReal / 2) * dist x y ^ (p.toReal / 2) ≤
        dist (M x) (M y) ∧
      dist (M x) (M y) ≤ dist x y := by
  let pr : ℝ := p.toReal
  have hp : 2 < pr := hp2
  have hp_pos : 0 < pr := by linarith
  have htoReal : p.toReal = pr := rfl
  by_cases hXne : X.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hXne
    let q : ℝ := pr / 2
    have hq : 1 < q := by dsimp only [q]; linarith
    have hq_pos : 0 < q := by linarith
    let c : ℝ := (2 / pr) * C₀ ^ (1 - pr / 2)
    have hc_pos : 0 < c := by positivity
    let M : X → EuclideanSpace ℝ (Fin d) := fun x ↦
      WithLp.toLp 2 fun i : Fin d ↦ c * signedRpow q (x.val i - x₀ i)
    refine ⟨M, fun x y ↦ ?_⟩
    let a : Fin d → ℝ := fun i ↦ x.val i - x₀ i
    let b : Fin d → ℝ := fun i ↦ y.val i - x₀ i
    have hdist_lp : dist x y = (∑ i : Fin d, |a i - b i| ^ pr) ^ (1 / pr) := by
      change dist x.val y.val = _
      rw [PiLp.dist_eq_sum (by rw [htoReal]; exact hp_pos), htoReal]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.dist_eq]
      congr 2
      dsimp only [a, b]; ring
    have hdist_l2 : dist (M x) (M y) =
        c * (∑ i : Fin d, (signedRpow q (a i) - signedRpow q (b i)) ^ 2) ^ (1 / 2 : ℝ) := by
      rw [EuclideanSpace.dist_eq]
      have hsum : ∑ i : Fin d, dist (M x i) (M y i) ^ 2 =
          c ^ 2 * ∑ i : Fin d, (signedRpow q (a i) - signedRpow q (b i)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.dist_eq, sq_abs]
        change (c * signedRpow q (a i) - c * signedRpow q (b i)) ^ 2 = _
        ring
      rw [hsum, Real.sqrt_eq_rpow, Real.mul_rpow (sq_nonneg c)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ← Real.rpow_natCast c 2,
        ← Real.rpow_mul hc_pos.le]
      norm_num
    constructor
    · rw [hdist_l2]
      have hterm : ∀ i : Fin d,
          ((2 : ℝ) ^ (1 - q)) ^ 2 * |a i - b i| ^ pr ≤
            (signedRpow q (a i) - signedRpow q (b i)) ^ 2 := fun i ↦ by
        have h1 := signedRpow_lower_bound hq (a i) (b i)
        have hnn : 0 ≤ (2 : ℝ) ^ (1 - q) * |a i - b i| ^ q := by positivity
        have hsq := sq_le_sq'
          (by linarith [abs_nonneg (signedRpow q (a i) - signedRpow q (b i))]) h1
        rw [sq_abs, mul_pow, ← Real.rpow_natCast (|a i - b i| ^ q) 2,
          ← Real.rpow_mul (abs_nonneg _)] at hsq
        have hq2 : q * (2 : ℕ) = pr := by dsimp only [q]; push_cast; ring
        rwa [hq2] at hsq
      have hsum_le : ((2 : ℝ) ^ (1 - q)) ^ 2 * ∑ i : Fin d, |a i - b i| ^ pr ≤
          ∑ i : Fin d, (signedRpow q (a i) - signedRpow q (b i)) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ hterm i
      have hsum_nn : 0 ≤ ∑ i : Fin d, |a i - b i| ^ pr :=
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) pr
      have hsqrt_le : (2 : ℝ) ^ (1 - q) * (∑ i : Fin d, |a i - b i| ^ pr) ^ (1 / 2 : ℝ) ≤
          (∑ i : Fin d, (signedRpow q (a i) - signedRpow q (b i)) ^ 2) ^ (1 / 2 : ℝ) := by
        have h1 := Real.rpow_le_rpow (by positivity) hsum_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [Real.mul_rpow (sq_nonneg _) hsum_nn, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (Real.rpow_nonneg (by norm_num) _)] at h1
        norm_num at h1
        exact h1
      have hdist_rpow : dist x y ^ (pr / 2) = (∑ i : Fin d, |a i - b i| ^ pr) ^ (1 / 2 : ℝ) := by
        rw [hdist_lp, ← Real.rpow_mul hsum_nn]
        congr 1; field_simp [hp_pos.ne']
      have hconst : (2 / pr) * (2 * C₀) ^ (1 - pr / 2) = c * (2 : ℝ) ^ (1 - q) := by
        dsimp only [c, q]
        rw [Real.mul_rpow (by norm_num) hC₀.le]
        ring
      change (2 / pr) * (2 * C₀) ^ (1 - pr / 2) * dist x y ^ (pr / 2) ≤ _
      rw [hconst, hdist_rpow, mul_assoc]
      exact mul_le_mul_of_nonneg_left hsqrt_le hc_pos.le
    · rw [hdist_l2]
      have hcoord : ∀ i : Fin d,
          (signedRpow q (a i) - signedRpow q (b i)) ^ 2 ≤
            ∫ s in (0 : ℝ)..1,
              (q * |a i + s * (b i - a i)| ^ (q - 1) * (b i - a i)) ^ 2 := fun i ↦ by
        let g : ℝ → ℝ := fun s ↦ signedRpow q (a i + s * (b i - a i))
        let g' : ℝ → ℝ := fun s ↦ q * |a i + s * (b i - a i)| ^ (q - 1) * (b i - a i)
        have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' s) s := fun s _ ↦ by
          have hlin : HasDerivAt (fun t : ℝ ↦ a i + t * (b i - a i)) (b i - a i) s := by
            simpa using (hasDerivAt_id s |>.mul_const (b i - a i)).const_add (a i)
          exact (hasDerivAt_signedRpow hq _).comp s hlin
        have hcont : Continuous g' := by
          refine ((continuous_const.mul ?_).mul continuous_const)
          exact (continuous_const.add (continuous_id.mul continuous_const)).abs.rpow_const
            fun _ ↦ Or.inr (by linarith)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (hcont.intervalIntegrable 0 1)
        have hdiff : signedRpow q (b i) - signedRpow q (a i) = g 1 - g 0 := by
          simp [g]
        rw [show (signedRpow q (a i) - signedRpow q (b i)) ^ 2 =
            (signedRpow q (b i) - signedRpow q (a i)) ^ 2 by ring, hdiff, ← hftc]
        exact sq_integral_zero_one_le hcont
      have hint_i : ∀ i : Fin d, IntervalIntegrable
          (fun s : ℝ ↦ (q * |a i + s * (b i - a i)| ^ (q - 1) * (b i - a i)) ^ 2)
          MeasureTheory.volume 0 1 := fun i ↦ by
        have hcont : Continuous fun s : ℝ ↦
            (q * |a i + s * (b i - a i)| ^ (q - 1) * (b i - a i)) ^ 2 := by
          refine (((continuous_const.mul ?_).mul continuous_const).pow 2)
          exact (continuous_const.add (continuous_id.mul continuous_const)).abs.rpow_const
            fun _ ↦ Or.inr (by linarith)
        exact hcont.intervalIntegrable 0 1
      have hint_sum : ∀ s : Finset (Fin d),
          IntervalIntegrable
            (fun t : ℝ ↦ ∑ i ∈ s, (q * |a i + t * (b i - a i)| ^ (q - 1) * (b i - a i)) ^ 2)
            MeasureTheory.volume 0 1 ∧
          (∑ i ∈ s, ∫ t in (0 : ℝ)..1,
            (q * |a i + t * (b i - a i)| ^ (q - 1) * (b i - a i)) ^ 2) =
          ∫ t in (0 : ℝ)..1,
            ∑ i ∈ s, (q * |a i + t * (b i - a i)| ^ (q - 1) * (b i - a i)) ^ 2 := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          exact ⟨intervalIntegrable_const, by simp⟩
        | insert i t hi ih =>
          simp only [Finset.sum_insert hi]
          refine ⟨(hint_i i).add ih.1, ?_⟩
          rw [intervalIntegral.integral_add (hint_i i) ih.1, ih.2]
      have hsum_int : ∑ i : Fin d, (signedRpow q (a i) - signedRpow q (b i)) ^ 2 ≤
          ∫ s in (0 : ℝ)..1,
            ∑ i : Fin d, (q * |a i + s * (b i - a i)| ^ (q - 1) * (b i - a i)) ^ 2 := by
        rw [← (hint_sum Finset.univ).2]
        exact Finset.sum_le_sum fun i _ ↦ hcoord i
      have hpointwise : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ∑ i : Fin d, (q * |a i + s * (b i - a i)| ^ (q - 1) * (b i - a i)) ^ 2 ≤
            q ^ 2 * C₀ ^ (pr - 2) * dist x y ^ 2 := by
        intro s ⟨hs0, hs1⟩
        let r : ℝ := pr / (pr - 2)
        have hconj : r.HolderConjugate q := by
          rw [Real.holderConjugate_iff]
          refine ⟨by dsimp only [r]; rw [one_lt_div (by linarith)]; linarith, ?_⟩
          dsimp only [r, q]
          field_simp [hp_pos.ne', (by linarith : pr - 2 ≠ 0)]
          ring
        have hrew : ∑ i : Fin d, (q * |a i + s * (b i - a i)| ^ (q - 1) * (b i - a i)) ^ 2 =
            q ^ 2 * ∑ i : Fin d,
              (|a i + s * (b i - a i)| ^ (pr - 2)) * (|a i - b i| ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hpow1 : (|a i + s * (b i - a i)| ^ (q - 1)) ^ 2 =
              |a i + s * (b i - a i)| ^ (pr - 2) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (abs_nonneg _)]
            congr 1; dsimp only [q]; push_cast; ring
          have hpow2 : (b i - a i) ^ 2 = |a i - b i| ^ 2 := by
            rw [sq_abs]; ring
          calc
            (q * |a i + s * (b i - a i)| ^ (q - 1) * (b i - a i)) ^ 2
                = q ^ 2 * (|a i + s * (b i - a i)| ^ (q - 1)) ^ 2 * (b i - a i) ^ 2 := by ring
            _ = q ^ 2 * (|a i + s * (b i - a i)| ^ (pr - 2) * |a i - b i| ^ 2) := by
                rw [hpow1, hpow2]; ring
        rw [hrew]
        have hholder := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (Fin d))
          (fun i ↦ |a i + s * (b i - a i)| ^ (pr - 2))
          (fun i ↦ |a i - b i| ^ 2) hconj
        have hγ_norm : (∑ i : Fin d, (|a i + s * (b i - a i)| ^ (pr - 2)) ^ r) ^ (1 / r) ≤
            C₀ ^ (pr - 2) := by
          let v : PiLp p (fun _ : Fin d ↦ ℝ) :=
            (1 - s) • (x.val - x₀) + s • (y.val - x₀)
          have hv_coord : ∀ i : Fin d, v i = a i + s * (b i - a i) := fun i ↦ by
            simp only [v, a, b, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
            ring
          have hv_norm_le : ‖v‖ ≤ C₀ := by
            calc
              ‖v‖ ≤ ‖(1 - s) • (x.val - x₀)‖ + ‖s • (y.val - x₀)‖ := norm_add_le _ _
              _ = (1 - s) * dist x.val x₀ + s * dist y.val x₀ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
                  Real.norm_of_nonneg hs0, dist_eq_norm, dist_eq_norm]
              _ ≤ (1 - s) * C₀ + s * C₀ := by
                have hxC : dist x.val x₀ ≤ C₀ := hdiam x.val x.property x₀ hx₀
                have hyC : dist y.val x₀ ≤ C₀ := hdiam y.val y.property x₀ hx₀
                nlinarith
              _ = C₀ := by ring
          have hv_sum : ∑ i : Fin d, (|a i + s * (b i - a i)| ^ (pr - 2)) ^ r =
              ‖v‖ ^ pr := by
            rw [PiLp.norm_eq_sum (by rw [htoReal]; exact hp_pos), htoReal,
              ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) pr),
              one_div_mul_cancel hp_pos.ne', Real.rpow_one]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← hv_coord i, Real.norm_eq_abs, ← Real.rpow_mul (abs_nonneg _)]
            congr 1; dsimp only [r]; field_simp [(by linarith : pr - 2 ≠ 0)]
          rw [hv_sum, ← Real.rpow_mul (norm_nonneg v)]
          have hexp : pr * (1 / r) = pr - 2 := by
            dsimp only [r]; field_simp [hp_pos.ne', (by linarith : pr - 2 ≠ 0)]
          rw [hexp]
          exact Real.rpow_le_rpow (norm_nonneg v) hv_norm_le (by linarith)
        have hdiff_norm : (∑ i : Fin d, (|a i - b i| ^ 2) ^ q) ^ (1 / q) = dist x y ^ 2 := by
          have hsum_eq : ∑ i : Fin d, (|a i - b i| ^ 2) ^ q = ∑ i : Fin d, |a i - b i| ^ pr := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Real.rpow_natCast |a i - b i| 2, ← Real.rpow_mul (abs_nonneg _)]
            congr 1; dsimp only [q]; push_cast; ring
          rw [hsum_eq, hdist_lp, ← Real.rpow_natCast _ 2,
            ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) pr)]
          congr 1; dsimp only [q]; push_cast; field_simp [hp_pos.ne']
        have hsum_abs : ∑ i : Fin d, |a i + s * (b i - a i)| ^ (pr - 2) * |a i - b i| ^ 2 ≤
            (∑ i : Fin d, (|a i + s * (b i - a i)| ^ (pr - 2)) ^ r) ^ (1 / r) *
              (∑ i : Fin d, (|a i - b i| ^ 2) ^ q) ^ (1 / q) := by
          have habs1 : ∀ i : Fin d,
              abs (|a i + s * (b i - a i)| ^ (pr - 2)) = |a i + s * (b i - a i)| ^ (pr - 2) :=
            fun _ ↦ abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) (pr - 2))
          have habs2 : ∀ i : Fin d, abs (|a i - b i| ^ 2) = |a i - b i| ^ 2 :=
            fun _ ↦ abs_of_nonneg (sq_nonneg _)
          simpa only [habs1, habs2] using hholder
        rw [hdiff_norm] at hsum_abs
        calc
          q ^ 2 * ∑ i : Fin d, |a i + s * (b i - a i)| ^ (pr - 2) * |a i - b i| ^ 2
              ≤ q ^ 2 * ((∑ i : Fin d, (|a i + s * (b i - a i)| ^ (pr - 2)) ^ r) ^ (1 / r) *
                  dist x y ^ 2) := mul_le_mul_of_nonneg_left hsum_abs (sq_nonneg q)
          _ ≤ q ^ 2 * (C₀ ^ (pr - 2) * dist x y ^ 2) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hγ_norm (sq_nonneg _)) (sq_nonneg q)
          _ = q ^ 2 * C₀ ^ (pr - 2) * dist x y ^ 2 := by ring
      have htot_sq : ∑ i : Fin d, (signedRpow q (a i) - signedRpow q (b i)) ^ 2 ≤
          q ^ 2 * C₀ ^ (pr - 2) * dist x y ^ 2 := by
        calc
          ∑ i : Fin d, (signedRpow q (a i) - signedRpow q (b i)) ^ 2
              ≤ ∫ s in (0 : ℝ)..1,
                  ∑ i : Fin d, (q * |a i + s * (b i - a i)| ^ (q - 1) * (b i - a i)) ^ 2 :=
            hsum_int
          _ ≤ ∫ _s in (0 : ℝ)..1, q ^ 2 * C₀ ^ (pr - 2) * dist x y ^ 2 :=
            intervalIntegral.integral_mono_on zero_le_one
              (hint_sum Finset.univ).1 intervalIntegrable_const hpointwise
          _ = q ^ 2 * C₀ ^ (pr - 2) * dist x y ^ 2 := by
            rw [intervalIntegral.integral_const]; simp
      have hsqrt_ub :
          (∑ i : Fin d, (signedRpow q (a i) - signedRpow q (b i)) ^ 2) ^ (1 / 2 : ℝ) ≤
            q * C₀ ^ (pr / 2 - 1) * dist x y := by
        have h1 := Real.rpow_le_rpow
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) htot_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have h2 : (q ^ 2 * C₀ ^ (pr - 2) * dist x y ^ 2) ^ (1 / 2 : ℝ) =
            q * C₀ ^ (pr / 2 - 1) * dist x y := by
          rw [Real.mul_rpow (mul_nonneg (sq_nonneg q) (Real.rpow_nonneg hC₀.le _)) (sq_nonneg _),
            Real.mul_rpow (sq_nonneg q) (Real.rpow_nonneg hC₀.le _),
            ← Real.rpow_natCast q 2, ← Real.rpow_mul hq_pos.le,
            ← Real.rpow_mul hC₀.le,
            ← Real.rpow_natCast (dist x y) 2, ← Real.rpow_mul dist_nonneg]
          have h2a : (2 : ℕ) * (1 / 2 : ℝ) = 1 := by norm_num
          have h2b : (pr - 2) * (1 / 2 : ℝ) = pr / 2 - 1 := by ring
          rw [h2a, h2b, Real.rpow_one, Real.rpow_one]
        exact h1.trans_eq h2
      have hcancel : c * (q * C₀ ^ (pr / 2 - 1)) = 1 := by
        dsimp only [c, q]
        have hC_inv : C₀ ^ (1 - pr / 2) * C₀ ^ (pr / 2 - 1) = 1 := by
          rw [← Real.rpow_add hC₀]
          norm_num
        calc
          2 / pr * C₀ ^ (1 - pr / 2) * (pr / 2 * C₀ ^ (pr / 2 - 1))
              = (2 / pr * (pr / 2)) * (C₀ ^ (1 - pr / 2) * C₀ ^ (pr / 2 - 1)) := by ring
          _ = 1 * 1 := by rw [hC_inv]; field_simp [hp_pos.ne']
          _ = 1 := one_mul 1
      calc
        c * (∑ i : Fin d, (signedRpow q (a i) - signedRpow q (b i)) ^ 2) ^ (1 / 2 : ℝ)
            ≤ c * (q * C₀ ^ (pr / 2 - 1) * dist x y) :=
          mul_le_mul_of_nonneg_left hsqrt_ub hc_pos.le
        _ = (c * (q * C₀ ^ (pr / 2 - 1))) * dist x y := by ring
        _ = dist x y := by rw [hcancel, one_mul]
  · refine ⟨fun x ↦ (hXne ⟨x.val, x.property⟩).elim, fun x _ ↦ (hXne ⟨x.val, x.property⟩).elim⟩

end MazurMap

end Papers.arxiv_2608_08706
