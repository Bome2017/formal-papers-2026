module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheuk Fung (Joshua) Lau, "On the number of
   prime factors of consecutive integers", arXiv:2604.15042 (v3),
   https://arxiv.org/abs/2604.15042, DOI: https://doi.org/10.1112/jlms.70761. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.GevreyBump.FourierDecay
public import Papers.arxiv_2604_15042.Parameters
public import Papers.arxiv_2604_15042.ZetaLocalFactor
import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2604_15042.LocalEulerProduct

/-!
# One-Dimensional Sieve Euler Product, Truncated Integral, and Local Factor
Formalizes `G_k`, `N_k`, `𝒫_k`, and `I_k(d_*)` from Subsections 6.2 & 6.4 (`main__1_.tex` v3).
## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2604_15042
open Filter Finset Gevrey MeasureTheory Real
open scoped BigOperators Topology
/-! ### 1. One-Dimensional Euler Summands, Infinite Product, and Truncation Box -/
/-- Local Euler summand `u_p(z, z') = p^{-(1+z)} + p^{-(1+z')} - p^{-(1+z+z')}`. -/
noncomputable def oneDimU (p : ℕ) (z z' : ℂ) : ℂ :=
  (p : ℂ) ^ (-(1 + z)) + (p : ℂ) ^ (-(1 + z')) - (p : ℂ) ^ (-(1 + z + z'))
/-- Defining equation for `oneDimU`. -/
lemma oneDimU_def (p : ℕ) (z z' : ℂ) : oneDimU p z z' =
    (p : ℂ) ^ (-(1 + z)) + (p : ℂ) ^ (-(1 + z')) - (p : ℂ) ^ (-(1 + z + z')) := by rfl
/-- Conjugation symmetry of `oneDimU`. -/
@[simp, grind =] theorem oneDimU_conj (p : ℕ) (z z' : ℂ) :
    starRingEnd ℂ (oneDimU p z z') = oneDimU p (starRingEnd ℂ z) (starRingEnd ℂ z') := by
  have harg : (p : ℂ).arg ≠ Real.pi := by
    rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg p)]
    exact Real.pi_ne_zero.symm
  have hc (w : ℂ) : starRingEnd ℂ ((p : ℂ) ^ w) = (p : ℂ) ^ (starRingEnd ℂ w) := by
    simpa [Complex.conj_natCast] using (Complex.cpow_conj (p : ℂ) w harg).symm
  rw [oneDimU_def, oneDimU_def]; simp only [map_sub, map_add, map_neg, map_one, hc]
private lemma norm_oneDimU_le_rpow {p : ℕ} (hp : p.Prime) {z z' : ℂ} {s : ℝ}
    (hs : 0 ≤ s) (hz : s ≤ z.re) (hz' : s ≤ z'.re) :
    ‖oneDimU p z z'‖ ≤ 3 * (p : ℝ) ^ (-(1 + s)) := by
  have hcp (w : ℂ) (hw : s ≤ w.re) : ‖(p : ℂ) ^ (-(1 + w))‖ ≤ (p : ℝ) ^ (-(1 + s)) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hp.pos),
      Complex.neg_re, Complex.add_re, Complex.one_re]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) (by linarith)
  have h3 : ‖(p : ℂ) ^ (-(1 + z + z'))‖ ≤ (p : ℝ) ^ (-(1 + s)) := by
    simpa only [add_assoc] using hcp (z + z') (by rw [Complex.add_re]; linarith)
  rw [oneDimU_def]; linarith [hcp z hz, hcp z' hz', norm_sub_le ((p : ℂ) ^ (-(1 + z)) +
    (p : ℂ) ^ (-(1 + z'))) ((p : ℂ) ^ (-(1 + z + z'))),
    norm_add_le ((p : ℂ) ^ (-(1 + z))) ((p : ℂ) ^ (-(1 + z')))]
/-- Pointwise bound `‖oneDimU p z z'‖ ≤ 3 / p` for prime `p` and `0 ≤ z.re, z'.re`. -/
theorem norm_oneDimU_le {p : ℕ} (hp : p.Prime) {z z' : ℂ} (hz : 0 ≤ z.re) (hz' : 0 ≤ z'.re) :
    ‖oneDimU p z z'‖ ≤ 3 / (p : ℝ) := by
  simpa [Real.rpow_neg_one, div_eq_mul_inv] using norm_oneDimU_le_rpow hp le_rfl hz hz'
/-- Interaction ratio `v_p(z, z') = u_p(z, z') / (1 - u_p(z, z'))`. -/
noncomputable def oneDimV (p : ℕ) (z z' : ℂ) : ℂ := oneDimU p z z' / (1 - oneDimU p z z')
/-- Defining equation for `oneDimV`. -/
lemma oneDimV_def (p : ℕ) (z z' : ℂ) :
    oneDimV p z z' = oneDimU p z z' / (1 - oneDimU p z z') := by rfl
/-- Nonvanishing of `1 - oneDimU p z z'` for prime `p ≥ 4` and `0 ≤ z.re, z'.re`. -/
theorem one_sub_oneDimU_ne_zero {p : ℕ} (hp : p.Prime) (hp4 : 4 ≤ p) {z z' : ℂ}
    (hz : 0 ≤ z.re) (hz' : 0 ≤ z'.re) : 1 - oneDimU p z z' ≠ 0 := fun h0 ↦ by
  have h1 : ‖oneDimU p z z'‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
  have hle : ‖oneDimU p z z'‖ ≤ 3 / 4 := (norm_oneDimU_le hp hz hz').trans
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hp4)); linarith
/-- Algebraic identity `(1 - oneDimU p z z')⁻¹ = 1 + oneDimV p z z'`. -/
theorem inv_one_sub_oneDimU_eq_one_add_oneDimV {p : ℕ} {z z' : ℂ} (h : 1 - oneDimU p z z' ≠ 0) :
    (1 - oneDimU p z z')⁻¹ = 1 + oneDimV p z z' := by rw [oneDimV_def]; field_simp [h]; ring
/-- Pointwise bound `‖oneDimV p z z'‖ ≤ 4 / p` for prime `p ≥ 12` and `0 ≤ z.re, z'.re`. -/
theorem norm_oneDimV_le {p : ℕ} (hp : p.Prime) (hp12 : 12 ≤ p) {z z' : ℂ}
    (hz : 0 ≤ z.re) (hz' : 0 ≤ z'.re) : ‖oneDimV p z z'‖ ≤ 4 / (p : ℝ) := by
  have hule := norm_oneDimU_le hp hz hz'
  have hu14 : ‖oneDimU p z z'‖ ≤ 1 / 4 := hule.trans ((div_le_div_of_nonneg_left (by norm_num)
    (by norm_num) (by exact_mod_cast hp12 : (12 : ℝ) ≤ p)).trans_eq (by norm_num))
  have hden : (3 / 4 : ℝ) ≤ ‖1 - oneDimU p z z'‖ := by
    have := norm_sub_norm_le (1 : ℂ) (oneDimU p z z'); rw [norm_one] at this; linarith
  rw [oneDimV_def, norm_div]; exact (div_le_div₀ (by positivity) hule (by norm_num) hden).trans_eq
    (by ring)
/-- One-dimensional Euler product `G_k(t, t') = ∏_{p > w(x)} (1 - u_p(z_k(t), z_k(t')))`. -/
noncomputable def oneDimEulerProduct (x A : ℝ) (k : ℕ) (t t' : ℝ) : ℂ :=
  ∏' p : {p : ℕ // p.Prime ∧ wParam x < (p : ℝ)},
    (1 - oneDimU p.1 (complexShift x A k t) (complexShift x A k t'))
/-- Defining equation for `oneDimEulerProduct`. -/
lemma oneDimEulerProduct_def (x A : ℝ) (k : ℕ) (t t' : ℝ) :
    oneDimEulerProduct x A k t t' = ∏' p : {p : ℕ // p.Prime ∧ wParam x < (p : ℝ)},
      (1 - oneDimU p.1 (complexShift x A k t) (complexShift x A k t')) := by rfl
private abbrev PrimeGt (w : ℝ) := {p : ℕ // p.Prime ∧ w < (p : ℝ)}
private lemma complexShift_re_pos {x A : ℝ} {k : ℕ} (hlog : 0 < Real.log (RParam x A k))
    (t : ℝ) : 0 < (complexShift x A k t).re := by rw [complexShift_re]; exact one_div_pos.mpr hlog
private lemma summable_prime_gt_rpow_neg {w s : ℝ} (hs : 0 < s) :
    Summable (fun p : PrimeGt w ↦ 3 * (p.1 : ℝ) ^ (-(1 + s))) :=
  (((Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + s)).mul_left 3).congr fun p ↦ by
    rw [← Real.rpow_neg (Nat.cast_nonneg p)]).comp_injective Subtype.val_injective
private lemma summable_norm_neg_oneDimU {x A : ℝ} {k : ℕ} (hlog : 0 < Real.log (RParam x A k))
    (t t' : ℝ) : Summable (fun p : PrimeGt (wParam x) ↦
      ‖-oneDimU p.1 (complexShift x A k t) (complexShift x A k t')‖) :=
  (summable_prime_gt_rpow_neg (one_div_pos.mpr hlog)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun p ↦ (norm_neg _).trans_le <| norm_oneDimU_le_rpow p.2.1 (one_div_pos.mpr hlog).le
      (by rw [complexShift_re]) (by rw [complexShift_re])
/-- Multipliability of `∏_{p > w(x)} (1 - oneDimU ...)` when `0 < log R_k(x, A)`. -/
theorem multipliable_one_sub_oneDimU {x A : ℝ} {k : ℕ} (hlog : 0 < Real.log (RParam x A k))
    (t t' : ℝ) : Multipliable (fun p : {p : ℕ // p.Prime ∧ wParam x < (p : ℝ)} ↦
      (1 - oneDimU p.1 (complexShift x A k t) (complexShift x A k t'))) := by
  simpa [sub_eq_add_neg] using
    multipliable_one_add_of_summable (summable_norm_neg_oneDimU hlog t t')
/-- Conjugation symmetry `conj (G_k(t, t')) = G_k(-t, -t')`. -/
theorem oneDimEulerProduct_conj (x A : ℝ) (k : ℕ) (t t' : ℝ) :
    starRingEnd ℂ (oneDimEulerProduct x A k t t') = oneDimEulerProduct x A k (-t) (-t') := by
  have hcs (u : ℝ) : starRingEnd ℂ (complexShift x A k u) = complexShift x A k (-u) := by
    rw [complexShift_def, complexShift_def, map_div₀, Complex.conj_ofReal, map_add, map_one,
      map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]; ring
  let f (u v : ℝ) : PrimeGt (wParam x) → ℂ :=
    fun p ↦ 1 - oneDimU p.1 (complexShift x A k u) (complexShift x A k v)
  have hfg (p) : starRingEnd ℂ (f t t' p) = f (-t) (-t') p := by
    dsimp [f]; rw [map_sub, map_one, oneDimU_conj, hcs, hcs]
  rw [oneDimEulerProduct_def, oneDimEulerProduct_def]; by_cases hf : Multipliable (f t t')
  · exact ((hf.hasProd.map (starRingEnd ℂ) Complex.continuous_conj).congr_fun
      fun p ↦ (hfg p).symm).tprod_eq.symm
  · have hg : ¬ Multipliable (f (-t) (-t')) := fun hmg ↦ hf (((hmg.hasProd.map (starRingEnd ℂ)
      Complex.continuous_conj).congr_fun fun p ↦ by simp [← hfg p]).multipliable)
    rw [tprod_eq_one_of_not_multipliable hf, tprod_eq_one_of_not_multipliable hg, map_one]
/-- Joint continuity of `oneDimEulerProduct x A k` on `ℝ × ℝ` when `0 < log R_k(x, A)`. -/
theorem continuous_oneDimEulerProduct {x A : ℝ} {k : ℕ} (hlog : 0 < Real.log (RParam x A k)) :
    Continuous (Function.uncurry (oneDimEulerProduct x A k)) := by
  let f : PrimeGt (wParam x) → ℝ × ℝ → ℂ :=
    fun p q ↦ -oneDimU p.1 (complexShift x A k q.1) (complexShift x A k q.2)
  have hcont (p : PrimeGt (wParam x)) : Continuous (f p) := by
    have hp0 : (p.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.2.1.ne_zero
    have hz1 : Continuous (fun q : ℝ × ℝ ↦ complexShift x A k q.1) :=
      (continuous_complexShift x A k).comp continuous_fst
    have hz2 : Continuous (fun q : ℝ × ℝ ↦ complexShift x A k q.2) :=
      (continuous_complexShift x A k).comp continuous_snd
    dsimp [f]; simp_rw [oneDimU_def]; exact (((continuous_const.add hz1).neg.const_cpow
      (Or.inl hp0)).add ((continuous_const.add hz2).neg.const_cpow (Or.inl hp0)) |>.sub
      (((continuous_const.add hz1).add hz2).neg.const_cpow (Or.inl hp0))).neg
  rw [continuous_iff_continuousAt]; intro q₀
  have htend := (hasProdUniformlyOn_iff_tendstoUniformlyOn.mp
    ((summable_prime_gt_rpow_neg (one_div_pos.mpr hlog)).hasProdUniformlyOn_one_add
      (isCompact_closedBall q₀ 1) (Eventually.of_forall fun p q _ ↦ (norm_neg _).trans_le <|
        norm_oneDimU_le_rpow p.2.1 (one_div_pos.mpr hlog).le
          (by rw [complexShift_re]) (by rw [complexShift_re]))
      fun p ↦ (hcont p).continuousOn)).continuousOn (Eventually.of_forall fun _ ↦
        continuousOn_finsetProd _ fun p _ ↦
          (continuous_const.add (hcont p)).continuousOn).frequently
  rw [show Function.uncurry (oneDimEulerProduct x A k) = fun q ↦ ∏' p : PrimeGt (wParam x),
      (1 + f p q) by ext q; simp [Function.uncurry, oneDimEulerProduct_def, f, sub_eq_add_neg]]
  exact htend.continuousAt (Metric.closedBall_mem_nhds q₀ zero_lt_one)
/-- Nonvanishing of `oneDimEulerProduct x A k t t'` when `4 ≤ w(x)` and `0 < log R_k(x, A)`. -/
theorem oneDimEulerProduct_ne_zero {x A : ℝ} {k : ℕ} (hw4 : 4 ≤ wParam x)
    (hlog : 0 < Real.log (RParam x A k)) (t t' : ℝ) : oneDimEulerProduct x A k t t' ≠ 0 := by
  rw [oneDimEulerProduct_def, show (fun p : PrimeGt (wParam x) ↦ 1 - oneDimU p.1
    (complexShift x A k t) (complexShift x A k t')) = fun p ↦ 1 + (-oneDimU p.1
      (complexShift x A k t) (complexShift x A k t')) by ext; ring]
  refine tprod_one_add_ne_zero_of_summable (fun p ↦ ?_) (summable_norm_neg_oneDimU hlog t t')
  simpa [sub_eq_add_neg] using one_sub_oneDimU_ne_zero p.2.1
    (by exact_mod_cast (hw4.trans_lt p.2.2).le)
    (complexShift_re_pos hlog t).le (complexShift_re_pos hlog t').le
/-- Truncated coordinate interval `[- (log x)^(1/5), (log x)^(1/5)]`. -/
noncomputable def truncBox (x : ℝ) : Set ℝ :=
  Set.Icc (-(Real.log x) ^ (1 / 5 : ℝ)) ((Real.log x) ^ (1 / 5 : ℝ))
/-- Defining equation for `truncBox`. -/
lemma truncBox_def (x : ℝ) :
    truncBox x = Set.Icc (-(Real.log x) ^ (1 / 5 : ℝ)) ((Real.log x) ^ (1 / 5 : ℝ)) := by rfl
/-- Membership characterization for `truncBox x`. -/
@[simp, grind =] lemma mem_truncBox_iff (x t : ℝ) :
    t ∈ truncBox x ↔ |t| ≤ (Real.log x) ^ (1 / 5 : ℝ) := by rw [truncBox_def, Set.mem_Icc, abs_le]
private lemma measurableSet_truncBox (x : ℝ) : MeasurableSet (truncBox x) :=
  truncBox_def x ▸ measurableSet_Icc
private lemma tendsto_const_mul_log_rpow_neg (C p : ℝ) (hp : 0 < p) : Tendsto (fun x : ℝ ↦
    C * (Real.log x) ^ (-p)) atTop (𝓝 0) := by simpa only [Function.comp_def, mul_zero] using
  ((tendsto_rpow_neg_atTop hp).comp Real.tendsto_log_atTop).const_mul C
private lemma eventually_log_RParam_pos {A : ℝ} (hA : 0 ≤ A) : ∀ᶠ x : ℝ in Filter.atTop,
    1 ≤ Real.log x ∧ ∀ k ∈ Finset.Icc 1 (KParam x), 0 < Real.log (RParam x A k) := by
  filter_upwards [eventually_log_RParam_ge hA, Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (1 : ℝ))] with x hR hL1
  exact ⟨hL1, fun k hk ↦ lt_of_lt_of_le (mul_pos (by positivity)
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hL1) _)) (hR k hk)⟩
/-! ### 2. Box Asymptotic Approximation for `oneDimEulerProduct` -/
private lemma summable_prime_gt_16_div_sq (w : ℝ) :
    Summable (fun p : PrimeGt w ↦ 16 / (p.1 : ℝ) ^ 2) :=
  (((EulerProduct.summable_prime_gt_one_div_sq w).comp_injective (Subtype.val_injective
    (p := fun p : ℕ ↦ p.Prime ∧ w < (p : ℝ)))).mul_left 16).congr fun p ↦ by
      simp [p.2.1, p.2.2]; ring
private lemma normEulerLocalFactor_one_sub_one_eq {p : ℕ} (hp : p.Prime) {z z' : ℂ}
    (hz : 0 ≤ z.re) (hz' : 0 ≤ z'.re) :
    normEulerLocalFactor 1 0 1 p (fun _ ↦ z) (fun _ ↦ z') - 1 =
      -((p : ℂ) ^ (-(2 + z + z')) * (1 - (p : ℂ) ^ (-z)) * (1 - (p : ℂ) ^ (-z'))) /
        ((1 - (p : ℂ) ^ (-(1 + z))) * (1 - (p : ℂ) ^ (-(1 + z')))) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hden (w : ℂ) (hw : 0 ≤ w.re) : 1 - (p : ℂ) ^ (-(1 + w)) ≠ 0 := fun h0 ↦ by
    have hn := congrArg (‖·‖) (sub_eq_zero.mp h0).symm
    rw [norm_one, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos
      (Nat.cast_pos.mpr hp.pos), Complex.neg_re, Complex.add_re, Complex.one_re] at hn
    linarith [rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt : (1 : ℝ) < p)
      (by linarith : -(1 + w.re) < 0)]
  rw [normEulerLocalFactor_def, eulerLocalFactor_of_not_dvd hp.not_dvd_one, zetaLocalMultiplier_def,
    Fin.sum_univ_one, Fin.prod_univ_one, mul_div_assoc', div_sub_one (mul_ne_zero (hden z hz)
    (hden z' hz'))]; congr 1
  have hpow (u v : ℂ) : (p : ℂ) ^ u * (p : ℂ) ^ v = (p : ℂ) ^ (u + v) :=
    (Complex.cpow_add u v hp0).symm
  let A₁ := (p : ℂ) ^ (-(1 + z)); let A₂ := (p : ℂ) ^ (-(1 + z'))
  let A₃ := (p : ℂ) ^ (-(1 + z + z')); let Q := (p : ℂ) ^ (-(2 + z + z'))
  have ha : A₁ * A₂ = Q := by dsimp [A₁, A₂, Q]; rw [hpow]; congr 1; ring
  have hb : A₁ * A₃ = Q * (p : ℂ) ^ (-z) := by dsimp [A₁, A₃, Q]; rw [hpow, hpow]; congr 1; ring
  have hc : A₂ * A₃ = Q * (p : ℂ) ^ (-z') := by dsimp [A₂, A₃, Q]; rw [hpow, hpow]; congr 1; ring
  have hd : A₃ * A₃ = Q * (p : ℂ) ^ (-z) * (p : ℂ) ^ (-z') := by
    dsimp [A₃, Q]; rw [hpow, hpow, hpow]; congr 1; ring
  calc _ = -(A₁ * A₂) + A₁ * A₃ + A₂ * A₃ - A₃ * A₃ := by ring
    _ = _ := by rw [ha, hb, hc, hd]; ring
private lemma norm_normEulerLocalFactor_one_sub_one_le {p : ℕ} (hp : p.Prime) {z z' : ℂ}
    (hz : 0 ≤ z.re) (hz' : 0 ≤ z'.re) :
    ‖normEulerLocalFactor 1 0 1 p (fun _ ↦ z) (fun _ ↦ z') - 1‖ ≤ 16 / (p : ℝ) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hcpow (w : ℂ) : ‖(p : ℂ) ^ w‖ = (p : ℝ) ^ w.re := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp0]
  have h1m (w : ℂ) (hw : 0 ≤ w.re) : ‖1 - (p : ℂ) ^ (-w)‖ ≤ 2 := (norm_sub_le _ _).trans <| by
    rw [norm_one, hcpow, Complex.neg_re]
    linarith [rpow_le_one_of_one_le_of_nonpos (by linarith : (1 : ℝ) ≤ p) (neg_nonpos.mpr hw)]
  have hden (w : ℂ) (hw : 0 ≤ w.re) : (1 / 2 : ℝ) ≤ ‖1 - (p : ℂ) ^ (-(1 + w))‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-(1 + w)))
    rw [norm_one, hcpow, Complex.neg_re, Complex.add_re, Complex.one_re] at htri
    have hle : (p : ℝ) ^ (-(1 + w.re)) ≤ 1 / 2 := ((rpow_le_rpow_of_exponent_le
      (by linarith : (1 : ℝ) ≤ p) (by linarith)).trans_eq (rpow_neg_one (p : ℝ))).trans
      (by rw [one_div]; exact inv_anti₀ (by norm_num) hp2); linarith
  have hp2_bd : ‖(p : ℂ) ^ (-(2 + z + z'))‖ ≤ ((p : ℝ) ^ 2)⁻¹ := by
    rw [hcpow, Complex.neg_re, Complex.add_re, Complex.add_re, Complex.re_ofNat]
    refine (rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ p)
      (by linarith : -(2 + z.re + z'.re) ≤ (-2 : ℝ))).trans_eq ?_
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hp0.le, Real.rpow_natCast]
  rw [normEulerLocalFactor_one_sub_one_eq hp hz hz', norm_div, norm_neg, norm_mul, norm_mul,
    norm_mul]; exact (div_le_div₀ (by positivity) (mul_le_mul (mul_le_mul hp2_bd (h1m z hz)
    (by positivity) (by positivity)) (h1m z' hz') (by positivity) (by positivity))
    (by norm_num : (0 : ℝ) < 1 / 4) (by nlinarith [hden z hz, hden z' hz'])).trans_eq (by ring)
private lemma oneDimEulerProduct_factorization {x A : ℝ} {k : ℕ}
    (hw0 : 0 ≤ wParam x) (hlog : 0 < Real.log (RParam x A k)) (t t' : ℝ) :
    oneDimEulerProduct x A k t t' = ((modulusW x : ℂ) / (Nat.totient (modulusW x) : ℂ)) *
        localZetaRatio x A k t t' * tinyPrimeFactor x A k t t' *
        ∏' p : PrimeGt (wParam x), normEulerLocalFactor 1 0 1 p.1
          (fun _ ↦ complexShift x A k t) (fun _ ↦ complexShift x A k t') := by
  let w : Fin 1 → ℂ := fun _ ↦ complexShift x A k t
  let w' : Fin 1 → ℂ := fun _ ↦ complexShift x A k t'
  have hz := complexShift_re_pos hlog t; have hz' := complexShift_re_pos hlog t'
  have hnorm_mult : Multipliable (fun p : PrimeGt (wParam x) ↦
      normEulerLocalFactor 1 0 1 p.1 w w') := by
    rw [show (fun p : PrimeGt (wParam x) ↦ normEulerLocalFactor 1 0 1 p.1 w w') =
        fun p ↦ 1 + (normEulerLocalFactor 1 0 1 p.1 w w' - 1) by ext; ring]
    exact multipliable_one_add_of_summable ((summable_prime_gt_16_div_sq (wParam x)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun p ↦ norm_normEulerLocalFactor_one_sub_one_le p.2.1 hz.le hz'.le)
  have hlhs : oneDimEulerProduct x A k t t' = ∏' p : PrimeGt (wParam x),
      eulerLocalFactor 1 0 1 p.1 w w' := oneDimEulerProduct_def x A k t t' ▸ tprod_congr
    fun p ↦ by rw [eulerLocalFactor_of_not_dvd p.2.1.not_dvd_one, Fin.sum_univ_one]; rfl
  have htiny_eq : ∏ p ∈ (Finset.Icc 1 ⌊wParam x⌋₊).filter Nat.Prime, zetaLocalMultiplier p w w' =
      ((modulusW x : ℂ) / (Nat.totient (modulusW x) : ℂ)) * tinyPrimeFactor x A k t t' := by
    rw [show ((modulusW x : ℂ) / (Nat.totient (modulusW x) : ℂ)) =
        ∏ p ∈ (Finset.Icc 1 ⌊wParam x⌋₊).filter Nat.Prime, (1 - (p : ℂ)⁻¹)⁻¹ by
      have hr := congrArg Complex.ofReal (nat_totient_modulusW_ratio x)
      rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast,
        Complex.ofReal_prod] at hr; exact hr.trans (Finset.prod_congr rfl fun p _ ↦ by simp),
      tinyPrimeFactor_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have h1mp_ne : (1 : ℂ) - (p : ℂ)⁻¹ ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re (inv_eq_one.mp (sub_eq_zero.mp h0).symm)
      norm_cast at hre; exact (Finset.mem_filter.mp hp).2.ne_one hre
    rw [zetaLocalMultiplier_def, Fin.prod_univ_one]; dsimp [w, w']
    rw [← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ h1mp_ne, one_mul]
  rw [hlhs, tprod_eulerLocalFactor_eq_zeta_mul_normEulerLocalFactor hw0 (fun _ ↦ ⟨hz, hz'⟩)
    hnorm_mult, Fin.prod_univ_one, ← localZetaRatio_def, htiny_eq]; ring
private lemma norm_tail_prod_sub_one_le {x A : ℝ} {k : ℕ} (hlog : 0 < Real.log (RParam x A k))
    (t t' : ℝ) (hu_half : ∑' p : PrimeGt (wParam x), 16 / (p.1 : ℝ) ^ 2 ≤ 1 / 2) :
    ‖(∏' p : PrimeGt (wParam x), normEulerLocalFactor 1 0 1 p.1
      (fun _ ↦ complexShift x A k t) (fun _ ↦ complexShift x A k t')) - 1‖ ≤
      2 * ∑' p : PrimeGt (wParam x), 16 / (p.1 : ℝ) ^ 2 := by
  have hz := complexShift_re_pos hlog t; have hz' := complexShift_re_pos hlog t'
  let g : PrimeGt (wParam x) → ℂ := fun p ↦ normEulerLocalFactor 1 0 1 p.1
    (fun _ ↦ complexShift x A k t) (fun _ ↦ complexShift x A k t') - 1
  have hg_sum : Summable (fun p ↦ ‖g p‖) := (summable_prime_gt_16_div_sq (wParam x)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun p ↦ norm_normEulerLocalFactor_one_sub_one_le p.2.1 hz.le hz'.le
  have htend : Tendsto (fun s : Finset (PrimeGt (wParam x)) ↦ ‖(∏ p ∈ s, (1 + g p)) - 1‖)
      atTop (𝓝 ‖(∏' p, (1 + g p)) - 1‖) :=
    (continuous_norm.comp (continuous_id.sub continuous_const)).continuousAt.tendsto.comp
      (multipliable_one_add_of_summable hg_sum).hasProd
  set u := ∑' p : PrimeGt (wParam x), 16 / (p.1 : ℝ) ^ 2
  have hle_exp : ‖(∏' p, (1 + g p)) - 1‖ ≤ Real.exp u - 1 := le_of_tendsto htend
    (Eventually.of_forall fun s ↦ by
      have := Finset.norm_prod_one_add_sub_one_le s g
      have h2 : ∑ p ∈ s, ‖g p‖ ≤ u := (hg_sum.sum_le_tsum s fun _ _ ↦ norm_nonneg _).trans
        (hg_sum.tsum_le_tsum (fun p ↦ norm_normEulerLocalFactor_one_sub_one_le p.2.1 hz.le hz'.le)
          (summable_prime_gt_16_div_sq (wParam x)))
      linarith [Real.exp_le_exp.mpr h2])
  have h2u : Real.exp u - 1 ≤ 2 * u := by
    have hu_nn : 0 ≤ u := tsum_nonneg fun _ ↦ by positivity
    have hle : Real.exp u ≤ (1 - u)⁻¹ := by
      rw [← inv_inv (Real.exp u), ← Real.exp_neg]; exact inv_anti₀ (by linarith)
        (by linarith [Real.add_one_le_exp (-u)])
    rw [sub_le_iff_le_add]; exact hle.trans (by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith)
  rw [show (fun p : PrimeGt (wParam x) ↦ normEulerLocalFactor 1 0 1 p.1
    (fun _ ↦ complexShift x A k t) (fun _ ↦ complexShift x A k t')) = fun p ↦ 1 + g p by
    ext; ring]; exact hle_exp.trans h2u
private noncomputable def sieveRatio (t t' : ℝ) : ℂ := ((1 : ℂ) + Complex.I * (t : ℂ)) *
  ((1 : ℂ) + Complex.I * (t' : ℂ)) / ((2 : ℂ) + Complex.I * ((t : ℂ) + (t' : ℂ)))
private noncomputable def sieveScale (x A : ℝ) (k : ℕ) : ℝ :=
  (modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A k))
/-- Uniform box approximation of `oneDimEulerProduct x A k` with `C_G` independent of `A`. -/
theorem eventually_oneDimEulerProduct_box_approx :
    ∃ C_G > 0, ∀ {A : ℝ}, 0 ≤ A → ∀ᶠ x : ℝ in Filter.atTop,
      ∀ k ∈ Finset.Icc 1 (KParam x), ∀ t ∈ truncBox x, ∀ t' ∈ truncBox x,
        ‖oneDimEulerProduct x A k t t' -
          (((modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A k)) : ℝ) :
              ℂ) *
            (((1 : ℂ) + Complex.I * (t : ℂ)) * ((1 : ℂ) + Complex.I * (t' : ℂ)) /
              ((2 : ℂ) + Complex.I * ((t : ℂ) + (t' : ℂ))))‖ ≤
          C_G * (Real.log x) ^ (-(7 / 10 : ℝ)) *
            (((modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A k))) *
              ‖((1 : ℂ) + Complex.I * (t : ℂ)) * ((1 : ℂ) + Complex.I * (t' : ℂ)) /
                ((2 : ℂ) + Complex.I * ((t : ℂ) + (t' : ℂ)))‖) := by
  refine ⟨3, by norm_num, fun {A} hA ↦ ?_⟩; let K_w : ℝ := 16 * (80 * Real.log 4 / 3)
  filter_upwards [eventually_totientRatio_zeta_tinyPrime_box_approx hA,
    eventually_log_RParam_pos hA, eventually_two_le_wParam,
    (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3 / 20)
      Real.tendsto_log_atTop).eventually (eventually_gt_atTop (Real.exp 1)),
    (tendsto_const_mul_log_rpow_neg K_w (3 / 10) (by norm_num)).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
    x hbox ⟨hL1, hRpos⟩ hw2 hwe hKw k hk t ht t' ht'
  rw [mem_truncBox_iff] at ht ht'; have hL0 := zero_lt_one.trans_le hL1
  let ratio := sieveRatio t t'; let M_k := sieveScale x A k; let δ := (Real.log x) ^ (-(7 / 10 : ℝ))
  let P₀ : ℂ := ((modulusW x : ℂ) / (Nat.totient (modulusW x) : ℂ)) *
    localZetaRatio x A k t t' * tinyPrimeFactor x A k t t'
  let E_tail : ℂ := ∏' p : PrimeGt (wParam x), normEulerLocalFactor 1 0 1 p.1
    (fun _ ↦ complexShift x A k t) (fun _ ↦ complexShift x A k t')
  have hP₀_err : ‖P₀ - (M_k : ℂ) * ratio‖ ≤ δ * (M_k * ‖ratio‖) := hbox k hk t t' ht ht'
  have hM_k_nn : 0 ≤ M_k := by have := hRpos k hk; dsimp [M_k, sieveScale]; positivity
  have h710_le1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  have hP₀_le : ‖P₀‖ ≤ 2 * (M_k * ‖ratio‖) := by
    have hMr : ‖(M_k : ℂ) * ratio‖ = M_k * ‖ratio‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM_k_nn]
    exact ((norm_le_norm_sub_add P₀ ((M_k : ℂ) * ratio)).trans (add_le_add hP₀_err hMr.le)).trans
      ((add_le_add (mul_le_mul_of_nonneg_right h710_le1 (mul_nonneg hM_k_nn (norm_nonneg ratio)))
        le_rfl).trans_eq (by ring))
  have htsum_16 : ∑' p : PrimeGt (wParam x), 16 / (p.1 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) * δ := by
    have heq : (∑' p : PrimeGt (wParam x), 1 / (p.1 : ℝ) ^ 2) =
        ∑' p : {p : ℕ | p.Prime ∧ wParam x < (p : ℝ)}, 1 / (p.1 : ℝ) ^ 2 :=
      (Equiv.subtypeEquiv (Equiv.refl ℕ) (fun _ ↦ Iff.of_eq Set.mem_ofPred_eq.symm)).tsum_eq
        (fun p : {p : ℕ | p.Prime ∧ wParam x < (p : ℝ)} ↦ (1 : ℝ) / (p.1 : ℝ) ^ 2)
    rw [show (fun p : PrimeGt (wParam x) ↦ 16 / (p.1 : ℝ) ^ 2) =
        fun p ↦ 16 * (1 / (p.1 : ℝ) ^ 2) by ext p; ring, tsum_mul_left, heq,
      tsum_subtype {p : ℕ | p.Prime ∧ wParam x < (p : ℝ)} (fun p : ℕ ↦ 1 / (p : ℝ) ^ 2)]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    have hbd := (EulerProduct.tsum_prime_gt_one_div_sq_le hwe).trans (div_le_div_of_nonneg_left
      (by positivity) (by linarith) (le_mul_of_one_le_right (by linarith)
        ((Real.le_log_iff_exp_le (by linarith)).mpr hwe.le)))
    rw [← wParam_def] at hbd
    have hr : (Real.log x)⁻¹ = (Real.log x) ^ (-(3 / 10 : ℝ)) * δ := by
      dsimp [δ]; rw [← Real.rpow_neg_one, ← Real.rpow_add hL0]; congr 1; norm_num
    have hKw_eq : 16 * (4 * Real.log 4 / wParam x) =
        (K_w * (Real.log x) ^ (-(3 / 10 : ℝ))) * δ := by
      rw [wParam_def, div_eq_mul_inv, mul_inv, mul_comm (3 / 20 : ℝ)⁻¹ _, ← mul_assoc, hr]
      dsimp [K_w]; ring
    exact (mul_le_mul_of_nonneg_left hbd (by norm_num : (0 : ℝ) ≤ 16)).trans (hKw_eq ▸
      mul_le_mul_of_nonneg_right hKw.le (show (0 : ℝ) ≤ δ by positivity))
  have hE_tail : ‖E_tail - 1‖ ≤ δ :=
    (norm_tail_prod_sub_one_le (hRpos k hk) t t' (by linarith)).trans (by linarith)
  rw [oneDimEulerProduct_factorization (by linarith) (hRpos k hk) t t']
  change ‖P₀ * E_tail - (M_k : ℂ) * ratio‖ ≤ 3 * δ * (M_k * ‖ratio‖)
  rw [show P₀ * E_tail - (M_k : ℂ) * ratio = P₀ * (E_tail - 1) + (P₀ - (M_k : ℂ) * ratio) by ring]
  exact ((norm_add_le _ _).trans (add_le_add ((norm_mul _ _).trans_le (mul_le_mul hP₀_le hE_tail
    (norm_nonneg _) (by positivity))) hP₀_err)).trans_eq (by ring)
/-! ### 3. One-Dimensional Sieve Integrals `N_k` and `L^1` Comparison -/
/-- Truncated 2D integral `N_k` over `truncBox x × truncBox x`. -/
noncomputable def oneDimSieveIntegral (x A : ℝ) (k : ℕ) : ℝ :=
  (∫ t in truncBox x, ∫ t' in truncBox x, oneDimEulerProduct x A k t t' *
    (gevreyAutoconvFourier t : ℂ) * (gevreyAutoconvFourier t' : ℂ)).re
/-- Defining equation for `oneDimSieveIntegral`. -/
lemma oneDimSieveIntegral_def (x A : ℝ) (k : ℕ) : oneDimSieveIntegral x A k =
    (∫ t in truncBox x, ∫ t' in truncBox x, oneDimEulerProduct x A k t t' *
      (gevreyAutoconvFourier t : ℂ) * (gevreyAutoconvFourier t' : ℂ)).re := by rfl
private lemma setIntegral_truncBox_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℝ) (f : ℝ → E) : ∫ t in truncBox x, f (-t) = ∫ t in truncBox x, f t := by
  rw [← integral_indicator (measurableSet_truncBox x), ← integral_indicator
    (measurableSet_truncBox x), show (fun t : ℝ ↦ (truncBox x).indicator (fun s ↦ f (-s)) t) =
      fun t ↦ (truncBox x).indicator f (-t) by ext t; dsimp [Set.indicator]; simp]
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (Homeomorph.neg ℝ).measurableEmbedding _
/-- Reality: the complex integral defining `N_k` equals `(oneDimSieveIntegral x A k : ℂ)`. -/
theorem oneDimSieveIntegral_eq_complex (x A : ℝ) (k : ℕ) :
    (∫ t in truncBox x, ∫ t' in truncBox x, oneDimEulerProduct x A k t t' *
      (gevreyAutoconvFourier t : ℂ) * (gevreyAutoconvFourier t' : ℂ)) =
      (oneDimSieveIntegral x A k : ℂ) := by
  let F : ℝ → ℝ → ℂ := fun t t' ↦
    oneDimEulerProduct x A k t t' * (gevreyAutoconvFourier t : ℂ) * (gevreyAutoconvFourier t' : ℂ)
  have hF_conj : (fun t : ℝ ↦ starRingEnd ℂ (∫ t' in truncBox x, F t t')) =
      fun t ↦ ∫ t' in truncBox x, F (-t) t' := by
    ext t; rw [← integral_conj]
    refine (integral_congr_ae (Eventually.of_forall fun t' ↦ ?_)).trans
      (setIntegral_truncBox_neg x (F (-t)))
    dsimp [F]; simp only [map_mul, oneDimEulerProduct_conj, Complex.conj_ofReal,
      gevreyAutoconvFourier_neg]
  have hconj : starRingEnd ℂ (∫ t in truncBox x, ∫ t' in truncBox x, F t t') =
      ∫ t in truncBox x, ∫ t' in truncBox x, F t t' := by
    rw [← integral_conj, hF_conj]
    exact setIntegral_truncBox_neg x (fun t ↦ ∫ t' in truncBox x, F t t')
  exact (Complex.conj_eq_iff_re.mp hconj).symm
private lemma continuous_sieveRatio : Continuous (fun q : ℝ × ℝ ↦ sieveRatio q.1 q.2) :=
  (((by fun_prop : Continuous fun p : ℝ × ℝ ↦ (1 : ℂ) + Complex.I * p.1).mul
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (1 : ℂ) + Complex.I * p.2)).div
    (by fun_prop) fun p h ↦ by have := congrArg Complex.re h; simp at this)
private lemma norm_gevreySieveKernel_eq (t t' : ℝ) : ‖gevreySieveKernel t t'‖ =
    ‖sieveRatio t t'‖ * gevreyAutoconvFourier t * gevreyAutoconvFourier t' := by
  rw [gevreySieveKernel_def, sieveRatio, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (gevreyAutoconvFourier_nonneg t),
    abs_of_nonneg (gevreyAutoconvFourier_nonneg t')]
private lemma integrable_gevreySieveKernel :
    Integrable (fun q : ℝ × ℝ ↦ gevreySieveKernel q.1 q.2) :=
  integrable_norm_gevreySieveKernel.mono' (by simp_rw [gevreySieveKernel_def]; exact
    ((continuous_sieveRatio.mul (Complex.continuous_ofReal.comp
      (continuous_gevreyAutoconvFourier.comp continuous_fst))).mul (Complex.continuous_ofReal.comp
      (continuous_gevreyAutoconvFourier.comp continuous_snd))).aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ le_rfl)
private lemma integrableOn_truncBox_prod_of_continuous {E : Type*} [NormedAddCommGroup E]
    {x : ℝ} {f : ℝ × ℝ → E} (hf : Continuous f) :
    IntegrableOn f (truncBox x ×ˢ truncBox x) :=
  truncBox_def x ▸ hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
private lemma norm_gevreySieveKernel_le_prod (t t' : ℝ) : ‖gevreySieveKernel t t'‖ ≤
    ((1 + |t|) * gevreyAutoconvFourier t) * ((1 + |t'|) * gevreyAutoconvFourier t') := by
  have hden : (2 : ℝ) ≤ ‖(2 : ℂ) + Complex.I * ((t : ℂ) + (t' : ℂ))‖ := (by simp :
    (2 : ℝ) = |((2 : ℂ) + Complex.I * ((t : ℂ) + (t' : ℂ))).re|).trans_le (Complex.abs_re_le_norm _)
  have hnb (u : ℝ) : ‖(1 : ℂ) + Complex.I * (u : ℂ)‖ ≤ 1 + |u| := (norm_add_le _ _).trans_eq <|
    by rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, norm_eq_abs]
  have hdiv : ‖sieveRatio t t'‖ ≤ (1 + |t|) * (1 + |t'|) := by
    rw [sieveRatio, norm_div, norm_mul]; exact (div_le_self (by positivity) (by linarith)).trans
      (mul_le_mul (hnb t) (hnb t') (norm_nonneg _) (by positivity))
  rw [norm_gevreySieveKernel_eq]; exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    hdiv (gevreyAutoconvFourier_nonneg t)) (gevreyAutoconvFourier_nonneg t')).trans_eq (by ring)
private lemma exists_gevrey_tail_inv_rpow_four : ∃ C_t > 0, ∀ B : ℝ, 1 ≤ B →
      ∫ t in {u : ℝ | B < |u|}, (1 + |t|) * gevreyAutoconvFourier t ≤ C_t * B ^ (-4 : ℝ) := by
  obtain ⟨C, hC, c, hc0, _, hdecay⟩ := exists_gevreyAutoconvFourier_decay
  let A₀ : ℝ := 4 * C * (Nat.factorial 14 : ℝ) / c ^ 14
  have hJ : 0 ≤ ∫ t : ℝ, (1 + t ^ 2)⁻¹ := integral_nonneg fun _ ↦ by positivity
  refine ⟨A₀ * (∫ t : ℝ, (1 + t ^ 2)⁻¹) + 1, by positivity, fun B hB ↦ ?_⟩
  have hpt (t : ℝ) (ht : t ∈ {u : ℝ | B < |u|}) :
      (1 + |t|) * gevreyAutoconvFourier t ≤ (A₀ * B ^ (-4 : ℝ)) * (1 + t ^ 2)⁻¹ := by
    have ht1 : 1 < |t| := hB.trans_lt ht; have ht0 : 0 < |t| := zero_lt_one.trans ht1
    have hser := Real.pow_div_factorial_le_exp (c * Real.sqrt |t|) (by positivity) 14
    rw [mul_pow, show (Real.sqrt |t|) ^ 14 = |t| ^ 7 by rw [show (14 : ℕ) = 2 * 7 by rfl,
      pow_mul, Real.sq_sqrt (abs_nonneg t)], div_le_iff₀ (by positivity)] at hser
    have hexp : Real.exp (-c * Real.sqrt |t|) ≤ (Nat.factorial 14 : ℝ) / (c ^ 14 * |t| ^ 7) := by
      rw [show -c * Real.sqrt |t| = -(c * Real.sqrt |t|) by ring, Real.exp_neg, ← one_div,
        div_le_div_iff₀ (Real.exp_pos _) (by positivity)]; linarith
    have hf : (1 + |t|) * gevreyAutoconvFourier t * (1 + t ^ 2) ≤
        C * (Nat.factorial 14 : ℝ) * ((1 + |t|) * (1 + t ^ 2)) / (c ^ 14 * |t| ^ 7) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((abs_of_nonneg
        (gevreyAutoconvFourier_nonneg t) ▸ hdecay t).trans (mul_le_mul_of_nonneg_left hexp
        hC.le)) (by positivity : 0 ≤ 1 + |t|)) (by positivity)).trans_eq (by ring)
    have h1t : (1 + |t|) * (1 + t ^ 2) ≤ 4 * |t| ^ 3 := by rw [← sq_abs t]; nlinarith
    rw [le_mul_inv_iff₀ (by positivity : (0 : ℝ) < 1 + t ^ 2), show (-4 : ℝ) = -((4 : ℕ) : ℝ) by
      norm_num, Real.rpow_neg (by linarith), Real.rpow_natCast]
    calc _ ≤ C * (Nat.factorial 14 : ℝ) * (4 * |t| ^ 3) / (c ^ 14 * |t| ^ 7) := hf.trans (by gcongr)
      _ = A₀ * (|t| ^ 4)⁻¹ := by
          dsimp [A₀]; field_simp [pow_ne_zero 14 hc0.ne', pow_ne_zero 7 ht0.ne']
      _ ≤ A₀ * (B ^ 4)⁻¹ := mul_le_mul_of_nonneg_left
          (inv_anti₀ (by positivity) (by gcongr; exact ht.le)) (by positivity)
  have hle := ((setIntegral_mono_on integrable_one_add_abs_mul_gevreyAutoconvFourier.integrableOn
    (integrable_inv_one_add_sq.const_mul _).integrableOn (measurableSet_lt measurable_const
    continuous_abs.measurable) hpt).trans_eq (integral_const_mul _ _)).trans
    (mul_le_mul_of_nonneg_left (setIntegral_le_integral integrable_inv_one_add_sq
    (Eventually.of_forall fun _ ↦ by positivity)) (by positivity))
  nlinarith [Real.rpow_nonneg (by linarith : 0 ≤ B) (-4 : ℝ)]
private lemma setIntegral_compl_truncBox_le {x C_t : ℝ}
    (htail : ∫ t in {u : ℝ | (Real.log x) ^ (1 / 5 : ℝ) < |u|},
      (1 + |t|) * gevreyAutoconvFourier t ≤ C_t * (Real.log x) ^ (-(4 / 5 : ℝ))) :
    ‖∫ q in (truncBox x ×ˢ truncBox x)ᶜ, gevreySieveKernel q.1 q.2‖ ≤
      2 * (∫ t : ℝ, (1 + |t|) * gevreyAutoconvFourier t) * C_t * (Real.log x) ^ (-(4 / 5 : ℝ)) := by
  let Q := truncBox x ×ˢ truncBox x; let T := {u : ℝ | (Real.log x) ^ (1 / 5 : ℝ) < |u|}
  let f : ℝ → ℝ := fun t ↦ (1 + |t|) * gevreyAutoconvFourier t
  have hf_int := integrable_one_add_abs_mul_gevreyAutoconvFourier
  have hf_nn (t : ℝ) : 0 ≤ f t := mul_nonneg (by positivity) (gevreyAutoconvFourier_nonneg t)
  have hQ_meas : MeasurableSet Q := (measurableSet_truncBox x).prod (measurableSet_truncBox x)
  have hT_meas : MeasurableSet T := measurableSet_lt measurable_const continuous_abs.measurable
  have hpt (p : ℝ × ℝ) : Qᶜ.indicator (fun q : ℝ × ℝ ↦ f q.1 * f q.2) p ≤
      T.indicator f p.1 * f p.2 + f p.1 * T.indicator f p.2 := by
    have hT_nn (u : ℝ) : 0 ≤ T.indicator f u := Set.indicator_nonneg (fun w _ ↦ hf_nn w) u
    by_cases hp : p ∈ Qᶜ
    · rw [Set.indicator_of_mem hp]; rcases not_and_or.mp (fun h ↦ hp
        ⟨(mem_truncBox_iff x p.1).mpr h.1, (mem_truncBox_iff x p.2).mpr h.2⟩) with h1 | h2 <;>
        [rw [Set.indicator_of_mem (a := p.1) (lt_of_not_ge h1) f];
         rw [Set.indicator_of_mem (a := p.2) (lt_of_not_ge h2) f]] <;>
        linarith [mul_nonneg (hf_nn p.1) (hT_nn p.2), mul_nonneg (hT_nn p.1) (hf_nn p.2)]
    · rw [Set.indicator_of_notMem hp]; exact add_nonneg (mul_nonneg (hT_nn p.1) (hf_nn p.2))
        (mul_nonneg (hf_nn p.1) (hT_nn p.2))
  have hcompl_le : ∫ p in Qᶜ, f p.1 * f p.2 ≤ 2 * (∫ t : ℝ, f t) * (∫ t in T, f t) := by
    have hR1 := (hf_int.indicator hT_meas).mul_prod hf_int
    have hR2 := hf_int.mul_prod (hf_int.indicator hT_meas); rw [← integral_indicator hQ_meas.compl]
    calc _ ≤ ∫ p : ℝ × ℝ, T.indicator f p.1 * f p.2 + f p.1 * T.indicator f p.2 :=
          integral_mono ((hf_int.mul_prod hf_int).indicator hQ_meas.compl) (hR1.add hR2) hpt
      _ = (∫ p : ℝ × ℝ, T.indicator f p.1 * f p.2) + (∫ p : ℝ × ℝ, f p.1 * T.indicator f p.2) :=
          integral_add hR1 hR2
      _ = 2 * (∫ t : ℝ, f t) * (∫ t in T, f t) := by rw [Measure.volume_eq_prod,
          integral_prod_mul (f := T.indicator f) (g := f),
          integral_prod_mul (f := f) (g := T.indicator f), integral_indicator hT_meas]; ring
  exact (((norm_integral_le_integral_norm _).trans (setIntegral_mono_on
    integrable_gevreySieveKernel.norm.integrableOn (hf_int.mul_prod hf_int).integrableOn
    hQ_meas.compl fun q _ ↦ norm_gevreySieveKernel_le_prod q.1 q.2)).trans hcompl_le).trans
    ((mul_le_mul_of_nonneg_left htail (mul_nonneg zero_le_two (integral_nonneg hf_nn))).trans_eq
      (by ring))
/-- Asymptotic formula and positivity for `oneDimSieveIntegral x A k` (`C_N` indep. of `A`). -/
theorem eventually_oneDimSieveIntegral_approx :
    ∃ C_N > 0, ∀ {A : ℝ}, 0 ≤ A → ∀ᶠ x : ℝ in Filter.atTop,
      ∀ k ∈ Finset.Icc 1 (KParam x),
        |oneDimSieveIntegral x A k -
          gevreySieveConst * ((modulusW x : ℝ) /
            ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A k)))| ≤
          C_N * (Real.log x) ^ (-(7 / 10 : ℝ)) *
            ((modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A k))) ∧
        0 < oneDimSieveIntegral x A k := by
  obtain ⟨C_G, _, hbox⟩ := eventually_oneDimEulerProduct_box_approx
  obtain ⟨C_t, _, htail⟩ := exists_gevrey_tail_inv_rpow_four
  let I_K := ∫ p : ℝ × ℝ, ‖gevreySieveKernel p.1 p.2‖
  let I₁ := ∫ t : ℝ, (1 + |t|) * gevreyAutoconvFourier t; let C_N := C_G * I_K + 1
  refine ⟨C_N, by have : 0 ≤ I_K := integral_nonneg fun _ ↦ norm_nonneg _; dsimp [C_N]; positivity,
    fun {A} hA ↦ ?_⟩
  filter_upwards [hbox hA, eventually_log_RParam_pos hA, (tendsto_const_mul_log_rpow_neg
    (2 * I₁ * C_t) (1 / 10) (by norm_num)).eventually (Iio_mem_nhds zero_lt_one),
    (tendsto_const_mul_log_rpow_neg C_N (7 / 10) (by norm_num)).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
    x hbox_x ⟨hL1, hRpos⟩ htail_small hCN_half k hk
  have hL0 := zero_lt_one.trans_le hL1; let M := sieveScale x A k
  let δ := (Real.log x) ^ (-(7 / 10 : ℝ)); let Q := truncBox x ×ˢ truncBox x
  have hM_pos : 0 < M := by
    have h0 := modulusW_pos x; have h1 := hRpos k hk; have h2 := Nat.totient_pos.mpr h0
    dsimp [M]; rw [sieveScale]; positivity
  have hQ_meas : MeasurableSet Q := (measurableSet_truncBox x).prod (measurableSet_truncBox x)
  let F : ℝ × ℝ → ℂ := fun q ↦ oneDimEulerProduct x A k q.1 q.2 *
    (gevreyAutoconvFourier q.1 : ℂ) * (gevreyAutoconvFourier q.2 : ℂ)
  let K_fn : ℝ × ℝ → ℂ := fun q ↦ gevreySieveKernel q.1 q.2
  have hK_int : Integrable K_fn := integrable_gevreySieveKernel
  have hF_int : IntegrableOn F Q := integrableOn_truncBox_prod_of_continuous
    (((continuous_oneDimEulerProduct (hRpos k hk)).mul (Complex.continuous_ofReal.comp
      (continuous_gevreyAutoconvFourier.comp continuous_fst))).mul (Complex.continuous_ofReal.comp
      (continuous_gevreyAutoconvFourier.comp continuous_snd)))
  have hdiff_eq : (oneDimSieveIntegral x A k : ℂ) - (gevreySieveConst * M : ℂ) =
      (∫ q in Q, F q - (M : ℂ) * K_fn q) - (M : ℂ) * (∫ q in Qᶜ, K_fn q) := by
    have h1 := setIntegral_prod F hF_int; have h3 := integral_prod K_fn hK_int
    rw [← Measure.volume_eq_prod] at h1 h3; rw [← oneDimSieveIntegral_eq_complex, ← h1,
      ← integral_gevreySieveKernel_eq, ← h3, ← integral_add_compl hQ_meas hK_int, add_mul,
      mul_comm (∫ q in Q, K_fn q) _, ← integral_const_mul _ K_fn, sub_add_eq_sub_sub,
      ← integral_sub hF_int (hK_int.integrableOn.const_mul _), mul_comm (∫ q in Qᶜ, K_fn q) _]
  have hbox_err : ‖∫ q in Q, F q - (M : ℂ) * K_fn q‖ ≤ C_G * I_K * δ * M := by
    have hKnorm : Integrable (fun q : ℝ × ℝ ↦ ‖K_fn q‖) := integrable_norm_gevreySieveKernel
    have hpt : ∀ q ∈ Q, ‖F q - (M : ℂ) * K_fn q‖ ≤ (C_G * δ * M) * ‖K_fn q‖ := fun q hq ↦ by
      have hge := mul_nonneg (gevreyAutoconvFourier_nonneg q.1) (gevreyAutoconvFourier_nonneg q.2)
      have hq_bd : ‖oneDimEulerProduct x A k q.1 q.2 - (M : ℂ) * sieveRatio q.1 q.2‖ ≤
          C_G * δ * (M * ‖sieveRatio q.1 q.2‖) := hbox_x k hk q.1 hq.1 q.2 hq.2
      have hsub : F q - (M : ℂ) * K_fn q = (oneDimEulerProduct x A k q.1 q.2 -
          (M : ℂ) * sieveRatio q.1 q.2) *
          ((gevreyAutoconvFourier q.1 * gevreyAutoconvFourier q.2 : ℝ) : ℂ) := by
        dsimp [F, K_fn, sieveRatio]; rw [gevreySieveKernel_def]; push_cast; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hge]
      exact (mul_le_mul_of_nonneg_right hq_bd hge).trans_eq <| by
        dsimp [K_fn]; rw [norm_gevreySieveKernel_eq]; ring
    exact (((norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
      (hF_int.sub (hK_int.integrableOn.const_mul _)).norm (hKnorm.const_mul _).integrableOn
      hQ_meas hpt).trans_eq (integral_const_mul _ _))).trans (mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hKnorm (Eventually.of_forall fun _ ↦ norm_nonneg _))
      (by positivity))).trans_eq (by dsimp [I_K, K_fn]; ring)
  have htail_err : ‖(M : ℂ) * ∫ q in Qᶜ, K_fn q‖ ≤ δ * M := by
    have h1d := htail ((Real.log x) ^ (1 / 5 : ℝ)) (Real.one_le_rpow hL1 (by norm_num))
    rw [← Real.rpow_mul hL0.le, show (1 / 5 : ℝ) * (-4 : ℝ) = -(4 / 5 : ℝ) by norm_num] at h1d
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_pos, mul_comm]
    refine mul_le_mul_of_nonneg_right ((setIntegral_compl_truncBox_le h1d).trans ?_) hM_pos.le
    rw [show (Real.log x) ^ (-(4 / 5 : ℝ)) = (Real.log x) ^ (-(1 / 10 : ℝ)) * δ by
      dsimp [δ]; rw [← Real.rpow_add hL0]; congr 1; norm_num, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right htail_small.le (by positivity)).trans_eq (one_mul _)
  have htot : |oneDimSieveIntegral x A k - gevreySieveConst * M| ≤ C_N * δ * M := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_mul, hdiff_eq]
    have := norm_sub_le (∫ q in Q, F q - (M : ℂ) * K_fn q) ((M : ℂ) * ∫ q in Qᶜ, K_fn q)
    dsimp [C_N]; linarith
  refine ⟨htot, ?_⟩; have h1 := (abs_le.mp htot).1
  have h2 := mul_le_mul_of_nonneg_right hCN_half.le hM_pos.le
  have h3 := le_mul_of_one_le_left hM_pos.le one_le_gevreySieveConst; linarith
private lemma integral_truncBox_oneDimEulerProduct_le {x A : ℝ} {k : ℕ} {θ : ℝ}
    (hlog : 0 < Real.log (RParam x A k)) (hMk : 0 ≤ sieveScale x A k)
    (hbox : ∀ t ∈ truncBox x, ∀ t' ∈ truncBox x,
      ‖oneDimEulerProduct x A k t t' - (sieveScale x A k : ℂ) * sieveRatio t t'‖ ≤
        θ * (sieveScale x A k * ‖sieveRatio t t'‖))
    {P : ℝ × ℝ → ℝ} (hP_cont : Continuous P) (hP_nn : ∀ q, 0 ≤ P q) :
    ∫ t in truncBox x, ∫ t' in truncBox x, ‖oneDimEulerProduct x A k t t'‖ * P (t, t') *
      gevreyAutoconvFourier t * gevreyAutoconvFourier t' ≤ (1 + θ) * sieveScale x A k *
      ∫ t in truncBox x, ∫ t' in truncBox x,
        ‖sieveRatio t t'‖ * gevreyAutoconvFourier t * gevreyAutoconvFourier t' * P (t, t') := by
  let M := sieveScale x A k
  have hL_int : IntegrableOn (fun q : ℝ × ℝ ↦ ‖oneDimEulerProduct x A k q.1 q.2‖ * P q *
      gevreyAutoconvFourier q.1 * gevreyAutoconvFourier q.2) (truncBox x ×ˢ truncBox x) :=
    integrableOn_truncBox_prod_of_continuous ((((continuous_oneDimEulerProduct hlog).norm.mul
      hP_cont).mul (continuous_gevreyAutoconvFourier.comp continuous_fst)).mul
      (continuous_gevreyAutoconvFourier.comp continuous_snd))
  have hR_int : IntegrableOn (fun q : ℝ × ℝ ↦ ‖sieveRatio q.1 q.2‖ *
      gevreyAutoconvFourier q.1 * gevreyAutoconvFourier q.2 * P q) (truncBox x ×ˢ truncBox x) :=
    integrableOn_truncBox_prod_of_continuous (((continuous_sieveRatio.norm.mul
      (continuous_gevreyAutoconvFourier.comp continuous_fst)).mul
      (continuous_gevreyAutoconvFourier.comp continuous_snd)).mul hP_cont)
  have h1 := setIntegral_prod _ hL_int; have h2 := setIntegral_prod _ hR_int
  rw [← Measure.volume_eq_prod] at h1 h2; rw [← h1, ← h2]
  refine (setIntegral_mono_on hL_int (hR_int.const_mul ((1 + θ) * M))
    ((measurableSet_truncBox x).prod (measurableSet_truncBox x)) fun q hq ↦ ?_).trans_eq
    (integral_const_mul _ _)
  have hMr : ‖(M : ℂ) * sieveRatio q.1 q.2‖ = M * ‖sieveRatio q.1 q.2‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hMk]
  have hG_bd : ‖oneDimEulerProduct x A k q.1 q.2‖ ≤ (1 + θ) * M * ‖sieveRatio q.1 q.2‖ :=
    ((norm_le_norm_sub_add _ _).trans (add_le_add (hbox q.1 hq.1 q.2 hq.2) hMr.le)).trans_eq
      (by ring)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    hG_bd (hP_nn q)) (gevreyAutoconvFourier_nonneg q.1))
    (gevreyAutoconvFourier_nonneg q.2)).trans_eq (by ring)
/-! ### 4. Matched Primes `𝒫_k`, Local Integral `I_k(d_*)`, and `L^1` Comparisons -/
/-- Matched prime factors `𝒫_k(k_*, d_*) = {p ∣ d_* : p ∣ |k_* - k|}`. -/
def matchingPrimes (kStar dStar k : ℕ) : Finset ℕ :=
  dStar.primeFactors.filter (fun p ↦ p ∣ Int.natAbs ((kStar : ℤ) - (k : ℤ)))
/-- Defining equation for `matchingPrimes`. -/
lemma matchingPrimes_def (kStar dStar k : ℕ) : matchingPrimes kStar dStar k =
    dStar.primeFactors.filter (fun p ↦ p ∣ Int.natAbs ((kStar : ℤ) - (k : ℤ))) := by rfl
/-- Membership characterization for `matchingPrimes`. -/
@[simp, grind =] lemma mem_matchingPrimes_iff (kStar dStar k p : ℕ) :
    p ∈ matchingPrimes kStar dStar k ↔
      p ∈ dStar.primeFactors ∧ p ∣ Int.natAbs ((kStar : ℤ) - (k : ℤ)) := Finset.mem_filter
/-- Disjointness of `matchingPrimes kStar dStar k₁` and `k₂` for distinct `k₁, k₂ ≤ K < w`. -/
theorem matchingPrimes_disjoint {K : ℕ} {w : ℝ} (hKw : (K : ℝ) < w) {kStar dStar k₁ k₂ : ℕ}
    (hd_gt : ∀ p ∈ dStar.primeFactors, w < (p : ℝ)) (hk₁ : k₁ ∈ Finset.Icc 1 K)
    (hk₂ : k₂ ∈ Finset.Icc 1 K) (hne : k₁ ≠ k₂) :
    Disjoint (matchingPrimes kStar dStar k₁) (matchingPrimes kStar dStar k₂) :=
  Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne <| by
    rw [mem_matchingPrimes_iff] at hp₁ hp₂; exact eq_of_dvd_natAbs_sub_of_lt
      (by exact_mod_cast hKw.trans (hd_gt p hp₁.1)) hk₁ hk₂ hp₁.2 hp₂.2
/-- Local matched-prime integral `I_k(d_*)` (`main__1_.tex:942-953`). -/
noncomputable def sieveLocalIntegral (x A : ℝ) (kStar dStar k : ℕ) : ℝ :=
  (1 / gevreySieveConst) * ∫ t in truncBox x, ∫ t' in truncBox x,
    ‖((1 : ℂ) + Complex.I * (t : ℂ)) * ((1 : ℂ) + Complex.I * (t' : ℂ)) /
      ((2 : ℂ) + Complex.I * ((t : ℂ) + (t' : ℂ)))‖ * gevreyAutoconvFourier t *
      gevreyAutoconvFourier t' * ∏ p ∈ matchingPrimes kStar dStar k,
        ‖(1 - (p : ℂ) ^ (-complexShift x A k t)) * (1 - (p : ℂ) ^ (-complexShift x A k t'))‖
/-- Defining equation for `sieveLocalIntegral`. -/
lemma sieveLocalIntegral_def (x A : ℝ) (kStar dStar k : ℕ) : sieveLocalIntegral x A kStar dStar k =
    (1 / gevreySieveConst) * ∫ t in truncBox x, ∫ t' in truncBox x, ‖((1 : ℂ) + Complex.I *
      (t : ℂ)) * ((1 : ℂ) + Complex.I * (t' : ℂ)) / ((2 : ℂ) + Complex.I * ((t : ℂ) +
      (t' : ℂ)))‖ * gevreyAutoconvFourier t * gevreyAutoconvFourier t' * ∏ p ∈ matchingPrimes
      kStar dStar k, ‖(1 - (p : ℂ) ^ (-complexShift x A k t)) *
      (1 - (p : ℂ) ^ (-complexShift x A k t'))‖ := by rfl
/-- Nonnegativity of `sieveLocalIntegral`. -/
theorem sieveLocalIntegral_nonneg (x A : ℝ) (kStar dStar k : ℕ) :
    0 ≤ sieveLocalIntegral x A kStar dStar k :=
  sieveLocalIntegral_def x A kStar dStar k ▸ mul_nonneg (one_div_nonneg.mpr
    (by linarith [one_le_gevreySieveConst])) (integral_nonneg fun t ↦ integral_nonneg fun t' ↦
      mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (gevreyAutoconvFourier_nonneg t))
        (gevreyAutoconvFourier_nonneg t')) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
/-- Matched-prime truncated `L^1` comparison (`C_η` independent of `A`, `kStar`, `dStar`). -/
theorem eventually_oneDimMatchedAbsIntegral_le :
    ∃ C_η > 0, ∀ {A : ℝ}, 0 ≤ A → ∀ᶠ x : ℝ in Filter.atTop,
      ∀ k ∈ Finset.Icc 1 (KParam x), ∀ kStar dStar : ℕ,
        ∫ t in truncBox x, ∫ t' in truncBox x, ‖oneDimEulerProduct x A k t t'‖ *
          (∏ p ∈ matchingPrimes kStar dStar k, ‖(1 - (p : ℂ) ^ (-complexShift x A k t)) *
            (1 - (p : ℂ) ^ (-complexShift x A k t'))‖) *
          gevreyAutoconvFourier t * gevreyAutoconvFourier t' ≤
          (1 + C_η * (Real.log x) ^ (-(7 / 10 : ℝ))) *
            oneDimSieveIntegral x A k * sieveLocalIntegral x A kStar dStar k := by
  obtain ⟨C_G, _, hbox⟩ := eventually_oneDimEulerProduct_box_approx
  obtain ⟨C_N, hC_N, happrox⟩ := eventually_oneDimSieveIntegral_approx
  refine ⟨C_G + 4 * C_N, by positivity, fun {A} hA ↦ ?_⟩
  filter_upwards [hbox hA, happrox hA, eventually_log_RParam_pos hA,
    (tendsto_const_mul_log_rpow_neg C_G (7 / 10) (by norm_num)).eventually
      (Iio_mem_nhds zero_lt_one), (tendsto_const_mul_log_rpow_neg C_N (7 / 10)
      (by norm_num)).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
    x hbox_x hNk ⟨hL1, hRpos⟩ hG1 hNhalf k hk kStar dStar
  let M := sieveScale x A k; let δ := (Real.log x) ^ (-(7 / 10 : ℝ))
  have hM_k_nn : 0 ≤ M := by have := hRpos k hk; dsimp [M]; rw [sieveScale]; positivity
  let P_prod : ℝ × ℝ → ℝ := fun q ↦ ∏ p ∈ matchingPrimes kStar dStar k,
    ‖(1 - (p : ℂ) ^ (-complexShift x A k q.1)) * (1 - (p : ℂ) ^ (-complexShift x A k q.2))‖
  have hP_cont : Continuous P_prod := continuous_finsetProd _ fun p hp ↦ by
    have hp1 := (Nat.mem_primeFactors.mp ((mem_matchingPrimes_iff _ _ _ _).mp hp).1).1.one_le
    exact ((continuous_const.sub ((continuous_nat_cpow_neg_shift x A k hp1).comp
      continuous_fst)).mul (continuous_const.sub
        ((continuous_nat_cpow_neg_shift x A k hp1).comp continuous_snd))).norm
  have hmono := integral_truncBox_oneDimEulerProduct_le (hRpos k hk) hM_k_nn (hbox_x k hk)
    hP_cont (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  have hR_eq : ∫ t in truncBox x, ∫ t' in truncBox x, ‖sieveRatio t t'‖ * gevreyAutoconvFourier t *
      gevreyAutoconvFourier t' * P_prod (t, t') =
      gevreySieveConst * sieveLocalIntegral x A kStar dStar k := by
    dsimp [sieveRatio, P_prod]; rw [sieveLocalIntegral_def, ← mul_assoc,
      mul_one_div_cancel (by linarith [one_le_gevreySieveConst]), one_mul]
  have hδ_nn : 0 ≤ δ := Real.rpow_nonneg (zero_lt_one.trans_le hL1).le _
  have hCM_le : gevreySieveConst * M ≤ (1 + 2 * C_N * δ) * oneDimSieveIntegral x A k := by
    have h1 : -(C_N * δ * M) ≤ oneDimSieveIntegral x A k - gevreySieveConst * M :=
      (abs_le.mp (hNk k hk).1).1
    have h2 := mul_le_mul_of_nonneg_right hNhalf.le hM_k_nn
    have h3 := le_mul_of_one_le_left hM_k_nn one_le_gevreySieveConst
    have h4 := mul_le_mul_of_nonneg_left (by linarith : M ≤ 2 * oneDimSieveIntegral x A k)
      (mul_nonneg hC_N.le hδ_nn)
    linarith
  have hloc_nn := sieveLocalIntegral_nonneg x A kStar dStar k; have hNk_nn := (hNk k hk).2.le
  calc _ ≤ (1 + C_G * δ) * (gevreySieveConst * M) * sieveLocalIntegral x A kStar dStar k :=
        (hmono.trans_eq (by rw [hR_eq])).trans_eq (by ring)
    _ ≤ (1 + C_G * δ) * ((1 + 2 * C_N * δ) * oneDimSieveIntegral x A k) *
          sieveLocalIntegral x A kStar dStar k := by gcongr
    _ ≤ _ := by
        rw [← mul_assoc (1 + C_G * δ)]; gcongr
        have h5 := mul_le_mul_of_nonneg_right hG1.le (by positivity : 0 ≤ 2 * C_N * δ); linarith
/-- Truncated `L^1` comparison `\eqref{eq:sieve-absolute-integral}` with `B_η` indep. of `A`. -/
theorem eventually_oneDimAbsIntegral_le :
    ∃ B_η : ℝ, 1 ≤ B_η ∧ ∀ {A : ℝ}, 0 ≤ A → ∀ᶠ x : ℝ in Filter.atTop,
      ∀ k ∈ Finset.Icc 1 (KParam x),
        ∫ t in truncBox x, ∫ t' in truncBox x, ‖oneDimEulerProduct x A k t t'‖ *
            gevreyAutoconvFourier t * gevreyAutoconvFourier t' ≤
          B_η * oneDimSieveIntegral x A k := by
  obtain ⟨C_η, _, hmatched⟩ := eventually_oneDimMatchedAbsIntegral_le
  obtain ⟨_, _, happrox⟩ := eventually_oneDimSieveIntegral_approx
  let I_K := ∫ p : ℝ × ℝ, ‖gevreySieveKernel p.1 p.2‖
  refine ⟨max (2 * I_K) 1, le_max_right _ _, fun {A} hA ↦ ?_⟩
  filter_upwards [hmatched hA, happrox hA, (tendsto_const_mul_log_rpow_neg C_η (7 / 10)
    (by norm_num)).eventually (Iio_mem_nhds zero_lt_one)] with x hm hNk hη1 k hk
  have hemp : matchingPrimes 0 1 k = ∅ := by ext p; simp [mem_matchingPrimes_iff]
  have hm01 := hm k hk 0 1; simp only [hemp, Finset.prod_empty, mul_one] at hm01
  have hloc_le : sieveLocalIntegral x A 0 1 k ≤ I_K := by
    have hsp := setIntegral_prod (fun q : ℝ × ℝ ↦ ‖gevreySieveKernel q.1 q.2‖)
      (integrable_norm_gevreySieveKernel.integrableOn (s := truncBox x ×ˢ truncBox x))
    rw [← Measure.volume_eq_prod] at hsp; rw [sieveLocalIntegral_def, hemp]
    simp only [Finset.prod_empty, mul_one]
    have hint : (∫ t in truncBox x, ∫ t' in truncBox x,
        ‖sieveRatio t t'‖ * gevreyAutoconvFourier t * gevreyAutoconvFourier t') ≤ I_K := by
      simp_rw [← norm_gevreySieveKernel_eq]; exact hsp ▸ setIntegral_le_integral
        integrable_norm_gevreySieveKernel (Eventually.of_forall fun _ ↦ norm_nonneg _)
    have hg1 := one_le_gevreySieveConst
    exact (mul_le_mul_of_nonneg_left hint (by positivity)).trans (mul_le_of_le_one_left
      (integral_nonneg fun _ ↦ norm_nonneg _) (div_le_one_of_le₀ hg1 (by linarith)))
  have hNk_nn := (hNk k hk).2.le; have hloc_nn := sieveLocalIntegral_nonneg x A 0 1 k
  calc _ ≤ (1 + C_η * (Real.log x) ^ (-(7 / 10 : ℝ))) * oneDimSieveIntegral x A k *
          sieveLocalIntegral x A 0 1 k := hm01
    _ ≤ 2 * oneDimSieveIntegral x A k * I_K := by gcongr; linarith
    _ ≤ _ := by rw [mul_assoc, mul_comm (oneDimSieveIntegral x A k) I_K, ← mul_assoc]; exact
        mul_le_mul_of_nonneg_right (le_max_left _ _) hNk_nn
end Papers.arxiv_2604_15042
