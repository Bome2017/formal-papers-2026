module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Gismondi, Kunyi, Ma, Mandon
   Pathak, Alexandru F. Radu, "Non-unique solutions to the periodic gKdV equation",
   arXiv:2606.06916, https://arxiv.org/abs/2606.06916. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06916.Defs
public import Papers.arxiv_2606_06916.LittlewoodPaley
public import Papers.arxiv_2606_06916.WienerSpace
public import Papers.arxiv_2606_06916.IntermittentSlab
public import Papers.arxiv_2606_06916.Increment

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Fourier.AddCircle

/-!
# Convex Integration Error Estimates (Item 4) and Dispersive Variants

Formalizes Section 5.6 (Proof of Item 4: Dispersion Error $E_D$, Nash Error $E_N$, Oscillation
Error $E_O$, Temporal Error $E_T$) together with the general skew-adjoint dispersive operator
extensions from Sections 6.2 and 6.3 of `arXiv:2606.06916`.

## Main declarations

* `dispErrorSymbol`, `dispErrorSymbol_coeff`, `dispErrorSymbol_dx_one_coeff`,
  `dispErrorSymbol_eq_dispError_gkdv`, `dispErrorSymbol_support_t`, `nextErrorDispersive`,
  `relaxedDispersive_step_fourier`: general dispersive error $\mathcal{M} w$ for an odd symbol
  $\ell$ ($\partial_x \mathcal{M} = \mathcal{L}$), its Airy specialization $\partial_{xx} w$, and
  the Fourier-space relaxed dispersive step.
* `gkdvSymbol_div_bound`, `gboSymbol_div_bound`, `dispErrorSymbol_dotWienerST_le`,
  `exists_N_dispErrorSymbol_small`, `dispError_dotWienerST_le`, `exists_N_dispError_small`:
  dispersion error bounds in $\dot{\mathbb{A}}^{-s}_{x,t}$ for $s > r + 1$ (including $r = 2$ for
  gKdV and $r = 1$ for gBO).
* `nashError_dotWienerST_le`, `exists_N_nashError_small`: Nash error estimate in
  $\dot{\mathbb{A}}^{-s}_{x,t}$ for $s > 1$.
* `exists_N_oscError_small`: oscillation error decomposition
  $w_{q+1}^k = a_q^k \rho_{q+1}^k h_{q+1}^k + \mathsf{R}_{q+1}$, cancellation of $E_q$, principal
  oscillatory estimate via Lemma 2.5, and high-frequency remainder decay in
  $\dot{\mathbb{A}}^{-s}_{x,t}$ for $s > 1$.
* `tempError_dotWienerST_le`, `exists_N_tempError_small`: temporal error estimate in
  $\dot{\mathbb{A}}^{-s}_{x,t}$ for $s > 0$ and $0 < \beta < \frac{1}{16}(1 - \frac{1}{k})$.
* `exists_N_nextErrorDispersive_small`, `exists_N_nextError_small`,
  `exists_N_nextErrorDispersive_item4`, `exists_N_nextError_item4`: combined Item 4 error closure.

## Source correspondence

* `gkdv.tex` (`arXiv:2606.06916`):
  * Section 5.6 (L2127–2429): Dispersion Error (`\eqref{eq:ED-decay}`, L2131–2169), Nash Error
    (`\eqref{eq:EN-decay}`, L2171–2214), Oscillation Error (`\eqref{eq:EO-decay}`, L2215–2327),
    Temporal Error (`\eqref{eq:ET-decay}`, L2331–2428).
  * Sections 6.2–6.3 (`\label{sec:gBO-variant}`,
    L3775–3981): generalized Benjamin–Ono and general odd dispersive symbols $\ell$ of order $r$.

## Formalization Notes

None in this module.
-/

public section
noncomputable section

open Complex MeasureTheory AddCircle Set Filter Topology
open scoped ContDiff ENNReal

namespace Papers.arxiv_2606_06916

/-! ### 0. Shared Helper Lemmas -/

private theorem continuous_eval_slice (u : SmoothSpacetimeFun) (t : ℝ) : Continuous (u.eval t) := by
  rw [← u.slice_eval]; exact (u.slice t).continuous_eval

private theorem integrable_eval_slice (u : SmoothSpacetimeFun) (t : ℝ) :
    Integrable (u.eval t) circleMeasure :=
  (continuous_eval_slice u t).integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem realFourierCoeff_sub_of_int {f g : UnitCircle → ℝ}
    (hf : Integrable f circleMeasure) (hg : Integrable g circleMeasure) (ξ : ℤ) :
    realFourierCoeff (fun x ↦ f x - g x) ξ = realFourierCoeff f ξ - realFourierCoeff g ξ := by
  simpa [sub_eq_add_neg, neg_one_mul] using
    (realFourierCoeff_add hf (hg.const_mul (-1)) ξ).trans
      (by rw [realFourierCoeff_smul (-1) g ξ]; simp)

private theorem realFourierCoeff_dx_eq (u : SmoothSpacetimeFun) (n : ℕ) (t : ℝ) (ξ : ℤ) :
    realFourierCoeff (u.dx n t) ξ =
      (2 * Real.pi * I * (ξ : ℂ)) ^ n * realFourierCoeff (u.eval t) ξ := by
  have hdx : u.dx n t = ((u.slice t).derivN n).eval := by
    have hlift : (u.slice t).liftFun = u.liftFun t := funext fun r ↦ by
      rw [← (u.slice t).eval_coe, u.slice_eval, u.eval_coe]
    ext x; induction x using QuotientAddGroup.induction_on with
    | H r => rw [u.dx_coe, (u.slice t).derivN_eval_coe, hlift]
  rw [hdx, (u.slice t).realFourierCoeff_derivN n ξ, u.slice_eval]

private theorem eq_of_realFourierCoeff_eq_cont {f g : UnitCircle → ℝ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ ξ, realFourierCoeff f ξ = realFourierCoeff g ξ) : f = g := by
  have h0 : ContinuousMap.mk (fun x : UnitCircle ↦ ((f x - g x : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp (hf.sub hg)) = 0 :=
    ContinuousMap.eq_zero_of_forall_fourierCoeff_eq_zero _ fun ξ ↦ by
      change fourierCoeff (fun x : UnitCircle ↦ ((f x - g x : ℝ) : ℂ)) ξ = 0
      rw [← realFourierCoeff_apply,
        realFourierCoeff_sub_of_int (hf.integrable_of_hasCompactSupport (.of_compactSpace _))
          (hg.integrable_of_hasCompactSupport (.of_compactSpace _)), h, sub_self]
  ext x; simpa [sub_eq_zero] using congrArg (fun F : C(UnitCircle, ℂ) ↦ F x) h0

private theorem dotWienerSTNorm_congr_ne_zero {s : ℝ} {u v : TimeCoeff}
    (h : ∀ ξ ≠ 0, u ξ = v ξ) : dotWienerSTNorm s u = dotWienerSTNorm s v := by
  rw [dotWienerSTNorm_def, dotWienerSTNorm_def]
  exact tsum_congr fun ξ ↦ by split_ifs with hξ <;> [rfl; rw [h ξ hξ]]

private theorem rpow_neg_lt_of_base_gt {B θ η : ℝ} (hB : 0 ≤ B) (hθ : θ < 0) (hη : 0 < η) :
    ∃ L > 0, ∀ lam : ℝ, L < lam → B * lam ^ θ < η := by
  have hneg : 0 < -θ := neg_pos.2 hθ
  let L : ℝ := ((B + 1) / η) ^ ((-θ)⁻¹)
  refine ⟨L, Real.rpow_pos_of_pos (by positivity) _, fun lam hlam ↦ ?_⟩
  have hLpos : 0 < L := Real.rpow_pos_of_pos (by positivity) _
  have hpow : (B + 1) / η < lam ^ (-θ) := by
    have h1 := Real.rpow_lt_rpow hLpos.le hlam hneg
    rwa [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (B + 1) / η),
      inv_mul_cancel₀ hneg.ne', Real.rpow_one] at h1
  have hinv : lam ^ θ < η / (B + 1) := by
    rw [show θ = -(-θ) by ring, Real.rpow_neg (hLpos.trans hlam).le, ← one_div]
    exact (one_div_lt_one_div_of_lt (by positivity) hpow).trans_eq (one_div_div (B + 1) η)
  calc B * lam ^ θ
      ≤ B * (η / (B + 1)) := mul_le_mul_of_nonneg_left hinv.le hB
    _ < (B + 1) * (η / (B + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
    _ = η := mul_div_cancel₀ η (by linarith)

private theorem dotWienerSTNorm_le_const_mul_L1 {s M : ℝ} (hs : 1 < s) (hM : 0 ≤ M)
    {u : SmoothSpacetimeFun}
    (hL1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ x : UnitCircle, |u.eval t x| ∂circleMeasure ≤ M) :
    dotWienerSTNorm (-s) u.toTimeCoeff ≤
      (∑' ξ : ℤ, if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (-s)) * M :=
  (dotWienerSTNorm_le_const_mul_sup_norm hs fun ξ _ ↦
    (ContinuousMap.norm_le _ hM).2 fun t ↦ by
      rw [SmoothSpacetimeFun.toTimeCoeff_apply]
      exact (norm_realFourierCoeff_le (u.eval t.1) ξ).trans (hL1 t.1 t.2)).2

private theorem dotWienerSTNorm_le_const_mul_sup {s M : ℝ} (hs : 1 < s) (hM : 0 ≤ M)
    {u : SmoothSpacetimeFun}
    (hsup : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : UnitCircle, |u.eval t x| ≤ M) :
    dotWienerSTNorm (-s) u.toTimeCoeff ≤
      (∑' ξ : ℤ, if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (-s)) * M :=
  dotWienerSTNorm_le_const_mul_L1 hs hM fun t ht ↦
    (integral_mono ((continuous_eval_slice u t).abs.integrable_of_hasCompactSupport
      (.of_compactSpace _)) (integrable_const M) (hsup t ht)).trans_eq (by simp)

private theorem integrable_finset_sum_circle {ι : Type*} (s : Finset ι) {f : ι → UnitCircle → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) circleMeasure) :
    Integrable (fun x : UnitCircle ↦ ∑ i ∈ s, f i x) circleMeasure := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun x : UnitCircle ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun x ↦ Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_circle {ι : Type*} (s : Finset ι) {f : ι → UnitCircle → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) circleMeasure) :
    ∫ x : UnitCircle, (∑ i ∈ s, f i x) ∂circleMeasure =
      ∑ i ∈ s, ∫ x : UnitCircle, f i x ∂circleMeasure := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun x : UnitCircle ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun x ↦ Finset.sum_insert ha
    rw [hsum, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_circle s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private theorem integral_abs_pow_le_of_eLpNorm {f : UnitCircle → ℝ} (hf : Continuous f)
    {n : ℕ} (hn : 1 ≤ n) {B : ℝ} (hB : 0 ≤ B)
    (hle : eLpNorm f (n : ℝ≥0∞) circleMeasure ≤ ENNReal.ofReal B) :
    ∫ x : UnitCircle, |f x| ^ n ∂circleMeasure ≤ B ^ n := by
  have hn0 : n ≠ 0 := by omega
  have hint : Integrable (fun x : UnitCircle ↦ |f x| ^ n) circleMeasure :=
    (hf.abs.pow n).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hnn : 0 ≤ ∫ x : UnitCircle, |f x| ^ n ∂circleMeasure :=
    integral_nonneg fun _ ↦ by positivity
  have hlint : (∫⁻ x : UnitCircle, ‖f x‖ₑ ^ (n : ℝ) ∂circleMeasure) =
      ENNReal.ofReal (∫ x : UnitCircle, |f x| ^ n ∂circleMeasure) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ by positivity)]
    exact lintegral_congr fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
        Real.rpow_natCast]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (Nat.cast_ne_zero.2 hn0) (ENNReal.natCast_ne_top n)
    hf.aestronglyMeasurable, ENNReal.toReal_natCast, hlint,
    ENNReal.ofReal_rpow_of_nonneg hnn (by positivity)] at hle
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hnn _) ((ENNReal.ofReal_le_ofReal_iff hB).1 hle) n
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hnn, one_div_mul_cancel (Nat.cast_ne_zero.2 hn0),
    Real.rpow_one] at hpow

private theorem sub_pow_sub_eq_sum (X Y : ℝ) (k : ℕ) :
    (X - Y) ^ k - X ^ k =
      ∑ i ∈ Finset.Icc 1 k, (-1 : ℝ) ^ i * (Nat.choose k i : ℝ) * X ^ (k - i) * Y ^ i := by
  rw [sub_eq_add_neg X Y, add_comm X (-Y), add_pow (-Y) X k, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    add_sub_cancel_right]
  refine Finset.sum_bij (fun m _ ↦ m + 1)
    (fun m hm ↦ by rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun i hi ↦ ⟨i - 1, by rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega,
      by rw [Finset.mem_Icc] at hi; omega⟩)
    (fun m _ ↦ by rw [neg_eq_neg_one_mul, mul_pow]; ring)

namespace SmoothSpacetimeFun

/-- Additivity of `toTimeCoeff`. -/
theorem toTimeCoeff_add (u v : SmoothSpacetimeFun) :
    (u.add v).toTimeCoeff = u.toTimeCoeff + v.toTimeCoeff := by
  ext ξ t
  rw [Pi.add_apply, ContinuousMap.add_apply, SmoothSpacetimeFun.toTimeCoeff_apply,
    SmoothSpacetimeFun.toTimeCoeff_apply, SmoothSpacetimeFun.toTimeCoeff_apply]
  rw [show (u.add v).eval t.1 = fun x ↦ u.eval t.1 x + v.eval t.1 x from
      funext fun x ↦ u.add_eval v t.1 x]
  exact realFourierCoeff_add (integrable_eval_slice u t.1) (integrable_eval_slice v t.1) ξ

/-- Scalar homogeneity of `toTimeCoeff`. -/
theorem toTimeCoeff_smul (c : ℝ) (u : SmoothSpacetimeFun) :
    (u.smul c).toTimeCoeff = c • u.toTimeCoeff := by
  ext ξ t
  rw [Pi.smul_apply, ContinuousMap.smul_apply, SmoothSpacetimeFun.toTimeCoeff_apply,
    SmoothSpacetimeFun.toTimeCoeff_apply, Complex.real_smul]
  rw [show (u.smul c).eval t.1 = fun x ↦ c * u.eval t.1 x from
      funext fun x ↦ u.smul_eval c t.1 x]
  exact realFourierCoeff_smul c (u.eval t.1) ξ

end SmoothSpacetimeFun

/-! ### 1. General Dispersive Multiplier Error (Sections 6.2–6.3) -/

private def dispSymm (S : Finset ℤ) : Finset ℤ := S ∪ S.image Neg.neg

private theorem mem_dispSymm_neg (S : Finset ℤ) (ξ : ℤ) : -ξ ∈ dispSymm S ↔ ξ ∈ dispSymm S := by
  simp only [dispSymm, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (h | ⟨η, hη, heq⟩)
    · exact Or.inr ⟨-ξ, h, neg_neg ξ⟩
    · exact Or.inl (by rwa [← neg_inj.mp heq])
  · rintro (h | ⟨η, hη, heq⟩)
    · exact Or.inr ⟨ξ, h, rfl⟩
    · exact Or.inl (by rw [← heq, neg_neg]; exact hη)

private theorem ofReal_re_dispSymm {S : Finset ℤ} (hS : ∀ ξ, -ξ ∈ S ↔ ξ ∈ S)
    {a : ℤ → ℂ} (ha : ∀ ξ, starRingEnd ℂ (a ξ) = a (-ξ)) :
    (((∑ ξ ∈ S, a ξ).re : ℝ) : ℂ) = ∑ ξ ∈ S, a ξ := by
  rw [← Complex.conj_eq_iff_re, map_sum]
  exact Finset.sum_equiv (Equiv.neg ℤ) (fun ξ ↦ by simp [hS]) (fun ξ _ ↦ ha ξ)

private theorem contDiff_coeff_st (u : SmoothSpacetimeFun) (ξ : ℤ) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ realFourierCoeff (u.eval t) ξ) := by
  let F : ℝ → ℝ → ℂ := fun t x ↦
    Complex.exp (2 * Real.pi * I * ((-ξ : ℤ) : ℂ) * (x : ℂ)) * (u.liftFun t x : ℂ)
  have hF : ContDiff ℝ ∞ (Function.uncurry F) :=
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).cexp).mul
      (Complex.ofRealCLM.contDiff.comp u.smooth)
  have heq : (fun t : ℝ ↦ realFourierCoeff (u.eval t) ξ) =
      fun t : ℝ ↦ ∫ x in Set.Ioc (0 : ℝ) 1, F t x := funext fun t ↦ by
    rw [realFourierCoeff_apply, fourierCoeff_eq_intervalIntegral _ ξ 0, div_one, one_smul, zero_add,
      intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    rw [smul_eq_mul, fourier_coe_apply, Complex.ofReal_one, div_one, u.eval_coe]
  rw [heq]
  exact ContDiff.parametric_integral (k := Set.Icc (0 : ℝ) 1) isCompact_Icc
    Set.Ioc_subset_Icc_self (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) hF

/-- General dispersive error $\mathcal{M} w$ for an odd real symbol $\ell : \mathbb{Z} \to
\mathbb{R}$ and finitely-Fourier-supported `w : SmoothSpacetimeFun` supported in `S`, defined on
nonzero frequencies by $\widehat{\mathcal{M} w}(\xi) = \frac{\ell(\xi)}{2\pi \xi} \hat{w}(\xi)$
so that $\partial_x (\mathcal{M} w) = \mathcal{L} w$. -/
def dispErrorSymbol (ℓ : ℤ → ℝ) (w : SmoothSpacetimeFun) (S : Finset ℤ) : SmoothSpacetimeFun where
  liftFun t x :=
    (∑ ξ ∈ dispSymm S,
      (if ξ = 0 then (0 : ℂ) else
        ((ℓ ξ / (2 * Real.pi * (ξ : ℝ)) : ℝ) : ℂ) * realFourierCoeff (w.eval t) ξ) *
        fourier ξ (x : UnitCircle)).re
  smooth := by
    rw [show Function.uncurry (fun t x : ℝ ↦ (∑ ξ ∈ dispSymm S,
        (if ξ = 0 then (0 : ℂ) else
          ((ℓ ξ / (2 * Real.pi * (ξ : ℝ)) : ℝ) : ℂ) * realFourierCoeff (w.eval t) ξ) *
          fourier ξ (x : UnitCircle)).re) =
      fun p : ℝ × ℝ ↦ Complex.reCLM (∑ ξ ∈ dispSymm S,
        (if ξ = 0 then (0 : ℂ) else
          ((ℓ ξ / (2 * Real.pi * (ξ : ℝ)) : ℝ) : ℂ) * realFourierCoeff (w.eval p.1) ξ) *
          Complex.exp (2 * Real.pi * I * (ξ : ℂ) * (p.2 : ℂ))) from funext fun ⟨t, x⟩ ↦ by
      simp only [Function.uncurry, Complex.reCLM_apply]; congr 1
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      rw [fourier_coe_apply, Complex.ofReal_one, div_one]]
    refine Complex.reCLM.contDiff.comp (ContDiff.sum fun ξ _ ↦ ?_)
    split_ifs
    · exact (contDiff_const).mul
        ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).cexp)
    · exact (contDiff_const.mul ((contDiff_coeff_st w ξ).comp contDiff_fst)).mul
        ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).cexp)
  periodic_x t x := by
    congr 1; exact Finset.sum_congr rfl fun ξ _ ↦ by rw [AddCircle.coe_add_period]

private theorem ofReal_dispErrorSymbol_eval {ℓ : ℤ → ℝ} (hodd : ∀ ξ, ℓ (-ξ) = -ℓ ξ)
    (w : SmoothSpacetimeFun) (S : Finset ℤ) (t : ℝ) (x : UnitCircle) :
    ((dispErrorSymbol ℓ w S).eval t x : ℂ) = ∑ ξ ∈ dispSymm S,
      (if ξ = 0 then (0 : ℂ) else
        ((ℓ ξ / (2 * Real.pi * (ξ : ℝ)) : ℝ) : ℂ) * realFourierCoeff (w.eval t) ξ) *
        fourier ξ x := by
  induction x using QuotientAddGroup.induction_on with
  | H r =>
    rw [SmoothSpacetimeFun.eval_coe]
    refine ofReal_re_dispSymm (mem_dispSymm_neg S) fun ξ ↦ ?_
    by_cases hξ : ξ = 0
    · subst hξ; simp
    · simp only [hξ, neg_ne_zero.2 hξ, ↓reduceIte, map_mul, Complex.conj_ofReal,
        ← realFourierCoeff_neg, ← fourier_neg]
      congr 2; rw [hodd ξ, Int.cast_neg, mul_neg, neg_div_neg_eq]

/-- Exact Fourier coefficients of `dispErrorSymbol ℓ w S` when `w` is Fourier-supported in `S`. -/
theorem dispErrorSymbol_coeff {ℓ : ℤ → ℝ} (hodd : ∀ ξ, ℓ (-ξ) = -ℓ ξ)
    (w : SmoothSpacetimeFun) (S : Finset ℤ)
    (hS : ∀ t η, η ∉ S → realFourierCoeff (w.eval t) η = 0) (t : ℝ) (ξ : ℤ) :
    realFourierCoeff ((dispErrorSymbol ℓ w S).eval t) ξ =
      if ξ = 0 then 0
      else ((ℓ ξ / (2 * Real.pi * (ξ : ℝ)) : ℝ) : ℂ) * realFourierCoeff (w.eval t) ξ := by
  rw [realFourierCoeff_apply, show (fun x : UnitCircle ↦ ((dispErrorSymbol ℓ w S).eval t x : ℂ)) =
      ∑ η ∈ dispSymm S, fun x ↦ (if η = 0 then (0 : ℂ) else
        ((ℓ η / (2 * Real.pi * (η : ℝ)) : ℝ) : ℂ) * realFourierCoeff (w.eval t) η) *
        fourier η x from
      funext fun x ↦ by rw [ofReal_dispErrorSymbol_eval hodd w S t x, Finset.sum_apply],
    fourierCoeff.sum]
  · simp only [Finset.sum_apply, fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    split_ifs with hmem h0
    · rfl
    · rfl
    · rfl
    · simp [hS t ξ fun h ↦ hmem (Finset.mem_union_left _ h)]
  · exact fun η _ ↦ (continuous_const.mul (fourier η).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)

/-- Spatial derivative identity $\widehat{\partial_x (\mathcal{M} w)}(\xi) = i \ell(\xi)
\hat{w}(\xi)$ for an odd symbol $\ell$. -/
theorem dispErrorSymbol_dx_one_coeff {ℓ : ℤ → ℝ} (hodd : ∀ ξ, ℓ (-ξ) = -ℓ ξ)
    (w : SmoothSpacetimeFun) (S : Finset ℤ)
    (hS : ∀ t η, η ∉ S → realFourierCoeff (w.eval t) η = 0) (t : ℝ) (ξ : ℤ) :
    realFourierCoeff ((dispErrorSymbol ℓ w S).dx 1 t) ξ =
      I * (ℓ ξ : ℂ) * realFourierCoeff (w.eval t) ξ := by
  rw [realFourierCoeff_dx_eq, pow_one, dispErrorSymbol_coeff hodd w S hS t ξ]
  by_cases hξ : ξ = 0
  · subst hξ
    have h0 : ℓ 0 = 0 := by have := hodd 0; simp only [neg_zero] at this; linarith
    simp [h0]
  · simp only [hξ, ↓reduceIte, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_intCast]
    have hden : (2 * (Real.pi : ℂ) * (ξ : ℂ)) ≠ 0 := by
      simp [Real.pi_ne_zero, Int.cast_ne_zero.2 hξ]
    field_simp [hden]

/-- For the Airy symbol `gkdvSymbol`, `dispErrorSymbol` coincides identically with `dispError`. -/
theorem dispErrorSymbol_eq_dispError_gkdv (w : SmoothSpacetimeFun) (S : Finset ℤ)
    (hS : ∀ t η, η ∉ S → realFourierCoeff (w.eval t) η = 0) :
    dispErrorSymbol gkdvSymbol w S = dispError w := by
  ext t x
  rw [← SmoothSpacetimeFun.eval_coe, ← SmoothSpacetimeFun.eval_coe]
  refine congrFun (eq_of_realFourierCoeff_eq_cont (continuous_eval_slice _ t)
    (continuous_eval_slice _ t) fun ξ ↦ ?_) (x : UnitCircle)
  rw [dispErrorSymbol_coeff gkdvSymbol_odd w S hS t ξ, dispError_def,
    SmoothSpacetimeFun.dxFun_eval, realFourierCoeff_dx_eq]
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · simp only [hξ, ↓reduceIte, gkdvSymbol_apply]
    have h2 : (2 * Real.pi * (ξ : ℝ)) ≠ 0 := by
      simp [Real.pi_ne_zero, Int.cast_ne_zero.2 hξ]
    have hdiv : -((2 * Real.pi * (ξ : ℝ)) ^ 3) / (2 * Real.pi * (ξ : ℝ)) =
        -((2 * Real.pi * (ξ : ℝ)) ^ 2) := by
      rw [neg_div, show (2 * Real.pi * (ξ : ℝ)) ^ 3 =
        (2 * Real.pi * (ξ : ℝ)) ^ 2 * (2 * Real.pi * (ξ : ℝ)) by ring,
        mul_div_cancel_right₀ _ h2]
    rw [hdiv]
    push_cast
    have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
    linear_combination ((2 * (Real.pi : ℂ) * (ξ : ℂ)) ^ 2 * realFourierCoeff (w.eval t) ξ) *
      (-hI2)

/-- `dispErrorSymbol` preserves vanishing on time slices. -/
theorem dispErrorSymbol_support_t (ℓ : ℤ → ℝ) (w : SmoothSpacetimeFun) (S : Finset ℤ)
    {t : ℝ} (ht : w.eval t = 0) : (dispErrorSymbol ℓ w S).eval t = 0 := by
  ext x; induction x using QuotientAddGroup.induction_on with
  | H r =>
    rw [SmoothSpacetimeFun.eval_coe, Pi.zero_apply]
    dsimp only [dispErrorSymbol]
    rw [Finset.sum_eq_zero fun ξ _ ↦ by
      split_ifs <;> simp [ht, realFourierCoeff_apply, fourierCoeff], Complex.zero_re]

/-- Combined next-stage error for a general dispersive symbol `ℓ`
(`sec:gBO-variant`, `sec:other-dispersive-variants`). -/
def nextErrorDispersive (k : ℕ) (σ : ℝ) (ℓ : ℤ → ℝ) (S : Finset ℤ)
    (u E w v : SmoothSpacetimeFun) : SmoothSpacetimeFun :=
  (((oscError k σ E w).add (nashError k σ u w)).add (dispErrorSymbol ℓ w S)).add (tempError v)

theorem nextErrorDispersive_def (k : ℕ) (σ : ℝ) (ℓ : ℤ → ℝ) (S : Finset ℤ)
    (u E w v : SmoothSpacetimeFun) :
    nextErrorDispersive k σ ℓ S u E w v =
      (((oscError k σ E w).add (nashError k σ u w)).add (dispErrorSymbol ℓ w S)).add
        (tempError v) := by
  rfl

theorem nextErrorDispersive_eq_nextError_gkdv (k : ℕ) (σ : ℝ) (S : Finset ℤ)
    (u E w v : SmoothSpacetimeFun)
    (hS : ∀ t η, η ∉ S → realFourierCoeff (w.eval t) η = 0) :
    nextErrorDispersive k σ gkdvSymbol S u E w v = nextError k σ u E w v := by
  rw [nextErrorDispersive_def, nextError_def, dispErrorSymbol_eq_dispError_gkdv w S hS]

/-- Temporal support preservation for the generalized dispersive error `nextErrorDispersive`. -/
theorem nextErrorDispersive_temporal_support {k : ℕ} (hk : 1 ≤ k) (σ : ℝ) (ℓ : ℤ → ℝ)
    (S : Finset ℤ) {u E w v : SmoothSpacetimeFun} {a b : ℝ}
    (hu : ∀ t ∉ Set.Ioo a b, u.eval t = 0) (hE : ∀ t ∉ Set.Ioo a b, E.eval t = 0)
    (hw : ∀ t ∉ Set.Ioo a b, w.eval t = 0) (hv : ∀ t ∉ Set.Ioo a b, v.eval t = 0)
    {t : ℝ} (ht : t ∉ Set.Ioo a b) :
    (u.add w).eval t = 0 ∧ (nextErrorDispersive k σ ℓ S u E w v).eval t = 0 := by
  refine ⟨by ext x; simp [hu t ht, hw t ht], ?_⟩
  ext x
  simp only [nextErrorDispersive_def, oscError_def, nashError_def, tempError_def,
    SmoothSpacetimeFun.add_eval, SmoothSpacetimeFun.smul_eval, SmoothSpacetimeFun.pow_eval,
    SmoothSpacetimeFun.finsetSum_eval, SmoothSpacetimeFun.mul_eval, SmoothSpacetimeFun.dtFun_eval,
    hE t ht, hw t ht, dispErrorSymbol_support_t ℓ w S (hw t ht),
    v.dt_eq_zero_of_eval_eq_zero_outside_Ioo hv ht, Pi.zero_apply, zero_pow (by omega : k ≠ 0),
    mul_zero, add_zero, zero_add]
  exact mul_eq_zero_of_right σ (Finset.sum_eq_zero fun n hn ↦ by
    have hn0 : n ≠ 0 := by rw [Finset.mem_Ioo] at hn; omega
    simp [zero_pow hn0])

/-- Fourier-mode relaxed equation step for a general odd dispersive symbol `ℓ`
(`sec:gBO-variant`, `sec:other-dispersive-variants`). -/
theorem relaxedDispersive_step_fourier {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} {ℓ : ℤ → ℝ}
    (hodd : ∀ ξ, ℓ (-ξ) = -ℓ ξ) (S : Finset ℤ) {u E w v : SmoothSpacetimeFun}
    (hrel : ∀ (t : ℝ) (ξ : ℤ),
      realFourierCoeff (u.dt t) ξ + I * (ℓ ξ : ℂ) * realFourierCoeff (u.eval t) ξ +
        (σ : ℂ) * realFourierCoeff ((u.pow k).dx 1 t) ξ =
      realFourierCoeff (E.dx 1 t) ξ)
    (hv : ∀ t, v.dx 1 t = w.eval t)
    (hS : ∀ t η, η ∉ S → realFourierCoeff (w.eval t) η = 0) (t : ℝ) (ξ : ℤ) :
    realFourierCoeff ((u.add w).dt t) ξ + I * (ℓ ξ : ℂ) * realFourierCoeff ((u.add w).eval t) ξ +
        (σ : ℂ) * realFourierCoeff (((u.add w).pow k).dx 1 t) ξ =
      realFourierCoeff ((nextErrorDispersive k σ ℓ S u E w v).dx 1 t) ξ := by
  have hdt_add : (u.add w).dt t = fun x ↦ u.dt t x + w.dt t x := by
    ext x; induction x using QuotientAddGroup.induction_on with
    | H r =>
      rw [SmoothSpacetimeFun.dt_coe, SmoothSpacetimeFun.dt_coe, SmoothSpacetimeFun.dt_coe]
      have hdu : DifferentiableAt ℝ (fun s ↦ u.liftFun s r) t :=
        ((u.smooth.comp (contDiff_id.prodMk (contDiff_const (c := r)))).differentiable
          (by simp)).differentiableAt
      have hdw : DifferentiableAt ℝ (fun s ↦ w.liftFun s r) t :=
        ((w.smooth.comp (contDiff_id.prodMk (contDiff_const (c := r)))).differentiable
          (by simp)).differentiableAt
      have hfun : (fun s ↦ (u.add w).liftFun s r) =
          (fun s ↦ u.liftFun s r) + (fun s ↦ w.liftFun s r) := funext fun s ↦ by
        rw [← SmoothSpacetimeFun.eval_coe, SmoothSpacetimeFun.add_eval,
          SmoothSpacetimeFun.eval_coe, SmoothSpacetimeFun.eval_coe]; rfl
      rw [hfun]
      exact (hdu.hasDerivAt.add hdw.hasDerivAt).deriv
  have hET : (tempError v).dx 1 t = w.dt t := by
    rw [tempError_def, v.dtFun_dx_one t]
    ext x; induction x using QuotientAddGroup.induction_on with
    | H r =>
      rw [SmoothSpacetimeFun.dt_coe, SmoothSpacetimeFun.dt_coe,
        show (fun s ↦ (v.dxFun 1).liftFun s r) = fun s ↦ w.liftFun s r from funext fun s ↦ by
          rw [← SmoothSpacetimeFun.eval_coe, SmoothSpacetimeFun.dxFun_eval, hv s,
            SmoothSpacetimeFun.eval_coe]]
  have hON : ((oscError k σ E w).add (nashError k σ u w)).eval t =
      fun x ↦ E.eval t x + σ * (((u.add w).pow k).eval t x - (u.pow k).eval t x) := by
    ext x
    simp only [oscError_def, nashError_def, SmoothSpacetimeFun.add_eval,
      SmoothSpacetimeFun.smul_eval, SmoothSpacetimeFun.pow_eval,
      SmoothSpacetimeFun.finsetSum_eval, SmoothSpacetimeFun.mul_eval]
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hadd := add_pow (w.eval t x) (u.eval t x) (k' + 1)
    rw [Finset.sum_range_succ, Finset.sum_range_succ', Nat.choose_self, Nat.choose_zero_right,
      Nat.sub_self, Nat.sub_zero, pow_zero, pow_zero, mul_one, one_mul, Nat.cast_one,
      mul_one, mul_one] at hadd
    have hIoo : ∑ n ∈ Finset.Ioo 0 (k' + 1),
        (Nat.choose (k' + 1) n : ℝ) * (w.eval t x ^ n * u.eval t x ^ (k' + 1 - n)) =
        ∑ m ∈ Finset.range k', w.eval t x ^ (m + 1) * u.eval t x ^ (k' + 1 - (m + 1)) *
          (Nat.choose (k' + 1) (m + 1) : ℝ) :=
      Finset.sum_bij (fun n _ ↦ n - 1)
        (fun n hn ↦ by rw [Finset.mem_Ioo] at hn; rw [Finset.mem_range]; omega)
        (fun a ha b hb _ ↦ by rw [Finset.mem_Ioo] at ha hb; omega)
        (fun m hm ↦ ⟨m + 1, by rw [Finset.mem_range] at hm; rw [Finset.mem_Ioo]; omega, by omega⟩)
        (fun n hn ↦ by rw [Finset.mem_Ioo] at hn; rw [show n - 1 + 1 = n by omega]; ring)
    rw [hIoo, add_comm (u.eval t x) (w.eval t x), hadd]; ring
  have hfc_add : ∀ f g : SmoothSpacetimeFun,
      realFourierCoeff ((f.add g).eval t) ξ =
        realFourierCoeff (f.eval t) ξ + realFourierCoeff (g.eval t) ξ := fun f g ↦ by
    rw [show (f.add g).eval t = fun x ↦ f.eval t x + g.eval t x from
      funext fun x ↦ f.add_eval g t x]
    exact realFourierCoeff_add (integrable_eval_slice f t) (integrable_eval_slice g t) ξ
  have hfc_dx_add : ∀ f g : SmoothSpacetimeFun,
      realFourierCoeff ((f.add g).dx 1 t) ξ =
        realFourierCoeff (f.dx 1 t) ξ + realFourierCoeff (g.dx 1 t) ξ := fun f g ↦ by
    rw [realFourierCoeff_dx_eq, realFourierCoeff_dx_eq, realFourierCoeff_dx_eq, hfc_add]; ring
  have hfc_ON : realFourierCoeff (((oscError k σ E w).add (nashError k σ u w)).dx 1 t) ξ =
      realFourierCoeff (E.dx 1 t) ξ +
        (σ : ℂ) * (realFourierCoeff (((u.add w).pow k).dx 1 t) ξ -
          realFourierCoeff ((u.pow k).dx 1 t) ξ) := by
    have hsub_int : Integrable (fun x ↦ ((u.add w).pow k).eval t x - (u.pow k).eval t x)
        circleMeasure :=
      (integrable_eval_slice ((u.add w).pow k) t).sub (integrable_eval_slice (u.pow k) t)
    rw [realFourierCoeff_dx_eq, hON,
      realFourierCoeff_add (integrable_eval_slice E t) (hsub_int.const_mul σ),
      realFourierCoeff_smul, realFourierCoeff_sub_of_int
        (integrable_eval_slice ((u.add w).pow k) t) (integrable_eval_slice (u.pow k) t),
      realFourierCoeff_dx_eq, realFourierCoeff_dx_eq, realFourierCoeff_dx_eq]; ring
  have hfc_dt_add : realFourierCoeff ((u.add w).dt t) ξ =
      realFourierCoeff (u.dt t) ξ + realFourierCoeff (w.dt t) ξ := by
    rw [hdt_add]
    exact realFourierCoeff_add (by rw [← u.dtFun_eval]; exact integrable_eval_slice u.dtFun t)
      (by rw [← w.dtFun_eval]; exact integrable_eval_slice w.dtFun t) ξ
  rw [nextErrorDispersive_def, hfc_dx_add, hfc_dx_add, hfc_ON,
    dispErrorSymbol_dx_one_coeff hodd w S hS t ξ, hET, hfc_dt_add, hfc_add]
  linear_combination hrel t ξ

/-! ### 2. Dispersion Error Estimate (L2131–2169, L3820–3946) -/

/-- Order-`2` symbol division bound for Airy dispersion `gkdvSymbol` (`r = 2`, `s > 3`). -/
theorem gkdvSymbol_div_bound (ξ : ℤ) (hξ : ξ ≠ 0) :
    |gkdvSymbol ξ / (ξ : ℝ)| ≤ (2 * Real.pi) ^ 3 * |(ξ : ℝ)| ^ (2 : ℝ) := by
  have hξR : (ξ : ℝ) ≠ 0 := Int.cast_ne_zero.2 hξ
  rw [gkdvSymbol_apply, show -((2 * Real.pi * (ξ : ℝ)) ^ 3) / (ξ : ℝ) =
      -((2 * Real.pi) ^ 3 * (ξ : ℝ) ^ 2) by field_simp [hξR],
    abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi) ^ 3),
    Real.rpow_two, abs_pow]

/-- Order-`1` symbol division bound for Benjamin–Ono dispersion `gboSymbol` (`r = 1`, `s > 2`). -/
theorem gboSymbol_div_bound (ξ : ℤ) (hξ : ξ ≠ 0) :
    |gboSymbol ξ / (ξ : ℝ)| ≤ (2 * Real.pi) ^ 2 * |(ξ : ℝ)| ^ (1 : ℝ) := by
  have hξR : (ξ : ℝ) ≠ 0 := Int.cast_ne_zero.2 hξ
  rw [gboSymbol_apply, show -((2 * Real.pi) ^ 2 * (ξ : ℝ) * |(ξ : ℝ)|) / (ξ : ℝ) =
      -((2 * Real.pi) ^ 2 * |(ξ : ℝ)|) by field_simp [hξR],
    abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi) ^ 2),
    abs_abs, Real.rpow_one]

/-- General dispersion error bound in $\dot{\mathbb{A}}^{-s}_{x,t}$ for any odd symbol $\ell$ with
$|\ell(\xi)/\xi| \le C_\ell |\xi|^r$ and $s > r + 1$ (`\label{sec:other-dispersive-variants}`,
L2131–2162, L3820–3946). -/
theorem dispErrorSymbol_dotWienerST_le (k q : ℕ) {ℓ : ℤ → ℝ} (hodd : ∀ ξ, ℓ (-ξ) = -ℓ ξ)
    {r Cℓ s : ℝ} (hCℓ : 0 ≤ Cℓ) (hs : r + 1 < s)
    (hbound : ∀ ξ : ℤ, ξ ≠ 0 → |ℓ ξ / (ξ : ℝ)| ≤ Cℓ * |(ξ : ℝ)| ^ r)
    (a : SmoothSpacetimeFun) :
    ∃ C > 0, ∀ (N : ℕ) (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |h t| ≤ 1) →
      dotWienerSTNorm (-s)
          (dispErrorSymbol ℓ (stageIncrement k q N a h hh)
            (stageIncrementFreqBox q N)).toTimeCoeff ≤
        C * stageLam q N ^ ((1 - epsParam (q + 1)) * ((1 : ℝ) / (k : ℝ) - 1)) := by
  obtain ⟨Ma, hMa, ha⟩ := a.exists_sup_bound
  obtain ⟨C₁, hC₁, hL1⟩ := stageIncrement_L1_le k
  have hsum : Summable fun ξ : ℤ ↦ if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (-(s - r)) :=
    summable_abs_int_rpow_neg (by linarith)
  let Ssr : ℝ := ∑' ξ : ℤ, if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (-(s - r))
  have hSsr : 0 ≤ Ssr := tsum_nonneg fun _ ↦ by split_ifs <;> positivity
  let C₀ : ℝ := Ssr * (Cℓ / (2 * Real.pi)) * C₁ * Ma
  refine ⟨max C₀ 1, by positivity, fun N h hh hsup ↦ ?_⟩
  let w := stageIncrement k q N a h hh
  let E_D := dispErrorSymbol ℓ w (stageIncrementFreqBox q N)
  let B : ℝ := C₁ * Ma * stageLam q N ^ ((1 - epsParam (q + 1)) * ((1 : ℝ) / (k : ℝ) - 1))
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hC₁.le hMa) (Real.rpow_nonneg (stageLam_pos q N).le _)
  have hterm : ∀ ξ : ℤ, (if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (-s) * ‖E_D.toTimeCoeff ξ‖) ≤
      ((Cℓ / (2 * Real.pi)) * B) *
        (if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (-(s - r))) := fun ξ ↦ by
    split_ifs with hξ
    · simp
    · have hξpos : (0 : ℝ) < |(ξ : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hξ)
      have hcoeff_bd : ‖E_D.toTimeCoeff ξ‖ ≤ (Cℓ / (2 * Real.pi)) * |(ξ : ℝ)| ^ r * B := by
        refine (ContinuousMap.norm_le _ (by positivity)).2 fun t ↦ ?_
        rw [SmoothSpacetimeFun.toTimeCoeff_apply,
          dispErrorSymbol_coeff hodd w (stageIncrementFreqBox q N)
            (fun τ _ hnot ↦ stageIncrement_coeff_eq_zero_of_notMem_freqBox k q N a h hh τ hnot)
            t.1 ξ]
        simp only [hξ, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hmult : |ℓ ξ / (2 * Real.pi * (ξ : ℝ))| ≤ (Cℓ / (2 * Real.pi)) * |(ξ : ℝ)| ^ r := by
          rw [show ℓ ξ / (2 * Real.pi * (ξ : ℝ)) = (1 / (2 * Real.pi)) * (ℓ ξ / (ξ : ℝ)) by ring,
            abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
          exact (mul_le_mul_of_nonneg_left (hbound ξ hξ) (by positivity)).trans_eq (by ring)
        have hL1t : ‖realFourierCoeff (w.eval t.1) ξ‖ ≤ B :=
          (norm_realFourierCoeff_le (w.eval t.1) ξ).trans <| by
            simpa [B, w] using hL1 q N a hMa ha h hh zero_le_one hsup t.1 t.2
        exact mul_le_mul hmult hL1t (norm_nonneg _) (by positivity)
      calc |(ξ : ℝ)| ^ (-s) * ‖E_D.toTimeCoeff ξ‖
          ≤ |(ξ : ℝ)| ^ (-s) * ((Cℓ / (2 * Real.pi)) * |(ξ : ℝ)| ^ r * B) :=
            mul_le_mul_of_nonneg_left hcoeff_bd (by positivity)
        _ = (Cℓ / (2 * Real.pi) * B) * (|(ξ : ℝ)| ^ (-s) * |(ξ : ℝ)| ^ r) := by ring
        _ = (Cℓ / (2 * Real.pi) * B) * |(ξ : ℝ)| ^ (-(s - r)) := by
            rw [← Real.rpow_add hξpos]; congr 2; ring
  have hle := ((memDotWienerST_def (-s) E_D.toTimeCoeff).1 (E_D.memDotWienerST (-s))).tsum_le_tsum
    hterm (hsum.mul_left _)
  rw [tsum_mul_left] at hle
  calc dotWienerSTNorm (-s) E_D.toTimeCoeff
      ≤ (Cℓ / (2 * Real.pi) * B) * Ssr := by rw [dotWienerSTNorm_def]; exact hle
    _ = C₀ * stageLam q N ^ ((1 - epsParam (q + 1)) * ((1 : ℝ) / (k : ℝ) - 1)) := by
        dsimp [C₀, B]; ring
    _ ≤ max C₀ 1 * stageLam q N ^ ((1 - epsParam (q + 1)) * ((1 : ℝ) / (k : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (stageLam_pos q N).le _)

/-- Threshold `N₀` making the general dispersive error arbitrarily small in
$\dot{\mathbb{A}}^{-s}_{x,t}$ for `k ≥ 2` and `s > r + 1`. -/
theorem exists_N_dispErrorSymbol_small {k : ℕ} (hk : 2 ≤ k) (q : ℕ) {ℓ : ℤ → ℝ}
    (hodd : ∀ ξ, ℓ (-ξ) = -ℓ ξ) {r Cℓ s : ℝ} (hCℓ : 0 ≤ Cℓ) (hs : r + 1 < s)
    (hbound : ∀ ξ : ℤ, ξ ≠ 0 → |ℓ ξ / (ξ : ℝ)| ≤ Cℓ * |(ξ : ℝ)| ^ r)
    (a : SmoothSpacetimeFun) {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |h t| ≤ 1) →
      dotWienerSTNorm (-s)
          (dispErrorSymbol ℓ (stageIncrement k q N a h hh)
            (stageIncrementFreqBox q N)).toTimeCoeff < η := by
  obtain ⟨C, hC, hbd⟩ := dispErrorSymbol_dotWienerST_le k q hodd hCℓ hs hbound a
  have hθ : (1 - epsParam (q + 1)) * ((1 : ℝ) / (k : ℝ) - 1) < 0 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hinv : (1 : ℝ) / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk2
    exact mul_neg_of_pos_of_neg (one_sub_epsParam_succ_pos q) (by linarith)
  obtain ⟨L, _, hL⟩ := rpow_neg_lt_of_base_gt hC.le hθ hη
  obtain ⟨N₀, hN₀⟩ := exists_N_stageLam_gt q L
  exact ⟨N₀, fun N hN h hh hsup ↦ (hbd N h hh hsup).trans_lt (hL _ (hN₀ N hN))⟩

/-- Airy dispersion error bound in $\dot{\mathbb{A}}^{-s}_{x,t}$ for `s > 3` (L2131–2162). -/
theorem dispError_dotWienerST_le (k q : ℕ) {s : ℝ} (hs : 3 < s) (a : SmoothSpacetimeFun) :
    ∃ C > 0, ∀ (N : ℕ) (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |h t| ≤ 1) →
      dotWienerSTNorm (-s) (dispError (stageIncrement k q N a h hh)).toTimeCoeff ≤
        C * stageLam q N ^ ((1 - epsParam (q + 1)) * ((1 : ℝ) / (k : ℝ) - 1)) := by
  obtain ⟨C, hC, hbd⟩ := dispErrorSymbol_dotWienerST_le k q gkdvSymbol_odd (r := 2)
    (Cℓ := (2 * Real.pi) ^ 3) (s := s) (by positivity) (by linarith) gkdvSymbol_div_bound a
  refine ⟨C, hC, fun N h hh hsup ↦ ?_⟩
  rw [← dispErrorSymbol_eq_dispError_gkdv (stageIncrement k q N a h hh) (stageIncrementFreqBox q N)
    (fun t _ hnot ↦ stageIncrement_coeff_eq_zero_of_notMem_freqBox k q N a h hh t hnot)]
  exact hbd N h hh hsup

/-- Threshold `N₀` making the Airy dispersion error `dispError` arbitrarily small for `k ≥ 2` and
`s > 3` (`\eqref{eq:ED-decay}`, L2164–2169). -/
theorem exists_N_dispError_small {k : ℕ} (hk : 2 ≤ k) (q : ℕ) {s : ℝ} (hs : 3 < s)
    (a : SmoothSpacetimeFun) {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |h t| ≤ 1) →
      dotWienerSTNorm (-s) (dispError (stageIncrement k q N a h hh)).toTimeCoeff < η := by
  obtain ⟨N₀, hN₀⟩ := exists_N_dispErrorSymbol_small hk q gkdvSymbol_odd (r := 2)
    (Cℓ := (2 * Real.pi) ^ 3) (s := s) (by positivity) (by linarith) gkdvSymbol_div_bound a hη
  refine ⟨N₀, fun N hN h hh hsup ↦ ?_⟩
  rw [← dispErrorSymbol_eq_dispError_gkdv (stageIncrement k q N a h hh) (stageIncrementFreqBox q N)
    (fun t _ hnot ↦ stageIncrement_coeff_eq_zero_of_notMem_freqBox k q N a h hh t hnot)]
  exact hN₀ N hN h hh hsup

/-! ### 3. Nash Error Estimate (L2171–2214) -/

/-- Nash error bound in $\dot{\mathbb{A}}^{-s}_{x,t}$ for `k ≥ 2` and `s > 1` (L2171–2210). -/
theorem nashError_dotWienerST_le {k : ℕ} (hk : 2 ≤ k) (σ : ℝ) {s : ℝ} (hs : 1 < s) (q : ℕ)
    (u a : SmoothSpacetimeFun) :
    ∃ C > 0, ∀ (N : ℕ) (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |h t| ≤ 1) →
      dotWienerSTNorm (-s) (nashError k σ u (stageIncrement k q N a h hh)).toTimeCoeff ≤
        C * stageLam q N ^ (-(1 - epsParam (q + 1)) / (k : ℝ)) := by
  obtain ⟨Mu, hMu, hu⟩ := u.exists_sup_bound
  obtain ⟨Ma, hMa, ha⟩ := a.exists_sup_bound
  obtain ⟨C₀, hC₀, hLp⟩ := stageIncrement_eLpNorm_le k
  let Ss : ℝ := ∑' ξ : ℤ, if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (-s)
  let K : ℝ := |σ| * ∑ n ∈ Finset.Ioo 0 k,
    (Nat.choose k n : ℝ) * Mu ^ (k - n) * (C₀ * Ma) ^ n
  have hK : 0 ≤ K := mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hSs : 0 ≤ Ss := tsum_nonneg fun _ ↦ by split_ifs <;> positivity
  refine ⟨max (Ss * K) 1, by positivity, fun N h hh hsup ↦ ?_⟩
  let w := stageIncrement k q N a h hh
  have hlam1 : 1 ≤ stageLam q N := one_le_stageLam q N
  have hlamP : 0 < stageLam q N := stageLam_pos q N
  have hL1_nash : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∫ x : UnitCircle, |(nashError k σ u w).eval t x| ∂circleMeasure ≤
        K * stageLam q N ^ (-(1 - epsParam (q + 1)) / (k : ℝ)) := fun t ht ↦ by
    have hpt : ∀ x : UnitCircle, |(nashError k σ u w).eval t x| ≤
        |σ| * ∑ n ∈ Finset.Ioo 0 k,
          (Nat.choose k n : ℝ) * Mu ^ (k - n) * |w.eval t x| ^ n := fun x ↦ by
      simp only [nashError_def, SmoothSpacetimeFun.smul_eval, SmoothSpacetimeFun.finsetSum_eval,
        SmoothSpacetimeFun.mul_eval, SmoothSpacetimeFun.pow_eval, abs_mul]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun n _ ↦ ?_)) (abs_nonneg _)
      rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
      calc (Nat.choose k n : ℝ) * (|w.eval t x| ^ n * |u.eval t x| ^ (k - n))
          ≤ (Nat.choose k n : ℝ) * (|w.eval t x| ^ n * Mu ^ (k - n)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (abs_nonneg _) (hu t ht x) _) (by positivity)) (by positivity)
        _ = (Nat.choose k n : ℝ) * Mu ^ (k - n) * |w.eval t x| ^ n := by ring
    have hint_rhs : ∀ n ∈ Finset.Ioo 0 k, Integrable (fun x : UnitCircle ↦
        (Nat.choose k n : ℝ) * Mu ^ (k - n) * |w.eval t x| ^ n) circleMeasure := fun n _ ↦
      ((continuous_eval_slice w t).abs.pow n).integrable_of_hasCompactSupport
        (.of_compactSpace _) |>.const_mul _
    calc ∫ x : UnitCircle, |(nashError k σ u w).eval t x| ∂circleMeasure
        ≤ ∫ x : UnitCircle, (|σ| * ∑ n ∈ Finset.Ioo 0 k,
            (Nat.choose k n : ℝ) * Mu ^ (k - n) * |w.eval t x| ^ n) ∂circleMeasure :=
          integral_mono ((continuous_eval_slice _ t).abs.integrable_of_hasCompactSupport
            (.of_compactSpace _)) ((integrable_finset_sum_circle _ hint_rhs).const_mul _) hpt
      _ = |σ| * ∑ n ∈ Finset.Ioo 0 k, (Nat.choose k n : ℝ) * Mu ^ (k - n) *
            ∫ x : UnitCircle, |w.eval t x| ^ n ∂circleMeasure := by
          rw [integral_const_mul, integral_finset_sum_circle _ hint_rhs]
          congr 1; exact Finset.sum_congr rfl fun n _ ↦ integral_const_mul _ _
      _ ≤ |σ| * ∑ n ∈ Finset.Ioo 0 k, (Nat.choose k n : ℝ) * Mu ^ (k - n) *
            ((C₀ * Ma) ^ n * stageLam q N ^ (-(1 - epsParam (q + 1)) / (k : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn ↦ ?_) (abs_nonneg _)
          rw [Finset.mem_Ioo] at hn
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hwn := hLp q N a hMa ha h hh zero_le_one hsup (p := (n : ℝ≥0∞))
            (by exact_mod_cast hn.1) t ht
          rw [ENNReal.toReal_natCast, mul_one] at hwn
          have hpow := integral_abs_pow_le_of_eLpNorm (continuous_eval_slice w t) hn.1
            (mul_nonneg (mul_nonneg hC₀.le hMa) (Real.rpow_nonneg hlamP.le _)) hwn
          rw [mul_pow, ← Real.rpow_natCast (stageLam q N ^ _), ← Real.rpow_mul hlamP.le] at hpow
          refine hpow.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hlam1 ?_) (by positivity))
          have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
          have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
          have hnk : (n : ℝ) ≤ (k : ℝ) - 1 := by
            have h1 : (n : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ k)
            linarith
          have h1 : (1 - epsParam (q + 1)) * ((1 : ℝ) / (k : ℝ) - 1 / (n : ℝ)) * (n : ℝ) =
              (1 - epsParam (q + 1)) * (((n : ℝ) - (k : ℝ)) / (k : ℝ)) := by
            field_simp [hnR, hkR.ne']
          rw [h1, show -(1 - epsParam (q + 1)) / (k : ℝ) =
              (1 - epsParam (q + 1)) * ((-1 : ℝ) / (k : ℝ)) by ring]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (by linarith) hkR.le)
            (one_sub_epsParam_succ_pos q).le
      _ = K * stageLam q N ^ (-(1 - epsParam (q + 1)) / (k : ℝ)) := by
          dsimp [K]; rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  exact (dotWienerSTNorm_le_const_mul_L1 hs (mul_nonneg hK (Real.rpow_nonneg hlamP.le _))
    hL1_nash).trans <| by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hlamP.le _)

/-- Threshold `N₀` making the Nash error arbitrarily small in $\dot{\mathbb{A}}^{-s}_{x,t}$
for `k ≥ 2` and `s > 1` (`\eqref{eq:EN-decay}`, L2211–2214). -/
theorem exists_N_nashError_small {k : ℕ} (hk : 2 ≤ k) (σ : ℝ) {s : ℝ} (hs : 1 < s) (q : ℕ)
    (u a : SmoothSpacetimeFun) {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |h t| ≤ 1) →
      dotWienerSTNorm (-s) (nashError k σ u (stageIncrement k q N a h hh)).toTimeCoeff < η := by
  obtain ⟨C, hC, hbd⟩ := nashError_dotWienerST_le hk σ hs q u a
  have hθ : -(1 - epsParam (q + 1)) / (k : ℝ) < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (one_sub_epsParam_succ_pos q))
      (Nat.cast_pos.2 (by omega))
  obtain ⟨L, _, hL⟩ := rpow_neg_lt_of_base_gt hC.le hθ hη
  obtain ⟨N₀, hN₀⟩ := exists_N_stageLam_gt q L
  exact ⟨N₀, fun N hN h hh hsup ↦ (hbd N h hh hsup).trans_lt (hL _ (hN₀ N hN))⟩

/-! ### 4. Oscillation Error Estimate (L2215–2327) -/

private theorem lpProjHigh_intermittentSlab_le (k q : ℕ) {N : ℕ} (x : UnitCircle) :
    |lpProjHigh (stageNu q N)
        (intermittentSlab k (stageLam q N) (stageMu q N)
          (stageMu_le_stageLam q N) (one_le_stageMu q N)).eval x| ≤
      ∑' ξ : ℤ, if stageLam q N * (stageMu q N : ℝ) ≤ |(ξ : ℝ)| then
        ‖realFourierCoeff
          (intermittentSlab k (stageLam q N) (stageMu q N)
            (stageMu_le_stageLam q N) (one_le_stageMu q N)).eval ξ‖ else 0 := by
  let ρ := intermittentSlab k (stageLam q N) (stageMu q N)
    (stageMu_le_stageLam q N) (one_le_stageMu q N)
  let Λ : ℝ := stageNu q N
  have hΛ : 0 < Λ := stageNu_pos q N
  have hρ_sum : Summable fun ξ : ℤ ↦ ‖realFourierCoeff ρ.eval ξ‖ := by
    simpa [memWiener_def] using ρ.memWiener 0
  let ρC : C(UnitCircle, ℂ) := ⟨fun y ↦ (ρ.eval y : ℂ),
    Complex.continuous_ofReal.comp ρ.continuous_eval⟩
  have hρC : fourierCoeff ⇑ρC = realFourierCoeff ρ.eval :=
    funext fun ξ ↦ (realFourierCoeff_apply ρ.eval ξ).symm
  have hhasSum_ρ : HasSum (fun ξ : ℤ ↦ realFourierCoeff ρ.eval ξ * fourier ξ x) (ρ.eval x : ℂ) := by
    convert has_pointwise_sum_fourier_series_of_summable (f := ρC) (hρC ▸ hρ_sum.of_norm) x using 1
    ext ξ; rw [realFourierCoeff_apply, smul_eq_mul]; rfl
  have hhasSum_lp : HasSum
      (fun ξ : ℤ ↦ (lpCutoffMult Λ ξ : ℂ) * realFourierCoeff ρ.eval ξ * fourier ξ x)
      (lpProj Λ ρ.eval x : ℂ) := by
    rw [ofReal_lpProj]
    exact hasSum_sum_of_ne_finset_zero fun _ hξ ↦ by
      simp [lpCutoffMult_eq_zero_of_notMem_support hξ]
  let term : ℤ → ℂ := fun ξ ↦
    ((1 - lpCutoffMult Λ ξ : ℝ) : ℂ) * realFourierCoeff ρ.eval ξ * fourier ξ x
  have hhasSum_hi : HasSum term (lpProjHigh Λ ρ.eval x : ℂ) := by
    rw [lpProjHigh_def, Complex.ofReal_sub]
    convert hhasSum_ρ.sub hhasSum_lp using 1; ext ξ; simp only [term]; push_cast; ring
  let bound : ℤ → ℝ := fun ξ ↦
    if stageLam q N * (stageMu q N : ℝ) ≤ |(ξ : ℝ)| then ‖realFourierCoeff ρ.eval ξ‖ else 0
  have hpt : ∀ ξ : ℤ, ‖term ξ‖ ≤ bound ξ := fun ξ ↦ by
    dsimp only [term, bound]
    by_cases hle : |(ξ : ℝ)| ≤ Λ
    · rw [lpCutoffMult_eq_one_of_le hΛ hle]
      simp only [sub_self, Complex.ofReal_zero, zero_mul, norm_zero]
      split_ifs <;> positivity
    · have hge : stageLam q N * (stageMu q N : ℝ) ≤ |(ξ : ℝ)| := by
        rw [← stageNu_def]; exact (not_le.1 hle).le
      simp only [hge, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        show ‖fourier ξ x‖ = 1 by simp [fourier_apply], mul_one]
      have hm : |(1 : ℝ) - lpCutoffMult Λ ξ| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.2 (lpCutoffMult_le_one Λ ξ))]
        linarith [lpCutoffMult_nonneg Λ ξ]
      exact mul_le_of_le_one_left (norm_nonneg _) hm
  have hbound_sum : Summable bound :=
    Summable.of_nonneg_of_le (fun _ ↦ by dsimp [bound]; split_ifs <;> positivity)
      (fun ξ ↦ by dsimp [bound]; split_ifs <;> [exact le_rfl; exact norm_nonneg _]) hρ_sum
  have hterm_sum : Summable fun ξ : ℤ ↦ ‖term ξ‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt hbound_sum
  rw [show |lpProjHigh Λ ρ.eval x| = ‖(lpProjHigh Λ ρ.eval x : ℂ)‖ by
      rw [Complex.norm_real, Real.norm_eq_abs], ← hhasSum_hi.tsum_eq]
  exact (norm_tsum_le_tsum_norm hterm_sum).trans (hterm_sum.tsum_le_tsum hpt hbound_sum)

private theorem dotWienerNorm_slabPowMeanZero_le {k : ℕ} (hk : 2 ≤ k) (q N : ℕ) {s : ℝ}
    (hs : 1 < s) :
    let ρ := intermittentSlab k (stageLam q N) (stageMu q N)
      (stageMu_le_stageLam q N) (one_le_stageMu q N)
    let P : SmoothSpacetimeFun :=
      ⟨fun _ x ↦ ρ.liftFun x ^ k - 1,
        ((ρ.smooth.comp contDiff_snd).pow k).sub contDiff_const,
        fun _ x ↦ by simp [ρ.periodic x]⟩
    (∀ t : TimeIcc, realFourierCoeff (P.eval t.1) 0 = 0) ∧
      dotWienerSTNorm (-s) P.toTimeCoeff ≤
        ((∫ y : ℝ, |(slabProfile k y) ^ k|) *
          ∑' n : ℤ, if n = 0 then (0 : ℝ) else |(n : ℝ)| ^ (-s)) *
          stageLam q N ^ (-s * epsParam (q + 1)) := by
  intro ρ P
  have hP_eval : ∀ t : ℝ, P.eval t = fun x ↦ ρ.eval x ^ k - 1 := fun t ↦ by
    ext x; induction x using QuotientAddGroup.induction_on with
    | H r => rw [SmoothSpacetimeFun.eval_coe, SmoothPeriodicFun.eval_coe]
  have hint_ρk : Integrable (fun x : UnitCircle ↦ ρ.eval x ^ k) circleMeasure :=
    (ρ.continuous_eval.pow k).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hP0 : ∀ t : TimeIcc, realFourierCoeff (P.eval t.1) 0 = 0 := fun t ↦ by
    rw [hP_eval t.1, realFourierCoeff_sub_of_int hint_ρk (integrable_const (1 : ℝ)),
      realFourierCoeff_zero_freq, intermittentSlab_pow_integral_one hk, realFourierCoeff_const]
    simp
  refine ⟨hP0, ?_⟩
  have hP_coeff : ∀ (t : TimeIcc) {ξ : ℤ}, ξ ≠ 0 →
      P.toTimeCoeff ξ t = realFourierCoeff (fun x ↦ ρ.eval x ^ k) ξ := fun t ξ hξ ↦ by
    rw [SmoothSpacetimeFun.toTimeCoeff_apply, hP_eval t.1,
      realFourierCoeff_sub_of_int hint_ρk (integrable_const (1 : ℝ)), realFourierCoeff_const]
    simp [hξ]
  have hnorm_P : ∀ ξ : ℤ, ξ ≠ 0 →
      ‖P.toTimeCoeff ξ‖ ≤ ‖realFourierCoeff (fun x ↦ ρ.eval x ^ k) ξ‖ := fun ξ hξ ↦
    (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t ↦ by rw [hP_coeff t hξ]
  let Ik : ℝ := ∫ y : ℝ, |(slabProfile k y) ^ k|
  have hIk : 0 ≤ Ik := integral_nonneg fun _ ↦ abs_nonneg _
  have hmu_pos : (0 : ℝ) < (stageMu q N : ℝ) := stageMu_pos q N
  have hinj : Function.Injective (fun n : ℤ ↦ ((stageMu q N : ℕ) : ℤ) * n) :=
    mul_right_injective₀ (Nat.cast_ne_zero.2 (by have := one_le_stageMu q N; omega))
  let F : ℤ → ℝ := fun ξ ↦
    if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (-s) * ‖realFourierCoeff (fun x ↦ ρ.eval x ^ k) ξ‖
  have hF_zero : ∀ ξ ∉ Set.range (fun n : ℤ ↦ ((stageMu q N : ℕ) : ℤ) * n), F ξ = 0 := by
    intro ξ hξ; dsimp [F]; split_ifs
    · rfl
    · have hndvd : ¬ (((stageMu q N : ℕ) : ℤ) ∣ ξ) := fun ⟨n, hn⟩ ↦ hξ ⟨n, hn.symm⟩
      rw [realFourierCoeff_intermittentSlab_pow (by omega : 1 ≤ k) (stageMu_le_stageLam q N)
        (one_le_stageMu q N) ξ]
      simp only [hndvd, ↓reduceIte, norm_zero, mul_zero]
  have hF_bd : ∀ n : ℤ, F (((stageMu q N : ℕ) : ℤ) * n) ≤
      (Ik * (stageMu q N : ℝ) ^ (-s)) * (if n = 0 then (0 : ℝ) else |(n : ℝ)| ^ (-s)) := fun n ↦ by
    dsimp [F]
    by_cases hn : n = 0
    · subst hn; simp
    · have hmul_ne : ((stageMu q N : ℕ) : ℤ) * n ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.2 (by have := one_le_stageMu q N; omega)) hn
      simp only [hmul_ne, hn, ↓reduceIte, Int.cast_mul, Int.cast_natCast, abs_mul,
        abs_of_pos hmu_pos, Real.mul_rpow hmu_pos.le (abs_nonneg _)]
      have hfc_bd : ‖realFourierCoeff (fun x ↦ ρ.eval x ^ k) (((stageMu q N : ℕ) : ℤ) * n)‖ ≤
          Ik := by
        rw [realFourierCoeff_intermittentSlab_pow (by omega : 1 ≤ k) (stageMu_le_stageLam q N)
          (one_le_stageMu q N)]
        simp only [dvd_mul_right, ↓reduceIte]
        exact norm_fourier_slabProfile_pow_le k _
      calc (stageMu q N : ℝ) ^ (-s) * |(n : ℝ)| ^ (-s) *
              ‖realFourierCoeff (fun x ↦ ρ.eval x ^ k) (((stageMu q N : ℕ) : ℤ) * n)‖
          ≤ (stageMu q N : ℝ) ^ (-s) * |(n : ℝ)| ^ (-s) * Ik :=
            mul_le_mul_of_nonneg_left hfc_bd (by positivity)
        _ = (Ik * (stageMu q N : ℝ) ^ (-s)) * |(n : ℝ)| ^ (-s) := by ring
  have hsum_n : Summable fun n : ℤ ↦
      (Ik * (stageMu q N : ℝ) ^ (-s)) * (if n = 0 then (0 : ℝ) else |(n : ℝ)| ^ (-s)) :=
    (summable_abs_int_rpow_neg hs).mul_left _
  have hsum_F_comp : Summable fun n : ℤ ↦ F (((stageMu q N : ℕ) : ℤ) * n) :=
    Summable.of_nonneg_of_le (fun _ ↦ by dsimp [F]; split_ifs <;> positivity) hF_bd hsum_n
  have hsum_F : Summable F := (hinj.summable_iff hF_zero).1 hsum_F_comp
  calc dotWienerSTNorm (-s) P.toTimeCoeff
      ≤ ∑' ξ : ℤ, F ξ := by
        rw [dotWienerSTNorm_def]
        exact ((memDotWienerST_def (-s) P.toTimeCoeff).1 (P.memDotWienerST (-s))).tsum_le_tsum
          (fun ξ ↦ by
            dsimp [F]; split_ifs with hξ
            · exact le_rfl
            · exact mul_le_mul_of_nonneg_left (hnorm_P ξ hξ) (by positivity)) hsum_F
    _ = ∑' n : ℤ, F (((stageMu q N : ℕ) : ℤ) * n) :=
        (hinj.tsum_eq (Function.support_subset_iff'.2 hF_zero)).symm
    _ ≤ ∑' n : ℤ, (Ik * (stageMu q N : ℝ) ^ (-s)) *
          (if n = 0 then (0 : ℝ) else |(n : ℝ)| ^ (-s)) :=
        hsum_F_comp.tsum_le_tsum hF_bd hsum_n
    _ = (Ik * ∑' n : ℤ, if n = 0 then (0 : ℝ) else |(n : ℝ)| ^ (-s)) *
          stageLam q N ^ (-s * epsParam (q + 1)) := by
        rw [tsum_mul_left, ← stageLam_rpow_epsParam q N, ← Real.rpow_mul (stageLam_pos q N).le,
          mul_comm (epsParam (q + 1)) (-s)]; ring

/-- Threshold `N₀` making the oscillation error arbitrarily small in $\dot{\mathbb{A}}^{-s}_{x,t}$
for `k ≥ 2`, `σ² = 1`, and `s > 1` (`\eqref{eq:EO-decay}`, L2215–2327). -/
theorem exists_N_oscError_small {k : ℕ} (hk : 2 ≤ k) {σ : ℝ} (hσ : σ ^ 2 = 1) {s : ℝ}
    (hs : 1 < s) (q : ℕ) (E : SmoothSpacetimeFun) (A : ℝ)
    (hA : ∀ t x, 0 < A - σ * E.liftFun t x) {η : ℝ} (hη : 0 < η) :
    let a := amplitudeFun k σ A E hA
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h t ∧ h t ≤ 1) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, E.eval t ≠ 0 → h t = 1) →
      dotWienerSTNorm (-s) (oscError k σ E (stageIncrement k q N a h hh)).toTimeCoeff < η := by
  intro a
  let M : ℕ := 2 ^ (q + 3)
  have hM_half : (M : ℝ) * (epsParam (q + 1) / 2) = 2 := by
    dsimp [M]; rw [epsParam_def, zpow_neg, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat,
      show q + 3 = (q + 1) + 2 by omega, pow_add]
    field_simp [show (2 : ℝ) ^ (q + 1) ≠ 0 by positivity]
  have hM_full : (M : ℝ) * epsParam (q + 1) = 4 := by linarith
  let F : SmoothSpacetimeFun :=
    ⟨fun t x ↦ σ * A - E.liftFun t x, contDiff_const.sub E.smooth,
      fun t x ↦ by simp [E.periodic_x t x]⟩
  obtain ⟨Ma, hMa, ha_sup⟩ := a.exists_sup_bound
  obtain ⟨CaH, hCaH, haH_bd⟩ := lpProjHighSpacetime_sup_decay a M
  obtain ⟨Cρ, hCρ, hρ_sup⟩ := intermittentSlab_abs_le k
  obtain ⟨CρH, hCρH, hρH_bd⟩ := intermittentSlab_highFreq_tsum_le k M
  let Ss : ℝ := ∑' ξ : ℤ, if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (-s)
  have hSs : 0 ≤ Ss := tsum_nonneg fun _ ↦ by split_ifs <;> positivity
  let Ik : ℝ := ∫ y : ℝ, |(slabProfile k y) ^ k|
  have hIk : 0 ≤ Ik := integral_nonneg fun _ ↦ abs_nonneg _
  let C_osc : ℝ := (2 : ℝ) ^ (s / 2) * wienerSTNorm s F.toTimeCoeff * (Ik * Ss)
  have hC_osc : 0 ≤ C_osc :=
    mul_nonneg (mul_nonneg (by positivity) (wienerSTNorm_nonneg s F.toTimeCoeff))
      (mul_nonneg hIk hSs)
  let CQ1 : ℝ := ∑ i ∈ Finset.Icc 1 k, (Nat.choose k i : ℝ) * Ma ^ (k - i) * CaH ^ i
  let CQ2 : ℝ := ∑ i ∈ Finset.Icc 1 k, (Nat.choose k i : ℝ) * Cρ ^ (k - i) * CρH ^ i
  let C_rem : ℝ := Ss * (Cρ ^ k * CQ1 + Ma ^ k * CQ2 + CQ1 * CQ2)
  have hCQ1 : 0 ≤ CQ1 := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hCQ2 : 0 ≤ CQ2 := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hC_rem : 0 ≤ C_rem := mul_nonneg hSs (by positivity)
  have hθ1 : -s * epsParam (q + 1) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (epsParam_pos (q + 1))
  obtain ⟨L1, _, hL1⟩ := rpow_neg_lt_of_base_gt hC_osc hθ1 (half_pos hη)
  obtain ⟨L2, _, hL2⟩ := rpow_neg_lt_of_base_gt hC_rem (by norm_num : (-1 : ℝ) < 0) (half_pos hη)
  obtain ⟨N₁, hN₁⟩ := exists_N_stageLam_gt q (max L1 L2)
  refine ⟨max N₁ 1, fun N hN h hh hh01 hh_supp ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_right N₁ 1).trans hN
  have hlam_gt : max L1 L2 < stageLam q N := hN₁ N ((le_max_left N₁ 1).trans hN)
  have hlam1 : 1 ≤ stageLam q N := one_le_stageLam q N
  have hlamP : 0 < stageLam q N := stageLam_pos q N
  let ρ := intermittentSlab k (stageLam q N) (stageMu q N)
    (stageMu_le_stageLam q N) (one_le_stageMu q N)
  let w := stageIncrement k q N a h hh
  let aLow := lpProjSpacetime (stageMuSqrt q N : ℝ) a
  let aHigh := lpProjHighSpacetime (stageMuSqrt q N : ℝ) a
  let ρLow := lpProjSmooth (stageNu q N) ρ.eval
  let Q1 : SmoothSpacetimeFun := (aLow.pow k).add ((a.pow k).smul (-1))
  let Q2 : SmoothPeriodicFun :=
    ⟨fun x ↦ ρLow.liftFun x ^ k - ρ.liftFun x ^ k,
      (ρLow.smooth.pow k).sub (ρ.smooth.pow k),
      fun x ↦ by simp [ρLow.periodic x, ρ.periodic x]⟩
  let Rrem : SmoothSpacetimeFun :=
    ⟨fun t x ↦ (ρ.liftFun x ^ k * Q1.liftFun t x + a.liftFun t x ^ k * Q2.liftFun x +
        Q1.liftFun t x * Q2.liftFun x) * h t ^ k,
      (((((ρ.smooth.comp contDiff_snd).pow k).mul Q1.smooth).add
        ((a.smooth.pow k).mul (Q2.smooth.comp contDiff_snd))).add
          (Q1.smooth.mul (Q2.smooth.comp contDiff_snd))).mul ((hh.comp contDiff_fst).pow k),
      fun t x ↦ by simp [ρ.periodic x, Q1.periodic_x t x, a.periodic_x t x, Q2.periodic x]⟩
  let G : SmoothSpacetimeFun :=
    ⟨fun t x ↦ F.liftFun t x * h t ^ k, F.smooth.mul ((hh.comp contDiff_fst).pow k),
      fun t x ↦ by simp [F.periodic_x t x]⟩
  let P : SmoothSpacetimeFun :=
    ⟨fun _ x ↦ ρ.liftFun x ^ k - 1, ((ρ.smooth.comp contDiff_snd).pow k).sub contDiff_const,
      fun _ x ↦ by simp [ρ.periodic x]⟩
  have hosc_eq : ∀ (t : TimeIcc) (x : UnitCircle),
      (oscError k σ E w).eval t.1 x =
        σ * A * h t.1 ^ k + (G.mul P).eval t.1 x + (Rrem.smul σ).eval t.1 x := fun t x ↦ by
    have ha_pow : a.eval t.1 x ^ k = A - σ * E.eval t.1 x :=
      amplitudeFun_eval_pow_k (by omega : 1 ≤ k) σ A E hA t.1 x
    have hσa : σ * a.eval t.1 x ^ k = σ * A - E.eval t.1 x := by
      rw [ha_pow]; linear_combination -E.eval t.1 x * hσ
    have hEh : E.eval t.1 x * h t.1 ^ k = E.eval t.1 x := by
      by_cases hE0 : E.eval t.1 = 0
      · simp [hE0]
      · rw [hh_supp t.1 t.2 hE0, one_pow, mul_one]
    have hQ1 : Q1.eval t.1 x = aLow.eval t.1 x ^ k - a.eval t.1 x ^ k := by
      simp [Q1]; ring
    have hQ2 : Q2.eval x = lpProj (stageNu q N) ρ.eval x ^ k - ρ.eval x ^ k := by
      induction x using QuotientAddGroup.induction_on with
      | H r =>
        rw [SmoothPeriodicFun.eval_coe]; dsimp only [Q2]
        rw [← ρLow.eval_coe, lpProjSmooth_eval, ← ρ.eval_coe]
    have hR : Rrem.eval t.1 x =
        (ρ.eval x ^ k * Q1.eval t.1 x + a.eval t.1 x ^ k * Q2.eval x +
          Q1.eval t.1 x * Q2.eval x) * h t.1 ^ k := by
      induction x using QuotientAddGroup.induction_on with
      | H r =>
        rw [SmoothSpacetimeFun.eval_coe, SmoothPeriodicFun.eval_coe, SmoothSpacetimeFun.eval_coe,
          SmoothSpacetimeFun.eval_coe, SmoothPeriodicFun.eval_coe]
    have hG : G.eval t.1 x = (σ * A - E.eval t.1 x) * h t.1 ^ k := by
      induction x using QuotientAddGroup.induction_on with
      | H r => rw [SmoothSpacetimeFun.eval_coe, SmoothSpacetimeFun.eval_coe]
    have hP : P.eval t.1 x = ρ.eval x ^ k - 1 := by
      induction x using QuotientAddGroup.induction_on with
      | H r => rw [SmoothSpacetimeFun.eval_coe, SmoothPeriodicFun.eval_coe]
    have hw_ev : w.eval t.1 x = aLow.eval t.1 x * lpProj (stageNu q N) ρ.eval x * h t.1 := by
      dsimp only [w, aLow]; rw [stageIncrement_def]
      exact buildIncrement_eval a ρ (stageMuSqrt q N : ℝ) (stageNu q N) h hh t.1 x
    rw [oscError_def, SmoothSpacetimeFun.add_eval, SmoothSpacetimeFun.smul_eval,
      SmoothSpacetimeFun.pow_eval, SmoothSpacetimeFun.mul_eval, SmoothSpacetimeFun.smul_eval,
      hw_ev, mul_pow, mul_pow, hG, hP, hR, hQ1, hQ2]
    linear_combination (ρ.eval x ^ k * h t.1 ^ k) * hσa - hEh
  have hcoeff_split : ∀ ξ ≠ 0,
      (oscError k σ E w).toTimeCoeff ξ = ((G.mul P).add (Rrem.smul σ)).toTimeCoeff ξ := by
    intro ξ hξ; ext t
    rw [SmoothSpacetimeFun.toTimeCoeff_apply, SmoothSpacetimeFun.toTimeCoeff_apply,
      show (oscError k σ E w).eval t.1 = fun x ↦
          σ * A * h t.1 ^ k + ((G.mul P).add (Rrem.smul σ)).eval t.1 x from
        funext fun x ↦ by rw [hosc_eq t x, SmoothSpacetimeFun.add_eval]; ring,
      realFourierCoeff_add (integrable_const _) (integrable_eval_slice _ t.1),
      realFourierCoeff_const]
    simp [hξ]
  have hsplit : dotWienerSTNorm (-s) (oscError k σ E w).toTimeCoeff ≤
      dotWienerSTNorm (-s) (G.mul P).toTimeCoeff + dotWienerSTNorm (-s) Rrem.toTimeCoeff := by
    rw [dotWienerSTNorm_congr_ne_zero hcoeff_split, SmoothSpacetimeFun.toTimeCoeff_add]
    refine (dotWienerSTNorm_add_le ((G.mul P).memDotWienerST (-s))
      ((Rrem.smul σ).memDotWienerST (-s))).trans_eq ?_
    rw [SmoothSpacetimeFun.toTimeCoeff_smul, dotWienerSTNorm_smul, Real.norm_eq_abs,
      show |σ| = 1 by nlinarith [sq_abs σ, abs_nonneg σ, hσ], one_mul]
  -- Bound Term 1: Principal oscillatory term via Lemma 2.5
  obtain ⟨hP0, hP_bd⟩ := dotWienerNorm_slabPowMeanZero_le hk q N hs
  have hG_bd : wienerSTNorm s G.toTimeCoeff ≤ wienerSTNorm s F.toTimeCoeff := by
    let hkC : C(TimeIcc, ℂ) :=
      ⟨fun t ↦ ((h t.1 ^ k : ℝ) : ℂ), Complex.continuous_ofReal.comp
        ((hh.continuous.comp continuous_subtype_val).pow k)⟩
    have hhk_norm : ‖hkC‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).2 fun t ↦ by
      rw [show ‖hkC t‖ = |h t.1 ^ k| by simp [hkC], abs_pow, abs_of_nonneg (hh01 t.1 t.2).1]
      exact pow_le_one₀ (hh01 t.1 t.2).1 (hh01 t.1 t.2).2
    have hG_eq : G.toTimeCoeff = fun ξ ↦ hkC * F.toTimeCoeff ξ := by
      ext ξ t
      rw [SmoothSpacetimeFun.toTimeCoeff_apply, ContinuousMap.mul_apply,
        SmoothSpacetimeFun.toTimeCoeff_apply]
      simp only [hkC, ContinuousMap.coe_mk]
      rw [show G.eval t.1 = fun x ↦ h t.1 ^ k * F.eval t.1 x from funext fun x ↦ by
        induction x using QuotientAddGroup.induction_on with
        | H r => rw [SmoothSpacetimeFun.eval_coe, SmoothSpacetimeFun.eval_coe]; dsimp [G]; ring,
        realFourierCoeff_smul]
    rw [hG_eq]
    exact (wienerSTNorm_mul_timeFun_le hkC (F.memWienerST s)).2.trans
      (mul_le_of_le_one_left (wienerSTNorm_nonneg s F.toTimeCoeff) hhk_norm)
  have hterm1 : dotWienerSTNorm (-s) (G.mul P).toTimeCoeff < η / 2 := by
    have h1 := SmoothSpacetimeFun.dotWienerSTNorm_mul_le G P (by linarith : 0 ≤ s) hP0
    have h2 : (2 : ℝ) ^ (s / 2) * wienerSTNorm s G.toTimeCoeff *
        dotWienerSTNorm (-s) P.toTimeCoeff ≤
        C_osc * stageLam q N ^ (-s * epsParam (q + 1)) := by
      calc (2 : ℝ) ^ (s / 2) * wienerSTNorm s G.toTimeCoeff * dotWienerSTNorm (-s) P.toTimeCoeff
          ≤ (2 : ℝ) ^ (s / 2) * wienerSTNorm s F.toTimeCoeff *
              ((Ik * Ss) * stageLam q N ^ (-s * epsParam (q + 1))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hG_bd (by positivity)) hP_bd
              (dotWienerSTNorm_nonneg _ _)
              (mul_nonneg (by positivity) (wienerSTNorm_nonneg s F.toTimeCoeff))
        _ = C_osc * stageLam q N ^ (-s * epsParam (q + 1)) := by dsimp [C_osc]; ring
    exact (h1.trans h2).trans_lt (hL1 _ (lt_of_le_of_lt (le_max_left L1 L2) hlam_gt))
  -- Bound Term 2: High-frequency remainder `Rrem`
  have hQ1_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : UnitCircle,
      |Q1.eval t x| ≤ CQ1 * stageLam q N ^ (-2 : ℝ) := fun t ht x ↦ by
    have haH : |aHigh.eval t x| ≤ CaH * stageLam q N ^ (-2 : ℝ) := by
      refine (haH_bd (stageMuSqrt q N : ℝ)
        (by exact_mod_cast one_le_stageMuSqrt q N) t ht x).trans_eq ?_
      rw [← stageLam_rpow_half_epsParam q N, ← Real.rpow_mul hlamP.le,
        show epsParam (q + 1) / 2 * -(M : ℝ) = -((M : ℝ) * (epsParam (q + 1) / 2)) by ring,
        hM_half]
    have hsub : Q1.eval t x = (a.eval t x - aHigh.eval t x) ^ k - a.eval t x ^ k := by
      have hlow : aLow.eval t x = a.eval t x - aHigh.eval t x := by
        rw [lpProjHighSpacetime_eval, lpProjHigh_def, lpProjSpacetime_eval]; ring
      simp [Q1, hlow]; ring
    rw [hsub, sub_pow_sub_eq_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i hi ↦ ?_).trans_eq
      (Finset.sum_mul _ _ _).symm)
    rw [Finset.mem_Icc] at hi
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_pow]
    have hi_pow : (stageLam q N ^ (-2 : ℝ)) ^ i ≤ stageLam q N ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlamP.le]
      exact Real.rpow_le_rpow_of_exponent_le hlam1 (by
        have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi.1
        nlinarith)
    calc (Nat.choose k i : ℝ) * |a.eval t x| ^ (k - i) * |aHigh.eval t x| ^ i
        ≤ (Nat.choose k i : ℝ) * Ma ^ (k - i) * (CaH * stageLam q N ^ (-2 : ℝ)) ^ i :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (ha_sup t ht x) _)
            (by positivity)) (pow_le_pow_left₀ (abs_nonneg _) haH i) (by positivity) (by positivity)
      _ = (Nat.choose k i : ℝ) * Ma ^ (k - i) * CaH ^ i * (stageLam q N ^ (-2 : ℝ)) ^ i := by
          rw [mul_pow]; ring
      _ ≤ (Nat.choose k i : ℝ) * Ma ^ (k - i) * CaH ^ i * stageLam q N ^ (-2 : ℝ) :=
          mul_le_mul_of_nonneg_left hi_pow (by positivity)
  let α : ℝ := (1 - epsParam (q + 1)) / (k : ℝ)
  have hkα : (k : ℝ) * α = 1 - epsParam (q + 1) := by
    dsimp [α]; exact mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (by omega))
  have hρ_bd : ∀ x : UnitCircle, |ρ.eval x| ≤ Cρ * stageLam q N ^ α := fun x ↦ by
    have h1 := hρ_sup (stageMu_le_stageLam q N) (one_le_stageMu q N) x
    rwa [stageLam_div_stageMu q N, ← Real.rpow_mul hlamP.le, mul_one_div] at h1
  have hQ2_bd : ∀ x : UnitCircle, |Q2.eval x| ≤ CQ2 * stageLam q N ^ (-3 : ℝ) := fun x ↦ by
    have hρH : |lpProjHigh (stageNu q N) ρ.eval x| ≤ CρH * stageLam q N ^ (α - 4) := by
      have h1 := (lpProjHigh_intermittentSlab_le k q x).trans
        (hρH_bd (stageMu_le_stageLam q N) (two_le_stageLam q hN1) (one_le_stageMu q N))
      refine h1.trans_eq ?_
      rw [stageLam_div_stageMu q N, ← Real.rpow_mul hlamP.le, mul_one_div,
        ← stageLam_rpow_epsParam q N, ← Real.rpow_mul hlamP.le, mul_assoc,
        ← Real.rpow_add hlamP]
      congr 2; dsimp [α]; linarith [hM_full]
    have hsub : Q2.eval x = (ρ.eval x - lpProjHigh (stageNu q N) ρ.eval x) ^ k - ρ.eval x ^ k := by
      induction x using QuotientAddGroup.induction_on with
      | H r =>
        rw [SmoothPeriodicFun.eval_coe]; dsimp only [Q2]
        rw [← ρLow.eval_coe, lpProjSmooth_eval, lpProjHigh_def, ← ρ.eval_coe, sub_sub_cancel]
    rw [hsub, sub_pow_sub_eq_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i hi ↦ ?_).trans_eq
      (Finset.sum_mul _ _ _).symm)
    rw [Finset.mem_Icc] at hi
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_pow]
    have hexp : ((k - i : ℕ) : ℝ) * α + (i : ℝ) * (α - 4) ≤ -3 := by
      rw [Nat.cast_sub hi.2]
      have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi.1
      have heps : 0 < epsParam (q + 1) := epsParam_pos (q + 1)
      nlinarith [hkα]
    calc (Nat.choose k i : ℝ) * |ρ.eval x| ^ (k - i) * |lpProjHigh (stageNu q N) ρ.eval x| ^ i
        ≤ (Nat.choose k i : ℝ) * (Cρ * stageLam q N ^ α) ^ (k - i) *
            (CρH * stageLam q N ^ (α - 4)) ^ i :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hρ_bd x) _)
            (by positivity)) (pow_le_pow_left₀ (abs_nonneg _) hρH i) (by positivity) (by positivity)
      _ = (Nat.choose k i : ℝ) * Cρ ^ (k - i) * CρH ^ i *
            stageLam q N ^ (((k - i : ℕ) : ℝ) * α + (i : ℝ) * (α - 4)) := by
          rw [mul_pow, mul_pow, ← Real.rpow_natCast (stageLam q N ^ α),
            ← Real.rpow_natCast (stageLam q N ^ (α - 4)), ← Real.rpow_mul hlamP.le,
            ← Real.rpow_mul hlamP.le, Real.rpow_add hlamP]; ring
      _ ≤ (Nat.choose k i : ℝ) * Cρ ^ (k - i) * CρH ^ i * stageLam q N ^ (-3 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlam1 hexp) (by positivity)
  have hR_sup : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : UnitCircle,
      |Rrem.eval t x| ≤ (Cρ ^ k * CQ1 + Ma ^ k * CQ2 + CQ1 * CQ2) * stageLam q N ^ (-1 : ℝ) := by
    intro t ht x
    have hR_ev : Rrem.eval t x =
        (ρ.eval x ^ k * Q1.eval t x + a.eval t x ^ k * Q2.eval x +
          Q1.eval t x * Q2.eval x) * h t ^ k := by
      induction x using QuotientAddGroup.induction_on with
      | H r =>
        rw [SmoothSpacetimeFun.eval_coe, SmoothPeriodicFun.eval_coe, SmoothSpacetimeFun.eval_coe,
          SmoothSpacetimeFun.eval_coe, SmoothPeriodicFun.eval_coe]
    rw [hR_ev, abs_mul, abs_pow, abs_of_nonneg (hh01 t ht).1, add_mul, add_mul]
    have hh_le : h t ^ k ≤ 1 := pow_le_one₀ (hh01 t ht).1 (hh01 t ht).2
    refine (mul_le_of_le_one_right (abs_nonneg _) hh_le).trans <|
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul, abs_pow]
      calc |ρ.eval x| ^ k * |Q1.eval t x|
          ≤ (Cρ * stageLam q N ^ α) ^ k * (CQ1 * stageLam q N ^ (-2 : ℝ)) :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hρ_bd x) k) (hQ1_bd t ht x)
              (abs_nonneg _) (by positivity)
        _ = Cρ ^ k * CQ1 * stageLam q N ^ ((1 - epsParam (q + 1)) + (-2 : ℝ)) := by
            rw [mul_pow, ← Real.rpow_natCast (stageLam q N ^ α), ← Real.rpow_mul hlamP.le,
              mul_comm α (k : ℝ), hkα, Real.rpow_add hlamP]; ring
        _ ≤ Cρ ^ k * CQ1 * stageLam q N ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlam1
              (by linarith [epsParam_pos (q + 1)])) (by positivity)
    · rw [abs_mul, abs_pow]
      calc |a.eval t x| ^ k * |Q2.eval x|
          ≤ Ma ^ k * (CQ2 * stageLam q N ^ (-3 : ℝ)) :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (ha_sup t ht x) k) (hQ2_bd x)
              (abs_nonneg _) (by positivity)
        _ = Ma ^ k * CQ2 * stageLam q N ^ (-3 : ℝ) := by ring
        _ ≤ Ma ^ k * CQ2 * stageLam q N ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hlam1 (by norm_num)) (by positivity)
    · rw [abs_mul]
      calc |Q1.eval t x| * |Q2.eval x|
          ≤ (CQ1 * stageLam q N ^ (-2 : ℝ)) * (CQ2 * stageLam q N ^ (-3 : ℝ)) :=
            mul_le_mul (hQ1_bd t ht x) (hQ2_bd x) (abs_nonneg _) (by positivity)
        _ = CQ1 * CQ2 * stageLam q N ^ (-5 : ℝ) := by
            rw [show (CQ1 * stageLam q N ^ (-2 : ℝ)) * (CQ2 * stageLam q N ^ (-3 : ℝ)) =
                CQ1 * CQ2 * (stageLam q N ^ (-2 : ℝ) * stageLam q N ^ (-3 : ℝ)) by ring,
              ← Real.rpow_add hlamP]; norm_num
        _ ≤ CQ1 * CQ2 * stageLam q N ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hlam1 (by norm_num)) (by positivity)
  have hterm2 : dotWienerSTNorm (-s) Rrem.toTimeCoeff < η / 2 := by
    have hbd := dotWienerSTNorm_le_const_mul_sup hs (by positivity) hR_sup
    rw [← mul_assoc] at hbd
    exact hbd.trans_lt (hL2 _ (lt_of_le_of_lt (le_max_right L1 L2) hlam_gt))
  linarith [hsplit]

/-! ### 5. Temporal Error Estimate (L2331–2428) -/

/-- Temporal error bound in $\dot{\mathbb{A}}^{-s}_{x,t}$ for `s > 0` (L2331–2416). -/
theorem tempError_dotWienerST_le (k q : ℕ) {s β Ch : ℝ} (hs : 0 < s) (hCh : 0 ≤ Ch)
    (a : SmoothSpacetimeFun) :
    ∃ C > 0, ∀ (N : ℕ) (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |h t| ≤ 1) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |deriv h t| ≤ Ch * stageLam q N ^ β) →
      dotWienerSTNorm (-s) (tempError (stageAntideriv k q N a h hh)).toTimeCoeff ≤
        C * (1 + stageLam q N ^ β) *
          stageLam q N ^ (-(1 - epsParam (q + 1)) * (1 - (1 : ℝ) / (k : ℝ))) := by
  obtain ⟨Ma, hMa, ha_sup⟩ := a.exists_sup_bound
  obtain ⟨Mdt, hMdt, hadt_sup⟩ := a.dtFun.exists_sup_bound
  obtain ⟨C₀, hC₀, hslab⟩ := intermittentSlab_eLpNorm_le k
  have hsum : Summable fun ξ : ℤ ↦ if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (-(s + 1)) :=
    summable_abs_int_rpow_neg (by linarith)
  let Ss1 : ℝ := ∑' ξ : ℤ, if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (-(s + 1))
  have hSs1 : 0 ≤ Ss1 := tsum_nonneg fun _ ↦ by split_ifs <;> positivity
  let K : ℝ := (Ss1 / (2 * Real.pi)) * (lpKernelBound ^ 2 * C₀ * (Mdt + Ma * Ch))
  refine ⟨max K 1, by positivity, fun N h hh hsup hderiv ↦ ?_⟩
  have hlamP : 0 < stageLam q N := stageLam_pos q N
  have hKp : 0 < lpKernelBound := lpKernelBound_pos
  let ρ := intermittentSlab k (stageLam q N) (stageMu q N)
    (stageMu_le_stageLam q N) (one_le_stageMu q N)
  let w := stageIncrement k q N a h hh
  let E_T := tempError (stageAntideriv k q N a h hh)
  have hρ_L1 : ∫ x : UnitCircle, |lpProj (stageNu q N) ρ.eval x| ∂circleMeasure ≤
      lpKernelBound * C₀ *
        stageLam q N ^ (-(1 - epsParam (q + 1)) * (1 - (1 : ℝ) / (k : ℝ))) := by
    have hlp := lpProj_eLpNorm_le_bound (stageNu_pos q N) (p := 1) le_rfl
      ρ.continuous_eval.aestronglyMeasurable
    have hsl := hslab (stageMu_le_stageLam q N) (one_le_stageMu q N) (p := 1) le_rfl
    rw [ENNReal.toReal_one, div_one, stageLam_div_stageMu q N, ← Real.rpow_mul hlamP.le] at hsl
    have hcomb := hlp.trans (mul_le_mul_right hsl _)
    rw [← ENNReal.ofReal_mul hKp.le] at hcomb
    have hint : Integrable (lpProj (stageNu q N) ρ.eval) circleMeasure :=
      (continuous_lpProj _ _).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hint] at hcomb
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hcomb
    simpa only [Real.norm_eq_abs, show (1 - epsParam (q + 1)) * ((1 : ℝ) / (k : ℝ) - 1) =
      -(1 - epsParam (q + 1)) * (1 - (1 : ℝ) / (k : ℝ)) by ring, mul_assoc] using hreal
  let B : ℝ := lpKernelBound ^ 2 * C₀ * (Mdt + Ma * Ch) * (1 + stageLam q N ^ β) *
    stageLam q N ^ (-(1 - epsParam (q + 1)) * (1 - (1 : ℝ) / (k : ℝ)))
  have hB : 0 ≤ B := by positivity
  have hdt_L1 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∫ x : UnitCircle, |w.dt t x| ∂circleMeasure ≤ B := fun t ht ↦ by
    have hpt : ∀ x : UnitCircle, |w.dt t x| ≤
        lpKernelBound * (Mdt + Ma * Ch) * (1 + stageLam q N ^ β) *
          |lpProj (stageNu q N) ρ.eval x| := fun x ↦ by
      dsimp only [w]; rw [stageIncrement_def, buildIncrement_dt]
      have ha1 : |(lpProjSpacetime (stageMuSqrt q N : ℝ) a.dtFun).eval t x| ≤
          lpKernelBound * Mdt := by
        rw [lpProjSpacetime_eval]
        exact lpProj_sup_le (stageMuSqrt_pos q N) (integrable_eval_slice a.dtFun t) hMdt
          (hadt_sup t ht) x
      have ha2 : |(lpProjSpacetime (stageMuSqrt q N : ℝ) a).eval t x| ≤ lpKernelBound * Ma := by
        rw [lpProjSpacetime_eval]
        exact lpProj_sup_le (stageMuSqrt_pos q N) (integrable_eval_slice a t) hMa (ha_sup t ht) x
      have hterm_a : |(lpProjSpacetime (stageMuSqrt q N : ℝ) a.dtFun).eval t x *
          lpProj (stageNu q N) ρ.eval x * h t| ≤
          lpKernelBound * Mdt * |lpProj (stageNu q N) ρ.eval x| := by
        rw [abs_mul, abs_mul]
        calc |(lpProjSpacetime (stageMuSqrt q N : ℝ) a.dtFun).eval t x| *
                |lpProj (stageNu q N) ρ.eval x| * |h t|
            ≤ (lpKernelBound * Mdt) * |lpProj (stageNu q N) ρ.eval x| * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right ha1 (abs_nonneg _)) (hsup t ht)
                (abs_nonneg _) (by positivity)
          _ = lpKernelBound * Mdt * |lpProj (stageNu q N) ρ.eval x| := by ring
      have hterm_b : |(lpProjSpacetime (stageMuSqrt q N : ℝ) a).eval t x *
          lpProj (stageNu q N) ρ.eval x * deriv h t| ≤
          lpKernelBound * Ma * (Ch * stageLam q N ^ β) * |lpProj (stageNu q N) ρ.eval x| := by
        rw [abs_mul, abs_mul]
        calc |(lpProjSpacetime (stageMuSqrt q N : ℝ) a).eval t x| *
                |lpProj (stageNu q N) ρ.eval x| * |deriv h t|
            ≤ (lpKernelBound * Ma) * |lpProj (stageNu q N) ρ.eval x| *
                (Ch * stageLam q N ^ β) :=
              mul_le_mul (mul_le_mul_of_nonneg_right ha2 (abs_nonneg _)) (hderiv t ht)
                (abs_nonneg _) (by positivity)
          _ = lpKernelBound * Ma * (Ch * stageLam q N ^ β) * |lpProj (stageNu q N) ρ.eval x| := by
              ring
      refine (abs_add_le _ _).trans ((add_le_add hterm_a hterm_b).trans ?_)
      have hcomb : lpKernelBound * Mdt + lpKernelBound * Ma * (Ch * stageLam q N ^ β) ≤
          lpKernelBound * (Mdt + Ma * Ch) * (1 + stageLam q N ^ β) := by
        have hβnn : 0 ≤ stageLam q N ^ β := Real.rpow_nonneg hlamP.le β
        nlinarith [mul_nonneg hKp.le hMdt, mul_nonneg (mul_nonneg hKp.le hMa) hCh]
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hcomb (abs_nonneg _)
    calc ∫ x : UnitCircle, |w.dt t x| ∂circleMeasure
        ≤ ∫ x : UnitCircle, (lpKernelBound * (Mdt + Ma * Ch) * (1 + stageLam q N ^ β) *
            |lpProj (stageNu q N) ρ.eval x|) ∂circleMeasure :=
          integral_mono (by rw [← w.dtFun_eval]; exact (continuous_eval_slice w.dtFun t).abs
              |>.integrable_of_hasCompactSupport (.of_compactSpace _))
            (((continuous_lpProj _ _).abs.integrable_of_hasCompactSupport (.of_compactSpace _))
              |>.const_mul _) hpt
      _ = lpKernelBound * (Mdt + Ma * Ch) * (1 + stageLam q N ^ β) *
            ∫ x : UnitCircle, |lpProj (stageNu q N) ρ.eval x| ∂circleMeasure :=
          integral_const_mul _ _
      _ ≤ lpKernelBound * (Mdt + Ma * Ch) * (1 + stageLam q N ^ β) *
            (lpKernelBound * C₀ *
              stageLam q N ^ (-(1 - epsParam (q + 1)) * (1 - (1 : ℝ) / (k : ℝ)))) :=
          mul_le_mul_of_nonneg_left hρ_L1 (by positivity)
      _ = B := by dsimp [B]; ring
  have hterm : ∀ ξ : ℤ, (if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (-s) * ‖E_T.toTimeCoeff ξ‖) ≤
      (B / (2 * Real.pi)) * (if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (-(s + 1))) := fun ξ ↦ by
    split_ifs with hξ
    · simp
    · have hξpos : (0 : ℝ) < |(ξ : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hξ)
      have hbd_ξ : ‖E_T.toTimeCoeff ξ‖ ≤ B / (2 * Real.pi * |(ξ : ℝ)|) := by
        refine (ContinuousMap.norm_le _ (by positivity)).2 fun t ↦ ?_
        dsimp only [E_T]
        rw [SmoothSpacetimeFun.toTimeCoeff_apply, tempError_def, SmoothSpacetimeFun.dtFun_eval,
          realFourierCoeff_stageAntideriv_dt k q N a h hh t.1 hξ, norm_div,
          show ‖(2 * (Real.pi : ℂ) * I * (ξ : ℂ))‖ = 2 * Real.pi * |(ξ : ℝ)| by
            simp [abs_of_pos Real.pi_pos]]
        exact div_le_div_of_nonneg_right
          ((norm_realFourierCoeff_le (w.dt t.1) ξ).trans (hdt_L1 t.1 t.2)) (by positivity)
      calc |(ξ : ℝ)| ^ (-s) * ‖E_T.toTimeCoeff ξ‖
          ≤ |(ξ : ℝ)| ^ (-s) * (B / (2 * Real.pi * |(ξ : ℝ)|)) :=
            mul_le_mul_of_nonneg_left hbd_ξ (by positivity)
        _ = (B / (2 * Real.pi)) * (|(ξ : ℝ)| ^ (-s) * |(ξ : ℝ)| ^ (-1 : ℝ)) := by
            rw [Real.rpow_neg_one]; ring
        _ = (B / (2 * Real.pi)) * |(ξ : ℝ)| ^ (-(s + 1)) := by
            rw [← Real.rpow_add hξpos]; congr 2; ring
  have hle := ((memDotWienerST_def (-s) E_T.toTimeCoeff).1 (E_T.memDotWienerST (-s))).tsum_le_tsum
    hterm (hsum.mul_left _)
  rw [tsum_mul_left] at hle
  calc dotWienerSTNorm (-s) E_T.toTimeCoeff
      ≤ (B / (2 * Real.pi)) * Ss1 := by rw [dotWienerSTNorm_def]; exact hle
    _ = K * (1 + stageLam q N ^ β) *
          stageLam q N ^ (-(1 - epsParam (q + 1)) * (1 - (1 : ℝ) / (k : ℝ))) := by
        dsimp [K, B]; ring
    _ ≤ max K 1 * (1 + stageLam q N ^ β) *
          stageLam q N ^ (-(1 - epsParam (q + 1)) * (1 - (1 : ℝ) / (k : ℝ))) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)

/-- Threshold `N₀` making the temporal error arbitrarily small in $\dot{\mathbb{A}}^{-s}_{x,t}$
for `k ≥ 2`, `s > 0`, and `0 < β < (1 / 16) * (1 - 1 / k)` (`\eqref{eq:ET-decay}`,
L2417–2422). -/
theorem exists_N_tempError_small {k : ℕ} (hk : 2 ≤ k) (q : ℕ) {s β Ch : ℝ} (hs : 0 < s)
    (hβ : 0 < β) (hβ_lt : β < (1 / 16 : ℝ) * (1 - (1 : ℝ) / (k : ℝ))) (hCh : 0 ≤ Ch)
    (a : SmoothSpacetimeFun) {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |h t| ≤ 1) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |deriv h t| ≤ Ch * stageLam q N ^ β) →
      dotWienerSTNorm (-s) (tempError (stageAntideriv k q N a h hh)).toTimeCoeff < η := by
  obtain ⟨C, hC, hbd⟩ := tempError_dotWienerST_le k q (β := β) hs hCh a
  have hk_pos : (0 : ℝ) < 1 - (1 : ℝ) / (k : ℝ) := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hinv : (1 : ℝ) / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk2
    linarith
  have hθ : β - (1 - epsParam (q + 1)) * (1 - (1 : ℝ) / (k : ℝ)) < 0 := by
    have hhalf := half_le_one_sub_epsParam_succ q
    nlinarith
  obtain ⟨L, _, hL⟩ := rpow_neg_lt_of_base_gt (B := 2 * C) (by positivity) hθ hη
  obtain ⟨N₀, hN₀⟩ := exists_N_stageLam_gt q L
  refine ⟨N₀, fun N hN h hh hsup hderiv ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ stageLam q N ^ β := Real.one_le_rpow (one_le_stageLam q N) hβ.le
  calc dotWienerSTNorm (-s) (tempError (stageAntideriv k q N a h hh)).toTimeCoeff
      ≤ C * (1 + stageLam q N ^ β) *
          stageLam q N ^ (-(1 - epsParam (q + 1)) * (1 - (1 : ℝ) / (k : ℝ))) :=
        hbd N h hh hsup hderiv
    _ ≤ C * (2 * stageLam q N ^ β) *
          stageLam q N ^ (-(1 - epsParam (q + 1)) * (1 - (1 : ℝ) / (k : ℝ))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC.le)
          (Real.rpow_nonneg (stageLam_pos q N).le _)
    _ = (2 * C) * stageLam q N ^ (β - (1 - epsParam (q + 1)) * (1 - (1 : ℝ) / (k : ℝ))) := by
        rw [show C * (2 * stageLam q N ^ β) *
            stageLam q N ^ (-(1 - epsParam (q + 1)) * (1 - (1 : ℝ) / (k : ℝ))) =
            (2 * C) * (stageLam q N ^ β *
              stageLam q N ^ (-(1 - epsParam (q + 1)) * (1 - (1 : ℝ) / (k : ℝ)))) by ring,
          ← Real.rpow_add (stageLam_pos q N)]; congr 2; ring
    _ < η := hL _ (hN₀ N hN)

/-! ### 6. Combined Item 4 Closure (L2424–2428, Sections 6.2–6.3) -/

/-- Combined Item 4 threshold for any odd dispersive symbol `ℓ` of order `r ≥ 0` and any `s > r + 1`
(L2424–2428). -/
theorem exists_N_nextErrorDispersive_small {k : ℕ} (hk : 2 ≤ k) {σ : ℝ} (hσ : σ ^ 2 = 1)
    {ℓ : ℤ → ℝ} (hodd : ∀ ξ, ℓ (-ξ) = -ℓ ξ) {r Cℓ s β Ch : ℝ} (hr : 0 ≤ r) (hCℓ : 0 ≤ Cℓ)
    (hs : r + 1 < s) (hbound : ∀ ξ : ℤ, ξ ≠ 0 → |ℓ ξ / (ξ : ℝ)| ≤ Cℓ * |(ξ : ℝ)| ^ r)
    (hβ : 0 < β) (hβ_lt : β < (1 / 16 : ℝ) * (1 - (1 : ℝ) / (k : ℝ))) (hCh : 0 ≤ Ch) (q : ℕ)
    (u E : SmoothSpacetimeFun) (A : ℝ) (hA : ∀ t x, 0 < A - σ * E.liftFun t x)
    {η : ℝ} (hη : 0 < η) :
    let a := amplitudeFun k σ A E hA
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h t ∧ h t ≤ 1) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, E.eval t ≠ 0 → h t = 1) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |deriv h t| ≤ Ch * stageLam q N ^ β) →
      dotWienerSTNorm (-s)
          (nextErrorDispersive k σ ℓ (stageIncrementFreqBox q N) u E
            (stageIncrement k q N a h hh)
            (stageAntideriv k q N a h hh)).toTimeCoeff < η := by
  intro a
  have hη4 : 0 < η / 4 := by positivity
  obtain ⟨N₁, hN₁⟩ := exists_N_oscError_small hk hσ (by linarith : 1 < s) q E A hA hη4
  obtain ⟨N₂, hN₂⟩ := exists_N_nashError_small hk σ (by linarith : 1 < s) q u a hη4
  obtain ⟨N₃, hN₃⟩ := exists_N_dispErrorSymbol_small hk q hodd hCℓ hs hbound a hη4
  obtain ⟨N₄, hN₄⟩ := exists_N_tempError_small hk q (by linarith : 0 < s) hβ hβ_lt hCh a hη4
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun N hN h hh hh01 hh_supp hderiv ↦ ?_⟩
  have hsup : ∀ t ∈ Set.Icc (0 : ℝ) 1, |h t| ≤ 1 := fun t ht ↦ by
    rw [abs_of_nonneg (hh01 t ht).1]; exact (hh01 t ht).2
  let w := stageIncrement k q N a h hh
  let v := stageAntideriv k q N a h hh
  let EO := oscError k σ E w
  let EN := nashError k σ u w
  let ED := dispErrorSymbol ℓ w (stageIncrementFreqBox q N)
  let ET := tempError v
  have htri : dotWienerSTNorm (-s) (nextErrorDispersive k σ ℓ (stageIncrementFreqBox q N) u E w
        v).toTimeCoeff ≤
      dotWienerSTNorm (-s) EO.toTimeCoeff + dotWienerSTNorm (-s) EN.toTimeCoeff +
        dotWienerSTNorm (-s) ED.toTimeCoeff + dotWienerSTNorm (-s) ET.toTimeCoeff := by
    rw [nextErrorDispersive_def, SmoothSpacetimeFun.toTimeCoeff_add,
      SmoothSpacetimeFun.toTimeCoeff_add, SmoothSpacetimeFun.toTimeCoeff_add]
    have h1 := dotWienerSTNorm_add_le (((EO.add EN).add ED).memDotWienerST (-s))
      (ET.memDotWienerST (-s))
    have h2 := dotWienerSTNorm_add_le ((EO.add EN).memDotWienerST (-s)) (ED.memDotWienerST (-s))
    have h3 := dotWienerSTNorm_add_le (EO.memDotWienerST (-s)) (EN.memDotWienerST (-s))
    rw [SmoothSpacetimeFun.toTimeCoeff_add, SmoothSpacetimeFun.toTimeCoeff_add] at h1
    rw [SmoothSpacetimeFun.toTimeCoeff_add] at h2
    linarith
  have hO := hN₁ N ((le_max_left N₁ N₂).trans ((le_max_left _ _).trans hN)) h hh hh01 hh_supp
  have hN' := hN₂ N ((le_max_right N₁ N₂).trans ((le_max_left _ _).trans hN)) h hh hsup
  have hD := hN₃ N ((le_max_left N₃ N₄).trans ((le_max_right _ _).trans hN)) h hh hsup
  have hT := hN₄ N ((le_max_right N₃ N₄).trans ((le_max_right _ _).trans hN)) h hh hsup hderiv
  linarith

/-- Combined Item 4 threshold for periodic $k$-gKdV (`s > 3`, L2424–2428). -/
theorem exists_N_nextError_small {k : ℕ} (hk : 2 ≤ k) {σ : ℝ} (hσ : σ ^ 2 = 1) {s β Ch : ℝ}
    (hs : 3 < s) (hβ : 0 < β) (hβ_lt : β < (1 / 16 : ℝ) * (1 - (1 : ℝ) / (k : ℝ)))
    (hCh : 0 ≤ Ch) (q : ℕ) (u E : SmoothSpacetimeFun) (A : ℝ)
    (hA : ∀ t x, 0 < A - σ * E.liftFun t x) {η : ℝ} (hη : 0 < η) :
    let a := amplitudeFun k σ A E hA
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h),
        (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ h t ∧ h t ≤ 1) →
        (∀ t ∈ Icc (0 : ℝ) 1, E.eval t ≠ 0 → h t = 1) →
        (∀ t ∈ Icc (0 : ℝ) 1, |deriv h t| ≤ Ch * stageLam q N ^ β) →
        dotWienerSTNorm (-s)
            (nextError k σ u E (stageIncrement k q N a h hh)
              (stageAntideriv k q N a h hh)).toTimeCoeff < η := by
  intro a
  obtain ⟨N₀, hN₀⟩ := exists_N_nextErrorDispersive_small hk hσ gkdvSymbol_odd (r := 2)
    (Cℓ := (2 * Real.pi) ^ 3) (s := s) (by norm_num) (by positivity) (by linarith)
    gkdvSymbol_div_bound hβ hβ_lt hCh q u E A hA hη
  refine ⟨N₀, fun N hN h hh hh01 hh_supp hderiv ↦ ?_⟩
  rw [← nextErrorDispersive_eq_nextError_gkdv k σ (stageIncrementFreqBox q N) u E
    (stageIncrement k q N a h hh) (stageAntideriv k q N a h hh)
    (fun t _ hnot ↦ stageIncrement_coeff_eq_zero_of_notMem_freqBox k q N a h hh t hnot)]
  exact hN₀ N hN h hh hh01 hh_supp hderiv

/-- Exact Item 4 bound `dotWienerSTNorm (-s) E_{q+1} < 2 ^ (-(q + 1) - 200)` for any odd
dispersive symbol `ℓ` of order `r ≥ 0` with `s > r + 1`. -/
theorem exists_N_nextErrorDispersive_item4 {k : ℕ} (hk : 2 ≤ k) {σ : ℝ} (hσ : σ ^ 2 = 1)
    {ℓ : ℤ → ℝ} (hodd : ∀ ξ, ℓ (-ξ) = -ℓ ξ) {r Cℓ s β Ch : ℝ} (hr : 0 ≤ r) (hCℓ : 0 ≤ Cℓ)
    (hs : r + 1 < s) (hbound : ∀ ξ : ℤ, ξ ≠ 0 → |ℓ ξ / (ξ : ℝ)| ≤ Cℓ * |(ξ : ℝ)| ^ r)
    (hβ : 0 < β) (hβ_lt : β < (1 / 16 : ℝ) * (1 - (1 : ℝ) / (k : ℝ))) (hCh : 0 ≤ Ch) (q : ℕ)
    (u E : SmoothSpacetimeFun) (A : ℝ) (hA : ∀ t x, 0 < A - σ * E.liftFun t x) :
    let a := amplitudeFun k σ A E hA
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h t ∧ h t ≤ 1) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, E.eval t ≠ 0 → h t = 1) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |deriv h t| ≤ Ch * stageLam q N ^ β) →
      dotWienerSTNorm (-s)
          (nextErrorDispersive k σ ℓ (stageIncrementFreqBox q N) u E
            (stageIncrement k q N a h hh)
            (stageAntideriv k q N a h hh)).toTimeCoeff <
        (2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ) - 200) :=
  exists_N_nextErrorDispersive_small hk hσ hodd hr hCℓ hs hbound hβ hβ_lt hCh q u E A hA
    (zpow_pos zero_lt_two _)

/-- Exact Item 4 bound `dotWienerSTNorm (-s) E_{q+1} < 2 ^ (-(q + 1) - 200)` for periodic
$k$-gKdV (`s > 3`, L2424–2428). -/
theorem exists_N_nextError_item4 {k : ℕ} (hk : 2 ≤ k) {σ : ℝ} (hσ : σ ^ 2 = 1) {s β Ch : ℝ}
    (hs : 3 < s) (hβ : 0 < β) (hβ_lt : β < (1 / 16 : ℝ) * (1 - (1 : ℝ) / (k : ℝ)))
    (hCh : 0 ≤ Ch) (q : ℕ) (u E : SmoothSpacetimeFun) (A : ℝ)
    (hA : ∀ t x, 0 < A - σ * E.liftFun t x) :
    let a := amplitudeFun k σ A E hA
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h),
        (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ h t ∧ h t ≤ 1) →
        (∀ t ∈ Icc (0 : ℝ) 1, E.eval t ≠ 0 → h t = 1) →
        (∀ t ∈ Icc (0 : ℝ) 1, |deriv h t| ≤ Ch * stageLam q N ^ β) →
        dotWienerSTNorm (-s)
            (nextError k σ u E (stageIncrement k q N a h hh)
              (stageAntideriv k q N a h hh)).toTimeCoeff <
          (2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ) - 200) :=
  exists_N_nextError_small hk hσ hs hβ hβ_lt hCh q u E A hA (zpow_pos zero_lt_two _)

end Papers.arxiv_2606_06916
