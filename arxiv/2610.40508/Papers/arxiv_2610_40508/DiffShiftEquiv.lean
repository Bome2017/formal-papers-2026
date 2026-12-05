module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Lakshmi Lavanya, "Differentiation and
   Shift Property Characterisations of the Group Fourier Transform on the Heisenberg Group",
   arXiv:2610.40508, https://arxiv.org/abs/2610.40508. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_40508.KernelRep

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Equivalence of Differentiation and Shift Properties on $\mathbb{H}^n$

Formalizes Section 6 (`\label{sec:furtherdisc}`, `\label{prop:equiv}`) of R. Lakshmi Lavanya,
*Differentiation and Shift Property Characterisations of the Group Fourier Transform on the
Heisenberg Group* (`arXiv:2610.40508`): strong $L^1$-differentiability of right translations on
$\mathcal{S}(\mathbb{H}^n)$ and equivalence of the Heisenberg differentiation and shift
properties.

## Main declarations

- `rightTransSchwartz`, `schwartzToL1_rightTransSchwartz`, `vecX_rightTransSchwartz`,
  `vecY_rightTransSchwartz`: right translation on $\mathcal{S}(\mathbb{H}^n)$ and its
  commutation with left-invariant vector fields $X_j, Y_j$.
- `hasDerivAt_rightTrans_horizRe`, `hasDerivAt_rightTrans_horizIm`: strong
  $L^1$-differentiability of $s \mapsto R_{(se_j, 0)}f$ and $s \mapsto R_{(ise_j, 0)}f$ on
  $\mathcal{S}(\mathbb{H}^n)$.
- `expIQSchwartz`, `expSPSchwartz`, `hasDerivAt_expIQ_at`, `hasDerivAt_expSP_at`: Schwartz-space
  actions and strong $L^2$-derivatives of $e^{ir Q_j}$ and $e^{r P_j}$.
- `heisenbergDiffProp_iff_shiftProp`: equivalence of the Heisenberg differentiation and shift
  properties (`\label{prop:equiv}`).

## Source correspondence

- `Diiferentiation_and_Shift_Characterisations.tex`, Section 6 (`\label{sec:furtherdisc}`,
  `\label{prop:equiv}`, lines 978--1046).

-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace LineDeriv SchwartzMap

namespace Papers.arxiv_2610_40508

section Equivalence

variable {n : ℕ}

/-- Linear shear part
$(z, t) \mapsto (z, t + \tfrac{1}{2}\mathrm{Im}\langle h_{\mathrm{horiz}}, z\rangle)$
of right multiplication by $h$ on $\mathbb{C}^n \times \mathbb{R}$. -/
def rightMulLinear (h : HeisenbergHn n) :
    (EuclideanSpace ℂ (Fin n) × ℝ) →L[ℝ] (EuclideanSpace ℂ (Fin n) × ℝ) where
  toFun zt := (zt.1, zt.2 + (1 / 2 : ℝ) * (inner ℂ h.horiz zt.1).im)
  map_add' x y := by
    ext k
    · rfl
    · simp only [Prod.fst_add, Prod.snd_add, inner_add_right, Complex.add_im]; ring
  map_smul' c x := by
    ext k
    · rfl
    · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul]
      rw [← Complex.coe_smul, inner_smul_right, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
  cont := continuous_fst.prodMk
    (continuous_snd.add (continuous_const.mul
      (Complex.continuous_im.comp (continuous_const.inner continuous_fst))))

/-- Continuous linear equivalence for the linear shear part of right multiplication by $h$. -/
def rightMulLinearEquiv (h : HeisenbergHn n) :
    (EuclideanSpace ℂ (Fin n) × ℝ) ≃L[ℝ] (EuclideanSpace ℂ (Fin n) × ℝ) where
  toFun := rightMulLinear h
  map_add' := (rightMulLinear h).map_add
  map_smul' := (rightMulLinear h).map_smul
  invFun := rightMulLinear h⁻¹
  left_inv zt := by
    ext k
    · rfl
    · simp [rightMulLinear, inner_neg_left]
  right_inv zt := by
    ext k
    · rfl
    · simp [rightMulLinear, inner_neg_left]
  continuous_toFun := (rightMulLinear h).continuous
  continuous_invFun := (rightMulLinear h⁻¹).continuous

/-- Right translation operator $R_h$ on $\mathcal{S}(\mathbb{H}^n)$ as a continuous linear map. -/
def rightTransSchwartz (h : HeisenbergHn n) : SchwartzHn n →L[ℂ] SchwartzHn n :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (rightMulLinearEquiv h)).comp
    (SchwartzMap.compSubConstCLM ℂ (-HeisenbergHn.toProd n h))

@[simp] theorem rightTransSchwartz_apply (h : HeisenbergHn n) (f : SchwartzHn n)
    (zt : EuclideanSpace ℂ (Fin n) × ℝ) :
    rightTransSchwartz h f zt =
      f (HeisenbergHn.toProd n ((HeisenbergHn.toProd n).symm zt * h)) := by
  simp only [rightTransSchwartz, ContinuousLinearMap.comp_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, SchwartzMap.compSubConstCLM_apply,
    Function.comp_apply, sub_neg_eq_add]
  congr 1
  ext k
  · rfl
  · simp [rightMulLinearEquiv, rightMulLinear, HeisenbergHn.mul_vert]; ring

@[simp] theorem rightTransSchwartz_one :
    rightTransSchwartz (n := n) 1 = ContinuousLinearMap.id ℂ (SchwartzHn n) := by
  ext f zt; simp [rightTransSchwartz_apply]

theorem schwartzToL1_rightTransSchwartz (h : HeisenbergHn n) (f : SchwartzHn n) :
    schwartzToL1 n (rightTransSchwartz h f) = rightTrans h (schwartzToL1 n f) := by
  apply Lp.ext
  have hqmp := (measurePreserving_mul_right n h).quasiMeasurePreserving
  filter_upwards [coeFn_schwartzToL1 (rightTransSchwartz h f),
    coeFn_rightTrans h (schwartzToL1 n f), hqmp.ae_eq_comp (coeFn_schwartzToL1 f)] with
    g h1 h2 h3
  simp only [Function.comp_apply] at h3
  rw [h1, h2, h3, rightTransSchwartz_apply, (HeisenbergHn.toProd n).symm_apply_apply]

private lemma horizRe_add (j : Fin n) (r s : ℝ) :
    HeisenbergHn.horizRe (n := n) j (r + s) =
      HeisenbergHn.horizRe j r * HeisenbergHn.horizRe j s := by
  ext k
  · simp [add_smul]
  · simp [HeisenbergHn.mul_horizRe]

private lemma horizIm_add (j : Fin n) (r s : ℝ) :
    HeisenbergHn.horizIm (n := n) j (r + s) =
      HeisenbergHn.horizIm j r * HeisenbergHn.horizIm j s := by
  ext k
  · simp [add_smul]
  · simp [HeisenbergHn.mul_horizIm]

theorem vecX_rightTransSchwartz (j : Fin n) (s : ℝ) (f : SchwartzHn n) :
    vecX j (rightTransSchwartz (HeisenbergHn.horizRe j s) f) =
      rightTransSchwartz (HeisenbergHn.horizRe j s) (vecX j f) := by
  ext zt
  have hraw := rawVecX_schwartz j (rightTransSchwartz (HeisenbergHn.horizRe j s) f)
    ((HeisenbergHn.toProd n).symm zt)
  have hraw0 := rawVecX_schwartz j f ((HeisenbergHn.toProd n).symm zt * HeisenbergHn.horizRe j s)
  rw [(HeisenbergHn.toProd n).apply_symm_apply] at hraw
  rw [rightTransSchwartz_apply, ← hraw, ← hraw0, rawVecX_def, rawVecX_def]
  simp only [Function.comp_apply, rightTransSchwartz_apply,
    (HeisenbergHn.toProd n).symm_apply_apply]
  congr 1; funext r
  rw [mul_assoc, ← horizRe_add, add_comm r s, horizRe_add, ← mul_assoc]

theorem vecY_rightTransSchwartz (j : Fin n) (s : ℝ) (f : SchwartzHn n) :
    vecY j (rightTransSchwartz (HeisenbergHn.horizIm j s) f) =
      rightTransSchwartz (HeisenbergHn.horizIm j s) (vecY j f) := by
  ext zt
  have hraw := rawVecY_schwartz j (rightTransSchwartz (HeisenbergHn.horizIm j s) f)
    ((HeisenbergHn.toProd n).symm zt)
  have hraw0 := rawVecY_schwartz j f ((HeisenbergHn.toProd n).symm zt * HeisenbergHn.horizIm j s)
  rw [(HeisenbergHn.toProd n).apply_symm_apply] at hraw
  rw [rightTransSchwartz_apply, ← hraw, ← hraw0, rawVecY_def, rawVecY_def]
  simp only [Function.comp_apply, rightTransSchwartz_apply,
    (HeisenbergHn.toProd n).symm_apply_apply]
  congr 1; funext r
  rw [mul_assoc, ← horizIm_add, add_comm r s, horizIm_add, ← mul_assoc]

private lemma schwartz_slope_bound
    (v : EuclideanSpace ℂ (Fin n) × ℝ → EuclideanSpace ℂ (Fin n) × ℝ)
    (f ψ : SchwartzHn n)
    (hderiv : ∀ zt (r : ℝ), fderiv ℝ f (zt + r • v zt) (v zt) = ψ (zt + r • v zt))
    (hback : ∀ zt (r : ℝ), |r| ≤ 1 → 1 + ‖zt‖ ≤ 2 * (1 + ‖zt + r • v zt‖))
    (l : ℕ) (S : ℝ)
    (hS_bd : ∀ η, (1 + ‖η‖) ^ l * ‖ψ η‖ ≤ 2 ^ l * S)
    {r : ℝ} (hr_le : |r| ≤ 1) (hr_ne : r ≠ 0)
    (zt : EuclideanSpace ℂ (Fin n) × ℝ) :
    ‖(r : ℂ)⁻¹ * (f (zt + r • v zt) - f zt) - ψ zt‖ ≤
      ((2 ^ l + 1) * (2 ^ l * S)) * (1 + ‖zt‖) ^ (-(l : ℝ)) := by
  have hline : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ f (zt + (u * r) • v zt))
        ((r : ℂ) * ψ (zt + (t * r) • v zt)) t := fun t _ ↦ by
    convert (f.hasFDerivAt (zt + (t * r) • v zt)).comp_hasDerivAt t
      (((hasDerivAt_id t).mul_const r).smul_const (v zt) |>.const_add zt) using 1
    · rfl
    · rw [one_mul, ContinuousLinearMap.map_smul, hderiv zt (t * r), Complex.real_smul]
  have hmvt_bd : ∀ t ∈ Icc (0 : ℝ) 1, ‖(r : ℂ) * ψ (zt + (t * r) • v zt)‖ ≤
      |r| * (2 ^ l * (2 ^ l * S) * (1 + ‖zt‖) ^ (-(l : ℝ))) := fun t ht ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have htr_le : |t * r| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_mul ht.2 hr_le (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
    have htri := hback zt (t * r) htr_le
    have hpos1 : (0 : ℝ) < 1 + ‖zt‖ := by positivity
    rw [Real.rpow_neg hpos1.le, Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ (pow_pos hpos1 l), mul_comm (‖ψ _‖)]
    calc (1 + ‖zt‖) ^ l * ‖ψ (zt + (t * r) • v zt)‖
        ≤ 2 ^ l * ((1 + ‖zt + (t * r) • v zt‖) ^ l * ‖ψ (zt + (t * r) • v zt)‖) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (by rw [← mul_pow]; exact pow_le_pow_left₀ hpos1.le htri l) (norm_nonneg _)
      _ ≤ 2 ^ l * (2 ^ l * S) := mul_le_mul_of_nonneg_left (hS_bd _) (by positivity)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht ↦ (hline t ht).hasDerivWithinAt)
    (fun t ht ↦ hmvt_bd t ⟨ht.1, le_of_lt ht.2⟩)
  simp only [zero_mul, zero_smul, add_zero, one_mul] at hmvt
  have h1 : ‖(r : ℂ)⁻¹ * (f (zt + r • v zt) - f zt)‖ ≤
      2 ^ l * (2 ^ l * S) * (1 + ‖zt‖) ^ (-(l : ℝ)) := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, ← div_eq_inv_mul,
      div_le_iff₀ (abs_pos.mpr hr_ne)]; simpa [mul_comm] using hmvt
  have h2 : ‖ψ zt‖ ≤ 2 ^ l * S * (1 + ‖zt‖) ^ (-(l : ℝ)) := by
    have hpos1 : (0 : ℝ) < 1 + ‖zt‖ := by positivity
    rw [Real.rpow_neg hpos1.le, Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ (pow_pos hpos1 l), mul_comm]; exact hS_bd zt
  refine (norm_sub_le _ _).trans ?_
  calc ‖(r : ℂ)⁻¹ * (f (zt + r • v zt) - f zt)‖ + ‖ψ zt‖
      ≤ 2 ^ l * (2 ^ l * S) * (1 + ‖zt‖) ^ (-(l : ℝ)) +
          2 ^ l * S * (1 + ‖zt‖) ^ (-(l : ℝ)) := add_le_add h1 h2
    _ = ((2 ^ l + 1) * (2 ^ l * S)) * (1 + ‖zt‖) ^ (-(l : ℝ)) := by ring

private lemma norm_slope_rightTrans_eq
    (h : ℝ → HeisenbergHn n) (hh0 : h 0 = 1)
    (v : EuclideanSpace ℂ (Fin n) × ℝ → EuclideanSpace ℂ (Fin n) × ℝ)
    (f ψ : SchwartzHn n)
    (hcurve : ∀ zt (r : ℝ),
      HeisenbergHn.toProd n ((HeisenbergHn.toProd n).symm zt * h r) = zt + r • v zt)
    (r : ℝ) :
    ‖slope (fun t : ℝ ↦ rightTrans (h t) (schwartzToL1 n f)) 0 r - schwartzToL1 n ψ‖ =
      ∫ zt : EuclideanSpace ℂ (Fin n) × ℝ,
        ‖(r : ℂ)⁻¹ * (f (zt + r • v zt) - f zt) - ψ zt‖ ∂volume := by
  let u : L1Hn n :=
    slope (fun t : ℝ ↦ rightTrans (h t) (schwartzToL1 n f)) 0 r - schwartzToL1 n ψ
  have hsl : slope (fun t : ℝ ↦ rightTrans (h t) (schwartzToL1 n f)) 0 r =
      r⁻¹ • (rightTrans (h r) (schwartzToL1 n f) - schwartzToL1 n f) := by
    rw [slope_def_module, sub_zero, hh0, rightTrans_one]
  have hqmp := (measurePreserving_mul_right n (h r)).quasiMeasurePreserving
  have hae : (⇑u : HeisenbergHn n → ℂ) =ᵐ[haarMeasure n] fun g ↦
      (r : ℂ)⁻¹ * (f (HeisenbergHn.toProd n (g * h r)) - f (HeisenbergHn.toProd n g)) -
        ψ (HeisenbergHn.toProd n g) := by
    filter_upwards [Lp.coeFn_sub
        (slope (fun t : ℝ ↦ rightTrans (h t) (schwartzToL1 n f)) 0 r) (schwartzToL1 n ψ),
      hsl ▸ Lp.coeFn_smul r⁻¹
        (rightTrans (h r) (schwartzToL1 n f) - schwartzToL1 n f),
      Lp.coeFn_sub (rightTrans (h r) (schwartzToL1 n f)) (schwartzToL1 n f),
      coeFn_rightTrans (h r) (schwartzToL1 n f),
      hqmp.ae_eq_comp (coeFn_schwartzToL1 f), coeFn_schwartzToL1 f,
      coeFn_schwartzToL1 ψ] with g hsub hsm hdiff hrt hfs hf₀ hψ
    simp only [Pi.sub_apply, Pi.smul_apply, Complex.real_smul, Function.comp_apply]
      at hsub hsm hdiff hfs
    rw [hsub, hsm, hdiff, hrt, hfs, hf₀, hψ, Complex.ofReal_inv]
  rw [L1.norm_eq_integral_norm, integral_congr_ae (hae.mono fun g hg ↦ congrArg norm hg)]
  have hmp := (measurePreserving_toProd n).integral_comp'
    (f := (HeisenbergHn.toProd n).toMeasurableEquiv)
    (fun zt ↦ ‖(r : ℂ)⁻¹ * (f (zt + r • v zt) - f zt) - ψ zt‖)
  rw [← hmp]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  change ‖_‖ = ‖(r : ℂ)⁻¹ * (f (HeisenbergHn.toProd n g + r • v (HeisenbergHn.toProd n g)) -
    f (HeisenbergHn.toProd n g)) - ψ (HeisenbergHn.toProd n g)‖
  rw [← hcurve (HeisenbergHn.toProd n g) r, (HeisenbergHn.toProd n).symm_apply_apply]

private lemma tendsto_schwartz_slope_pointwise
    (v : EuclideanSpace ℂ (Fin n) × ℝ → EuclideanSpace ℂ (Fin n) × ℝ)
    (f ψ : SchwartzHn n)
    (hderiv0 : ∀ zt, fderiv ℝ f (zt + (0 : ℝ) • v zt) (v zt) = ψ (zt + (0 : ℝ) • v zt))
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝[≠] 0))
    (zt : EuclideanSpace ℂ (Fin n) × ℝ) :
    Tendsto (fun k ↦ ‖(s k : ℂ)⁻¹ * (f (zt + s k • v zt) - f zt) - ψ zt‖) atTop (𝓝 0) := by
  have hd : HasDerivAt (fun r : ℝ ↦ f (zt + r • v zt)) (ψ zt) 0 := by
    convert (f.hasFDerivAt (zt + (0 : ℝ) • v zt)).comp_hasDerivAt 0
      (((hasDerivAt_id (0 : ℝ)).smul_const (v zt)).const_add zt) using 1
    · rfl
    · simpa using (hderiv0 zt).symm
  have hslope : Tendsto (fun k ↦ (s k : ℂ)⁻¹ * (f (zt + s k • v zt) - f zt))
      atTop (𝓝 (ψ zt)) :=
    (hd.tendsto_slope_zero.comp hs).congr (fun k ↦ by simp [Complex.real_smul])
  simpa using (hslope.sub (tendsto_const_nhds (x := ψ zt))).norm

private lemma integrable_pow_neg_heisenberg (n : ℕ) :
    ∃ l : ℕ, Integrable
      (fun zt : EuclideanSpace ℂ (Fin n) × ℝ ↦ (1 + ‖zt‖) ^ (-(l : ℝ))) volume := by
  have : (volume : Measure (EuclideanSpace ℂ (Fin n) × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  exact ⟨(volume : Measure (EuclideanSpace ℂ (Fin n) × ℝ)).integrablePower,
    MeasureTheory.Measure.integrable_pow_neg_integrablePower volume⟩

private lemma hasDerivAt_of_norm_slope_eq_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E) (F' : E) (g : ℝ → EuclideanSpace ℂ (Fin n) × ℝ → ℝ)
    (hnorm : ∀ r : ℝ, ‖slope F 0 r - F'‖ = ∫ zt, g r zt ∂volume)
    (hmeas : ∀ r : ℝ, AEStronglyMeasurable (g r) volume)
    (l : ℕ) (C : ℝ)
    (hdom_int : Integrable
      (fun zt : EuclideanSpace ℂ (Fin n) × ℝ ↦ C * (1 + ‖zt‖) ^ (-(l : ℝ))) volume)
    (hbound : ∀ {r : ℝ}, |r| ≤ 1 → r ≠ 0 → ∀ zt, ‖g r zt‖ ≤ C * (1 + ‖zt‖) ^ (-(l : ℝ)))
    (hpt : ∀ {s : ℕ → ℝ}, Tendsto s atTop (𝓝[≠] 0) →
      ∀ zt, Tendsto (fun k ↦ g (s k) zt) atTop (𝓝 0)) :
    HasDerivAt F F' 0 := by
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_seq_tendsto]; intro s hs
  have hs_bd : ∀ᶠ k in atTop, |s k| ≤ 1 :=
    ((tendsto_order.mp (tendsto_nhdsWithin_iff.mp hs).1.abs).2 1 (by norm_num)).mono
      fun _ hle ↦ hle.le
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hs_bd.and (tendsto_nhdsWithin_iff.mp hs).2)
  refine (tendsto_add_atTop_iff_nat K).mp <| tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  change Tendsto (fun k : ℕ ↦ ‖slope F 0 (s (k + K)) - F'‖) atTop (𝓝 0)
  simp_rw [hnorm]
  have ht := tendsto_integral_of_dominated_convergence
    (fun zt : EuclideanSpace ℂ (Fin n) × ℝ ↦ C * (1 + ‖zt‖) ^ (-(l : ℝ)))
    (fun k ↦ hmeas (s (k + K))) hdom_int
    (fun k ↦ .of_forall fun zt ↦ hbound (hK (k + K) (Nat.le_add_left K k)).1
      (hK (k + K) (Nat.le_add_left K k)).2 zt)
    (.of_forall fun zt ↦ (hpt hs zt).comp (tendsto_add_atTop_nat K))
  simpa using ht

private lemma aestronglyMeasurable_schwartz_slope
    (v : EuclideanSpace ℂ (Fin n) × ℝ → EuclideanSpace ℂ (Fin n) × ℝ) (hv : Continuous v)
    (f ψ : SchwartzHn n) (r : ℝ) :
    AEStronglyMeasurable
      (fun zt ↦ ‖(r : ℂ)⁻¹ * (f (zt + r • v zt) - f zt) - ψ zt‖) volume := by
  have hc1 : Continuous fun zt : EuclideanSpace ℂ (Fin n) × ℝ ↦ f (zt + r • v zt) :=
    f.continuous.comp (continuous_id.add (hv.const_smul r))
  have hc2 : Continuous fun zt : EuclideanSpace ℂ (Fin n) × ℝ ↦
      (r : ℂ)⁻¹ * (f (zt + r • v zt) - f zt) - ψ zt :=
    (continuous_const.mul (hc1.sub f.continuous)).sub ψ.continuous
  exact hc2.norm.aestronglyMeasurable

private lemma hasDerivAt_rightTrans_dir_zero
    (h : ℝ → HeisenbergHn n) (hh0 : h 0 = 1)
    (v : EuclideanSpace ℂ (Fin n) × ℝ → EuclideanSpace ℂ (Fin n) × ℝ)
    (f ψ : SchwartzHn n)
    (hcurve : ∀ zt (r : ℝ),
      HeisenbergHn.toProd n ((HeisenbergHn.toProd n).symm zt * h r) = zt + r • v zt)
    (hderiv : ∀ zt (r : ℝ), fderiv ℝ f (zt + r • v zt) (v zt) = ψ (zt + r • v zt))
    (hback : ∀ zt (r : ℝ), |r| ≤ 1 → 1 + ‖zt‖ ≤ 2 * (1 + ‖zt + r • v zt‖)) :
    HasDerivAt (fun r : ℝ ↦ rightTrans (h r) (schwartzToL1 n f)) (schwartzToL1 n ψ) 0 := by
  obtain ⟨l₀, hl₀⟩ := integrable_pow_neg_heisenberg n
  let S₀ := (Finset.Iic (l₀, (0 : ℕ))).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) ψ
  have hmeas_v : Continuous v := by
    have hv_eq : v = fun zt ↦
        HeisenbergHn.toProd n ((HeisenbergHn.toProd n).symm zt * h 1) - zt :=
      funext fun zt ↦ by rw [hcurve zt 1, one_smul, add_sub_cancel_left]
    rw [hv_eq]
    exact ((HeisenbergHn.toProd n).continuous.comp
      (((HeisenbergHn.toProd n).symm.continuous).mul continuous_const)).sub continuous_id
  refine hasDerivAt_of_norm_slope_eq_integral
    (fun r : ℝ ↦ rightTrans (h r) (schwartzToL1 n f)) (schwartzToL1 n ψ)
    (fun r zt ↦ ‖(r : ℂ)⁻¹ * (f (zt + r • v zt) - f zt) - ψ zt‖)
    (norm_slope_rightTrans_eq h hh0 v f ψ hcurve)
    (aestronglyMeasurable_schwartz_slope v hmeas_v f ψ)
    l₀ ((2 ^ l₀ + 1) * (2 ^ l₀ * S₀)) (hl₀.const_mul _)
    (fun {r} hr1 hr0 zt ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      refine schwartz_slope_bound v f ψ hderiv hback l₀ S₀ (fun η ↦ ?_) hr1 hr0 zt
      simpa [S₀, norm_iteratedFDeriv_zero] using
        SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (l₀, 0)) (k := l₀) (n := 0)
          le_rfl le_rfl ψ η)
    (fun {_} hs zt ↦ tendsto_schwartz_slope_pointwise v f ψ (fun w ↦ hderiv w 0) hs zt)

private lemma hasDerivAt_comp_real {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {f' : F} (l : ℝ → ℝ) {l' : ℝ} (x : ℝ)
    (hf : HasDerivAt f f' (l x)) (hl : HasDerivAt l l' x) :
    HasDerivAt (f ∘ l) (l' • f') x := by
  simpa [ContinuousLinearMap.toSpanSingleton_apply] using hf.hasFDerivAt.comp_hasDerivAt x hl

private lemma one_add_norm_le_two_mul_shear {j : Fin n} (zt w : EuclideanSpace ℂ (Fin n) × ℝ)
    {r : ℝ} (hr : |r| ≤ 1)
    (hw1 : w.1 = zt.1 + r • EuclideanSpace.single j (1 : ℂ) ∨
           w.1 = zt.1 + r • EuclideanSpace.single j Complex.I)
    (hw2 : |zt.2| ≤ |w.2| + (1 / 2 : ℝ) * ‖zt.1‖) :
    1 + ‖zt‖ ≤ 2 * (1 + ‖w‖) := by
  have hz1 : ‖zt.1‖ ≤ ‖w‖ + 1 := by
    have hstep : ‖zt.1‖ ≤ ‖w.1‖ + 1 := by
      rcases hw1 with h | h
      · have heq : zt.1 = w.1 - r • EuclideanSpace.single j (1 : ℂ) := by
          rw [h, add_sub_cancel_right]
        rw [heq]; refine (norm_sub_le _ _).trans ?_
        have hn : ‖r • EuclideanSpace.single j (1 : ℂ)‖ ≤ 1 := by
          simpa [norm_smul, Real.norm_eq_abs] using hr
        linarith
      · have heq : zt.1 = w.1 - r • EuclideanSpace.single j Complex.I := by
          rw [h, add_sub_cancel_right]
        rw [heq]; refine (norm_sub_le _ _).trans ?_
        have hn : ‖r • EuclideanSpace.single j Complex.I‖ ≤ 1 := by
          simpa [norm_smul, Real.norm_eq_abs] using hr
        linarith
    have hfst : ‖w.1‖ ≤ ‖w‖ := norm_fst_le w
    linarith
  have hz2 : |zt.2| ≤ (3 / 2 : ℝ) * ‖w‖ + (1 / 2 : ℝ) := by
    have hw2' : |w.2| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using norm_snd_le w
    linarith
  have hnorm_zt : ‖zt‖ ≤ (3 / 2 : ℝ) * ‖w‖ + 1 := by
    rw [Prod.norm_def, Real.norm_eq_abs]
    exact max_le (by linarith [norm_nonneg w]) (by linarith)
  linarith [norm_nonneg w]

/-- Strong $L^1$-differentiability of $s \mapsto R_{(se_j, 0)}f$ on $\mathcal{S}(\mathbb{H}^n)$. -/
theorem hasDerivAt_rightTrans_horizRe (j : Fin n) (f : SchwartzHn n) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ rightTrans (HeisenbergHn.horizRe j r) (schwartzToL1 n f))
      (schwartzToL1 n (rightTransSchwartz (HeisenbergHn.horizRe j s) (vecX j f))) s := by
  let f₁ : SchwartzHn n := rightTransSchwartz (HeisenbergHn.horizRe j s) f
  let v : EuclideanSpace ℂ (Fin n) × ℝ → EuclideanSpace ℂ (Fin n) × ℝ :=
    fun zt ↦ dirX j + ((1 / 2 : ℝ) * (zt.1 j).im) • dirT n
  have h0 : HasDerivAt (fun u : ℝ ↦ rightTrans (HeisenbergHn.horizRe j u) (schwartzToL1 n f₁))
      (schwartzToL1 n (vecX j f₁)) 0 := by
    refine hasDerivAt_rightTrans_dir_zero (HeisenbergHn.horizRe j)
      (HeisenbergHn.horizRe_zero j) v f₁ (vecX j f₁) ?_ ?_ ?_
    · intro zt r; ext k
      · dsimp only [v]; rw [dirX_def, dirT_def]; simp [HeisenbergHn.mul_horizRe]
      · dsimp only [v]; rw [dirX_def, dirT_def]; simp [HeisenbergHn.mul_horizRe]; ring
    · intro zt r
      have him : ((zt + r • v zt).1 j).im = (zt.1 j).im := by
        dsimp only [v]; rw [dirX_def, dirT_def]; simp
      simp only [vecX_apply, him, SchwartzMap.lineDerivOp_apply_eq_fderiv]
      simp [v, map_add, map_smul, Complex.real_smul, mul_assoc]
    · intro zt r hr
      refine one_add_norm_le_two_mul_shear (j := j) zt (zt + r • v zt) hr (Or.inl ?_) ?_
      · dsimp only [v]; rw [dirX_def, dirT_def]; simp
      · have him : |(zt.1 j).im| ≤ ‖zt.1‖ :=
          (Complex.abs_im_le_norm (zt.1 j)).trans (PiLp.norm_apply_le zt.1 j)
        have hcomp : (zt + r • v zt).2 = zt.2 + r * ((1 / 2 : ℝ) * (zt.1 j).im) := by
          dsimp only [v]; rw [dirX_def, dirT_def]; simp
        have heq : zt.2 = (zt + r • v zt).2 - r * ((1 / 2 : ℝ) * (zt.1 j).im) := by linarith
        rw [heq]; refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
        have hmul : |r| * ((1 / 2 : ℝ) * |(zt.1 j).im|) ≤ 1 * ((1 / 2 : ℝ) * ‖zt.1‖) :=
          mul_le_mul hr (mul_le_mul_of_nonneg_left him (by positivity)) (by positivity) zero_le_one
        linarith
  have hcomp := hasDerivAt_comp_real (fun r : ℝ ↦ r - s) s
    (by rw [sub_self]; exact h0) ((hasDerivAt_id' s).sub_const s)
  have heq_fun : ((fun u : ℝ ↦ rightTrans (HeisenbergHn.horizRe j u) (schwartzToL1 n f₁)) ∘
      fun r : ℝ ↦ r - s) =
      fun r : ℝ ↦ rightTrans (HeisenbergHn.horizRe j r) (schwartzToL1 n f) := funext fun r ↦ by
    dsimp [f₁]; rw [schwartzToL1_rightTransSchwartz, ← rightTrans_mul, ← horizRe_add]
    simp [sub_add_cancel]
  rw [heq_fun] at hcomp
  refine hcomp.congr_deriv ?_
  simp [f₁, vecX_rightTransSchwartz]

/-- Strong $L^1$-differentiability of $s \mapsto R_{(ise_j, 0)}f$ on $\mathcal{S}(\mathbb{H}^n)$. -/
theorem hasDerivAt_rightTrans_horizIm (j : Fin n) (f : SchwartzHn n) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ rightTrans (HeisenbergHn.horizIm j r) (schwartzToL1 n f))
      (schwartzToL1 n (rightTransSchwartz (HeisenbergHn.horizIm j s) (vecY j f))) s := by
  let f₁ : SchwartzHn n := rightTransSchwartz (HeisenbergHn.horizIm j s) f
  let v : EuclideanSpace ℂ (Fin n) × ℝ → EuclideanSpace ℂ (Fin n) × ℝ :=
    fun zt ↦ dirY j - ((1 / 2 : ℝ) * (zt.1 j).re) • dirT n
  have h0 : HasDerivAt (fun u : ℝ ↦ rightTrans (HeisenbergHn.horizIm j u) (schwartzToL1 n f₁))
      (schwartzToL1 n (vecY j f₁)) 0 := by
    refine hasDerivAt_rightTrans_dir_zero (HeisenbergHn.horizIm j)
      (HeisenbergHn.horizIm_zero j) v f₁ (vecY j f₁) ?_ ?_ ?_
    · intro zt r; ext k
      · dsimp only [v]; rw [dirY_def, dirT_def]; simp [HeisenbergHn.mul_horizIm]
      · dsimp only [v]; rw [dirY_def, dirT_def]; simp [HeisenbergHn.mul_horizIm]; ring
    · intro zt r
      have hre : ((zt + r • v zt).1 j).re = (zt.1 j).re := by
        dsimp only [v]; rw [dirY_def, dirT_def]; simp
      simp only [vecY_apply, hre, SchwartzMap.lineDerivOp_apply_eq_fderiv]
      simp [v, map_sub, map_smul, Complex.real_smul, mul_assoc]
    · intro zt r hr
      refine one_add_norm_le_two_mul_shear (j := j) zt (zt + r • v zt) hr (Or.inr ?_) ?_
      · dsimp only [v]; rw [dirY_def, dirT_def]; simp
      · have hre : |(zt.1 j).re| ≤ ‖zt.1‖ :=
          (Complex.abs_re_le_norm (zt.1 j)).trans (PiLp.norm_apply_le zt.1 j)
        have hcomp : (zt + r • v zt).2 = zt.2 - r * ((1 / 2 : ℝ) * (zt.1 j).re) := by
          dsimp only [v]; rw [dirY_def, dirT_def]; simp; ring
        have heq : zt.2 = (zt + r • v zt).2 + r * ((1 / 2 : ℝ) * (zt.1 j).re) := by linarith
        rw [heq]; refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
        have hmul : |r| * ((1 / 2 : ℝ) * |(zt.1 j).re|) ≤ 1 * ((1 / 2 : ℝ) * ‖zt.1‖) :=
          mul_le_mul hr (mul_le_mul_of_nonneg_left hre (by positivity)) (by positivity) zero_le_one
        linarith
  have hcomp := hasDerivAt_comp_real (fun r : ℝ ↦ r - s) s
    (by rw [sub_self]; exact h0) ((hasDerivAt_id' s).sub_const s)
  have heq_fun : ((fun u : ℝ ↦ rightTrans (HeisenbergHn.horizIm j u) (schwartzToL1 n f₁)) ∘
      fun r : ℝ ↦ r - s) =
      fun r : ℝ ↦ rightTrans (HeisenbergHn.horizIm j r) (schwartzToL1 n f) := funext fun r ↦ by
    dsimp [f₁]; rw [schwartzToL1_rightTransSchwartz, ← rightTrans_mul, ← horizIm_add]
    simp [sub_add_cancel]
  rw [heq_fun] at hcomp
  refine hcomp.congr_deriv ?_
  simp [f₁, vecY_rightTransSchwartz]

private lemma hasTemperateGrowth_expIQFun (j : Fin n) (r : ℝ) :
    (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp (Complex.I * (r : ℂ) * (ξ j : ℂ))).HasTemperateGrowth := by
  have hcomp : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp (Complex.I * (r : ℂ) * (ξ j : ℂ))) =
      (fun x : ℝ ↦ Complex.exp ((x : ℂ) * Complex.I)) ∘
        ⇑(r • EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
    funext ξ; simp only [Function.comp_apply, smul_apply, EuclideanSpace.proj,
      PiLp.proj_apply, smul_eq_mul]
    congr 1; push_cast; ring
  rw [hcomp]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp
    (r • EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasTemperateGrowth

/-- Action of $e^{ir Q_j}$ on $\mathcal{S}(\mathbb{R}^n)$. -/
def expIQSchwartz (j : Fin n) (r : ℝ) : SchwartzRn n →L[ℂ] SchwartzRn n :=
  SchwartzMap.smulLeftCLM ℂ (fun ξ : EuclideanSpace ℝ (Fin n) ↦
    Complex.exp (Complex.I * (r : ℂ) * (ξ j : ℂ)))

@[simp] theorem expIQSchwartz_apply (j : Fin n) (r : ℝ) (φ : SchwartzRn n)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    expIQSchwartz j r φ ξ = Complex.exp (Complex.I * (r : ℂ) * (ξ j : ℂ)) * φ ξ := by
  rw [expIQSchwartz, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_expIQFun j r),
    smul_eq_mul]

theorem schwartzToL2_expIQSchwartz (j : Fin n) (r : ℝ) (φ : SchwartzRn n) :
    schwartzToL2 n (expIQSchwartz j r φ) = expIQ j r (schwartzToL2 n φ) := by
  apply Lp.ext
  filter_upwards [coeFn_schwartzToL2 (expIQSchwartz j r φ),
    coeFn_expIQ j r (schwartzToL2 n φ), coeFn_schwartzToL2 φ] with ξ h1 h2 h3
  rw [h1, h2, h3, expIQSchwartz_apply]

theorem opQ_expIQSchwartz (j : Fin n) (r : ℝ) (φ : SchwartzRn n) :
    opQ j (expIQSchwartz j r φ) = expIQSchwartz j r (opQ j φ) := by
  ext ξ; simp only [opQ_apply, expIQSchwartz_apply]; ring

/-- Strong $L^2$-derivative at arbitrary $s \in \mathbb{R}$ of $r \mapsto e^{ir Q_j}\varphi$
on $\mathcal{S}(\mathbb{R}^n)$. -/
theorem hasDerivAt_expIQ_at (j : Fin n) (φ : SchwartzRn n) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ expIQ j r (schwartzToL2 n φ))
      (Complex.I • expIQ j s (schwartzToL2 n (opQ j φ))) s := by
  have h1 := ((expIQ j s).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_expIQ j φ)
  have h2 := hasDerivAt_comp_real (fun r : ℝ ↦ r - s) s
    (by rw [sub_self]; exact h1) ((hasDerivAt_id' s).sub_const s)
  have heq : ((⇑((expIQ j s).restrictScalars ℝ) ∘
      fun u : ℝ ↦ expIQ j u (schwartzToL2 n φ)) ∘ fun r : ℝ ↦ r - s) =
      fun r : ℝ ↦ expIQ j r (schwartzToL2 n φ) := funext fun r ↦ by
    dsimp only [Function.comp_apply]
    rw [ContinuousLinearMap.coe_restrictScalars', ← ContinuousLinearMap.comp_apply,
      ← expIQ_add, add_sub_cancel]
  rw [heq] at h2; refine h2.congr_deriv ?_; simp

/-- Action of $e^{r P_j}$ on $\mathcal{S}(\mathbb{R}^n)$. -/
def expSPSchwartz (j : Fin n) (r : ℝ) : SchwartzRn n →L[ℂ] SchwartzRn n :=
  SchwartzMap.compSubConstCLM ℂ (-(r • EuclideanSpace.single j (1 : ℝ)))

@[simp] theorem expSPSchwartz_apply (j : Fin n) (r : ℝ) (φ : SchwartzRn n)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    expSPSchwartz j r φ ξ = φ (ξ + r • EuclideanSpace.single j (1 : ℝ)) := by
  simp [expSPSchwartz, sub_neg_eq_add]

theorem schwartzToL2_expSPSchwartz (j : Fin n) (r : ℝ) (φ : SchwartzRn n) :
    schwartzToL2 n (expSPSchwartz j r φ) = expSP j r (schwartzToL2 n φ) := by
  apply Lp.ext
  have hqmp := (measurePreserving_add_right volume
    (r • EuclideanSpace.single j (1 : ℝ))).quasiMeasurePreserving
  filter_upwards [coeFn_schwartzToL2 (expSPSchwartz j r φ),
    coeFn_expSP j r (schwartzToL2 n φ), hqmp.ae_eq_comp (coeFn_schwartzToL2 φ)] with ξ h1 h2 h3
  simp only [Function.comp_apply] at h3
  rw [h1, h2, h3, expSPSchwartz_apply]

theorem opP_expSPSchwartz (j : Fin n) (r : ℝ) (φ : SchwartzRn n) :
    opP j (expSPSchwartz j r φ) = expSPSchwartz j r (opP j φ) := by
  ext ξ
  simp only [opP_apply, expSPSchwartz_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hfd : HasFDerivAt (⇑(expSPSchwartz j r φ))
      (fderiv ℝ (⇑φ) (ξ + r • EuclideanSpace.single j (1 : ℝ))) ξ := by
    convert (φ.hasFDerivAt (ξ + r • EuclideanSpace.single j (1 : ℝ))).comp ξ
      ((hasFDerivAt_id ξ).add_const (r • EuclideanSpace.single j (1 : ℝ))) using 1
    · ext η; simp [expSPSchwartz_apply]
    · simp
  rw [hfd.fderiv]

/-- Strong $L^2$-derivative at arbitrary $s \in \mathbb{R}$ of $r \mapsto e^{r P_j}\varphi$
on $\mathcal{S}(\mathbb{R}^n)$. -/
theorem hasDerivAt_expSP_at (j : Fin n) (φ : SchwartzRn n) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ expSP j r (schwartzToL2 n φ))
      (expSP j s (schwartzToL2 n (opP j φ))) s := by
  have h1 := ((expSP j s).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_expSP j φ)
  have h2 := hasDerivAt_comp_real (fun r : ℝ ↦ r - s) s
    (by rw [sub_self]; exact h1) ((hasDerivAt_id' s).sub_const s)
  have heq : ((⇑((expSP j s).restrictScalars ℝ) ∘
      fun u : ℝ ↦ expSP j u (schwartzToL2 n φ)) ∘ fun r : ℝ ↦ r - s) =
      fun r : ℝ ↦ expSP j r (schwartzToL2 n φ) := funext fun r ↦ by
    dsimp only [Function.comp_apply]
    rw [ContinuousLinearMap.coe_restrictScalars', ← ContinuousLinearMap.comp_apply,
      ← expSP_add, add_sub_cancel]
  rw [heq] at h2; refine h2.congr_deriv ?_; simp

private lemma hasDerivAt_clm_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {u : ℝ → (E →L[ℂ] F)} {u' : E →L[ℂ] F} {v : ℝ → E} {v' : E} {r : ℝ}
    (hu : HasDerivAt u u' r) (hv : HasDerivAt v v' r) :
    HasDerivAt (fun t : ℝ ↦ u t (v t)) (u r v' + u' (v r)) r := by
  let B_ev : (E →L[ℂ] F) →L[ℝ] E →L[ℝ] F :=
    (ContinuousLinearMap.id ℂ (E →L[ℂ] F)).bilinearRestrictScalars ℝ
  exact (B_ev.hasDerivWithinAt_of_bilinear hu.hasDerivWithinAt hv.hasDerivWithinAt).hasDerivAt
    Filter.univ_mem

private lemma hasDerivAt_zero_of_cancel {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {u : ℝ → (E →L[ℂ] F)} {u' : E →L[ℂ] F} {v : ℝ → E} {v' : E} {r : ℝ}
    (hu : HasDerivAt u u' r) (hv : HasDerivAt v v' r) (hcancel : u r v' + u' (v r) = 0) :
    HasDerivAt (fun t : ℝ ↦ u t (v t)) 0 r :=
  (hasDerivAt_clm_apply hu hv).congr_deriv hcancel

private lemma is_const_of_hasDerivAt_zero_L2 (w : ℝ → L2Rn n)
    (hw : ∀ r : ℝ, HasDerivAt w 0 r) (s : ℝ) : w s = w 0 := by
  refine ext_inner_left ℂ fun η ↦ ?_
  have hdη : ∀ r : ℝ, HasDerivAt (fun t : ℝ ↦ l2Pairing (w t) η) 0 r := fun r ↦ by
    convert ((innerSL ℂ η).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r (hw r) using 1
    · ext t; simp [l2Pairing_def]
    · simp
  exact is_const_of_deriv_eq_zero (fun r ↦ (hdη r).differentiableAt)
    (fun r ↦ (hdη r).deriv) s 0

private lemma unique_hasDerivAt_zero_L2 {w₁ w₂ : ℝ → L2Rn n} {d₁ d₂ : L2Rn n}
    (h₁ : HasDerivAt w₁ d₁ 0) (h₂ : HasDerivAt w₂ d₂ 0) (heq : w₁ = w₂) : d₁ = d₂ := by
  refine ext_inner_left ℂ fun η ↦ ?_
  have h₁η : HasDerivAt (fun t : ℝ ↦ l2Pairing (w₁ t) η) (l2Pairing d₁ η) 0 :=
    ((innerSL ℂ η).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h₁
  have h₂η : HasDerivAt (fun t : ℝ ↦ l2Pairing (w₁ t) η) (l2Pairing d₂ η) 0 := by
    rw [heq]; exact ((innerSL ℂ η).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h₂
  exact h₁η.unique h₂η

private lemma diffProp_re_rhs_eq {lam : ℝ}
    (B_lam : L1Hn n →L[ℂ] (L2Rn n →L[ℂ] L2Rn n))
    (hlam : ∀ (j : Fin n) (f : SchwartzHn n) (φ : SchwartzRn n),
      B_lam (schwartzToL1 n (Complex.I • vecX j f)) (schwartzToL2 n φ) =
        (lam : ℂ) • B_lam (schwartzToL1 n f) (schwartzToL2 n (opQ j φ)))
    (j : Fin n) (f₀ : SchwartzHn n) (ψ' : SchwartzRn n) (r : ℝ) :
    B_lam (schwartzToL1 n (rightTransSchwartz (HeisenbergHn.horizRe j r) (vecX j f₀)))
      (expIQ j (lam * r) (schwartzToL2 n ψ')) =
      (-Complex.I * (lam : ℂ)) •
        B_lam (rightTrans (HeisenbergHn.horizRe j r) (schwartzToL1 n f₀))
          (expIQ j (lam * r) (schwartzToL2 n (opQ j ψ'))) := by
  let g : SchwartzHn n := rightTransSchwartz (HeisenbergHn.horizRe j r) f₀
  let χ : SchwartzRn n := expIQSchwartz j (lam * r) ψ'
  have hg_id := hlam j g χ
  rw [map_smul, map_smul, smul_apply] at hg_id
  have hmulI : B_lam (schwartzToL1 n (vecX j g)) (schwartzToL2 n χ) =
      (-Complex.I * (lam : ℂ)) • B_lam (schwartzToL1 n g) (schwartzToL2 n (opQ j χ)) := by
    calc B_lam (schwartzToL1 n (vecX j g)) (schwartzToL2 n χ)
        = (1 : ℂ) • B_lam (schwartzToL1 n (vecX j g)) (schwartzToL2 n χ) := (one_smul ℂ _).symm
      _ = ((-Complex.I) * Complex.I) • B_lam (schwartzToL1 n (vecX j g)) (schwartzToL2 n χ) := by
          rw [show (-Complex.I) * Complex.I = 1 from by simp]
      _ = (-Complex.I) • (Complex.I • B_lam (schwartzToL1 n (vecX j g)) (schwartzToL2 n χ)) :=
          mul_smul (-Complex.I) Complex.I _
      _ = (-Complex.I) • ((lam : ℂ) • B_lam (schwartzToL1 n g) (schwartzToL2 n (opQ j χ))) :=
          congrArg ((-Complex.I) • ·) hg_id
      _ = (-Complex.I * (lam : ℂ)) • B_lam (schwartzToL1 n g) (schwartzToL2 n (opQ j χ)) :=
          (mul_smul (-Complex.I) (lam : ℂ) _).symm
  rw [← schwartzToL2_expIQSchwartz j (lam * r) ψ', ← vecX_rightTransSchwartz]
  have hrew : B_lam (schwartzToL1 n (vecX j g)) (schwartzToL2 n χ) =
      (-Complex.I * (lam : ℂ)) • B_lam (schwartzToL1 n g) (schwartzToL2 n (opQ j χ)) := hmulI
  dsimp only [g, χ] at hrew
  rw [hrew, schwartzToL1_rightTransSchwartz, opQ_expIQSchwartz, schwartzToL2_expIQSchwartz]

private lemma diffProp_re_cancel_deriv {lam : ℝ}
    (B_lam : L1Hn n →L[ℂ] (L2Rn n →L[ℂ] L2Rn n))
    (hlam : ∀ (j : Fin n) (f : SchwartzHn n) (φ : SchwartzRn n),
      B_lam (schwartzToL1 n (Complex.I • vecX j f)) (schwartzToL2 n φ) =
        (lam : ℂ) • B_lam (schwartzToL1 n f) (schwartzToL2 n (opQ j φ)))
    (j : Fin n) (f₀ : SchwartzHn n) (ψ' : SchwartzRn n) (r : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ B_lam (rightTrans (HeisenbergHn.horizRe j t) (schwartzToL1 n f₀))
        (expIQ j (lam * t) (schwartzToL2 n ψ'))) 0 r := by
  have hu : HasDerivAt
      (fun t : ℝ ↦ B_lam (rightTrans (HeisenbergHn.horizRe j t) (schwartzToL1 n f₀)))
      (B_lam (schwartzToL1 n (rightTransSchwartz (HeisenbergHn.horizRe j r)
        (vecX j f₀)))) r :=
    (B_lam.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r (hasDerivAt_rightTrans_horizRe j f₀ r)
  have hv : HasDerivAt (fun t : ℝ ↦ expIQ j (lam * t) (schwartzToL2 n ψ'))
      ((Complex.I * (lam : ℂ)) • expIQ j (lam * r) (schwartzToL2 n (opQ j ψ'))) r := by
    have hIQ := hasDerivAt_comp_real (fun t : ℝ ↦ lam * t) r (hasDerivAt_expIQ_at j ψ' (lam * r))
      (by simpa only [id_eq, mul_one] using (hasDerivAt_id r).const_mul lam)
    refine hIQ.congr_deriv ?_
    change (lam : ℝ) • (Complex.I • expIQ j (lam * r) (schwartzToL2 n (opQ j ψ'))) =
      (Complex.I * (lam : ℂ)) • expIQ j (lam * r) (schwartzToL2 n (opQ j ψ'))
    rw [← algebraMap_smul ℂ lam, smul_smul, mul_comm]; rfl
  refine hasDerivAt_zero_of_cancel hu hv ?_
  rw [diffProp_re_rhs_eq B_lam hlam j f₀ ψ' r, map_smul, ← add_smul,
    show Complex.I * (lam : ℂ) + -Complex.I * (lam : ℂ) = 0 from by ring, zero_smul]

private lemma diffProp_at_implies_shiftProp_re_at {lam : ℝ}
    (B_lam : L1Hn n →L[ℂ] (L2Rn n →L[ℂ] L2Rn n))
    (hlam : ∀ (j : Fin n) (f : SchwartzHn n) (φ : SchwartzRn n),
      B_lam (schwartzToL1 n (Complex.I • vecX j f)) (schwartzToL2 n φ) =
        (lam : ℂ) • B_lam (schwartzToL1 n f) (schwartzToL2 n (opQ j φ)))
    (j : Fin n) (s : ℝ) (f₀ : SchwartzHn n) :
    B_lam (rightTrans (HeisenbergHn.horizRe j s) (schwartzToL1 n f₀)) =
      B_lam (schwartzToL1 n f₀) ∘L expIQ j (-lam * s) := by
  refine ContinuousLinearMap.ext fun φ ↦ ?_
  refine (denseRange_schwartzToL2 n).induction_on φ
    (isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _))
    fun ψ ↦ ?_
  let ψ' : SchwartzRn n := expIQSchwartz j (-lam * s) ψ
  have hvs : expIQ j (lam * s) (schwartzToL2 n ψ') = schwartzToL2 n ψ := by
    dsimp only [ψ']; rw [schwartzToL2_expIQSchwartz, ← ContinuousLinearMap.comp_apply, ← expIQ_add]
    rw [show lam * s + -lam * s = 0 from by ring, expIQ_zero, ContinuousLinearMap.id_apply]
  have hv0 : expIQ j (lam * 0) (schwartzToL2 n ψ') = expIQ j (-lam * s) (schwartzToL2 n ψ) := by
    dsimp only [ψ']
    rw [mul_zero, expIQ_zero, ContinuousLinearMap.id_apply, schwartzToL2_expIQSchwartz]
  have hconst := is_const_of_hasDerivAt_zero_L2
    (fun t : ℝ ↦ B_lam (rightTrans (HeisenbergHn.horizRe j t) (schwartzToL1 n f₀))
      (expIQ j (lam * t) (schwartzToL2 n ψ')))
    (diffProp_re_cancel_deriv B_lam hlam j f₀ ψ') s
  conv_lhs => rw [← hvs]
  rw [hconst, hv0, HeisenbergHn.horizRe_zero, rightTrans_one, ContinuousLinearMap.comp_apply]

private lemma diffProp_im_rhs_eq
    (B_lam : L1Hn n →L[ℂ] (L2Rn n →L[ℂ] L2Rn n))
    (hlam : ∀ (j : Fin n) (f : SchwartzHn n) (φ : SchwartzRn n),
      B_lam (schwartzToL1 n (-vecY j f)) (schwartzToL2 n φ) =
        B_lam (schwartzToL1 n f) (schwartzToL2 n (opP j φ)))
    (j : Fin n) (f₀ : SchwartzHn n) (ψ' : SchwartzRn n) (r : ℝ) :
    B_lam (schwartzToL1 n (rightTransSchwartz (HeisenbergHn.horizIm j r) (vecY j f₀)))
      (expSP j r (schwartzToL2 n ψ')) =
      -B_lam (rightTrans (HeisenbergHn.horizIm j r) (schwartzToL1 n f₀))
        (expSP j r (schwartzToL2 n (opP j ψ'))) := by
  let g : SchwartzHn n := rightTransSchwartz (HeisenbergHn.horizIm j r) f₀
  let χ : SchwartzRn n := expSPSchwartz j r ψ'
  have hg_id := hlam j g χ
  rw [map_neg, map_neg, neg_apply] at hg_id
  have hnegY : B_lam (schwartzToL1 n (vecY j g)) (schwartzToL2 n χ) =
      -B_lam (schwartzToL1 n g) (schwartzToL2 n (opP j χ)) := by
    have h1 := congrArg Neg.neg hg_id; rwa [neg_neg] at h1
  rw [← schwartzToL2_expSPSchwartz j r ψ', ← vecY_rightTransSchwartz]
  have hrew : B_lam (schwartzToL1 n (vecY j g)) (schwartzToL2 n χ) =
      -B_lam (schwartzToL1 n g) (schwartzToL2 n (opP j χ)) := hnegY
  dsimp only [g, χ] at hrew
  rw [hrew, schwartzToL1_rightTransSchwartz, opP_expSPSchwartz, schwartzToL2_expSPSchwartz]

private lemma diffProp_im_cancel_deriv
    (B_lam : L1Hn n →L[ℂ] (L2Rn n →L[ℂ] L2Rn n))
    (hlam : ∀ (j : Fin n) (f : SchwartzHn n) (φ : SchwartzRn n),
      B_lam (schwartzToL1 n (-vecY j f)) (schwartzToL2 n φ) =
        B_lam (schwartzToL1 n f) (schwartzToL2 n (opP j φ)))
    (j : Fin n) (f₀ : SchwartzHn n) (ψ' : SchwartzRn n) (r : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ B_lam (rightTrans (HeisenbergHn.horizIm j t) (schwartzToL1 n f₀))
        (expSP j t (schwartzToL2 n ψ'))) 0 r := by
  have hu : HasDerivAt
      (fun t : ℝ ↦ B_lam (rightTrans (HeisenbergHn.horizIm j t) (schwartzToL1 n f₀)))
      (B_lam (schwartzToL1 n (rightTransSchwartz (HeisenbergHn.horizIm j r)
        (vecY j f₀)))) r :=
    (B_lam.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r (hasDerivAt_rightTrans_horizIm j f₀ r)
  refine hasDerivAt_zero_of_cancel hu (hasDerivAt_expSP_at j ψ' r) ?_
  rw [diffProp_im_rhs_eq B_lam hlam j f₀ ψ' r, add_neg_cancel]

private lemma diffProp_at_implies_shiftProp_im_at
    (B_lam : L1Hn n →L[ℂ] (L2Rn n →L[ℂ] L2Rn n))
    (hlam : ∀ (j : Fin n) (f : SchwartzHn n) (φ : SchwartzRn n),
      B_lam (schwartzToL1 n (-vecY j f)) (schwartzToL2 n φ) =
        B_lam (schwartzToL1 n f) (schwartzToL2 n (opP j φ)))
    (j : Fin n) (s : ℝ) (f₀ : SchwartzHn n) :
    B_lam (rightTrans (HeisenbergHn.horizIm j s) (schwartzToL1 n f₀)) =
      B_lam (schwartzToL1 n f₀) ∘L expSP j (-s) := by
  refine ContinuousLinearMap.ext fun φ ↦ ?_
  refine (denseRange_schwartzToL2 n).induction_on φ
    (isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _))
    fun ψ ↦ ?_
  let ψ' : SchwartzRn n := expSPSchwartz j (-s) ψ
  have hvs : expSP j s (schwartzToL2 n ψ') = schwartzToL2 n ψ := by
    dsimp only [ψ']; rw [schwartzToL2_expSPSchwartz, ← ContinuousLinearMap.comp_apply, ← expSP_add]
    simp only [add_neg_cancel, expSP_zero, ContinuousLinearMap.id_apply]
  have hv0 : expSP j 0 (schwartzToL2 n ψ') = expSP j (-s) (schwartzToL2 n ψ) := by
    dsimp only [ψ']; rw [expSP_zero, ContinuousLinearMap.id_apply, schwartzToL2_expSPSchwartz]
  have hconst := is_const_of_hasDerivAt_zero_L2
    (fun t : ℝ ↦ B_lam (rightTrans (HeisenbergHn.horizIm j t) (schwartzToL1 n f₀))
      (expSP j t (schwartzToL2 n ψ')))
    (diffProp_im_cancel_deriv B_lam hlam j f₀ ψ') s
  conv_lhs => rw [← hvs]
  rw [hconst, hv0, HeisenbergHn.horizIm_zero, rightTrans_one, ContinuousLinearMap.comp_apply]

private lemma diffProp_at_implies_shiftProp_at {lam : ℝ}
    (B_lam : L1Hn n →L[ℂ] (L2Rn n →L[ℂ] L2Rn n))
    (hlam : ∀ (j : Fin n) (f : SchwartzHn n) (φ : SchwartzRn n),
      B_lam (schwartzToL1 n (Complex.I • vecX j f)) (schwartzToL2 n φ) =
        (lam : ℂ) • B_lam (schwartzToL1 n f) (schwartzToL2 n (opQ j φ)) ∧
      B_lam (schwartzToL1 n (-vecY j f)) (schwartzToL2 n φ) =
        B_lam (schwartzToL1 n f) (schwartzToL2 n (opP j φ)))
    (j : Fin n) (s : ℝ) (f : L1Hn n) :
    B_lam (rightTrans (HeisenbergHn.horizRe j s) f) = B_lam f ∘L expIQ j (-lam * s) ∧
    B_lam (rightTrans (HeisenbergHn.horizIm j s) f) = B_lam f ∘L expSP j (-s) := by
  have hcompR : ∀ R : L2Rn n →L[ℂ] L2Rn n,
      Continuous fun T : L2Rn n →L[ℂ] L2Rn n ↦ T ∘L R := fun R ↦
    ((ContinuousLinearMap.compL ℂ (L2Rn n) (L2Rn n) (L2Rn n)).flip R).continuous
  refine ⟨(denseRange_schwartzToL1 n).induction_on f (isClosed_eq
      (B_lam.continuous.comp (rightTrans (HeisenbergHn.horizRe j s)).continuous)
      ((hcompR (expIQ j (-lam * s))).comp B_lam.continuous))
      (diffProp_at_implies_shiftProp_re_at B_lam (fun j' f' φ' ↦ (hlam j' f' φ').1) j s),
    (denseRange_schwartzToL1 n).induction_on f (isClosed_eq
      (B_lam.continuous.comp (rightTrans (HeisenbergHn.horizIm j s)).continuous)
      ((hcompR (expSP j (-s))).comp B_lam.continuous))
      (diffProp_at_implies_shiftProp_im_at B_lam (fun j' f' φ' ↦ (hlam j' f' φ').2) j s)⟩

private lemma hasDerivAt_eval_horizRe
    (B_lam : L1Hn n →L[ℂ] (L2Rn n →L[ℂ] L2Rn n)) (j : Fin n) (f : SchwartzHn n) (φ : SchwartzRn n) :
    HasDerivAt (fun s : ℝ ↦ B_lam (rightTrans (HeisenbergHn.horizRe j s) (schwartzToL1 n f))
      (schwartzToL2 n φ))
      (B_lam (schwartzToL1 n (vecX j f)) (schwartzToL2 n φ)) 0 := by
  let ev : L1Hn n →L[ℝ] L2Rn n :=
    ((ContinuousLinearMap.apply ℂ (L2Rn n) (schwartzToL2 n φ)).comp B_lam).restrictScalars ℝ
  have hd := ev.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_rightTrans_horizRe j f 0)
  refine hd.congr_deriv ?_
  dsimp only [ev]
  rw [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, HeisenbergHn.horizRe_zero,
    rightTransSchwartz_one, ContinuousLinearMap.id_apply]

private lemma hasDerivAt_eval_horizIm
    (B_lam : L1Hn n →L[ℂ] (L2Rn n →L[ℂ] L2Rn n)) (j : Fin n) (f : SchwartzHn n) (φ : SchwartzRn n) :
    HasDerivAt (fun s : ℝ ↦ B_lam (rightTrans (HeisenbergHn.horizIm j s) (schwartzToL1 n f))
      (schwartzToL2 n φ))
      (B_lam (schwartzToL1 n (vecY j f)) (schwartzToL2 n φ)) 0 := by
  let ev : L1Hn n →L[ℝ] L2Rn n :=
    ((ContinuousLinearMap.apply ℂ (L2Rn n) (schwartzToL2 n φ)).comp B_lam).restrictScalars ℝ
  have hd := ev.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_rightTrans_horizIm j f 0)
  refine hd.congr_deriv ?_
  dsimp only [ev]
  rw [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, HeisenbergHn.horizIm_zero,
    rightTransSchwartz_one, ContinuousLinearMap.id_apply]

private lemma shiftProp_at_implies_diffProp_re_at {lam : ℝ}
    (B_lam : L1Hn n →L[ℂ] (L2Rn n →L[ℂ] L2Rn n))
    (hlam : ∀ (j : Fin n) (s : ℝ) (f : L1Hn n),
      B_lam (rightTrans (HeisenbergHn.horizRe j s) f) = B_lam f ∘L expIQ j (-lam * s))
    (j : Fin n) (f : SchwartzHn n) (φ : SchwartzRn n) :
    B_lam (schwartzToL1 n (Complex.I • vecX j f)) (schwartzToL2 n φ) =
      (lam : ℂ) • B_lam (schwartzToL1 n f) (schwartzToL2 n (opQ j φ)) := by
  let T : L2Rn n →L[ℝ] L2Rn n := (B_lam (schwartzToL1 n f)).restrictScalars ℝ
  have hIQ := hasDerivAt_comp_real (fun s : ℝ ↦ (-lam) * s) 0
    (by rw [mul_zero]; exact hasDerivAt_expIQ j φ)
    (by simpa only [id_eq, mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul (-lam))
  have hd2 := T.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hIQ
  have heq_fn : (fun s : ℝ ↦ B_lam (rightTrans (HeisenbergHn.horizRe j s) (schwartzToL1 n f))
      (schwartzToL2 n φ)) =
      (⇑T ∘ fun s : ℝ ↦ expIQ j (-lam * s) (schwartzToL2 n φ)) := funext fun s ↦ by
    dsimp only [T, Function.comp_apply]
    rw [ContinuousLinearMap.coe_restrictScalars', hlam j s (schwartzToL1 n f),
      ContinuousLinearMap.comp_apply]
  have heq_deriv := unique_hasDerivAt_zero_L2 (hasDerivAt_eval_horizRe B_lam j f φ) hd2 heq_fn
  dsimp only [T] at heq_deriv
  rw [ContinuousLinearMap.coe_restrictScalars', ← algebraMap_smul ℂ (-lam),
    (B_lam (schwartzToL1 n f)).map_smul _ _,
    (B_lam (schwartzToL1 n f)).map_smul Complex.I _, smul_smul] at heq_deriv
  rw [map_smul, map_smul, smul_apply, heq_deriv, smul_smul]
  congr 1; push_cast
  calc Complex.I * (-↑lam * Complex.I) = -(↑lam * (Complex.I * Complex.I)) := by ring
    _ = ↑lam := by rw [Complex.I_mul_I]; ring

private lemma shiftProp_at_implies_diffProp_im_at
    (B_lam : L1Hn n →L[ℂ] (L2Rn n →L[ℂ] L2Rn n))
    (hlam : ∀ (j : Fin n) (s : ℝ) (f : L1Hn n),
      B_lam (rightTrans (HeisenbergHn.horizIm j s) f) = B_lam f ∘L expSP j (-s))
    (j : Fin n) (f : SchwartzHn n) (φ : SchwartzRn n) :
    B_lam (schwartzToL1 n (-vecY j f)) (schwartzToL2 n φ) =
      B_lam (schwartzToL1 n f) (schwartzToL2 n (opP j φ)) := by
  let T : L2Rn n →L[ℝ] L2Rn n := (B_lam (schwartzToL1 n f)).restrictScalars ℝ
  have hSP := hasDerivAt_comp_real (fun s : ℝ ↦ -s) 0
    (by rw [neg_zero]; exact hasDerivAt_expSP j φ) ((hasDerivAt_id (0 : ℝ)).neg)
  have hd2 := T.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hSP
  have heq_fn : (fun s : ℝ ↦ B_lam (rightTrans (HeisenbergHn.horizIm j s) (schwartzToL1 n f))
      (schwartzToL2 n φ)) =
      (⇑T ∘ fun s : ℝ ↦ expSP j (-s) (schwartzToL2 n φ)) := funext fun s ↦ by
    dsimp only [T, Function.comp_apply]
    rw [ContinuousLinearMap.coe_restrictScalars', hlam j s (schwartzToL1 n f),
      ContinuousLinearMap.comp_apply]
  have heq_deriv := unique_hasDerivAt_zero_L2 (hasDerivAt_eval_horizIm B_lam j f φ) hd2 heq_fn
  dsimp only [T] at heq_deriv
  rw [ContinuousLinearMap.coe_restrictScalars', neg_one_smul, map_neg] at heq_deriv
  rw [map_neg, map_neg, neg_apply, heq_deriv, neg_neg]

private lemma shiftProp_at_implies_diffProp_at {lam : ℝ}
    (B_lam : L1Hn n →L[ℂ] (L2Rn n →L[ℂ] L2Rn n))
    (hlam : ∀ (j : Fin n) (s : ℝ) (f : L1Hn n),
      B_lam (rightTrans (HeisenbergHn.horizRe j s) f) = B_lam f ∘L expIQ j (-lam * s) ∧
      B_lam (rightTrans (HeisenbergHn.horizIm j s) f) = B_lam f ∘L expSP j (-s))
    (j : Fin n) (f : SchwartzHn n) (φ : SchwartzRn n) :
    B_lam (schwartzToL1 n (Complex.I • vecX j f)) (schwartzToL2 n φ) =
      (lam : ℂ) • B_lam (schwartzToL1 n f) (schwartzToL2 n (opQ j φ)) ∧
    B_lam (schwartzToL1 n (-vecY j f)) (schwartzToL2 n φ) =
      B_lam (schwartzToL1 n f) (schwartzToL2 n (opP j φ)) :=
  ⟨shiftProp_at_implies_diffProp_re_at B_lam (fun j' s' f' ↦ (hlam j' s' f').1) j f φ,
   shiftProp_at_implies_diffProp_im_at B_lam (fun j' s' f' ↦ (hlam j' s' f').2) j f φ⟩

/-- Equivalence of the differentiation and shift properties:
a continuous linear map $B : L^1(\mathbb{H}^n) \to L^\infty_{\mathrm{weak}}$ satisfies
the Heisenberg differentiation property if and only if it satisfies the Heisenberg shift
property. -/
theorem heisenbergDiffProp_iff_shiftProp (n : ℕ) (B : L1Hn n →L[ℂ] WeakLInftyOp n) :
    HasHeisenbergDiffProp B ↔ HasHeisenbergShiftProp B := by
  obtain ⟨Λ, B_norm, hrep, _⟩ := exists_normalizedRep B
  constructor
  · intro hdiff j s f
    have hae_diff := hdiff.ae_forall hrep
    filter_upwards [hae_diff, hrep.ae_eq (rightTrans (HeisenbergHn.horizRe j s) f),
      hrep.ae_eq (rightTrans (HeisenbergHn.horizIm j s) f), hrep.ae_eq f] with lam hlam h1 h2 h3
    rw [← h1, ← h2, ← h3]; exact diffProp_at_implies_shiftProp_at (B_norm lam) hlam j s f
  · intro hshift j f
    have hae_shift := hshift.ae_forall hrep
    filter_upwards [hae_shift, hrep.ae_eq (schwartzToL1 n (Complex.I • vecX j f)),
      hrep.ae_eq (schwartzToL1 n (-vecY j f)), hrep.ae_eq (schwartzToL1 n f)] with
      lam hlam h1 h2 h3 φ
    rw [← h1, ← h2, ← h3]; exact shiftProp_at_implies_diffProp_at (B_norm lam) hlam j f φ

end Equivalence

end Papers.arxiv_2610_40508
