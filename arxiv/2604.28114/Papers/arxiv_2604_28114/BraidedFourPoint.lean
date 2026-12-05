module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Djordje Bogdanović, Marija Dimitrijević
   Ćirić, Stefan Djordjević, Richard J. Szabo, "BV quantization of $ϕ^3$-theory on $λ$-Minkowski
   space: Tree-level correlation functions", arXiv:2604.28114 (v1),
   https://arxiv.org/abs/2604.28114. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_28114.BraidedThreePoint

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Braided Cylindrical 4-Point Amplitude: Definitions, Radial Support & Integrability

Formalization of the braided 4-point correlation function `\label{C4TreeTypical}` and
`\label{DDSDSbraided}` (`L803–824`) of `arXiv:2604.28114v1`, using standard Lean axioms:

1. **Definitions**: `braidedC4PropDenom`, `braidedC4RadialFactor`, `braidedC4ChannelIntegrand`,
   `braidedC4ChannelIntegral`, and `braidedC4Amplitude`.
2. **Compact radial support & Heron evaluation**: `cylTripleBessel_eq_of_Ioo`,
   `cylTripleBessel_abs_le_of_Ioo`, `cylTripleBessel_zero_pos_of_Ioo`,
   `braidedC4RadialFactor_eq_zero_of_not_mem`, `braidedC4ChannelIntegral_eq_zero_of_disjoint`.
3. **Strict `Ioi 0` integrability & positivity**: `integrableOn_braidedC4RadialFactor_Ioi`,
   `integrableOn_braidedC4ChannelIntegrand_Ioi`, `setIntegral_Ioo_pos_of_pos`, and
   `setIntegral_Ioi_eq_Ioo_of_not_mem_zero`.
-/

public section

noncomputable section

open MeasureTheory Complex Real Filter Set
open scoped BigOperators Real

namespace Papers.arxiv_2604_28114

/-- Repaired internal Minkowski Feynman denominator `(E_a + E_b)^2 - (p_az + p_bz)^2 - α_k^2 -
m^2 - i ε` for the braided 4-point channel integral (`\label{TildeG}`, L396). -/
def braidedC4PropDenom (m eps : ℝ) (p_a p_b : CylMomentum) (α_k : ℝ) : ℂ :=
  (((p_a.E + p_b.E) ^ 2 - (p_a.kz + p_b.kz) ^ 2 - α_k ^ 2 - m ^ 2 : ℝ) : ℂ) -
    Complex.I * (eps : ℂ)

theorem braidedC4PropDenom_def (m eps : ℝ) (p_a p_b : CylMomentum) (α_k : ℝ) :
    braidedC4PropDenom m eps p_a p_b α_k =
      (((p_a.E + p_b.E) ^ 2 - (p_a.kz + p_b.kz) ^ 2 - α_k ^ 2 - m ^ 2 : ℝ) : ℂ) -
        Complex.I * (eps : ℂ) := by rfl

@[simp] theorem braidedC4PropDenom_re (m eps : ℝ) (p_a p_b : CylMomentum) (α_k : ℝ) :
    (braidedC4PropDenom m eps p_a p_b α_k).re =
      (p_a.E + p_b.E) ^ 2 - (p_a.kz + p_b.kz) ^ 2 - α_k ^ 2 - m ^ 2 := by
  rw [braidedC4PropDenom_def, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.ofReal_re]
  ring

@[simp] theorem braidedC4PropDenom_im (m eps : ℝ) (p_a p_b : CylMomentum) (α_k : ℝ) :
    (braidedC4PropDenom m eps p_a p_b α_k).im = -eps := by
  rw [braidedC4PropDenom_def, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.ofReal_re]
  ring

theorem braidedC4PropDenom_ne_zero (m : ℝ) {eps : ℝ} (heps : eps ≠ 0)
    (p_a p_b : CylMomentum) (α_k : ℝ) :
    braidedC4PropDenom m eps p_a p_b α_k ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [braidedC4PropDenom_im, Complex.zero_im] at him
  exact heps (by linarith)

theorem braidedC4PropDenom_inv_re (m eps : ℝ) (p_a p_b : CylMomentum) (α_k : ℝ) :
    ((braidedC4PropDenom m eps p_a p_b α_k)⁻¹).re =
      ((p_a.E + p_b.E) ^ 2 - (p_a.kz + p_b.kz) ^ 2 - α_k ^ 2 - m ^ 2) /
        (((p_a.E + p_b.E) ^ 2 - (p_a.kz + p_b.kz) ^ 2 - α_k ^ 2 - m ^ 2) ^ 2 + eps ^ 2) := by
  rw [Complex.inv_re, Complex.normSq_apply, braidedC4PropDenom_re, braidedC4PropDenom_im]
  ring

theorem braidedC4PropDenom_inv_im (m eps : ℝ) (p_a p_b : CylMomentum) (α_k : ℝ) :
    ((braidedC4PropDenom m eps p_a p_b α_k)⁻¹).im =
      eps / (((p_a.E + p_b.E) ^ 2 - (p_a.kz + p_b.kz) ^ 2 - α_k ^ 2 - m ^ 2) ^ 2 + eps ^ 2) := by
  rw [Complex.inv_im, Complex.normSq_apply, braidedC4PropDenom_re, braidedC4PropDenom_im]
  ring

theorem braidedC4PropDenom_norm_inv_le (m : ℝ) {eps : ℝ} (heps : 0 < eps)
    (p_a p_b : CylMomentum) (α_k : ℝ) :
    ‖(braidedC4PropDenom m eps p_a p_b α_k)⁻¹‖ ≤ eps⁻¹ := by
  rw [norm_inv]
  refine inv_anti₀ heps ?_
  calc eps = |(braidedC4PropDenom m eps p_a p_b α_k).im| := by
        rw [braidedC4PropDenom_im, abs_neg, abs_of_pos heps]
    _ ≤ ‖braidedC4PropDenom m eps p_a p_b α_k‖ := Complex.abs_im_le_norm _

theorem braidedC4PropDenom_symm (m eps : ℝ) (p_a p_b : CylMomentum) (α_k : ℝ) :
    braidedC4PropDenom m eps p_a p_b α_k = braidedC4PropDenom m eps p_b p_a α_k := by
  simp only [braidedC4PropDenom_def, add_comm p_a.E p_b.E, add_comm p_a.kz p_b.kz]

theorem braidedC4PropDenom_opp (m eps : ℝ) {p_a p_b p_c p_d : CylMomentum}
    (hE : p_a.E + p_b.E + p_c.E + p_d.E = 0)
    (hkz : p_a.kz + p_b.kz + p_c.kz + p_d.kz = 0) (α_k : ℝ) :
    braidedC4PropDenom m eps p_a p_b α_k = braidedC4PropDenom m eps p_c p_d α_k := by
  have h1 : p_a.E + p_b.E = -(p_c.E + p_d.E) := by linarith
  have h2 : p_a.kz + p_b.kz = -(p_c.kz + p_d.kz) := by linarith
  simp only [braidedC4PropDenom_def, h1, h2, neg_sq]

theorem braidedC4PropDenom_inv_eq_cylFeynmanProp (m eps : ℝ) (heps : 0 < eps)
    (p_a p_b : CylMomentum) (l_k : ℤ) (α_k : ℝ) :
    (braidedC4PropDenom m eps p_a p_b α_k)⁻¹ =
      cylFeynmanProp m eps heps ⟨p_a.E + p_b.E, α_k, l_k, p_a.kz + p_b.kz⟩ := by
  rw [braidedC4PropDenom_def, cylFeynmanProp_def, CylMomentum.minkSq_def]
  congr 1; push_cast; ring

theorem continuous_braidedC4PropDenom_inv (m : ℝ) {eps : ℝ} (heps : eps ≠ 0)
    (p_a p_b : CylMomentum) :
    Continuous (fun α_k : ℝ ↦ (braidedC4PropDenom m eps p_a p_b α_k)⁻¹) := by
  refine Continuous.inv₀ ?_ (braidedC4PropDenom_ne_zero m heps p_a p_b)
  exact (Complex.continuous_ofReal.comp
    (continuous_const.sub (continuous_pow 2) |>.sub continuous_const)).sub continuous_const

/-- Real radial triple-Bessel factor appearing in the braided 4-point channel integral:
`α_k * (-1)^(l_a + l_b) * F_{l_a, l_b, -(l_a + l_b)}(α_a, α_b, α_k) *
F_{l_c, l_d, -(l_c + l_d)}(α_c, α_d, α_k)`. -/
def braidedC4RadialFactor (p_a p_b p_c p_d : CylMomentum) (α_k : ℝ) : ℝ :=
  α_k * ((-1 : ℝ) ^ (p_a.l + p_b.l)) *
    cylTripleBessel p_a.l p_b.l (-(p_a.l + p_b.l)) p_a.α p_b.α α_k *
    cylTripleBessel p_c.l p_d.l (-(p_c.l + p_d.l)) p_c.α p_d.α α_k

theorem braidedC4RadialFactor_def (p_a p_b p_c p_d : CylMomentum) (α_k : ℝ) :
    braidedC4RadialFactor p_a p_b p_c p_d α_k =
      α_k * ((-1 : ℝ) ^ (p_a.l + p_b.l)) *
        cylTripleBessel p_a.l p_b.l (-(p_a.l + p_b.l)) p_a.α p_b.α α_k *
        cylTripleBessel p_c.l p_d.l (-(p_c.l + p_d.l)) p_c.α p_d.α α_k := by rfl

/-- Repaired single-channel integrand for `\label{DDSDSbraided}` (L820–822), including the
internal propagator sign `(-1)^(p_a.l + p_b.l)`, the conserved vertex orders `-(p_a.l + p_b.l)`
and `-(p_c.l + p_d.l)`, and the Minkowski Feynman denominator `braidedC4PropDenom`. -/
def braidedC4ChannelIntegrand (m eps : ℝ) (p_a p_b p_c p_d : CylMomentum) (α_k : ℝ) : ℂ :=
  (α_k : ℂ) * ((-1 : ℂ) ^ (p_a.l + p_b.l)) *
    ((cylTripleBessel p_a.l p_b.l (-(p_a.l + p_b.l)) p_a.α p_b.α α_k : ℝ) : ℂ) *
    ((cylTripleBessel p_c.l p_d.l (-(p_c.l + p_d.l)) p_c.α p_d.α α_k : ℝ) : ℂ) *
    (braidedC4PropDenom m eps p_a p_b α_k)⁻¹

theorem braidedC4ChannelIntegrand_def (m eps : ℝ) (p_a p_b p_c p_d : CylMomentum) (α_k : ℝ) :
    braidedC4ChannelIntegrand m eps p_a p_b p_c p_d α_k =
      (α_k : ℂ) * ((-1 : ℂ) ^ (p_a.l + p_b.l)) *
        ((cylTripleBessel p_a.l p_b.l (-(p_a.l + p_b.l)) p_a.α p_b.α α_k : ℝ) : ℂ) *
        ((cylTripleBessel p_c.l p_d.l (-(p_c.l + p_d.l)) p_c.α p_d.α α_k : ℝ) : ℂ) *
        (braidedC4PropDenom m eps p_a p_b α_k)⁻¹ := by rfl

theorem braidedC4ChannelIntegrand_eq_radialFactor (m eps : ℝ)
    (p_a p_b p_c p_d : CylMomentum) (α_k : ℝ) :
    braidedC4ChannelIntegrand m eps p_a p_b p_c p_d α_k =
      (braidedC4RadialFactor p_a p_b p_c p_d α_k : ℂ) *
        (braidedC4PropDenom m eps p_a p_b α_k)⁻¹ := by
  simp only [braidedC4ChannelIntegrand_def, braidedC4RadialFactor_def, Complex.ofReal_mul,
    Complex.ofReal_zpow, Complex.ofReal_neg, Complex.ofReal_one]

/-- Radial channel integral `∫_0^∞ dα_k` of `braidedC4ChannelIntegrand`. -/
def braidedC4ChannelIntegral (m eps : ℝ) (p_a p_b p_c p_d : CylMomentum) : ℂ :=
  ∫ α_k in Ioi (0 : ℝ), braidedC4ChannelIntegrand m eps p_a p_b p_c p_d α_k

theorem braidedC4ChannelIntegral_def (m eps : ℝ) (p_a p_b p_c p_d : CylMomentum) :
    braidedC4ChannelIntegral m eps p_a p_b p_c p_d =
      ∫ α_k in Ioi (0 : ℝ), braidedC4ChannelIntegrand m eps p_a p_b p_c p_d α_k := by rfl

/-- Repaired braided 4-point tree-level 1PI amplitude (`\label{DDSDSbraided}` L818–823) with
unique external braiding phase `exp (-i * braidPhaseFin lam p)` and `s + t + u` channel sum. -/
def braidedC4Amplitude (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (p : Fin 4 → CylMomentum) : ℂ :=
  if ∑ i : Fin 4, (p i).l = 0 then
    (-Complex.I * hbar) ^ 3 * (g / 6 : ℂ) ^ 2 * ((2 * Real.pi : ℝ) ^ 3 : ℂ) *
      (∏ i : Fin 4, cylFeynmanProp m eps heps (p i)) *
      Complex.exp (-Complex.I * (braidPhaseFin lam p : ℂ)) *
      (braidedC4ChannelIntegral m eps (p 0) (p 1) (p 2) (p 3) +
       braidedC4ChannelIntegral m eps (p 0) (p 2) (p 1) (p 3) +
       braidedC4ChannelIntegral m eps (p 0) (p 3) (p 1) (p 2))
  else 0

theorem braidedC4Amplitude_def (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (p : Fin 4 → CylMomentum) :
    braidedC4Amplitude lam g m eps heps hbar p =
      if ∑ i : Fin 4, (p i).l = 0 then
        (-Complex.I * hbar) ^ 3 * (g / 6 : ℂ) ^ 2 * ((2 * Real.pi : ℝ) ^ 3 : ℂ) *
          (∏ i : Fin 4, cylFeynmanProp m eps heps (p i)) *
          Complex.exp (-Complex.I * (braidPhaseFin lam p : ℂ)) *
          (braidedC4ChannelIntegral m eps (p 0) (p 1) (p 2) (p 3) +
           braidedC4ChannelIntegral m eps (p 0) (p 2) (p 1) (p 3) +
           braidedC4ChannelIntegral m eps (p 0) (p 3) (p 1) (p 2))
      else 0 := by rfl

@[simp] theorem braidedC4Amplitude_of_sum_zero (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    {p : Fin 4 → CylMomentum} (hl : ∑ i : Fin 4, (p i).l = 0) :
    braidedC4Amplitude lam g m eps heps hbar p =
      (-Complex.I * hbar) ^ 3 * (g / 6 : ℂ) ^ 2 * ((2 * Real.pi : ℝ) ^ 3 : ℂ) *
        (∏ i : Fin 4, cylFeynmanProp m eps heps (p i)) *
        Complex.exp (-Complex.I * (braidPhaseFin lam p : ℂ)) *
        (braidedC4ChannelIntegral m eps (p 0) (p 1) (p 2) (p 3) +
         braidedC4ChannelIntegral m eps (p 0) (p 2) (p 1) (p 3) +
         braidedC4ChannelIntegral m eps (p 0) (p 3) (p 1) (p 2)) := by
  rw [braidedC4Amplitude_def, ite_eq_left_iff.mpr fun h ↦ absurd hl h]

@[simp] theorem braidedC4Amplitude_of_sum_ne_zero (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    {p : Fin 4 → CylMomentum} (hl : ∑ i : Fin 4, (p i).l ≠ 0) :
    braidedC4Amplitude lam g m eps heps hbar p = 0 := by
  rw [braidedC4Amplitude_def, ite_eq_right_iff.mpr fun h ↦ absurd h hl]

/-- Outside `( |a - b|, a + b )`, `cylTripleBessel l₁ l₂ l₃ a b r` vanishes for `0 < a, b, r`
and `l₁ + l₂ + l₃ = 0`. -/
theorem cylTripleBessel_eq_zero_of_not_mem {l₁ l₂ l₃ : ℤ} (hl : l₁ + l₂ + l₃ = 0)
    {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hout : r < |a - b| ∨ a + b < r) :
    cylTripleBessel l₁ l₂ l₃ a b r = 0 := by
  rw [cylTripleBessel_def]
  refine Real.tripleBesselIntegral_eq_zero_of_lt hl ha hb hr ?_
  rcases hout with h | h
  · rcases le_or_gt a b with hab | hab
    · rw [abs_of_nonpos (sub_nonpos.mpr hab)] at h; exact Or.inr (Or.inl (by linarith))
    · rw [abs_of_pos (sub_pos.mpr hab)] at h; exact Or.inr (Or.inr (by linarith))
  · exact Or.inl h

/-- Compact radial support: `braidedC4RadialFactor` vanishes on `Ioi 0` outside
`[max |p_a.α - p_b.α| |p_c.α - p_d.α|, min (p_a.α + p_b.α) (p_c.α + p_d.α)]`. -/
theorem braidedC4RadialFactor_eq_zero_of_not_mem {p_a p_b p_c p_d : CylMomentum}
    (ha : 0 < p_a.α) (hb : 0 < p_b.α) (hc : 0 < p_c.α) (hd : 0 < p_d.α)
    {α_k : ℝ} (hk : 0 < α_k)
    (hout : α_k < max |p_a.α - p_b.α| |p_c.α - p_d.α| ∨
      min (p_a.α + p_b.α) (p_c.α + p_d.α) < α_k) :
    braidedC4RadialFactor p_a p_b p_c p_d α_k = 0 := by
  rw [braidedC4RadialFactor_def]
  rcases hout with h | h
  · rcases lt_max_iff.mp h with h1 | h2
    · rw [cylTripleBessel_eq_zero_of_not_mem (by omega) ha hb hk (Or.inl h1), mul_zero,
        zero_mul]
    · rw [cylTripleBessel_eq_zero_of_not_mem (by omega) hc hd hk (Or.inl h2), mul_zero]
  · rcases min_lt_iff.mp h with h1 | h2
    · rw [cylTripleBessel_eq_zero_of_not_mem (by omega) ha hb hk (Or.inr h1), mul_zero,
        zero_mul]
    · rw [cylTripleBessel_eq_zero_of_not_mem (by omega) hc hd hk (Or.inr h2), mul_zero]

/-- Compact radial support of `braidedC4ChannelIntegrand`. -/
theorem braidedC4ChannelIntegrand_eq_zero_of_not_mem (m eps : ℝ)
    {p_a p_b p_c p_d : CylMomentum}
    (ha : 0 < p_a.α) (hb : 0 < p_b.α) (hc : 0 < p_c.α) (hd : 0 < p_d.α)
    {α_k : ℝ} (hk : 0 < α_k)
    (hout : α_k < max |p_a.α - p_b.α| |p_c.α - p_d.α| ∨
      min (p_a.α + p_b.α) (p_c.α + p_d.α) < α_k) :
    braidedC4ChannelIntegrand m eps p_a p_b p_c p_d α_k = 0 := by
  rw [braidedC4ChannelIntegrand_eq_radialFactor,
    braidedC4RadialFactor_eq_zero_of_not_mem ha hb hc hd hk hout, Complex.ofReal_zero, zero_mul]

/-- When the radial triangle intervals `[|p_a.α - p_b.α|, p_a.α + p_b.α]` and
`[|p_c.α - p_d.α|, p_c.α + p_d.α]` do not overlap in an open interval,
`braidedC4ChannelIntegral` vanishes. -/
theorem braidedC4ChannelIntegral_eq_zero_of_disjoint (m eps : ℝ)
    {p_a p_b p_c p_d : CylMomentum}
    (ha : 0 < p_a.α) (hb : 0 < p_b.α) (hc : 0 < p_c.α) (hd : 0 < p_d.α)
    (hdisj : min (p_a.α + p_b.α) (p_c.α + p_d.α) ≤
      max |p_a.α - p_b.α| |p_c.α - p_d.α|) :
    braidedC4ChannelIntegral m eps p_a p_b p_c p_d = 0 := by
  set L : ℝ := max |p_a.α - p_b.α| |p_c.α - p_d.α|
  have hae : braidedC4ChannelIntegrand m eps p_a p_b p_c p_d =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      0 := by
    have hnull : volume ({L} : Set ℝ) = 0 := measure_singleton L
    have hmem : ∀ᵐ α_k ∂(volume.restrict (Ioi (0 : ℝ))), α_k ∈ Ioi (0 : ℝ) ∧ α_k ≠ L := by
      refine (ae_restrict_mem measurableSet_Ioi).and ?_
      rw [ae_iff, Measure.restrict_apply₀' measurableSet_Ioi.nullMeasurableSet]
      have hsub : {α_k : ℝ | ¬ α_k ≠ L} ∩ Ioi 0 ⊆ {L} := fun x hx ↦ by
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, not_not, Set.mem_singleton_iff] at hx ⊢
        exact hx.1
      exact measure_mono_null hsub hnull
    filter_upwards [hmem] with α_k ⟨hpos, hne⟩
    refine braidedC4ChannelIntegrand_eq_zero_of_not_mem m eps ha hb hc hd hpos ?_
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl hlt
    · exact Or.inr (lt_of_le_of_lt hdisj hgt)
  rw [braidedC4ChannelIntegral_def, integral_congr_ae hae]
  simp

private def triCos1 (a b r : ℝ) : ℝ := (b ^ 2 + r ^ 2 - a ^ 2) / (2 * b * r)
private def triCos2 (a b r : ℝ) : ℝ := (a ^ 2 + r ^ 2 - b ^ 2) / (2 * a * r)
private def triCos3 (a b r : ℝ) : ℝ := (a ^ 2 + b ^ 2 - r ^ 2) / (2 * a * b)
private def triHeronSq (a b r : ℝ) : ℝ := (r ^ 2 - (a - b) ^ 2) * ((a + b) ^ 2 - r ^ 2)

private def triEval (l₁ l₂ l₃ : ℤ) (a b r : ℝ) : ℝ :=
  (-1 : ℝ) ^ l₃ *
    Real.cos ((l₁ : ℝ) * Real.arccos (triCos2 a b r) -
      (l₂ : ℝ) * Real.arccos (triCos1 a b r)) /
    ((Real.pi / 2) * Real.sqrt (triHeronSq a b r))

private lemma measurable_triEval (l₁ l₂ l₃ : ℤ) (a b : ℝ) : Measurable (triEval l₁ l₂ l₃ a b) := by
  have hc1 : Measurable (triCos1 a b) := by
    unfold triCos1; fun_prop
  have hc2 : Measurable (triCos2 a b) := by
    unfold triCos2; fun_prop
  have hh : Measurable (triHeronSq a b) := by
    unfold triHeronSq; fun_prop
  have harc1 : Measurable (fun r ↦ Real.arccos (triCos1 a b r)) :=
    Real.continuous_arccos.measurable.comp hc1
  have harc2 : Measurable (fun r ↦ Real.arccos (triCos2 a b r)) :=
    Real.continuous_arccos.measurable.comp hc2
  unfold triEval
  exact (measurable_const.mul (Real.continuous_cos.measurable.comp
    ((measurable_const.mul harc2).sub (measurable_const.mul harc1)))).div
    (measurable_const.mul (Real.continuous_sqrt.measurable.comp hh))

/-- Positivity of the Heron factor `(r² - (a - b)²) ((a + b)² - r²)` on `(|a - b|, a + b)`. -/
theorem triHeronSq_pos {a b r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlo : |a - b| < r) (hhi : r < a + b) :
    0 < (r ^ 2 - (a - b) ^ 2) * ((a + b) ^ 2 - r ^ 2) := by
  have hr : 0 < r := lt_of_le_of_lt (abs_nonneg _) hlo
  obtain ⟨h1, h2⟩ := abs_lt.mp hlo
  have hf1 : 0 < r ^ 2 - (a - b) ^ 2 := by
    have : r ^ 2 - (a - b) ^ 2 = (r - (a - b)) * (r + (a - b)) := by ring
    rw [this]; exact mul_pos (by linarith) (by linarith)
  have hf2 : 0 < (a + b) ^ 2 - r ^ 2 := by
    have : (a + b) ^ 2 - r ^ 2 = (a + b - r) * (a + b + r) := by ring
    rw [this]; exact mul_pos (by linarith) (by linarith)
  exact mul_pos hf1 hf2

/-- Strict `(-1, 1)` bounds on the triangle law-of-cosines quotients on `(|a - b|, a + b)`. -/
theorem triCos_bounds {a b r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlo : |a - b| < r) (hhi : r < a + b) :
    (-1 < (b ^ 2 + r ^ 2 - a ^ 2) / (2 * b * r) ∧
      (b ^ 2 + r ^ 2 - a ^ 2) / (2 * b * r) < 1) ∧
    (-1 < (a ^ 2 + r ^ 2 - b ^ 2) / (2 * a * r) ∧
      (a ^ 2 + r ^ 2 - b ^ 2) / (2 * a * r) < 1) ∧
    (-1 < (a ^ 2 + b ^ 2 - r ^ 2) / (2 * a * b) ∧
      (a ^ 2 + b ^ 2 - r ^ 2) / (2 * a * b) < 1) := by
  have hr : 0 < r := lt_of_le_of_lt (abs_nonneg _) hlo
  obtain ⟨h1, h2⟩ := abs_lt.mp hlo
  have h1_c1 : 0 < 1 - (b ^ 2 + r ^ 2 - a ^ 2) / (2 * b * r) := by
    rw [show 1 - (b ^ 2 + r ^ 2 - a ^ 2) / (2 * b * r) =
      (a - (b - r)) * (a + (b - r)) / (2 * b * r) by field_simp; ring]
    exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  have h2_c1 : 0 < 1 + (b ^ 2 + r ^ 2 - a ^ 2) / (2 * b * r) := by
    rw [show 1 + (b ^ 2 + r ^ 2 - a ^ 2) / (2 * b * r) =
      (b + r - a) * (b + r + a) / (2 * b * r) by field_simp; ring]
    exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  have h1_c2 : 0 < 1 - (a ^ 2 + r ^ 2 - b ^ 2) / (2 * a * r) := by
    rw [show 1 - (a ^ 2 + r ^ 2 - b ^ 2) / (2 * a * r) =
      (b - (a - r)) * (b + (a - r)) / (2 * a * r) by field_simp; ring]
    exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  have h2_c2 : 0 < 1 + (a ^ 2 + r ^ 2 - b ^ 2) / (2 * a * r) := by
    rw [show 1 + (a ^ 2 + r ^ 2 - b ^ 2) / (2 * a * r) =
      (a + r - b) * (a + r + b) / (2 * a * r) by field_simp; ring]
    exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  have h1_c3 : 0 < 1 - (a ^ 2 + b ^ 2 - r ^ 2) / (2 * a * b) := by
    rw [show 1 - (a ^ 2 + b ^ 2 - r ^ 2) / (2 * a * b) =
      (r - (a - b)) * (r + (a - b)) / (2 * a * b) by field_simp; ring]
    exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  have h2_c3 : 0 < 1 + (a ^ 2 + b ^ 2 - r ^ 2) / (2 * a * b) := by
    rw [show 1 + (a ^ 2 + b ^ 2 - r ^ 2) / (2 * a * b) =
      (a + b - r) * (a + b + r) / (2 * a * b) by field_simp; ring]
    exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Exact Heron-angle formula for `cylTripleBessel` on the open triangle interval
`(|a - b|, a + b)`. -/
theorem cylTripleBessel_eq_of_Ioo {l₁ l₂ l₃ : ℤ} (hl : l₁ + l₂ + l₃ = 0)
    {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hlo : |a - b| < r) (hhi : r < a + b) :
    cylTripleBessel l₁ l₂ l₃ a b r =
      (-1 : ℝ) ^ l₃ *
        Real.cos ((l₁ : ℝ) * Real.arccos ((a ^ 2 + r ^ 2 - b ^ 2) / (2 * a * r)) -
          (l₂ : ℝ) * Real.arccos ((b ^ 2 + r ^ 2 - a ^ 2) / (2 * b * r))) /
        ((Real.pi / 2) * Real.sqrt ((r ^ 2 - (a - b) ^ 2) * ((a + b) ^ 2 - r ^ 2))) := by
  have hr : 0 < r := lt_of_le_of_lt (abs_nonneg _) hlo
  have hΔ : 0 < triHeronSq a b r := triHeronSq_pos ha hb hlo hhi
  obtain ⟨hc1b, hc2b, hc3b⟩ := triCos_bounds ha hb hlo hhi
  set c₁ := triCos1 a b r
  set c₂ := triCos2 a b r
  set c₃ := triCos3 a b r
  set υ₁ := Real.arccos c₁
  set υ₂ := Real.arccos c₂
  set υ₃ := Real.arccos c₃
  have hυ₁ : 0 < υ₁ := Real.arccos_pos.mpr hc1b.2
  have hυ₁_lt : υ₁ < Real.pi := Real.arccos_lt_pi.mpr hc1b.1
  have hυ₂ : 0 < υ₂ := Real.arccos_pos.mpr hc2b.2
  have hυ₂_lt : υ₂ < Real.pi := Real.arccos_lt_pi.mpr hc2b.1
  have hυ₃ : 0 < υ₃ := Real.arccos_pos.mpr hc3b.2
  have hυ₃_lt : υ₃ < Real.pi := Real.arccos_lt_pi.mpr hc3b.1
  have hcos1 : Real.cos υ₁ = c₁ := Real.cos_arccos hc1b.1.le hc1b.2.le
  have hcos2 : Real.cos υ₂ = c₂ := Real.cos_arccos hc2b.1.le hc2b.2.le
  have hcos3 : Real.cos υ₃ = c₃ := Real.cos_arccos hc3b.1.le hc3b.2.le
  have hsq1 : 1 - c₁ ^ 2 = triHeronSq a b r / (2 * b * r) ^ 2 := by
    dsimp only [c₁, triCos1, triHeronSq]; field_simp; ring
  have hsq2 : 1 - c₂ ^ 2 = triHeronSq a b r / (2 * a * r) ^ 2 := by
    dsimp only [c₂, triCos2, triHeronSq]; field_simp; ring
  have hsq3 : 1 - c₃ ^ 2 = triHeronSq a b r / (2 * a * b) ^ 2 := by
    dsimp only [c₃, triCos3, triHeronSq]; field_simp; ring
  have hsin1 : Real.sin υ₁ = Real.sqrt (triHeronSq a b r) / (2 * b * r) := by
    rw [Real.sin_arccos, hsq1, Real.sqrt_div hΔ.le, Real.sqrt_sq (by positivity)]
  have hsin2 : Real.sin υ₂ = Real.sqrt (triHeronSq a b r) / (2 * a * r) := by
    rw [Real.sin_arccos, hsq2, Real.sqrt_div hΔ.le, Real.sqrt_sq (by positivity)]
  have hsin3 : Real.sin υ₃ = Real.sqrt (triHeronSq a b r) / (2 * a * b) := by
    rw [Real.sin_arccos, hsq3, Real.sqrt_div hΔ.le, Real.sqrt_sq (by positivity)]
  have h12_sum_pos : 0 < c₁ + c₂ := by
    dsimp only [c₁, c₂, triCos1, triCos2]
    rw [show (b ^ 2 + r ^ 2 - a ^ 2) / (2 * b * r) + (a ^ 2 + r ^ 2 - b ^ 2) / (2 * a * r) =
      (a + b) * (r ^ 2 - (a - b) ^ 2) / (2 * a * b * r) by field_simp; ring]
    obtain ⟨h1, h2⟩ := abs_lt.mp hlo
    have hr2 : 0 < r ^ 2 - (a - b) ^ 2 := by
      have : r ^ 2 - (a - b) ^ 2 = (r - (a - b)) * (r + (a - b)) := by ring
      rw [this]; exact mul_pos (by linarith) (by linarith)
    positivity
  have h12_lt_pi : υ₁ + υ₂ < Real.pi := by
    have hcos_lt : Real.cos (Real.pi - υ₂) < Real.cos υ₁ := by
      rw [Real.cos_pi_sub, hcos1, hcos2]; linarith
    have hlt : υ₁ < Real.pi - υ₂ := lt_of_not_ge fun hge ↦
      not_le.mpr hcos_lt (Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith, by linarith⟩ ⟨hυ₁.le, hυ₁_lt.le⟩ hge)
    linarith
  have hcos_12 : Real.cos (υ₁ + υ₂) = Real.cos (Real.pi - υ₃) := by
    rw [Real.cos_add, Real.cos_pi_sub, hcos1, hcos2, hcos3, hsin1, hsin2]
    have hsqΔ : Real.sqrt (triHeronSq a b r) * Real.sqrt (triHeronSq a b r) =
        triHeronSq a b r := Real.mul_self_sqrt hΔ.le
    calc c₁ * c₂ - (Real.sqrt (triHeronSq a b r) / (2 * b * r)) *
          (Real.sqrt (triHeronSq a b r) / (2 * a * r))
        = c₁ * c₂ - (Real.sqrt (triHeronSq a b r) * Real.sqrt (triHeronSq a b r)) /
            (4 * a * b * r ^ 2) := by ring
      _ = c₁ * c₂ - triHeronSq a b r / (4 * a * b * r ^ 2) := by rw [hsqΔ]
      _ = -c₃ := by dsimp only [c₁, c₂, c₃, triCos1, triCos2, triCos3, triHeronSq]; field_simp; ring
  have hsum : υ₁ + υ₂ + υ₃ = Real.pi := by
    have h12_eq := Real.strictAntiOn_cos.injOn
      ⟨by linarith, h12_lt_pi.le⟩ ⟨by linarith, by linarith⟩ hcos_12
    linarith
  have hlaw1 : a ^ 2 = b ^ 2 + r ^ 2 - 2 * b * r * Real.cos υ₁ := by
    rw [hcos1]; dsimp only [c₁, triCos1]; field_simp; ring
  have hlaw2 : b ^ 2 = a ^ 2 + r ^ 2 - 2 * a * r * Real.cos υ₂ := by
    rw [hcos2]; dsimp only [c₂, triCos2]; field_simp; ring
  have hlaw3 : r ^ 2 = a ^ 2 + b ^ 2 - 2 * a * b * Real.cos υ₃ := by
    rw [hcos3]; dsimp only [c₃, triCos3]; field_simp; ring
  rw [cylTripleBessel_def, Real.tripleBesselIntegral_of_triangle hl ha hb hr hυ₁ hυ₂ hυ₃
    hsum hlaw1 hlaw2 hlaw3, hsin3]
  have hden : Real.pi * a * b * (Real.sqrt (triHeronSq a b r) / (2 * a * b)) =
      (Real.pi / 2) * Real.sqrt (triHeronSq a b r) := by field_simp
  rw [hden]
  rfl

private lemma cylTripleBessel_eq_triEval_of_Ioo {l₁ l₂ l₃ : ℤ} (hl : l₁ + l₂ + l₃ = 0)
    {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : r ∈ Ioo |a - b| (a + b)) :
    cylTripleBessel l₁ l₂ l₃ a b r = triEval l₁ l₂ l₃ a b r :=
  cylTripleBessel_eq_of_Ioo hl ha hb hr.1 hr.2

/-- Heron upper bound on `|cylTripleBessel l₁ l₂ l₃ a b r|` inside `Ioo |a - b| (a + b)`. -/
theorem cylTripleBessel_abs_le_of_Ioo {l₁ l₂ l₃ : ℤ} (hl : l₁ + l₂ + l₃ = 0)
    {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : r ∈ Ioo |a - b| (a + b)) :
    |cylTripleBessel l₁ l₂ l₃ a b r| ≤
      2 / (Real.pi * Real.sqrt ((r ^ 2 - (a - b) ^ 2) * ((a + b) ^ 2 - r ^ 2))) := by
  rw [cylTripleBessel_eq_of_Ioo hl ha hb hr.1 hr.2, abs_div, abs_mul, abs_zpow, abs_neg,
    abs_one, one_zpow, one_mul]
  have hΔ : 0 < (r ^ 2 - (a - b) ^ 2) * ((a + b) ^ 2 - r ^ 2) :=
    triHeronSq_pos ha hb hr.1 hr.2
  have hden_pos : 0 < (Real.pi / 2) *
      Real.sqrt ((r ^ 2 - (a - b) ^ 2) * ((a + b) ^ 2 - r ^ 2)) :=
    mul_pos (half_pos Real.pi_pos) (Real.sqrt_pos.mpr hΔ)
  rw [abs_of_pos hden_pos]
  calc |Real.cos _| / ((Real.pi / 2) *
        Real.sqrt ((r ^ 2 - (a - b) ^ 2) * ((a + b) ^ 2 - r ^ 2)))
      ≤ 1 / ((Real.pi / 2) * Real.sqrt ((r ^ 2 - (a - b) ^ 2) * ((a + b) ^ 2 - r ^ 2))) :=
        div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hden_pos.le
    _ = 2 / (Real.pi * Real.sqrt ((r ^ 2 - (a - b) ^ 2) * ((a + b) ^ 2 - r ^ 2))) := by
        field_simp

/-- Strict positivity of `cylTripleBessel 0 0 0 a b r` on `Ioo |a - b| (a + b)`. -/
theorem cylTripleBessel_zero_pos_of_Ioo {a b r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : r ∈ Ioo |a - b| (a + b)) :
    0 < cylTripleBessel 0 0 0 a b r := by
  rw [cylTripleBessel_eq_of_Ioo rfl ha hb hr.1 hr.2]
  simp only [zpow_zero, Int.cast_zero, zero_mul, sub_zero, Real.cos_zero, one_mul]
  have hΔ := triHeronSq_pos ha hb hr.1 hr.2
  exact div_pos zero_lt_one (mul_pos (half_pos Real.pi_pos) (Real.sqrt_pos.mpr hΔ))

/-- Measurability on `Ioi 0` of `r ↦ cylTripleBessel l₁ l₂ l₃ a b r` when `l₁ + l₂ + l₃ = 0`
and `0 < a, b`. -/
theorem aestronglyMeasurable_cylTripleBessel_Ioi {l₁ l₂ l₃ : ℤ} (hl : l₁ + l₂ + l₃ = 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    AEStronglyMeasurable (cylTripleBessel l₁ l₂ l₃ a b) (volume.restrict (Ioi (0 : ℝ))) := by
  let g : ℝ → ℝ := fun r ↦ if r ∈ Ioo |a - b| (a + b) then triEval l₁ l₂ l₃ a b r else 0
  have hg_meas : Measurable g :=
    Measurable.ite measurableSet_Ioo (measurable_triEval l₁ l₂ l₃ a b) measurable_const
  refine hg_meas.aestronglyMeasurable.congr ?_
  have hnull : volume ({|a - b|, a + b} : Set ℝ) = 0 :=
    (Set.finite_singleton (a + b)).insert |a - b| |>.measure_zero volume
  have hmem : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      r ∈ Ioi (0 : ℝ) ∧ r ≠ |a - b| ∧ r ≠ a + b := by
    refine (ae_restrict_mem measurableSet_Ioi).and ?_
    rw [ae_iff, Measure.restrict_apply₀' measurableSet_Ioi.nullMeasurableSet]
    have hsub : {r : ℝ | ¬ (r ≠ |a - b| ∧ r ≠ a + b)} ∩ Ioi 0 ⊆ {|a - b|, a + b} := fun x hx ↦ by
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, not_and, not_not, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx ⊢
      by_cases h1 : x = |a - b|
      · exact Or.inl h1
      · exact Or.inr (hx.1 h1)
    exact measure_mono_null hsub hnull
  filter_upwards [hmem] with r ⟨hrpos, hne1, hne2⟩
  dsimp only [g]
  by_cases hmem_Ioo : r ∈ Ioo |a - b| (a + b)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem_Ioo h,
      cylTripleBessel_eq_triEval_of_Ioo hl ha hb hmem_Ioo]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem_Ioo,
      cylTripleBessel_eq_zero_of_not_mem hl ha hb hrpos]
    rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
    · exact Or.inl hlt1
    · rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
      · exact absurd ⟨hgt1, hlt2⟩ hmem_Ioo
      · exact Or.inr hgt2

theorem aestronglyMeasurable_braidedC4RadialFactor_Ioi {p_a p_b p_c p_d : CylMomentum}
    (ha : 0 < p_a.α) (hb : 0 < p_b.α) (hc : 0 < p_c.α) (hd : 0 < p_d.α) :
    AEStronglyMeasurable (braidedC4RadialFactor p_a p_b p_c p_d)
      (volume.restrict (Ioi (0 : ℝ))) := by
  have hm1 := aestronglyMeasurable_cylTripleBessel_Ioi (l₁ := p_a.l) (l₂ := p_b.l)
    (l₃ := -(p_a.l + p_b.l)) (by omega) ha hb
  have hm2 := aestronglyMeasurable_cylTripleBessel_Ioi (l₁ := p_c.l) (l₂ := p_d.l)
    (l₃ := -(p_c.l + p_d.l)) (by omega) hc hd
  change AEStronglyMeasurable (fun r ↦ r * ((-1 : ℝ) ^ (p_a.l + p_b.l)) *
    cylTripleBessel p_a.l p_b.l (-(p_a.l + p_b.l)) p_a.α p_b.α r *
    cylTripleBessel p_c.l p_d.l (-(p_c.l + p_d.l)) p_c.α p_d.α r) _
  exact (((continuous_id.aestronglyMeasurable.mul aestronglyMeasurable_const).mul hm1).mul hm2)

private lemma heron_prod_lower_bound {a b c d L U r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hL : L = max |a - b| |c - d|)
    (hU : U = min (a + b) (c + d)) (hLpos : 0 < L)
    (hr : r ∈ Ioo L U) :
    L * (a + b) * L * (c + d) * abs (|a - b| - |c - d|) * |(a + b) - (c + d)| *
        (r - L) * (U - r) ≤
      triHeronSq a b r * triHeronSq c d r := by
  have h1 : |a - b| ≤ L := hL ▸ le_max_left _ _
  have h2 : |c - d| ≤ L := hL ▸ le_max_right _ _
  have h3 : U ≤ a + b := hU ▸ min_le_left _ _
  have h4 : U ≤ c + d := hU ▸ min_le_right _ _
  have hlo1 : abs (|a - b| - |c - d|) * (r - L) ≤ (r - |a - b|) * (r - |c - d|) := by
    rcases le_total |a - b| |c - d| with hle | hle
    · have hLeq : L = |c - d| := hL ▸ max_eq_right hle
      have habs : abs (|a - b| - |c - d|) = |c - d| - |a - b| :=
        (abs_of_nonpos (sub_nonpos.mpr hle)).trans (by ring)
      rw [hLeq, habs]
      have hrl : 0 < r - |c - d| := by linarith [hr.1]
      nlinarith
    · have hLeq : L = |a - b| := hL ▸ max_eq_left hle
      have habs : abs (|a - b| - |c - d|) = |a - b| - |c - d| := abs_of_nonneg (sub_nonneg.mpr hle)
      rw [hLeq, habs]
      have hrl : 0 < r - |a - b| := by linarith [hr.1]
      nlinarith
  have hhi1 : |(a + b) - (c + d)| * (U - r) ≤ (a + b - r) * (c + d - r) := by
    rcases le_total (a + b) (c + d) with hle | hle
    · have hUeq : U = a + b := hU ▸ min_eq_left hle
      have habs : |(a + b) - (c + d)| = (c + d) - (a + b) :=
        (abs_of_nonpos (sub_nonpos.mpr hle)).trans (by ring)
      rw [hUeq, habs]
      have hur : 0 < (a + b) - r := by linarith [hr.2]
      nlinarith
    · have hUeq : U = c + d := hU ▸ min_eq_right hle
      have habs : |(a + b) - (c + d)| = (a + b) - (c + d) := abs_of_nonneg (sub_nonneg.mpr hle)
      rw [hUeq, habs]
      have hur : 0 < (c + d) - r := by linarith [hr.2]
      nlinarith
  have hplus : L * (a + b) * L * (c + d) ≤
      (r + |a - b|) * (a + b + r) * (r + |c - d|) * (c + d + r) := by
    have hr0 : 0 < r := lt_trans hLpos hr.1
    have hp1 : L ≤ r + |a - b| := by linarith [abs_nonneg (a - b), hr.1]
    have hp2 : a + b ≤ a + b + r := by linarith
    have hp3 : L ≤ r + |c - d| := by linarith [abs_nonneg (c - d), hr.1]
    have hp4 : c + d ≤ c + d + r := by linarith
    gcongr
  have hsplit : triHeronSq a b r * triHeronSq c d r =
      ((r + |a - b|) * (a + b + r) * (r + |c - d|) * (c + d + r)) *
        ((r - |a - b|) * (r - |c - d|)) * ((a + b - r) * (c + d - r)) := by
    dsimp only [triHeronSq]
    calc (r ^ 2 - (a - b) ^ 2) * ((a + b) ^ 2 - r ^ 2) *
          ((r ^ 2 - (c - d) ^ 2) * ((c + d) ^ 2 - r ^ 2))
        = (r ^ 2 - |a - b| ^ 2) * ((a + b) ^ 2 - r ^ 2) *
            ((r ^ 2 - |c - d| ^ 2) * ((c + d) ^ 2 - r ^ 2)) := by rw [sq_abs, sq_abs]
      _ = _ := by ring
  rw [hsplit]
  have hn1 : 0 ≤ abs (|a - b| - |c - d|) * (r - L) :=
    mul_nonneg (abs_nonneg _) (by linarith [hr.1])
  have hn2 : 0 ≤ |(a + b) - (c + d)| * (U - r) := mul_nonneg (abs_nonneg _) (by linarith [hr.2])
  have hn3 : 0 ≤ L * (a + b) * L * (c + d) := by positivity
  have hm1 : 0 ≤ (r + |a - b|) * (a + b + r) * (r + |c - d|) * (c + d + r) := by
    have : 0 < r := lt_trans hLpos hr.1
    positivity
  have hm2 : 0 ≤ (r - |a - b|) * (r - |c - d|) :=
    mul_nonneg (by linarith [hr.1]) (by linarith [hr.1])
  calc L * (a + b) * L * (c + d) * abs (|a - b| - |c - d|) * |(a + b) - (c + d)| *
        (r - L) * (U - r)
      = (L * (a + b) * L * (c + d)) * (abs (|a - b| - |c - d|) * (r - L)) *
          (|(a + b) - (c + d)| * (U - r)) := by ring
    _ ≤ ((r + |a - b|) * (a + b + r) * (r + |c - d|) * (c + d + r)) *
          ((r - |a - b|) * (r - |c - d|)) * ((a + b - r) * (c + d - r)) := by
        gcongr

/-- **Strict `Ioi 0` integrability of `braidedC4RadialFactor`** whenever the endpoint pairs
`{|p_a.α - p_b.α|, p_a.α + p_b.α}` and `{|p_c.α - p_d.α|, p_c.α + p_d.α}` are disjoint
(covering both empty overlap `U ≤ L` and nonempty overlap `L < U`). -/
theorem integrableOn_braidedC4RadialFactor_Ioi (p_a p_b p_c p_d : CylMomentum)
    (ha : 0 < p_a.α) (hb : 0 < p_b.α) (hc : 0 < p_c.α) (hd : 0 < p_d.α)
    (hlo : |p_a.α - p_b.α| ≠ |p_c.α - p_d.α|)
    (hhi : p_a.α + p_b.α ≠ p_c.α + p_d.α) :
    IntegrableOn (braidedC4RadialFactor p_a p_b p_c p_d) (Ioi (0 : ℝ)) volume := by
  set L : ℝ := max |p_a.α - p_b.α| |p_c.α - p_d.α|
  set U : ℝ := min (p_a.α + p_b.α) (p_c.α + p_d.α)
  by_cases hLU : L < U
  · have hLpos : 0 < L := by
      rcases lt_or_gt_of_ne hlo with h | h
      · exact lt_of_le_of_lt (abs_nonneg _) (h.trans_le (le_max_right _ _))
      · exact lt_of_le_of_lt (abs_nonneg _) (h.trans_le (le_max_left _ _))
    set M : ℝ := (L + U) / 2
    have hLM : L < M := by dsimp only [M]; linarith
    have hMU : M < U := by dsimp only [M]; linarith
    set K₀ : ℝ := L * (p_a.α + p_b.α) * L * (p_c.α + p_d.α) *
      abs (|p_a.α - p_b.α| - |p_c.α - p_d.α|) * |(p_a.α + p_b.α) - (p_c.α + p_d.α)|
    have hK₀_pos : 0 < K₀ :=
      mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hLpos (by linarith)) hLpos) (by linarith))
        (abs_pos.mpr (sub_ne_zero.mpr hlo))) (abs_pos.mpr (sub_ne_zero.mpr hhi))
    set C : ℝ := 4 * U / (Real.pi ^ 2 * Real.sqrt (K₀ * ((U - L) / 2)))
    have hC_pos : 0 < C := by
      have h1 : 0 < U := lt_trans hLpos hLU
      have h2 : 0 < Real.sqrt (K₀ * ((U - L) / 2)) :=
        Real.sqrt_pos.mpr (mul_pos hK₀_pos (by linarith))
      positivity
    have hmeas : AEStronglyMeasurable (braidedC4RadialFactor p_a p_b p_c p_d)
        (volume.restrict (Ioi (0 : ℝ))) :=
      aestronglyMeasurable_braidedC4RadialFactor_Ioi ha hb hc hd
    have hpoint : ∀ r ∈ Ioo L U,
        |braidedC4RadialFactor p_a p_b p_c p_d r| ≤
          4 * U / (Real.pi ^ 2 *
            Real.sqrt (triHeronSq p_a.α p_b.α r * triHeronSq p_c.α p_d.α r)) := by
      intro r hr
      have hr1 : r ∈ Ioo |p_a.α - p_b.α| (p_a.α + p_b.α) :=
        ⟨lt_of_le_of_lt (le_max_left _ _) hr.1, lt_of_lt_of_le hr.2 (min_le_left _ _)⟩
      have hr2 : r ∈ Ioo |p_c.α - p_d.α| (p_c.α + p_d.α) :=
        ⟨lt_of_le_of_lt (le_max_right _ _) hr.1, lt_of_lt_of_le hr.2 (min_le_right _ _)⟩
      have hb1 := cylTripleBessel_abs_le_of_Ioo (l₁ := p_a.l) (l₂ := p_b.l)
        (l₃ := -(p_a.l + p_b.l)) (by omega) ha hb hr1
      have hb2 := cylTripleBessel_abs_le_of_Ioo (l₁ := p_c.l) (l₂ := p_d.l)
        (l₃ := -(p_c.l + p_d.l)) (by omega) hc hd hr2
      have hrpos : 0 < r := lt_trans hLpos hr.1
      rw [braidedC4RadialFactor_def, abs_mul, abs_mul, abs_mul, abs_zpow, abs_neg, abs_one,
        one_zpow, mul_one, abs_of_pos hrpos]
      dsimp only [triHeronSq]
      have hmul : r * |cylTripleBessel p_a.l p_b.l (-(p_a.l + p_b.l)) p_a.α p_b.α r| *
            |cylTripleBessel p_c.l p_d.l (-(p_c.l + p_d.l)) p_c.α p_d.α r| ≤
          U * (2 / (Real.pi *
              Real.sqrt ((r ^ 2 - (p_a.α - p_b.α) ^ 2) * ((p_a.α + p_b.α) ^ 2 - r ^ 2)))) *
            (2 / (Real.pi *
              Real.sqrt ((r ^ 2 - (p_c.α - p_d.α) ^ 2) * ((p_c.α + p_d.α) ^ 2 - r ^ 2)))) := by
        gcongr
        · exact hr.2.le
      refine hmul.trans_eq ?_
      rw [Real.sqrt_mul (triHeronSq_pos ha hb hr1.1 hr1.2).le]
      ring
    have hint_L : IntegrableOn (fun r : ℝ ↦ C * (r - L) ^ (-1 / 2 : ℝ))
        (Ioc L M) volume := by
      have hi := (intervalIntegral.intervalIntegrable_rpow'
        (by norm_num : (-1 : ℝ) < -1 / 2) (a := 0) (b := M - L)).comp_sub_right L
      rw [zero_add, sub_add_cancel, intervalIntegrable_iff_integrableOn_Ioc_of_le hLM.le] at hi
      exact hi.const_mul C
    have hint_R : IntegrableOn (fun r : ℝ ↦ C * (U - r) ^ (-1 / 2 : ℝ))
        (Ioo M U) volume := by
      have hi := ((intervalIntegral.intervalIntegrable_rpow'
        (by norm_num : (-1 : ℝ) < -1 / 2) (a := 0) (b := U - M)).comp_sub_left U).symm
      rw [sub_zero, sub_sub_cancel, intervalIntegrable_iff_integrableOn_Ioo_of_le hMU.le] at hi
      exact hi.const_mul C
    have hint_Ioc : IntegrableOn (braidedC4RadialFactor p_a p_b p_c p_d) (Ioc L M) volume := by
      refine hint_L.mono' (hmeas.mono_set (Ioc_subset_Ioi_self.trans
        (Ioi_subset_Ioi hLpos.le))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr_Ioo : r ∈ Ioo L U := ⟨hr.1, lt_of_le_of_lt hr.2 hMU⟩
      have hUr : (U - L) / 2 ≤ U - r := by dsimp only [M] at hr; linarith [hr.2]
      have hlow : K₀ * ((U - L) / 2) * (r - L) ≤
          triHeronSq p_a.α p_b.α r * triHeronSq p_c.α p_d.α r := by
        have hb0 := heron_prod_lower_bound ha hb hc hd rfl rfl hLpos hr_Ioo
        have h1 : K₀ * ((U - L) / 2) * (r - L) ≤ K₀ * (U - r) * (r - L) := by
          gcongr; linarith [hr.1]
        linarith
      have hsq_le : Real.sqrt (K₀ * ((U - L) / 2) * (r - L)) ≤
          Real.sqrt (triHeronSq p_a.α p_b.α r * triHeronSq p_c.α p_d.α r) :=
        Real.sqrt_le_sqrt hlow
      have hsq_pos : 0 < Real.sqrt (K₀ * ((U - L) / 2) * (r - L)) :=
        Real.sqrt_pos.mpr (mul_pos (mul_pos hK₀_pos (by linarith)) (by linarith [hr.1]))
      rw [Real.norm_eq_abs]
      refine (hpoint r hr_Ioo).trans ?_
      have hle1 : 4 * U / (Real.pi ^ 2 *
            Real.sqrt (triHeronSq p_a.α p_b.α r * triHeronSq p_c.α p_d.α r)) ≤
          4 * U / (Real.pi ^ 2 * Real.sqrt (K₀ * ((U - L) / 2) * (r - L))) := by
        gcongr
      refine hle1.trans_eq ?_
      have hpow : (r - L) ^ (-1 / 2 : ℝ) = (Real.sqrt (r - L))⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by linarith [hr.1])]
        norm_num
      rw [Real.sqrt_mul (mul_pos hK₀_pos (by linarith)).le, hpow]
      dsimp only [C]; ring
    have hint_Ioo_R : IntegrableOn (braidedC4RadialFactor p_a p_b p_c p_d) (Ioo M U) volume := by
      refine hint_R.mono' (hmeas.mono_set (Ioo_subset_Ioi_self.trans
        (Ioi_subset_Ioi (lt_trans hLpos hLM).le))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hr_Ioo : r ∈ Ioo L U := ⟨lt_trans hLM hr.1, hr.2⟩
      have hrL : (U - L) / 2 ≤ r - L := by dsimp only [M] at hr; linarith [hr.1]
      have hlow : K₀ * ((U - L) / 2) * (U - r) ≤
          triHeronSq p_a.α p_b.α r * triHeronSq p_c.α p_d.α r := by
        have hb0 := heron_prod_lower_bound ha hb hc hd rfl rfl hLpos hr_Ioo
        have h1 : K₀ * ((U - L) / 2) * (U - r) ≤ K₀ * (r - L) * (U - r) := by
          gcongr; linarith [hr.2]
        linarith
      have hsq_le : Real.sqrt (K₀ * ((U - L) / 2) * (U - r)) ≤
          Real.sqrt (triHeronSq p_a.α p_b.α r * triHeronSq p_c.α p_d.α r) :=
        Real.sqrt_le_sqrt hlow
      have hsq_pos : 0 < Real.sqrt (K₀ * ((U - L) / 2) * (U - r)) :=
        Real.sqrt_pos.mpr (mul_pos (mul_pos hK₀_pos (by linarith)) (by linarith [hr.2]))
      rw [Real.norm_eq_abs]
      refine (hpoint r hr_Ioo).trans ?_
      have hle1 : 4 * U / (Real.pi ^ 2 *
            Real.sqrt (triHeronSq p_a.α p_b.α r * triHeronSq p_c.α p_d.α r)) ≤
          4 * U / (Real.pi ^ 2 * Real.sqrt (K₀ * ((U - L) / 2) * (U - r))) := by
        gcongr
      refine hle1.trans_eq ?_
      have hpow : (U - r) ^ (-1 / 2 : ℝ) = (Real.sqrt (U - r))⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by linarith [hr.2])]
        norm_num
      rw [Real.sqrt_mul (mul_pos hK₀_pos (by linarith)).le, hpow]
      dsimp only [C]; ring
    have hint_Ioo : IntegrableOn (braidedC4RadialFactor p_a p_b p_c p_d) (Ioo L U) volume :=
      (hint_Ioc.union hint_Ioo_R).mono_set fun r hr ↦ by
        rcases le_or_gt r M with hrm | hrm
        · exact Or.inl ⟨hr.1, hrm⟩
        · exact Or.inr ⟨hrm, hr.2⟩
    have hint_compl : IntegrableOn (braidedC4RadialFactor p_a p_b p_c p_d)
        (Ioi 0 \ Ioo L U) volume := by
      refine (integrableOn_zero (μ := volume) (s := Ioi 0 \ Ioo L U)).congr_fun_ae ?_
      have hnull : volume ({L, U} : Set ℝ) = 0 :=
        (Set.finite_singleton U).insert L |>.measure_zero volume
      have hmem : ∀ᵐ r ∂(volume.restrict (Ioi 0 \ Ioo L U)),
          r ∈ Ioi (0 : ℝ) \ Ioo L U ∧ r ≠ L ∧ r ≠ U := by
        refine (ae_restrict_mem (measurableSet_Ioi.diff measurableSet_Ioo)).and ?_
        rw [ae_iff, Measure.restrict_apply₀'
          (measurableSet_Ioi.diff measurableSet_Ioo).nullMeasurableSet]
        have hsub : {r : ℝ | ¬ (r ≠ L ∧ r ≠ U)} ∩ (Ioi 0 \ Ioo L U) ⊆ {L, U} := fun x hx ↦ by
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, not_and, not_not, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx ⊢
          by_cases h1 : x = L
          · exact Or.inl h1
          · exact Or.inr (hx.1 h1)
        exact measure_mono_null hsub hnull
      filter_upwards [hmem] with r ⟨⟨hr0, hrn⟩, hne1, hne2⟩
      refine (braidedC4RadialFactor_eq_zero_of_not_mem ha hb hc hd hr0 ?_).symm
      rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
      · exact Or.inl hlt1
      · rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
        · exact absurd ⟨hgt1, hlt2⟩ hrn
        · exact Or.inr hgt2
    exact (hint_Ioo.union hint_compl).mono_set fun r hr ↦ by
      by_cases h : r ∈ Ioo L U
      · exact Or.inl h
      · exact Or.inr ⟨hr, h⟩
  · have hdisj : U ≤ L := not_lt.mp hLU
    refine (integrableOn_zero (μ := volume) (s := Ioi (0 : ℝ))).congr_fun_ae ?_
    have hnull : volume ({L} : Set ℝ) = 0 := measure_singleton L
    have hmem : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), r ∈ Ioi (0 : ℝ) ∧ r ≠ L := by
      refine (ae_restrict_mem measurableSet_Ioi).and ?_
      rw [ae_iff, Measure.restrict_apply₀' measurableSet_Ioi.nullMeasurableSet]
      have hsub : {r : ℝ | ¬ r ≠ L} ∩ Ioi 0 ⊆ {L} := fun x hx ↦ by
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, not_not, Set.mem_singleton_iff] at hx ⊢
        exact hx.1
      exact measure_mono_null hsub hnull
    filter_upwards [hmem] with r ⟨hr0, hne⟩
    refine (braidedC4RadialFactor_eq_zero_of_not_mem ha hb hc hd hr0 ?_).symm
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl hlt
    · exact Or.inr (lt_of_le_of_lt hdisj hgt)

/-- **Strict `Ioi 0` integrability of `braidedC4ChannelIntegrand`** when `0 < eps` and the
endpoint pairs `{|p_a.α - p_b.α|, p_a.α + p_b.α}` and `{|p_c.α - p_d.α|, p_c.α + p_d.α}` are
disjoint. -/
theorem integrableOn_braidedC4ChannelIntegrand_Ioi (m : ℝ) {eps : ℝ} (heps : 0 < eps)
    (p_a p_b p_c p_d : CylMomentum)
    (ha : 0 < p_a.α) (hb : 0 < p_b.α) (hc : 0 < p_c.α) (hd : 0 < p_d.α)
    (hlo : |p_a.α - p_b.α| ≠ |p_c.α - p_d.α|)
    (hhi : p_a.α + p_b.α ≠ p_c.α + p_d.α) :
    IntegrableOn (braidedC4ChannelIntegrand m eps p_a p_b p_c p_d) (Ioi (0 : ℝ)) volume := by
  have hintR := integrableOn_braidedC4RadialFactor_Ioi p_a p_b p_c p_d ha hb hc hd hlo hhi
  have hm := ((Complex.continuous_ofReal.comp_aestronglyMeasurable
    hintR.aestronglyMeasurable).mul
    (continuous_braidedC4PropDenom_inv m heps.ne' p_a p_b).aestronglyMeasurable)
  refine (hintR.norm.const_mul eps⁻¹).mono' ?_ ?_
  · exact hm.congr (Filter.Eventually.of_forall fun α_k ↦
      (braidedC4ChannelIntegrand_eq_radialFactor m eps p_a p_b p_c p_d α_k).symm)
  · refine Filter.Eventually.of_forall fun α_k ↦ ?_
    rw [braidedC4ChannelIntegrand_eq_radialFactor, norm_mul, Complex.norm_real, mul_comm]
    exact mul_le_mul_of_nonneg_right (braidedC4PropDenom_norm_inv_le m heps p_a p_b α_k)
      (norm_nonneg _)

/-- General strict positivity of a Lebesgue integral over `Ioo L U` when `L < U` and the
integrand is strictly positive on `Ioo L U`. -/
theorem setIntegral_Ioo_pos_of_pos {f : ℝ → ℝ} {L U : ℝ} (hLU : L < U)
    (hf_int : IntegrableOn f (Ioo L U) volume) (hf_pos : ∀ r ∈ Ioo L U, 0 < f r) :
    0 < ∫ r in Ioo L U, f r := by
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun r hr ↦
      (hf_pos r hr).le)) hf_int]
  rw [show Function.support f ∩ Ioo L U = Ioo L U from
    Set.inter_eq_right.mpr fun r hr ↦ (hf_pos r hr).ne']
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hLU)

/-- Restriction identity equating a Lebesgue integral on `Ioi 0` to `Ioo L U` when the integrand
vanishes outside `[L, U]`. -/
theorem setIntegral_Ioi_eq_Ioo_of_not_mem_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {L U : ℝ} (hL0 : 0 ≤ L) (_hLU : L < U)
    (hzero : ∀ r : ℝ, 0 < r → (r < L ∨ U < r) → f r = 0) :
    (∫ r in Ioi (0 : ℝ), f r) = ∫ r in Ioo L U, f r := by
  have hsub : Ioo L U ⊆ Ioi (0 : ℝ) := fun _ hr ↦ lt_of_le_of_lt hL0 hr.1
  have hcompl : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ) \ Ioo L U)), f r = 0 := by
    have hnull : volume ({L, U} : Set ℝ) = 0 :=
      (Set.finite_singleton U).insert L |>.measure_zero volume
    have hmem : ∀ᵐ r ∂(volume.restrict (Ioi 0 \ Ioo L U)),
        r ∈ Ioi (0 : ℝ) \ Ioo L U ∧ r ≠ L ∧ r ≠ U := by
      refine (ae_restrict_mem (measurableSet_Ioi.diff measurableSet_Ioo)).and ?_
      rw [ae_iff, Measure.restrict_apply₀'
        (measurableSet_Ioi.diff measurableSet_Ioo).nullMeasurableSet]
      have hs : {r : ℝ | ¬ (r ≠ L ∧ r ≠ U)} ∩ (Ioi 0 \ Ioo L U) ⊆ {L, U} := fun x hx ↦ by
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, not_and, not_not, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx ⊢
        by_cases h1 : x = L
        · exact Or.inl h1
        · exact Or.inr (hx.1 h1)
      exact measure_mono_null hs hnull
    filter_upwards [hmem] with r ⟨⟨hr0, hrn⟩, hne1, hne2⟩
    refine hzero r hr0 ?_
    rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
    · exact Or.inl hlt1
    · rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
      · exact absurd ⟨hgt1, hlt2⟩ hrn
      · exact Or.inr hgt2
  exact MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    measurableSet_Ioi.nullMeasurableSet hsub
    ((ae_restrict_iff' (measurableSet_Ioi.diff measurableSet_Ioo)).mp hcompl)

end Papers.arxiv_2604_28114

end
