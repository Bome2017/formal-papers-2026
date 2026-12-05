module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Rascoussier, Romain Billot, Lina
   Fahed, and Christine Solnon, "Anytime Solver Evaluation with a Normalized Signed Primal
   Integral and Explicit Reference Policies - Extended Version", arXiv:2608.18288 (v3),
   https://arxiv.org/abs/2608.18288. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or licensors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Order.Real

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gap Kernels for Anytime Solver Evaluation (`arXiv:2608.18288v3`)

Formalizes the instantaneous objective gap kernels, extended `WithTop ℝ` no-incumbent
conventions, algebraic identities, invariance and failure-of-invariance laws, monotonicity, exact
ranges, limits, local expansions, smoothness, and pointwise kernel conversions from Sections 2.2,
3.1, 3.3, 4.3 and Appendices A.1 and A.3 of Florian Rascoussier, Romain Billot, Lina Fahed, and
Christine Solnon, *Anytime Solver Evaluation with a Normalized Signed Primal Integral and Explicit
Reference Policies - Extended Version* (`arXiv:2608.18288v3`,
`main.tex`).

## Main declarations

* Finite objective gap kernels (`ℝ → ℝ → ℝ` and ratio forms):
  `Papers.arxiv_2608_18288.rawExcessGap`, `Papers.arxiv_2608_18288.bertholdGap`,
  `Papers.arxiv_2608_18288.dimacsGap`, `Papers.arxiv_2608_18288.squeezedGap`,
  `Papers.arxiv_2608_18288.signedMaxGap`, `Papers.arxiv_2608_18288.squeezedGapRatio`,
  `Papers.arxiv_2608_18288.signedMaxGapRatio`, `Papers.arxiv_2608_18288.squeezedOfRaw`,
  `Papers.arxiv_2608_18288.rawOfSqueezed`, `Papers.arxiv_2608_18288.squeezedRawOrderIso`.
* Extended `WithTop ℝ` gap kernels (pre-incumbent state `⊤ = +∞`):
  `Papers.arxiv_2608_18288.extSqueezedGap`, `Papers.arxiv_2608_18288.extSignedMaxGap`,
  `Papers.arxiv_2608_18288.extBertholdGap`, `Papers.arxiv_2608_18288.extDimacsGap`.
* Berthold & DIMACS characterizations (`§2.2`): `bertholdGap_of_le`,
  `bertholdGap_eq_one_sub_div`, `dimacsGap_eq_min`, `dimacsGap_of_ge`, `dimacsGap_of_lt`.
* Squeezed gap identities, symmetries, range, monotonicity, limits, smoothness & landmarks
  (`§3.1`, `§4.3`, Appendix A.3): `squeezedGap_eq_squeezedOfRaw`, `squeezedGap_eq_squeezedGapRatio`,
  `squeezedGapRatio_eq_tanh_half_log`, `squeezedGap_eq_tanh_half_log`, `squeezedGap_mul_left`,
  `extSqueezedGap_scale`, `squeezedGap_swap`, `squeezedGapRatio_inv`, `squeezedGap_add_ne`,
  `strictMonoOn_squeezedGap`, `strictAntiOn_squeezedGap_ref`, `squeezedGap_mem_Ioo`,
  `squeezedGap_eq_zero_iff`, `squeezedGap_neg_iff`, `squeezedGap_pos_iff`,
  `image_squeezedGap_Ioi`, `image_extSqueezedGap_Ioi`, `squeezedGap_zero_left`,
  `image_extSqueezedGap_Ici`, `tendsto_squeezedGap_atTop`, `extSqueezedGap_mem_Ioc`,
  `extSqueezedGap_le_one`, `neg_one_lt_extSqueezedGap`, `extSqueezedGap_eq_one_iff`,
  `extSqueezedGap_nonneg_of_le`, `extSqueezedGap_mono_left`, `extSqueezedGap_anti_right`,
  `extSqueezedGap_lt_of_ref_lt`, `extSqueezedGap_le_squeezedOfRaw_iff`,
  `contDiffOn_squeezedGap`, `contDiffOn_squeezedOfRaw`, `hasDerivAt_squeezedOfRaw_zero`,
  `deriv_squeezedOfRaw_zero`, `squeezedOfRaw_sub_half`, `rawOfSqueezed_squeezedOfRaw`,
  `squeezedOfRaw_rawOfSqueezed`, `squeezedGap_two_mul`, `squeezedGap_half`, and landmark values
  of `squeezedOfRaw`.
* Signed max-form (`§3.3`, Appendix A.1): `signedMaxGap_eq_bertholdGap_of_le`,
  `extSignedMaxGap_eq_extBertholdGap_of_le`, `signedMaxGap_eq_rawExcessGap_of_le`,
  `signedMaxGap_eq_signedMaxGapRatio`, `strictMonoOn_signedMaxGapRatio`, `signedMaxGap_mul_left`,
  `signedMaxGap_swap`, `signedMaxGapRatio_inv`, `image_signedMaxGap_Ioi`,
  `tendsto_signedMaxGapRatio_atTop`, `extSignedMaxGap_mem_Ioc`, `extSignedMaxGap_mono_left`,
  `extSignedMaxGap_anti_right`, `extSignedMaxGap_nonneg_of_le`, `extSignedMaxGap_lt_of_ref_lt`,
  `hasDerivAt_signedMaxGapRatio`, `deriv_signedMaxGapRatio_one`,
  `contDiffOn_one_signedMaxGapRatio`, `derivWithin_deriv_signedMaxGapRatio_Iio`,
  `derivWithin_deriv_signedMaxGapRatio_Ioi`, `not_differentiableAt_deriv_signedMaxGapRatio_one`,
  `not_contDiffOn_two_signedMaxGapRatio`, `signedMaxGapRatio_one_add_sub`, pointwise conversion
  formulas between `squeezedGap` and `signedMaxGap`, and strict magnitude comparisons.

## Source correspondence

Corresponds to `sections/0-core-content.tex` (Sections 2.2, 3.1,
3.3, 4.3: `\label{eq:berthold-positive-gap}`, `\label{eq:squeezed-gap}`,
`\label{eq:squeezed-tanh}`, `\label{eq:maxform}`, `\label{eq:attainment}`) and
`sections/1-appendices.tex` (Appendices A.1, A.3:
`\label{app:maxform}`, `\label{tab:scale-landmarks}`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_18288

open Filter Set
open scoped Topology

/-! ### Section 1: Finite and Extended Gap Kernel Definitions -/

/-- Raw relative excess gap `(z - zRef) / zRef` relative to a positive reference `zRef`. -/
def rawExcessGap (z zRef : ℝ) : ℝ := (z - zRef) / zRef

theorem rawExcessGap_def (z zRef : ℝ) : rawExcessGap z zRef = (z - zRef) / zRef := rfl

/-- Berthold's absolute max-normalized primal gap `|z - zRef| / max z zRef`. -/
def bertholdGap (z zRef : ℝ) : ℝ := |z - zRef| / max z zRef

theorem bertholdGap_def (z zRef : ℝ) : bertholdGap z zRef = |z - zRef| / max z zRef := rfl

/-- DIMACS thresholded gap with acceptance multiplier `θ`: equals `rawExcessGap z zRef` when
`z < θ * zRef`, and saturates at `θ - 1` otherwise. -/
def dimacsGap (θ z zRef : ℝ) : ℝ :=
  if z < θ * zRef then rawExcessGap z zRef else θ - 1

theorem dimacsGap_def (θ z zRef : ℝ) :
    dimacsGap θ z zRef = if z < θ * zRef then rawExcessGap z zRef else θ - 1 := rfl

/-- Squeezed difference-over-sum gap `(z - zRef) / (z + zRef)`. -/
def squeezedGap (z zRef : ℝ) : ℝ := (z - zRef) / (z + zRef)

theorem squeezedGap_def (z zRef : ℝ) : squeezedGap z zRef = (z - zRef) / (z + zRef) := rfl

/-- Signed max-normalized gap `(z - zRef) / max z zRef`. -/
def signedMaxGap (z zRef : ℝ) : ℝ := (z - zRef) / max z zRef

theorem signedMaxGap_def (z zRef : ℝ) : signedMaxGap z zRef = (z - zRef) / max z zRef := rfl

/-- Ratio form `(x - 1) / (x + 1)` of the squeezed gap for `x = z / zRef`. -/
def squeezedGapRatio (x : ℝ) : ℝ := (x - 1) / (x + 1)

theorem squeezedGapRatio_def (x : ℝ) : squeezedGapRatio x = (x - 1) / (x + 1) := rfl

/-- Ratio form of the signed max-normalized gap: `x - 1` for `x < 1` and `1 - 1 / x` for
`1 ≤ x`. -/
def signedMaxGapRatio (x : ℝ) : ℝ := if x < 1 then x - 1 else 1 - 1 / x

theorem signedMaxGapRatio_def (x : ℝ) :
    signedMaxGapRatio x = if x < 1 then x - 1 else 1 - 1 / x := rfl

/-- Conversion `g / (g + 2)` from a raw excess gap `g` to the squeezed scale. -/
def squeezedOfRaw (g : ℝ) : ℝ := g / (g + 2)

theorem squeezedOfRaw_def (g : ℝ) : squeezedOfRaw g = g / (g + 2) := rfl

/-- Inverse conversion `2 * r / (1 - r)` from a squeezed gap `r` back to the raw excess scale. -/
def rawOfSqueezed (r : ℝ) : ℝ := 2 * r / (1 - r)

theorem rawOfSqueezed_def (r : ℝ) : rawOfSqueezed r = 2 * r / (1 - r) := rfl

/-- Extended squeezed gap on `WithTop ℝ`, taking the intrinsic supremum `1` at `⊤` (no
incumbent). -/
def extSqueezedGap (z : WithTop ℝ) (zRef : ℝ) : ℝ :=
  match z with
  | ⊤ => 1
  | (x : ℝ) => squeezedGap x zRef

theorem extSqueezedGap_def (z : WithTop ℝ) (zRef : ℝ) :
    extSqueezedGap z zRef = match z with | ⊤ => 1 | (x : ℝ) => squeezedGap x zRef := rfl

/-- Extended signed max-normalized gap on `WithTop ℝ`, taking the intrinsic supremum `1` at
`⊤`. -/
def extSignedMaxGap (z : WithTop ℝ) (zRef : ℝ) : ℝ :=
  match z with
  | ⊤ => 1
  | (x : ℝ) => signedMaxGap x zRef

theorem extSignedMaxGap_def (z : WithTop ℝ) (zRef : ℝ) :
    extSignedMaxGap z zRef = match z with | ⊤ => 1 | (x : ℝ) => signedMaxGap x zRef := rfl

/-- Extended Berthold gap on `WithTop ℝ`, taking the pre-incumbent value `1` at `⊤`. -/
def extBertholdGap (z : WithTop ℝ) (zRef : ℝ) : ℝ :=
  match z with
  | ⊤ => 1
  | (x : ℝ) => bertholdGap x zRef

theorem extBertholdGap_def (z : WithTop ℝ) (zRef : ℝ) :
    extBertholdGap z zRef = match z with | ⊤ => 1 | (x : ℝ) => bertholdGap x zRef := rfl

/-- Extended DIMACS gap on `WithTop ℝ`, taking the pre-threshold value `θ - 1` at `⊤`. -/
def extDimacsGap (θ : ℝ) (z : WithTop ℝ) (zRef : ℝ) : ℝ :=
  match z with
  | ⊤ => θ - 1
  | (x : ℝ) => dimacsGap θ x zRef

theorem extDimacsGap_def (θ : ℝ) (z : WithTop ℝ) (zRef : ℝ) :
    extDimacsGap θ z zRef = match z with | ⊤ => θ - 1 | (x : ℝ) => dimacsGap θ x zRef := rfl

@[simp, grind =]
theorem extSqueezedGap_top (zRef : ℝ) : extSqueezedGap ⊤ zRef = 1 := rfl

@[simp, grind =]
theorem extSqueezedGap_coe (x zRef : ℝ) :
    extSqueezedGap (x : WithTop ℝ) zRef = squeezedGap x zRef := rfl

@[simp, grind =]
theorem extSignedMaxGap_top (zRef : ℝ) : extSignedMaxGap ⊤ zRef = 1 := rfl

@[simp, grind =]
theorem extSignedMaxGap_coe (x zRef : ℝ) :
    extSignedMaxGap (x : WithTop ℝ) zRef = signedMaxGap x zRef := rfl

@[simp, grind =]
theorem extBertholdGap_top (zRef : ℝ) : extBertholdGap ⊤ zRef = 1 := rfl

@[simp, grind =]
theorem extBertholdGap_coe (x zRef : ℝ) :
    extBertholdGap (x : WithTop ℝ) zRef = bertholdGap x zRef := rfl

@[simp, grind =]
theorem extDimacsGap_top (θ zRef : ℝ) : extDimacsGap θ ⊤ zRef = θ - 1 := rfl

@[simp, grind =]
theorem extDimacsGap_coe (θ x zRef : ℝ) :
    extDimacsGap θ (x : WithTop ℝ) zRef = dimacsGap θ x zRef := rfl

@[simp, grind =]
theorem squeezedGap_self (z : ℝ) : squeezedGap z z = 0 := by
  simp [squeezedGap]

@[simp, grind =]
theorem signedMaxGap_self (z : ℝ) : signedMaxGap z z = 0 := by
  simp [signedMaxGap]

@[simp, grind =]
theorem bertholdGap_self (z : ℝ) : bertholdGap z z = 0 := by
  simp [bertholdGap]

@[simp, grind =]
theorem rawExcessGap_self (z : ℝ) : rawExcessGap z z = 0 := by
  simp [rawExcessGap]

/-! ### Section 2: Berthold and DIMACS Kernels (§2.2) -/

/-- When `zRef ≤ z` and `0 < zRef`, Berthold's gap reduces to `(z - zRef) / z`. -/
theorem bertholdGap_of_le {z zRef : ℝ} (hRef : 0 < zRef) (hle : zRef ≤ z) :
    bertholdGap z zRef = (z - zRef) / z := by
  have hz : 0 < z := lt_of_lt_of_le hRef hle
  have hmax : 0 < max z zRef := lt_max_of_lt_right hRef
  rw [bertholdGap_def, div_eq_div_iff hmax.ne' hz.ne', abs_of_nonneg (sub_nonneg.mpr hle),
    max_eq_left hle]

/-- When `zRef ≤ z` and `0 < zRef`, Berthold's gap equals `1 - zRef / z`. -/
theorem bertholdGap_eq_one_sub_div {z zRef : ℝ} (hRef : 0 < zRef) (hle : zRef ≤ z) :
    bertholdGap z zRef = 1 - zRef / z := by
  have hz : 0 < z := lt_of_lt_of_le hRef hle
  rw [bertholdGap_of_le hRef hle]
  field_simp

/-- For `0 < zRef`, the DIMACS thresholded gap equals `min (rawExcessGap z zRef) (θ - 1)`. -/
theorem dimacsGap_eq_min {θ z zRef : ℝ} (hRef : 0 < zRef) :
    dimacsGap θ z zRef = min (rawExcessGap z zRef) (θ - 1) := by
  rw [dimacsGap_def, rawExcessGap_def]
  split_ifs with hlt
  · have hle : (z - zRef) / zRef ≤ θ - 1 := by
      rw [div_le_iff₀ hRef]
      linarith
    exact (min_eq_left hle).symm
  · have hle : θ - 1 ≤ (z - zRef) / zRef := by
      rw [le_div_iff₀ hRef]
      linarith [not_lt.mp hlt]
    exact (min_eq_right hle).symm

/-- For `θ * zRef ≤ z`, the DIMACS gap saturates at `θ - 1`. -/
theorem dimacsGap_of_ge {θ z zRef : ℝ} (hge : θ * zRef ≤ z) :
    dimacsGap θ z zRef = θ - 1 := by
  rw [dimacsGap_def]
  exact ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr hge))

/-- For `z < θ * zRef`, the DIMACS gap equals the raw excess gap `rawExcessGap z zRef`. -/
theorem dimacsGap_of_lt {θ z zRef : ℝ} (hlt : z < θ * zRef) :
    dimacsGap θ z zRef = rawExcessGap z zRef := by
  rw [dimacsGap_def]
  exact ite_eq_left_of_eq_true _ _ (eq_true hlt)

/-! ### Section 3: Squeezed Gap Identities, Symmetries, Invariance, and OrderIso -/

/-- Expression of the squeezed gap in terms of the raw excess gap:
for `0 < zRef` and `z + zRef ≠ 0`, `squeezedGap z zRef = squeezedOfRaw (rawExcessGap z zRef)`. -/
theorem squeezedGap_eq_squeezedOfRaw {z zRef : ℝ} (hRef : 0 < zRef) (hsum : z + zRef ≠ 0) :
    squeezedGap z zRef = squeezedOfRaw (rawExcessGap z zRef) := by
  rw [squeezedGap_def, squeezedOfRaw_def, rawExcessGap_def]
  have hg2 : (z - zRef) / zRef + 2 ≠ 0 := by
    intro h0
    apply hsum
    have hmul := congrArg (· * zRef) h0
    field_simp [hRef.ne'] at hmul
    linarith
  rw [div_eq_div_iff hsum hg2]
  field_simp [hRef.ne']
  ring

/-- Ratio representation of the squeezed gap: for `0 < zRef`,
`squeezedGap z zRef = squeezedGapRatio (z / zRef)`. -/
theorem squeezedGap_eq_squeezedGapRatio {z zRef : ℝ} (hRef : 0 < zRef) :
    squeezedGap z zRef = squeezedGapRatio (z / zRef) := by
  rw [squeezedGap_def, squeezedGapRatio_def]
  field_simp [hRef.ne']

/-- Hyperbolic tangent representation of the ratio squeezed gap: for `0 < x`,
`squeezedGapRatio x = Real.tanh (Real.log x / 2)`. -/
theorem squeezedGapRatio_eq_tanh_half_log {x : ℝ} (hx : 0 < x) :
    squeezedGapRatio x = Real.tanh (Real.log x / 2) := by
  rw [squeezedGapRatio_def, Real.tanh_eq]
  have hx' : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
    rw [sq, ← Real.rpow_add hx]
    norm_num
  have hlog : Real.log x / 2 = Real.log (x ^ (1 / 2 : ℝ)) := by
    rw [Real.log_rpow hx]
    ring
  rw [hlog, Real.exp_neg, Real.exp_log (Real.rpow_pos_of_pos hx _)]
  have hp : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx _
  field_simp [hp.ne']
  rw [hx']
  ring

/-- Hyperbolic tangent representation of the squeezed gap:
for `0 < z` and `0 < zRef`, `squeezedGap z zRef = Real.tanh (Real.log (z / zRef) / 2)`. -/
theorem squeezedGap_eq_tanh_half_log {z zRef : ℝ} (hz : 0 < z) (hRef : 0 < zRef) :
    squeezedGap z zRef = Real.tanh (Real.log (z / zRef) / 2) := by
  rw [squeezedGap_eq_squeezedGapRatio hRef, squeezedGapRatio_eq_tanh_half_log (div_pos hz hRef)]

/-- Multiplicative scale invariance of `squeezedGap`: for `0 < c`,
`squeezedGap (c * z) (c * zRef) = squeezedGap z zRef`. -/
theorem squeezedGap_mul_left {c z zRef : ℝ} (hc : 0 < c) :
    squeezedGap (c * z) (c * zRef) = squeezedGap z zRef := by
  rw [squeezedGap_def, squeezedGap_def]
  field_simp [hc.ne']

/-- Multiplicative scale invariance of `extSqueezedGap`: for `0 < c`, scaling both `z` and `zRef`
by `c` leaves `extSqueezedGap` unchanged. -/
theorem extSqueezedGap_scale {c : ℝ} (hc : 0 < c) (z : WithTop ℝ) (zRef : ℝ) :
    extSqueezedGap (WithTop.map (fun x ↦ c * x) z) (c * zRef) = extSqueezedGap z zRef := by
  cases z with
  | top => simp
  | coe x =>
    change extSqueezedGap ((c * x : ℝ) : WithTop ℝ) (c * zRef) = squeezedGap x zRef
    rw [extSqueezedGap_coe, squeezedGap_mul_left hc]

/-- Antisymmetry of `squeezedGap` under swapping `z` and `zRef`. -/
theorem squeezedGap_swap (z zRef : ℝ) : squeezedGap zRef z = -squeezedGap z zRef := by
  rw [squeezedGap_def, squeezedGap_def, add_comm zRef z, ← neg_div, neg_sub]

/-- Log-symmetry of `squeezedGapRatio`: for `0 < x`,
`squeezedGapRatio (1 / x) = -squeezedGapRatio x`. -/
theorem squeezedGapRatio_inv {x : ℝ} (hx : 0 < x) :
    squeezedGapRatio (1 / x) = -squeezedGapRatio x := by
  rw [squeezedGapRatio_def, squeezedGapRatio_def]
  field_simp [hx.ne']
  ring

/-- Failure of translation invariance: adding `δ > 0` changes `squeezedGap` whenever
`z > 0`, `zRef > 0`, and `z ≠ zRef`. -/
theorem squeezedGap_add_ne {z zRef δ : ℝ} (hz : 0 < z) (hRef : 0 < zRef) (hδ : 0 < δ)
    (hne : z ≠ zRef) : squeezedGap (z + δ) (zRef + δ) ≠ squeezedGap z zRef := by
  intro heq
  rw [squeezedGap_def, squeezedGap_def] at heq
  have h1 : 0 < z + δ + (zRef + δ) := by linarith
  have h2 : 0 < z + zRef := by linarith
  rw [div_eq_div_iff h1.ne' h2.ne'] at heq
  have hdiff : 2 * δ * (z - zRef) = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with h2δ | hzz
  · linarith
  · exact hne (sub_eq_zero.mp hzz)

private lemma squeezedOfRaw_mem_Ioo {g : ℝ} (hg : -1 < g) :
    squeezedOfRaw g ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [squeezedOfRaw_def]
  have hden : 0 < g + 2 := by linarith
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hden]; linarith
  · rw [div_lt_one hden]; linarith

private lemma rawOfSqueezed_mem_Ioi {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1) :
    (-1 : ℝ) < rawOfSqueezed r := by
  rw [rawOfSqueezed_def]
  have hden : 0 < 1 - r := by linarith [hr.2]
  rw [lt_div_iff₀ hden]
  linarith [hr.1]

/-- Inverse identity `rawOfSqueezed (squeezedOfRaw g) = g` for `-2 < g`. -/
theorem rawOfSqueezed_squeezedOfRaw {g : ℝ} (hg : -2 < g) :
    rawOfSqueezed (squeezedOfRaw g) = g := by
  rw [rawOfSqueezed_def, squeezedOfRaw_def]
  have hden : g + 2 ≠ 0 := by linarith
  field_simp [hden]
  ring

/-- Inverse identity `squeezedOfRaw (rawOfSqueezed r) = r` for `r ≠ 1`. -/
theorem squeezedOfRaw_rawOfSqueezed {r : ℝ} (hr : r ≠ 1) :
    squeezedOfRaw (rawOfSqueezed r) = r := by
  rw [squeezedOfRaw_def, rawOfSqueezed_def]
  have hden : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  field_simp [hden]
  ring

/-- Order isomorphism between raw excess gaps `(-1, ∞)` and squeezed gaps `(-1, 1)`. -/
noncomputable def squeezedRawOrderIso : Set.Ioi (-1 : ℝ) ≃o Set.Ioo (-1 : ℝ) 1 where
  toFun g := ⟨squeezedOfRaw g.1, by
    have hg : (-1 : ℝ) < g.1 := g.2
    rw [squeezedOfRaw_def]
    have hden : 0 < g.1 + 2 := by linarith
    exact ⟨(lt_div_iff₀ hden).mpr (by linarith), (div_lt_one hden).mpr (by linarith)⟩⟩
  invFun r := ⟨rawOfSqueezed r.1, by
    rw [rawOfSqueezed_def]
    have hden : 0 < 1 - r.1 := by linarith [r.2.2]
    exact (lt_div_iff₀ hden).mpr (by linarith [r.2.1])⟩
  left_inv g := by
    have hg : (-1 : ℝ) < g.1 := g.2
    exact Subtype.ext (rawOfSqueezed_squeezedOfRaw (by linarith))
  right_inv r := Subtype.ext (squeezedOfRaw_rawOfSqueezed r.2.2.ne)
  map_rel_iff' {a b} := by
    change squeezedOfRaw a.1 ≤ squeezedOfRaw b.1 ↔ a.1 ≤ b.1
    have ha0 : (-1 : ℝ) < a.1 := a.2
    have hb0 : (-1 : ℝ) < b.1 := b.2
    rw [squeezedOfRaw_def, squeezedOfRaw_def]
    have ha : 0 < a.1 + 2 := by linarith
    have hb : 0 < b.1 + 2 := by linarith
    rw [div_le_div_iff₀ ha hb]
    constructor <;> intro h <;> linarith

@[simp]
theorem squeezedRawOrderIso_apply (g : Set.Ioi (-1 : ℝ)) :
    (squeezedRawOrderIso g : ℝ) = squeezedOfRaw g.1 := by
  rfl

@[simp]
theorem squeezedRawOrderIso_symm_apply (r : Set.Ioo (-1 : ℝ) 1) :
    (squeezedRawOrderIso.symm r : ℝ) = rawOfSqueezed r.1 := by
  rfl

/-! ### Section 4: Monotonicity, Range, Limits, and Extended `WithTop ℝ` API (§3.1, §4.3) -/

/-- For `0 < zRef`, `z ↦ squeezedGap z zRef` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_squeezedGap {zRef : ℝ} (hRef : 0 < zRef) :
    StrictMonoOn (fun z ↦ squeezedGap z zRef) (Set.Ioi 0) := by
  intro a ha b hb hab
  dsimp only
  rw [squeezedGap_def, squeezedGap_def]
  have ha' : 0 < a + zRef := by linarith [ha.out]
  have hb' : 0 < b + zRef := by linarith [hb.out]
  rw [div_lt_div_iff₀ ha' hb']
  nlinarith

/-- For `0 < z`, `zRef ↦ squeezedGap z zRef` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_squeezedGap_ref {z : ℝ} (hz : 0 < z) :
    StrictAntiOn (fun zRef ↦ squeezedGap z zRef) (Set.Ioi 0) := by
  intro a ha b hb hab
  dsimp only
  rw [squeezedGap_def, squeezedGap_def]
  have ha' : 0 < z + a := by linarith [ha.out]
  have hb' : 0 < z + b := by linarith [hb.out]
  rw [div_lt_div_iff₀ hb' ha']
  nlinarith

/-- For `0 < z` and `0 < zRef`, `squeezedGap z zRef ∈ Set.Ioo (-1) 1`. -/
theorem squeezedGap_mem_Ioo {z zRef : ℝ} (hz : 0 < z) (hRef : 0 < zRef) :
    squeezedGap z zRef ∈ Set.Ioo (-1) 1 := by
  rw [squeezedGap_def]
  have hden : 0 < z + zRef := by linarith
  exact ⟨(lt_div_iff₀ hden).mpr (by linarith), (div_lt_one hden).mpr (by linarith)⟩

/-- For `0 < z` and `0 < zRef`, `squeezedGap z zRef = 0 ↔ z = zRef`. -/
theorem squeezedGap_eq_zero_iff {z zRef : ℝ} (hz : 0 < z) (hRef : 0 < zRef) :
    squeezedGap z zRef = 0 ↔ z = zRef := by
  rw [squeezedGap_def]
  have hden : z + zRef ≠ 0 := by linarith
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact sub_eq_zero.mp h
    · exact absurd h hden
  · intro h
    left
    exact sub_eq_zero.mpr h

/-- For `0 < z` and `0 < zRef`, `squeezedGap z zRef < 0 ↔ z < zRef`. -/
theorem squeezedGap_neg_iff {z zRef : ℝ} (hz : 0 < z) (hRef : 0 < zRef) :
    squeezedGap z zRef < 0 ↔ z < zRef := by
  rw [squeezedGap_def, div_neg_iff]
  have hden : 0 < z + zRef := by linarith
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · linarith
    · exact sub_neg.mp h
  · intro h
    right
    exact ⟨sub_neg.mpr h, hden⟩

/-- For `0 < z` and `0 < zRef`, `0 < squeezedGap z zRef ↔ zRef < z`. -/
theorem squeezedGap_pos_iff {z zRef : ℝ} (hz : 0 < z) (hRef : 0 < zRef) :
    0 < squeezedGap z zRef ↔ zRef < z := by
  rw [squeezedGap_def, div_pos_iff]
  have hden : 0 < z + zRef := by linarith
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact sub_pos.mp h
    · linarith
  · intro h
    left
    exact ⟨sub_pos.mpr h, hden⟩

/-- Exact range of `z ↦ squeezedGap z zRef` on `Set.Ioi 0`: `Set.Ioo (-1) 1`. -/
theorem image_squeezedGap_Ioi {zRef : ℝ} (hRef : 0 < zRef) :
    (fun z ↦ squeezedGap z zRef) '' Set.Ioi 0 = Set.Ioo (-1) 1 := by
  ext r
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact squeezedGap_mem_Ioo hz hRef
  · intro hr
    refine ⟨(1 + rawOfSqueezed r) * zRef, ?_, ?_⟩
    · have hraw := rawOfSqueezed_mem_Ioi hr
      exact mul_pos (by linarith) hRef
    · dsimp only
      have hsum : (1 + rawOfSqueezed r) * zRef + zRef ≠ 0 := by
        have hraw := rawOfSqueezed_mem_Ioi hr
        nlinarith
      rw [squeezedGap_eq_squeezedOfRaw hRef hsum]
      have hraw_eq : rawExcessGap ((1 + rawOfSqueezed r) * zRef) zRef = rawOfSqueezed r := by
        rw [rawExcessGap_def]
        field_simp [hRef.ne']
        ring
      rw [hraw_eq, squeezedOfRaw_rawOfSqueezed hr.2.ne]

/-- Exact range of `z ↦ extSqueezedGap z zRef` on `{z : WithTop ℝ | (0 : WithTop ℝ) < z}`:
`Set.Ioc (-1) 1`. -/
theorem image_extSqueezedGap_Ioi {zRef : ℝ} (hRef : 0 < zRef) :
    (fun z ↦ extSqueezedGap z zRef) '' {z : WithTop ℝ | ((0 : ℝ) : WithTop ℝ) < z} =
      Set.Ioc (-1) 1 := by
  ext r
  constructor
  · rintro ⟨z, hz, rfl⟩
    cases z with
    | top => simp
    | coe x =>
      have hx : 0 < x := WithTop.coe_lt_coe.mp hz
      have h := squeezedGap_mem_Ioo hx hRef
      exact ⟨h.1, h.2.le⟩
  · rintro ⟨hr1, hr2⟩
    rcases eq_or_lt_of_le hr2 with rfl | hlt
    · exact ⟨⊤, WithTop.coe_lt_top (0 : ℝ), extSqueezedGap_top zRef⟩
    · have hmem : r ∈ (fun z ↦ squeezedGap z zRef) '' Set.Ioi 0 := by
        rw [image_squeezedGap_Ioi hRef]
        exact ⟨hr1, hlt⟩
      obtain ⟨x, hx, hxq⟩ := hmem
      exact ⟨(x : WithTop ℝ), WithTop.coe_lt_coe.mpr hx, by simpa using hxq⟩

/-- Boundary value `squeezedGap 0 zRef = -1` for `0 < zRef`. -/
theorem squeezedGap_zero_left {zRef : ℝ} (hRef : 0 < zRef) : squeezedGap 0 zRef = -1 := by
  rw [squeezedGap_def, zero_sub, zero_add, neg_div, div_self hRef.ne']

/-- Extended range when `z = 0` is admitted: `Set.Icc (-1) 1`. -/
theorem image_extSqueezedGap_Ici {zRef : ℝ} (hRef : 0 < zRef) :
    (fun z ↦ extSqueezedGap z zRef) '' {z : WithTop ℝ | ((0 : ℝ) : WithTop ℝ) ≤ z} =
      Set.Icc (-1) 1 := by
  ext r
  constructor
  · rintro ⟨z, hz, rfl⟩
    cases z with
    | top => simp
    | coe x =>
      have hx : 0 ≤ x := WithTop.coe_le_coe.mp hz
      rcases eq_or_lt_of_le hx with rfl | hpos
      · simp only [extSqueezedGap_coe, squeezedGap_zero_left hRef]
        norm_num
      · have h := squeezedGap_mem_Ioo hpos hRef
        exact ⟨h.1.le, h.2.le⟩
  · rintro ⟨hr1, hr2⟩
    rcases eq_or_lt_of_le hr1 with rfl | hlt
    · refine ⟨((0 : ℝ) : WithTop ℝ), show ((0 : ℝ) : WithTop ℝ) ≤ 0 from le_rfl, ?_⟩
      change extSqueezedGap ((0 : ℝ) : WithTop ℝ) zRef = -1
      rw [extSqueezedGap_coe, squeezedGap_zero_left hRef]
    · have hmem : r ∈ (fun z ↦ extSqueezedGap z zRef) ''
          {z : WithTop ℝ | ((0 : ℝ) : WithTop ℝ) < z} := by
        rw [image_extSqueezedGap_Ioi hRef]
        exact ⟨hlt, hr2⟩
      obtain ⟨z, hz, hzr⟩ := hmem
      exact ⟨z, show ((0 : ℝ) : WithTop ℝ) ≤ z from hz.le, hzr⟩

/-- As `z → ∞`, `squeezedGap z zRef → 1` for every real reference `zRef`. -/
theorem tendsto_squeezedGap_atTop (zRef : ℝ) :
    Filter.Tendsto (fun z ↦ squeezedGap z zRef) Filter.atTop (nhds 1) := by
  have hinv : Filter.Tendsto (fun z : ℝ ↦ (z - zRef) / (z + zRef)) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun z : ℝ ↦ 1 - 2 * zRef / (z + zRef)) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds))
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (-zRef)] with z hz
    have hden : z + zRef ≠ 0 := by linarith
    field_simp [hden]
    ring
  simpa [squeezedGap_def] using hinv

/-- For `0 < z` in `WithTop ℝ` and `0 < zRef`, `extSqueezedGap z zRef ∈ Set.Ioc (-1) 1`. -/
theorem extSqueezedGap_mem_Ioc {z : WithTop ℝ} {zRef : ℝ}
    (hz : ((0 : ℝ) : WithTop ℝ) < z) (hRef : 0 < zRef) :
    extSqueezedGap z zRef ∈ Set.Ioc (-1) 1 := by
  rw [← image_extSqueezedGap_Ioi hRef]
  exact ⟨z, hz, rfl⟩

/-- Upper bound `extSqueezedGap z zRef ≤ 1` for `0 < z` and `0 < zRef`. -/
theorem extSqueezedGap_le_one {z : WithTop ℝ} {zRef : ℝ}
    (hz : ((0 : ℝ) : WithTop ℝ) < z) (hRef : 0 < zRef) :
    extSqueezedGap z zRef ≤ 1 :=
  (extSqueezedGap_mem_Ioc hz hRef).2

/-- Strict lower bound `-1 < extSqueezedGap z zRef` for `0 < z` and `0 < zRef`. -/
theorem neg_one_lt_extSqueezedGap {z : WithTop ℝ} {zRef : ℝ}
    (hz : ((0 : ℝ) : WithTop ℝ) < z) (hRef : 0 < zRef) :
    -1 < extSqueezedGap z zRef :=
  (extSqueezedGap_mem_Ioc hz hRef).1

/-- Attainment of the supremum `1`: for `0 < z` and `0 < zRef`,
`extSqueezedGap z zRef = 1 ↔ z = ⊤`. -/
theorem extSqueezedGap_eq_one_iff {z : WithTop ℝ} {zRef : ℝ}
    (hz : ((0 : ℝ) : WithTop ℝ) < z) (hRef : 0 < zRef) :
    extSqueezedGap z zRef = 1 ↔ z = ⊤ := by
  cases z with
  | top => simp
  | coe x =>
    have hx : 0 < x := WithTop.coe_lt_coe.mp hz
    have hlt := (squeezedGap_mem_Ioo hx hRef).2
    simpa [extSqueezedGap_coe] using hlt.ne

/-- Nonnegativity when `zRef ≤ z` (including `z = ⊤`) for `0 < zRef`. -/
theorem extSqueezedGap_nonneg_of_le {z : WithTop ℝ} {zRef : ℝ} (hRef : 0 < zRef)
    (hle : (zRef : WithTop ℝ) ≤ z) : 0 ≤ extSqueezedGap z zRef := by
  cases z with
  | top => simp
  | coe x =>
    have hx : zRef ≤ x := WithTop.coe_le_coe.mp hle
    have hpos : 0 < x := lt_of_lt_of_le hRef hx
    rcases eq_or_lt_of_le hx with rfl | hlt
    · simp
    · exact ((squeezedGap_pos_iff hpos hRef).mpr hlt).le

/-- Monotonicity of `extSqueezedGap` in the objective `z : WithTop ℝ` on `(0, ∞]`. -/
theorem extSqueezedGap_mono_left {z₁ z₂ : WithTop ℝ} {zRef : ℝ} (hRef : 0 < zRef)
    (hz₁ : ((0 : ℝ) : WithTop ℝ) < z₁) (hle : z₁ ≤ z₂) :
    extSqueezedGap z₁ zRef ≤ extSqueezedGap z₂ zRef := by
  cases z₂ with
  | top => exact extSqueezedGap_le_one hz₁ hRef
  | coe x₂ =>
    cases z₁ with
    | top => simp at hle
    | coe x₁ =>
      have hx₁ : 0 < x₁ := WithTop.coe_lt_coe.mp hz₁
      have hx₁₂ : x₁ ≤ x₂ := WithTop.coe_le_coe.mp hle
      have hx₂ : 0 < x₂ := lt_of_lt_of_le hx₁ hx₁₂
      exact (strictMonoOn_squeezedGap hRef).monotoneOn hx₁ hx₂ hx₁₂

/-- Antitonicity of `extSqueezedGap` in the positive reference `zRef`. -/
theorem extSqueezedGap_anti_right {z : WithTop ℝ} {r₁ r₂ : ℝ}
    (hz : ((0 : ℝ) : WithTop ℝ) < z) (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) :
    extSqueezedGap z r₂ ≤ extSqueezedGap z r₁ := by
  cases z with
  | top => simp
  | coe x =>
    have hx : 0 < x := WithTop.coe_lt_coe.mp hz
    have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hr₁₂
    exact (strictAntiOn_squeezedGap_ref hx).antitoneOn hr₁ hr₂ hr₁₂

/-- Strict antitonicity of `extSqueezedGap` in `zRef` at any finite positive `x`. -/
theorem extSqueezedGap_lt_of_ref_lt {x r₁ r₂ : ℝ} (hx : 0 < x) (hr₁ : 0 < r₁) (hlt : r₁ < r₂) :
    extSqueezedGap (x : WithTop ℝ) r₂ < extSqueezedGap (x : WithTop ℝ) r₁ :=
  strictAntiOn_squeezedGap_ref hx hr₁ (lt_trans hr₁ hlt) hlt

/-- Raw-to-squeezed target conversion: for `0 < z`, `0 < zRef`, and `-1 < gHat`,
`extSqueezedGap z zRef ≤ squeezedOfRaw gHat` iff `z ≤ (1 + gHat) * zRef`. -/
theorem extSqueezedGap_le_squeezedOfRaw_iff {z : WithTop ℝ} {zRef gHat : ℝ}
    (hz : ((0 : ℝ) : WithTop ℝ) < z) (hRef : 0 < zRef) (hg : -1 < gHat) :
    extSqueezedGap z zRef ≤ squeezedOfRaw gHat ↔ z ≤ (((1 + gHat) * zRef : ℝ) : WithTop ℝ) := by
  have ht_pos : 0 < (1 + gHat) * zRef := mul_pos (by linarith) hRef
  have hsum : (1 + gHat) * zRef + zRef ≠ 0 := by linarith
  have hraw : rawExcessGap ((1 + gHat) * zRef) zRef = gHat := by
    rw [rawExcessGap_def]
    field_simp [hRef.ne']
    ring
  have hsq : squeezedOfRaw gHat = squeezedGap ((1 + gHat) * zRef) zRef := by
    rw [squeezedGap_eq_squeezedOfRaw hRef hsum, hraw]
  cases z with
  | top =>
    have hlt := (squeezedOfRaw_mem_Ioo hg).2
    simp only [extSqueezedGap_top, top_le_iff, WithTop.coe_ne_top, iff_false]
    linarith
  | coe x =>
    have hx : 0 < x := WithTop.coe_lt_coe.mp hz
    rw [extSqueezedGap_coe, WithTop.coe_le_coe, hsq]
    exact (strictMonoOn_squeezedGap hRef).le_iff_le hx ht_pos

/-! ### Section 5: Smoothness, Local Tangent, and Landmarks -/

/-- `z ↦ squeezedGap z zRef` is `C^∞` on `(0, ∞)` whenever `0 < zRef`. -/
theorem contDiffOn_squeezedGap {zRef : ℝ} (hRef : 0 < zRef) :
    ContDiffOn ℝ ⊤ (fun z ↦ squeezedGap z zRef) (Set.Ioi 0) := by
  have hnum : ContDiffOn ℝ ⊤ (fun z : ℝ ↦ z - zRef) (Set.Ioi 0) :=
    contDiffOn_id.sub contDiffOn_const
  have hden : ContDiffOn ℝ ⊤ (fun z : ℝ ↦ z + zRef) (Set.Ioi 0) :=
    contDiffOn_id.add contDiffOn_const
  have hne : ∀ z ∈ Set.Ioi (0 : ℝ), z + zRef ≠ 0 := fun z hz ↦ by linarith [hz.out]
  exact (hnum.div hden hne).congr fun z _ ↦ rfl

/-- `squeezedOfRaw` is `C^∞` on `(-2, ∞)`. -/
theorem contDiffOn_squeezedOfRaw : ContDiffOn ℝ ⊤ squeezedOfRaw (Set.Ioi (-2)) := by
  have hnum : ContDiffOn ℝ ⊤ (fun g : ℝ ↦ g) (Set.Ioi (-2)) := contDiffOn_id
  have hden : ContDiffOn ℝ ⊤ (fun g : ℝ ↦ g + 2) (Set.Ioi (-2)) :=
    contDiffOn_id.add contDiffOn_const
  have hne : ∀ g ∈ Set.Ioi (-2 : ℝ), g + 2 ≠ 0 := fun g hg ↦ by linarith [hg.out]
  exact (hnum.div hden hne).congr fun g _ ↦ rfl

/-- At `g = 0`, `squeezedOfRaw` has derivative `1 / 2`. -/
theorem hasDerivAt_squeezedOfRaw_zero : HasDerivAt squeezedOfRaw (1 / 2) 0 := by
  have hnum : HasDerivAt (fun g : ℝ ↦ g) 1 0 := hasDerivAt_id 0
  have hden : HasDerivAt (fun g : ℝ ↦ g + 2) 1 0 := (hasDerivAt_id 0).add_const 2
  have hdiv := hnum.div hden (by norm_num)
  have heq : (1 * (0 + 2) - 0 * 1) / (0 + 2) ^ 2 = (1 / 2 : ℝ) := by norm_num
  rw [heq] at hdiv
  refine hdiv.congr_of_eventuallyEq ?_
  filter_upwards with g
  rfl

/-- `deriv squeezedOfRaw 0 = 1 / 2`. -/
theorem deriv_squeezedOfRaw_zero : deriv squeezedOfRaw 0 = 1 / 2 :=
  hasDerivAt_squeezedOfRaw_zero.deriv

/-- Exact remainder between `squeezedOfRaw g` and its linear tangent `g / 2`:
`squeezedOfRaw g - g / 2 = -g ^ 2 / (2 * (g + 2))`. -/
theorem squeezedOfRaw_sub_half (g : ℝ) (hg : -2 < g) :
    squeezedOfRaw g - g / 2 = -g ^ 2 / (2 * (g + 2)) := by
  rw [squeezedOfRaw_def]
  have hden : g + 2 ≠ 0 := by linarith
  field_simp [hden]
  ring

/-- Landmark `squeezedGap (2 * zRef) zRef = 1 / 3` for `zRef ≠ 0`. -/
theorem squeezedGap_two_mul {zRef : ℝ} (hz : zRef ≠ 0) :
    squeezedGap (2 * zRef) zRef = 1 / 3 := by
  rw [squeezedGap_def]
  field_simp [hz]
  ring

/-- Landmark `squeezedGap (zRef / 2) zRef = -1 / 3` for `zRef ≠ 0`. -/
theorem squeezedGap_half {zRef : ℝ} (hz : zRef ≠ 0) :
    squeezedGap (zRef / 2) zRef = -1 / 3 := by
  rw [squeezedGap_def]
  field_simp [hz]
  ring

/-- Landmark conversion `squeezedOfRaw (-1 / 2) = -1 / 3`. -/
theorem squeezedOfRaw_neg_half : squeezedOfRaw (-1 / 2) = -1 / 3 := by
  rw [squeezedOfRaw_def]
  norm_num

/-- Landmark conversion `squeezedOfRaw (-1 / 10) = -1 / 19`. -/
theorem squeezedOfRaw_neg_one_tenth : squeezedOfRaw (-1 / 10) = -1 / 19 := by
  rw [squeezedOfRaw_def]
  norm_num

/-- Landmark conversion `squeezedOfRaw (-1 / 20) = -1 / 39`. -/
theorem squeezedOfRaw_neg_one_twentieth : squeezedOfRaw (-1 / 20) = -1 / 39 := by
  rw [squeezedOfRaw_def]
  norm_num

/-- Landmark conversion `squeezedOfRaw 0 = 0`. -/
@[simp]
theorem squeezedOfRaw_zero : squeezedOfRaw 0 = 0 := by
  rw [squeezedOfRaw_def]
  norm_num

/-- Landmark conversion `squeezedOfRaw (1 / 20) = 1 / 41`. -/
theorem squeezedOfRaw_one_twentieth : squeezedOfRaw (1 / 20) = 1 / 41 := by
  rw [squeezedOfRaw_def]
  norm_num

/-- Landmark conversion `squeezedOfRaw (1 / 10) = 1 / 21`. -/
theorem squeezedOfRaw_one_tenth : squeezedOfRaw (1 / 10) = 1 / 21 := by
  rw [squeezedOfRaw_def]
  norm_num

/-- Landmark conversion `squeezedOfRaw 1 = 1 / 3`. -/
theorem squeezedOfRaw_one : squeezedOfRaw 1 = 1 / 3 := by
  rw [squeezedOfRaw_def]
  norm_num

/-! ### Section 6: Signed Max-Form (`signedMaxGap`), Regularity, and Comparisons -/

/-- Above or at the reference (`zRef ≤ z`, `0 < zRef`), `signedMaxGap` agrees with
`bertholdGap`. -/
theorem signedMaxGap_eq_bertholdGap_of_le {z zRef : ℝ} (hRef : 0 < zRef) (hle : zRef ≤ z) :
    signedMaxGap z zRef = bertholdGap z zRef := by
  have hmax : 0 < max z zRef := lt_max_of_lt_right hRef
  rw [signedMaxGap_def, bertholdGap_def, div_eq_div_iff hmax.ne' hmax.ne',
    abs_of_nonneg (sub_nonneg.mpr hle)]

/-- Extended agreement: for `(zRef : WithTop ℝ) ≤ z` and `0 < zRef`, `extSignedMaxGap` agrees
with `extBertholdGap`. -/
theorem extSignedMaxGap_eq_extBertholdGap_of_le {z : WithTop ℝ} {zRef : ℝ}
    (hRef : 0 < zRef) (hle : (zRef : WithTop ℝ) ≤ z) :
    extSignedMaxGap z zRef = extBertholdGap z zRef := by
  cases z with
  | top => simp
  | coe x =>
    simpa [extSignedMaxGap_coe, extBertholdGap_coe] using
      signedMaxGap_eq_bertholdGap_of_le hRef (WithTop.coe_le_coe.mp hle)

/-- Below or at the reference (`z ≤ zRef`, `0 < z`), `signedMaxGap` equals `rawExcessGap`. -/
theorem signedMaxGap_eq_rawExcessGap_of_le {z zRef : ℝ} (hz : 0 < z) (hle : z ≤ zRef) :
    signedMaxGap z zRef = rawExcessGap z zRef := by
  have hRef : 0 < zRef := lt_of_lt_of_le hz hle
  have hmax : 0 < max z zRef := lt_max_of_lt_left hz
  rw [signedMaxGap_def, rawExcessGap_def, div_eq_div_iff hmax.ne' hRef.ne', max_eq_right hle]

/-- Ratio representation of `signedMaxGap` for `0 < z` and `0 < zRef`. -/
theorem signedMaxGap_eq_signedMaxGapRatio {z zRef : ℝ} (hz : 0 < z) (hRef : 0 < zRef) :
    signedMaxGap z zRef = signedMaxGapRatio (z / zRef) := by
  rw [signedMaxGap_def, signedMaxGapRatio_def]
  by_cases hlt : z < zRef
  · have hx : z / zRef < 1 := (div_lt_one hRef).mpr hlt
    rw [ite_eq_left_of_eq_true _ _ (eq_true hx), max_eq_right hlt.le]
    field_simp [hRef.ne']
  · have hle : zRef ≤ z := not_lt.mp hlt
    have hx : ¬ z / zRef < 1 := not_lt.mpr ((one_le_div hRef).mpr hle)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hx), max_eq_left hle]
    field_simp [hz.ne', hRef.ne']

/-- `signedMaxGapRatio` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_signedMaxGapRatio : StrictMonoOn signedMaxGapRatio (Set.Ioi 0) := by
  intro a ha b hb hab
  rw [signedMaxGapRatio_def, signedMaxGapRatio_def]
  by_cases ha1 : a < 1 <;> by_cases hb1 : b < 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ha1), ite_eq_left_of_eq_true _ _ (eq_true hb1)]
    linarith
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ha1), ite_eq_right_of_eq_false _ _ (eq_false hb1)]
    have hbge : 1 ≤ b := not_lt.mp hb1
    have hnonneg : 0 ≤ 1 - 1 / b := sub_nonneg.mpr ((div_le_one hb.out).mpr hbge)
    linarith
  · exfalso; linarith
  · rw [ite_eq_right_of_eq_false _ _ (eq_false ha1), ite_eq_right_of_eq_false _ _ (eq_false hb1)]
    have hdiv : 1 / b < 1 / a := one_div_lt_one_div_of_lt ha.out hab
    linarith

/-- Multiplicative scale invariance of `signedMaxGap` for `0 < c`. -/
theorem signedMaxGap_mul_left {c z zRef : ℝ} (hc : 0 < c) :
    signedMaxGap (c * z) (c * zRef) = signedMaxGap z zRef := by
  rw [signedMaxGap_def, signedMaxGap_def, ← mul_max_of_nonneg z zRef hc.le]
  field_simp [hc.ne']

/-- Antisymmetry of `signedMaxGap` under swapping `z` and `zRef`. -/
theorem signedMaxGap_swap (z zRef : ℝ) : signedMaxGap zRef z = -signedMaxGap z zRef := by
  rw [signedMaxGap_def, signedMaxGap_def, max_comm zRef z, ← neg_div, neg_sub]

/-- Reciprocal symmetry of `signedMaxGapRatio` on `(0, ∞)`:
`signedMaxGapRatio (1 / x) = -signedMaxGapRatio x`. -/
theorem signedMaxGapRatio_inv {x : ℝ} (hx : 0 < x) :
    signedMaxGapRatio (1 / x) = -signedMaxGapRatio x := by
  rw [signedMaxGapRatio_def, signedMaxGapRatio_def]
  rcases lt_trichotomy x 1 with hlt | rfl | hgt
  · have h1 : ¬ 1 / x < 1 := not_lt.mpr (one_le_one_div hx hlt.le)
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    field_simp [hx.ne']
    ring
  · norm_num
  · have h1 : 1 / x < 1 := by
      rw [div_lt_one hx]
      exact hgt
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
      ite_eq_right_of_eq_false _ _ (eq_false hgt.not_gt)]
    ring

/-- Range of `z ↦ signedMaxGap z zRef` on `Set.Ioi 0`: `Set.Ioo (-1) 1`. -/
theorem image_signedMaxGap_Ioi {zRef : ℝ} (hRef : 0 < zRef) :
    (fun z ↦ signedMaxGap z zRef) '' Set.Ioi 0 = Set.Ioo (-1) 1 := by
  ext r
  constructor
  · rintro ⟨z, hz, rfl⟩
    dsimp only
    rw [signedMaxGap_eq_signedMaxGapRatio hz hRef, signedMaxGapRatio_def]
    by_cases hx : z / zRef < 1
    · have hpos : 0 < z / zRef := div_pos hz hRef
      rw [ite_eq_left_of_eq_true _ _ (eq_true hx)]
      exact ⟨by linarith, by linarith⟩
    · have hge : 1 ≤ z / zRef := not_lt.mp hx
      have hpos : 0 < z / zRef := div_pos hz hRef
      rw [ite_eq_right_of_eq_false _ _ (eq_false hx)]
      have hdiv : 1 / (z / zRef) ≤ 1 := (div_le_one hpos).mpr hge
      have hdivpos : 0 < 1 / (z / zRef) := one_div_pos.mpr hpos
      exact ⟨by linarith, by linarith⟩
  · intro hr
    by_cases hr0 : r < 0
    · refine ⟨(1 + r) * zRef, mul_pos (by linarith [hr.1]) hRef, ?_⟩
      dsimp only
      have hx_pos : 0 < (1 + r) * zRef := mul_pos (by linarith [hr.1]) hRef
      rw [signedMaxGap_eq_signedMaxGapRatio hx_pos hRef, signedMaxGapRatio_def]
      have hdiv_lt : (1 + r) * zRef / zRef < 1 := by
        rw [mul_div_cancel_right₀ _ hRef.ne']
        linarith
      rw [ite_eq_left_of_eq_true _ _ (eq_true hdiv_lt), mul_div_cancel_right₀ _ hRef.ne']
      ring
    · have hr0' : 0 ≤ r := not_lt.mp hr0
      have h1r : 0 < 1 - r := by linarith [hr.2]
      refine ⟨zRef / (1 - r), div_pos hRef h1r, ?_⟩
      dsimp only
      have hx_pos : 0 < zRef / (1 - r) := div_pos hRef h1r
      rw [signedMaxGap_eq_signedMaxGapRatio hx_pos hRef, signedMaxGapRatio_def]
      have hdiv_ge : ¬ zRef / (1 - r) / zRef < 1 := by
        rw [div_div_cancel_left₀ hRef.ne']
        have hle1 : 1 ≤ 1 / (1 - r) := (one_le_div h1r).mpr (by linarith)
        rw [one_div] at hle1
        exact not_lt.mpr hle1
      rw [ite_eq_right_of_eq_false _ _ (eq_false hdiv_ge), div_div_cancel_left₀ hRef.ne',
        one_div, inv_inv]
      ring

/-- Limit `signedMaxGapRatio x → 1` as `x → ∞`. -/
theorem tendsto_signedMaxGapRatio_atTop :
    Filter.Tendsto signedMaxGapRatio Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun x : ℝ ↦ 1 - 1 / x) Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  rw [signedMaxGapRatio_def, ite_eq_right_of_eq_false _ _ (eq_false hx.not_gt)]

/-- For `0 < z` in `WithTop ℝ` and `0 < zRef`, `extSignedMaxGap z zRef ∈ Set.Ioc (-1) 1`. -/
theorem extSignedMaxGap_mem_Ioc {z : WithTop ℝ} {zRef : ℝ}
    (hz : ((0 : ℝ) : WithTop ℝ) < z) (hRef : 0 < zRef) :
    extSignedMaxGap z zRef ∈ Set.Ioc (-1) 1 := by
  cases z with
  | top => simp
  | coe x =>
    have hx : 0 < x := WithTop.coe_lt_coe.mp hz
    have hmem : signedMaxGap x zRef ∈ Set.Ioo (-1 : ℝ) 1 := by
      rw [← image_signedMaxGap_Ioi hRef]
      exact ⟨x, hx, rfl⟩
    exact ⟨hmem.1, hmem.2.le⟩

/-- Monotonicity of `extSignedMaxGap` in `z : WithTop ℝ` on `(0, ∞]`. -/
theorem extSignedMaxGap_mono_left {z₁ z₂ : WithTop ℝ} {zRef : ℝ} (hRef : 0 < zRef)
    (hz₁ : ((0 : ℝ) : WithTop ℝ) < z₁) (hle : z₁ ≤ z₂) :
    extSignedMaxGap z₁ zRef ≤ extSignedMaxGap z₂ zRef := by
  cases z₂ with
  | top => exact (extSignedMaxGap_mem_Ioc hz₁ hRef).2
  | coe x₂ =>
    cases z₁ with
    | top => simp at hle
    | coe x₁ =>
      have hx₁ : 0 < x₁ := WithTop.coe_lt_coe.mp hz₁
      have hx₁₂ : x₁ ≤ x₂ := WithTop.coe_le_coe.mp hle
      have hx₂ : 0 < x₂ := lt_of_lt_of_le hx₁ hx₁₂
      rw [extSignedMaxGap_coe, extSignedMaxGap_coe,
        signedMaxGap_eq_signedMaxGapRatio hx₁ hRef,
        signedMaxGap_eq_signedMaxGapRatio hx₂ hRef]
      exact strictMonoOn_signedMaxGapRatio.monotoneOn (div_pos hx₁ hRef) (div_pos hx₂ hRef)
        (div_le_div_of_nonneg_right hx₁₂ hRef.le)

/-- Antitonicity of `extSignedMaxGap` in `zRef > 0`. -/
theorem extSignedMaxGap_anti_right {z : WithTop ℝ} {r₁ r₂ : ℝ}
    (hz : ((0 : ℝ) : WithTop ℝ) < z) (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) :
    extSignedMaxGap z r₂ ≤ extSignedMaxGap z r₁ := by
  cases z with
  | top => simp
  | coe x =>
    have hx : 0 < x := WithTop.coe_lt_coe.mp hz
    have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hr₁₂
    rw [extSignedMaxGap_coe, extSignedMaxGap_coe,
      signedMaxGap_eq_signedMaxGapRatio hx hr₂,
      signedMaxGap_eq_signedMaxGapRatio hx hr₁]
    exact strictMonoOn_signedMaxGapRatio.monotoneOn (div_pos hx hr₂) (div_pos hx hr₁)
      (div_le_div_of_nonneg_left hx.le hr₁ hr₁₂)

/-- Nonnegativity of `extSignedMaxGap` when `(zRef : WithTop ℝ) ≤ z` and `0 < zRef`. -/
theorem extSignedMaxGap_nonneg_of_le {z : WithTop ℝ} {zRef : ℝ} (hRef : 0 < zRef)
    (hle : (zRef : WithTop ℝ) ≤ z) : 0 ≤ extSignedMaxGap z zRef := by
  cases z with
  | top => simp
  | coe x =>
    have hx : zRef ≤ x := WithTop.coe_le_coe.mp hle
    rw [extSignedMaxGap_coe, signedMaxGap_eq_bertholdGap_of_le hRef hx, bertholdGap_def]
    exact div_nonneg (abs_nonneg _) (le_trans hRef.le (le_max_right x zRef))

/-- Strict antitonicity of `extSignedMaxGap` in `zRef` at any finite positive `x`. -/
theorem extSignedMaxGap_lt_of_ref_lt {x r₁ r₂ : ℝ} (hx : 0 < x) (hr₁ : 0 < r₁) (hlt : r₁ < r₂) :
    extSignedMaxGap (x : WithTop ℝ) r₂ < extSignedMaxGap (x : WithTop ℝ) r₁ := by
  have hr₂ : 0 < r₂ := lt_trans hr₁ hlt
  rw [extSignedMaxGap_coe, extSignedMaxGap_coe,
    signedMaxGap_eq_signedMaxGapRatio hx hr₂,
    signedMaxGap_eq_signedMaxGapRatio hx hr₁]
  exact strictMonoOn_signedMaxGapRatio (div_pos hx hr₂) (div_pos hx hr₁)
    (div_lt_div_of_pos_left hx hr₁ hlt)

/-- Derivative of `signedMaxGapRatio` at every `x > 0`, including the `C^1` stitch at `x = 1`. -/
theorem hasDerivAt_signedMaxGapRatio {x : ℝ} (hx : 0 < x) :
    HasDerivAt signedMaxGapRatio (if x < 1 then 1 else 1 / x ^ 2) x := by
  rcases lt_trichotomy x 1 with hlt | rfl | hgt
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have h1 : HasDerivAt (fun y : ℝ ↦ y - 1) 1 x := (hasDerivAt_id x).sub_const 1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hlt] with y hy
    rw [signedMaxGapRatio_def, ite_eq_left_of_eq_true _ _ (eq_true hy.out)]
  · simp only [lt_self_iff_false, ↓reduceIte, one_pow, div_one]
    have hl : HasDerivWithinAt (fun y : ℝ ↦ y - 1) 1 (Set.Iic 1) 1 :=
      ((hasDerivAt_id (1 : ℝ)).sub_const 1).hasDerivWithinAt
    have hr : HasDerivWithinAt (fun y : ℝ ↦ 1 - 1 / y) 1 (Set.Ici 1) 1 := by
      have hinv := (hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).const_sub 1
      have hinv' : HasDerivAt (fun y : ℝ ↦ 1 - 1 / y) 1 1 := by
        simpa [one_div] using hinv
      exact hinv'.hasDerivWithinAt
    have hl' : HasDerivWithinAt signedMaxGapRatio 1 (Set.Iic 1) 1 := by
      refine hl.congr (fun y hy ↦ ?_) (by simp [signedMaxGapRatio_def])
      rw [signedMaxGapRatio_def]
      split_ifs with hlt
      · rfl
      · have heq : y = 1 := le_antisymm hy (not_lt.mp hlt)
        subst heq; norm_num
    have hr' : HasDerivWithinAt signedMaxGapRatio 1 (Set.Ici 1) 1 := by
      refine hr.congr (fun y hy ↦ ?_) (by simp [signedMaxGapRatio_def])
      rw [signedMaxGapRatio_def, ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr hy))]
    exact (hl'.union hr').hasDerivAt (by simp [Set.Iic_union_Ici])
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hgt.not_gt)]
    have hinv : HasDerivAt (fun y : ℝ ↦ 1 - 1 / y) (1 / x ^ 2) x := by
      have h := (hasDerivAt_inv hx.ne').const_sub 1
      simpa [one_div] using h
    refine hinv.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hgt] with y hy
    rw [signedMaxGapRatio_def, ite_eq_right_of_eq_false _ _ (eq_false hy.out.not_gt)]

/-- First derivative of `signedMaxGapRatio` at `x = 1` equals `1`. -/
theorem deriv_signedMaxGapRatio_one : deriv signedMaxGapRatio 1 = 1 := by
  simpa using (hasDerivAt_signedMaxGapRatio one_pos).deriv

/-- `signedMaxGapRatio` is continuously differentiable (`C^1`) on `(0, ∞)`. -/
theorem contDiffOn_one_signedMaxGapRatio :
    ContDiffOn ℝ 1 signedMaxGapRatio (Set.Ioi 0) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioi 0)]
  refine ⟨fun x hx ↦ (hasDerivAt_signedMaxGapRatio hx.out).differentiableAt.differentiableWithinAt,
    ?_⟩
  have heq : Set.EqOn (derivWithin signedMaxGapRatio (Set.Ioi 0))
      (fun x ↦ if x < 1 then 1 else 1 / x ^ 2) (Set.Ioi 0) := by
    intro x hx
    rw [(hasDerivAt_signedMaxGapRatio hx.out).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ioi 0 x hx)]
  refine ContinuousOn.congr ?_ heq
  intro x hx
  have hcont_left : ContinuousAt (fun _ : ℝ ↦ (1 : ℝ)) x := continuousAt_const
  have hcont_right : ContinuousAt (fun y : ℝ ↦ (1 : ℝ) / y ^ 2) x :=
    continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hx.out.ne')
  rcases lt_trichotomy x 1 with hlt | rfl | hgt
  · have hev : (fun y ↦ if y < 1 then (1 : ℝ) else 1 / y ^ 2) =ᶠ[𝓝 x] fun _ ↦ 1 := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with y hy
      exact ite_eq_left_of_eq_true _ _ (eq_true hy)
    exact (hcont_left.congr hev.symm).continuousWithinAt
  · have htend : Filter.Tendsto (fun y : ℝ ↦ if y < 1 then (1 : ℝ) else 1 / y ^ 2)
        (𝓝 1) (nhds 1) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hr : Filter.Tendsto (fun y : ℝ ↦ 1 / y ^ 2) (𝓝 1) (nhds 1) := by
        simpa using hcont_right.tendsto
      filter_upwards [(Metric.tendsto_nhds.mp hr) ε hε] with y hy
      split_ifs
      · simpa using hε
      · exact hy
    simpa [ContinuousWithinAt] using htend.mono_left nhdsWithin_le_nhds
  · have hev : (fun y ↦ if y < 1 then (1 : ℝ) else 1 / y ^ 2) =ᶠ[𝓝 x] fun y ↦ 1 / y ^ 2 := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with y hy
      exact ite_eq_right_of_eq_false _ _ (eq_false hy.out.not_gt)
    exact (hcont_right.congr hev.symm).continuousWithinAt

/-- Left second derivative of `signedMaxGapRatio` at `x = 1` is `0`. -/
theorem derivWithin_deriv_signedMaxGapRatio_Iio :
    derivWithin (deriv signedMaxGapRatio) (Set.Iio 1) 1 = 0 := by
  have hconst : HasDerivWithinAt (fun _ : ℝ ↦ (1 : ℝ)) 0 (Set.Iio 1) 1 :=
    hasDerivWithinAt_const 1 (Set.Iio 1) 1
  have hev : deriv signedMaxGapRatio =ᶠ[𝓝[Set.Iio 1] 1] fun _ ↦ 1 := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[Set.Iio 1] 1 := by
      rw [mem_nhdsWithin]
      refine ⟨Set.Ioi 0, isOpen_Ioi, by norm_num, ?_⟩
      intro y ⟨hy0, hy1⟩
      exact ⟨hy0, hy1⟩
    filter_upwards [hmem] with y ⟨hy0, hy1⟩
    have hd := (hasDerivAt_signedMaxGapRatio hy0).deriv
    rw [ite_eq_left_of_eq_true _ _ (eq_true hy1)] at hd
    exact hd
  have hd : HasDerivWithinAt (deriv signedMaxGapRatio) 0 (Set.Iio 1) 1 :=
    hconst.congr_of_eventuallyEq hev deriv_signedMaxGapRatio_one
  exact hd.derivWithin (uniqueDiffWithinAt_Iio 1)

/-- Right second derivative of `signedMaxGapRatio` at `x = 1` is `-2`. -/
theorem derivWithin_deriv_signedMaxGapRatio_Ioi :
    derivWithin (deriv signedMaxGapRatio) (Set.Ioi 1) 1 = -2 := by
  have hpow : HasDerivAt (fun y : ℝ ↦ (y : ℝ) ^ (-2 : ℤ)) ((-2 : ℤ) * (1 : ℝ) ^ (-3 : ℤ)) 1 :=
    hasDerivAt_zpow (-2) 1 (Or.inl one_ne_zero)
  have hpow' : HasDerivWithinAt (fun y : ℝ ↦ (1 : ℝ) / y ^ 2) (-2) (Set.Ioi 1) 1 := by
    have heq : (fun y : ℝ ↦ (y : ℝ) ^ (-2 : ℤ)) = (fun y : ℝ ↦ (1 : ℝ) / y ^ 2) := by
      ext y
      rw [zpow_neg, zpow_two, sq, one_div]
    rw [heq] at hpow
    have hval : ((-2 : ℤ) : ℝ) * (1 : ℝ) ^ (-3 : ℤ) = -2 := by norm_num
    rw [hval] at hpow
    exact hpow.hasDerivWithinAt
  have hev : deriv signedMaxGapRatio =ᶠ[𝓝[Set.Ioi 1] 1] fun y : ℝ ↦ (1 : ℝ) / y ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : 0 < y := lt_trans one_pos hy.out
    have hd := (hasDerivAt_signedMaxGapRatio hy0).deriv
    rw [ite_eq_right_of_eq_false _ _ (eq_false hy.out.not_gt)] at hd
    exact hd
  have h1 : deriv signedMaxGapRatio 1 = (1 : ℝ) / (1 : ℝ) ^ 2 := by
    rw [deriv_signedMaxGapRatio_one]
    norm_num
  have hd : HasDerivWithinAt (deriv signedMaxGapRatio) (-2) (Set.Ioi 1) 1 :=
    hpow'.congr_of_eventuallyEq hev h1
  exact hd.derivWithin (uniqueDiffWithinAt_Ioi 1)

/-- `deriv signedMaxGapRatio` is not differentiable at `x = 1`. -/
theorem not_differentiableAt_deriv_signedMaxGapRatio_one :
    ¬ DifferentiableAt ℝ (deriv signedMaxGapRatio) 1 := by
  intro hdiff
  have hl : derivWithin (deriv signedMaxGapRatio) (Set.Iio 1) 1 =
      deriv (deriv signedMaxGapRatio) 1 :=
    hdiff.derivWithin (uniqueDiffWithinAt_Iio 1)
  have hr : derivWithin (deriv signedMaxGapRatio) (Set.Ioi 1) 1 =
      deriv (deriv signedMaxGapRatio) 1 :=
    hdiff.derivWithin (uniqueDiffWithinAt_Ioi 1)
  rw [derivWithin_deriv_signedMaxGapRatio_Iio] at hl
  rw [derivWithin_deriv_signedMaxGapRatio_Ioi] at hr
  linarith

/-- `signedMaxGapRatio` is not `C^2` on `(0, ∞)`. -/
theorem not_contDiffOn_two_signedMaxGapRatio :
    ¬ ContDiffOn ℝ 2 signedMaxGapRatio (Set.Ioi 0) := by
  intro hc2
  have hc1' : ContDiffOn ℝ 1 (deriv signedMaxGapRatio) (Set.Ioi 0) := by
    have h2 : (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 := rfl
    rw [h2] at hc2
    exact hc2.deriv_of_isOpen isOpen_Ioi le_rfl
  have hdiff : DifferentiableOn ℝ (deriv signedMaxGapRatio) (Set.Ioi 0) :=
    hc1'.differentiableOn one_ne_zero
  exact not_differentiableAt_deriv_signedMaxGapRatio_one
    ((hdiff (1 : ℝ) (by simp)).differentiableAt (isOpen_Ioi.mem_nhds (by norm_num)))

/-- Exact quadratic remainder of `signedMaxGapRatio (1 + g)` above the reference (`0 ≤ g`):
`signedMaxGapRatio (1 + g) - g = -g ^ 2 / (1 + g)`. -/
theorem signedMaxGapRatio_one_add_sub {g : ℝ} (hg : 0 ≤ g) :
    signedMaxGapRatio (1 + g) - g = -g ^ 2 / (1 + g) := by
  have h1 : ¬ 1 + g < 1 := by linarith
  have hden : 1 + g ≠ 0 := by linarith
  rw [signedMaxGapRatio_def, ite_eq_right_of_eq_false _ _ (eq_false h1)]
  field_simp [hden]
  ring

/-- Pointwise conversion above the reference (`zRef ≤ z`, `0 < zRef`):
`signedMaxGap z zRef = 2 * squeezedGap z zRef / (1 + squeezedGap z zRef)`. -/
theorem signedMaxGap_eq_two_mul_squeezedGap_div_one_add {z zRef : ℝ}
    (hRef : 0 < zRef) (hle : zRef ≤ z) :
    signedMaxGap z zRef = 2 * squeezedGap z zRef / (1 + squeezedGap z zRef) := by
  have hz : 0 < z := lt_of_lt_of_le hRef hle
  rw [signedMaxGap_def, squeezedGap_def, max_eq_left hle]
  have hsum : z + zRef ≠ 0 := by linarith
  have h1 : 1 + (z - zRef) / (z + zRef) = 2 * z / (z + zRef) := by
    field_simp [hsum]; ring
  rw [h1, mul_div_assoc', div_div_div_cancel_right₀ hsum]
  field_simp [hz.ne']

/-- Pointwise inverse conversion above the reference (`zRef ≤ z`, `0 < zRef`):
`squeezedGap z zRef = signedMaxGap z zRef / (2 - signedMaxGap z zRef)`. -/
theorem squeezedGap_eq_signedMaxGap_div_two_sub {z zRef : ℝ}
    (hRef : 0 < zRef) (hle : zRef ≤ z) :
    squeezedGap z zRef = signedMaxGap z zRef / (2 - signedMaxGap z zRef) := by
  have hz : 0 < z := lt_of_lt_of_le hRef hle
  rw [signedMaxGap_def, squeezedGap_def, max_eq_left hle]
  have h2 : 2 - (z - zRef) / z = (z + zRef) / z := by
    field_simp [hz.ne']; ring
  rw [h2, div_div_div_cancel_right₀ hz.ne']

/-- Pointwise conversion below the reference (`0 < z`, `z ≤ zRef`):
`signedMaxGap z zRef = 2 * squeezedGap z zRef / (1 - squeezedGap z zRef)`. -/
theorem signedMaxGap_eq_two_mul_squeezedGap_div_one_sub {z zRef : ℝ}
    (hz : 0 < z) (hle : z ≤ zRef) :
    signedMaxGap z zRef = 2 * squeezedGap z zRef / (1 - squeezedGap z zRef) := by
  have hRef : 0 < zRef := lt_of_lt_of_le hz hle
  rw [signedMaxGap_def, squeezedGap_def, max_eq_right hle]
  have hsum : z + zRef ≠ 0 := by linarith
  have h1 : 1 - (z - zRef) / (z + zRef) = 2 * zRef / (z + zRef) := by
    field_simp [hsum]; ring
  rw [h1, mul_div_assoc', div_div_div_cancel_right₀ hsum]
  field_simp [hRef.ne']

/-- Pointwise inverse conversion below the reference (`0 < z`, `z ≤ zRef`):
`squeezedGap z zRef = signedMaxGap z zRef / (2 + signedMaxGap z zRef)`. -/
theorem squeezedGap_eq_signedMaxGap_div_two_add {z zRef : ℝ}
    (hz : 0 < z) (hle : z ≤ zRef) :
    squeezedGap z zRef = signedMaxGap z zRef / (2 + signedMaxGap z zRef) := by
  have hRef : 0 < zRef := lt_of_lt_of_le hz hle
  rw [signedMaxGap_def, squeezedGap_def, max_eq_right hle]
  have h2 : 2 + (z - zRef) / zRef = (z + zRef) / zRef := by
    field_simp [hRef.ne']; ring
  rw [h2, div_div_div_cancel_right₀ hRef.ne']

/-- Above the reference (`zRef < z`, `0 < zRef`), `squeezedGap z zRef < signedMaxGap z zRef`. -/
theorem squeezedGap_lt_signedMaxGap_of_lt {z zRef : ℝ} (hRef : 0 < zRef) (hlt : zRef < z) :
    squeezedGap z zRef < signedMaxGap z zRef := by
  rw [squeezedGap_def, signedMaxGap_def, max_eq_left hlt.le]
  have hz : 0 < z := lt_trans hRef hlt
  have hsum : 0 < z + zRef := by linarith
  exact div_lt_div_of_pos_left (sub_pos.mpr hlt) hz (by linarith)

/-- Below the reference (`0 < z`, `z < zRef`), `signedMaxGap z zRef < squeezedGap z zRef`. -/
theorem signedMaxGap_lt_squeezedGap_of_lt {z zRef : ℝ} (hz : 0 < z) (hlt : z < zRef) :
    signedMaxGap z zRef < squeezedGap z zRef := by
  rw [signedMaxGap_def, squeezedGap_def, max_eq_right hlt.le]
  have hRef : 0 < zRef := lt_trans hz hlt
  have hsum : 0 < z + zRef := by linarith
  rw [div_lt_div_iff₀ hRef hsum]
  nlinarith

/-- Strict magnitude comparison: for `0 < z`, `0 < zRef`, and `z ≠ zRef`,
`|squeezedGap z zRef| < |signedMaxGap z zRef|`. -/
theorem abs_squeezedGap_lt_abs_signedMaxGap {z zRef : ℝ}
    (hz : 0 < z) (hRef : 0 < zRef) (hne : z ≠ zRef) :
    |squeezedGap z zRef| < |signedMaxGap z zRef| := by
  rcases ne_iff_lt_or_gt.mp hne with hlt | hgt
  · have h1 : squeezedGap z zRef < 0 := (squeezedGap_neg_iff hz hRef).mpr hlt
    have h2 : signedMaxGap z zRef < squeezedGap z zRef := signedMaxGap_lt_squeezedGap_of_lt hz hlt
    rw [abs_of_neg h1, abs_of_neg (lt_trans h2 h1)]
    linarith
  · have h1 : 0 < squeezedGap z zRef := (squeezedGap_pos_iff hz hRef).mpr hgt
    have h2 : squeezedGap z zRef < signedMaxGap z zRef :=
      squeezedGap_lt_signedMaxGap_of_lt hRef hgt
    rw [abs_of_pos h1, abs_of_pos (lt_trans h1 h2)]
    exact h2

end Papers.arxiv_2608_18288

end
end
