module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pang Ern Thang, "A Modular Form Proof of
   the Irrationality of $ζ\left(3\right)$", arXiv:2607.17123, https://arxiv.org/abs/2607.17123.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2607_17123.EichlerFricke
public import Papers.arxiv_2607_17123.HauptmodulY
public import Papers.arxiv_2607_17123.ModularFunctions
public import Papers.arxiv_2607_17123.ModularParamT

import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Meromorphic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-!
# Fundamental Region $\mathrm{I}$, Symmetries, Distinguished Points, and Boundary Asymptotics

Formalizes the geometry of the fundamental region $\mathrm{I}$ and its reflection $\mathrm{II}$
from Proposition 4 and Figure 4 (`\label{fig:region-I-under-t}`) of Pang Ern Thang's
*A Modular Form Proof of the Irrationality of $\zeta(3)$* (`main__2_.tex`, lines 398–706),
proved under standard Lean axioms:

1. **Coordinate and Upper Half-Plane Helpers**: shared `normSq_sub_five_twelfths`,
   `normSq_add_five_twelfths`, `sq_sqrt_coe`, `coe_ofComplex_eq`, `cont_ofComplex`, and
   `im_smul_SL` utilities used across the region-map modules.
2. **Regions $\mathrm{I}$ and $\mathrm{II}$**: openness, nonemptiness, path-connectedness of
   `regionI`, closure bounds, and the anti-holomorphic reflection `reflUHP` (`τ ↦ -conj τ`) with
   `tMod (reflUHP τ) = conj (tMod τ)`.
3. **Side-pairing matrix and distinguished points**: `matB = !![-5, -2; -12, -5] ∈ Γ₁(6)`,
   `T * matB⁻¹ = cuspHalfSL * T⁻³ * cuspHalfSL⁻¹`, and the boundary points `tauZero = i / √6` and
   `tauOne = 2/5 + i / (5√6)` with exact values `tMod tauZero = (√2 - 1)^4` and
   `tMod tauOne = (√2 + 1)^4`.
4. **Boundary asymptotics**: `tMod τ → ∞` as `τ ∈ closure regionI` approaches `1/2`, and
   `tMod (1/4 + i*y) → 0` with strictly positive imaginary part as `y → ∞`.

## Source correspondence

- `main__2_.tex` (`arXiv:2607.17123v1`), Section 2, Proposition 4 and Figure 4 (lines 398–706).

-/

public noncomputable section

open Complex Filter Function Matrix Matrix.SpecialLinearGroup MulAction OnePoint Set
open TauCeti.RiemannSurface Topology UpperHalfPlane
open CongruenceSubgroup Subgroup.CompactifiedQuotient
open scoped ContDiff Manifold MatrixGroups Real

namespace Papers.arxiv_2607_17123

/-! ### 0. Coordinate and Upper Half-Plane Helpers -/

/-- Squared norm formula for `z - 5 / 12`. -/
theorem normSq_sub_five_twelfths (z : ℂ) :
    Complex.normSq (z - 5 / 12) = (z.re - 5 / 12) ^ 2 + z.im ^ 2 := by
  rw [show (5 / 12 : ℂ) = ((5 / 12 : ℝ) : ℂ) by norm_num, Complex.normSq_apply]; simp [sq]

/-- Squared norm formula for `z + 5 / 12`. -/
theorem normSq_add_five_twelfths (z : ℂ) :
    Complex.normSq (z + 5 / 12) = (z.re + 5 / 12) ^ 2 + z.im ^ 2 := by
  rw [show (5 / 12 : ℂ) = ((5 / 12 : ℝ) : ℂ) by norm_num, Complex.normSq_apply]; simp [sq]

/-- Complex square of `(Real.sqrt n : ℂ)` for `0 ≤ n`. -/
theorem sq_sqrt_coe {n : ℝ} (hn : 0 ≤ n) : (Real.sqrt n : ℂ) ^ 2 = n := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt hn]

/-- Coercion of `UpperHalfPlane.ofComplex z` when `0 < z.im`. -/
theorem coe_ofComplex_eq {z : ℂ} (hz : 0 < z.im) :
    (UpperHalfPlane.ofComplex z : ℂ) = z := by
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz, UpperHalfPlane.coe_mk]

/-- Continuity of `t ↦ UpperHalfPlane.ofComplex (f t)` when `f` is continuous with `im > 0`. -/
theorem cont_ofComplex {f : ℝ → ℂ} {s : Set ℝ} (hf : ContinuousOn f s)
    (him : ∀ t ∈ s, 0 < (f t).im) :
    ContinuousOn (fun t ↦ UpperHalfPlane.ofComplex (f t)) s :=
  UpperHalfPlane.isEmbedding_coe.continuousOn_iff.mpr
    (hf.congr fun t ht ↦ coe_ofComplex_eq (him t ht))

/-- Imaginary part of the `SL(2, ℤ)` action on `ℍ`. -/
theorem im_smul_SL (g : SL(2, ℤ)) (τ : ℍ) :
    (g • τ).im = (τ : ℂ).im / Complex.normSq ((g 1 0 : ℂ) * (τ : ℂ) + (g 1 1 : ℂ)) := by
  rw [MulAction.compHom_smul_def, UpperHalfPlane.im_smul_eq_div_normSq]
  simp [UpperHalfPlane.denom, algebraMap_int_eq]

/-! ### 1. Regions $\mathrm{I}$ and $\mathrm{II}$, Connectedness, and Reflection -/

/-- Shaded open region `I`: `0 < re τ < 1/2`, `|τ|^2 > 1/6`, `|τ - 5/12|^2 > 1/144`. -/
def regionI : Set ℍ := {τ : ℍ | 0 < (τ : ℂ).re ∧ (τ : ℂ).re < 1 / 2 ∧
  (1 / 6 : ℝ) < Complex.normSq (τ : ℂ) ∧ (1 / 144 : ℝ) < Complex.normSq ((τ : ℂ) - 5 / 12)}

/-- Definitional equality for `regionI`. -/
theorem regionI_def : regionI = {τ : ℍ | 0 < (τ : ℂ).re ∧ (τ : ℂ).re < 1 / 2 ∧
    (1 / 6 : ℝ) < Complex.normSq (τ : ℂ) ∧
    (1 / 144 : ℝ) < Complex.normSq ((τ : ℂ) - 5 / 12)} := by rw [regionI]

/-- Membership characterization for `regionI`. -/
@[simp] theorem mem_regionI_iff {τ : ℍ} :
    τ ∈ regionI ↔ 0 < (τ : ℂ).re ∧ (τ : ℂ).re < 1 / 2 ∧
      (1 / 6 : ℝ) < Complex.normSq (τ : ℂ) ∧
      (1 / 144 : ℝ) < Complex.normSq ((τ : ℂ) - 5 / 12) := by rw [regionI_def]; rfl

/-- Reflected open region `II`: `-1/2 < re τ < 0`, `|τ|^2 > 1/6`, `|τ + 5/12|^2 > 1/144`. -/
def regionII : Set ℍ := {τ : ℍ | -(1 / 2 : ℝ) < (τ : ℂ).re ∧ (τ : ℂ).re < 0 ∧
  (1 / 6 : ℝ) < Complex.normSq (τ : ℂ) ∧ (1 / 144 : ℝ) < Complex.normSq ((τ : ℂ) + 5 / 12)}

/-- Definitional equality for `regionII`. -/
theorem regionII_def : regionII = {τ : ℍ | -(1 / 2 : ℝ) < (τ : ℂ).re ∧ (τ : ℂ).re < 0 ∧
    (1 / 6 : ℝ) < Complex.normSq (τ : ℂ) ∧
    (1 / 144 : ℝ) < Complex.normSq ((τ : ℂ) + 5 / 12)} := by rw [regionII]

/-- Membership characterization for `regionII`. -/
@[simp] theorem mem_regionII_iff {τ : ℍ} :
    τ ∈ regionII ↔ -(1 / 2 : ℝ) < (τ : ℂ).re ∧ (τ : ℂ).re < 0 ∧
      (1 / 6 : ℝ) < Complex.normSq (τ : ℂ) ∧
      (1 / 144 : ℝ) < Complex.normSq ((τ : ℂ) + 5 / 12) := by rw [regionII_def]; rfl

private lemma isOpen_region_aux (a b : ℝ) (c : ℂ) : IsOpen {τ : ℍ | a < (τ : ℂ).re ∧
    (τ : ℂ).re < b ∧ (1 / 6 : ℝ) < Complex.normSq (τ : ℂ) ∧
    (1 / 144 : ℝ) < Complex.normSq ((τ : ℂ) + c)} :=
  let hc := UpperHalfPlane.continuous_coe
  (isOpen_Ioi.preimage (Complex.continuous_re.comp hc)).inter <|
    (isOpen_Iio.preimage (Complex.continuous_re.comp hc)).inter <|
    (isOpen_Ioi.preimage (Complex.continuous_normSq.comp hc)).inter
    (isOpen_Ioi.preimage (Complex.continuous_normSq.comp (hc.add continuous_const)))

/-- `regionI` is open in `ℍ`. -/
theorem isOpen_regionI : IsOpen regionI := by
  rw [regionI_def]; simpa only [sub_eq_add_neg] using isOpen_region_aux 0 (1 / 2) (-(5 / 12))

/-- `regionII` is open in `ℍ`. -/
theorem isOpen_regionII : IsOpen regionII := by
  rw [regionII_def]; exact isOpen_region_aux _ 0 (5 / 12)

/-- Any point `z` with `0 < z.re < 1/2` and `1 < z.im` lies in `regionI`. -/
theorem box_mem_regionI {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 1 / 2) (him : 1 < z.im) :
    UpperHalfPlane.ofComplex z ∈ regionI := by
  rw [mem_regionI_iff, coe_ofComplex_eq (by linarith), normSq_sub_five_twelfths,
    Complex.normSq_apply]
  exact ⟨h0, h1, by nlinarith, by nlinarith⟩

/-- `regionI` is nonempty (`1/4 + 2i ∈ regionI`). -/
theorem nonempty_regionI : regionI.Nonempty :=
  ⟨UpperHalfPlane.ofComplex (1 / 4 + 2 * Complex.I),
    box_mem_regionI (by norm_num) (by norm_num) (by norm_num)⟩

/-- `regionI` is path-connected. -/
theorem isPathConnected_regionI : IsPathConnected regionI := by
  refine ⟨UpperHalfPlane.ofComplex (1 / 4 + 2 * Complex.I),
    box_mem_regionI (by norm_num) (by norm_num) (by norm_num), fun τ hτ ↦ ?_⟩
  have hτ' := mem_regionI_iff.mp hτ
  let M : ℝ := max 2 τ.im
  have hM2 : 2 ≤ M := le_max_left _ _
  have hMy : τ.im ≤ M := le_max_right _ _
  have hre0 : (τ : ℂ).re = τ.re := rfl
  have him0 : (τ : ℂ).im = τ.im := rfl
  let f : ℝ → ℂ := fun t ↦ (τ : ℂ).re + Complex.I * (((1 - t) * τ.im + t * M : ℝ) : ℂ)
  let g : ℝ → ℂ := fun t ↦
    ((1 - t : ℝ) : ℂ) * ((τ : ℂ).re + Complex.I * M) + (t : ℂ) * (1 / 4 + 2 * Complex.I)
  have hf_im : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (f t).im := fun t ht ↦ by
    simp only [f, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add]
    nlinarith [ht.1, ht.2, τ.im_pos, hMy]
  have h14_eq : (1 / 4 + 2 * Complex.I : ℂ) = ((1 / 4 : ℝ) : ℂ) + Complex.I * ((2 : ℝ) : ℂ) := by
    push_cast; ring
  have hg_ri : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (g t).re ∧ (g t).re < 1 / 2 ∧ 1 < (g t).im := by
    intro t ht
    have hgre : (g t).re = (1 - t) * (τ : ℂ).re + t * (1 / 4) := by
      dsimp only [g]; rw [h14_eq]
      simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    have hgim : (g t).im = (1 - t) * M + t * 2 := by
      dsimp only [g]; rw [h14_eq]
      simp [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    rw [hgre, hgim]
    exact ⟨by nlinarith [ht.1, ht.2, hτ'.1], by nlinarith [ht.1, ht.2, hτ'.2.1],
      by nlinarith [ht.1, ht.2, hM2]⟩
  have hf0 : UpperHalfPlane.ofComplex (f 0) = τ := by
    rw [show f 0 = (τ : ℂ) by apply Complex.ext <;> simp [f], UpperHalfPlane.ofComplex_apply]
  have hv : JoinedIn regionI τ (UpperHalfPlane.ofComplex ((τ : ℂ).re + Complex.I * M)) :=
    JoinedIn.ofLine (cont_ofComplex (f := f) (by fun_prop) hf_im) hf0 (by simp [f]) <| by
      rintro _ ⟨t, ht, rfl⟩
      have h1 := hτ'.2.2.1; rw [Complex.normSq_apply] at h1
      have h2 := hτ'.2.2.2; rw [normSq_sub_five_twelfths] at h2
      rw [mem_regionI_iff, coe_ofComplex_eq (hf_im t ht), normSq_sub_five_twelfths,
        Complex.normSq_apply]
      have hre : (f t).re = (τ : ℂ).re := by simp [f]
      have hge : (τ : ℂ).im ≤ (f t).im := by
        simp only [f, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, zero_mul, one_mul, zero_add]
        nlinarith [ht.1, ht.2, hMy]
      rw [hre]
      exact ⟨hτ'.1, hτ'.2.1, by nlinarith [τ.im_pos, him0], by nlinarith [τ.im_pos, him0]⟩
  have hg0 :
      UpperHalfPlane.ofComplex (g 0) = UpperHalfPlane.ofComplex ((τ : ℂ).re + Complex.I * M) := by
    simp [g]
  have hg1 : UpperHalfPlane.ofComplex (g 1) = UpperHalfPlane.ofComplex (1 / 4 + 2 * Complex.I) := by
    simp [g]
  have hh : JoinedIn regionI (UpperHalfPlane.ofComplex ((τ : ℂ).re + Complex.I * M))
      (UpperHalfPlane.ofComplex (1 / 4 + 2 * Complex.I)) :=
    JoinedIn.ofLine
      (cont_ofComplex (f := g) (by fun_prop) fun t ht ↦ by linarith [(hg_ri t ht).2.2])
      hg0 hg1 <| by
        rintro _ ⟨t, ht, rfl⟩
        exact box_mem_regionI (hg_ri t ht).1 (hg_ri t ht).2.1 (hg_ri t ht).2.2
  exact (hv.trans hh).symm

/-- `regionI` is connected. -/
theorem isConnected_regionI : IsConnected regionI :=
  IsPathConnected.isConnected isPathConnected_regionI

/-- `regionI` is preconnected. -/
theorem isPreconnected_regionI : IsPreconnected regionI := isConnected_regionI.isPreconnected

/-- Coordinate bounds satisfied on `closure regionI`. -/
theorem mem_closure_regionI_bounds {τ : ℍ} (hτ : τ ∈ closure regionI) :
    0 ≤ (τ : ℂ).re ∧ (τ : ℂ).re ≤ 1 / 2 ∧ (1 / 6 : ℝ) ≤ Complex.normSq (τ : ℂ) ∧
      (1 / 144 : ℝ) ≤ Complex.normSq ((τ : ℂ) - 5 / 12) := by
  have hc : Continuous (UpperHalfPlane.coe : ℍ → ℂ) := UpperHalfPlane.continuous_coe
  have hclosed : IsClosed {τ : ℍ | 0 ≤ (τ : ℂ).re ∧ (τ : ℂ).re ≤ 1 / 2 ∧
      (1 / 6 : ℝ) ≤ Complex.normSq (τ : ℂ) ∧
      (1 / 144 : ℝ) ≤ Complex.normSq ((τ : ℂ) - 5 / 12)} :=
    (isClosed_le continuous_const (Complex.continuous_re.comp hc)).inter <|
      (isClosed_le (Complex.continuous_re.comp hc) continuous_const).inter <|
        (isClosed_le continuous_const (Complex.continuous_normSq.comp hc)).inter
          (isClosed_le continuous_const
            (Complex.continuous_normSq.comp (hc.sub continuous_const)))
  refine closure_minimal (fun _ hz ↦ ?_) hclosed hτ
  have h := mem_regionI_iff.mp hz
  exact ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩

/-- Criterion for `τ ∈ closure regionI` via an approaching curve `f : ℝ → ℂ` on `𝓝[>] 0`. -/
theorem mem_closure_regionI_of_tendsto {τ : ℍ} {f : ℝ → ℂ} (hf : ContinuousAt f 0)
    (hf0 : f 0 = (τ : ℂ)) (hmem : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < (f t).re ∧ (f t).re < 1 / 2 ∧
      (1 / 6 : ℝ) < Complex.normSq (f t) ∧ (1 / 144 : ℝ) < Complex.normSq (f t - 5 / 12)) :
    τ ∈ closure regionI := by
  have him : ∀ᶠ t : ℝ in 𝓝 0, 0 < (f t).im :=
    (Complex.continuous_im.continuousAt.comp hf).eventually
      (isOpen_Ioi.mem_nhds (by rw [Function.comp_apply, hf0]; exact τ.im_pos))
  have htend_c : Tendsto (fun t ↦ (UpperHalfPlane.ofComplex (f t) : ℂ)) (𝓝[>] 0) (𝓝 (τ : ℂ)) :=
    ((hf0 ▸ hf.tendsto).mono_left nhdsWithin_le_nhds).congr' <| by
      filter_upwards [nhdsWithin_le_nhds him] with t ht
      exact (coe_ofComplex_eq ht).symm
  refine mem_closure_of_tendsto (UpperHalfPlane.isEmbedding_coe.tendsto_nhds_iff.mpr htend_c) ?_
  filter_upwards [nhdsWithin_le_nhds him, hmem] with t ht h
  rw [mem_regionI_iff, coe_ofComplex_eq ht]; exact h

/-- Reflection of `ℍ` across the imaginary axis: `τ ↦ -conj τ`. -/
def reflUHP (τ : ℍ) : ℍ := UpperHalfPlane.ofComplex (-starRingEnd ℂ (τ : ℂ))

/-- Definitional equality for `reflUHP`. -/
theorem reflUHP_def (τ : ℍ) :
    reflUHP τ = UpperHalfPlane.ofComplex (-starRingEnd ℂ (τ : ℂ)) := by rw [reflUHP]

/-- Complex coordinate formula for `reflUHP`. -/
@[simp] theorem coe_reflUHP (τ : ℍ) : (reflUHP τ : ℂ) = -starRingEnd ℂ (τ : ℂ) :=
  coe_ofComplex_eq (by simp [τ.im_pos])

/-- `reflUHP` is an involution on `ℍ`. -/
@[simp] theorem reflUHP_reflUHP (τ : ℍ) : reflUHP (reflUHP τ) = τ := by ext; simp

/-- `reflUHP` is continuous on `ℍ`. -/
theorem continuous_reflUHP : Continuous reflUHP :=
  UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr <| by
    have h : (UpperHalfPlane.coe ∘ reflUHP : ℍ → ℂ) = fun τ : ℍ ↦ -starRingEnd ℂ (τ : ℂ) :=
      funext fun τ ↦ coe_reflUHP τ
    rw [h]
    exact continuous_neg.comp (Complex.continuous_conj.comp UpperHalfPlane.continuous_coe)

/-- `reflUHP` sends `regionI` bijectively to `regionII`. -/
theorem reflUHP_mem_regionII_iff {τ : ℍ} : reflUHP τ ∈ regionII ↔ τ ∈ regionI := by
  rw [mem_regionII_iff, mem_regionI_iff, coe_reflUHP, Complex.neg_re, Complex.conj_re]
  rw [show Complex.normSq (-starRingEnd ℂ (τ : ℂ)) = Complex.normSq (τ : ℂ) by
    simp [Complex.normSq_neg, Complex.normSq_conj]]
  rw [show Complex.normSq (-starRingEnd ℂ (τ : ℂ) + 5 / 12) = Complex.normSq ((τ : ℂ) - 5 / 12) by
    rw [show -starRingEnd ℂ (τ : ℂ) + 5 / 12 = -starRingEnd ℂ ((τ : ℂ) - 5 / 12) by
      rw [show (5 / 12 : ℂ) = ((5 / 12 : ℝ) : ℂ) by norm_num, map_sub, Complex.conj_ofReal]; ring,
      Complex.normSq_neg, Complex.normSq_conj]]
  exact ⟨fun ⟨a, b, c, d⟩ ↦ ⟨by linarith, by linarith, c, d⟩,
    fun ⟨a, b, c, d⟩ ↦ ⟨by linarith, by linarith, c, d⟩⟩

/-- `reflUHP` sends `regionII` bijectively to `regionI`. -/
theorem reflUHP_mem_regionI_iff {τ : ℍ} : reflUHP τ ∈ regionI ↔ τ ∈ regionII := by
  rw [← reflUHP_mem_regionII_iff, reflUHP_reflUHP]

/-- `reflUHP` maps `closure regionI` onto `closure regionII`. -/
theorem reflUHP_mem_closure_regionII_iff {τ : ℍ} :
    reflUHP τ ∈ closure regionII ↔ τ ∈ closure regionI := by
  have himI : reflUHP '' regionI = regionII := by
    ext z; exact ⟨fun ⟨w, hw, h⟩ ↦ h ▸ reflUHP_mem_regionII_iff.mpr hw,
      fun hz ↦ ⟨reflUHP z, reflUHP_mem_regionI_iff.mpr hz, reflUHP_reflUHP z⟩⟩
  have himII : reflUHP '' regionII = regionI := by
    ext z; exact ⟨fun ⟨w, hw, h⟩ ↦ h ▸ reflUHP_mem_regionI_iff.mpr hw,
      fun hz ↦ ⟨reflUHP z, reflUHP_mem_regionII_iff.mpr hz, reflUHP_reflUHP z⟩⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsub := image_closure_subset_closure_image continuous_reflUHP (s := regionII)
    rw [himII] at hsub
    exact reflUHP_reflUHP τ ▸ hsub ⟨reflUHP τ, h, rfl⟩
  · have hsub := image_closure_subset_closure_image continuous_reflUHP (s := regionI)
    rw [himI] at hsub
    exact hsub ⟨τ, h, rfl⟩

/-- `regionII` is nonempty (`-1/4 + 2i ∈ regionII`). -/
theorem nonempty_regionII : regionII.Nonempty :=
  ⟨reflUHP (UpperHalfPlane.ofComplex (1 / 4 + 2 * Complex.I)),
    reflUHP_mem_regionII_iff.mpr (box_mem_regionI (by norm_num) (by norm_num) (by norm_num))⟩

/-- Conjugation equivariance of `qParam 1` under `reflUHP`. -/
theorem qParam_reflUHP (τ : ℍ) :
    Function.Periodic.qParam 1 (reflUHP τ) = starRingEnd ℂ (Function.Periodic.qParam 1 τ) := by
  rw [coe_reflUHP]
  change Complex.exp (2 * ↑Real.pi * Complex.I * (-starRingEnd ℂ (τ : ℂ)) / 1) =
    starRingEnd ℂ (Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ) / 1))
  rw [← Complex.exp_conj]; congr 1
  simp only [div_one, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring

/-- Conjugation symmetry of `tMod` under `reflUHP`: `t(-conj τ) = conj (t(τ))`. -/
theorem tMod_reflUHP (τ : ℍ) : tMod (reflUHP τ) = starRingEnd ℂ (tMod τ) := by
  rw [tMod_eq_tProdQ, tMod_eq_tProdQ, qParam_reflUHP,
    tProdQ_conj (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos)]

/-! ### 2. Boundary Pairing Matrix `matB` and Distinguished Points -/

/-- Side-pairing matrix `B = !![-5, -2; -12, -5] ∈ Γ₁(6)`. -/
def matB : SL(2, ℤ) := ⟨!![-5, -2; -12, -5], by decide⟩

/-- Definitional equality for `matB`. -/
theorem matB_def : matB = ⟨!![-5, -2; -12, -5], by decide⟩ := by rw [matB]

/-- Defining matrix of `matB`. -/
@[simp] theorem coe_matB : (matB : Matrix (Fin 2) (Fin 2) ℤ) = !![-5, -2; -12, -5] := by rw [matB]

/-- `matB ∈ Γ₁(6)`. -/
theorem matB_mem_Gamma1_six : matB ∈ Gamma1 6 := by
  rw [CongruenceSubgroup.mem_Gamma1_iff_dvd_lowerRow]; simp [coe_matB]

/-- `matB⁻¹ ∈ Γ₁(6)`. -/
theorem matB_inv_mem_Gamma1_six : matB⁻¹ ∈ Gamma1 6 := inv_mem matB_mem_Gamma1_six

private lemma coe_matB_inv :
    ((matB⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![-5, 2; 12, -5] := by
  rw [coe_inv, adjugate_fin_two, coe_matB]; decide

/-- On the boundary circle `|τ - 5/12|^2 = 1/144`, `matB⁻¹ • τ = reflUHP τ`. -/
theorem matB_inv_smul_reflUHP_of_normSq {τ : ℍ}
    (h : Complex.normSq ((τ : ℂ) - 5 / 12) = 1 / 144) : matB⁻¹ • τ = reflUHP τ := by
  ext; rw [UpperHalfPlane.coe_specialLinearGroup_apply, coe_reflUHP]
  simp only [coe_matB_inv, algebraMap_int_eq, eq_intCast, of_apply, cons_val', cons_val_zero,
    cons_val_one, empty_val', cons_val_fin_one]; push_cast
  have hmul : ((12 : ℂ) * (τ : ℂ) - 5) * (12 * starRingEnd ℂ (τ : ℂ) - 5) = 1 := by
    have h144 : 144 * (((τ : ℂ) - 5 / 12) * starRingEnd ℂ ((τ : ℂ) - 5 / 12)) = 1 := by
      rw [Complex.mul_conj, h]; norm_num
    rwa [show 144 * (((τ : ℂ) - 5 / 12) * starRingEnd ℂ ((τ : ℂ) - 5 / 12)) =
        ((12 : ℂ) * (τ : ℂ) - 5) * (12 * starRingEnd ℂ (τ : ℂ) - 5) by
      rw [show (5 / 12 : ℂ) = ((5 / 12 : ℝ) : ℂ) by norm_num, map_sub, Complex.conj_ofReal]
      push_cast; ring] at h144
  have hden : (12 : ℂ) * (τ : ℂ) + (-5 : ℂ) ≠ 0 := fun h0 ↦
    zero_ne_one
      (by rwa [show (12 : ℂ) * (τ : ℂ) - 5 = 0 by linear_combination h0, zero_mul] at hmul)
  rw [div_eq_iff hden]; linear_combination hmul / 12

/-- Conjugacy identity `T * B⁻¹ = cuspHalfSL * T⁻³ * cuspHalfSL⁻¹`. -/
theorem T_mul_matB_inv_eq :
    ModularGroup.T * matB⁻¹ = cuspHalfSL * ModularGroup.T ^ (-3 : ℤ) * cuspHalfSL⁻¹ := by
  ext i j
  have hT3 : ((ModularGroup.T ^ (-3 : ℤ) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, -3; 0, 1] := by decide
  have hHinv : ((cuspHalfSL⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -2, 1] := by
    rw [coe_inv, adjugate_fin_two, coe_cuspHalfSL]; decide
  simp only [coe_mul, ModularGroup.coe_T, coe_matB_inv, coe_cuspHalfSL, hT3, hHinv]
  fin_cases i <;> fin_cases j <;> decide

/-- Points on the lower circular boundary arc `|τ|^2 = 1/6` with `0 ≤ re τ ≤ 2/5` lie in
`closure regionI`. -/
theorem mem_closure_regionI_of_arc_coords {τ : ℍ} (h0 : 0 ≤ (τ : ℂ).re)
    (h25 : (τ : ℂ).re ≤ 2 / 5) (hns : Complex.normSq (τ : ℂ) = 1 / 6) :
    τ ∈ closure regionI := by
  let x : ℝ := (τ : ℂ).re; let y : ℝ := (τ : ℂ).im; have hy_pos : 0 < y := τ.im_pos
  have hsq : x ^ 2 + y ^ 2 = 1 / 6 := by rw [← hns, Complex.normSq_apply, ← sq, ← sq]
  have hy13 : 1 / 13 < y := by nlinarith
  refine mem_closure_regionI_of_tendsto
    (f := fun t : ℝ ↦ (τ : ℂ) + (t : ℂ) / 100 + Complex.I * t) (by fun_prop) (by simp) ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
  have hre : ((τ : ℂ) + (t : ℂ) / 100 + Complex.I * t).re = x + t / 100 := by simp [x]
  have him : ((τ : ℂ) + (t : ℂ) / 100 + Complex.I * t).im = y + t := by simp [y]
  rw [normSq_sub_five_twelfths, Complex.normSq_apply, hre, him, ← sq, ← sq]
  exact ⟨by linarith [ht.1], by linarith [ht.2], by nlinarith [ht.1], by nlinarith [ht.1]⟩

/-- `(√2 - 1)^4 = 17 - 12√2`. -/
theorem tMod_tauZero_eq_sub : (((Real.sqrt 2 - 1) ^ 4 : ℝ) : ℂ) = 17 - 12 * Real.sqrt 2 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2 : (Real.sqrt 2 - 1) ^ 2 = 3 - 2 * Real.sqrt 2 := by nlinarith [hs]
  rw [show (Real.sqrt 2 - 1) ^ 4 = ((Real.sqrt 2 - 1) ^ 2) ^ 2 by ring, h2,
    show (3 - 2 * Real.sqrt 2) ^ 2 = 17 - 12 * Real.sqrt 2 by nlinarith [hs]]; push_cast; ring

/-- `(√2 + 1)^4 = 17 + 12√2`. -/
theorem tMod_tauOne_eq_add : (((Real.sqrt 2 + 1) ^ 4 : ℝ) : ℂ) = 17 + 12 * Real.sqrt 2 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2 : (Real.sqrt 2 + 1) ^ 2 = 3 + 2 * Real.sqrt 2 := by nlinarith [hs]
  rw [show (Real.sqrt 2 + 1) ^ 4 = ((Real.sqrt 2 + 1) ^ 2) ^ 2 by ring, h2,
    show (3 + 2 * Real.sqrt 2) ^ 2 = 17 + 12 * Real.sqrt 2 by nlinarith [hs]]; push_cast; ring

/-- Algebraic identity relating `tMod τ^2 - 34 * tMod τ + 1` to
`(9 * yMod τ^2 - 18 * yMod τ + 1)^2`. -/
theorem tMod_quad_eq_yMod_sq (τ : ℍ) :
    (1 - yMod τ) ^ 2 * (tMod τ ^ 2 - 34 * tMod τ + 1) = (9 * yMod τ ^ 2 - 18 * yMod τ + 1) ^ 2 := by
  have h1Y : 1 - yMod τ ≠ 0 := sub_ne_zero.mpr (yMod_ne_one τ).symm
  rw [tMod_eq_yMod]; field_simp [h1Y]; ring

/-- Factorization of `t^2 - 34 * t + 1` over `ℂ` with roots `(√2 ± 1)^4`. -/
theorem t_quad_factor (t : ℂ) : t ^ 2 - 34 * t + 1 =
    (t - (((Real.sqrt 2 - 1) ^ 4 : ℝ) : ℂ)) * (t - (((Real.sqrt 2 + 1) ^ 4 : ℝ) : ℂ)) := by
  rw [tMod_tauZero_eq_sub, tMod_tauOne_eq_add]
  calc t ^ 2 - 34 * t + 1 = t ^ 2 - 34 * t + (289 - 144 * (Real.sqrt 2 : ℂ) ^ 2) := by
        rw [sq_sqrt_coe (by norm_num)]; norm_num
    _ = _ := by ring

/-- The Fricke fixed point `τ₀ = i / √6` on the boundary of `regionI`. -/
def tauZero : ℍ := UpperHalfPlane.ofComplex (Complex.I / Real.sqrt 6)

/-- Definitional equality for `tauZero`. -/
theorem tauZero_def : tauZero = UpperHalfPlane.ofComplex (Complex.I / Real.sqrt 6) := by
  rw [tauZero]

/-- Complex coordinate of `tauZero`. -/
@[simp] theorem coe_tauZero : (tauZero : ℂ) = Complex.I / Real.sqrt 6 :=
  coe_ofComplex_eq (by simp [Real.sqrt_pos])

/-- `fricke6 tauZero = tauZero`. -/
theorem fricke6_tauZero : fricke6 tauZero = tauZero := by
  ext; rw [coe_fricke6, coe_tauZero]
  field_simp [Complex.ofReal_ne_zero.mpr (by positivity : Real.sqrt 6 ≠ 0), Complex.I_ne_zero]
  rw [Complex.I_sq, sq_sqrt_coe (by norm_num)]; norm_num

/-- `reflUHP tauZero = tauZero`. -/
theorem reflUHP_tauZero : reflUHP tauZero = tauZero := by
  ext; rw [coe_reflUHP, coe_tauZero, map_div₀, Complex.conj_I, Complex.conj_ofReal]; ring

/-- `tauZero ∈ closure regionI`. -/
theorem tauZero_mem_closure_regionI : tauZero ∈ closure regionI :=
  mem_closure_regionI_of_arc_coords (by rw [coe_tauZero]; simp)
    (by rw [coe_tauZero]; simp; norm_num)
    (by rw [coe_tauZero, Complex.normSq_div, Complex.normSq_I, Complex.normSq_ofReal, ← sq,
      Real.sq_sqrt (by norm_num)])

/-- Exact value `t(i / √6) = (√2 - 1)^4`. -/
theorem tMod_tauZero : tMod tauZero = (((Real.sqrt 2 - 1) ^ 4 : ℝ) : ℂ) := by
  have hy_eq : yMod tauZero = (yMod tauZero - 1 / 9) / (yMod tauZero - 1) := by
    have h := yMod_fricke6 tauZero; rwa [fricke6_tauZero] at h
  have hquadY : 9 * yMod tauZero ^ 2 - 18 * yMod tauZero + 1 = 0 := by
    linear_combination 9 * (eq_div_iff (sub_ne_zero.mpr (yMod_ne_one tauZero))).mp hy_eq
  have hid := tMod_quad_eq_yMod_sq tauZero
  rw [hquadY, zero_pow (by decide), mul_eq_zero] at hid
  have hfac := hid.resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr (yMod_ne_one tauZero).symm))
  rw [t_quad_factor, mul_eq_zero] at hfac
  have hq : Function.Periodic.qParam 1 tauZero =
      ((Real.exp (-2 * Real.pi / Real.sqrt 6) : ℝ) : ℂ) := by
    change Complex.exp (2 * ↑Real.pi * Complex.I * (tauZero : ℂ) / 1) = _
    rw [coe_tauZero, div_one, Complex.ofReal_exp]; congr 1
    calc 2 * ↑Real.pi * Complex.I * (Complex.I / ↑(Real.sqrt 6))
        = 2 * ↑Real.pi * Complex.I ^ 2 / ↑(Real.sqrt 6) := by ring
      _ = _ := by rw [Complex.I_sq]; push_cast; ring
  have ht_Ioo := tProdQ_ofReal_mem_Ioo (q := Real.exp (-2 * Real.pi / Real.sqrt 6))
    (Real.exp_pos _) <| Real.exp_lt_one_iff.mpr
      (div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) (Real.sqrt_pos.mpr (by norm_num)))
  rw [← hq, ← tMod_eq_tProdQ tauZero] at ht_Ioo
  have hne : tMod tauZero ≠ (((Real.sqrt 2 + 1) ^ 4 : ℝ) : ℂ) := fun h ↦ by
    have hre := congrArg Complex.re h; rw [tMod_tauOne_eq_add] at hre
    simp only [Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero] at hre; linarith [ht_Ioo.2.2, Real.sqrt_nonneg 2]
  exact sub_eq_zero.mp (hfac.resolve_right (sub_ne_zero.mpr hne))

/-- The boundary corner point `τ₁ = 2/5 + i / (5√6)` of `regionI`. -/
def tauOne : ℍ := UpperHalfPlane.ofComplex (2 / 5 + Complex.I / (5 * Real.sqrt 6))

/-- Definitional equality for `tauOne`. -/
theorem tauOne_def : tauOne = UpperHalfPlane.ofComplex (2 / 5 + Complex.I / (5 * Real.sqrt 6)) := by
  rw [tauOne]

/-- Complex coordinate of `tauOne`. -/
@[simp] theorem coe_tauOne : (tauOne : ℂ) = 2 / 5 + Complex.I / (5 * Real.sqrt 6) := by
  refine coe_ofComplex_eq ?_
  rw [show (5 * (Real.sqrt 6 : ℂ)) = ((5 * Real.sqrt 6 : ℝ) : ℂ) by push_cast; ring]
  simp only [Complex.add_im, Complex.div_ofNat_im, Complex.im_ofNat, zero_div,
    Complex.div_ofReal_im, Complex.I_im, zero_add]; positivity

/-- Real and imaginary parts of `tauOne`. -/
theorem tauOne_coords : (tauOne : ℂ).re = 2 / 5 ∧ (tauOne : ℂ).im = (5 * Real.sqrt 6)⁻¹ := by
  have h56 : (5 * (Real.sqrt 6 : ℂ)) = ((5 * Real.sqrt 6 : ℝ) : ℂ) := by push_cast; ring
  rw [coe_tauOne, Complex.add_re, Complex.add_im, h56, Complex.div_ofReal_re, Complex.div_ofReal_im]
  simp [one_div]

/-- `w2Smul tauZero = tauOne`. -/
theorem w2Smul_tauZero : w2Smul tauZero = tauOne := by
  ext; rw [coe_w2Smul, coe_tauZero, coe_tauOne]
  have hden : 6 * (Complex.I / ↑(Real.sqrt 6)) - 2 ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      add_zero, Complex.div_ofReal_im, Complex.I_im, sub_zero, Complex.zero_im] at him
    linarith [show 0 < 6 * (1 / Real.sqrt 6) by positivity]
  rw [div_eq_iff hden]; field_simp [Complex.ofReal_ne_zero.mpr (by positivity : Real.sqrt 6 ≠ 0)]
  ring_nf; rw [Complex.I_sq, sq_sqrt_coe (by norm_num)]; push_cast; ring

/-- Squared norm of `tauOne` equals `1 / 6`. -/
theorem normSq_tauOne : Complex.normSq (tauOne : ℂ) = 1 / 6 := by
  rw [Complex.normSq_apply, ← sq, ← sq, tauOne_coords.1, tauOne_coords.2, inv_pow, mul_pow,
    Real.sq_sqrt (by norm_num)]; norm_num

/-- `fricke6 (matB⁻¹ • tauOne) = tauOne`. -/
theorem fricke6_matB_inv_tauOne : fricke6 (matB⁻¹ • tauOne) = tauOne := by
  have hns : Complex.normSq ((tauOne : ℂ) - 5 / 12) = 1 / 144 := by
    rw [normSq_sub_five_twelfths, tauOne_coords.1, tauOne_coords.2, inv_pow, mul_pow,
      Real.sq_sqrt (by norm_num)]; norm_num
  rw [matB_inv_smul_reflUHP_of_normSq hns]; ext; rw [coe_fricke6, coe_reflUHP]
  have hmul : (tauOne : ℂ) * starRingEnd ℂ (tauOne : ℂ) = 1 / 6 := by
    rw [Complex.mul_conj, normSq_tauOne]; norm_num
  have hconj_ne : starRingEnd ℂ (tauOne : ℂ) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hmul; norm_num at hmul
  field_simp [hconj_ne]; linear_combination -6 * hmul

/-- `tauOne ∈ closure regionI`. -/
theorem tauOne_mem_closure_regionI : tauOne ∈ closure regionI :=
  mem_closure_regionI_of_arc_coords (by linarith [tauOne_coords.1])
    (by linarith [tauOne_coords.1]) normSq_tauOne

/-- Exact value `t(2/5 + i/(5√6)) = (√2 + 1)^4`. -/
theorem tMod_tauOne : tMod tauOne = (((Real.sqrt 2 + 1) ^ 4 : ℝ) : ℂ) := by
  rw [← w2Smul_tauZero, tMod_w2Smul, tMod_tauZero, tMod_tauZero_eq_sub, tMod_tauOne_eq_add]
  refine inv_eq_of_mul_eq_one_right ?_
  rw [show (17 - 12 * (Real.sqrt 2 : ℂ)) * (17 + 12 * (Real.sqrt 2 : ℂ)) =
    289 - 144 * (Real.sqrt 2 : ℂ) ^ 2 by ring, sq_sqrt_coe (by norm_num)]; norm_num

/-! ### 3. Boundary Asymptotics at `1/2` and `i∞` -/

/-- As `τ ∈ closure regionI` approaches `1/2`, `t(τ) → ∞` in `OnePoint ℂ`. -/
theorem tMod_tendsto_infty_at_half : Tendsto (fun τ : ℍ ↦ (tMod τ : OnePoint ℂ))
    (comap UpperHalfPlane.coe (𝓝[UpperHalfPlane.coe '' closure regionI] (1 / 2 : ℂ)))
    (𝓝 ∞) := by
  obtain ⟨D, hDC, hDσ⟩ := cuspDatum_of_SL cuspHalfSL
  have hsum : ∑ d ∈ (6 : ℕ).divisors, tExp d = 0 := by
    rw [show (6 : ℕ).divisors = {1, 2, 3, 6} by decide]
    simp [tExp_one, tExp_two, tExp_three, tExp_six]
  have hcusp : tMero (ofCusp cuspHalf) = (∞ : OnePoint ℂ) := by
    rw [cuspHalf_def]
    exact (etaQuotient_cusp_eq_infty_of_neg hsum
      (fun z ↦ by rw [tMero_ofQuotient_mk, tMod_def]) cuspHalfSL
      (by norm_num [ligozatCuspOrder_tExp_two])).1
  have hlim_mero : Tendsto (fun τ : ℍ ↦ (tMod τ : OnePoint ℂ))
      (comap (fun τ : ℍ ↦ (D.scaling • τ).im) atTop) (𝓝 ∞) := by
    rw [show (fun τ : ℍ ↦ (tMod τ : OnePoint ℂ)) =
        fun τ ↦ tMero (.ofQuotient (Quotient.mk _ τ)) from funext fun τ ↦
      (tMero_ofQuotient_mk τ).symm, ← hcusp, cuspHalf_def, ← hDC]
    exact tMero.continuous.continuousAt.tendsto.comp
      (tendsto_ofQuotient_quotientMk_nhds_ofCusp D)
  have hsmul (τ : ℍ) : (D.scaling • τ).im = (τ : ℂ).im / (4 * ‖(τ : ℂ) - 1 / 2‖ ^ 2) := by
    rw [hDσ, UpperHalfPlane.sl2zToPSL2R_smul, im_smul_SL]
    have hHinv : ((cuspHalfSL⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -2, 1] := by
      rw [coe_inv, adjugate_fin_two, coe_cuspHalfSL]; decide
    simp only [hHinv, of_apply, cons_val', cons_val_one, cons_val_zero, empty_val',
      cons_val_fin_one, Int.cast_neg, Int.cast_ofNat, Int.cast_one]
    rw [show (-2 : ℂ) * (τ : ℂ) + 1 = -2 * ((τ : ℂ) - 1 / 2) by ring,
      Complex.normSq_mul, Complex.normSq_neg, ← Complex.normSq_eq_norm_sq]; norm_num
  have hcoe_tend : Tendsto (fun τ : ℍ ↦ ‖(τ : ℂ) - 1 / 2‖)
      (comap UpperHalfPlane.coe (𝓝[UpperHalfPlane.coe '' closure regionI] (1 / 2 : ℂ)))
      (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(by simpa using ((by fun_prop : Continuous fun z : ℂ ↦
        ‖z - 1 / 2‖).tendsto (1 / 2 : ℂ)).mono_left nhdsWithin_le_nhds :
      Tendsto (fun z : ℂ ↦ ‖z - 1 / 2‖)
        (𝓝[UpperHalfPlane.coe '' closure regionI] (1 / 2 : ℂ)) (𝓝 0)).comp tendsto_comap,
      Eventually.of_forall fun τ ↦ by
        rw [Set.mem_Ioi, norm_pos_iff, sub_ne_zero]; simpa using UpperHalfPlane.ne_ofReal τ (1 / 2)⟩
  have hinv_tend : Tendsto (fun r : ℝ ↦ 1 / (4 * Real.sqrt 2 * r)) (𝓝[>] 0) atTop :=
    (tendsto_inv_nhdsGT_zero.const_mul_atTop
      (by positivity : (0 : ℝ) < 1 / (4 * Real.sqrt 2))).congr fun r ↦ by ring
  have hge : ∀ᶠ τ : ℍ in comap UpperHalfPlane.coe
      (𝓝[UpperHalfPlane.coe '' closure regionI] (1 / 2 : ℂ)),
      1 / (4 * Real.sqrt 2 * ‖(τ : ℂ) - 1 / 2‖) ≤ (D.scaling • τ).im := by
    filter_upwards [preimage_mem_comap (mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds (1 / 2 : ℂ) (by norm_num : (0 : ℝ) < 1 / 24))),
      preimage_mem_comap self_mem_nhdsWithin] with τ hlt ⟨τ', hτ'cl, hτ'eq⟩
    rw [UpperHalfPlane.coe_injective hτ'eq] at hτ'cl
    rw [Set.mem_preimage, Metric.mem_ball, Complex.dist_eq] at hlt
    have hb := mem_closure_regionI_bounds hτ'cl
    let x : ℝ := (τ : ℂ).re; let y : ℝ := (τ : ℂ).im; set r := ‖(τ : ℂ) - 1 / 2‖
    have hnsb : 1 / 144 ≤ (x - 5 / 12) ^ 2 + y ^ 2 := by
      have h := hb.2.2.2; rwa [normSq_sub_five_twelfths] at h
    have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr (by
      simpa using UpperHalfPlane.ne_ofReal τ (1 / 2)))
    let u : ℝ := 1 / 2 - x
    have hu0 : 0 ≤ u := by change 0 ≤ 1 / 2 - (τ : ℂ).re; linarith [hb.2.1]
    have hy_pos : 0 < y := τ.im_pos
    have hr_sq : r ^ 2 = u ^ 2 + y ^ 2 := by
      rw [show r ^ 2 = Complex.normSq ((τ : ℂ) - 1 / 2) from (Complex.normSq_eq_norm_sq _).symm,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.normSq_apply]
      dsimp only [x, y, u]; simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, sub_zero, ← sq]; ring
    have him_sq : r ^ 2 ≤ 2 * y ^ 2 := by
      have hid : (x - 5 / 12) ^ 2 + y ^ 2 - 1 / 144 = (u ^ 2 + y ^ 2) - u / 6 := by simp [u]; ring
      have : u / 6 ≤ r ^ 2 := by linarith
      have : u ≤ r / 4 := by nlinarith [hr_pos, hlt]
      nlinarith [hu0]
    have hmul : r ≤ Real.sqrt 2 * y := by
      have hs2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have hdiff : 0 ≤ (Real.sqrt 2 * y - r) * (Real.sqrt 2 * y + r) := by nlinarith
      have hsum : 0 < Real.sqrt 2 * y + r := by positivity
      nlinarith
    rw [hsmul, div_le_div_iff₀ (by positivity) (by positivity)]
    change 1 * (4 * r ^ 2) ≤ y * (4 * Real.sqrt 2 * r); nlinarith [sq_nonneg r]
  exact hlim_mero.comp
    (tendsto_comap_iff.mpr (tendsto_atTop_mono' _ hge (hinv_tend.comp hcoe_tend)))

/-- Vertical ray `y ↦ x₀ + i * y` tends to `atImInfty` as `y → ∞`. -/
theorem ray_tendsto_atImInfty (x₀ : ℝ) :
    Tendsto (fun y : ℝ ↦ UpperHalfPlane.ofComplex (x₀ + Complex.I * y)) atTop atImInfty := by
  rw [UpperHalfPlane.atImInfty, tendsto_comap_iff]
  refine tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr ⟨max 1 B, fun y hy ↦ ?_⟩
  have hy0 : 0 < ((x₀ : ℂ) + Complex.I * (y : ℂ)).im := by simp; linarith [le_max_left 1 B]
  dsimp only [Function.comp_apply]
  rw [← UpperHalfPlane.coe_im, coe_ofComplex_eq hy0]; simp [le_trans (le_max_right 1 B) hy]

/-- Along `1/4 + i * y` (`y → ∞`), `tMod → 0` and `(tMod ...).im > 0` eventually. -/
theorem tMod_tendsto_zero_atImInfty_regionI :
    Tendsto (fun y : ℝ ↦ tMod (UpperHalfPlane.ofComplex (1 / 4 + Complex.I * y))) atTop (𝓝 0) ∧
      ∀ᶠ y : ℝ in atTop, 0 < (tMod (UpperHalfPlane.ofComplex (1 / 4 + Complex.I * y))).im := by
  have him : Tendsto (fun y : ℝ ↦ UpperHalfPlane.ofComplex (1 / 4 + Complex.I * y))
      atTop atImInfty := (ray_tendsto_atImInfty (1 / 4)).congr fun y ↦ by norm_num
  refine ⟨tMod_tendsto_atImInfty_zero.comp him, ?_⟩
  have hslope : Tendsto (fun q : ℂ ↦ tProdQ q / q) (𝓝[≠] 0) (𝓝 1) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp (by
      simpa [FormalMultilinearSeries.ofScalars_apply_eq] using
        hasFPowerSeriesOnBall_tProdQ.hasFPowerSeriesAt.hasDerivAt)).congr'
      (Eventually.of_forall fun q ↦ by simp [div_eq_inv_mul])
  have hre : Tendsto (fun y : ℝ ↦ (tMod (UpperHalfPlane.ofComplex (1 / 4 + Complex.I * y)) /
      Function.Periodic.qParam 1 (UpperHalfPlane.ofComplex (1 / 4 + Complex.I * y))).re)
      atTop (𝓝 1) :=
    (Complex.continuous_re.continuousAt.tendsto.comp (hslope.comp (tendsto_nhdsWithin_iff.mpr
      ⟨((TauCeti.UpperHalfPlane.tendsto_qParam_atImInfty one_pos).mono_right
        nhdsWithin_le_nhds).comp him,
      Eventually.of_forall fun _ ↦ Function.Periodic.qParam_ne_zero _⟩))).congr fun y ↦ by
      rw [tMod_eq_tProdQ]; rfl
  filter_upwards [hre.eventually (lt_mem_nhds zero_lt_one), eventually_gt_atTop (0 : ℝ)] with
      y hy_re hy_pos
  have hq_eq : Function.Periodic.qParam 1 (UpperHalfPlane.ofComplex (1 / 4 + Complex.I * y)) =
      Complex.I * Real.exp (-2 * Real.pi * y) := by
    change Complex.exp (2 * ↑Real.pi * Complex.I *
      ((UpperHalfPlane.ofComplex (1 / 4 + Complex.I * y) : ℍ) : ℂ) / 1) = _
    rw [coe_ofComplex_eq (by simpa using hy_pos), div_one,
      show 2 * ↑Real.pi * Complex.I * (1 / 4 + Complex.I * (y : ℂ)) =
        ↑Real.pi / 2 * Complex.I + (-2 * Real.pi * y : ℝ) by
        calc _ = ↑Real.pi / 2 * Complex.I + 2 * ↑Real.pi * (y : ℂ) * Complex.I ^ 2 := by ring
          _ = _ := by rw [Complex.I_sq]; push_cast; ring,
      Complex.exp_add, Complex.exp_pi_div_two_mul_I, Complex.ofReal_exp]
  rw [hq_eq] at hy_re
  let w := tMod (UpperHalfPlane.ofComplex (1 / 4 + Complex.I * y))
  let r := Real.exp (-2 * Real.pi * y); have hr_pos : 0 < r := Real.exp_pos _
  have hrew : (w / (Complex.I * (r : ℂ))).re = w.im / r := by
    rw [show w / (Complex.I * (r : ℂ)) = (-Complex.I * w) / (r : ℂ) by
      field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hr_pos.ne']
      rw [Complex.I_sq]; ring, Complex.div_ofReal_re]; simp
  rwa [hrew, lt_div_iff₀ hr_pos, zero_mul] at hy_re

end Papers.arxiv_2607_17123
