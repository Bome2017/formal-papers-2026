module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Fradelizi, Auttawich Manui, Cheikh
   Saliou Ndiaye, Artem Zvavitch, "Volume and Projection Inequalities II: Determinants and
   $L_p$-Sums", arXiv:2608.24081, https://arxiv.org/abs/2608.24081. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24081.PlanarLegendre

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Planar Chord Approximation and Horizontal Segment $L_p$-Sums

This module completes Section 2.2 of *Volume and Projection Inequalities II: Determinants and
$L_p$-Sums* (`arXiv:2608.24081`), extending vertical chord-length ratio monotonicity from planar
$L_p$-zonotopes to general planar $L_p$-zonoids and proving monotonicity of the area-to-projection
ratio under $L_p$-addition of a horizontal segment under standard Lean axioms:

1. **Degenerate projection vanishing**: a planar convex body with zero projection length orthogonal
   to a nonzero vector has zero 2D Lebesgue area.
2. **Hausdorff continuity of `chordLen`**: uniform coercivity of $H(s) = h_K(s, 1)$ confines
   Fenchel conjugate maximizers to a compact interval on $(-1, 1)$, extending
   `antitoneOn_chordLen_div_lpZonotope` to arbitrary planar $L_p$-zonoids.
3. **Lutwak–Yang–Zhang horizontal union**: for $1 < p < \infty$ with Hölder conjugate $q$,
   $A \oplus_p [-v, v] = \bigcup_{|s| \le 1} ((1 - |s|^q)^{1/q} A + s v)$.
4. **Pointwise chord comparison and horizontal segment inequality**: for $1 < p \le 2$, a planar
   $L_p$-zonoid $A$, and $\delta \ge 0$, $A_\delta = A \oplus_p [-\delta e_1, \delta e_1]$ and
   $r_\delta = (1 + \delta^p)^{1/p}$ satisfy $L_\delta(r_\delta x) \ge L(x)$ on $(-1, 1)$ when
   $P_{\mathbb{R} e_1} A = [-e_1, e_1]$, yielding
   $|A_\delta| / |P_{\mathbb{R} e_1} A_\delta| \ge |A| / |P_{\mathbb{R} e_1} A|$ in general.

## Main declarations

- `Papers.arxiv_2608_24081.volume_real_eq_zero_of_projArea_eq_zero`,
  `Papers.arxiv_2608_24081.volume_real_eq_zero_of_projArea_e1_eq_zero`
- `Papers.arxiv_2608_24081.abs_chordLen_sub_le`,
  `Papers.arxiv_2608_24081.tendsto_chordLen_of_tendsto`
- `Papers.arxiv_2608_24081.antitoneOn_chordLen_div`,
  `Papers.arxiv_2608_24081.antitoneOn_chordLen_div_of_projArea`
- `Papers.arxiv_2608_24081.coe_lpMinkowskiSum_symmSegment`,
  `Papers.arxiv_2608_24081.coe_lpMinkowskiSum_symmSegment_horizontal`
- `Papers.arxiv_2608_24081.chordLen_le_chordLen_lpMinkowskiSum_symmSegment`
- `Papers.arxiv_2608_24081.horizontal_segment_planar_section_normalized`,
  `Papers.arxiv_2608_24081.horizontal_segment_planar_section`

## Source correspondence

- Section 2.2:
  `antitoneOn_chordLen_div`, `antitoneOn_chordLen_div_of_projArea`.
- Section 2.2:
  `coe_lpMinkowskiSum_symmSegment`, `coe_lpMinkowskiSum_symmSegment_horizontal`.
- Section 2.2:
  `chordLen_le_chordLen_lpMinkowskiSum_symmSegment`.
- Section 2.2:
  `innerSupportFun_e0_lpMinkowskiSum_symmSegment`, `projArea_e1_lpMinkowskiSum_symmSegment`,
  `horizontal_segment_planar_section_normalized`, `horizontal_segment_planar_section`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped BigOperators ENNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2608_24081

/-! ### Degenerate projection area in the plane -/

/-- If a planar convex body `K` has zero projection length orthogonal to a nonzero vector `u`,
then `K` is contained in a line and has zero 2D Lebesgue area. -/
theorem volume_real_eq_zero_of_projArea_eq_zero
    (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) (hproj : K.projArea u = 0) :
    volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set u₀ : EuclideanSpace ℝ (Fin 2) := ‖u‖⁻¹ • u
  set w₀ : EuclideanSpace ℝ (Fin 2) := ‖u‖⁻¹ • vec2 (-u 1) (u 0)
  have hu_sq : (u 0) ^ 2 + (u 1) ^ 2 = ‖u‖ ^ 2 := by
    have h := real_inner_self_eq_norm_sq u
    conv_lhs at h => rw [eq_vec2 u]
    rw [inner_vec2_vec2] at h; linarith
  have hw₀_norm : ‖w₀‖ = 1 := by
    have hw_norm : ‖vec2 (-u 1) (u 0)‖ = ‖u‖ := by
      have h := real_inner_self_eq_norm_sq (vec2 (-u 1) (u 0))
      rw [inner_vec2_vec2] at h
      exact (sq_eq_sq₀ (norm_nonneg _) hu_pos.le).mp (by linarith)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), hw_norm,
      inv_mul_cancel₀ hu_pos.ne']
  have hwu_orth : ⟪w₀, u⟫ = 0 := by
    simp only [w₀, real_inner_smul_left]; rw [real_inner_comm, inner_vec2]; ring
  have hw₀_mem : ∀ t : ℝ, t • w₀ ∈ (ℝ ∙ u)ᗮ := fun t ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_smul_right,
      real_inner_comm, hwu_orth, mul_zero]
  have hdecomp : ∀ x : EuclideanSpace ℝ (Fin 2), x = ⟪x, u₀⟫ • u₀ + ⟪x, w₀⟫ • w₀ := fun x ↦ by
    have hu_in : ⟪x, u₀⟫ = ‖u‖⁻¹ * (x 0 * u 0 + x 1 * u 1) := by
      rw [real_inner_smul_right]; conv_lhs => arg 2; rw [eq_vec2 u]
      rw [inner_vec2]
    have hw_in : ⟪x, w₀⟫ = ‖u‖⁻¹ * (x 0 * (-u 1) + x 1 * u 0) := by
      rw [real_inner_smul_right, inner_vec2]
    ext i; fin_cases i
    · change x 0 = (⟪x, u₀⟫ • u₀ + ⟪x, w₀⟫ • w₀) 0
      rw [hu_in, hw_in]; dsimp only [u₀, w₀]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero]
      field_simp [hu_pos.ne']; linear_combination -(x 0) * hu_sq
    · change x 1 = (⟪x, u₀⟫ • u₀ + ⟪x, w₀⟫ • w₀) 1
      rw [hu_in, hw_in]; dsimp only [u₀, w₀]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_one]
      field_simp [hu_pos.ne']; linear_combination -(x 1) * hu_sq
  let ψ : ℝ ≃ₗᵢ[ℝ] (ℝ ∙ u)ᗮ :=
    { toFun := fun t ↦ ⟨t • w₀, hw₀_mem t⟩
      map_add' := fun t₁ t₂ ↦ Subtype.ext (add_smul t₁ t₂ w₀)
      map_smul' := fun c t ↦ Subtype.ext (by simp [smul_smul])
      invFun := fun y ↦ ⟪(y : EuclideanSpace ℝ (Fin 2)), w₀⟫
      left_inv := fun t ↦ by simp [real_inner_smul_left, hw₀_norm]
      right_inv := fun y ↦ by
        apply Subtype.ext
        have hyu : ⟪(y : EuclideanSpace ℝ (Fin 2)), u₀⟫ = 0 := by
          have hy := Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2
          simp only [u₀, real_inner_smul_right]; rw [real_inner_comm, hy, mul_zero]
        conv_rhs => rw [hdecomp (y : EuclideanSpace ℝ (Fin 2)), hyu, zero_smul, zero_add]
      norm_map' := fun t ↦ by
        change ‖t • w₀‖ = ‖t‖; rw [norm_smul, hw₀_norm, mul_one, Real.norm_eq_abs] }
  have hstar : ∀ x : EuclideanSpace ℝ (Fin 2),
      (ℝ ∙ u)ᗮ.starProjection x = ⟪x, w₀⟫ • w₀ := fun x ↦ by
    conv_lhs => rw [hdecomp x]
    rw [map_add, map_smul, map_smul, map_smul,
      Submodule.starProjection_orthogonalComplement_singleton_eq_zero,
      Submodule.starProjection_eq_self_iff.mpr (by simpa using hw₀_mem 1),
      smul_zero, smul_zero, zero_add]
  set I : Set ℝ := (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, w₀⟫) '' (K : Set _)
  have hpre : ψ ⁻¹' (Subtype.val ⁻¹' ((ℝ ∙ u)ᗮ.starProjection '' (K : Set _)) :
      Set (ℝ ∙ u)ᗮ) = I := by
    ext t; simp only [I, Set.mem_preimage, Set.mem_image]
    refine ⟨fun ⟨x, hx, hxt⟩ ↦ ⟨x, hx, ?_⟩,
      fun ⟨x, hx, hxt⟩ ↦ ⟨x, hx, by simp [ψ, hstar x, hxt]⟩⟩
    have hval : ⟪x, w₀⟫ • w₀ = t • w₀ := by simpa [ψ, hstar x] using hxt
    simpa [real_inner_smul_left, hw₀_norm] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ ⟪v, w₀⟫) hval
  have hvol_I : volume.real I = 0 := by
    rw [ConvexBody.projArea_def, measureReal_def,
      ← ψ.measurePreserving.measure_preimage_equiv (f := ψ.toMeasurableEquiv),
      show ⇑ψ.toMeasurableEquiv = ⇑ψ from rfl, hpre, ← measureReal_def] at hproj
    exact (mul_eq_zero.mp hproj).resolve_left hu_pos.ne'
  have hI_cpt : IsCompact I := K.isCompact.image (continuous_id.inner continuous_const)
  have hI_conv : Convex ℝ I := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ a b ha hb hab
    exact ⟨a • x₁ + b • x₂, K.convex hx₁ hx₂ ha hb hab,
      by simp [inner_add_left, real_inner_smul_left]⟩
  obtain ⟨x₀, hx₀⟩ := K.nonempty
  have hconst : ∀ x ∈ K, ⟪x, w₀⟫ = ⟪x₀, w₀⟫ := fun x hx ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle := measureReal_mono (μ := volume)
        (hI_conv.ordConnected.out ⟨x, hx, rfl⟩ ⟨x₀, hx₀, rfl⟩) hI_cpt.measure_lt_top.ne
      rw [hvol_I, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at hle
      linarith
    · have hle := measureReal_mono (μ := volume)
        (hI_conv.ordConnected.out ⟨x₀, hx₀, rfl⟩ ⟨x, hx, rfl⟩) hI_cpt.measure_lt_top.ne
      rw [hvol_I, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at hle
      linarith
  have hK_sub : (K : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      x₀ +ᵥ ((ℝ ∙ u₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) := fun x hx ↦ by
    refine ⟨x - x₀, Submodule.mem_span_singleton.mpr ⟨⟪x - x₀, u₀⟫, ?_⟩, add_sub_cancel x₀ x⟩
    have hw_zero : ⟪x - x₀, w₀⟫ = 0 := by rw [inner_sub_left, hconst x hx, sub_self]
    conv_rhs => rw [hdecomp (x - x₀), hw_zero, zero_smul, add_zero]
  have hspan_ne_top : (ℝ ∙ u₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) ≠ ⊤ := fun htop ↦ by
    rcases Submodule.mem_span_singleton.mp (htop ▸ Submodule.mem_top : w₀ ∈ ℝ ∙ u₀) with ⟨c, hc⟩
    have h1 : ⟪w₀, w₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw₀_norm, one_pow]
    have h0 : ⟪c • u₀, w₀⟫ = 0 := by
      simp only [u₀, real_inner_smul_left]; rw [real_inner_comm, hwu_orth, mul_zero, mul_zero]
    rw [hc] at h0; linarith
  have hvol_zero : volume (K : Set (EuclideanSpace ℝ (Fin 2))) = 0 :=
    measure_mono_null hK_sub
      (by rw [measure_vadd]; exact Measure.addHaar_submodule volume _ hspan_ne_top)
  rw [measureReal_def, hvol_zero, ENNReal.toReal_zero]

/-- If a planar convex body `K` has `K.projArea e₁ = 0`, then its 2D Lebesgue area is zero. -/
theorem volume_real_eq_zero_of_projArea_e1_eq_zero
    (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) (hproj : K.projArea e₁ = 0) :
    volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) = 0 :=
  volume_real_eq_zero_of_projArea_eq_zero K (fun h ↦ by simpa [h] using norm_e₁) hproj

/-! ### Hausdorff continuity of `chordLen` and $L_p$-zonoid chord monotonicity -/

private lemma neg_mem_of_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ConvexBody E} (hsymm : -K = K) {v : E} (hv : v ∈ K) : -v ∈ K := by
  have : -v ∈ -K := by simpa using hv
  rwa [hsymm] at this

private lemma zero_mem_of_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ConvexBody E} (hsymm : -K = K) : (0 : E) ∈ K := by
  obtain ⟨v, hv⟩ := K.nonempty
  have hcomb := K.convex hv (neg_mem_of_symm hsymm hv) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rwa [smul_neg, ← sub_eq_add_neg, sub_self] at hcomb

private lemma supportSectionFun_coercive (C : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hsymm : -C = C) (he₀ : C.innerSupportFun e₀ = 1) (s : ℝ) :
    |s| - C.innerSupportFun e₁ ≤ supportSectionFun C s := by
  obtain ⟨w, hw, hw0⟩ := C.exists_mem_inner_eq_innerSupportFun e₀
  have hw0' : w 0 = 1 := by simpa [he₀] using hw0
  have hnw : -w ∈ C := neg_mem_of_symm hsymm hw
  have hw1 : w 1 ≤ C.innerSupportFun e₁ := by simpa using C.inner_le_innerSupportFun e₁ hw
  have hnw1 : -w 1 ≤ C.innerSupportFun e₁ := by simpa using C.inner_le_innerSupportFun e₁ hnw
  rw [supportSectionFun_apply]
  rcases le_or_gt 0 s with hs | hs
  · have hle := C.inner_le_innerSupportFun (vec2 s 1) hw
    simp only [inner_vec2, hw0', one_mul, mul_one] at hle; rw [abs_of_nonneg hs]; linarith
  · have hle := C.inner_le_innerSupportFun (vec2 s 1) hnw
    simp only [inner_vec2, PiLp.neg_apply, hw0', mul_one] at hle; rw [abs_of_neg hs]; linarith

private lemma fenchelConjugate_toReal_eq_sSup_Icc
    (C : ConvexBody (EuclideanSpace ℝ (Fin 2))) (hsymm : -C = C)
    (he₀ : C.innerSupportFun e₀ = 1) {z R : ℝ} (hz : z ∈ Set.Ioo (-1 : ℝ) 1) (hR : 0 ≤ R)
    (hbnd : 2 * C.innerSupportFun e₁ ≤ (1 - |z|) * R) :
    (TauCeti.fenchelConjugate (innerₗ ℝ)
      (fun s ↦ (supportSectionFun C s : EReal)) z).toReal =
      sSup ((fun s : ℝ ↦ s * z - supportSectionFun C s) '' Set.Icc (-R) R) := by
  let fstar : ℝ → EReal :=
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun s ↦ (supportSectionFun C s : EReal))
  have hbot : fstar z ≠ ⊥ := fenchelConjugate_supportSectionFun_ne_bot C z
  have htop : fstar z ≠ ⊤ :=
    fenchelConjugate_supportSectionFun_ne_top C hsymm he₀ (Set.Ioo_subset_Icc_self hz)
  have h1z_pos : 0 < 1 - |z| := sub_pos.mpr (abs_lt.mpr hz)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨neg_nonpos.mpr hR, hR⟩
  have hIcc_ne : (Set.Icc (-R) R).Nonempty := ⟨0, h0_mem⟩
  have hle_fstar : ∀ s : ℝ, s * z - supportSectionFun C s ≤ (fstar z).toReal := fun s ↦ by
    have hsub : ((⟪s, z⟫ : ℝ) : EReal) - (supportSectionFun C s : EReal) ≤ fstar z :=
      TauCeti.sub_le_fenchelConjugate (B := innerₗ ℝ)
        (fun t ↦ (supportSectionFun C t : EReal)) s z
    rw [← EReal.coe_toReal htop hbot, ← EReal.coe_sub] at hsub
    have hreal : ⟪s, z⟫ - supportSectionFun C s ≤ (fstar z).toReal := EReal.coe_le_coe_iff.mp hsub
    have hmul : ⟪s, z⟫ = s * z := by simp [mul_comm]
    linarith
  have hbdd : BddAbove ((fun s : ℝ ↦ s * z - supportSectionFun C s) '' Set.Icc (-R) R) :=
    ⟨(fstar z).toReal, by rintro _ ⟨s, _, rfl⟩; exact hle_fstar s⟩
  set M : ℝ := sSup ((fun s : ℝ ↦ s * z - supportSectionFun C s) '' Set.Icc (-R) R)
  refine le_antisymm ?_ (csSup_le (hIcc_ne.image _) (by rintro _ ⟨s, _, rfl⟩; exact hle_fstar s))
  have hle_M : fstar z ≤ (M : EReal) := by
    refine TauCeti.fenchelConjugate_le (innerₗ ℝ) fun s ↦ ?_
    have hmul : (innerₗ ℝ s z : ℝ) = s * z := by simp [mul_comm]
    rw [← EReal.coe_sub]; refine EReal.coe_le_coe_iff.mpr ?_; rw [hmul]
    by_cases hs : s ∈ Set.Icc (-R) R
    · exact le_csSup hbdd ⟨s, hs, rfl⟩
    · have hs_gt : R < |s| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
        rcases hs with hs | hs
        · exact lt_abs.mpr (Or.inr (by linarith))
        · exact lt_abs.mpr (Or.inl hs)
      have hmul_R : (1 - |z|) * R < (1 - |z|) * |s| := mul_lt_mul_of_pos_left hs_gt h1z_pos
      have hsz : s * z ≤ |s| * |z| := (le_abs_self _).trans_eq (abs_mul s z)
      have hcoer := supportSectionFun_coercive C hsymm he₀ s
      have hs0 : supportSectionFun C 0 = C.innerSupportFun e₁ := by
        rw [supportSectionFun_apply, show vec2 0 1 = e₁ by ext i; fin_cases i <;> simp]
      have hle0 : s * z - supportSectionFun C s ≤ 0 * z - supportSectionFun C 0 := by
        rw [zero_mul, zero_sub, hs0]; linarith
      exact hle0.trans (le_csSup hbdd ⟨0, h0_mem, rfl⟩)
  rw [← EReal.coe_le_coe_iff, EReal.coe_toReal htop hbot]; exact hle_M

/-- Quantitative Hausdorff continuity bound for `chordLen` on `(-1, 1)` among origin-symmetric
planar convex bodies normalized by `innerSupportFun e₀ = 1`. -/
theorem abs_chordLen_sub_le (K P : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hK : -K = K) (heK : K.innerSupportFun e₀ = 1)
    (hP : -P = P) (heP : P.innerSupportFun e₀ = 1)
    (hdist : dist P K ≤ 1) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    |chordLen P x - chordLen K x| ≤
      2 * (2 * (K.innerSupportFun e₁ + 1) / (1 - |x|) + 1) * dist P K := by
  have hbK_nonneg : 0 ≤ K.innerSupportFun e₁ := by
    simpa using K.inner_le_innerSupportFun e₁ (zero_mem_of_symm hK)
  have h1x_pos : 0 < 1 - |x| := sub_pos.mpr (abs_lt.mpr hx)
  set R : ℝ := 2 * (K.innerSupportFun e₁ + 1) / (1 - |x|)
  have hR_nonneg : 0 ≤ R := by positivity
  have hR_eq : (1 - |x|) * R = 2 * (K.innerSupportFun e₁ + 1) := by
    dsimp only [R]; field_simp [h1x_pos.ne']
  have hbP_le : P.innerSupportFun e₁ ≤ K.innerSupportFun e₁ + 1 := by
    have hdiff := abs_innerSupportFun_sub_le P K e₁
    rw [norm_e₁, one_mul] at hdiff; linarith [(le_abs_self _).trans hdiff]
  have hconj_diff : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, |z| = |x| →
      |(TauCeti.fenchelConjugate (innerₗ ℝ) (fun s ↦ (supportSectionFun P s : EReal)) z).toReal -
        (TauCeti.fenchelConjugate (innerₗ ℝ) (fun s ↦ (supportSectionFun K s : EReal)) z).toReal| ≤
        (R + 1) * dist P K := by
    intro z hz hz_abs
    rw [fenchelConjugate_toReal_eq_sSup_Icc P hP heP hz hR_nonneg (by rw [hz_abs, hR_eq]; linarith),
      fenchelConjugate_toReal_eq_sSup_Icc K hK heK hz hR_nonneg (by rw [hz_abs, hR_eq]; linarith)]
    set SP : Set ℝ := (fun s : ℝ ↦ s * z - supportSectionFun P s) '' Set.Icc (-R) R
    set SK : Set ℝ := (fun s : ℝ ↦ s * z - supportSectionFun K s) '' Set.Icc (-R) R
    have hIcc_ne : (Set.Icc (-R) R).Nonempty := ⟨0, ⟨neg_nonpos.mpr hR_nonneg, hR_nonneg⟩⟩
    have hpt : ∀ s ∈ Set.Icc (-R) R,
        |supportSectionFun P s - supportSectionFun K s| ≤ (R + 1) * dist P K := fun s hs ↦ by
      have hs_abs : |s| ≤ R := abs_le.mpr hs
      have hnorm : ‖vec2 s 1‖ ≤ R + 1 := by
        rw [vec2_eq_add_smul]
        calc ‖s • e₀ + (1 : ℝ) • e₁‖ ≤ ‖s • e₀‖ + ‖(1 : ℝ) • e₁‖ := norm_add_le _ _
          _ = |s| + 1 := by simp [norm_smul]
          _ ≤ R + 1 := by linarith
      rw [supportSectionFun_apply, supportSectionFun_apply]
      exact (abs_innerSupportFun_sub_le P K (vec2 s 1)).trans
        (mul_le_mul_of_nonneg_right hnorm dist_nonneg)
    have hbdd_aux : ∀ C : ConvexBody (EuclideanSpace ℝ (Fin 2)), -C = C →
        BddAbove ((fun s : ℝ ↦ s * z - supportSectionFun C s) '' Set.Icc (-R) R) := by
      intro C hCsymm; refine ⟨R * |z|, ?_⟩; rintro _ ⟨s, hs, rfl⟩
      have hsup0 : 0 ≤ supportSectionFun C s := by
        simpa [supportSectionFun_apply] using
          C.inner_le_innerSupportFun (vec2 s 1) (zero_mem_of_symm hCsymm)
      have hsz : s * z ≤ R * |z| := ((le_abs_self _).trans_eq (abs_mul s z)).trans
        (mul_le_mul_of_nonneg_right (abs_le.mpr hs) (abs_nonneg z))
      linarith
    have hPK : sSup SP ≤ sSup SK + (R + 1) * dist P K := by
      refine csSup_le (hIcc_ne.image _) ?_; rintro _ ⟨s, hs, rfl⟩
      linarith [(neg_le_abs _).trans (hpt s hs), le_csSup (hbdd_aux K hK) ⟨s, hs, rfl⟩]
    have hKP : sSup SK ≤ sSup SP + (R + 1) * dist P K := by
      refine csSup_le (hIcc_ne.image _) ?_; rintro _ ⟨s, hs, rfl⟩
      linarith [(le_abs_self _).trans (hpt s hs), le_csSup (hbdd_aux P hP) ⟨s, hs, rfl⟩]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hnx : -x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h1 := abs_le.mp (hconj_diff x hx rfl)
  have h2 := abs_le.mp (hconj_diff (-x) hnx (abs_neg x))
  rw [chordLen_eq_neg_fenchelConjugate P hP heP (Set.Ioo_subset_Icc_self hx),
    chordLen_eq_neg_fenchelConjugate K hK heK (Set.Ioo_subset_Icc_self hx)]
  exact abs_le.mpr ⟨by linarith [h1.2, h2.2], by linarith [h1.1, h2.1]⟩

/-- Pointwise convergence of `chordLen` on `(-1, 1)` along Hausdorff-convergent families of
origin-symmetric planar convex bodies normalized by `innerSupportFun e₀ = 1`. -/
theorem tendsto_chordLen_of_tendsto {ι : Type*} {l : Filter ι}
    {P : ι → ConvexBody (EuclideanSpace ℝ (Fin 2))}
    {K : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    (hK : -K = K) (heK : K.innerSupportFun e₀ = 1)
    (hP : ∀ᶠ i in l, -(P i) = P i ∧ (P i).innerSupportFun e₀ = 1)
    (hlim : Tendsto P l (𝓝 K)) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    Tendsto (fun i ↦ chordLen (P i) x) l (𝓝 (chordLen K x)) := by
  have hbK_nonneg : 0 ≤ K.innerSupportFun e₁ := by
    simpa using K.inner_le_innerSupportFun e₁ (zero_mem_of_symm hK)
  have h1x_pos : 0 < 1 - |x| := sub_pos.mpr (abs_lt.mpr hx)
  set M : ℝ := 2 * (2 * (K.innerSupportFun e₁ + 1) / (1 - |x|) + 1)
  have hM_pos : 0 < M := by positivity
  rw [Metric.tendsto_nhds] at hlim ⊢
  intro ε hε
  have hη : 0 < min 1 (ε / M) := lt_min zero_lt_one (div_pos hε hM_pos)
  filter_upwards [hP, hlim (min 1 (ε / M)) hη] with i ⟨hPi_symm, hPi_e₀⟩ hdist
  rw [Real.dist_eq]
  calc |chordLen (P i) x - chordLen K x|
      ≤ M * dist (P i) K := abs_chordLen_sub_le K (P i) hK heK hPi_symm hPi_e₀
          (hdist.le.trans (min_le_left _ _)) hx
    _ < M * (ε / M) := mul_lt_mul_of_pos_left (hdist.trans_le (min_le_right _ _)) hM_pos
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

private lemma smul_lpZonotope_of_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {p : ℝ} (hp : 1 ≤ p) {c : ℝ} (hc : 0 ≤ c)
    {N : ℕ} (v : Fin N → E) :
    c • lpZonotope hp v = lpZonotope hp (fun i ↦ c • v i) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  apply ConvexBody.eq_iff_supportFun_eq.mpr; ext φ
  set u : E := (InnerProductSpace.toDual ℝ E).symm φ
  rw [((InnerProductSpace.toDual ℝ E).apply_symm_apply φ).symm,
    ← ConvexBody.innerSupportFun_eq_supportFun_toDual,
    ← ConvexBody.innerSupportFun_eq_supportFun_toDual,
    ConvexBody.innerSupportFun_smul hc, innerSupportFun_lpZonotope, innerSupportFun_lpZonotope]
  have hsum : ∑ i : Fin N, |⟪c • v i, u⟫| ^ p = c ^ p * ∑ i : Fin N, |⟪v i, u⟫| ^ p := by
    simp_rw [real_inner_smul_left, abs_mul, abs_of_nonneg hc,
      Real.mul_rpow hc (abs_nonneg _), ← Finset.mul_sum]
  rw [hsum, Real.mul_rpow (Real.rpow_nonneg hc p)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
    ← Real.rpow_mul hc, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- Monotonicity of `x ↦ chordLen A x / (1 - x ^ q) ^ (1 / q)` on `[0, 1)` for any planar
$L_p$-zonoid `A` with $1 < p \le 2$, Hölder conjugate `q`, and `A.innerSupportFun e₀ = 1`. -/
theorem antitoneOn_chordLen_div {p q : ℝ} (hp : 1 < p) (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) {A : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    (hA : IsLpZonoid p A) (he₀ : A.innerSupportFun e₀ = 1) :
    AntitoneOn (fun x : ℝ ↦ chordLen A x / (1 - x ^ q) ^ (1 / q)) (Set.Ico 0 1) := by
  obtain ⟨P, hP, hlimP⟩ := mem_closure_iff_seq_limit.mp (isLpZonoid_iff.mp hA)
  have hlim_e₀ : Tendsto (fun n ↦ (P n).innerSupportFun e₀) atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds] at hlimP ⊢; intro ε hε
    filter_upwards [hlimP ε hε] with n hn
    rw [Real.dist_eq, ← he₀]
    have hbnd := abs_innerSupportFun_sub_le (P n) A e₀
    rw [norm_e₀, one_mul] at hbnd; exact hbnd.trans_lt hn
  have hlim_inv : Tendsto (fun n ↦ ((P n).innerSupportFun e₀)⁻¹) atTop (𝓝 1) := by
    simpa using hlim_e₀.inv₀ one_ne_zero
  let Q : ℕ → ConvexBody (EuclideanSpace ℝ (Fin 2)) := fun n ↦ ((P n).innerSupportFun e₀)⁻¹ • P n
  have hlimQ : Tendsto Q atTop (𝓝 A) := by simpa [Q, one_smul] using hlim_inv.smul hlimP
  have hpos : ∀ᶠ n in atTop, 0 < (P n).innerSupportFun e₀ :=
    hlim_e₀.eventually (Ioi_mem_nhds zero_lt_one)
  have hQ_norm : ∀ᶠ n in atTop, -(Q n) = Q n ∧ (Q n).innerSupportFun e₀ = 1 := by
    filter_upwards [hpos] with n hn
    refine ⟨(((hP n).isLpZonoid).smul _).neg_eq, ?_⟩; dsimp only [Q]
    rw [ConvexBody.innerSupportFun_smul (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  intro x hx y hy hxy
  have hx_Ioo : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
  have hy_Ioo : y ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hy.1], hy.2⟩
  have hev_le : ∀ᶠ n in atTop,
      chordLen (Q n) y / (1 - y ^ q) ^ (1 / q) ≤
        chordLen (Q n) x / (1 - x ^ q) ^ (1 / q) := by
    filter_upwards [hpos] with n hn
    rcases isLpZonotope_iff.mp (hP n) with ⟨hp', N, v, hPn⟩
    set c : ℝ := (P n).innerSupportFun e₀
    have hc_inv_nn : 0 ≤ c⁻¹ := inv_nonneg.mpr hn.le
    have hQn_eq : Q n = lpZonotope hp.le (fun i ↦ c⁻¹ • v i) := by
      have hlp_eq : lpZonotope hp' v = lpZonotope hp.le v := rfl
      dsimp only [Q]; rw [show (P n).innerSupportFun e₀ = c from rfl, hPn, hlp_eq]
      exact smul_lpZonotope_of_nonneg hp.le hc_inv_nn v
    have hQn_e₀ : (lpZonotope hp.le (fun i ↦ c⁻¹ • v i)).innerSupportFun e₀ = 1 := by
      rw [← hQn_eq]; dsimp only [Q]
      rw [ConvexBody.innerSupportFun_smul hc_inv_nn, inv_mul_cancel₀ hn.ne']
    rw [hQn_eq]
    exact antitoneOn_chordLen_div_lpZonotope hp hp2 hpq (fun i ↦ c⁻¹ • v i) hQn_e₀ hx hy hxy
  exact le_of_tendsto_of_tendsto
    ((tendsto_chordLen_of_tendsto hA.neg_eq he₀ hQ_norm hlimQ hy_Ioo).div_const _)
    ((tendsto_chordLen_of_tendsto hA.neg_eq he₀ hQ_norm hlimQ hx_Ioo).div_const _) hev_le

/-- Projection-area normalized chord-length monotonicity: for $1 < p \le 2$, Hölder conjugate `q`,
and any planar $L_p$-zonoid `A` with `A.projArea e₁ = 2`, the function
`x ↦ chordLen A x / (1 - x ^ q) ^ (1 / q)` is non-increasing on `[0, 1)`. -/
theorem antitoneOn_chordLen_div_of_projArea {p q : ℝ} (hp : 1 < p) (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) {A : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    (hA : IsLpZonoid p A) (hproj : A.projArea e₁ = 2) :
    AntitoneOn (fun x : ℝ ↦ chordLen A x / (1 - x ^ q) ^ (1 / q)) (Set.Ico 0 1) :=
  antitoneOn_chordLen_div hp hp2 hpq hA
    ((innerSupportFun_e0_eq_one_iff_projArea_e1_eq_two A hA.neg_eq).mpr hproj)

/-! ### Lutwak–Yang–Zhang union formula for $L_p$-addition of a symmetric segment -/

/-- Lutwak–Yang–Zhang union representation for the $L_p$-Minkowski sum of a convex body `A`
containing the origin with a symmetric segment `[-v, v]`:
$A \oplus_p [-v, v] = \bigcup_{s \in [-1, 1]} ((1 - |s|^q)^{1/q} A + s v)$. -/
theorem coe_lpMinkowskiSum_symmSegment {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {p q : ℝ} (hp : 1 < p)
    (hpq : Real.HolderConjugate p q) (A : ConvexBody E) (h0A : (0 : E) ∈ A) (v : E) :
    ((A.lpMinkowskiSum (one_le_ennrealOfReal hp.le) (ConvexBody.symmSegment v)
        h0A (zero_mem_symmSegment v) : ConvexBody E) : Set E) =
      ⋃ s ∈ Set.Icc (-1 : ℝ) 1,
        (fun z : E ↦ (1 - |s| ^ q) ^ (1 / q) • z + s • v) '' (A : Set E) := by
  have hq_pos : 0 < q := hpq.symm.pos
  rw [ConvexBody.coe_lpMinkowskiSum]; ext z
  rw [Convex.mem_lpMinkowskiSum_iff_exists hpq.ennrealOfReal A.isCompact A.convex h0A
    (ConvexBody.symmSegment v).isCompact (ConvexBody.symmSegment v).convex
    (zero_mem_symmSegment v)]
  simp only [Set.mem_iUnion, Set.mem_image]; constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, w, hw, y, hy, rfl⟩
    rw [ConvexBody.coe_symmSegment, Set.mem_image] at hy
    rcases hy with ⟨r, hr, rfl⟩
    set u : ℝ := t ^ (1 / q)
    have hu0 : 0 ≤ u := Real.rpow_nonneg ht0 _
    have hu1 : u ≤ 1 := Real.rpow_le_one ht0 ht1 (one_div_nonneg.mpr hq_pos.le)
    have huq : u ^ q = t := by
      dsimp only [u]; rw [← Real.rpow_mul ht0, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
    set s : ℝ := u * r
    have hs_abs : |s| ≤ u := by
      rw [abs_mul, abs_of_nonneg hu0]; exact mul_le_of_le_one_right hu0 (abs_le.mpr hr)
    have hs_mem : s ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (hs_abs.trans hu1)
    have hsq_le : |s| ^ q ≤ t := huq ▸ Real.rpow_le_rpow (abs_nonneg s) hs_abs hq_pos.le
    set c₁ : ℝ := (1 - t) ^ (1 / q)
    set c₂ : ℝ := (1 - |s| ^ q) ^ (1 / q)
    have hc₁ : 0 ≤ c₁ := Real.rpow_nonneg (sub_nonneg.mpr ht1) _
    have hc₁₂ : c₁ ≤ c₂ :=
      Real.rpow_le_rpow (sub_nonneg.mpr ht1) (by linarith) (one_div_nonneg.mpr hq_pos.le)
    rcases (hc₁.trans hc₁₂).eq_or_lt with hc₂_zero | hc₂_pos
    · have hc₁_zero : c₁ = 0 := le_antisymm (hc₁₂.trans_eq hc₂_zero.symm) hc₁
      refine ⟨s, hs_mem, 0, h0A, ?_⟩
      change c₂ • (0 : E) + s • v = c₁ • w + u • r • v
      rw [← hc₂_zero, hc₁_zero, smul_zero, zero_smul, smul_smul]
    · set α : ℝ := c₁ / c₂
      have hw' : α • w ∈ A := by
        simpa using A.convex hw h0A (div_nonneg hc₁ hc₂_pos.le)
          (sub_nonneg.mpr ((div_le_one hc₂_pos).mpr hc₁₂)) (add_sub_cancel α 1)
      refine ⟨s, hs_mem, α • w, hw', ?_⟩
      change c₂ • (α • w) + s • v = c₁ • w + u • r • v
      rw [smul_smul, mul_div_cancel₀ c₁ hc₂_pos.ne', smul_smul]
  · rintro ⟨s, hs, w, hw, rfl⟩
    set t : ℝ := |s| ^ q
    have ht0 : 0 ≤ t := Real.rpow_nonneg (abs_nonneg s) q
    have ht1 : t ≤ 1 := Real.rpow_le_one (abs_nonneg s) (abs_le.mpr hs) hq_pos.le
    have ht_pow : t ^ (1 / q) = |s| := by
      dsimp only [t]
      rw [← Real.rpow_mul (abs_nonneg s), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    by_cases hs0 : s = 0
    · refine ⟨t, ⟨ht0, ht1⟩, w, hw, 0, zero_mem_symmSegment v, ?_⟩
      rw [ht_pow, hs0, abs_zero, zero_smul, zero_smul]
    · have habs_pos : 0 < |s| := abs_pos.mpr hs0
      have hy : (s / |s|) • v ∈ ConvexBody.symmSegment v :=
        ConvexBody.mem_symmSegment.mpr ⟨s / |s|, abs_le.mp (by
          rw [abs_div, abs_abs, div_self habs_pos.ne']), rfl⟩
      refine ⟨t, ⟨ht0, ht1⟩, w, hw, (s / |s|) • v, hy, ?_⟩
      rw [ht_pow, smul_smul, mul_div_cancel₀ s habs_pos.ne']

/-- Horizontal specialization of `coe_lpMinkowskiSum_symmSegment` in the plane:
$A \oplus_p [-\delta e_1, \delta e_1] =
  \bigcup_{s \in [-1, 1]} ((1 - |s|^q)^{1/q} A + \delta s e_1)$. -/
theorem coe_lpMinkowskiSum_symmSegment_horizontal {p q : ℝ} (hp : 1 < p)
    (hpq : Real.HolderConjugate p q) (A : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (h0A : (0 : EuclideanSpace ℝ (Fin 2)) ∈ A) (δ : ℝ) :
    ((A.lpMinkowskiSum (one_le_ennrealOfReal hp.le) (ConvexBody.symmSegment (δ • e₀))
        h0A (zero_mem_symmSegment (δ • e₀)) : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) =
      ⋃ s ∈ Set.Icc (-1 : ℝ) 1,
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 - |s| ^ q) ^ (1 / q) • z + (δ * s) • e₀) ''
          (A : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [coe_lpMinkowskiSum_symmSegment hp hpq A h0A (δ • e₀)]
  refine Set.iUnion₂_congr fun s _ ↦ ?_
  ext w; simp [smul_smul, mul_comm s δ]

/-! ### Pointwise chord comparison and horizontal segment planar inequality -/

/-- Support value in direction `e₀` of $A \oplus_p [-\delta e_1, \delta e_1]$ when
`A.innerSupportFun e₀ = 1` and `δ ≥ 0`. -/
theorem innerSupportFun_e0_lpMinkowskiSum_symmSegment {p : ℝ} (hp : 1 ≤ p)
    (A : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (h0A : (0 : EuclideanSpace ℝ (Fin 2)) ∈ A)
    (he₀ : A.innerSupportFun e₀ = 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    (A.lpMinkowskiSum (one_le_ennrealOfReal hp) (ConvexBody.symmSegment (δ • e₀))
      h0A (zero_mem_symmSegment (δ • e₀))).innerSupportFun e₀ = (1 + δ ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rw [ConvexBody.innerSupportFun_lpMinkowskiSum,
    Convex.lpSupportFun_of_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp_pos.le, Convex.supportFun_eq_innerSupportFun,
    Convex.supportFun_eq_innerSupportFun, he₀, ConvexBody.innerSupportFun_symmSegment,
    real_inner_smul_left, real_inner_self_eq_norm_sq, norm_e₀, one_pow, mul_one,
    abs_of_nonneg hδ, Real.one_rpow]

/-- Horizontal projection length `(A ⊕_p [-δ e₀, δ e₀]).projArea e₁ = 2 * (1 + δ ^ p) ^ (1 / p)`
for a planar $L_p$-zonoid `A` with `A.innerSupportFun e₀ = 1` and `δ ≥ 0`. -/
theorem projArea_e1_lpMinkowskiSum_symmSegment {p : ℝ} (hp : 1 ≤ p)
    {A : ConvexBody (EuclideanSpace ℝ (Fin 2))} (hA : IsLpZonoid p A)
    (he₀ : A.innerSupportFun e₀ = 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    (A.lpMinkowskiSum (one_le_ennrealOfReal hp) (ConvexBody.symmSegment (δ • e₀))
      hA.zero_mem (zero_mem_symmSegment (δ • e₀))).projArea e₁ =
      2 * (1 + δ ^ p) ^ (1 / p) := by
  have hseg : IsLpZonoid p (ConvexBody.symmSegment (δ • e₀)) :=
    (isLpZonotope_symmSegment hp (δ • e₀)).isLpZonoid
  have hAδ : IsLpZonoid p (A.lpMinkowskiSum (one_le_ennrealOfReal hp)
      (ConvexBody.symmSegment (δ • e₀)) hA.zero_mem (zero_mem_symmSegment (δ • e₀))) :=
    hA.lpMinkowskiSum hp hseg
  rw [projArea_e1_eq_two_mul_innerSupportFun_e0 _ hAδ.neg_eq,
    innerSupportFun_e0_lpMinkowskiSum_symmSegment hp A hA.zero_mem he₀ hδ]

private lemma mul_chordLen_le_lpMinkowskiSum_symmSegment {p q : ℝ} (hp : 1 < p)
    (hpq : Real.HolderConjugate p q) {A : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    (hA : IsLpZonoid p A) (he₀ : A.innerSupportFun e₀ = 1) (δ : ℝ)
    {s y : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    (1 - |s| ^ q) ^ (1 / q) * chordLen A y ≤
      chordLen (A.lpMinkowskiSum (one_le_ennrealOfReal hp.le)
        (ConvexBody.symmSegment (δ • e₀)) hA.zero_mem (zero_mem_symmSegment (δ • e₀)))
        ((1 - |s| ^ q) ^ (1 / q) * y + δ * s) := by
  let Aδ := A.lpMinkowskiSum (one_le_ennrealOfReal hp.le)
    (ConvexBody.symmSegment (δ • e₀)) hA.zero_mem (zero_mem_symmSegment (δ • e₀))
  have hq_pos : 0 < q := hpq.symm.pos
  set ρ : ℝ := (1 - |s| ^ q) ^ (1 / q)
  have hsq_le : |s| ^ q ≤ 1 := Real.rpow_le_one (abs_nonneg s) (abs_le.mpr hs) hq_pos.le
  have hρ_nn : 0 ≤ ρ := Real.rpow_nonneg (sub_nonneg.mpr hsq_le) _
  rcases hρ_nn.eq_or_lt with hρ0 | hρ_pos
  · rw [← hρ0, zero_mul]
    exact chordLen_nonneg _ _
  · set a : ℝ := (TauCeti.fenchelConjugate (innerₗ ℝ)
      (fun t ↦ (supportSectionFun A t : EReal)) (-y)).toReal
    set b : ℝ := -(TauCeti.fenchelConjugate (innerₗ ℝ)
      (fun t ↦ (supportSectionFun A t : EReal)) y).toReal
    have hab : a ≤ b := fenchelConjugate_neg_toReal_le_neg_toReal A hA.neg_eq he₀ hy
    have hsliceA : chordSlice A y = Set.Icc a b :=
      chordSlice_eq_Icc_fenchelConjugate A hA.neg_eq he₀ hy
    have hLenA : chordLen A y = b - a := by
      rw [chordLen_def, hsliceA, measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    have hsub : Set.Icc (ρ * a) (ρ * b) ⊆ chordSlice Aδ (ρ * y + δ * s) := by
      intro u hu
      have hu_div : vec2 y (u / ρ) ∈ A := by
        rw [← mem_chordSlice, hsliceA, Set.mem_Icc]
        exact ⟨(le_div_iff₀ hρ_pos).mpr (by linarith [hu.1]),
          (div_le_iff₀ hρ_pos).mpr (by linarith [hu.2])⟩
      rw [mem_chordSlice, ← SetLike.mem_coe]
      change vec2 (ρ * y + δ * s) u ∈ ((Aδ : ConvexBody (EuclideanSpace ℝ (Fin 2))) : Set _)
      dsimp only [Aδ]
      rw [coe_lpMinkowskiSum_symmSegment_horizontal hp hpq A hA.zero_mem δ, Set.mem_iUnion₂]
      refine ⟨s, hs, vec2 y (u / ρ), SetLike.mem_coe.mpr hu_div, ?_⟩
      ext i; fin_cases i
      · change (ρ • vec2 y (u / ρ) + (δ * s) • e₀) 0 = vec2 (ρ * y + δ * s) u 0; simp
      · change (ρ • vec2 y (u / ρ) + (δ * s) • e₀) 1 = vec2 (ρ * y + δ * s) u 1
        simp [mul_div_cancel₀ u hρ_pos.ne']
    have hmono := measureReal_mono (μ := volume) hsub
      (isCompact_chordSlice Aδ (ρ * y + δ * s)).measure_lt_top.ne
    rw [measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hab hρ_pos.le)),
      ← chordLen_def] at hmono
    rw [hLenA]; change ρ * (b - a) ≤ chordLen Aδ (ρ * y + δ * s); linarith

private lemma chordLen_le_chordLen_lpMinkowskiSum_Ico {p q : ℝ} (hp : 1 < p) (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) {A : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    (hA : IsLpZonoid p A) (he₀ : A.innerSupportFun e₀ = 1) {δ : ℝ} (hδ : 0 ≤ δ)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    chordLen A x ≤
      chordLen (A.lpMinkowskiSum (one_le_ennrealOfReal hp.le)
        (ConvexBody.symmSegment (δ • e₀)) hA.zero_mem (zero_mem_symmSegment (δ • e₀)))
        ((1 + δ ^ p) ^ (1 / p) * x) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < q := zero_lt_one.trans hpq.symm.lt
  set D : ℝ := 1 + δ ^ p
  have hδp_nn : 0 ≤ δ ^ p := Real.rpow_nonneg hδ p
  have hD_pos : 0 < D := by positivity
  set rδ : ℝ := D ^ (1 / p); set Dq : ℝ := D ^ (1 / q)
  have hDq_pos : 0 < Dq := Real.rpow_pos_of_pos hD_pos _
  have hDq_pow : Dq ^ q = D := by
    dsimp only [Dq]; rw [← Real.rpow_mul hD_pos.le, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
  set y₀ : ℝ := x / Dq; set s₀ : ℝ := δ ^ (p - 1) * x / Dq
  have hy₀_nn : 0 ≤ y₀ := div_nonneg hx.1 hDq_pos.le
  have hδp1_nn : 0 ≤ δ ^ (p - 1) := Real.rpow_nonneg hδ (p - 1)
  have hs₀_nn : 0 ≤ s₀ := div_nonneg (mul_nonneg hδp1_nn hx.1) hDq_pos.le
  have hy₀_pow : y₀ ^ q = x ^ q / D := by
    dsimp only [y₀]; rw [Real.div_rpow hx.1 hDq_pos.le, hDq_pow]
  have hs₀_pow : s₀ ^ q = δ ^ p * x ^ q / D := by
    dsimp only [s₀]; rw [Real.div_rpow (mul_nonneg hδp1_nn hx.1) hDq_pos.le,
      Real.mul_rpow hδp1_nn hx.1, ← Real.rpow_mul hδ, hpq.sub_one_mul_conj, hDq_pow]
  have hxq_lt : x ^ q < 1 := Real.rpow_lt_one hx.1 hx.2 hq_pos
  have hs₀_pow_lt : s₀ ^ q < 1 := by
    rw [hs₀_pow, div_lt_one hD_pos]; dsimp only [D]
    linarith [mul_le_mul_of_nonneg_left hxq_lt.le hδp_nn]
  have hs₀_lt1 : s₀ < 1 := by
    by_contra hge; push Not at hge
    linarith [show (1 : ℝ) ≤ s₀ ^ q by simpa using Real.rpow_le_rpow zero_le_one hge hq_pos.le]
  have hs₀_mem : s₀ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hs₀_lt1.le⟩
  have hy₀_add_s₀ : y₀ ^ q + s₀ ^ q = x ^ q := by
    rw [hy₀_pow, hs₀_pow, ← add_div, show x ^ q + δ ^ p * x ^ q = D * x ^ q by dsimp only [D]; ring,
      mul_div_cancel_left₀ _ hD_pos.ne']
  have h1s₀_pos : 0 < 1 - s₀ ^ q := sub_pos.mpr hs₀_pow_lt
  set ρ : ℝ := (1 - s₀ ^ q) ^ (1 / q)
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos h1s₀_pos _
  have hρ_pow : ρ ^ q = 1 - s₀ ^ q := by
    dsimp only [ρ]; rw [← Real.rpow_mul h1s₀_pos.le, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
  set y : ℝ := y₀ / ρ
  have hy_nn : 0 ≤ y := div_nonneg hy₀_nn hρ_pos.le
  have hy_pow : y ^ q = (x ^ q - s₀ ^ q) / (1 - s₀ ^ q) := by
    dsimp only [y]; rw [Real.div_rpow hy₀_nn hρ_pos.le, hρ_pow, ← hy₀_add_s₀, add_sub_cancel_right]
  have hy_pow_le : y ^ q ≤ x ^ q := by
    rw [hy_pow, div_le_iff₀ h1s₀_pos]; nlinarith [Real.rpow_nonneg hs₀_nn q]
  have hy_le_x : y ≤ x := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hy_nn q) hy_pow_le (one_div_nonneg.mpr hq_pos.le)
    rwa [← Real.rpow_mul hy_nn, ← Real.rpow_mul hx.1, mul_one_div_cancel hq_pos.ne',
      Real.rpow_one, Real.rpow_one] at h1
  have hy_Ico : y ∈ Set.Ico (0 : ℝ) 1 := ⟨hy_nn, hy_le_x.trans_lt hx.2⟩
  have hprod_ident : (1 - s₀ ^ q) * (1 - y ^ q) = 1 - x ^ q := by
    rw [hy_pow]; field_simp [h1s₀_pos.ne']; ring
  have h1yq_pos : 0 < 1 - y ^ q := sub_pos.mpr (hy_pow_le.trans_lt hxq_lt)
  have h1xq_pos : 0 < 1 - x ^ q := sub_pos.mpr hxq_lt
  have hprod_rpow : ρ * (1 - y ^ q) ^ (1 / q) = (1 - x ^ q) ^ (1 / q) := by
    dsimp only [ρ]; rw [← Real.mul_rpow h1s₀_pos.le h1yq_pos.le, hprod_ident]
  have hcoord : (1 - |s₀| ^ q) ^ (1 / q) * y + δ * s₀ = rδ * x := by
    rw [abs_of_nonneg hs₀_nn]; change ρ * y + δ * s₀ = rδ * x
    rw [mul_div_cancel₀ y₀ hρ_pos.ne']
    have hδ_mul : δ * δ ^ (p - 1) = δ ^ p := by
      rcases hδ.eq_or_lt with rfl | hδ_pos
      · rw [zero_mul, Real.zero_rpow hp_pos.ne']
      · conv_lhs => arg 1; rw [← Real.rpow_one δ]
        rw [← Real.rpow_add hδ_pos, add_sub_cancel]
    have hD_div : D / Dq = rδ := by
      dsimp only [Dq, rδ]; conv_lhs => arg 1; rw [← Real.rpow_one D]
      rw [← Real.rpow_sub hD_pos]; congr 1; linarith [hpq.one_div_add_one_div]
    calc y₀ + δ * s₀ = ((1 + δ * δ ^ (p - 1)) / Dq) * x := by dsimp only [y₀, s₀]; ring
      _ = (D / Dq) * x := by rw [hδ_mul]
      _ = rδ * x := by rw [hD_div]
  have hslice_le := mul_chordLen_le_lpMinkowskiSum_symmSegment hp hpq hA he₀ δ hs₀_mem
    ⟨by linarith [hy_Ico.1], hy_Ico.2.le⟩
  rw [hcoord, abs_of_nonneg hs₀_nn] at hslice_le
  have hanti := antitoneOn_chordLen_div hp hp2 hpq hA he₀ hy_Ico hx hy_le_x
  have hDx_pos : 0 < (1 - x ^ q) ^ (1 / q) := Real.rpow_pos_of_pos h1xq_pos _
  have hDy_pos : 0 < (1 - y ^ q) ^ (1 / q) := Real.rpow_pos_of_pos h1yq_pos _
  have hL_le : chordLen A x ≤ ρ * chordLen A y := by
    have hmul := mul_le_mul_of_nonneg_left hanti hDx_pos.le
    rwa [mul_div_cancel₀ _ hDx_pos.ne', ← hprod_rpow, mul_assoc,
      mul_div_cancel₀ _ hDy_pos.ne'] at hmul
  exact hL_le.trans hslice_le

/-- Pointwise vertical chord comparison: for $1 < p \le 2$, Hölder conjugate `q`, a planar
$L_p$-zonoid `A` with `A.innerSupportFun e₀ = 1`, `δ ≥ 0`, and `x ∈ (-1, 1)`,
`chordLen A x ≤ chordLen (A ⊕_p [-δ e₀, δ e₀]) ((1 + δ ^ p) ^ (1 / p) * x)`. -/
theorem chordLen_le_chordLen_lpMinkowskiSum_symmSegment {p q : ℝ} (hp : 1 < p) (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) {A : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    (hA : IsLpZonoid p A) (he₀ : A.innerSupportFun e₀ = 1) {δ : ℝ} (hδ : 0 ≤ δ)
    {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    chordLen A x ≤
      chordLen (A.lpMinkowskiSum (one_le_ennrealOfReal hp.le)
        (ConvexBody.symmSegment (δ • e₀)) hA.zero_mem (zero_mem_symmSegment (δ • e₀)))
        ((1 + δ ^ p) ^ (1 / p) * x) := by
  rcases le_or_gt 0 x with hx0 | hx0
  · exact chordLen_le_chordLen_lpMinkowskiSum_Ico hp hp2 hpq hA he₀ hδ ⟨hx0, hx.2⟩
  · have hnx : -x ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith [hx.1]⟩
    have hAδ : IsLpZonoid p (A.lpMinkowskiSum (one_le_ennrealOfReal hp.le)
        (ConvexBody.symmSegment (δ • e₀)) hA.zero_mem (zero_mem_symmSegment (δ • e₀))) :=
      hA.lpMinkowskiSum hp.le (isLpZonotope_symmSegment hp.le (δ • e₀)).isLpZonoid
    have hineq := chordLen_le_chordLen_lpMinkowskiSum_Ico hp hp2 hpq hA he₀ hδ hnx
    rwa [chordLen_neg A hA.neg_eq x, mul_neg, chordLen_neg _ hAδ.neg_eq] at hineq

private lemma volume_real_smul_finTwo (c : ℝ) (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    volume.real ((c • K : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) =
      c ^ 2 * volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [ConvexBody.coe_smul, measureReal_def, Measure.addHaar_smul, finrank_euclideanSpace_fin,
    abs_of_nonneg (sq_nonneg c), ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg c),
    ← measureReal_def]

private lemma projArea_smul_left_finTwo (c : ℝ) (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2)) : (c • K).projArea u = |c| * K.projArea u := by
  rw [ConvexBody.projArea_smul_left, finrank_euclideanSpace_fin]; norm_num

private lemma chordLen_smul_of_pos {c : ℝ} (hc : 0 < c)
    (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) (x : ℝ) :
    chordLen (c • K) x = c * chordLen K (c⁻¹ * x) := by
  have hslice : chordSlice (c • K) x = c • chordSlice K (c⁻¹ * x) := by
    ext y; simp only [mem_chordSlice, ← SetLike.mem_coe, ConvexBody.coe_smul,
      Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne', vec2_smul, smul_eq_mul]
  rw [chordLen_def, hslice, measureReal_def, Measure.addHaar_smul, Module.finrank_self, pow_one,
    abs_of_pos hc, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le, ← measureReal_def,
    ← chordLen_def]

private lemma integrableOn_chordLen_Ioo (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hsymm : -K = K) (he₀ : K.innerSupportFun e₀ = 1) :
    IntegrableOn (chordLen K) (Set.Ioo (-1 : ℝ) 1) volume := by
  have hb_nn : 0 ≤ K.innerSupportFun e₁ := by
    simpa using K.inner_le_innerSupportFun e₁ (zero_mem_of_symm hsymm)
  have hmeas : AEStronglyMeasurable (chordLen K) (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
    (continuousOn_chordLen_Ioo K hsymm he₀).aestronglyMeasurable measurableSet_Ioo
  have hbnd : ∀ x : ℝ, ‖chordLen K x‖ ≤ 2 * K.innerSupportFun e₁ := fun x ↦ by
    rw [Real.norm_of_nonneg (chordLen_nonneg K x), chordLen_def]
    have hsub : chordSlice K x ⊆ Set.Icc (-K.innerSupportFun e₁) (K.innerSupportFun e₁) := by
      intro y hy
      have hyK : vec2 x y ∈ K := mem_chordSlice.mp hy
      have h1 : y ≤ K.innerSupportFun e₁ := by simpa using K.inner_le_innerSupportFun e₁ hyK
      have h2 : -y ≤ K.innerSupportFun e₁ := by
        simpa [vec2_neg] using K.inner_le_innerSupportFun e₁ (neg_mem_of_symm hsymm hyK)
      exact ⟨by linarith, h1⟩
    have hle := measureReal_mono (μ := volume) hsub
      (isCompact_Icc (a := -K.innerSupportFun e₁) (b := K.innerSupportFun e₁)).measure_lt_top.ne
    rw [measureReal_def, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)] at hle
    rw [measureReal_def]; linarith
  exact MeasureTheory.IntegrableOn.of_bound (by simp [Real.volume_Ioo]) hmeas
    (2 * K.innerSupportFun e₁) (Filter.Eventually.of_forall fun x ↦ hbnd x)

/-- Normalized horizontal segment monotonicity: for $1 < p \le 2$, a planar $L_p$-zonoid `A` with
`A.innerSupportFun e₀ = 1`, and `δ ≥ 0`, adding `[-δ e₀, δ e₀]` via `lpMinkowskiSum` does not
decrease the ratio `volume.real / projArea e₁`. -/
theorem horizontal_segment_planar_section_normalized {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2)
    {A : ConvexBody (EuclideanSpace ℝ (Fin 2))} (hA : IsLpZonoid p A)
    (he₀ : A.innerSupportFun e₀ = 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume.real (A : Set (EuclideanSpace ℝ (Fin 2))) / A.projArea e₁ ≤
      volume.real ((A.lpMinkowskiSum (one_le_ennrealOfReal hp.le)
          (ConvexBody.symmSegment (δ • e₀)) hA.zero_mem (zero_mem_symmSegment (δ • e₀)) :
        ConvexBody (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) /
      (A.lpMinkowskiSum (one_le_ennrealOfReal hp.le) (ConvexBody.symmSegment (δ • e₀))
        hA.zero_mem (zero_mem_symmSegment (δ • e₀))).projArea e₁ := by
  have hpq : Real.HolderConjugate p p.conjExponent := Real.HolderConjugate.conjExponent hp
  let Aδ : ConvexBody (EuclideanSpace ℝ (Fin 2)) := A.lpMinkowskiSum (one_le_ennrealOfReal hp.le)
    (ConvexBody.symmSegment (δ • e₀)) hA.zero_mem (zero_mem_symmSegment (δ • e₀))
  have hAδ : IsLpZonoid p Aδ :=
    hA.lpMinkowskiSum hp.le (isLpZonotope_symmSegment hp.le (δ • e₀)).isLpZonoid
  set rδ : ℝ := (1 + δ ^ p) ^ (1 / p)
  have hδp_nn : 0 ≤ δ ^ p := Real.rpow_nonneg hδ p
  have hrδ_pos : 0 < rδ := Real.rpow_pos_of_pos (by positivity) _
  have hA_proj : A.projArea e₁ = 2 := projArea_e1_eq_two_of_innerSupportFun_e0 A hA.neg_eq he₀
  have hAδ_proj : Aδ.projArea e₁ = 2 * rδ := projArea_e1_lpMinkowskiSum_symmSegment hp.le hA he₀ hδ
  have hAδ_e₀ : Aδ.innerSupportFun e₀ = rδ :=
    innerSupportFun_e0_lpMinkowskiSum_symmSegment hp.le A hA.zero_mem he₀ hδ
  let B : ConvexBody (EuclideanSpace ℝ (Fin 2)) := rδ⁻¹ • Aδ
  have hB_zonoid : IsLpZonoid p B := hAδ.smul rδ⁻¹
  have hB_e₀ : B.innerSupportFun e₀ = 1 := by
    dsimp only [B]; rw [ConvexBody.innerSupportFun_smul (inv_nonneg.mpr hrδ_pos.le), hAδ_e₀,
      inv_mul_cancel₀ hrδ_pos.ne']
  have hB_chord : ∀ x : ℝ, chordLen Aδ (rδ * x) = rδ * chordLen B x := fun x ↦ by
    dsimp only [B]; rw [chordLen_smul_of_pos (inv_pos.mpr hrδ_pos), inv_inv, ← mul_assoc,
      mul_inv_cancel₀ hrδ_pos.ne', one_mul]
  have hvol_A : volume.real (A : Set (EuclideanSpace ℝ (Fin 2))) =
      ∫ x in Set.Ioo (-1 : ℝ) 1, chordLen A x := by
    rw [volume_real_eq_integral_chordLen A hA.neg_eq he₀,
      MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Icc.symm]
  have hvol_B : volume.real (B : Set (EuclideanSpace ℝ (Fin 2))) =
      ∫ x in Set.Ioo (-1 : ℝ) 1, chordLen B x := by
    rw [volume_real_eq_integral_chordLen B hB_zonoid.neg_eq hB_e₀,
      MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Icc.symm]
  have hvol_Aδ : volume.real (Aδ : Set (EuclideanSpace ℝ (Fin 2))) =
      rδ ^ 2 * volume.real (B : Set (EuclideanSpace ℝ (Fin 2))) := by
    dsimp only [B]
    rw [volume_real_smul_finTwo, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hrδ_pos.ne'),
      one_mul]
  have hint_le : ∫ x in Set.Ioo (-1 : ℝ) 1, chordLen A x ≤
      rδ * ∫ x in Set.Ioo (-1 : ℝ) 1, chordLen B x := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_mono_on (integrableOn_chordLen_Ioo A hA.neg_eq he₀)
      ((integrableOn_chordLen_Ioo B hB_zonoid.neg_eq hB_e₀).const_mul rδ) measurableSet_Ioo
      fun x hx ↦ ?_
    rw [← hB_chord x]
    exact chordLen_le_chordLen_lpMinkowskiSum_symmSegment hp hp2 hpq hA he₀ hδ hx
  have hvol_ineq : rδ * volume.real (A : Set (EuclideanSpace ℝ (Fin 2))) ≤
      volume.real (Aδ : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [hvol_A, hvol_Aδ, hvol_B]; linarith [mul_le_mul_of_nonneg_left hint_le hrδ_pos.le]
  change volume.real (A : Set (EuclideanSpace ℝ (Fin 2))) / A.projArea e₁ ≤
    volume.real (Aδ : Set (EuclideanSpace ℝ (Fin 2))) / Aδ.projArea e₁
  rw [hA_proj, hAδ_proj, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity)]
  linarith

/-- Monotonicity of the area-to-projection ratio under $L_p$-addition of a horizontal segment: for
$1 < p \le 2$, any planar $L_p$-zonoid $A$, and any $\delta \ge 0$, setting
$A_\delta = A \oplus_p [-\delta e_1, \delta e_1]$ gives
$|A| / |P_{\mathbb{R} e_1} A| \le |A_\delta| / |P_{\mathbb{R} e_1} A_\delta|$. -/
theorem horizontal_segment_planar_section {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2)
    {A : ConvexBody (EuclideanSpace ℝ (Fin 2))} (hA : IsLpZonoid p A) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume.real (A : Set (EuclideanSpace ℝ (Fin 2))) / A.projArea e₁ ≤
      volume.real ((A.lpMinkowskiSum (one_le_ennrealOfReal hp.le)
          (ConvexBody.symmSegment (δ • e₀)) hA.zero_mem (zero_mem_symmSegment (δ • e₀)) :
        ConvexBody (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) /
      (A.lpMinkowskiSum (one_le_ennrealOfReal hp.le) (ConvexBody.symmSegment (δ • e₀))
        hA.zero_mem (zero_mem_symmSegment (δ • e₀))).projArea e₁ := by
  let Aδ : ConvexBody (EuclideanSpace ℝ (Fin 2)) := A.lpMinkowskiSum (one_le_ennrealOfReal hp.le)
    (ConvexBody.symmSegment (δ • e₀)) hA.zero_mem (zero_mem_symmSegment (δ • e₀))
  set c : ℝ := A.innerSupportFun e₀
  have hc_nn : 0 ≤ c := by simpa [c] using A.inner_le_innerSupportFun e₀ hA.zero_mem
  rcases hc_nn.eq_or_lt with hc0 | hc_pos
  · have hproj0 : A.projArea e₁ = 0 := by
      rw [projArea_e1_eq_two_mul_innerSupportFun_e0 A hA.neg_eq,
        show A.innerSupportFun e₀ = c from rfl, ← hc0, mul_zero]
    rw [volume_real_eq_zero_of_projArea_e1_eq_zero A hproj0, zero_div]
    exact div_nonneg measureReal_nonneg (ConvexBody.projArea_nonneg _ _)
  · let A₁ : ConvexBody (EuclideanSpace ℝ (Fin 2)) := c⁻¹ • A
    have hA₁ : IsLpZonoid p A₁ := hA.smul c⁻¹
    have hA₁_e₀ : A₁.innerSupportFun e₀ = 1 := by
      dsimp only [A₁]; rw [ConvexBody.innerSupportFun_smul (inv_nonneg.mpr hc_pos.le),
        show A.innerSupportFun e₀ = c from rfl, inv_mul_cancel₀ hc_pos.ne']
    set δ₁ : ℝ := δ / c
    have hδ₁_nn : 0 ≤ δ₁ := div_nonneg hδ hc_pos.le
    let A₁δ : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
      A₁.lpMinkowskiSum (one_le_ennrealOfReal hp.le)
        (ConvexBody.symmSegment (δ₁ • e₀)) hA₁.zero_mem (zero_mem_symmSegment (δ₁ • e₀))
    have hnorm_ineq := horizontal_segment_planar_section_normalized hp hp2 hA₁ hA₁_e₀ hδ₁_nn
    have hA_eq : A = c • A₁ := by ext x; simp [A₁, smul_smul, mul_inv_cancel₀ hc_pos.ne']
    have hseg_smul : c • ConvexBody.symmSegment (δ₁ • e₀) = ConvexBody.symmSegment (δ • e₀) := by
      apply ConvexBody.eq_iff_supportFun_eq.mpr; ext φ
      rw [((InnerProductSpace.toDual ℝ _).apply_symm_apply φ).symm,
        ← ConvexBody.innerSupportFun_eq_supportFun_toDual,
        ← ConvexBody.innerSupportFun_eq_supportFun_toDual,
        ConvexBody.innerSupportFun_smul hc_pos.le, ConvexBody.innerSupportFun_symmSegment,
        ConvexBody.innerSupportFun_symmSegment, real_inner_smul_left, real_inner_smul_left,
        abs_mul, abs_mul, abs_of_nonneg hδ₁_nn, abs_of_nonneg hδ]
      dsimp only [δ₁]; field_simp [hc_pos.ne']
    have hAδ_eq : Aδ = c • A₁δ := by
      apply SetLike.coe_injective; dsimp only [Aδ, A₁δ]
      rw [ConvexBody.coe_smul, ConvexBody.coe_lpMinkowskiSum, ConvexBody.coe_lpMinkowskiSum,
        ← Convex.lpMinkowskiSum_smul (one_le_ennrealOfReal hp.le) A₁.isCompact.isBounded
          hA₁.zero_mem (ConvexBody.symmSegment (δ₁ • e₀)).isCompact.isBounded
          (zero_mem_symmSegment (δ₁ • e₀)) hc_pos.le,
        ← ConvexBody.coe_smul, ← hA_eq, ← ConvexBody.coe_smul, hseg_smul]
    have hscale : ∀ K : ConvexBody (EuclideanSpace ℝ (Fin 2)),
        volume.real ((c • K : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) / (c • K).projArea e₁ =
          c * (volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) / K.projArea e₁) := fun K ↦ by
      rw [volume_real_smul_finTwo, projArea_smul_left_finTwo, abs_of_pos hc_pos]
      by_cases hpK : K.projArea e₁ = 0
      · rw [hpK, mul_zero, div_zero, div_zero, mul_zero]
      · field_simp [hc_pos.ne', hpK]
    change volume.real (A : Set (EuclideanSpace ℝ (Fin 2))) / A.projArea e₁ ≤
      volume.real (Aδ : Set (EuclideanSpace ℝ (Fin 2))) / Aδ.projArea e₁
    rw [hA_eq, hAδ_eq, hscale A₁, hscale A₁δ]
    exact mul_le_mul_of_nonneg_left hnorm_ineq hc_pos.le

/-- Non-vacuity witness for `horizontal_segment_planar_section` on the non-degenerate planar
$L_2$-zonotope `lpZonotope ![e₀, e₁]` (the planar unit disk) with `δ = 1`. -/
theorem horizontal_segment_planar_section_witness :
    let A := lpZonotope (by norm_num : (1 : ℝ) ≤ 2) ![e₀, e₁]
    IsLpZonoid 2 A ∧ A.innerSupportFun e₀ = 1 ∧ 0 < A.projArea e₁ ∧
      volume.real (A : Set (EuclideanSpace ℝ (Fin 2))) / A.projArea e₁ ≤
        volume.real ((A.lpMinkowskiSum (one_le_ennrealOfReal (by norm_num : (1 : ℝ) ≤ 2))
            (ConvexBody.symmSegment ((1 : ℝ) • e₀))
            (zero_mem_lpZonotope _ _) (zero_mem_symmSegment _) :
          ConvexBody (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) /
        (A.lpMinkowskiSum (one_le_ennrealOfReal (by norm_num : (1 : ℝ) ≤ 2))
          (ConvexBody.symmSegment ((1 : ℝ) • e₀))
          (zero_mem_lpZonotope _ _) (zero_mem_symmSegment _)).projArea e₁ := by
  let A := lpZonotope (by norm_num : (1 : ℝ) ≤ 2) ![e₀, e₁]
  have hA : IsLpZonoid 2 A := (isLpZonotope_lpZonotope _ _).isLpZonoid
  have he₀ : A.innerSupportFun e₀ = 1 := by
    dsimp only [A]; rw [innerSupportFun_lpZonotope, Fin.sum_univ_two]; simp
  have hproj : 0 < A.projArea e₁ := by
    rw [projArea_e1_eq_two_of_innerSupportFun_e0 A hA.neg_eq he₀]; norm_num
  exact ⟨hA, he₀, hproj, horizontal_segment_planar_section (by norm_num) le_rfl hA zero_le_one⟩

end Papers.arxiv_2608_24081
