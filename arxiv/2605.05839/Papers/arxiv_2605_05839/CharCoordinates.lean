module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to the characteristic problem for the ultrahyperbolic equation",
   arXiv:2605.05839, https://arxiv.org/abs/2605.05839. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_05839.Defs

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Coordinate Isometries and Jacobian Identities

This module establishes the linear isometry equivalences and measure-preserving coordinate changes
between `(t, s, \overline{x}, \overline{y})`, `InitSpace`, `SpaceX d × SpaceY n`, and `Spacetime`
from `arXiv:2605.05839`, including the Jacobian factor $2$ for $x_0 = t + s$, $y_0 = t - s$ and
the a.e. nonvanishing of the $\lambda$-coordinate on $\mathbb{R}^{N+1}$.

## Main declarations

- `Papers.arxiv_2605_05839.spacetimeProdLIE`, `Papers.arxiv_2605_05839.mkCharLIE`,
  `Papers.arxiv_2605_05839.mkInitLIE`, `Papers.arxiv_2605_05839.charToSpacetimeCLE`:
  linear isometries and continuous linear equivalence `charToSpacetimeCLE`.
- `Papers.arxiv_2605_05839.measurePreserving_charToSpacetime`,
  `Papers.arxiv_2605_05839.integral_spacetime_eq_two_mul_char`,
  `Papers.arxiv_2605_05839.integrable_charToSpacetime_comp_iff`: change of variables
  $dx\,dy = 2\,dt\,ds\,d\overline{x}\,d\overline{y}$.
- `Papers.arxiv_2605_05839.ae_initS_ne_zero`: $\lambda \neq 0$ almost everywhere in
  $\mathbb{R}^{N+1}$.

## Source correspondence

- `char-asymp-engout.tex` (`arXiv:2605.05839`):
  - Coordinate change $x_0 = t + s$, $y_0 = t - s$ and `\label{uv}` (lines 146–169).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_05839

open Complex Filter Function InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### Component linearity and continuity lemmas -/

theorem initS_add {d n : ℕ} (w₁ w₂ : InitSpace d n) :
    initS (w₁ + w₂) = initS w₁ + initS w₂ := by simp [initS_def]

theorem initS_smul {d n : ℕ} (r : ℝ) (w : InitSpace d n) :
    initS (r • w) = r * initS w := by simp [initS_def]

theorem initBarX_add {d n : ℕ} (w₁ w₂ : InitSpace d n) :
    initBarX (w₁ + w₂) = initBarX w₁ + initBarX w₂ := by ext i; simp [initBarX_def]

theorem initBarX_smul {d n : ℕ} (r : ℝ) (w : InitSpace d n) :
    initBarX (r • w) = r • initBarX w := by ext i; simp [initBarX_def]

theorem initBarY_add {d n : ℕ} (w₁ w₂ : InitSpace d n) :
    initBarY (w₁ + w₂) = initBarY w₁ + initBarY w₂ := by ext j; simp [initBarY_def]

theorem initBarY_smul {d n : ℕ} (r : ℝ) (w : InitSpace d n) :
    initBarY (r • w) = r • initBarY w := by ext j; simp [initBarY_def]

theorem continuous_initS {d n : ℕ} : Continuous (initS (d := d) (n := n)) := by
  rw [show initS (d := d) (n := n) = fun w ↦ w.ofLp (Fin.castAdd (d + n) 0) from funext initS_def]
  exact (continuous_apply (Fin.castAdd (d + n) 0)).comp (PiLp.continuous_ofLp 2 _)

theorem continuous_initBarX {d n : ℕ} : Continuous (initBarX (d := d) (n := n)) := by
  rw [show initBarX (d := d) (n := n) =
      fun w ↦ WithLp.toLp 2 (fun i ↦ w.ofLp (Fin.natAdd 1 (Fin.castAdd n i))) from
    funext initBarX_def]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    (continuous_apply (Fin.natAdd 1 (Fin.castAdd n i))).comp (PiLp.continuous_ofLp 2 _))

theorem continuous_initBarY {d n : ℕ} : Continuous (initBarY (d := d) (n := n)) := by
  rw [show initBarY (d := d) (n := n) =
      fun w ↦ WithLp.toLp 2 (fun j ↦ w.ofLp (Fin.natAdd 1 (Fin.natAdd d j))) from
    funext initBarY_def]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
    (continuous_apply (Fin.natAdd 1 (Fin.natAdd d j))).comp (PiLp.continuous_ofLp 2 _))

theorem mkInit_add_coords {d n : ℕ} (s₁ s₂ : ℝ) (x₁ x₂ : BarX d) (y₁ y₂ : BarY n) :
    mkInit (s₁ + s₂) (x₁ + x₂) (y₁ + y₂) = mkInit s₁ x₁ y₁ + mkInit s₂ x₂ y₂ := by
  rw [← mkInit_eta (mkInit s₁ x₁ y₁ + mkInit s₂ x₂ y₂), initS_add, initBarX_add, initBarY_add]
  simp

theorem mkInit_smul_coords {d n : ℕ} (r s : ℝ) (x : BarX d) (y : BarY n) :
    mkInit (r * s) (r • x) (r • y) = r • mkInit s x y := by
  rw [← mkInit_eta (r • mkInit s x y), initS_smul, initBarX_smul, initBarY_smul]; simp

theorem mkChar_add {d n : ℕ} (t₁ t₂ : ℝ) (w₁ w₂ : InitSpace d n) :
    mkChar (t₁ + t₂) (w₁ + w₂) = mkChar t₁ w₁ + mkChar t₂ w₂ := by
  simp only [mkChar_def, initS_add, initBarX_add, initBarY_add]
  ext k; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
  · fin_cases a <;> simp
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) b <;> simp

theorem mkChar_smul {d n : ℕ} (r t : ℝ) (w : InitSpace d n) :
    mkChar (r * t) (r • w) = r • mkChar t w := by
  simp only [mkChar_def, initS_smul, initBarX_smul, initBarY_smul]
  ext k; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
  · fin_cases a <;> simp
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) b <;> simp

theorem charT_add {d n : ℕ} (q₁ q₂ : CharSpacetime d n) :
    charT (q₁ + q₂) = charT q₁ + charT q₂ := by simp [charT_def]

theorem charT_smul {d n : ℕ} (r : ℝ) (q : CharSpacetime d n) :
    charT (r • q) = r * charT q := by simp [charT_def]

theorem charS_add {d n : ℕ} (q₁ q₂ : CharSpacetime d n) :
    charS (q₁ + q₂) = charS q₁ + charS q₂ := by simp [charS_def]

theorem charS_smul {d n : ℕ} (r : ℝ) (q : CharSpacetime d n) :
    charS (r • q) = r * charS q := by simp [charS_def]

theorem charSlice_add {d n : ℕ} (q₁ q₂ : CharSpacetime d n) :
    charSlice (q₁ + q₂) = charSlice q₁ + charSlice q₂ := by
  conv_lhs => rw [← mkChar_charT_charSlice q₁, ← mkChar_charT_charSlice q₂, ← mkChar_add]
  simp

theorem charSlice_smul {d n : ℕ} (r : ℝ) (q : CharSpacetime d n) :
    charSlice (r • q) = r • charSlice q := by
  conv_lhs => rw [← mkChar_charT_charSlice q, ← mkChar_smul]
  simp

theorem charBarX_eq_initBarX_charSlice {d n : ℕ} (q : CharSpacetime d n) :
    charBarX q = initBarX (charSlice q) := by
  conv_lhs => rw [← mkChar_charT_charSlice q, charBarX_mkChar]

theorem charBarY_eq_initBarY_charSlice {d n : ℕ} (q : CharSpacetime d n) :
    charBarY q = initBarY (charSlice q) := by
  conv_lhs => rw [← mkChar_charT_charSlice q, charBarY_mkChar]

theorem charBarX_add {d n : ℕ} (q₁ q₂ : CharSpacetime d n) :
    charBarX (q₁ + q₂) = charBarX q₁ + charBarX q₂ := by
  simp [charBarX_eq_initBarX_charSlice, charSlice_add, initBarX_add]

theorem charBarX_smul {d n : ℕ} (r : ℝ) (q : CharSpacetime d n) :
    charBarX (r • q) = r • charBarX q := by
  simp [charBarX_eq_initBarX_charSlice, charSlice_smul, initBarX_smul]

theorem charBarY_add {d n : ℕ} (q₁ q₂ : CharSpacetime d n) :
    charBarY (q₁ + q₂) = charBarY q₁ + charBarY q₂ := by
  simp [charBarY_eq_initBarY_charSlice, charSlice_add, initBarY_add]

theorem charBarY_smul {d n : ℕ} (r : ℝ) (q : CharSpacetime d n) :
    charBarY (r • q) = r • charBarY q := by
  simp [charBarY_eq_initBarY_charSlice, charSlice_smul, initBarY_smul]

theorem consCoords_add {m : ℕ} (a₁ a₂ : ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin m)) :
    consCoords (a₁ + a₂) (x₁ + x₂) = consCoords a₁ x₁ + consCoords a₂ x₂ := by
  rw [← consCoords_headCoord_tailCoords (consCoords a₁ x₁ + consCoords a₂ x₂)]; simp

theorem consCoords_smul {m : ℕ} (r a : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    consCoords (r * a) (r • x) = r • consCoords a x := by
  rw [← consCoords_headCoord_tailCoords (r • consCoords a x)]; simp

/-! ### Linear isometries and Jacobian factor 2 -/

/-- Linear isometry equivalence between `Spacetime d n` and `WithLp 2 (SpaceX d × SpaceY n)`. -/
def spacetimeProdLIE (d n : ℕ) :
    Spacetime d n ≃ₗᵢ[ℝ] WithLp 2 (SpaceX d × SpaceY n) where
  toFun z := WithLp.toLp 2 (fstX z, sndY z)
  invFun p := mkXY p.ofLp.1 p.ofLp.2
  left_inv z := mkXY_fstX_sndY z
  right_inv p := by apply WithLp.ofLp_injective 2; ext : 1 <;> simp
  map_add' z w := by apply WithLp.ofLp_injective 2; ext : 1 <;> simp
  map_smul' r z := by apply WithLp.ofLp_injective 2; ext : 1 <;> simp
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      norm_sq_spacetime_eq]; rfl

@[simp]
theorem spacetimeProdLIE_apply {d n : ℕ} (z : Spacetime d n) :
    spacetimeProdLIE d n z = WithLp.toLp 2 (fstX z, sndY z) := by rfl

@[simp]
theorem spacetimeProdLIE_symm_apply {d n : ℕ} (p : WithLp 2 (SpaceX d × SpaceY n)) :
    (spacetimeProdLIE d n).symm p = mkXY p.ofLp.1 p.ofLp.2 := by rfl

theorem measurePreserving_mkXY (d n : ℕ) :
    MeasurePreserving (fun p : SpaceX d × SpaceY n ↦ mkXY p.1 p.2) volume volume :=
  (spacetimeProdLIE d n).symm.measurePreserving.comp
    (WithLp.volume_preserving_toLp (U := SpaceX d) (V := SpaceY n))

/-- Linear isometry equivalence between `WithLp 2 (ℝ × InitSpace d n)` and `CharSpacetime d n`. -/
def mkCharLIE (d n : ℕ) :
    WithLp 2 (ℝ × InitSpace d n) ≃ₗᵢ[ℝ] CharSpacetime d n where
  toFun p := mkChar p.ofLp.1 p.ofLp.2
  invFun q := WithLp.toLp 2 (charT q, charSlice q)
  left_inv p := by apply WithLp.ofLp_injective 2; ext : 1 <;> simp
  right_inv q := mkChar_charT_charSlice q
  map_add' p₁ p₂ := by
    simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add]
    exact mkChar_add p₁.ofLp.1 p₂.ofLp.1 p₁.ofLp.2 p₂.ofLp.2
  map_smul' r p := by
    simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
    exact mkChar_smul r p.ofLp.1 p.ofLp.2
  norm_map' p := by
    change ‖mkChar p.ofLp.1 p.ofLp.2‖ = ‖p‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_add, Fin.sum_univ_two, norm_sq_initSpace_eq]
    simp only [mkChar_def, Fin.sum_univ_add, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    simp only [Fin.append_left, Fin.append_right, Matrix.cons_val_zero, Matrix.cons_val_one]
    change p.ofLp.1 ^ 2 + initS p.ofLp.2 ^ 2 +
        (∑ x, (initBarX p.ofLp.2).ofLp x ^ 2 + ∑ x, (initBarY p.ofLp.2).ofLp x ^ 2) =
      p.ofLp.1 ^ 2 + (initS p.ofLp.2 ^ 2 +
        ∑ x, (initBarX p.ofLp.2).ofLp x ^ 2 + ∑ x, (initBarY p.ofLp.2).ofLp x ^ 2)
    ring

@[simp]
theorem mkCharLIE_apply {d n : ℕ} (p : WithLp 2 (ℝ × InitSpace d n)) :
    mkCharLIE d n p = mkChar p.ofLp.1 p.ofLp.2 := by rfl

@[simp]
theorem mkCharLIE_symm_apply {d n : ℕ} (q : CharSpacetime d n) :
    (mkCharLIE d n).symm q = WithLp.toLp 2 (charT q, charSlice q) := by rfl

theorem norm_sq_charSpacetime_eq {d n : ℕ} (q : CharSpacetime d n) :
    ‖q‖ ^ 2 = charT q ^ 2 + ‖charSlice q‖ ^ 2 := by
  have h := (mkCharLIE d n).norm_map (WithLp.toLp 2 (charT q, charSlice q))
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2] at h
  have hq : (mkCharLIE d n) (WithLp.toLp 2 (charT q, charSlice q)) = q := mkChar_charT_charSlice q
  rw [hq] at h; simpa [Real.norm_eq_abs, sq_abs] using h

theorem measurePreserving_mkChar (d n : ℕ) :
    MeasurePreserving (fun p : ℝ × InitSpace d n ↦ mkChar p.1 p.2) volume volume :=
  (mkCharLIE d n).measurePreserving.comp
    (WithLp.volume_preserving_toLp (U := ℝ) (V := InitSpace d n))

theorem measurePreserving_charSplit (d n : ℕ) :
    MeasurePreserving (fun q : CharSpacetime d n ↦ (charT q, charSlice q)) volume volume :=
  (WithLp.volume_preserving_ofLp (U := ℝ) (V := InitSpace d n)).comp
    (mkCharLIE d n).symm.measurePreserving

/-- Linear isometry equivalence splitting `InitSpace d n` into `(s, xBar, yBar)`. -/
def mkInitLIE (d n : ℕ) :
    WithLp 2 (ℝ × WithLp 2 (BarX d × BarY n)) ≃ₗᵢ[ℝ] InitSpace d n where
  toFun p := mkInit p.ofLp.1 p.ofLp.2.ofLp.1 p.ofLp.2.ofLp.2
  invFun w := WithLp.toLp 2 (initS w, WithLp.toLp 2 (initBarX w, initBarY w))
  left_inv p := by
    apply WithLp.ofLp_injective 2; ext : 1
    · simp
    · apply WithLp.ofLp_injective 2; ext : 1 <;> simp
  right_inv w := mkInit_eta w
  map_add' p₁ p₂ := by
    simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add]
    exact mkInit_add_coords p₁.ofLp.1 p₂.ofLp.1 p₁.ofLp.2.ofLp.1 p₂.ofLp.2.ofLp.1
      p₁.ofLp.2.ofLp.2 p₂.ofLp.2.ofLp.2
  map_smul' r p := by
    simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
    exact mkInit_smul_coords r p.ofLp.1 p.ofLp.2.ofLp.1 p.ofLp.2.ofLp.2
  norm_map' p := by
    change ‖mkInit p.ofLp.1 p.ofLp.2.ofLp.1 p.ofLp.2.ofLp.2‖ = ‖p‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_initSpace_eq,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs, add_assoc]

@[simp]
theorem mkInitLIE_apply {d n : ℕ} (p : WithLp 2 (ℝ × WithLp 2 (BarX d × BarY n))) :
    mkInitLIE d n p = mkInit p.ofLp.1 p.ofLp.2.ofLp.1 p.ofLp.2.ofLp.2 := by rfl

@[simp]
theorem mkInitLIE_symm_apply {d n : ℕ} (w : InitSpace d n) :
    (mkInitLIE d n).symm w = WithLp.toLp 2 (initS w, WithLp.toLp 2 (initBarX w, initBarY w)) :=
  by rfl

theorem measurePreserving_mkInit (d n : ℕ) :
    MeasurePreserving (fun p : ℝ × BarX d × BarY n ↦ mkInit p.1 p.2.1 p.2.2) volume volume := by
  have h2 : MeasurePreserving
      (fun p : ℝ × BarX d × BarY n ↦ (p.1, WithLp.toLp 2 p.2)) volume volume :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod
      (WithLp.volume_preserving_toLp (U := BarX d) (V := BarY n))
  exact (mkInitLIE d n).measurePreserving.comp
    ((WithLp.volume_preserving_toLp (U := ℝ) (V := WithLp 2 (BarX d × BarY n))).comp h2)

theorem volume_initS_eq_zero (d n : ℕ) :
    volume {w : InitSpace d n | initS w = 0} = 0 := by
  have hs : MeasurableSet {w : InitSpace d n | initS w = 0} :=
    (measurableSet_singleton 0).preimage continuous_initS.measurable
  rw [← (measurePreserving_mkInit d n).measure_preimage hs.nullMeasurableSet]
  have hpre : (fun p : ℝ × BarX d × BarY n ↦ mkInit p.1 p.2.1 p.2.2) ⁻¹'
      {w : InitSpace d n | initS w = 0} = ({0} : Set ℝ) ×ˢ univ := by
    ext ⟨s, x, y⟩; simp
  rw [hpre, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

/-- The first coordinate `initS w` is nonzero almost everywhere in `InitSpace d n`. -/
theorem ae_initS_ne_zero (d n : ℕ) : ∀ᵐ w : InitSpace d n ∂volume, initS w ≠ 0 := by
  rw [ae_iff]; simpa using volume_initS_eq_zero d n

private def charToSpacetimeIso (d n : ℕ) : CharSpacetime d n ≃ₗᵢ[ℝ] Spacetime d n where
  toFun q := mkXY (consCoords ((charT q + charS q) / Real.sqrt 2) (charBarX q))
    (consCoords ((charT q - charS q) / Real.sqrt 2) (charBarY q))
  invFun z := mkChar ((headCoord (fstX z) + headCoord (sndY z)) / Real.sqrt 2)
    (mkInit ((headCoord (fstX z) - headCoord (sndY z)) / Real.sqrt 2)
      (tailCoords (fstX z)) (tailCoords (sndY z)))
  left_inv q := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h1 : ((charT q + charS q) / Real.sqrt 2 + (charT q - charS q) / Real.sqrt 2) /
        Real.sqrt 2 = charT q := by rw [← add_div, div_div, h2]; ring
    have h3 : ((charT q + charS q) / Real.sqrt 2 - (charT q - charS q) / Real.sqrt 2) /
        Real.sqrt 2 = charS q := by rw [← sub_div, div_div, h2]; ring
    simp only [fstX_mkXY, sndY_mkXY, headCoord_consCoords, tailCoords_consCoords, h1, h3,
      ← charSlice_def, mkChar_charT_charSlice]
  right_inv z := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h1 : ((headCoord (fstX z) + headCoord (sndY z)) / Real.sqrt 2 +
        (headCoord (fstX z) - headCoord (sndY z)) / Real.sqrt 2) / Real.sqrt 2 =
        headCoord (fstX z) := by rw [← add_div, div_div, h2]; ring
    have h3 : ((headCoord (fstX z) + headCoord (sndY z)) / Real.sqrt 2 -
        (headCoord (fstX z) - headCoord (sndY z)) / Real.sqrt 2) / Real.sqrt 2 =
        headCoord (sndY z) := by rw [← sub_div, div_div, h2]; ring
    simp [h1, h3]
  map_add' q₁ q₂ := by
    simp only [charT_add, charS_add, charBarX_add, charBarY_add]
    have h1 : (charT q₁ + charT q₂ + (charS q₁ + charS q₂)) / Real.sqrt 2 =
        (charT q₁ + charS q₁) / Real.sqrt 2 + (charT q₂ + charS q₂) / Real.sqrt 2 := by ring
    have h2 : (charT q₁ + charT q₂ - (charS q₁ + charS q₂)) / Real.sqrt 2 =
        (charT q₁ - charS q₁) / Real.sqrt 2 + (charT q₂ - charS q₂) / Real.sqrt 2 := by ring
    rw [h1, h2, consCoords_add, consCoords_add, mkXY_add]
  map_smul' r q := by
    simp only [RingHom.id_apply, charT_smul, charS_smul, charBarX_smul, charBarY_smul]
    have h1 : (r * charT q + r * charS q) / Real.sqrt 2 =
        r * ((charT q + charS q) / Real.sqrt 2) := by ring
    have h2 : (r * charT q - r * charS q) / Real.sqrt 2 =
        r * ((charT q - charS q) / Real.sqrt 2) := by ring
    rw [h1, h2, consCoords_smul, consCoords_smul, mkXY_smul]
  norm_map' q := by
    change ‖mkXY (consCoords ((charT q + charS q) / Real.sqrt 2) (charBarX q))
      (consCoords ((charT q - charS q) / Real.sqrt 2) (charBarY q))‖ = ‖q‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_mkXY,
      norm_sq_eq_headCoord_add_tailCoords, norm_sq_eq_headCoord_add_tailCoords,
      norm_sq_charSpacetime_eq, charSlice_def, norm_sq_initSpace_eq]
    simp only [headCoord_consCoords, tailCoords_consCoords, initS_mkInit, initBarX_mkInit,
      initBarY_mkInit, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring

/-- Continuous linear equivalence $(t, s, \overline{x}, \overline{y}) \mapsto (x, y)$ with
$x_0 = t + s$, $y_0 = t - s$. -/
def charToSpacetimeCLE (d n : ℕ) : CharSpacetime d n ≃L[ℝ] Spacetime d n :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := charToSpacetime
      invFun := spacetimeToChar
      left_inv := spacetimeToChar_charToSpacetime
      right_inv := charToSpacetime_spacetimeToChar
      map_add' := fun q₁ q₂ ↦ by
        simp only [charToSpacetime_def, charT_add, charS_add, charBarX_add, charBarY_add]
        have h1 : charT q₁ + charT q₂ + (charS q₁ + charS q₂) =
            (charT q₁ + charS q₁) + (charT q₂ + charS q₂) := by ring
        have h2 : charT q₁ + charT q₂ - (charS q₁ + charS q₂) =
            (charT q₁ - charS q₁) + (charT q₂ - charS q₂) := by ring
        rw [h1, h2, consCoords_add, consCoords_add, mkXY_add]
      map_smul' := fun r q ↦ by
        simp only [RingHom.id_apply, charToSpacetime_def, charT_smul, charS_smul, charBarX_smul,
          charBarY_smul]
        have h1 : r * charT q + r * charS q = r * (charT q + charS q) := by ring
        have h2 : r * charT q - r * charS q = r * (charT q - charS q) := by ring
        rw [h1, h2, consCoords_smul, consCoords_smul, mkXY_smul] }

@[simp]
theorem charToSpacetimeCLE_apply {d n : ℕ} (q : CharSpacetime d n) :
    charToSpacetimeCLE d n q = charToSpacetime q := by rfl

@[simp]
theorem charToSpacetimeCLE_symm_apply {d n : ℕ} (z : Spacetime d n) :
    (charToSpacetimeCLE d n).symm z = spacetimeToChar z := by rfl

/-- Measure-preserving property of `charToSpacetime` with Jacobian factor $2$:
$dx\,dy = 2\,dt\,ds\,d\overline{x}\,d\overline{y}$. -/
theorem measurePreserving_charToSpacetime (d n : ℕ) :
    MeasurePreserving (charToSpacetime (d := d) (n := n)) ((2 : ℝ≥0∞) • volume) volume := by
  let c : ℝ≥0 := ⟨(Real.sqrt 2)⁻¹, inv_nonneg.mpr (Real.sqrt_nonneg 2)⟩
  have hc_coe : (c : ℝ≥0∞) = ENNReal.ofReal ((Real.sqrt 2)⁻¹) :=
    (ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr (Real.sqrt_nonneg 2))).symm
  have hscaleR : Measure.map (fun x : ℝ ↦ Real.sqrt 2 * x) volume = c • volume := by
    rw [Real.map_volume_mul_left (Real.sqrt_ne_zero'.mpr (by norm_num)),
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), ← hc_coe]; rfl
  let eAll : (ℝ × ℝ × BarX d × BarY n) → Spacetime d n :=
    fun p ↦ charToSpacetime (mkChar p.1 (mkInit p.2.1 p.2.2.1 p.2.2.2))
  have heAll : eAll = fun p : ℝ × ℝ × BarX d × BarY n ↦
      charToSpacetimeIso d n
        (mkChar (Real.sqrt 2 * p.1) (mkInit (Real.sqrt 2 * p.2.1) p.2.2.1 p.2.2.2)) := by
    ext ⟨t, s, x, y⟩ k
    have h1 : (Real.sqrt 2 * t + Real.sqrt 2 * s) / Real.sqrt 2 = t + s := by
      rw [← mul_add, mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num))]
    have h2 : (Real.sqrt 2 * t - Real.sqrt 2 * s) / Real.sqrt 2 = t - s := by
      rw [← mul_sub, mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num))]
    have hPoint : eAll (t, s, x, y) = charToSpacetimeIso d n
        (mkChar (Real.sqrt 2 * t) (mkInit (Real.sqrt 2 * s) x y)) := by
      simp only [eAll, charToSpacetimeIso, charToSpacetime_def, LinearIsometryEquiv.coe_mk,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, charT_mkChar, charS_mkChar,
        charBarX_mkChar, charBarY_mkChar, initS_mkInit, initBarX_mkInit, initBarY_mkInit, h1, h2]
    rw [hPoint]
  have hmeas_scale3 : Measurable
      (fun p : ℝ × ℝ × BarX d × BarY n ↦ (Real.sqrt 2 * p.1, Real.sqrt 2 * p.2.1, p.2.2)) := by
    fun_prop
  have hmp_prod : MeasurePreserving
      (fun p : ℝ × ℝ × BarX d × BarY n ↦ (Real.sqrt 2 * p.1, Real.sqrt 2 * p.2.1, p.2.2))
      ((2 : ℝ≥0∞) • volume) volume := by
    refine ⟨hmeas_scale3, ?_⟩
    have hp1 : MeasurePreserving (fun x : ℝ ↦ Real.sqrt 2 * x) volume (c • volume) :=
      ⟨by fun_prop, hscaleR⟩
    have hp2 : MeasurePreserving
        (fun q : ℝ × BarX d × BarY n ↦ (Real.sqrt 2 * q.1, q.2)) volume (c • volume) := by
      refine ⟨by fun_prop, ?_⟩
      exact (hp1.prod (MeasurePreserving.id (volume : Measure (BarX d × BarY n)))).map_eq.trans
        (by rw [Measure.prod_smul_left, ← Measure.volume_eq_prod])
    have hp3 : MeasurePreserving
        (fun p : ℝ × ℝ × BarX d × BarY n ↦ (Real.sqrt 2 * p.1, Real.sqrt 2 * p.2.1, p.2.2))
        volume ((c • (volume : Measure ℝ)).prod (c • volume)) :=
      hp1.prod hp2
    rw [Measure.map_smul, hp3.map_eq, Measure.prod_smul_left, Measure.prod_smul_right,
      ← Measure.volume_eq_prod]
    · change (2 : ℝ≥0) • c • c • volume = volume
      rw [smul_smul, smul_smul]
      have hc2 : (2 : ℝ≥0) * c * c = 1 := Subtype.ext (by
        change 2 * (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1
        rw [mul_assoc, ← mul_inv, Real.mul_self_sqrt (by norm_num),
          mul_inv_cancel₀ (by norm_num)])
      rw [hc2, one_smul]
    · exact hmeas_scale3.aemeasurable
  have hmp_mk : MeasurePreserving
      (fun p : ℝ × ℝ × BarX d × BarY n ↦ mkChar p.1 (mkInit p.2.1 p.2.2.1 p.2.2.2))
      volume volume :=
    (measurePreserving_mkChar d n).comp
      ((MeasurePreserving.id (volume : Measure ℝ)).prod (measurePreserving_mkInit d n))
  have hmp_eAll : MeasurePreserving eAll ((2 : ℝ≥0∞) • volume) volume := by
    rw [heAll]; exact (charToSpacetimeIso d n).measurePreserving.comp (hmp_mk.comp hmp_prod)
  have hbase : MeasurePreserving
      (fun q : CharSpacetime d n ↦
        (charT q, initS (charSlice q), initBarX (charSlice q), initBarY (charSlice q)))
      volume volume := by
    have hinit_inv : MeasurePreserving
        (fun w : InitSpace d n ↦ (initS w, initBarX w, initBarY w)) volume volume := by
      have h1 : MeasurePreserving
          (fun p : ℝ × WithLp 2 (BarX d × BarY n) ↦ (p.1, p.2.ofLp)) volume volume :=
        (MeasurePreserving.id (volume : Measure ℝ)).prod
          (WithLp.volume_preserving_ofLp (U := BarX d) (V := BarY n))
      exact h1.comp ((WithLp.volume_preserving_ofLp (U := ℝ)
        (V := WithLp 2 (BarX d × BarY n))).comp (mkInitLIE d n).symm.measurePreserving)
    exact ((MeasurePreserving.id (volume : Measure ℝ)).prod hinit_inv).comp
      (measurePreserving_charSplit d n)
  have hmp_inv : MeasurePreserving
      (fun q : CharSpacetime d n ↦
        (charT q, initS (charSlice q), initBarX (charSlice q), initBarY (charSlice q)))
      ((2 : ℝ≥0∞) • volume) ((2 : ℝ≥0∞) • volume) :=
    ⟨hbase.measurable,
      by rw [Measure.map_smul, hbase.map_eq]; exact hbase.measurable.aemeasurable⟩
  have hcomp : charToSpacetime (d := d) (n := n) =
      eAll ∘ fun q ↦
        (charT q, initS (charSlice q), initBarX (charSlice q), initBarY (charSlice q)) := by
    ext q k; simp [eAll]
  rw [hcomp]; exact hmp_eAll.comp hmp_inv

/-- Integration change of variables $\int_{\mathbb{R}^{N+2}} G(x, y)\,dx\,dy =
2 \int_{\mathbb{R}^{N+2}} G(x(t, s), y(t, s))\,dt\,ds\,d\overline{x}\,d\overline{y}$. -/
theorem integral_spacetime_eq_two_mul_char {d n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (G : Spacetime d n → F) :
    ∫ z : Spacetime d n, G z = (2 : ℝ) • ∫ q : CharSpacetime d n, G (charToSpacetime q) := by
  let e : CharSpacetime d n ≃ᵐ Spacetime d n :=
    (charToSpacetimeCLE d n).toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e ((2 : ℝ≥0∞) • volume) volume :=
    measurePreserving_charToSpacetime d n
  rw [← hmp.integral_comp e.measurableEmbedding, integral_smul_measure, ENNReal.toReal_ofNat]
  rfl

/-- Integrability equivalence under `charToSpacetime`. -/
theorem integrable_charToSpacetime_comp_iff {d n : ℕ} {F : Type*}
    [NormedAddCommGroup F] {G : Spacetime d n → F} :
    Integrable (fun q : CharSpacetime d n ↦ G (charToSpacetime q)) volume ↔
      Integrable G volume := by
  let e : CharSpacetime d n ≃ᵐ Spacetime d n :=
    (charToSpacetimeCLE d n).toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e ((2 : ℝ≥0∞) • volume) volume :=
    measurePreserving_charToSpacetime d n
  rw [← hmp.integrable_comp_emb e.measurableEmbedding,
    integrable_smul_measure (by norm_num) ENNReal.ofNat_ne_top]; rfl

end Papers.arxiv_2605_05839

end
