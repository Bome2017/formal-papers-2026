module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loris Arnold, "Uniform Kreiss boundedness
   does not imply strong Cesàro boundedness", arXiv:2609.29679v1,
   https://arxiv.org/abs/2609.29679v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.BoxIntegral.UnitPartition
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Group.Circle

import PaperLib.Analysis.BoxIntegral.Functoriality
import PaperLib.Analysis.BoxIntegral.Hierarchy
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Torus Haar Measure, Riemann Integrability, and Unimodular Phase Selection

This module formalizes the harmonic-analytic and Riemann-integration infrastructure on the
multiplicative torus $\mathbb{T}^d = \mathrm{Fin}\, d \to \mathrm{Circle}$ together with the
unimodular phase-selection lemma and its complete proof in Lean with standard Lean axioms.

## Main declarations

- **Normalized Haar measure on $\mathbb{T}^d$**: `torusHaar`, `torusHaar_eq_pi`,
  `measurePreserving_mul_left_torusHaar`, `signToCircle`,
  `measurePreserving_signToCircle_mul_torusHaar`, `measurePreserving_perm_torusHaar`.
- **Unit box parametrization and genuine Riemann integrability on $\mathbb{T}^d$**:
  `torusUnitBox`, `torusParam`, `bijOn_torusParam_torusUnitBox`,
  `measurePreserving_torusParam_torusUnitBox`, `map_torusParam_restrict_torusUnitBox`,
  `IsTorusRiemannIntegrable`, `isTorusRiemannIntegrable_of_bounded_ae_continuous`,
  `exists_norm_le_of_isTorusRiemannIntegrable`,
  `eventually_darboux_oscillation_le_of_isTorusRiemannIntegrable`,
  `exists_darboux_oscillation_le_of_isTorusRiemannIntegrable`,
  `IsTorusRiemannIntegrable.integrable_torusHaar`, `IsTorusRiemannIntegrable.hasIntegral_torusHaar`,
  `IsTorusRiemannIntegrable.integral_eq_integral_torusHaar`,
  `IsTorusRiemannIntegrable.darboux_lower_le_integral_comp_clm`,
  `IsTorusRiemannIntegrable.integral_comp_clm_le_darboux_upper`.
- **Unimodular phase selection and moment interpolation**: `phaseSelectionConstant`,
  `phaseSelectionMap`, `measurable_phaseSelectionMap`, `torusHaar_phaseSum_eq_zero`,
  `integral_phaseSelectionMap_mul_coord`, `integral_norm_coordSum_sq`,
  `integral_norm_coordSum_pow_four`, `one_div_sqrt_two_mul_le_phaseSelectionConstant`,
  `phaseSelectionConstant_pos`, `isTorusRiemannIntegrable_phaseSelectionMap_mul_coord`,
  `exists_phase_selection`.

## Source correspondence

Corresponds to `strong_Kreiss_does_not_imply_uniformly_Kreiss.tex`:
- Lemma 2 (`\label{lem:phase-selection}`, `\eqref{eq:phase-Fourier}`, `\eqref{eq:cd-lower}`):
  `exists_phase_selection`, `integral_phaseSelectionMap_mul_coord`,
  `one_div_sqrt_two_mul_le_phaseSelectionConstant`,
  `isTorusRiemannIntegrable_phaseSelectionMap_mul_coord`.
- Appendix B (`Proof of Lemma 2`, `\eqref{eq:cd-formula}`): `phaseSelectionConstant`,
  `phaseSelectionMap`, `torusHaar_phaseSum_eq_zero`, `integral_norm_coordSum_sq`,
  `integral_norm_coordSum_pow_four`, `isTorusRiemannIntegrable_of_bounded_ae_continuous`.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_29679

/-! ### Normalized Haar measure on $\mathbb{T}^d = \mathrm{Fin}\, d \to \mathrm{Circle}$ -/

private noncomputable abbrev circleHaar : Measure Circle :=
  Measure.haarMeasure (⊤ : PositiveCompacts Circle)

private instance instIsHaarMeasureCircleHaar : Measure.IsHaarMeasure circleHaar :=
  Measure.isHaarMeasure_haarMeasure ⊤

private instance instIsProbabilityMeasureCircleHaar : IsProbabilityMeasure circleHaar :=
  ⟨by rw [← PositiveCompacts.coe_top]; exact Measure.haarMeasure_self⟩

/-- Normalized Haar probability measure $m_d$ on $\mathbb{T}^d = \mathrm{Fin}\, d \to
\mathrm{Circle}$. -/
noncomputable def torusHaar (d : ℕ) : Measure (Fin d → Circle) :=
  Measure.haarMeasure (⊤ : PositiveCompacts (Fin d → Circle))

/-- Definitional formula for `torusHaar`. -/
theorem torusHaar_def (d : ℕ) :
    torusHaar d = Measure.haarMeasure (⊤ : PositiveCompacts (Fin d → Circle)) := by rfl

/-- `torusHaar d` is a left-invariant Haar measure on the compact group `Fin d → Circle`. -/
instance instIsHaarMeasureTorusHaar (d : ℕ) : Measure.IsHaarMeasure (torusHaar d) := by
  rw [torusHaar_def]; infer_instance

/-- `torusHaar d` is normalized to have total mass $1$. -/
instance instIsProbabilityMeasureTorusHaar (d : ℕ) : IsProbabilityMeasure (torusHaar d) :=
  ⟨by rw [torusHaar_def, ← PositiveCompacts.coe_top]; exact Measure.haarMeasure_self⟩

/-- Evaluation of `torusHaar d` on `Set.univ` equals `1`. -/
@[grind =]
theorem torusHaar_univ (d : ℕ) : torusHaar d Set.univ = 1 := measure_univ

/-- Uniqueness identification of `torusHaar d` with the product of normalized Haar measures on the
`Circle` factors. -/
theorem torusHaar_eq_pi (d : ℕ) :
    torusHaar d =
      Measure.pi fun _ : Fin d ↦ Measure.haarMeasure (⊤ : PositiveCompacts Circle) := by
  let μ : Measure (Fin d → Circle) := Measure.pi fun _ : Fin d ↦ circleHaar
  have hsmul : μ = Measure.haarScalarFactor μ (torusHaar d) • torusHaar d :=
    Measure.isMulLeftInvariant_eq_smul μ (torusHaar d)
  have h_univ : Measure.haarScalarFactor μ (torusHaar d) = 1 := ENNReal.coe_eq_one.mp (by
    simpa [μ, smul_apply, smul_eq_mul] using
      (congr_arg (fun ν : Measure (Fin d → Circle) ↦ ν Set.univ) hsmul).symm)
  change torusHaar d = μ; rw [hsmul, h_univ, one_smul]

private lemma measurePreserving_cons_torusHaar (m : ℕ) :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Circle) 0).symm
      (circleHaar.prod (torusHaar m)) (torusHaar (m + 1)) := by
  rw [torusHaar_eq_pi (m + 1), torusHaar_eq_pi m]
  exact (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ circleHaar) 0).symm

/-- Coordinatewise left multiplication by `u : Fin d → Circle` preserves `torusHaar d`. -/
theorem measurePreserving_mul_left_torusHaar (d : ℕ) (u : Fin d → Circle) :
    MeasurePreserving (fun (w : Fin d → Circle) j ↦ u j * w j) (torusHaar d) (torusHaar d) :=
  measurePreserving_mul_left (torusHaar d) u

/-- Bochner integrals over `torusHaar d` are invariant under coordinatewise multiplication by
`u : Fin d → Circle`. -/
theorem integral_mul_left_torusHaar {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Fin d → Circle) (f : (Fin d → Circle) → E) :
    (∫ w, f (fun j ↦ u j * w j) ∂torusHaar d) = ∫ w, f w ∂torusHaar d :=
  integral_mul_left_eq_self f u

/-- Coordinatewise lift of a sign vector `ε : Fin d → ℝ` into `Fin d → Circle`, mapping `1` to `1`
and all other values (in particular `-1`) to `-1`. -/
noncomputable def signToCircle {d : ℕ} (ε : Fin d → ℝ) : Fin d → Circle :=
  fun j ↦ if ε j = 1 then 1 else -1

/-- Definitional formula for `signToCircle`. -/
theorem signToCircle_def {d : ℕ} (ε : Fin d → ℝ) :
    signToCircle ε = fun j ↦ if ε j = 1 then 1 else -1 := by rfl

/-- Coordinate evaluation of `signToCircle`. -/
@[simp, grind =]
theorem signToCircle_apply {d : ℕ} (ε : Fin d → ℝ) (j : Fin d) :
    signToCircle ε j = if ε j = 1 then 1 else -1 := by rfl

/-- When `ε j ∈ {-1, 1}`, the coercion of `signToCircle ε j` to `ℂ` equals `(ε j : ℂ)`. -/
theorem coe_signToCircle_of_mem {d : ℕ} {ε : Fin d → ℝ} {j : Fin d}
    (hε : ε j = -1 ∨ ε j = 1) : ((signToCircle ε j : Circle) : ℂ) = (ε j : ℂ) := by
  rw [signToCircle_apply]; rcases hε with hneg | hpos
  · rw [hneg]; norm_num
  · rw [hpos]; simp

/-- Every coordinate of `signToCircle ε` is an involution in `Circle`. -/
@[grind =]
theorem signToCircle_mul_self {d : ℕ} (ε : Fin d → ℝ) (j : Fin d) :
    signToCircle ε j * signToCircle ε j = 1 := by
  apply Circle.ext; rw [signToCircle_apply]; split_ifs <;> simp

/-- Multiplying `Fin d → Circle` by `signToCircle ε` is an involution. -/
theorem signToCircle_mul_involutive {d : ℕ} (ε : Fin d → ℝ) (w : Fin d → Circle) :
    (fun j ↦ signToCircle ε j * (signToCircle ε j * w j)) = w := by
  ext j; rw [← mul_assoc, signToCircle_mul_self, one_mul]

/-- Coordinatewise sign-flip by `signToCircle ε` preserves `torusHaar d`. -/
theorem measurePreserving_signToCircle_mul_torusHaar {d : ℕ} (ε : Fin d → ℝ) :
    MeasurePreserving (fun (w : Fin d → Circle) j ↦ signToCircle ε j * w j)
      (torusHaar d) (torusHaar d) :=
  measurePreserving_mul_left_torusHaar d (signToCircle ε)

/-- Permuting coordinates of `Fin d → Circle` by `σ : Equiv.Perm (Fin d)` preserves
`torusHaar d`. -/
theorem measurePreserving_perm_torusHaar (d : ℕ) (σ : Equiv.Perm (Fin d)) :
    MeasurePreserving (fun (w : Fin d → Circle) j ↦ w (σ j)) (torusHaar d) (torusHaar d) := by
  let φ : (Fin d → Circle) →* (Fin d → Circle) :=
    { toFun := fun w j ↦ w (σ j), map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  exact φ.measurePreserving (continuous_pi fun j ↦ continuous_apply (σ j))
    (fun w ↦ ⟨fun j ↦ w (σ.symm j), funext fun j ↦ by simp [φ]⟩) rfl

/-- Bochner integrals over `torusHaar d` are invariant under coordinate permutations. -/
theorem integral_perm_torusHaar {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : Equiv.Perm (Fin d)) (f : (Fin d → Circle) → E) :
    (∫ w, f (fun j ↦ w (σ j)) ∂torusHaar d) = ∫ w, f w ∂torusHaar d := by
  let e : (Fin d → Circle) ≃ᵐ (Fin d → Circle) :=
    { toFun := fun w j ↦ w (σ j), invFun := fun w j ↦ w (σ.symm j)
      left_inv := fun w ↦ funext fun j ↦ by simp
      right_inv := fun w ↦ funext fun j ↦ by simp
      measurable_toFun := (continuous_pi fun j ↦ continuous_apply (σ j)).measurable
      measurable_invFun := (continuous_pi fun j ↦ continuous_apply (σ.symm j)).measurable }
  exact (show MeasurePreserving e (torusHaar d) (torusHaar d) from
    measurePreserving_perm_torusHaar d σ).integral_comp' f

/-! ### Unit box parametrization and measure pushforward onto $\mathbb{T}^d$ -/

/-- The half-open unit cube $(0, 1]^d$ in $\mathbb{R}^d$ as a `BoxIntegral.Box (Fin d)`. -/
def torusUnitBox (d : ℕ) : BoxIntegral.Box (Fin d) := ⟨0, 1, fun _ ↦ zero_lt_one⟩

/-- Definitional formula for `torusUnitBox`. -/
theorem torusUnitBox_def (d : ℕ) : torusUnitBox d = ⟨0, 1, fun _ ↦ zero_lt_one⟩ := by rfl

/-- Lower vertex of `torusUnitBox d`. -/
@[simp, grind =]
theorem torusUnitBox_lower (d : ℕ) : (torusUnitBox d).lower = 0 := by rfl

/-- Upper vertex of `torusUnitBox d`. -/
@[simp, grind =]
theorem torusUnitBox_upper (d : ℕ) : (torusUnitBox d).upper = 1 := by rfl

/-- Membership in `torusUnitBox d` means every coordinate lies in `(0, 1]`. -/
@[simp, grind =]
theorem mem_torusUnitBox_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ torusUnitBox d ↔ ∀ j, 0 < x j ∧ x j ≤ 1 := by simp [BoxIntegral.Box.mem_def, torusUnitBox]

/-- Membership in `Box.Icc (torusUnitBox d)` means every coordinate lies in `[0, 1]`. -/
@[simp, grind =]
theorem mem_Icc_torusUnitBox_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ BoxIntegral.Box.Icc (torusUnitBox d) ↔ ∀ j, 0 ≤ x j ∧ x j ≤ 1 := by
  rw [BoxIntegral.Box.Icc_def, Set.mem_Icc, Pi.le_def, Pi.le_def, ← forall_and]; rfl

/-- `torusUnitBox d` has integer vertices `0` and `1`. -/
theorem torusUnitBox_hasIntegralVertices (d : ℕ) :
    BoxIntegral.hasIntegralVertices (torusUnitBox d) := ⟨0, 1, fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- Lebesgue measure of `torusUnitBox d` equals `1`. -/
@[simp, grind =]
theorem volume_torusUnitBox (d : ℕ) : volume (torusUnitBox d : Set (Fin d → ℝ)) = 1 := by
  rw [BoxIntegral.Box.coe_eq_pi, volume_pi_pi]; simp [Real.volume_Ioc]

/-- Real-valued Lebesgue measure of `torusUnitBox d` equals `1`. -/
@[simp, grind =]
theorem volume_real_torusUnitBox (d : ℕ) :
    volume.real (torusUnitBox d : Set (Fin d → ℝ)) = 1 := by simp [Measure.real]

/-- Exponential parametrization $x \mapsto (e^{2\pi i x_j})_{j < d}$ of $\mathbb{T}^d$. -/
noncomputable def torusParam (d : ℕ) (x : Fin d → ℝ) : Fin d → Circle :=
  fun j ↦ Real.fourierChar (x j)

/-- Definitional formula for `torusParam`. -/
theorem torusParam_def (d : ℕ) (x : Fin d → ℝ) :
    torusParam d x = fun j ↦ Real.fourierChar (x j) := by rfl

/-- Coordinate evaluation of `torusParam d`. -/
@[simp, grind =]
theorem torusParam_apply (d : ℕ) (x : Fin d → ℝ) (j : Fin d) :
    torusParam d x j = Real.fourierChar (x j) := by rfl

/-- `torusParam d` maps `0` to `1`. -/
@[simp, grind =]
theorem torusParam_zero (d : ℕ) : torusParam d 0 = 1 := by ext j; simp

/-- `torusParam d` converts addition on `Fin d → ℝ` into multiplication on `Fin d → Circle`. -/
theorem torusParam_add (d : ℕ) (x y : Fin d → ℝ) :
    torusParam d (x + y) = torusParam d x * torusParam d y := by
  ext j; simp [Real.fourierChar.map_add_eq_mul]

/-- `torusParam d` is $\mathbb{Z}^d$-periodic. -/
@[simp]
theorem torusParam_add_intCast (d : ℕ) (x : Fin d → ℝ) (k : Fin d → ℤ) :
    torusParam d (x + fun j ↦ (k j : ℝ)) = torusParam d x := by
  ext j; simp only [torusParam_apply, Pi.add_apply, Real.fourierChar.map_add_eq_mul]
  have hk : Real.fourierChar (k j : ℝ) = 1 := by
    rw [Real.fourierChar_apply', mul_comm (2 * Real.pi) (k j : ℝ)]
    exact Circle.exp_int_mul_two_pi (k j)
  rw [hk, mul_one]

/-- `torusParam d` is continuous. -/
@[fun_prop]
theorem continuous_torusParam (d : ℕ) : Continuous (torusParam d) :=
  continuous_pi fun j ↦ Real.continuous_fourierChar.comp (continuous_apply j)

/-- `torusParam d` is measurable. -/
@[fun_prop]
theorem measurable_torusParam (d : ℕ) : Measurable (torusParam d) :=
  (continuous_torusParam d).measurable

private lemma toCircle_unitAddCircle_coe (t : ℝ) :
    AddCircle.toCircle (t : UnitAddCircle) = Real.fourierChar t := by
  rw [AddCircle.toCircle_apply_mk, div_one, Real.fourierChar_apply']

private lemma measurePreserving_fourierChar_Ioc :
    MeasurePreserving Real.fourierChar (volume.restrict (Ioc (0 : ℝ) 1)) circleHaar := by
  have hmk : MeasurePreserving ((↑) : ℝ → UnitAddCircle)
      (volume.restrict (Ioc (0 : ℝ) 1)) (volume : Measure UnitAddCircle) := by
    simpa only [zero_add] using UnitAddCircle.measurePreserving_mk 0
  have hvol_eq : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  let e : UnitAddCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have he_apply (u : UnitAddCircle) : e u = AddCircle.toCircle u :=
    AddCircle.homeomorphCircle_apply one_ne_zero u
  let ν : Measure Circle := (volume : Measure UnitAddCircle).map e
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := by rw [hvol_eq]; infer_instance
  have : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) := by
    rw [hvol_eq]; infer_instance
  have : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply e.continuous.measurable MeasurableSet.univ, preimage_univ,
          measure_univ]⟩
  have : Measure.IsMulLeftInvariant ν := ⟨fun z ↦ by
    obtain ⟨u, rfl⟩ := e.surjective z
    rw [Measure.map_map (measurable_const_mul _) e.continuous.measurable]
    have hcomp : ((e u * ·) ∘ e) = (e ∘ (u + ·)) := by
      funext v; simp [he_apply, AddCircle.toCircle_add]
    rw [hcomp, ← Measure.map_map e.continuous.measurable (measurable_const_add u),
      map_add_left_eq_self]⟩
  have hsmul : ν = Measure.haarScalarFactor ν circleHaar • circleHaar :=
    Measure.isMulLeftInvariant_eq_smul ν circleHaar
  have hscalar : Measure.haarScalarFactor ν circleHaar = 1 := ENNReal.coe_eq_one.mp (by
    simpa [smul_apply, smul_eq_mul] using
      (congr_arg (fun μ : Measure Circle ↦ μ Set.univ) hsmul).symm)
  have he_mp : MeasurePreserving e (volume : Measure UnitAddCircle) circleHaar :=
    ⟨e.continuous.measurable, by change ν = circleHaar; rw [hsmul, hscalar, one_smul]⟩
  have hcomp_eq : (e ∘ ((↑) : ℝ → UnitAddCircle)) = Real.fourierChar := by
    funext t; rw [Function.comp_apply, he_apply, toCircle_unitAddCircle_coe]
  simpa only [hcomp_eq] using he_mp.comp hmk

private noncomputable def torusParamMeasurableEquiv (d : ℕ) :
    ↥(torusUnitBox d : Set (Fin d → ℝ)) ≃ᵐ (Fin d → Circle) :=
  let sEquiv : ↥(torusUnitBox d : Set (Fin d → ℝ)) ≃ᵐ
      {x : Fin d → ℝ // ∀ j, x j ∈ Ioc ((0 : Fin d → ℝ) j) ((0 : Fin d → ℝ) j + 1)} :=
    { toFun := fun x ↦ ⟨x.1, fun j ↦ by simpa using (mem_torusUnitBox_iff.mp x.2) j⟩
      invFun := fun x ↦ ⟨x.1, mem_torusUnitBox_iff.mpr fun j ↦ by simpa using x.2 j⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      measurable_toFun := measurable_subtype_coe.subtype_mk
      measurable_invFun := measurable_subtype_coe.subtype_mk }
  sEquiv.trans ((UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ)).symm.trans
    (MeasurableEquiv.piCongrRight fun _ ↦
      (AddCircle.homeomorphCircle (T := 1) one_ne_zero).toMeasurableEquiv))

private lemma torusParamMeasurableEquiv_apply {d : ℕ}
    (x : ↥(torusUnitBox d : Set (Fin d → ℝ))) :
    torusParamMeasurableEquiv d x = torusParam d x.1 := by
  funext j
  change AddCircle.homeomorphCircle one_ne_zero (x.1 j : UnitAddCircle) = Real.fourierChar (x.1 j)
  rw [AddCircle.homeomorphCircle_apply, toCircle_unitAddCircle_coe]

/-- `torusParam d` maps `torusUnitBox d = (0, 1]^d` bijectively onto `Set.univ` in
`Fin d → Circle`. -/
theorem bijOn_torusParam_torusUnitBox (d : ℕ) :
    Set.BijOn (torusParam d) (torusUnitBox d : Set (Fin d → ℝ)) Set.univ := by
  refine ⟨mapsTo_univ _ _, fun x hx y hy hxy ↦ ?_, fun w _ ↦ ?_⟩
  · have heq : torusParamMeasurableEquiv d ⟨x, hx⟩ = torusParamMeasurableEquiv d ⟨y, hy⟩ := by
      simpa only [torusParamMeasurableEquiv_apply] using hxy
    exact congr_arg Subtype.val ((torusParamMeasurableEquiv d).injective heq)
  · let x := (torusParamMeasurableEquiv d).symm w
    exact ⟨x.1, x.2, by
      rw [← torusParamMeasurableEquiv_apply, (torusParamMeasurableEquiv d).apply_symm_apply]⟩

/-- `torusParam d` is measure-preserving from Lebesgue measure restricted to `torusUnitBox d` onto
`torusHaar d`. -/
theorem measurePreserving_torusParam_torusUnitBox (d : ℕ) :
    MeasurePreserving (torusParam d)
      (volume.restrict (torusUnitBox d : Set (Fin d → ℝ))) (torusHaar d) := by
  have hres : volume.restrict (torusUnitBox d : Set (Fin d → ℝ)) =
      Measure.pi fun _ : Fin d ↦ volume.restrict (Ioc (0 : ℝ) 1) := by
    rw [BoxIntegral.Box.coe_eq_pi, volume_pi, Measure.restrict_pi_pi]; rfl
  rw [hres, torusHaar_eq_pi]
  exact measurePreserving_pi _ _ fun _ ↦ measurePreserving_fourierChar_Ioc

/-- Pushing forward Lebesgue measure restricted to `torusUnitBox d` along `torusParam d` recovers
`torusHaar d`. -/
theorem map_torusParam_restrict_torusUnitBox (d : ℕ) :
    (volume.restrict (torusUnitBox d : Set (Fin d → ℝ))).map (torusParam d) = torusHaar d :=
  (measurePreserving_torusParam_torusUnitBox d).map_eq

private lemma measurePreserving_torusParamMeasurableEquiv (d : ℕ) :
    MeasurePreserving (torusParamMeasurableEquiv d)
      (Measure.comap Subtype.val (volume : Measure (Fin d → ℝ))) (torusHaar d) := by
  refine ⟨(torusParamMeasurableEquiv d).measurable, ?_⟩
  have hsub : (torusParamMeasurableEquiv d : _ → _) =
      (torusParam d) ∘ (Subtype.val : ↥(torusUnitBox d : Set (Fin d → ℝ)) → Fin d → ℝ) :=
    funext fun x ↦ torusParamMeasurableEquiv_apply x
  rw [hsub, ← Measure.map_map (measurable_torusParam d) measurable_subtype_coe,
    map_comap_subtype_coe (torusUnitBox d).measurableSet_coe,
    map_torusParam_restrict_torusUnitBox]

/-- Unconditional equivalence between Bochner integrability on `torusHaar d` and `IntegrableOn`
along `torusParam d` on `torusUnitBox d`. -/
theorem integrable_torusHaar_iff_integrableOn_torusUnitBox {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] (f : (Fin d → Circle) → E) :
    Integrable f (torusHaar d) ↔
      IntegrableOn (f ∘ torusParam d) (torusUnitBox d : Set (Fin d → ℝ)) volume := by
  have hmp := measurePreserving_torusParamMeasurableEquiv d
  rw [← hmp.integrable_comp_emb (torusParamMeasurableEquiv d).measurableEmbedding]
  have hcomp : (f ∘ torusParamMeasurableEquiv d) =
      (f ∘ torusParam d) ∘ (Subtype.val : ↥(torusUnitBox d : Set (Fin d → ℝ)) → Fin d → ℝ) :=
    funext fun x ↦ congr_arg f (torusParamMeasurableEquiv_apply x)
  rw [hcomp, IntegrableOn, ← map_comap_subtype_coe (torusUnitBox d).measurableSet_coe volume,
    (MeasurableEmbedding.subtype_coe (torusUnitBox d).measurableSet_coe).integrable_map_iff]

/-- Unconditional change-of-variables identity between Bochner integrals over `torusHaar d` and
set integrals over `torusUnitBox d` along `torusParam d`. -/
theorem integral_torusHaar_eq_setIntegral_torusUnitBox {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : (Fin d → Circle) → E) :
    (∫ w, f w ∂torusHaar d) =
      ∫ x in (torusUnitBox d : Set (Fin d → ℝ)), f (torusParam d x) := by
  have hmp := measurePreserving_torusParamMeasurableEquiv d
  rw [← hmp.integral_comp' f,
    ← integral_subtype_comap (torusUnitBox d).measurableSet_coe fun x ↦ f (torusParam d x)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦
    congr_arg f (torusParamMeasurableEquiv_apply x))

/-! ### Genuine Riemann integrability on $\mathbb{T}^d$, Lebesgue criterion, and Darboux bounds -/

/-- A function $f : \mathbb{T}^d \to \mathbb{C}$ is Riemann integrable on $\mathbb{T}^d$ if its
pullback $f \circ \mathrm{torusParam}\, d$ is Riemann box-integrable on $(0, 1]^d$ with respect to
Lebesgue volume. -/
def IsTorusRiemannIntegrable {d : ℕ} (f : (Fin d → Circle) → ℂ) : Prop :=
  BoxIntegral.Integrable (torusUnitBox d) BoxIntegral.IntegrationParams.Riemann
    (f ∘ torusParam d) volume.toBoxAdditive.toSMul

/-- Definitional formula for `IsTorusRiemannIntegrable`. -/
theorem isTorusRiemannIntegrable_def {d : ℕ} (f : (Fin d → Circle) → ℂ) :
    IsTorusRiemannIntegrable f =
      BoxIntegral.Integrable (torusUnitBox d) BoxIntegral.IntegrationParams.Riemann
        (f ∘ torusParam d) volume.toBoxAdditive.toSMul := by rfl

/-- Characterization of `IsTorusRiemannIntegrable` as `BoxIntegral.Integrable` with
`BoxIntegral.IntegrationParams.Riemann`. -/
@[simp, grind =]
theorem isTorusRiemannIntegrable_iff {d : ℕ} {f : (Fin d → Circle) → ℂ} :
    IsTorusRiemannIntegrable f ↔
      BoxIntegral.Integrable (torusUnitBox d) BoxIntegral.IntegrationParams.Riemann
        (f ∘ torusParam d) volume.toBoxAdditive.toSMul := by rfl

/-- Every constant function on $\mathbb{T}^d$ is Riemann integrable. -/
theorem isTorusRiemannIntegrable_const {d : ℕ} (c : ℂ) :
    IsTorusRiemannIntegrable (fun _ : Fin d → Circle ↦ c) := BoxIntegral.integrable_const c

/-- Every continuous function on $\mathbb{T}^d$ is Riemann integrable. -/
theorem isTorusRiemannIntegrable_of_continuous {d : ℕ} {f : (Fin d → Circle) → ℂ}
    (hf : Continuous f) : IsTorusRiemannIntegrable f :=
  BoxIntegral.integrable_of_continuousOn BoxIntegral.IntegrationParams.Riemann
    (hf.comp (continuous_torusParam d)).continuousOn volume

/-- Sum of two Riemann-integrable functions on $\mathbb{T}^d$. -/
theorem IsTorusRiemannIntegrable.add {d : ℕ} {f g : (Fin d → Circle) → ℂ}
    (hf : IsTorusRiemannIntegrable f) (hg : IsTorusRiemannIntegrable g) :
    IsTorusRiemannIntegrable (fun w ↦ f w + g w) := BoxIntegral.Integrable.add hf hg

/-- Difference of two Riemann-integrable functions on $\mathbb{T}^d$. -/
theorem IsTorusRiemannIntegrable.sub {d : ℕ} {f g : (Fin d → Circle) → ℂ}
    (hf : IsTorusRiemannIntegrable f) (hg : IsTorusRiemannIntegrable g) :
    IsTorusRiemannIntegrable (fun w ↦ f w - g w) := BoxIntegral.Integrable.sub hf hg

/-- Negation of a Riemann-integrable function on $\mathbb{T}^d$. -/
theorem IsTorusRiemannIntegrable.neg {d : ℕ} {f : (Fin d → Circle) → ℂ}
    (hf : IsTorusRiemannIntegrable f) :
    IsTorusRiemannIntegrable (fun w ↦ -f w) := BoxIntegral.Integrable.neg hf

private lemma volume_preimage_torusParam_eq_zero {d : ℕ} {N : Set (Fin d → Circle)}
    (hN : torusHaar d N = 0) : volume (torusParam d ⁻¹' N) = 0 := by
  obtain ⟨M, hNM, hM_meas, hM_zero⟩ := exists_measurable_superset_of_null hN
  refine measure_mono_null (preimage_mono hNM) ?_
  have hcov : (torusParam d ⁻¹' M) ⊆ ⋃ k : Fin d → ℤ,
      (fun x : Fin d → ℝ ↦ x + -(fun j ↦ (k j : ℝ))) ⁻¹'
        ((torusUnitBox d : Set (Fin d → ℝ)) ∩ (torusParam d ⁻¹' M)) := fun x hx ↦ by
    rw [mem_iUnion]; let k : Fin d → ℤ := BoxIntegral.unitPartition.index 1 x
    have hx_box := BoxIntegral.unitPartition.mem_box_iff.mp
      (BoxIntegral.unitPartition.mem_box_iff_index.mpr (rfl : _ = k))
    simp only [Nat.cast_one, div_one] at hx_box
    refine ⟨k, mem_torusUnitBox_iff.mpr fun j ↦ ?_, ?_⟩
    · dsimp only [Pi.add_apply, Pi.neg_apply]
      exact ⟨by linarith [(hx_box j).1], by linarith [(hx_box j).2]⟩
    · have hper := torusParam_add_intCast d (x + -(fun j ↦ (k j : ℝ))) k
      rw [neg_add_cancel_right] at hper; simpa only [mem_preimage, hper.symm] using hx
  refine measure_mono_null hcov (measure_iUnion_null fun k ↦ ?_); rw [measure_preimage_add_right]
  have h_unit : (volume.restrict (torusUnitBox d : Set (Fin d → ℝ))) (torusParam d ⁻¹' M) = 0 := by
    rw [← Measure.map_apply (measurable_torusParam d) hM_meas,
      map_torusParam_restrict_torusUnitBox, hM_zero]
  rwa [Measure.restrict_apply ((measurable_torusParam d) hM_meas), inter_comm] at h_unit

/-- **Lebesgue criterion for Riemann integrability on $\mathbb{T}^d$**: any bounded function
$f : \mathbb{T}^d \to \mathbb{C}$ that is continuous `torusHaar d`-almost everywhere is Riemann
integrable on $\mathbb{T}^d$. -/
theorem isTorusRiemannIntegrable_of_bounded_ae_continuous {d : ℕ} {f : (Fin d → Circle) → ℂ}
    (hb : ∃ C : ℝ, ∀ w : Fin d → Circle, ‖f w‖ ≤ C)
    (hc : ∀ᵐ w ∂torusHaar d, ContinuousAt f w) : IsTorusRiemannIntegrable f := by
  obtain ⟨C, hC⟩ := hb
  have hpre : volume (torusParam d ⁻¹' {w : Fin d → Circle | ¬ ContinuousAt f w}) = 0 :=
    volume_preimage_torusParam_eq_zero (mem_ae_iff.mp hc)
  have hsub : {x : Fin d → ℝ | ¬ ContinuousAt (f ∘ torusParam d) x} ⊆
      torusParam d ⁻¹' {w : Fin d → Circle | ¬ ContinuousAt f w} :=
    fun _ hx hcont ↦ hx (ContinuousAt.comp hcont (continuous_torusParam d).continuousAt)
  exact BoxIntegral.integrable_of_bounded_and_ae_continuous BoxIntegral.IntegrationParams.Riemann
    ⟨C, fun x _ ↦ hC (torusParam d x)⟩ volume (ae_iff.mpr (measure_mono_null hsub hpre))

/-- Every Riemann-integrable function on $\mathbb{T}^d$ is uniformly bounded on $\mathbb{T}^d$. -/
theorem exists_norm_le_of_isTorusRiemannIntegrable {d : ℕ} {f : (Fin d → Circle) → ℂ}
    (hf : IsTorusRiemannIntegrable f) : ∃ C : ℝ, ∀ w : Fin d → Circle, ‖f w‖ ≤ C := by
  obtain ⟨C, _, hC⟩ := hf.bddAbove_norm_Icc_of_riemann; refine ⟨C, fun w ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := (bijOn_torusParam_torusUnitBox d).surjOn (mem_univ w)
  exact hC x (BoxIntegral.Box.coe_subset_Icc hx)

/-- Postcomposing a Riemann-integrable function on $\mathbb{T}^d$ with any continuous $\mathbb{R}$-
linear map $L : \mathbb{C} \to \mathbb{R}$ yields a Riemann box-integrable real-valued function on
`torusUnitBox d`. -/
theorem IsTorusRiemannIntegrable.integrable_comp_clm {d : ℕ} {f : (Fin d → Circle) → ℂ}
    (hf : IsTorusRiemannIntegrable f) (L : ℂ →L[ℝ] ℝ) :
    BoxIntegral.Integrable (torusUnitBox d) BoxIntegral.IntegrationParams.Riemann
      (fun x ↦ L (f (torusParam d x))) volume.toBoxAdditive.toSMul :=
  hf.map_continuousLinearMap L

private lemma bddAbove_and_bddBelow_image_Icc_of_riemann {d : ℕ} {g : (Fin d → ℝ) → ℝ}
    (hg : BoxIntegral.Integrable (torusUnitBox d) BoxIntegral.IntegrationParams.Riemann
      g volume.toBoxAdditive.toSMul)
    {J : BoxIntegral.Box (Fin d)} (hJ : J ≤ torusUnitBox d) :
    BddAbove (g '' BoxIntegral.Box.Icc J) ∧ BddBelow (g '' BoxIntegral.Box.Icc J) := by
  obtain ⟨C, _, hC⟩ := hg.bddAbove_norm_Icc_of_riemann
  have hsub := BoxIntegral.Box.le_iff_Icc.mp hJ
  refine ⟨⟨C, fun _ ⟨x, hx, hgx⟩ ↦ hgx ▸ (le_abs_self _).trans
    (Real.norm_eq_abs (g x) ▸ hC x (hsub hx))⟩,
    ⟨-C, fun _ ⟨x, hx, hgx⟩ ↦ hgx ▸ neg_le_of_abs_le
      (Real.norm_eq_abs (g x) ▸ hC x (hsub hx))⟩⟩

private lemma memBaseSet_riemann_retag_unitPartition {d n : ℕ} [NeZero n]
    {r : (Fin d → ℝ) → Ioi (0 : ℝ)} {r₀ : ℝ}
    (hr : ∀ x, (r x : ℝ) = r₀) (hn : 1 / (n : ℝ) ≤ r₀)
    {t : BoxIntegral.Box (Fin d) → (Fin d → ℝ)}
    (ht_mem : ∀ J, t J ∈ BoxIntegral.Box.Icc (torusUnitBox d))
    (ht_hen : ∀ J ∈ BoxIntegral.unitPartition.prepartition n (torusUnitBox d),
      t J ∈ BoxIntegral.Box.Icc J) :
    let P₀ := BoxIntegral.unitPartition.prepartition n (torusUnitBox d)
    BoxIntegral.IntegrationParams.Riemann.MemBaseSet (torusUnitBox d) 0 r
      ⟨P₀.toPrepartition, t, ht_mem⟩ := by
  intro P₀
  refine
    { isSubordinate := fun J hJ z hz ↦ ?_
      isHenstock := fun _ J hJ ↦ ht_hen J hJ
      distortion_le := fun h ↦ Bool.noConfusion h
      exists_compl := fun h ↦ Bool.noConfusion h }
  dsimp only; rw [Metric.mem_closedBall, hr]
  have hJ' : J ∈ BoxIntegral.unitPartition.prepartition n (torusUnitBox d) := hJ
  obtain ⟨ν, _, rfl⟩ := BoxIntegral.unitPartition.mem_prepartition_iff.mp hJ'
  exact (Metric.dist_le_diam_of_mem (BoxIntegral.Box.isBounded_Icc _) hz
    (ht_hen _ hJ')).trans ((BoxIntegral.unitPartition.diam_boxIcc n ν).trans hn)

private lemma exists_radius_darboux_oscillation_le {d : ℕ} {g : (Fin d → ℝ) → ℝ}
    (hg : BoxIntegral.Integrable (torusUnitBox d) BoxIntegral.IntegrationParams.Riemann
      g volume.toBoxAdditive.toSMul) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ > (0 : ℝ), ∀ (n : ℕ) [NeZero n], 1 / (n : ℝ) ≤ r₀ →
      (∑ J ∈ (BoxIntegral.unitPartition.prepartition n (torusUnitBox d)).boxes,
        volume.real (J : Set (Fin d → ℝ)) *
          (sSup (g '' BoxIntegral.Box.Icc J) - sInf (g '' BoxIntegral.Box.Icc J))) ≤ ε := by
  classical
  obtain ⟨r, hr_cond, hr_cauchy⟩ :=
    BoxIntegral.integrable_iff_cauchy_basis.mp hg (ε / 2) (half_pos hε)
  let r₀ : ℝ := (r 0 0 : ℝ)
  have hr_eq (x : Fin d → ℝ) : (r 0 x : ℝ) = r₀ := congr_arg Subtype.val (hr_cond 0 rfl x)
  refine ⟨r₀, (r 0 0).2, fun n _ hn ↦ ?_⟩
  let I := torusUnitBox d
  let P₀ := BoxIntegral.unitPartition.prepartition n I
  have hP₀_part : P₀.IsPartition :=
    BoxIntegral.unitPartition.prepartition_isPartition n (torusUnitBox_hasIntegralVertices d)
  have hε8 : 0 < ε / 8 := by positivity
  have hne_img (J : BoxIntegral.Box (Fin d)) : (g '' BoxIntegral.Box.Icc J).Nonempty :=
    (J.nonempty_coe.mono J.coe_subset_Icc).image g
  have hex_sup : ∀ J ∈ P₀, ∃ x ∈ BoxIntegral.Box.Icc J,
      sSup (g '' BoxIntegral.Box.Icc J) - ε / 8 < g x := fun J _ ↦ by
    obtain ⟨_, ⟨x, hx, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (hne_img J) (sub_lt_self _ hε8)
    exact ⟨x, hx, hy⟩
  have hex_inf : ∀ J ∈ P₀, ∃ x ∈ BoxIntegral.Box.Icc J,
      g x < sInf (g '' BoxIntegral.Box.Icc J) + ε / 8 := fun J _ ↦ by
    obtain ⟨_, ⟨x, hx, rfl⟩, hy⟩ := exists_lt_of_csInf_lt (hne_img J) (lt_add_of_pos_right _ hε8)
    exact ⟨x, hx, hy⟩
  choose! tSup htSup_mem htSup_lt using hex_sup
  choose! tInf htInf_mem htInf_lt using hex_inf
  let tagSup : BoxIntegral.Box (Fin d) → (Fin d → ℝ) := fun J ↦ if J ∈ P₀ then tSup J else 0
  let tagInf : BoxIntegral.Box (Fin d) → (Fin d → ℝ) := fun J ↦ if J ∈ P₀ then tInf J else 0
  have h0_Icc : (0 : Fin d → ℝ) ∈ BoxIntegral.Box.Icc I := by simp [I, mem_Icc_torusUnitBox_iff]
  have htagSup_Icc (J : BoxIntegral.Box (Fin d)) : tagSup J ∈ BoxIntegral.Box.Icc I := by
    dsimp only [tagSup]; split_ifs with hJ
    · exact BoxIntegral.Box.le_iff_Icc.mp (P₀.le_of_mem' J hJ) (htSup_mem J hJ)
    · exact h0_Icc
  have htagInf_Icc (J : BoxIntegral.Box (Fin d)) : tagInf J ∈ BoxIntegral.Box.Icc I := by
    dsimp only [tagInf]; split_ifs with hJ
    · exact BoxIntegral.Box.le_iff_Icc.mp (P₀.le_of_mem' J hJ) (htInf_mem J hJ)
    · exact h0_Icc
  have htagSup_hen : ∀ J ∈ P₀, tagSup J ∈ BoxIntegral.Box.Icc J := fun J hJ ↦ by
    simp only [tagSup, ite_eq_left hJ]; exact htSup_mem J hJ
  have htagInf_hen : ∀ J ∈ P₀, tagInf J ∈ BoxIntegral.Box.Icc J := fun J hJ ↦ by
    simp only [tagInf, ite_eq_left hJ]; exact htInf_mem J hJ
  let PSup : BoxIntegral.TaggedPrepartition I := ⟨P₀.toPrepartition, tagSup, htagSup_Icc⟩
  let PInf : BoxIntegral.TaggedPrepartition I := ⟨P₀.toPrepartition, tagInf, htagInf_Icc⟩
  have hPSup_base := memBaseSet_riemann_retag_unitPartition hr_eq hn htagSup_Icc htagSup_hen
  have hPInf_base := memBaseSet_riemann_retag_unitPartition hr_eq hn htagInf_Icc htagInf_hen
  have hcauchy : BoxIntegral.integralSum g volume.toBoxAdditive.toSMul PSup -
      BoxIntegral.integralSum g volume.toBoxAdditive.toSMul PInf ≤ ε / 2 :=
    (le_abs_self _).trans (by
      simpa only [Real.dist_eq] using
        hr_cauchy 0 0 PSup PInf hPSup_base hP₀_part hPInf_base hP₀_part)
  have hsum_vol : (∑ J ∈ P₀.boxes, volume.real (J : Set (Fin d → ℝ))) = 1 := by
    have h1 := (volume : Measure (Fin d → ℝ)).toBoxAdditive.sum_partition_boxes le_top hP₀_part
    simpa only [Measure.toBoxAdditive_apply, I, volume_real_torusUnitBox] using h1
  have hpoint : ∀ J ∈ P₀.boxes,
      volume.real (J : Set (Fin d → ℝ)) *
          (sSup (g '' BoxIntegral.Box.Icc J) - sInf (g '' BoxIntegral.Box.Icc J)) ≤
        volume.real (J : Set (Fin d → ℝ)) * (g (tagSup J) - g (tagInf J)) +
          volume.real (J : Set (Fin d → ℝ)) * (ε / 4) := fun J hJ ↦ by
    have hJ' : J ∈ P₀ := hJ
    have hle : sSup (g '' BoxIntegral.Box.Icc J) - sInf (g '' BoxIntegral.Box.Icc J) ≤
        (g (tagSup J) - g (tagInf J)) + ε / 4 := by
      simp only [tagSup, tagInf, ite_eq_left hJ']; linarith [htSup_lt J hJ', htInf_lt J hJ']
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hle measureReal_nonneg
  calc
    (∑ J ∈ P₀.boxes, volume.real (J : Set (Fin d → ℝ)) *
        (sSup (g '' BoxIntegral.Box.Icc J) - sInf (g '' BoxIntegral.Box.Icc J)))
      ≤ ∑ J ∈ P₀.boxes, (volume.real (J : Set (Fin d → ℝ)) * (g (tagSup J) - g (tagInf J)) +
          volume.real (J : Set (Fin d → ℝ)) * (ε / 4)) := Finset.sum_le_sum hpoint
    _ = (BoxIntegral.integralSum g volume.toBoxAdditive.toSMul PSup -
          BoxIntegral.integralSum g volume.toBoxAdditive.toSMul PInf) +
        (∑ J ∈ P₀.boxes, volume.real (J : Set (Fin d → ℝ))) * (ε / 4) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]; congr 1
        simp only [BoxIntegral.integralSum, PSup, PInf, BoxIntegral.BoxAdditiveMap.toSMul_apply,
          Measure.toBoxAdditive_apply, smul_eq_mul, ← Finset.sum_sub_distrib, ← mul_sub]
    _ ≤ ε / 2 + 1 * (ε / 4) := by rw [hsum_vol]; linarith
    _ ≤ ε := by linarith

/-- Eventual Darboux oscillation bound on `unitPartition.prepartition n (torusUnitBox d)` for the
real and imaginary parts of any `IsTorusRiemannIntegrable` function. -/
theorem eventually_darboux_oscillation_le_of_isTorusRiemannIntegrable {d : ℕ}
    {f : (Fin d → Circle) → ℂ} (hf : IsTorusRiemannIntegrable f) {ε : ℝ} (hε : 0 < ε) :
    let u : (Fin d → ℝ) → ℝ := fun x ↦ (f (torusParam d x)).re
    let v : (Fin d → ℝ) → ℝ := fun x ↦ (f (torusParam d x)).im
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ (n : ℕ) [NeZero n], N₀ ≤ n →
      (∑ J ∈ (BoxIntegral.unitPartition.prepartition n (torusUnitBox d)).boxes,
        volume.real (J : Set (Fin d → ℝ)) *
          (sSup (u '' BoxIntegral.Box.Icc J) - sInf (u '' BoxIntegral.Box.Icc J))) ≤ ε ∧
      (∑ J ∈ (BoxIntegral.unitPartition.prepartition n (torusUnitBox d)).boxes,
        volume.real (J : Set (Fin d → ℝ)) *
          (sSup (v '' BoxIntegral.Box.Icc J) - sInf (v '' BoxIntegral.Box.Icc J))) ≤ ε := by
  intro u v
  obtain ⟨r₁, hr₁_pos, hr₁⟩ :=
    exists_radius_darboux_oscillation_le (hf.integrable_comp_clm Complex.reCLM) hε
  obtain ⟨r₂, hr₂_pos, hr₂⟩ :=
    exists_radius_darboux_oscillation_le (hf.integrable_comp_clm Complex.imCLM) hε
  let r₀ : ℝ := min r₁ r₂
  have hr₀_pos : 0 < r₀ := lt_min hr₁_pos hr₂_pos
  refine ⟨max 2 ⌈r₀⁻¹⌉₊, le_max_left 2 _, fun n _ hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 2 ≤ n := (le_max_left 2 ⌈r₀⁻¹⌉₊).trans hn; exact_mod_cast (by omega : 0 < n)
  have h_inv_le : 1 / (n : ℝ) ≤ r₀ := by
    rw [one_div, inv_le_comm₀ hn_pos hr₀_pos]
    exact (Nat.le_ceil r₀⁻¹).trans (Nat.cast_le.mpr ((le_max_right 2 ⌈r₀⁻¹⌉₊).trans hn))
  exact ⟨hr₁ n (h_inv_le.trans (min_le_left _ _)), hr₂ n (h_inv_le.trans (min_le_right _ _))⟩

/-- Existence of a grid subdivision `n ≥ 2` on which both real and imaginary parts of an
`IsTorusRiemannIntegrable` function have Darboux oscillation at most `ε`. -/
theorem exists_darboux_oscillation_le_of_isTorusRiemannIntegrable {d : ℕ}
    {f : (Fin d → Circle) → ℂ} (hf : IsTorusRiemannIntegrable f) {ε : ℝ} (hε : 0 < ε) :
    let u : (Fin d → ℝ) → ℝ := fun x ↦ (f (torusParam d x)).re
    let v : (Fin d → ℝ) → ℝ := fun x ↦ (f (torusParam d x)).im
    ∃ (n : ℕ) (_ : NeZero n), 2 ≤ n ∧
      (∑ J ∈ (BoxIntegral.unitPartition.prepartition n (torusUnitBox d)).boxes,
        volume.real (J : Set (Fin d → ℝ)) *
          (sSup (u '' BoxIntegral.Box.Icc J) - sInf (u '' BoxIntegral.Box.Icc J))) ≤ ε ∧
      (∑ J ∈ (BoxIntegral.unitPartition.prepartition n (torusUnitBox d)).boxes,
        volume.real (J : Set (Fin d → ℝ)) *
          (sSup (v '' BoxIntegral.Box.Icc J) - sInf (v '' BoxIntegral.Box.Icc J))) ≤ ε := by
  intro u v
  obtain ⟨N₀, hN₀, hbound⟩ := eventually_darboux_oscillation_le_of_isTorusRiemannIntegrable hf hε
  have hne : NeZero N₀ := ⟨by omega⟩
  exact ⟨N₀, hne, hN₀, @hbound N₀ hne le_rfl⟩

private lemma dyadic_unitPartition_box_antitone {d : ℕ} (x : Fin d → ℝ) (k : ℕ) :
    BoxIntegral.unitPartition.box (2 ^ (k + 1))
        (BoxIntegral.unitPartition.index (2 ^ (k + 1)) x) ≤
      BoxIntegral.unitPartition.box (2 ^ k)
        (BoxIntegral.unitPartition.index (2 ^ k) x) := by
  let ν₁ := BoxIntegral.unitPartition.index (2 ^ (k + 1)) x
  have hx₁ : x ∈ BoxIntegral.unitPartition.box (2 ^ (k + 1)) ν₁ :=
    BoxIntegral.unitPartition.mem_box_iff_index.mpr rfl
  rw [BoxIntegral.unitPartition.mem_box_iff] at hx₁
  let q : Fin d → ℤ := fun j ↦ ν₁ j / 2
  have hpow : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by push_cast; ring
  have hlo (j : Fin d) : (q j : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤
      (ν₁ j : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ) := by
    have hq_cast : (2 : ℝ) * (q j : ℝ) ≤ (ν₁ j : ℝ) := by
      exact_mod_cast (by dsimp only [q]; omega : 2 * q j ≤ ν₁ j)
    rw [hpow, le_div_iff₀ (by positivity)]
    exact (by field_simp : (q j : ℝ) / ((2 ^ k : ℕ) : ℝ) * (2 * ((2 ^ k : ℕ) : ℝ)) =
      2 * (q j : ℝ)).trans_le hq_cast
  have hhi (j : Fin d) : ((ν₁ j : ℝ) + 1) / ((2 ^ (k + 1) : ℕ) : ℝ) ≤
      ((q j : ℝ) + 1) / ((2 ^ k : ℕ) : ℝ) := by
    have hq_cast : (ν₁ j : ℝ) + 1 ≤ (2 : ℝ) * ((q j : ℝ) + 1) := by
      exact_mod_cast (by dsimp only [q]; omega : ν₁ j + 1 ≤ 2 * (q j + 1))
    rw [hpow, div_le_iff₀ (by positivity)]
    exact hq_cast.trans_eq (by field_simp)
  have hxq : x ∈ BoxIntegral.unitPartition.box (2 ^ k) q :=
    BoxIntegral.unitPartition.mem_box_iff.mpr fun j ↦
      ⟨(hlo j).trans_lt (hx₁ j).1, (hx₁ j).2.trans (hhi j)⟩
  rw [BoxIntegral.unitPartition.mem_box_iff_index.mp hxq, BoxIntegral.Box.le_iff_bounds]
  exact ⟨hlo, hhi⟩

private noncomputable def dyadicStep {d : ℕ} (c : BoxIntegral.Box (Fin d) → ℝ) (k : ℕ)
    (x : Fin d → ℝ) : ℝ :=
  ∑ J ∈ (BoxIntegral.unitPartition.prepartition (2 ^ k) (torusUnitBox d)).boxes,
    (J : Set (Fin d → ℝ)).indicator (fun _ ↦ c J) x

private lemma dyadicStep_apply_of_mem {d : ℕ} (c : BoxIntegral.Box (Fin d) → ℝ) (k : ℕ)
    {x : Fin d → ℝ} (hx : x ∈ torusUnitBox d) :
    dyadicStep c k x =
      c (BoxIntegral.unitPartition.box (2 ^ k) (BoxIntegral.unitPartition.index (2 ^ k) x)) := by
  classical
  let P := BoxIntegral.unitPartition.prepartition (2 ^ k) (torusUnitBox d)
  let Bx := BoxIntegral.unitPartition.box (2 ^ k) (BoxIntegral.unitPartition.index (2 ^ k) x)
  have hB_mem : Bx ∈ P.boxes := BoxIntegral.unitPartition.mem_prepartition_boxes_iff.mpr
    ⟨_, BoxIntegral.unitPartition.mem_admissibleIndex_of_mem_box (2 ^ k)
      (torusUnitBox_hasIntegralVertices d) hx, rfl⟩
  have hx_in_B : x ∈ (Bx : Set (Fin d → ℝ)) := BoxIntegral.unitPartition.mem_box_iff_index.mpr rfl
  rw [dyadicStep, Finset.sum_eq_single Bx]
  · exact indicator_of_mem hx_in_B _
  · exact fun J hJ hne ↦ indicator_of_notMem
      ((P.pairwiseDisjoint hJ hB_mem hne).notMem_of_mem_right hx_in_B) _
  · exact fun hnot ↦ absurd hB_mem hnot

private lemma dyadicStep_apply_of_notMem {d : ℕ} (c : BoxIntegral.Box (Fin d) → ℝ) (k : ℕ)
    {x : Fin d → ℝ} (hx : x ∉ (torusUnitBox d : Set (Fin d → ℝ))) :
    dyadicStep c k x = 0 := by
  let P := BoxIntegral.unitPartition.prepartition (2 ^ k) (torusUnitBox d)
  exact Finset.sum_eq_zero fun J hJ ↦ indicator_of_notMem (fun hxJ ↦ hx (P.le_of_mem' J hJ hxJ)) _

private lemma measurable_dyadicStep {d : ℕ} (c : BoxIntegral.Box (Fin d) → ℝ) (k : ℕ) :
    Measurable (dyadicStep c k) :=
  Finset.measurable_sum _ fun J _ ↦ measurable_const.indicator J.measurableSet_coe

private lemma integrable_dyadicStep {d : ℕ} (c : BoxIntegral.Box (Fin d) → ℝ) (k : ℕ) :
    Integrable (dyadicStep c k) volume :=
  integrable_finsetSum _ fun J _ ↦
    (integrableOn_const J.isBounded.measure_lt_top.ne).integrable_indicator J.measurableSet_coe

private lemma integral_dyadicStep {d : ℕ} (c : BoxIntegral.Box (Fin d) → ℝ) (k : ℕ) :
    (∫ x, dyadicStep c k x ∂volume) =
      ∑ J ∈ (BoxIntegral.unitPartition.prepartition (2 ^ k) (torusUnitBox d)).boxes,
        volume.real (J : Set (Fin d → ℝ)) * c J := by
  dsimp only [dyadicStep]
  rw [integral_finsetSum _ fun J _ ↦
    (integrableOn_const J.isBounded.measure_lt_top.ne).integrable_indicator J.measurableSet_coe]
  exact Finset.sum_congr rfl fun J _ ↦ by
    rw [integral_indicator J.measurableSet_coe, setIntegral_const, smul_eq_mul]

private lemma aestronglyMeasurable_of_riemann_integrable_real {d : ℕ} {g : (Fin d → ℝ) → ℝ}
    (hg : BoxIntegral.Integrable (torusUnitBox d) BoxIntegral.IntegrationParams.Riemann
      g volume.toBoxAdditive.toSMul) :
    AEStronglyMeasurable g (volume.restrict (torusUnitBox d : Set (Fin d → ℝ))) := by
  let I := torusUnitBox d
  obtain ⟨C, _, hC⟩ := hg.bddAbove_norm_Icc_of_riemann
  let B (k : ℕ) (x : Fin d → ℝ) : BoxIntegral.Box (Fin d) :=
    BoxIntegral.unitPartition.box (2 ^ k) (BoxIntegral.unitPartition.index (2 ^ k) x)
  let m := dyadicStep (d := d) (fun J ↦ sInf (g '' BoxIntegral.Box.Icc J))
  let M := dyadicStep (d := d) (fun J ↦ sSup (g '' BoxIntegral.Box.Icc J))
  have hB_le_I {k : ℕ} {x : Fin d → ℝ} (hx : x ∈ I) : B k x ≤ I :=
    BoxIntegral.unitPartition.mem_admissibleIndex_iff.mp
      (BoxIntegral.unitPartition.mem_admissibleIndex_of_mem_box (2 ^ k)
        (torusUnitBox_hasIntegralVertices d) hx)
  have hx_mem_B (k : ℕ) (x : Fin d → ℝ) : x ∈ BoxIntegral.Box.Icc (B k x) :=
    BoxIntegral.Box.coe_subset_Icc (BoxIntegral.unitPartition.mem_box_iff_index.mpr rfl)
  have hm_le_g (k : ℕ) (x : Fin d → ℝ) : m k x ≤ (I : Set (Fin d → ℝ)).indicator g x := by
    dsimp only [m]; by_cases hx : x ∈ (I : Set (Fin d → ℝ))
    · rw [dyadicStep_apply_of_mem _ k hx, indicator_of_mem hx]
      exact csInf_le (bddAbove_and_bddBelow_image_Icc_of_riemann hg (hB_le_I hx)).2
        ⟨x, hx_mem_B k x, rfl⟩
    · rw [dyadicStep_apply_of_notMem _ k hx, indicator_of_notMem hx]
  have hg_le_M (k : ℕ) (x : Fin d → ℝ) : (I : Set (Fin d → ℝ)).indicator g x ≤ M k x := by
    dsimp only [M]; by_cases hx : x ∈ (I : Set (Fin d → ℝ))
    · rw [dyadicStep_apply_of_mem _ k hx, indicator_of_mem hx]
      exact le_csSup (bddAbove_and_bddBelow_image_Icc_of_riemann hg (hB_le_I hx)).1
        ⟨x, hx_mem_B k x, rfl⟩
    · rw [dyadicStep_apply_of_notMem _ k hx, indicator_of_notMem hx]
  have hm_bdd (x : Fin d → ℝ) : BddAbove (range fun k ↦ m k x) := ⟨max C 0, by
    rintro _ ⟨k, rfl⟩; refine (hm_le_g k x).trans ?_
    by_cases hx : x ∈ (I : Set (Fin d → ℝ))
    · rw [indicator_of_mem hx]
      exact ((le_abs_self _).trans
        (Real.norm_eq_abs (g x) ▸ hC x (BoxIntegral.Box.coe_subset_Icc hx))).trans (le_max_left C 0)
    · rw [indicator_of_notMem hx]; exact le_max_right C 0⟩
  have hM_bdd (x : Fin d → ℝ) : BddBelow (range fun k ↦ M k x) := ⟨min (-C) 0, by
    rintro _ ⟨k, rfl⟩; refine le_trans ?_ (hg_le_M k x)
    by_cases hx : x ∈ (I : Set (Fin d → ℝ))
    · rw [indicator_of_mem hx]
      exact (min_le_left (-C) 0).trans
        (neg_le_of_abs_le (Real.norm_eq_abs (g x) ▸ hC x (BoxIntegral.Box.coe_subset_Icc hx)))
    · rw [indicator_of_notMem hx]; exact min_le_right (-C) 0⟩
  have hm_mono (x : Fin d → ℝ) : Monotone (fun k ↦ m k x) := monotone_nat_of_le_succ fun k ↦ by
    dsimp only [m]; by_cases hx : x ∈ (I : Set (Fin d → ℝ))
    · rw [dyadicStep_apply_of_mem _ k hx, dyadicStep_apply_of_mem _ (k + 1) hx]
      exact csInf_le_csInf (bddAbove_and_bddBelow_image_Icc_of_riemann hg (hB_le_I hx)).2
        (((B (k + 1) x).nonempty_coe.mono (B (k + 1) x).coe_subset_Icc).image g)
        (image_mono (BoxIntegral.Box.le_iff_Icc.mp (dyadic_unitPartition_box_antitone x k)))
    · rw [dyadicStep_apply_of_notMem _ k hx, dyadicStep_apply_of_notMem _ (k + 1) hx]
  have hM_anti (x : Fin d → ℝ) : Antitone (fun k ↦ M k x) := antitone_nat_of_succ_le fun k ↦ by
    dsimp only [M]; by_cases hx : x ∈ (I : Set (Fin d → ℝ))
    · rw [dyadicStep_apply_of_mem _ (k + 1) hx, dyadicStep_apply_of_mem _ k hx]
      exact csSup_le_csSup (bddAbove_and_bddBelow_image_Icc_of_riemann hg (hB_le_I hx)).1
        (((B (k + 1) x).nonempty_coe.mono (B (k + 1) x).coe_subset_Icc).image g)
        (image_mono (BoxIntegral.Box.le_iff_Icc.mp (dyadic_unitPartition_box_antitone x k)))
    · rw [dyadicStep_apply_of_notMem _ (k + 1) hx, dyadicStep_apply_of_notMem _ k hx]
  have hdiff_int_eq (k : ℕ) : (∫ x, (M k x - m k x) ∂volume) =
      ∑ J ∈ (BoxIntegral.unitPartition.prepartition (2 ^ k) I).boxes,
        volume.real (J : Set (Fin d → ℝ)) *
          (sSup (g '' BoxIntegral.Box.Icc J) - sInf (g '' BoxIntegral.Box.Icc J)) := by
    rw [integral_sub (integrable_dyadicStep _ k) (integrable_dyadicStep _ k),
      integral_dyadicStep, integral_dyadicStep, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun J _ ↦ (mul_sub _ _ _).symm
  have hdiff_tendsto : Tendsto (fun k ↦ ∫ x, (M k x - m k x) ∂volume) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨r₀, hr₀_pos, hr₀⟩ := exists_radius_darboux_oscillation_le hg (half_pos hε)
    obtain ⟨K, hK⟩ := ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop
      r₀⁻¹).exists_forall_of_atTop
    refine ⟨K, fun k hk ↦ ?_⟩
    have hle : 1 / ((2 ^ k : ℕ) : ℝ) ≤ r₀ := by
      rw [one_div, Nat.cast_pow, Nat.cast_ofNat, inv_le_comm₀ (by positivity) hr₀_pos]
      exact hK k hk
    have hnonneg := integral_nonneg (μ := volume) fun x ↦
      sub_nonneg.mpr ((hm_le_g k x).trans (hg_le_M k x))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg, hdiff_int_eq k]
    exact (hr₀ (2 ^ k) hle).trans_lt (half_lt_self hε)
  let L_m : (Fin d → ℝ) → ℝ := fun x ↦ ⨆ k, m k x
  let L_M : (Fin d → ℝ) → ℝ := fun x ↦ ⨅ k, M k x
  have hm_lim (x : Fin d → ℝ) : Tendsto (fun k ↦ m k x) atTop (𝓝 (L_m x)) :=
    tendsto_atTop_ciSup (hm_mono x) (hm_bdd x)
  have hM_lim (x : Fin d → ℝ) : Tendsto (fun k ↦ M k x) atTop (𝓝 (L_M x)) :=
    tendsto_atTop_ciInf (hM_anti x) (hM_bdd x)
  have hLm_aesm : AEStronglyMeasurable L_m volume := aestronglyMeasurable_of_tendsto_ae atTop
    (fun k ↦ (measurable_dyadicStep _ k).aestronglyMeasurable) (Eventually.of_forall hm_lim)
  have hLM_aesm : AEStronglyMeasurable L_M volume := aestronglyMeasurable_of_tendsto_ae atTop
    (fun k ↦ (measurable_dyadicStep _ k).aestronglyMeasurable) (Eventually.of_forall hM_lim)
  have hlintegral_zero : (∫⁻ x, ENNReal.ofReal (L_M x - L_m x) ∂volume) = 0 := by
    refine nonpos_iff_eq_zero.mp ?_
    have hpt (x : Fin d → ℝ) :
        ENNReal.ofReal (L_M x - L_m x) = liminf (fun k ↦ ENNReal.ofReal (M k x - m k x)) atTop :=
      (((ENNReal.continuous_ofReal.tendsto _).comp ((hM_lim x).sub (hm_lim x))).liminf_eq).symm
    calc
      (∫⁻ x, ENNReal.ofReal (L_M x - L_m x) ∂volume)
        = ∫⁻ x, liminf (fun k ↦ ENNReal.ofReal (M k x - m k x)) atTop ∂volume := by simp_rw [hpt]
      _ ≤ liminf (fun k ↦ ∫⁻ x, ENNReal.ofReal (M k x - m k x) ∂volume) atTop :=
          lintegral_liminf_le fun k ↦
            ((measurable_dyadicStep _ k).sub (measurable_dyadicStep _ k)).ennreal_ofReal
      _ = liminf (fun k ↦ ENNReal.ofReal (∫ x, (M k x - m k x) ∂volume)) atTop := by
          congr 1; funext k
          exact (ofReal_integral_eq_lintegral_ofReal
            ((integrable_dyadicStep _ k).sub (integrable_dyadicStep _ k))
            (Eventually.of_forall fun x ↦ sub_nonneg.mpr ((hm_le_g k x).trans (hg_le_M k x)))).symm
      _ = 0 := by
          have ht : Tendsto (fun k ↦ ENNReal.ofReal (∫ x, (M k x - m k x) ∂volume)) atTop (𝓝 0) :=
            ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp hdiff_tendsto
          exact ht.liminf_eq
  have hae_zero : ∀ᵐ x ∂volume, ENNReal.ofReal (L_M x - L_m x) = 0 :=
    (lintegral_eq_zero_iff' (hLM_aesm.sub hLm_aesm).aemeasurable.ennreal_ofReal).mp hlintegral_zero
  have hae_eq : L_m =ᵐ[volume] (I : Set (Fin d → ℝ)).indicator g := by
    filter_upwards [hae_zero] with x hx
    linarith [ciSup_le fun k ↦ hm_le_g k x, le_ciInf fun k ↦ hg_le_M k x,
      sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp hx)]
  exact (aestronglyMeasurable_indicator_iff I.measurableSet_coe).mp (hLm_aesm.congr hae_eq)

/-- Every Riemann-integrable function on $\mathbb{T}^d$ is unconditionally Lebesgue integrable on
`torusUnitBox d` along `torusParam d`. -/
theorem IsTorusRiemannIntegrable.integrableOn_torusUnitBox {d : ℕ}
    {f : (Fin d → Circle) → ℂ} (hf : IsTorusRiemannIntegrable f) :
    IntegrableOn (f ∘ torusParam d) (torusUnitBox d : Set (Fin d → ℝ)) volume := by
  let I := torusUnitBox d
  have hre := aestronglyMeasurable_of_riemann_integrable_real
    (IsTorusRiemannIntegrable.integrable_comp_clm hf Complex.reCLM)
  have him := aestronglyMeasurable_of_riemann_integrable_real
    (IsTorusRiemannIntegrable.integrable_comp_clm hf Complex.imCLM)
  have haesm : AEStronglyMeasurable (f ∘ torusParam d) (volume.restrict I) :=
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hre).add
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable him).mul_const Complex.I)).congr
      (Eventually.of_forall fun x ↦ Complex.re_add_im (f (torusParam d x)))
  obtain ⟨C, hC⟩ := exists_norm_le_of_isTorusRiemannIntegrable hf
  have : IsFiniteMeasure (volume.restrict (I : Set (Fin d → ℝ))) := ⟨by simp [I]⟩
  exact ⟨haesm, .of_bounded (Eventually.of_forall fun x ↦ hC (torusParam d x))⟩

/-- Every Riemann-integrable function on $\mathbb{T}^d$ is unconditionally Bochner integrable with
respect to `torusHaar d`. -/
theorem IsTorusRiemannIntegrable.integrable_torusHaar {d : ℕ}
    {f : (Fin d → Circle) → ℂ} (hf : IsTorusRiemannIntegrable f) :
    Integrable f (torusHaar d) :=
  (integrable_torusHaar_iff_integrableOn_torusUnitBox f).mpr
    (IsTorusRiemannIntegrable.integrableOn_torusUnitBox hf)

/-- The Riemann box integral of `f ∘ torusParam d` over `torusUnitBox d` equals the Haar integral
`∫ w, f w ∂torusHaar d`. -/
theorem IsTorusRiemannIntegrable.hasIntegral_torusHaar {d : ℕ}
    {f : (Fin d → Circle) → ℂ} (hf : IsTorusRiemannIntegrable f) :
    BoxIntegral.HasIntegral (torusUnitBox d) BoxIntegral.IntegrationParams.Riemann
      (f ∘ torusParam d) volume.toBoxAdditive.toSMul (∫ w, f w ∂torusHaar d) := by
  obtain ⟨y, hy⟩ := hf
  have hmc := IntegrableOn.hasBoxIntegral
    (IsTorusRiemannIntegrable.integrableOn_torusUnitBox ⟨y, hy⟩) ⊥ rfl
  have heq : y = ∫ w, f w ∂torusHaar d := by
    rw [integral_torusHaar_eq_setIntegral_torusUnitBox]; exact (hy.mono bot_le).unique hmc
  exact heq ▸ hy

/-- Equality of `BoxIntegral.integral` on `torusUnitBox d` and the Haar integral on
$\mathbb{T}^d$ for any `IsTorusRiemannIntegrable` function. -/
theorem IsTorusRiemannIntegrable.integral_eq_integral_torusHaar {d : ℕ}
    {f : (Fin d → Circle) → ℂ} (hf : IsTorusRiemannIntegrable f) :
    BoxIntegral.integral (torusUnitBox d) BoxIntegral.IntegrationParams.Riemann
      (f ∘ torusParam d) volume.toBoxAdditive.toSMul = ∫ w, f w ∂torusHaar d :=
  (IsTorusRiemannIntegrable.hasIntegral_torusHaar hf).integral_eq

/-- Lower Darboux grid sum bound for `L (∫ w, f w ∂torusHaar d)` on
`unitPartition.prepartition n (torusUnitBox d)` for any continuous $\mathbb{R}$-linear map
$L : \mathbb{C} \to \mathbb{R}$. -/
theorem IsTorusRiemannIntegrable.darboux_lower_le_integral_comp_clm {d : ℕ}
    {f : (Fin d → Circle) → ℂ} (hf : IsTorusRiemannIntegrable f)
    (L : ℂ →L[ℝ] ℝ) (n : ℕ) [NeZero n] :
    let u : (Fin d → ℝ) → ℝ := fun x ↦ L (f (torusParam d x))
    (∑ J ∈ (BoxIntegral.unitPartition.prepartition n (torusUnitBox d)).boxes,
      volume.real (J : Set (Fin d → ℝ)) * sInf (u '' BoxIntegral.Box.Icc J)) ≤
        L (∫ w, f w ∂torusHaar d) := by
  intro u
  let I := torusUnitBox d
  let P := BoxIntegral.unitPartition.prepartition n I
  have hpart : P.IsPartition :=
    BoxIntegral.unitPartition.prepartition_isPartition n (torusUnitBox_hasIntegralVertices d)
  have hu_riem := IsTorusRiemannIntegrable.integrable_comp_clm hf L
  have hu_int : IntegrableOn u (I : Set (Fin d → ℝ)) volume :=
    L.integrable_comp (IsTorusRiemannIntegrable.integrableOn_torusUnitBox hf)
  have hL_eq : L (∫ w, f w ∂torusHaar d) = ∫ x in (I : Set (Fin d → ℝ)), u x := by
    rw [← L.integral_comp_comm (IsTorusRiemannIntegrable.integrable_torusHaar hf),
      integral_torusHaar_eq_setIntegral_torusUnitBox]
  rw [hL_eq, ← hpart.iUnion_eq, BoxIntegral.Prepartition.iUnion_def',
    integral_biUnion_finset P.boxes (fun J _ ↦ J.measurableSet_coe) P.pairwiseDisjoint
      (fun J hJ ↦ hu_int.mono_set (P.le_of_mem' J hJ))]
  refine Finset.sum_le_sum fun J hJ ↦ ?_
  have hJ_le : J ≤ I := P.le_of_mem' J hJ
  have hlow : ∀ x ∈ (J : Set (Fin d → ℝ)), sInf (u '' BoxIntegral.Box.Icc J) ≤ u x := fun x hx ↦
    csInf_le (bddAbove_and_bddBelow_image_Icc_of_riemann hu_riem hJ_le).2
      ⟨x, BoxIntegral.Box.coe_subset_Icc hx, rfl⟩
  simpa only [setIntegral_const, smul_eq_mul] using
    setIntegral_mono_on (integrableOn_const J.isBounded.measure_lt_top.ne)
      (hu_int.mono_set hJ_le) J.measurableSet_coe hlow

open scoped Pointwise in
/-- Upper Darboux grid sum bound for `L (∫ w, f w ∂torusHaar d)` on
`unitPartition.prepartition n (torusUnitBox d)` for any continuous $\mathbb{R}$-linear map
$L : \mathbb{C} \to \mathbb{R}$. -/
theorem IsTorusRiemannIntegrable.integral_comp_clm_le_darboux_upper {d : ℕ}
    {f : (Fin d → Circle) → ℂ} (hf : IsTorusRiemannIntegrable f)
    (L : ℂ →L[ℝ] ℝ) (n : ℕ) [NeZero n] :
    let u : (Fin d → ℝ) → ℝ := fun x ↦ L (f (torusParam d x))
    L (∫ w, f w ∂torusHaar d) ≤
      ∑ J ∈ (BoxIntegral.unitPartition.prepartition n (torusUnitBox d)).boxes,
        volume.real (J : Set (Fin d → ℝ)) * sSup (u '' BoxIntegral.Box.Icc J) := by
  intro u
  have hneg : (∑ J ∈ (BoxIntegral.unitPartition.prepartition n (torusUnitBox d)).boxes,
      volume.real (J : Set (Fin d → ℝ)) * sInf ((fun x ↦ -u x) '' BoxIntegral.Box.Icc J)) ≤
      -L (∫ w, f w ∂torusHaar d) :=
    IsTorusRiemannIntegrable.darboux_lower_le_integral_comp_clm hf (-L) n
  have himg (J : BoxIntegral.Box (Fin d)) :
      sInf ((fun x ↦ -u x) '' BoxIntegral.Box.Icc J) = -sSup (u '' BoxIntegral.Box.Icc J) := by
    have heq : ((fun x ↦ -u x) '' BoxIntegral.Box.Icc J) = -(u '' BoxIntegral.Box.Icc J) := by
      ext y; simp [Set.mem_neg, neg_eq_iff_eq_neg]
    rw [heq, Real.sInf_neg]
  have hsum_eq : (∑ J ∈ (BoxIntegral.unitPartition.prepartition n (torusUnitBox d)).boxes,
      volume.real (J : Set (Fin d → ℝ)) *
        sInf ((fun x ↦ -u x) '' BoxIntegral.Box.Icc J)) =
      -(∑ J ∈ (BoxIntegral.unitPartition.prepartition n (torusUnitBox d)).boxes,
        volume.real (J : Set (Fin d → ℝ)) * sSup (u '' BoxIntegral.Box.Icc J)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun J _ ↦ by rw [himg J, mul_neg]
  rw [hsum_eq] at hneg
  linarith

/-- Pointwise Darboux sandwich `sInf (u '' Box.Icc J) ≤ u x ≤ sSup (u '' Box.Icc J)` on any subbox
`J ≤ torusUnitBox d` for `u x = L (f (torusParam d x))`. -/
theorem IsTorusRiemannIntegrable.mem_Icc_sInf_sSup_comp_clm {d : ℕ}
    {f : (Fin d → Circle) → ℂ} (hf : IsTorusRiemannIntegrable f)
    (L : ℂ →L[ℝ] ℝ) {J : BoxIntegral.Box (Fin d)} (hJ : J ≤ torusUnitBox d)
    {x : Fin d → ℝ} (hx : x ∈ BoxIntegral.Box.Icc J) :
    let u : (Fin d → ℝ) → ℝ := fun y ↦ L (f (torusParam d y))
    sInf (u '' BoxIntegral.Box.Icc J) ≤ u x ∧ u x ≤ sSup (u '' BoxIntegral.Box.Icc J) := by
  intro u
  have hbdd := bddAbove_and_bddBelow_image_Icc_of_riemann
    (IsTorusRiemannIntegrable.integrable_comp_clm hf L) hJ
  exact ⟨csInf_le hbdd.2 ⟨x, hx, rfl⟩, le_csSup hbdd.1 ⟨x, hx, rfl⟩⟩

/-! ### Unimodular phase selection, $L^2$/$L^4$ moments, and $L^1$–$L^4$ interpolation -/

/-- The normalized $L^1$ constant $c_d := d^{-1} \int_{\mathbb{T}^d} \bigl|\sum_{j=1}^d w_j\bigr|
\, dm_d(w)$. -/
noncomputable def phaseSelectionConstant (d : ℕ) : ℝ :=
  (d : ℝ)⁻¹ * ∫ w : Fin d → Circle, ‖∑ j : Fin d, (w j : ℂ)‖ ∂torusHaar d

/-- Definitional formula for `phaseSelectionConstant`. -/
theorem phaseSelectionConstant_def (d : ℕ) :
    phaseSelectionConstant d =
      (d : ℝ)⁻¹ * ∫ w : Fin d → Circle, ‖∑ j : Fin d, (w j : ℂ)‖ ∂torusHaar d := by rfl

/-- At `d = 0`, `phaseSelectionConstant 0 = 0`. -/
@[simp, grind =]
theorem phaseSelectionConstant_zero : phaseSelectionConstant 0 = 0 := by
  simp [phaseSelectionConstant]

/-- Unimodular phase-selection map $\Gamma : \mathbb{T}^d \to \mathbb{T}$ associated with real
coefficients $\varepsilon : \mathrm{Fin}\, d \to \mathbb{R}$, equal to $\overline{S(w)} / |S(w)|$
when $S(w) := \sum_j \varepsilon_j w_j \neq 0$ and to $1$ when $S(w) = 0$. -/
noncomputable def phaseSelectionMap {d : ℕ} (ε : Fin d → ℝ) (w : Fin d → Circle) : Circle :=
  let S : ℂ := ∑ j : Fin d, (ε j : ℂ) * (w j : ℂ)
  if h : S = 0 then 1 else ⟨starRingEnd ℂ S / (‖S‖ : ℂ), by
    change starRingEnd ℂ S / (‖S‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, RCLike.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg S), div_self (norm_ne_zero_iff.mpr h)]⟩

/-- Definitional formula for `phaseSelectionMap`. -/
theorem phaseSelectionMap_def {d : ℕ} (ε : Fin d → ℝ) (w : Fin d → Circle) :
    phaseSelectionMap ε w =
      let S : ℂ := ∑ j : Fin d, (ε j : ℂ) * (w j : ℂ)
      if h : S = 0 then 1 else ⟨starRingEnd ℂ S / (‖S‖ : ℂ), by
        change starRingEnd ℂ S / (‖S‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm, norm_div, RCLike.norm_conj, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg S), div_self (norm_ne_zero_iff.mpr h)]⟩ := by rfl

/-- Coercion of `phaseSelectionMap ε w` to `ℂ` when the weighted sum vanishes. -/
theorem coe_phaseSelectionMap_of_eq_zero {d : ℕ} {ε : Fin d → ℝ} {w : Fin d → Circle}
    (h : (∑ j : Fin d, (ε j : ℂ) * (w j : ℂ)) = 0) :
    (phaseSelectionMap ε w : ℂ) = 1 := by simp [phaseSelectionMap, h]

/-- Coercion of `phaseSelectionMap ε w` to `ℂ` when the weighted sum is nonzero. -/
theorem coe_phaseSelectionMap_of_ne_zero {d : ℕ} {ε : Fin d → ℝ} {w : Fin d → Circle}
    (h : (∑ j : Fin d, (ε j : ℂ) * (w j : ℂ)) ≠ 0) :
    (phaseSelectionMap ε w : ℂ) = starRingEnd ℂ (∑ j : Fin d, (ε j : ℂ) * (w j : ℂ)) /
      (‖∑ j : Fin d, (ε j : ℂ) * (w j : ℂ)‖ : ℂ) := by simp [phaseSelectionMap, h]

private lemma coe_phaseSelectionMap_mul_sum {d : ℕ} (ε : Fin d → ℝ) (w : Fin d → Circle) :
    (phaseSelectionMap ε w : ℂ) * (∑ j : Fin d, (ε j : ℂ) * (w j : ℂ)) =
      (‖∑ j : Fin d, (ε j : ℂ) * (w j : ℂ)‖ : ℂ) := by
  set S : ℂ := ∑ j : Fin d, (ε j : ℂ) * (w j : ℂ)
  by_cases hS : S = 0
  · simp [coe_phaseSelectionMap_of_eq_zero hS, S, hS]
  · rw [coe_phaseSelectionMap_of_ne_zero hS]
    change (starRingEnd ℂ S / (‖S‖ : ℂ)) * S = (‖S‖ : ℂ)
    rw [div_mul_eq_mul_div, Complex.conj_mul', pow_two,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hS))]

private lemma continuous_phaseSum {d : ℕ} (ε : Fin d → ℝ) :
    Continuous (fun w : Fin d → Circle ↦ ∑ j : Fin d, (ε j : ℂ) * (w j : ℂ)) := by fun_prop

/-- `phaseSelectionMap ε` is Borel measurable on `Fin d → Circle`. -/
@[fun_prop]
theorem measurable_phaseSelectionMap {d : ℕ} (ε : Fin d → ℝ) :
    Measurable (phaseSelectionMap ε) := by
  let S : (Fin d → Circle) → ℂ := fun w ↦ ∑ j : Fin d, (ε j : ℂ) * (w j : ℂ)
  have hS_cont : Continuous S := continuous_phaseSum ε
  have hbranch_meas : Measurable (fun w : Fin d → Circle ↦ starRingEnd ℂ (S w) / (‖S w‖ : ℂ)) :=
    (Complex.continuous_conj.comp hS_cont).measurable.div
      (Complex.continuous_ofReal.comp hS_cont.norm).measurable
  have heq : (fun w : Fin d → Circle ↦ (phaseSelectionMap ε w : ℂ)) =
      fun w ↦ if S w = 0 then (1 : ℂ) else starRingEnd ℂ (S w) / (‖S w‖ : ℂ) := funext fun w ↦ by
    by_cases hw : S w = 0
    · simp [S, coe_phaseSelectionMap_of_eq_zero hw, hw]
    · simp [S, coe_phaseSelectionMap_of_ne_zero hw, hw]
  exact Circle.measurable_iff.mpr (heq ▸ Measurable.ite
    (isClosed_singleton.preimage hS_cont).measurableSet measurable_const hbranch_meas)

private instance instNullSingletonClassCircleHaar : NullSingletonClass circleHaar := by
  refine ⟨fun z₀ ↦ ?_⟩
  obtain ⟨t₀, ht₀, htz⟩ := (bijOn_torusParam_torusUnitBox 1).surjOn (mem_univ (fun _ : Fin 1 ↦ z₀))
  have hz₀_eq : z₀ = Real.fourierChar (t₀ 0) := (congr_fun htz 0).symm
  have hinj : InjOn Real.fourierChar (Ioc (0 : ℝ) 1) := fun x hx y hy hxy ↦ by
    have h1 : 2 * Real.pi * x ∈ Ioc 0 (2 * Real.pi) :=
      ⟨mul_pos Real.two_pi_pos hx.1, mul_le_of_le_one_right Real.two_pi_pos.le hx.2⟩
    have h2 : 2 * Real.pi * y ∈ Ioc 0 (2 * Real.pi) :=
      ⟨mul_pos Real.two_pi_pos hy.1, mul_le_of_le_one_right Real.two_pi_pos.le hy.2⟩
    exact mul_left_cancel₀ Real.two_pi_pos.ne'
      (Circle.exp_injOn_Ioc (by linarith : 2 * Real.pi - 0 ≤ 2 * Real.pi) h1 h2 hxy)
  rw [hz₀_eq, ← measurePreserving_fourierChar_Ioc.map_eq,
    Measure.map_apply Real.continuous_fourierChar.measurable (measurableSet_singleton _),
    Measure.restrict_apply (Real.continuous_fourierChar.measurable (measurableSet_singleton _))]
  refine measure_mono_null (fun t ⟨ht_eq, ht_mem⟩ ↦ ?_) (measure_singleton (t₀ 0))
  have ht₀0 := (mem_torusUnitBox_iff.mp ht₀) 0
  exact mem_singleton_iff.mpr (hinj ht_mem ⟨ht₀0.1, ht₀0.2⟩ (mem_preimage.mp ht_eq))

/-- For $d \ge 1$ and $\varepsilon_j \in \{-1, 1\}$, the zero set
$\mathcal{N} = \{w \in \mathbb{T}^d : \sum_{j=1}^d \varepsilon_j w_j = 0\}$ has `torusHaar d`
measure zero. -/
theorem torusHaar_phaseSum_eq_zero {d : ℕ} (hd : 1 ≤ d) {ε : Fin d → ℝ}
    (hε : ∀ j : Fin d, ε j = -1 ∨ ε j = 1) :
    torusHaar d {w : Fin d → Circle | ∑ j : Fin d, (ε j : ℂ) * (w j : ℂ) = 0} = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  let N : Set (Fin (m + 1) → Circle) := {w | ∑ j : Fin (m + 1), (ε j : ℂ) * (w j : ℂ) = 0}
  have hN_meas : MeasurableSet N :=
    (isClosed_singleton.preimage (continuous_phaseSum ε)).measurableSet
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Circle) 0).symm
  rw [← (measurePreserving_cons_torusHaar m).map_eq, Measure.map_apply e.measurable hN_meas,
    Measure.prod_apply_symm (e.measurable hN_meas)]
  have hε0_ne : (ε 0 : ℂ) ≠ 0 := by rcases hε 0 with h0 | h0 <;> simp [h0]
  have hfiber_zero (w' : Fin m → Circle) :
      circleHaar ((fun z : Circle ↦ (z, w')) ⁻¹' (e ⁻¹' N)) = 0 := by
    refine Set.Subsingleton.measure_zero (fun z₁ hz₁ z₂ hz₂ ↦ ?_) circleHaar
    have h₁ : ∑ j : Fin (m + 1), (ε j : ℂ) * ((e (z₁, w') j : Circle) : ℂ) = 0 := hz₁
    have h₂ : ∑ j : Fin (m + 1), (ε j : ℂ) * ((e (z₂, w') j : Circle) : ℂ) = 0 := hz₂
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.sum_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]
      at h₁ h₂
    have hdiff : (ε 0 : ℂ) * ((z₁ : ℂ) - (z₂ : ℂ)) = 0 := by linear_combination h₁ - h₂
    exact Circle.ext (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hε0_ne))
  simp [hfiber_zero]

/-- Fourier coefficient identity $\int_{\mathbb{T}^d} \Gamma(w) w_j \, dm_d(w) = c_d \varepsilon_j$
for every coordinate $j \in \mathrm{Fin}\, d$. -/
theorem integral_phaseSelectionMap_mul_coord {d : ℕ} (hd : 1 ≤ d) {ε : Fin d → ℝ}
    (hε : ∀ j : Fin d, ε j = -1 ∨ ε j = 1) (j : Fin d) :
    (∫ w, (phaseSelectionMap ε w : ℂ) * (w j : ℂ) ∂torusHaar d) =
      (phaseSelectionConstant d : ℂ) * (ε j : ℂ) := by
  let u := signToCircle ε
  let ones : Fin d → ℝ := fun _ ↦ 1
  have hu_sum (v : Fin d → Circle) :
      (∑ ℓ : Fin d, (ε ℓ : ℂ) * ((u ℓ * v ℓ : Circle) : ℂ)) = ∑ ℓ : Fin d, (v ℓ : ℂ) :=
    Finset.sum_congr rfl fun ℓ _ ↦ by
      rw [Circle.coe_mul, coe_signToCircle_of_mem (hε ℓ), ← mul_assoc]
      rcases hε ℓ with hneg | hpos <;> [rw [hneg]; rw [hpos]] <;> push_cast <;> ring
  have hΓ_shift (v : Fin d → Circle) :
      phaseSelectionMap ε (fun ℓ ↦ u ℓ * v ℓ) = phaseSelectionMap ones v := by
    apply Circle.ext
    have h1 : (∑ ℓ : Fin d, (ones ℓ : ℂ) * (v ℓ : ℂ)) = ∑ ℓ : Fin d, (v ℓ : ℂ) := by simp [ones]
    by_cases hv : (∑ ℓ : Fin d, (v ℓ : ℂ)) = 0
    · rw [coe_phaseSelectionMap_of_eq_zero ((hu_sum v).trans hv),
        coe_phaseSelectionMap_of_eq_zero (h1.trans hv)]
    · rw [coe_phaseSelectionMap_of_ne_zero (hu_sum v ▸ hv),
        coe_phaseSelectionMap_of_ne_zero (h1 ▸ hv), hu_sum, h1]
  have hchange : (∫ w, (phaseSelectionMap ε w : ℂ) * (w j : ℂ) ∂torusHaar d) =
      (ε j : ℂ) * ∫ v, (phaseSelectionMap ones v : ℂ) * (v j : ℂ) ∂torusHaar d := by
    rw [← integral_mul_left_torusHaar u (fun w ↦ (phaseSelectionMap ε w : ℂ) * (w j : ℂ)),
      ← integral_const_mul]
    congr 1 with v; rw [hΓ_shift, Circle.coe_mul, coe_signToCircle_of_mem (hε j)]; ring
  let I_coord (k : Fin d) : ℂ := ∫ v, (phaseSelectionMap ones v : ℂ) * (v k : ℂ) ∂torusHaar d
  have hI_perm (k : Fin d) : I_coord k = I_coord j := by
    let σ : Equiv.Perm (Fin d) := Equiv.swap j k
    have hΓ_perm (v : Fin d → Circle) :
        phaseSelectionMap ones (fun ℓ ↦ v (σ ℓ)) = phaseSelectionMap ones v := by
      apply Circle.ext
      have hsum_perm : (∑ ℓ : Fin d, (ones ℓ : ℂ) * (v (σ ℓ) : ℂ)) =
          ∑ ℓ : Fin d, (ones ℓ : ℂ) * (v ℓ : ℂ) := by
        simpa [ones] using Equiv.sum_comp σ (fun ℓ : Fin d ↦ (v ℓ : ℂ))
      by_cases hv : (∑ ℓ : Fin d, (ones ℓ : ℂ) * (v ℓ : ℂ)) = 0
      · rw [coe_phaseSelectionMap_of_eq_zero (hsum_perm.trans hv),
          coe_phaseSelectionMap_of_eq_zero hv]
      · rw [coe_phaseSelectionMap_of_ne_zero (hsum_perm.symm ▸ hv),
          coe_phaseSelectionMap_of_ne_zero hv, hsum_perm]
    dsimp only [I_coord]
    rw [← integral_perm_torusHaar σ (fun v ↦ (phaseSelectionMap ones v : ℂ) * (v j : ℂ))]
    congr 1 with v; rw [hΓ_perm v]; simp [σ, Equiv.swap_apply_left]
  have hint_coord (k : Fin d) :
      Integrable (fun v : Fin d → Circle ↦ (phaseSelectionMap ones v : ℂ) * (v k : ℂ))
        (torusHaar d) :=
    ⟨((Circle.measurable_coe.comp (measurable_phaseSelectionMap ones)).mul
        (Circle.measurable_coe.comp (measurable_pi_apply k))).aestronglyMeasurable,
      .of_bounded (C := 1) (Eventually.of_forall fun _ ↦ by simp)⟩
  have hsum_I : (d : ℂ) * I_coord j =
      ((∫ v : Fin d → Circle, ‖∑ k : Fin d, (v k : ℂ)‖ ∂torusHaar d : ℝ) : ℂ) := by
    calc (d : ℂ) * I_coord j = ∑ k : Fin d, I_coord k := by
          rw [← Finset.sum_congr rfl fun k _ ↦ (hI_perm k).symm]; simp
      _ = ∫ v, (∑ k : Fin d, (phaseSelectionMap ones v : ℂ) * (v k : ℂ)) ∂torusHaar d :=
          (integral_finsetSum Finset.univ fun k _ ↦ hint_coord k).symm
      _ = ∫ v, (‖∑ k : Fin d, (v k : ℂ)‖ : ℂ) ∂torusHaar d := by
          congr 1 with v; rw [← Finset.mul_sum]
          simpa [ones] using coe_phaseSelectionMap_mul_sum ones v
      _ = _ := integral_ofReal
  have hI_val : I_coord j = (phaseSelectionConstant d : ℂ) := by
    rw [phaseSelectionConstant_def, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
      ← hsum_I, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))]
  rw [hchange]; change (ε j : ℂ) * I_coord j = (phaseSelectionConstant d : ℂ) * (ε j : ℂ)
  rw [hI_val, mul_comm]

private lemma integral_circleHaar_zpow_of_ne_zero {n : ℤ} (hn : n ≠ 0) :
    (∫ z : Circle, ((z ^ n : Circle) : ℂ) ∂circleHaar) = 0 := by
  let u₀ : Circle := Circle.exp (Real.pi / (n : ℝ))
  have hu₀_pow : ((u₀ ^ n : Circle) : ℂ) = -1 := by
    rw [← Circle.exp_intCast_mul (Real.pi / (n : ℝ)) n,
      mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hn), Circle.coe_exp, Complex.exp_pi_mul_I]
  let J : ℂ := ∫ z : Circle, ((z ^ n : Circle) : ℂ) ∂circleHaar
  have hshift : J = -J := by
    calc J = ∫ z : Circle, (((u₀ * z) ^ n : Circle) : ℂ) ∂circleHaar :=
          (integral_mul_left_eq_self (fun z : Circle ↦ ((z ^ n : Circle) : ℂ)) u₀).symm
      _ = ∫ z : Circle, ((u₀ ^ n : Circle) : ℂ) * ((z ^ n : Circle) : ℂ) ∂circleHaar := by
          congr 1 with z; rw [mul_zpow, Circle.coe_mul]
      _ = -J := by rw [integral_const_mul, hu₀_pow, neg_one_mul]
  exact CharZero.eq_neg_self_iff.mp hshift

private lemma integral_circleHaar_coe : (∫ z : Circle, (z : ℂ) ∂circleHaar) = 0 := by
  simpa using integral_circleHaar_zpow_of_ne_zero (n := 1) one_ne_zero

private lemma integral_circleHaar_conj :
    (∫ z : Circle, starRingEnd ℂ (z : ℂ) ∂circleHaar) = 0 := by
  have heq : (fun z : Circle ↦ ((z ^ (-1 : ℤ) : Circle) : ℂ)) =
      fun z : Circle ↦ starRingEnd ℂ (z : ℂ) :=
    funext fun z ↦ by rw [zpow_neg_one, Circle.coe_inv_eq_conj]
  exact heq ▸ integral_circleHaar_zpow_of_ne_zero (n := -1) (by norm_num)

private lemma integral_circleHaar_sq : (∫ z : Circle, (z : ℂ) ^ 2 ∂circleHaar) = 0 := by
  have heq : (fun z : Circle ↦ ((z ^ (2 : ℤ) : Circle) : ℂ)) = fun z : Circle ↦ (z : ℂ) ^ 2 :=
    funext fun z ↦ by rw [zpow_two, Circle.coe_mul, sq]
  exact heq ▸ integral_circleHaar_zpow_of_ne_zero (n := 2) (by norm_num)

private lemma integral_circleHaar_conj_sq :
    (∫ z : Circle, (starRingEnd ℂ (z : ℂ)) ^ 2 ∂circleHaar) = 0 := by
  have heq : (fun z : Circle ↦ ((z ^ (-2 : ℤ) : Circle) : ℂ)) =
      fun z : Circle ↦ (starRingEnd ℂ (z : ℂ)) ^ 2 := funext fun z ↦ by
    have : z ^ (-2 : ℤ) = (z⁻¹) ^ (2 : ℕ) := by group
    rw [this, Circle.coe_pow, Circle.coe_inv_eq_conj]
  exact heq ▸ integral_circleHaar_zpow_of_ne_zero (n := -2) (by norm_num)

private lemma norm_add_sq_on_circle (S : ℂ) (z : Circle) :
    ((‖(z : ℂ) + S‖ ^ 2 : ℝ) : ℂ) =
      ((1 + ‖S‖ ^ 2 : ℝ) : ℂ) + starRingEnd ℂ S * (z : ℂ) + S * starRingEnd ℂ (z : ℂ) := by
  have hz : (z : ℂ) * starRingEnd ℂ (z : ℂ) = 1 := by
    rw [Complex.mul_conj', Circle.norm_coe, Complex.ofReal_one, one_pow]
  calc ((‖(z : ℂ) + S‖ ^ 2 : ℝ) : ℂ) = (‖(z : ℂ) + S‖ : ℂ) ^ 2 := by push_cast; rfl
    _ = ((z : ℂ) + S) * starRingEnd ℂ ((z : ℂ) + S) := (Complex.mul_conj' ((z : ℂ) + S)).symm
    _ = (z : ℂ) * starRingEnd ℂ (z : ℂ) + S * starRingEnd ℂ S +
          starRingEnd ℂ S * (z : ℂ) + S * starRingEnd ℂ (z : ℂ) := by rw [map_add]; ring
    _ = ((1 + ‖S‖ ^ 2 : ℝ) : ℂ) + starRingEnd ℂ S * (z : ℂ) + S * starRingEnd ℂ (z : ℂ) := by
          rw [hz, Complex.mul_conj' S]; push_cast; ring

private lemma integral_circleHaar_norm_add_sq (S : ℂ) :
    (∫ z : Circle, ‖(z : ℂ) + S‖ ^ 2 ∂circleHaar) = 1 + ‖S‖ ^ 2 := by
  have hc (g : Circle → ℂ) (hg : Continuous g) : Integrable g circleHaar :=
    hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  have halg (z : Circle) : ((‖(z : ℂ) + S‖ ^ 2 : ℝ) : ℂ) =
      ((1 + ‖S‖ ^ 2 : ℝ) : ℂ) + (starRingEnd ℂ S * (z : ℂ) + S * starRingEnd ℂ (z : ℂ)) := by
    rw [norm_add_sq_on_circle S z, add_assoc]
  refine Complex.ofReal_inj.mp ?_
  calc ((∫ z : Circle, ‖(z : ℂ) + S‖ ^ 2 ∂circleHaar : ℝ) : ℂ)
      = ∫ z : Circle, ((‖(z : ℂ) + S‖ ^ 2 : ℝ) : ℂ) ∂circleHaar := integral_ofReal.symm
    _ = ∫ z : Circle, (((1 + ‖S‖ ^ 2 : ℝ) : ℂ) +
          (starRingEnd ℂ S * (z : ℂ) + S * starRingEnd ℂ (z : ℂ))) ∂circleHaar :=
        integral_congr_ae (Eventually.of_forall halg)
    _ = ((1 + ‖S‖ ^ 2 : ℝ) : ℂ) := by
        rw [integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
          integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
          integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
          integral_circleHaar_coe, integral_circleHaar_conj]; simp

private lemma integral_circleHaar_norm_add_pow_four (S : ℂ) :
    (∫ z : Circle, ‖(z : ℂ) + S‖ ^ 4 ∂circleHaar) = 1 + 4 * ‖S‖ ^ 2 + ‖S‖ ^ 4 := by
  have hc (g : Circle → ℂ) (hg : Continuous g) : Integrable g circleHaar :=
    hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  have halg (z : Circle) : ((‖(z : ℂ) + S‖ ^ 4 : ℝ) : ℂ) =
      ((1 + 4 * ‖S‖ ^ 2 + ‖S‖ ^ 4 : ℝ) : ℂ) +
        ((2 * ((1 + ‖S‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ S) * (z : ℂ) +
          ((2 * ((1 + ‖S‖ ^ 2 : ℝ) : ℂ) * S) * starRingEnd ℂ (z : ℂ) +
            ((starRingEnd ℂ S) ^ 2 * (z : ℂ) ^ 2 +
              S ^ 2 * (starRingEnd ℂ (z : ℂ)) ^ 2))) := by
    have hz : (z : ℂ) * starRingEnd ℂ (z : ℂ) = 1 := by
      rw [Complex.mul_conj', Circle.norm_coe, Complex.ofReal_one, one_pow]
    have hpow4 : ((‖(z : ℂ) + S‖ ^ 4 : ℝ) : ℂ) = (((‖(z : ℂ) + S‖ ^ 2 : ℝ) : ℂ)) ^ 2 := by
      push_cast; ring
    have hmid : (starRingEnd ℂ S * (z : ℂ)) * (S * starRingEnd ℂ (z : ℂ)) = (‖S‖ : ℂ) ^ 2 := by
      calc (starRingEnd ℂ S * (z : ℂ)) * (S * starRingEnd ℂ (z : ℂ))
          = (S * starRingEnd ℂ S) * ((z : ℂ) * starRingEnd ℂ (z : ℂ)) := by ring
        _ = (‖S‖ : ℂ) ^ 2 := by rw [Complex.mul_conj' S, hz, mul_one]
    rw [hpow4, norm_add_sq_on_circle S z]
    calc (((1 + ‖S‖ ^ 2 : ℝ) : ℂ) + starRingEnd ℂ S * (z : ℂ) + S * starRingEnd ℂ (z : ℂ)) ^ 2
        = (((1 + ‖S‖ ^ 2 : ℝ) : ℂ)) ^ 2 +
            2 * ((starRingEnd ℂ S * (z : ℂ)) * (S * starRingEnd ℂ (z : ℂ))) +
            (2 * ((1 + ‖S‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ S) * (z : ℂ) +
            (2 * ((1 + ‖S‖ ^ 2 : ℝ) : ℂ) * S) * starRingEnd ℂ (z : ℂ) +
            (starRingEnd ℂ S) ^ 2 * (z : ℂ) ^ 2 +
            S ^ 2 * (starRingEnd ℂ (z : ℂ)) ^ 2 := by ring
      _ = _ := by rw [hmid]; push_cast; ring
  refine Complex.ofReal_inj.mp ?_
  calc ((∫ z : Circle, ‖(z : ℂ) + S‖ ^ 4 ∂circleHaar : ℝ) : ℂ)
      = ∫ z : Circle, ((‖(z : ℂ) + S‖ ^ 4 : ℝ) : ℂ) ∂circleHaar := integral_ofReal.symm
    _ = ∫ z : Circle, (((1 + 4 * ‖S‖ ^ 2 + ‖S‖ ^ 4 : ℝ) : ℂ) +
          ((2 * ((1 + ‖S‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ S) * (z : ℂ) +
            ((2 * ((1 + ‖S‖ ^ 2 : ℝ) : ℂ) * S) * starRingEnd ℂ (z : ℂ) +
              ((starRingEnd ℂ S) ^ 2 * (z : ℂ) ^ 2 +
                S ^ 2 * (starRingEnd ℂ (z : ℂ)) ^ 2)))) ∂circleHaar :=
        integral_congr_ae (Eventually.of_forall halg)
    _ = ((1 + 4 * ‖S‖ ^ 2 + ‖S‖ ^ 4 : ℝ) : ℂ) := by
        rw [integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
          integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
          integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
          integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
          integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
          integral_const_mul, integral_const_mul, integral_circleHaar_coe,
          integral_circleHaar_conj, integral_circleHaar_sq, integral_circleHaar_conj_sq]; simp

/-- Exact $L^2$ moment $\int_{\mathbb{T}^d} \bigl|\sum_{j=1}^d w_j\bigr|^2 \, dm_d(w) = d$. -/
theorem integral_norm_coordSum_sq (d : ℕ) :
    (∫ w : Fin d → Circle, ‖∑ j : Fin d, (w j : ℂ)‖ ^ 2 ∂torusHaar d) = (d : ℝ) := by
  induction d with
  | zero => simp
  | succ m ih =>
    have hcont : Continuous (fun p : Circle × (Fin m → Circle) ↦
        ‖(p.1 : ℂ) + ∑ j : Fin m, (p.2 j : ℂ)‖ ^ 2) := by fun_prop
    calc (∫ w : Fin (m + 1) → Circle, ‖∑ j : Fin (m + 1), (w j : ℂ)‖ ^ 2 ∂torusHaar (m + 1))
        = ∫ p : Circle × (Fin m → Circle), ‖∑ j : Fin (m + 1),
            (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Circle) 0).symm p j :
              Circle) : ℂ)‖ ^ 2 ∂circleHaar.prod (torusHaar m) :=
          ((measurePreserving_cons_torusHaar m).integral_comp'
            (fun w : Fin (m + 1) → Circle ↦ ‖∑ j : Fin (m + 1), (w j : ℂ)‖ ^ 2)).symm
      _ = ∫ p : Circle × (Fin m → Circle),
            ‖(p.1 : ℂ) + ∑ j : Fin m, (p.2 j : ℂ)‖ ^ 2 ∂circleHaar.prod (torusHaar m) :=
          integral_congr_ae (Eventually.of_forall fun p ↦ by
            simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.sum_univ_succ])
      _ = ∫ w' : Fin m → Circle, (1 + ‖∑ j : Fin m, (w' j : ℂ)‖ ^ 2) ∂torusHaar m := by
          rw [integral_prod_symm _ (hcont.integrable_of_hasCompactSupport (.of_compactSpace _))]
          exact integral_congr_ae (Eventually.of_forall fun w' ↦
            integral_circleHaar_norm_add_sq (∑ j : Fin m, (w' j : ℂ)))
      _ = ((m + 1 : ℕ) : ℝ) := by
          have hint_sq : Integrable (fun w' : Fin m → Circle ↦ ‖∑ j : Fin m, (w' j : ℂ)‖ ^ 2)
              (torusHaar m) :=
            Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
          rw [integral_add (integrable_const 1) hint_sq, integral_const, probReal_univ, smul_eq_mul,
            mul_one, ih, Nat.cast_succ, add_comm]

/-- Exact $L^4$ moment $\int_{\mathbb{T}^d} \bigl|\sum_{j=1}^d w_j\bigr|^4 \, dm_d(w) =
2d^2 - d$. -/
theorem integral_norm_coordSum_pow_four (d : ℕ) :
    (∫ w : Fin d → Circle, ‖∑ j : Fin d, (w j : ℂ)‖ ^ 4 ∂torusHaar d) =
      2 * (d : ℝ) ^ 2 - (d : ℝ) := by
  induction d with
  | zero => simp
  | succ m ih =>
    have hcont : Continuous (fun p : Circle × (Fin m → Circle) ↦
        ‖(p.1 : ℂ) + ∑ j : Fin m, (p.2 j : ℂ)‖ ^ 4) := by fun_prop
    have hinner (w' : Fin m → Circle) :
        (∫ z : Circle, ‖(z : ℂ) + ∑ j : Fin m, (w' j : ℂ)‖ ^ 4 ∂circleHaar) =
          1 + (4 * ‖∑ j : Fin m, (w' j : ℂ)‖ ^ 2 + ‖∑ j : Fin m, (w' j : ℂ)‖ ^ 4) := by
      rw [integral_circleHaar_norm_add_pow_four, add_assoc]
    calc (∫ w : Fin (m + 1) → Circle, ‖∑ j : Fin (m + 1), (w j : ℂ)‖ ^ 4 ∂torusHaar (m + 1))
        = ∫ p : Circle × (Fin m → Circle), ‖∑ j : Fin (m + 1),
            (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Circle) 0).symm p j :
              Circle) : ℂ)‖ ^ 4 ∂circleHaar.prod (torusHaar m) :=
          ((measurePreserving_cons_torusHaar m).integral_comp'
            (fun w : Fin (m + 1) → Circle ↦ ‖∑ j : Fin (m + 1), (w j : ℂ)‖ ^ 4)).symm
      _ = ∫ p : Circle × (Fin m → Circle),
            ‖(p.1 : ℂ) + ∑ j : Fin m, (p.2 j : ℂ)‖ ^ 4 ∂circleHaar.prod (torusHaar m) :=
          integral_congr_ae (Eventually.of_forall fun p ↦ by
            simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.sum_univ_succ])
      _ = ∫ w' : Fin m → Circle,
            (1 + (4 * ‖∑ j : Fin m, (w' j : ℂ)‖ ^ 2 + ‖∑ j : Fin m, (w' j : ℂ)‖ ^ 4))
              ∂torusHaar m := by
          rw [integral_prod_symm _ (hcont.integrable_of_hasCompactSupport (.of_compactSpace _))]
          exact integral_congr_ae (Eventually.of_forall hinner)
      _ = 2 * ((m + 1 : ℕ) : ℝ) ^ 2 - ((m + 1 : ℕ) : ℝ) := by
          have hc (g : (Fin m → Circle) → ℝ) (hg : Continuous g) : Integrable g (torusHaar m) :=
            hg.integrable_of_hasCompactSupport (.of_compactSpace _)
          rw [integral_add (integrable_const 1) (hc _ (by fun_prop)),
            integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)), integral_const, probReal_univ,
            smul_eq_mul, mul_one, integral_const_mul, integral_norm_coordSum_sq m, ih,
            Nat.cast_succ]; ring

private lemma sq_integral_mul_le_of_continuous {d : ℕ} {f g : (Fin d → Circle) → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ w, f w * g w ∂torusHaar d) ^ 2 ≤
      (∫ w, f w ^ 2 ∂torusHaar d) * (∫ w, g w ^ 2 ∂torusHaar d) := by
  let A : ℝ := ∫ w, f w ^ 2 ∂torusHaar d
  let B : ℝ := ∫ w, f w * g w ∂torusHaar d
  let C : ℝ := ∫ w, g w ^ 2 ∂torusHaar d
  have hf2 : Integrable (fun w ↦ f w ^ 2) (torusHaar d) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have hfg : Integrable (fun w ↦ f w * g w) (torusHaar d) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have hg2 : Integrable (fun w ↦ g w ^ 2) (torusHaar d) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have hquad (t : ℝ) : 0 ≤ A - 2 * t * B + t ^ 2 * C := by
    have hnonneg : 0 ≤ ∫ w, (f w - t * g w) ^ 2 ∂torusHaar d :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexpand : (fun w ↦ (f w - t * g w) ^ 2) =
        fun w ↦ (f w ^ 2 - (2 * t) * (f w * g w)) + t ^ 2 * g w ^ 2 := funext fun _ ↦ by ring
    have hint_diff : Integrable (fun w ↦ f w ^ 2 - (2 * t) * (f w * g w)) (torusHaar d) :=
      hf2.sub (hfg.const_mul (2 * t))
    have hint_last : Integrable (fun w ↦ t ^ 2 * g w ^ 2) (torusHaar d) := hg2.const_mul (t ^ 2)
    rw [hexpand, integral_add hint_diff hint_last, integral_sub hf2 (hfg.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnonneg
    exact hnonneg
  rcases (integral_nonneg (μ := torusHaar d) fun w ↦ sq_nonneg (g w)).eq_or_lt with hC0 | hC_pos
  · have hC_zero : C = 0 := hC0.symm
    have hB0 : B = 0 := by
      by_contra hB_ne
      have hq := hquad ((A + 1) / (2 * B))
      rw [hC_zero, mul_zero, add_zero] at hq
      have hcancel : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by
        have hne : B ≠ 0 := hB_ne; field_simp [hne]
      linarith
    change B ^ 2 ≤ A * C; rw [hB0, hC_zero]; simp
  · have hmul := mul_nonneg hC_pos.le (hquad (B / C))
    have hsimp : C * (A - 2 * (B / C) * B + (B / C) ^ 2 * C) = A * C - B ^ 2 := by
      have hne : C ≠ 0 := hC_pos.ne'; field_simp [hne]; ring
    linarith

/-- Moment interpolation lower bound $c_d \ge \frac{1}{\sqrt{2d}}$ for every $d \ge 1$. -/
theorem one_div_sqrt_two_mul_le_phaseSelectionConstant {d : ℕ} (hd : 1 ≤ d) :
    1 / Real.sqrt (2 * (d : ℝ)) ≤ phaseSelectionConstant d := by
  let h : (Fin d → Circle) → ℝ := fun w ↦ ‖∑ j : Fin d, (w j : ℂ)‖
  have hh_cont : Continuous h := by fun_prop
  have hh_nonneg (w : Fin d → Circle) : 0 ≤ h w := norm_nonneg _
  let I₁ : ℝ := ∫ w, h w ∂torusHaar d
  let I₂ : ℝ := ∫ w, h w ^ 2 ∂torusHaar d
  let I₃ : ℝ := ∫ w, h w ^ 3 ∂torusHaar d
  let I₄ : ℝ := ∫ w, h w ^ 4 ∂torusHaar d
  have hcs₁ : I₂ ^ 2 ≤ I₁ * I₃ := by
    have hraw := sq_integral_mul_le_of_continuous (f := fun w ↦ Real.sqrt (h w))
      (g := fun w ↦ h w * Real.sqrt (h w)) (by fun_prop) (by fun_prop)
    have hprod : (fun w ↦ Real.sqrt (h w) * (h w * Real.sqrt (h w))) = fun w ↦ h w ^ 2 :=
      funext fun w ↦ by
        calc Real.sqrt (h w) * (h w * Real.sqrt (h w))
            = h w * (Real.sqrt (h w) * Real.sqrt (h w)) := by ring
          _ = h w ^ 2 := by rw [Real.mul_self_sqrt (hh_nonneg w)]; ring
    have hsq₁ : (fun w ↦ Real.sqrt (h w) ^ 2) = h := funext fun w ↦ Real.sq_sqrt (hh_nonneg w)
    have hsq₂ : (fun w ↦ (h w * Real.sqrt (h w)) ^ 2) = fun w ↦ h w ^ 3 := funext fun w ↦ by
      calc (h w * Real.sqrt (h w)) ^ 2 = h w ^ 2 * Real.sqrt (h w) ^ 2 := by ring
        _ = h w ^ 3 := by rw [Real.sq_sqrt (hh_nonneg w)]; ring
    rwa [hprod, hsq₁, hsq₂] at hraw
  have hcs₂ : I₃ ^ 2 ≤ I₂ * I₄ := by
    have hraw := sq_integral_mul_le_of_continuous (f := h) (g := fun w ↦ h w ^ 2)
      hh_cont (by fun_prop)
    have hprod : (fun w ↦ h w * h w ^ 2) = fun w ↦ h w ^ 3 := funext fun _ ↦ by ring
    have hsq₂ : (fun w ↦ (h w ^ 2) ^ 2) = fun w ↦ h w ^ 4 := funext fun _ ↦ by ring
    rwa [hprod, hsq₂] at hraw
  have hI₂_eq : I₂ = (d : ℝ) := integral_norm_coordSum_sq d
  have hI₄_eq : I₄ = 2 * (d : ℝ) ^ 2 - (d : ℝ) := integral_norm_coordSum_pow_four d
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hI₂_pos : 0 < I₂ := hI₂_eq ▸ hd_pos
  have hcomb : I₂ ^ 4 ≤ I₁ ^ 2 * (I₂ * I₄) := by
    calc I₂ ^ 4 = (I₂ ^ 2) ^ 2 := by ring
      _ ≤ (I₁ * I₃) ^ 2 := pow_le_pow_left₀ (sq_nonneg I₂) hcs₁ 2
      _ = I₁ ^ 2 * I₃ ^ 2 := by ring
      _ ≤ I₁ ^ 2 * (I₂ * I₄) := mul_le_mul_of_nonneg_left hcs₂ (sq_nonneg I₁)
  have hd_le : (d : ℝ) ≤ 2 * I₁ ^ 2 := by
    have h1 : I₂ ^ 3 ≤ I₁ ^ 2 * I₄ := by nlinarith
    rw [hI₂_eq, hI₄_eq] at h1
    have h2 : (d : ℝ) ^ 3 ≤ I₁ ^ 2 * (2 * (d : ℝ) ^ 2) := by nlinarith [sq_nonneg I₁]
    nlinarith [pow_pos hd_pos 2]
  have hc_nonneg : 0 ≤ phaseSelectionConstant d :=
    mul_nonneg (inv_nonneg.mpr hd_pos.le) (integral_nonneg hh_nonneg)
  have hsq_le : (1 / Real.sqrt (2 * (d : ℝ))) ^ 2 ≤ (phaseSelectionConstant d) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity), phaseSelectionConstant_def]
    change 1 / (2 * (d : ℝ)) ≤ ((d : ℝ)⁻¹ * I₁) ^ 2
    rw [div_le_iff₀ (by positivity)]
    calc 1 = (d : ℝ)⁻¹ * (d : ℝ) := (inv_mul_cancel₀ hd_pos.ne').symm
      _ ≤ (d : ℝ)⁻¹ * (2 * I₁ ^ 2) := mul_le_mul_of_nonneg_left hd_le (inv_nonneg.mpr hd_pos.le)
      _ = ((d : ℝ)⁻¹ * I₁) ^ 2 * (2 * (d : ℝ)) := by field_simp
  exact le_of_sq_le_sq hsq_le hc_nonneg

/-- Strict positivity $c_d > 0$ of `phaseSelectionConstant d` for every $d \ge 1$. -/
theorem phaseSelectionConstant_pos {d : ℕ} (hd : 1 ≤ d) : 0 < phaseSelectionConstant d := by
  have hd_pos : (0 : ℝ) < 2 * (d : ℝ) := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  exact (div_pos zero_lt_one (Real.sqrt_pos.mpr hd_pos)).trans_le
    (one_div_sqrt_two_mul_le_phaseSelectionConstant hd)

/-- For $d \ge 1$ and $\varepsilon_j \in \{-1, 1\}$, every coordinate product
$w \mapsto \Gamma(w) w_j$ is Riemann integrable on $\mathbb{T}^d$. -/
theorem isTorusRiemannIntegrable_phaseSelectionMap_mul_coord {d : ℕ} (hd : 1 ≤ d)
    {ε : Fin d → ℝ} (hε : ∀ j : Fin d, ε j = -1 ∨ ε j = 1) (j : Fin d) :
    IsTorusRiemannIntegrable fun w ↦ (phaseSelectionMap ε w : ℂ) * (w j : ℂ) := by
  refine isTorusRiemannIntegrable_of_bounded_ae_continuous ⟨1, fun w ↦ by simp⟩ ?_
  let S : (Fin d → Circle) → ℂ := fun w ↦ ∑ k : Fin d, (ε k : ℂ) * (w k : ℂ)
  have hS_cont : Continuous S := continuous_phaseSum ε
  have hU_open : IsOpen {w : Fin d → Circle | S w ≠ 0} := isOpen_compl_singleton.preimage hS_cont
  filter_upwards [compl_mem_ae_iff.mpr (torusHaar_phaseSum_eq_zero hd hε)] with w₀ hw₀
  have h_ev : (fun w : Fin d → Circle ↦ (phaseSelectionMap ε w : ℂ) * (w j : ℂ)) =ᶠ[𝓝 w₀]
      fun w ↦ (starRingEnd ℂ (S w) / (‖S w‖ : ℂ)) * (w j : ℂ) := by
    filter_upwards [hU_open.mem_nhds hw₀] with w hw; rw [coe_phaseSelectionMap_of_ne_zero hw]
  have h_norm_ne : (‖S w₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw₀)
  exact ((((Complex.continuous_conj.comp hS_cont).continuousAt.div
    (Complex.continuous_ofReal.comp hS_cont.norm).continuousAt h_norm_ne).mul
    (continuous_subtype_val.comp (continuous_apply j)).continuousAt)).congr h_ev.symm

/-- **Unimodular phase selection on $\mathbb{T}^d$**: for every $d \ge 1$ and sign vector
$\varepsilon : \mathrm{Fin}\, d \to \mathbb{R}$ with $\varepsilon_j \in \{-1, 1\}$, there exist a
measurable map $\Gamma : \mathbb{T}^d \to \mathbb{T}$ and $c > 0$ such that
$\int_{\mathbb{T}^d} \Gamma(w) w_j \, dm_d(w) = c \varepsilon_j$ for all $j$,
$c \ge \frac{1}{\sqrt{2d}}$, and each $w \mapsto \Gamma(w) w_j$ is Riemann integrable on
$\mathbb{T}^d$. -/
theorem exists_phase_selection {d : ℕ} (hd : 1 ≤ d) {ε : Fin d → ℝ}
    (hε : ∀ j : Fin d, ε j = -1 ∨ ε j = 1) :
    ∃ (Γ : (Fin d → Circle) → Circle) (c : ℝ),
      Measurable Γ ∧
      0 < c ∧
      (∀ j : Fin d,
        ∫ w, (Γ w : ℂ) * (w j : ℂ) ∂torusHaar d = (c : ℂ) * (ε j : ℂ)) ∧
      1 / Real.sqrt (2 * (d : ℝ)) ≤ c ∧
      ∀ j : Fin d, IsTorusRiemannIntegrable fun w ↦ (Γ w : ℂ) * (w j : ℂ) :=
  ⟨phaseSelectionMap ε, phaseSelectionConstant d, measurable_phaseSelectionMap ε,
    phaseSelectionConstant_pos hd, integral_phaseSelectionMap_mul_coord hd hε,
    one_div_sqrt_two_mul_le_phaseSelectionConstant hd,
    isTorusRiemannIntegrable_phaseSelectionMap_mul_coord hd hε⟩

end Papers.arxiv_2609_29679
