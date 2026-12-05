module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Jasper, Dustin G. Mixon, "HRT
   counterexamples with exponential tails", arXiv:2608.13539, https://arxiv.org/abs/2608.13539.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Gabor.ZakTransform
public import Papers.arxiv_2608_13539.Foundations

import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Complex.RealDeriv
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Vector-Zak Algebra, Sections, Multipliers, and Modes (`arXiv:2608.13539`)

Base definitions and algebraic/holomorphic closure properties for Section 2.1 and 2.3 of
*HRT counterexamples with exponential tails* (`arXiv:2608.13539`):

* **Complexified coordinates and strip uniqueness**: `mkC2`, `realPt`, and
  `eq_on_omegaStrip_of_realPt_eq`.
* **Conjugation and `2 × 2` matrix action**: `vecConj`, `mulVec2`, `pauliZPow`, `pauliXPow`, and
  Pauli commutation relations.
* **Vector-Zak transform, sections, and multipliers**: `vectorZak`, `IsVectorZakSection`,
  `IsVectorZakMultiplier`, `IsStripHoloSection`, `IsStripHoloMultiplier`, and half-lattice modes
  `vectorZakMode` (`L_{m,n}`).

## Source correspondence

From `hrt_exp.tex` (`arXiv:2608.13539`, Section 2):
* Section 2.1: `vectorZak`, `IsVectorZakSection`,
  `IsVectorZakMultiplier`, `IsStripHoloSection`, `IsStripHoloMultiplier`.
* Section 2.3: `vectorZakModeC`, `vectorZakMode`.

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2608_13539

/-! ### Complexified Coordinates, Strip Identity Principle, and Pauli Algebra -/

/-- Pair of complex coordinates `(z₁, z₂)` viewed in `Fin 2 → ℂ`. -/
def mkC2 (z₁ z₂ : ℂ) : Fin 2 → ℂ := fun i ↦ if i = 0 then z₁ else z₂

theorem mkC2_def (z₁ z₂ : ℂ) : mkC2 z₁ z₂ = fun i ↦ if i = 0 then z₁ else z₂ := by rfl
@[simp, grind =] theorem mkC2_zero (z₁ z₂ : ℂ) : mkC2 z₁ z₂ 0 = z₁ := by rfl
@[simp, grind =] theorem mkC2_one (z₁ z₂ : ℂ) : mkC2 z₁ z₂ 1 = z₂ := by rfl

@[simp]
theorem mkC2_self (z : Fin 2 → ℂ) : mkC2 (z 0) (z 1) = z := by ext i; fin_cases i <;> rfl

theorem mkC2_mem_omegaStrip_iff {ρ : ℝ} {z₁ z₂ : ℂ} :
    mkC2 z₁ z₂ ∈ omegaStrip ρ ↔ |z₁.im| < ρ ∧ |z₂.im| < ρ := by simp [mem_omegaStrip_iff]

theorem star_mkC2 (z₁ z₂ : ℂ) : star (mkC2 z₁ z₂) = mkC2 (star z₁) (star z₂) := by
  ext i; fin_cases i <;> simp

theorem mkC2_add_left (z₁ w₁ z₂ : ℂ) :
    mkC2 (z₁ + w₁) z₂ = mkC2 z₁ z₂ + Pi.single 0 w₁ := by ext i; fin_cases i <;> simp

theorem mkC2_add_right (z₁ z₂ w₂ : ℂ) :
    mkC2 z₁ (z₂ + w₂) = mkC2 z₁ z₂ + Pi.single 1 w₂ := by ext i; fin_cases i <;> simp

theorem differentiable_mkC2_left (z₂ : ℂ) : Differentiable ℂ (fun z₁ ↦ mkC2 z₁ z₂) := by
  rw [differentiable_pi]; intro i; fin_cases i <;> simp [differentiable_const]

theorem differentiable_mkC2_right (z₁ : ℂ) : Differentiable ℂ (fun z₂ ↦ mkC2 z₁ z₂) := by
  rw [differentiable_pi]; intro i; fin_cases i <;> simp [differentiable_const]

theorem contDiff_mkC2_prod : ContDiff ℂ (⊤ : ℕ∞) (fun p : ℂ × ℂ ↦ mkC2 p.1 p.2) := by
  rw [contDiff_pi]; intro i; fin_cases i
  · simpa [mkC2] using contDiff_fst
  · simpa [mkC2] using contDiff_snd

/-- Embedding of `(x, ω) ∈ ℝ × ℝ` into `Fin 2 → ℂ`. -/
def realPt (x ω : ℝ) : Fin 2 → ℂ := mkC2 (x : ℂ) (ω : ℂ)

theorem realPt_def (x ω : ℝ) :
    realPt x ω = fun i ↦ if i = 0 then (x : ℂ) else (ω : ℂ) := by rfl

@[simp, grind =] theorem realPt_zero (x ω : ℝ) : realPt x ω 0 = (x : ℂ) := by rfl
@[simp, grind =] theorem realPt_one (x ω : ℝ) : realPt x ω 1 = (ω : ℂ) := by rfl

theorem realPt_mem_omegaStrip {ρ : ℝ} (hρ : 0 < ρ) (x ω : ℝ) :
    realPt x ω ∈ omegaStrip ρ := by simpa [realPt_def] using real_mem_omegaStrip hρ (x, ω)

@[simp]
theorem star_realPt (x ω : ℝ) : star (realPt x ω) = realPt x ω := by ext i; fin_cases i <;> simp

theorem realPt_add_left (x a ω : ℝ) :
    realPt (x + a) ω = realPt x ω + Pi.single 0 (a : ℂ) := by
  simpa [realPt] using mkC2_add_left (x : ℂ) (a : ℂ) (ω : ℂ)

theorem realPt_add_right (x ω b : ℝ) :
    realPt x (ω + b) = realPt x ω + Pi.single 1 (b : ℂ) := by
  simpa [realPt] using mkC2_add_right (x : ℂ) (ω : ℂ) (b : ℂ)

theorem realPt_sub (x ω a b : ℝ) :
    realPt (x - a) (ω - b) = realPt x ω - realPt a b := by ext i; fin_cases i <;> simp

theorem add_single_zero_mem_omegaStrip {ρ : ℝ} {z : Fin 2 → ℂ} (hz : z ∈ omegaStrip ρ)
    (a : ℝ) : z + Pi.single 0 (a : ℂ) ∈ omegaStrip ρ := by rw [mem_omegaStrip_iff] at hz ⊢; simpa

theorem add_single_one_mem_omegaStrip {ρ : ℝ} {z : Fin 2 → ℂ} (hz : z ∈ omegaStrip ρ)
    (b : ℝ) : z + Pi.single 1 (b : ℂ) ∈ omegaStrip ρ := by rw [mem_omegaStrip_iff] at hz ⊢; simpa

theorem add_realPt_mem_omegaStrip {ρ : ℝ} {z : Fin 2 → ℂ} (hz : z ∈ omegaStrip ρ)
    (a b : ℝ) : z + realPt a b ∈ omegaStrip ρ := by rw [mem_omegaStrip_iff] at hz ⊢; simpa

theorem sub_realPt_mem_omegaStrip {ρ : ℝ} {z : Fin 2 → ℂ} (hz : z ∈ omegaStrip ρ)
    (a b : ℝ) : z - realPt a b ∈ omegaStrip ρ := by rw [mem_omegaStrip_iff] at hz ⊢; simpa

theorem isOpen_strip1D (ρ : ℝ) : IsOpen {ζ : ℂ | |ζ.im| < ρ} :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

private lemma isPreconnected_strip1D (ρ : ℝ) : IsPreconnected {ζ : ℂ | |ζ.im| < ρ} := by
  refine Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ ?_
  have hre : (a • x + b • y).im = a * x.im + b * y.im := by simp
  rw [Set.mem_ofPred_eq, hre]
  calc |a * x.im + b * y.im|
      ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
    _ = a * |x.im| + b * |y.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ < a * ρ + b * ρ := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul, one_mul]; exact hy
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha')
          (mul_le_mul_of_nonneg_left hy.le hb)
    _ = ρ := by rw [← add_mul, hab, one_mul]

private lemma eq_zero_on_strip1D_of_ofReal_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {ρ : ℝ} (hρ : 0 < ρ) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f {ζ : ℂ | |ζ.im| < ρ}) (hreal : ∀ t : ℝ, f (t : ℂ) = 0)
    {ζ : ℂ} (hζ : |ζ.im| < ρ) : f ζ = 0 := by
  have han : AnalyticOnNhd ℂ f {ζ : ℂ | |ζ.im| < ρ} := hf.analyticOnNhd (isOpen_strip1D ρ)
  have htend : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
    · simpa [Function.comp_def] using
        (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]; positivity
  exact han.eqOn_zero_of_preconnected_of_frequently_eq_zero (isPreconnected_strip1D ρ)
    (by simp [hρ]) (htend.frequently (Eventually.frequently
      (Eventually.of_forall fun n : ℕ ↦ hreal (1 / ((n : ℝ) + 1))))) hζ

/-- Identity principle on `omegaStrip ρ`: a holomorphic function vanishing on `realPt x ω` for all
`(x, ω) ∈ ℝ²` vanishes identically on `omegaStrip ρ`. -/
theorem eq_zero_on_omegaStrip_of_realPt_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {ρ : ℝ} (hρ : 0 < ρ) {g : (Fin 2 → ℂ) → E}
    (hg : DifferentiableOn ℂ g (omegaStrip ρ)) (hreal : ∀ x ω : ℝ, g (realPt x ω) = 0)
    {z : Fin 2 → ℂ} (hz : z ∈ omegaStrip ρ) : g z = 0 := by
  have h1 : ∀ (z₁ : ℂ) (y : ℝ), |z₁.im| < ρ → g (mkC2 z₁ (y : ℂ)) = 0 := fun z₁ y hz₁ ↦ by
    refine eq_zero_on_strip1D_of_ofReal_eq_zero hρ (f := fun w ↦ g (mkC2 w (y : ℂ))) ?_
      (fun x ↦ by simpa [realPt] using hreal x y) hz₁
    refine hg.comp (differentiable_mkC2_left (y : ℂ)).differentiableOn fun w hw ↦ ?_
    rw [mkC2_mem_omegaStrip_iff]; exact ⟨hw, by simpa using hρ⟩
  rw [mem_omegaStrip_iff] at hz; rw [← mkC2_self z]
  refine eq_zero_on_strip1D_of_ofReal_eq_zero hρ (f := fun w ↦ g (mkC2 (z 0) w)) ?_
    (fun y ↦ h1 (z 0) y hz.1) hz.2
  refine hg.comp (differentiable_mkC2_right (z 0)).differentiableOn fun w hw ↦ ?_
  rw [mkC2_mem_omegaStrip_iff]; exact ⟨hz.1, hw⟩

/-- Uniqueness on `omegaStrip ρ`: two holomorphic functions agreeing at all real points
`realPt x ω` agree throughout `omegaStrip ρ`. -/
theorem eq_on_omegaStrip_of_realPt_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {ρ : ℝ} (hρ : 0 < ρ) {g₁ g₂ : (Fin 2 → ℂ) → E}
    (hg₁ : DifferentiableOn ℂ g₁ (omegaStrip ρ)) (hg₂ : DifferentiableOn ℂ g₂ (omegaStrip ρ))
    (hreal : ∀ x ω : ℝ, g₁ (realPt x ω) = g₂ (realPt x ω))
    {z : Fin 2 → ℂ} (hz : z ∈ omegaStrip ρ) : g₁ z = g₂ z :=
  sub_eq_zero.mp (eq_zero_on_omegaStrip_of_realPt_eq hρ (hg₁.sub hg₂)
    (fun x ω ↦ sub_eq_zero.mpr (hreal x ω)) hz)

/-- Componentwise complex conjugation on `EuclideanSpace ℂ (Fin 2)`. -/
def vecConj (v : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℂ).symm fun i ↦ star (v i)

theorem vecConj_def (v : EuclideanSpace ℂ (Fin 2)) :
    vecConj v = (EuclideanSpace.equiv (Fin 2) ℂ).symm fun i ↦ star (v i) := by rfl

@[simp, grind =] theorem vecConj_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    vecConj v i = star (v i) := by rfl

@[simp] theorem vecConj_vecConj (v : EuclideanSpace ℂ (Fin 2)) : vecConj (vecConj v) = v := by
  ext i; simp

@[simp] theorem norm_vecConj (v : EuclideanSpace ℂ (Fin 2)) : ‖vecConj v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [EuclideanSpace.norm_sq_eq, vecConj_apply, norm_star]

theorem differentiableOn_vecConj_comp_star {ρ : ℝ}
    {F : (Fin 2 → ℂ) → EuclideanSpace ℂ (Fin 2)}
    (hF : DifferentiableOn ℂ F (omegaStrip ρ)) :
    DifferentiableOn ℂ (fun z : Fin 2 → ℂ ↦ vecConj (F (star z))) (omegaStrip ρ) := by
  let e : (Fin 2 → ℂ) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ ℂ)).symm.toContinuousLinearMap
  have heq : (fun z : Fin 2 → ℂ ↦ vecConj (F (star z))) =
      fun z ↦ e (fun i ↦ star (F (star z) i)) := by ext z i; rfl
  rw [heq]; refine e.differentiable.comp_differentiableOn ?_
  rw [differentiableOn_pi]; intro i z hz
  have hi : DifferentiableOn ℂ (fun w : Fin 2 → ℂ ↦ F w i) (omegaStrip ρ) :=
    (EuclideanSpace.proj (𝕜 := ℂ) i).differentiable.comp_differentiableOn hF
  have hst : DifferentiableAt ℂ (fun w : Fin 2 → ℂ ↦ F w i) (star z) :=
    hi.differentiableAt ((isOpen_omegaStrip ρ).mem_nhds (star_mem_omegaStrip hz))
  simpa [Function.comp_def, star_star] using
    (_root_.DifferentiableAt.star_star hst).differentiableWithinAt

/-- Action of a `2 × 2` complex matrix on `EuclideanSpace ℂ (Fin 2)` via `Matrix.toEuclideanCLM`. -/
def mulVec2 (M : Matrix (Fin 2) (Fin 2) ℂ) (v : EuclideanSpace ℂ (Fin 2)) :
    EuclideanSpace ℂ (Fin 2) :=
  (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M) v

theorem mulVec2_def (M : Matrix (Fin 2) (Fin 2) ℂ) (v : EuclideanSpace ℂ (Fin 2)) :
    mulVec2 M v = (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M) v := by rfl

@[simp, grind =]
theorem mulVec2_apply (M : Matrix (Fin 2) (Fin 2) ℂ) (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    mulVec2 M v i = ∑ j : Fin 2, M i j * v j := by
  change ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M) v).ofLp i = _
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_eq_sum]; simp [Fin.sum_univ_two, mul_comm]

theorem mulVec2_apply_zero (M : Matrix (Fin 2) (Fin 2) ℂ) (v : EuclideanSpace ℂ (Fin 2)) :
    mulVec2 M v 0 = M 0 0 * v 0 + M 0 1 * v 1 := by simp [Fin.sum_univ_two]
theorem mulVec2_apply_one (M : Matrix (Fin 2) (Fin 2) ℂ) (v : EuclideanSpace ℂ (Fin 2)) :
    mulVec2 M v 1 = M 1 0 * v 0 + M 1 1 * v 1 := by simp [Fin.sum_univ_two]

@[simp] theorem mulVec2_one (v : EuclideanSpace ℂ (Fin 2)) : mulVec2 1 v = v := by simp [mulVec2]
@[simp] theorem mulVec2_zero_left (v : EuclideanSpace ℂ (Fin 2)) : mulVec2 0 v = 0 := by
  simp [mulVec2]
@[simp] theorem mulVec2_zero_right (M : Matrix (Fin 2) (Fin 2) ℂ) : mulVec2 M 0 = 0 := by
  simp [mulVec2]

theorem mulVec2_mul (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℂ) (v : EuclideanSpace ℂ (Fin 2)) :
    mulVec2 (M₁ * M₂) v = mulVec2 M₁ (mulVec2 M₂ v) := by simp [mulVec2]
theorem mulVec2_add (M : Matrix (Fin 2) (Fin 2) ℂ) (u v : EuclideanSpace ℂ (Fin 2)) :
    mulVec2 M (u + v) = mulVec2 M u + mulVec2 M v := by simp [mulVec2]
theorem add_mulVec2 (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℂ) (v : EuclideanSpace ℂ (Fin 2)) :
    mulVec2 (M₁ + M₂) v = mulVec2 M₁ v + mulVec2 M₂ v := by simp [mulVec2]
theorem mulVec2_smul (M : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) (v : EuclideanSpace ℂ (Fin 2)) :
    mulVec2 M (c • v) = c • mulVec2 M v := by simp [mulVec2]
theorem smul_mulVec2 (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) (v : EuclideanSpace ℂ (Fin 2)) :
    mulVec2 (c • M) v = c • mulVec2 M v := by simp [mulVec2]

theorem norm_mulVec2_le (M : Matrix (Fin 2) (Fin 2) ℂ) (v : EuclideanSpace ℂ (Fin 2)) :
    ‖mulVec2 M v‖ ≤ ‖M‖ * ‖v‖ := by
  rw [mulVec2, ← Matrix.l2_opNorm_toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M]
  exact (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M).le_opNorm v

theorem mulVec2_pauliZ_zero (v : EuclideanSpace ℂ (Fin 2)) :
    mulVec2 pauliZ v 0 = v 0 := by simp
theorem mulVec2_pauliZ_one (v : EuclideanSpace ℂ (Fin 2)) :
    mulVec2 pauliZ v 1 = -v 1 := by simp
theorem mulVec2_pauliX_zero (v : EuclideanSpace ℂ (Fin 2)) :
    mulVec2 pauliX v 0 = v 1 := by simp
theorem mulVec2_pauliX_one (v : EuclideanSpace ℂ (Fin 2)) :
    mulVec2 pauliX v 1 = v 0 := by simp
@[simp] theorem mulVec2_pauliZ_pauliZ (v : EuclideanSpace ℂ (Fin 2)) :
    mulVec2 pauliZ (mulVec2 pauliZ v) = v := by rw [← mulVec2_mul, pauliZ_mul_self, mulVec2_one]
@[simp] theorem mulVec2_pauliX_pauliX (v : EuclideanSpace ℂ (Fin 2)) :
    mulVec2 pauliX (mulVec2 pauliX v) = v := by rw [← mulVec2_mul, pauliX_mul_self, mulVec2_one]

private def toEuclideanCLMLM :
    Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  { toFun := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
    map_add' := fun A B ↦ map_add (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) A B
    map_smul' := fun c A ↦ by
      simp only [RingHom.id_apply]
      exact map_smul (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) c A
    cont := Isometry.continuous fun A B ↦ by
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
        ← map_sub (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) A B,
        Matrix.l2_opNorm_toEuclideanCLM] }

theorem differentiableOn_mulVec2 {s : Set (Fin 2 → ℂ)}
    {M : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ}
    {F : (Fin 2 → ℂ) → EuclideanSpace ℂ (Fin 2)}
    (hM : DifferentiableOn ℂ M s) (hF : DifferentiableOn ℂ F s) :
    DifferentiableOn ℂ (fun z ↦ mulVec2 (M z) (F z)) s := by
  have hT := toEuclideanCLMLM.differentiable.comp_differentiableOn hM
  intro z hz
  change DifferentiableWithinAt ℂ (fun y ↦ (toEuclideanCLMLM (M y)) (F y)) s z
  exact (hT z hz).clm_apply (hF z hz)

theorem contDiff_mulVec2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → Matrix (Fin 2) (Fin 2) ℂ} {F : E → EuclideanSpace ℂ (Fin 2)}
    (hM : ContDiff ℝ (⊤ : ℕ∞) M) (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ mulVec2 (M x) (F x)) := by
  let entry (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ :=
    ((EuclideanSpace.proj (𝕜 := ℂ) i).comp
      ((ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin 2))
        (EuclideanSpace.basisFun (Fin 2) ℂ j)).comp toEuclideanCLMLM)).restrictScalars ℝ
  have hentry : ∀ i j A, entry i j A = A i j := fun i j A ↦ by
    have hbas : (EuclideanSpace.basisFun (Fin 2) ℂ j : EuclideanSpace ℂ (Fin 2)) =
        WithLp.toLp 2 (Pi.single j (1 : ℂ)) := by
      ext k; fin_cases k <;> fin_cases j <;> simp [EuclideanSpace.basisFun_apply]
    change ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A)
      (EuclideanSpace.basisFun (Fin 2) ℂ j)).ofLp i = A i j
    rw [hbas, Matrix.toEuclideanCLM_toLp]; simp [Matrix.mulVec_single]
  have hsum : (fun x ↦ mulVec2 (M x) (F x)) =
      fun x ↦ ∑ i : Fin 2, (∑ j : Fin 2, entry i j (M x) * F x j) •
        EuclideanSpace.basisFun (Fin 2) ℂ i := by
    ext x k; rw [mulVec2_apply]
    fin_cases k <;> simp [Fin.sum_univ_two, hentry, EuclideanSpace.basisFun_apply]
  rw [hsum]
  refine ContDiff.sum fun i _ ↦ ?_
  have hsc : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ∑ j : Fin 2, entry i j (M x) * F x j) :=
    ContDiff.sum fun j _ ↦ ((entry i j).contDiff.comp hM).mul
      (((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ).contDiff.comp hF)
  exact ((ContinuousLinearMap.toSpanSingleton ℂ
    (EuclideanSpace.basisFun (Fin 2) ℂ i)).restrictScalars ℝ).contDiff.comp hsc

/-- Integer power `Z ^ m` of the Pauli phase matrix `pauliZ` (`1` for even `m`, `Z` for odd). -/
def pauliZPow (m : ℤ) : Matrix (Fin 2) (Fin 2) ℂ := if Even m then 1 else pauliZ
/-- Integer power `X ^ n` of the Pauli swap matrix `pauliX` (`1` for even `n`, `X` for odd). -/
def pauliXPow (n : ℤ) : Matrix (Fin 2) (Fin 2) ℂ := if Even n then 1 else pauliX

theorem pauliZPow_def (m : ℤ) : pauliZPow m = if Even m then 1 else pauliZ := by rfl
theorem pauliXPow_def (n : ℤ) : pauliXPow n = if Even n then 1 else pauliX := by rfl

@[simp] theorem pauliZPow_zero : pauliZPow 0 = 1 := by simp [pauliZPow]
@[simp] theorem pauliXPow_zero : pauliXPow 0 = 1 := by simp [pauliXPow]
@[simp] theorem pauliZPow_one : pauliZPow 1 = pauliZ := by simp [pauliZPow]
@[simp] theorem pauliXPow_one : pauliXPow 1 = pauliX := by simp [pauliXPow]
@[simp] theorem pauliZPow_neg (m : ℤ) : pauliZPow (-m) = pauliZPow m := by simp [pauliZPow]
@[simp] theorem pauliXPow_neg (n : ℤ) : pauliXPow (-n) = pauliXPow n := by simp [pauliXPow]

theorem pauliZPow_add (m₁ m₂ : ℤ) : pauliZPow (m₁ + m₂) = pauliZPow m₁ * pauliZPow m₂ := by
  by_cases h₁ : Even m₁ <;> by_cases h₂ : Even m₂ <;> simp [pauliZPow, Int.even_add, h₁, h₂]

theorem pauliXPow_add (n₁ n₂ : ℤ) : pauliXPow (n₁ + n₂) = pauliXPow n₁ * pauliXPow n₂ := by
  by_cases h₁ : Even n₁ <;> by_cases h₂ : Even n₂ <;> simp [pauliXPow, Int.even_add, h₁, h₂]

@[simp] theorem pauliZPow_two_mul_add (k p : ℤ) : pauliZPow (2 * k + p) = pauliZPow p := by
  rw [pauliZPow_add]; simp [pauliZPow]
@[simp] theorem pauliXPow_two_mul_add (k q : ℤ) : pauliXPow (2 * k + q) = pauliXPow q := by
  rw [pauliXPow_add]; simp [pauliXPow]
@[simp] theorem pauliZPow_mul_self (m : ℤ) : pauliZPow m * pauliZPow m = 1 := by
  rw [← pauliZPow_add, show m + m = 2 * m by ring, pauliZPow]; simp
@[simp] theorem pauliXPow_mul_self (n : ℤ) : pauliXPow n * pauliXPow n = 1 := by
  rw [← pauliXPow_add, show n + n = 2 * n by ring, pauliXPow]; simp
@[simp] theorem pauliZPow_conjTranspose (m : ℤ) : (pauliZPow m)ᴴ = pauliZPow m := by
  rw [pauliZPow]; split_ifs <;> simp
@[simp] theorem pauliXPow_conjTranspose (n : ℤ) : (pauliXPow n)ᴴ = pauliXPow n := by
  rw [pauliXPow]; split_ifs <;> simp

theorem pauliZPow_natCast (m : ℕ) : pauliZPow (m : ℤ) = pauliZ ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.cast_add, Nat.cast_one, pauliZPow_add, ih, pauliZPow_one, pow_succ]

theorem pauliXPow_natCast (n : ℕ) : pauliXPow (n : ℤ) = pauliX ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_add, Nat.cast_one, pauliXPow_add, ih, pauliXPow_one, pow_succ]

theorem pauliZ_mul_pauliXPow (n : ℤ) :
    pauliZ * pauliXPow n = (-1 : ℂ) ^ n • (pauliXPow n * pauliZ) := by
  rw [pauliXPow]; by_cases hn : Even n
  · simp [hn, hn.neg_one_zpow]
  · simp [hn, (Int.not_even_iff_odd.mp hn).neg_one_zpow, pauliZ_mul_pauliX_anticomm]

theorem pauliX_mul_pauliZPow (m : ℤ) :
    pauliX * pauliZPow m = (-1 : ℂ) ^ m • (pauliZPow m * pauliX) := by
  rw [pauliZPow]; by_cases hm : Even m
  · simp [hm, hm.neg_one_zpow]
  · simp [hm, (Int.not_even_iff_odd.mp hm).neg_one_zpow, pauliZ_mul_pauliX_anticomm]

theorem pauliZ_mul_pauliZPow_mul_pauliXPow_mul_pauliZ (m n : ℤ) :
    pauliZ * (pauliZPow m * pauliXPow n) * pauliZ =
      (-1 : ℂ) ^ n • (pauliZPow m * pauliXPow n) := by
  have hcomm : pauliZ * pauliZPow m = pauliZPow m * pauliZ := by
    rw [← pauliZPow_one, ← pauliZPow_add, add_comm, pauliZPow_add]
  calc pauliZ * (pauliZPow m * pauliXPow n) * pauliZ
      = (pauliZ * pauliZPow m) * pauliXPow n * pauliZ := by simp only [Matrix.mul_assoc]
    _ = pauliZPow m * (pauliZ * pauliXPow n) * pauliZ := by rw [hcomm]; simp only [Matrix.mul_assoc]
    _ = pauliZPow m * ((-1 : ℂ) ^ n • (pauliXPow n * pauliZ)) * pauliZ := by
          rw [pauliZ_mul_pauliXPow]
    _ = (-1 : ℂ) ^ n • (pauliZPow m * pauliXPow n * (pauliZ * pauliZ)) := by
          simp [Matrix.mul_assoc]
    _ = (-1 : ℂ) ^ n • (pauliZPow m * pauliXPow n) := by simp

theorem pauliX_mul_pauliZPow_mul_pauliXPow_mul_pauliX (m n : ℤ) :
    pauliX * (pauliZPow m * pauliXPow n) * pauliX =
      (-1 : ℂ) ^ m • (pauliZPow m * pauliXPow n) := by
  have hcomm : pauliXPow n * pauliX = pauliX * pauliXPow n := by
    rw [← pauliXPow_one, ← pauliXPow_add, add_comm, pauliXPow_add]
  calc pauliX * (pauliZPow m * pauliXPow n) * pauliX
      = (pauliX * pauliZPow m) * (pauliXPow n * pauliX) := by simp only [Matrix.mul_assoc]
    _ = ((-1 : ℂ) ^ m • (pauliZPow m * pauliX)) * (pauliX * pauliXPow n) := by
          rw [pauliX_mul_pauliZPow, hcomm]
    _ = (-1 : ℂ) ^ m • (pauliZPow m * (pauliX * pauliX * pauliXPow n)) := by
          simp only [Algebra.smul_mul_assoc, Matrix.mul_assoc]
    _ = (-1 : ℂ) ^ m • (pauliZPow m * pauliXPow n) := by simp

@[simp] theorem l2_opNorm_pauliZPow (m : ℤ) : ‖pauliZPow m‖ = 1 := by
  rw [pauliZPow]; split_ifs <;> simp

@[simp] theorem l2_opNorm_pauliXPow (n : ℤ) : ‖pauliXPow n‖ = 1 := by
  rw [pauliXPow]; split_ifs <;> simp

@[simp] theorem l2_opNorm_pauliZPow_mul_pauliXPow (m n : ℤ) : ‖pauliZPow m * pauliXPow n‖ = 1 := by
  have h1 : ‖pauliZPow m * pauliXPow n‖ * ‖pauliZPow m * pauliXPow n‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.conjTranspose_mul,
      pauliZPow_conjTranspose, pauliXPow_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (pauliZPow m), pauliZPow_mul_self, Matrix.one_mul, pauliXPow_mul_self]
    simp
  nlinarith [norm_nonneg (pauliZPow m * pauliXPow n)]

/-! ### Vector-Zak Transform, Sections, Multipliers, and Modes -/

/-- The vector-Zak transform `𝒵₂ f(x, ω) = (1 / √2) * (𝒵 f(x, ω / 2), 𝒵 f(x, (ω + 1) / 2))`
with values in `EuclideanSpace ℂ (Fin 2)`. -/
def vectorZak (f : ℝ → ℂ) (x ω : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℂ).symm fun i ↦
    ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
      if i = 0 then Gabor.zakTransform f x (ω / 2) else Gabor.zakTransform f x ((ω + 1) / 2)

theorem vectorZak_def (f : ℝ → ℂ) (x ω : ℝ) :
    vectorZak f x ω = (EuclideanSpace.equiv (Fin 2) ℂ).symm fun i ↦
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
        if i = 0 then Gabor.zakTransform f x (ω / 2)
        else Gabor.zakTransform f x ((ω + 1) / 2) := by rfl

@[simp, grind =] theorem vectorZak_apply (f : ℝ → ℂ) (x ω : ℝ) (i : Fin 2) :
    vectorZak f x ω i = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
      if i = 0 then Gabor.zakTransform f x (ω / 2)
      else Gabor.zakTransform f x ((ω + 1) / 2) := by rfl

theorem vectorZak_apply_zero (f : ℝ → ℂ) (x ω : ℝ) :
    vectorZak f x ω 0 = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * Gabor.zakTransform f x (ω / 2) := by simp
theorem vectorZak_apply_one (f : ℝ → ℂ) (x ω : ℝ) :
    vectorZak f x ω 1 = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * Gabor.zakTransform f x ((ω + 1) / 2) := by
  simp
@[simp] theorem vectorZak_zero (x ω : ℝ) : vectorZak (0 : ℝ → ℂ) x ω = 0 := by
  ext i; fin_cases i <;> simp

theorem vectorZak_const_mul (c : ℂ) (f : ℝ → ℂ) (x ω : ℝ) :
    vectorZak (fun s ↦ c * f s) x ω = c • vectorZak f x ω := by
  ext i; fin_cases i
  · change vectorZak (fun s ↦ c * f s) x ω 0 = c * vectorZak f x ω 0
    rw [vectorZak_apply_zero, vectorZak_apply_zero, Gabor.zakTransform_const_mul]; ring
  · change vectorZak (fun s ↦ c * f s) x ω 1 = c * vectorZak f x ω 1
    rw [vectorZak_apply_one, vectorZak_apply_one, Gabor.zakTransform_const_mul]; ring

theorem vectorZak_add {f₁ f₂ : ℝ → ℂ} (hf₁ : Gabor.MemWienerShiftSpace f₁)
    (hf₂ : Gabor.MemWienerShiftSpace f₂) (x ω : ℝ) :
    vectorZak (fun s ↦ f₁ s + f₂ s) x ω = vectorZak f₁ x ω + vectorZak f₂ x ω := by
  ext i; fin_cases i
  · change vectorZak (fun s ↦ f₁ s + f₂ s) x ω 0 = vectorZak f₁ x ω 0 + vectorZak f₂ x ω 0
    rw [vectorZak_apply_zero, vectorZak_apply_zero, vectorZak_apply_zero,
      Gabor.zakTransform_add (hf₁.summable_zakTerm _ _) (hf₂.summable_zakTerm _ _), mul_add]
  · change vectorZak (fun s ↦ f₁ s + f₂ s) x ω 1 = vectorZak f₁ x ω 1 + vectorZak f₂ x ω 1
    rw [vectorZak_apply_one, vectorZak_apply_one, vectorZak_apply_one,
      Gabor.zakTransform_add (hf₁.summable_zakTerm _ _) (hf₂.summable_zakTerm _ _), mul_add]

theorem vectorZak_add_one_left (f : ℝ → ℂ) (x ω : ℝ) :
    vectorZak f (x + 1) ω =
      Complex.exp (Real.pi * Complex.I * ω) • mulVec2 pauliZ (vectorZak f x ω) := by
  ext i; fin_cases i
  · change vectorZak f (x + 1) ω 0 =
        Complex.exp (Real.pi * Complex.I * ω) * mulVec2 pauliZ (vectorZak f x ω) 0
    rw [vectorZak_apply_zero, mulVec2_pauliZ_zero, vectorZak_apply_zero,
      show x + 1 = x + ((1 : ℤ) : ℝ) by norm_num, Gabor.zakTransform_add_int_left]
    rw [show 2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * ((ω / 2 : ℝ) : ℂ) =
      Real.pi * Complex.I * ω by push_cast; ring]; ring
  · change vectorZak f (x + 1) ω 1 =
        Complex.exp (Real.pi * Complex.I * ω) * mulVec2 pauliZ (vectorZak f x ω) 1
    rw [vectorZak_apply_one, mulVec2_pauliZ_one, vectorZak_apply_one,
      show x + 1 = x + ((1 : ℤ) : ℝ) by norm_num, Gabor.zakTransform_add_int_left]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) *
        (((ω + 1) / 2 : ℝ) : ℂ)) = -Complex.exp (Real.pi * Complex.I * ω) := by
      rw [show 2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (((ω + 1) / 2 : ℝ) : ℂ) =
        Real.pi * Complex.I * ω + Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_mul_I]; ring
    rw [hexp]; ring

theorem vectorZak_add_one_right (f : ℝ → ℂ) (x ω : ℝ) :
    vectorZak f x (ω + 1) = mulVec2 pauliX (vectorZak f x ω) := by
  ext i; fin_cases i
  · change vectorZak f x (ω + 1) 0 = mulVec2 pauliX (vectorZak f x ω) 0
    rw [vectorZak_apply_zero, mulVec2_pauliX_zero, vectorZak_apply_one]
  · change vectorZak f x (ω + 1) 1 = mulVec2 pauliX (vectorZak f x ω) 1
    rw [vectorZak_apply_one, mulVec2_pauliX_one, vectorZak_apply_zero,
      show (ω + 1 + 1) / 2 = ω / 2 + ((1 : ℤ) : ℝ) by push_cast; ring,
      Gabor.zakTransform_add_int_right]

/-- A vector-Zak section `F ∈ ℱ`: a `C^∞` map `ℝ × ℝ → ℂ²` satisfying
`F(x + 1, ω) = e^{πiω} Z F(x, ω)` and `F(x, ω + 1) = X F(x, ω)`. -/
def IsVectorZakSection (F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F) ∧
    (∀ x ω : ℝ,
      F (x + 1) ω = Complex.exp (Real.pi * Complex.I * ω) • mulVec2 pauliZ (F x ω)) ∧
    (∀ x ω : ℝ, F x (ω + 1) = mulVec2 pauliX (F x ω))

theorem isVectorZakSection_def (F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)) :
    IsVectorZakSection F = (ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F) ∧
      (∀ x ω : ℝ, F (x + 1) ω = Complex.exp (Real.pi * Complex.I * ω) • mulVec2 pauliZ (F x ω)) ∧
      (∀ x ω : ℝ, F x (ω + 1) = mulVec2 pauliX (F x ω))) := by rfl

@[simp, grind =] theorem isVectorZakSection_iff {F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)} :
    IsVectorZakSection F ↔ ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F) ∧
      (∀ x ω : ℝ, F (x + 1) ω = Complex.exp (Real.pi * Complex.I * ω) • mulVec2 pauliZ (F x ω)) ∧
      (∀ x ω : ℝ, F x (ω + 1) = mulVec2 pauliX (F x ω)) := by rfl

theorem IsVectorZakSection.contDiff {F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)}
    (hF : IsVectorZakSection F) : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F) := hF.1

theorem IsVectorZakSection.add_one_left {F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)}
    (hF : IsVectorZakSection F) (x ω : ℝ) :
    F (x + 1) ω = Complex.exp (Real.pi * Complex.I * ω) • mulVec2 pauliZ (F x ω) := hF.2.1 x ω

theorem IsVectorZakSection.add_one_right {F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)}
    (hF : IsVectorZakSection F) (x ω : ℝ) :
    F x (ω + 1) = mulVec2 pauliX (F x ω) := hF.2.2 x ω

theorem isVectorZakSection_zero :
    IsVectorZakSection (fun _ _ : ℝ ↦ (0 : EuclideanSpace ℂ (Fin 2))) :=
  ⟨contDiff_const, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

theorem IsVectorZakSection.add {F₁ F₂ : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)}
    (h₁ : IsVectorZakSection F₁) (h₂ : IsVectorZakSection F₂) :
    IsVectorZakSection (fun x ω ↦ F₁ x ω + F₂ x ω) :=
  ⟨h₁.1.add h₂.1, fun x ω ↦ by simp [h₁.2.1 x ω, h₂.2.1 x ω, mulVec2_add, smul_add],
    fun x ω ↦ by simp [h₁.2.2 x ω, h₂.2.2 x ω, mulVec2_add]⟩

theorem IsVectorZakSection.smul {F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)}
    (hF : IsVectorZakSection F) (c : ℂ) : IsVectorZakSection (fun x ω ↦ c • F x ω) :=
  ⟨hF.1.const_smul c, fun x ω ↦ by dsimp only; rw [hF.2.1 x ω, mulVec2_smul, smul_comm],
    fun x ω ↦ by dsimp only; rw [hF.2.2 x ω, mulVec2_smul]⟩

/-- A vector-Zak multiplier `M ∈ ℳ`: a `C^∞` matrix field `ℝ × ℝ → M₂(ℂ)` satisfying
`M(x + 1, ω) = Z M(x, ω) Z` and `M(x, ω + 1) = X M(x, ω) X`. -/
def IsVectorZakMultiplier (M : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry M) ∧
    (∀ x ω : ℝ, M (x + 1) ω = pauliZ * M x ω * pauliZ) ∧
    (∀ x ω : ℝ, M x (ω + 1) = pauliX * M x ω * pauliX)

theorem isVectorZakMultiplier_def (M : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) :
    IsVectorZakMultiplier M = (ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry M) ∧
      (∀ x ω : ℝ, M (x + 1) ω = pauliZ * M x ω * pauliZ) ∧
      (∀ x ω : ℝ, M x (ω + 1) = pauliX * M x ω * pauliX)) := by rfl

@[simp, grind =] theorem isVectorZakMultiplier_iff {M : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ} :
    IsVectorZakMultiplier M ↔ ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry M) ∧
      (∀ x ω : ℝ, M (x + 1) ω = pauliZ * M x ω * pauliZ) ∧
      (∀ x ω : ℝ, M x (ω + 1) = pauliX * M x ω * pauliX) := by rfl

theorem IsVectorZakMultiplier.contDiff {M : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsVectorZakMultiplier M) : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry M) := hM.1

theorem IsVectorZakMultiplier.add_one_left {M : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsVectorZakMultiplier M) (x ω : ℝ) :
    M (x + 1) ω = pauliZ * M x ω * pauliZ := hM.2.1 x ω

theorem IsVectorZakMultiplier.add_one_right {M : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsVectorZakMultiplier M) (x ω : ℝ) :
    M x (ω + 1) = pauliX * M x ω * pauliX := hM.2.2 x ω

theorem IsVectorZakMultiplier.add {M₁ M₂ : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (h₁ : IsVectorZakMultiplier M₁) (h₂ : IsVectorZakMultiplier M₂) :
    IsVectorZakMultiplier (fun x ω ↦ M₁ x ω + M₂ x ω) :=
  ⟨h₁.1.add h₂.1, fun x ω ↦ by simp [h₁.2.1 x ω, h₂.2.1 x ω, mul_add, add_mul],
    fun x ω ↦ by simp [h₁.2.2 x ω, h₂.2.2 x ω, mul_add, add_mul]⟩

theorem IsVectorZakMultiplier.smul {M : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsVectorZakMultiplier M) (c : ℂ) : IsVectorZakMultiplier (fun x ω ↦ c • M x ω) :=
  ⟨hM.1.const_smul c,
    fun x ω ↦ by simp [hM.2.1 x ω, Algebra.mul_smul_comm, Algebra.smul_mul_assoc],
    fun x ω ↦ by simp [hM.2.2 x ω, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]⟩

theorem IsVectorZakMultiplier.mul {M₁ M₂ : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (h₁ : IsVectorZakMultiplier M₁) (h₂ : IsVectorZakMultiplier M₂) :
    IsVectorZakMultiplier (fun x ω ↦ M₁ x ω * M₂ x ω) :=
  ⟨h₁.1.mul h₂.1,
    fun x ω ↦ by
      dsimp only; rw [h₁.2.1 x ω, h₂.2.1 x ω]
      calc (pauliZ * M₁ x ω * pauliZ) * (pauliZ * M₂ x ω * pauliZ)
          = pauliZ * M₁ x ω * ((pauliZ * pauliZ) * M₂ x ω) * pauliZ := by
              simp only [Matrix.mul_assoc]
        _ = pauliZ * (M₁ x ω * M₂ x ω) * pauliZ := by
              rw [pauliZ_mul_self, Matrix.one_mul]; simp only [Matrix.mul_assoc],
    fun x ω ↦ by
      dsimp only; rw [h₁.2.2 x ω, h₂.2.2 x ω]
      calc (pauliX * M₁ x ω * pauliX) * (pauliX * M₂ x ω * pauliX)
          = pauliX * M₁ x ω * ((pauliX * pauliX) * M₂ x ω) * pauliX := by
              simp only [Matrix.mul_assoc]
        _ = pauliX * (M₁ x ω * M₂ x ω) * pauliX := by
              rw [pauliX_mul_self, Matrix.one_mul]; simp only [Matrix.mul_assoc]⟩

theorem IsVectorZakMultiplier.mulVec2_section {M : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)}
    (hM : IsVectorZakMultiplier M) (hF : IsVectorZakSection F) :
    IsVectorZakSection (fun x ω ↦ mulVec2 (M x ω) (F x ω)) := by
  refine ⟨contDiff_mulVec2 hM.1 hF.1, fun x ω ↦ ?_, fun x ω ↦ ?_⟩
  · dsimp only; rw [hM.2.1 x ω, hF.2.1 x ω, mulVec2_smul, mulVec2_mul, mulVec2_mul,
      mulVec2_pauliZ_pauliZ]
  · dsimp only; rw [hM.2.2 x ω, hF.2.2 x ω, mulVec2_mul, mulVec2_mul, mulVec2_pauliX_pauliX]

/-- A strip-holomorphic vector-Zak section: `F ∈ ℱ` extends holomorphically to some `Ω_ρ` (`ρ > 0`)
and satisfies the complexified quasi-periodicity relations on `Ω_ρ`. -/
def IsStripHoloSection (F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)) : Prop :=
  IsVectorZakSection F ∧ ∃ ρ > 0, ∃ Ftilde : (Fin 2 → ℂ) → EuclideanSpace ℂ (Fin 2),
    DifferentiableOn ℂ Ftilde (omegaStrip ρ) ∧ (∀ x ω : ℝ, Ftilde (realPt x ω) = F x ω) ∧
    (∀ z ∈ omegaStrip ρ, Ftilde (z + Pi.single 0 1) =
      Complex.exp (Real.pi * Complex.I * z 1) • mulVec2 pauliZ (Ftilde z)) ∧
    (∀ z ∈ omegaStrip ρ, Ftilde (z + Pi.single 1 1) = mulVec2 pauliX (Ftilde z))

theorem isStripHoloSection_def (F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)) :
    IsStripHoloSection F = (IsVectorZakSection F ∧
      ∃ ρ > 0, ∃ Ftilde : (Fin 2 → ℂ) → EuclideanSpace ℂ (Fin 2),
        DifferentiableOn ℂ Ftilde (omegaStrip ρ) ∧ (∀ x ω : ℝ, Ftilde (realPt x ω) = F x ω) ∧
        (∀ z ∈ omegaStrip ρ, Ftilde (z + Pi.single 0 1) =
          Complex.exp (Real.pi * Complex.I * z 1) • mulVec2 pauliZ (Ftilde z)) ∧
        (∀ z ∈ omegaStrip ρ, Ftilde (z + Pi.single 1 1) = mulVec2 pauliX (Ftilde z))) := by rfl

@[simp, grind =] theorem isStripHoloSection_iff {F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)} :
    IsStripHoloSection F ↔ IsVectorZakSection F ∧
      ∃ ρ > 0, ∃ Ftilde : (Fin 2 → ℂ) → EuclideanSpace ℂ (Fin 2),
        DifferentiableOn ℂ Ftilde (omegaStrip ρ) ∧ (∀ x ω : ℝ, Ftilde (realPt x ω) = F x ω) ∧
        (∀ z ∈ omegaStrip ρ, Ftilde (z + Pi.single 0 1) =
          Complex.exp (Real.pi * Complex.I * z 1) • mulVec2 pauliZ (Ftilde z)) ∧
        (∀ z ∈ omegaStrip ρ, Ftilde (z + Pi.single 1 1) = mulVec2 pauliX (Ftilde z)) := by rfl

theorem IsStripHoloSection.isVectorZakSection {F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)}
    (hF : IsStripHoloSection F) : IsVectorZakSection F := hF.1

theorem IsStripHoloSection.exists_holoExt {F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)}
    (hF : IsStripHoloSection F) :
    ∃ ρ > 0, ∃ Ftilde : (Fin 2 → ℂ) → EuclideanSpace ℂ (Fin 2),
      DifferentiableOn ℂ Ftilde (omegaStrip ρ) ∧ (∀ x ω : ℝ, Ftilde (realPt x ω) = F x ω) ∧
      (∀ z ∈ omegaStrip ρ, Ftilde (z + Pi.single 0 1) =
        Complex.exp (Real.pi * Complex.I * z 1) • mulVec2 pauliZ (Ftilde z)) ∧
      (∀ z ∈ omegaStrip ρ, Ftilde (z + Pi.single 1 1) = mulVec2 pauliX (Ftilde z)) := hF.2

private lemma contDiff_realPt_comp_holo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {ρ : ℝ} (hρ : 0 < ρ) {g : (Fin 2 → ℂ) → E}
    (hg : DifferentiableOn ℂ g (omegaStrip ρ)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ g (realPt p.1 p.2)) := by
  have hr : ContDiffOn ℝ (⊤ : ℕ∞) g (omegaStrip ρ) :=
    (hg.contDiffOn_of_finiteDimensional (isOpen_omegaStrip ρ)).restrict_scalars ℝ
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ realPt p.1 p.2) := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact Complex.ofRealCLM.contDiff.comp contDiff_fst
    · exact Complex.ofRealCLM.contDiff.comp contDiff_snd
  exact hr.comp_contDiff hlin (fun p ↦ realPt_mem_omegaStrip hρ p.1 p.2)

theorem isStripHoloSection_of_holoExt {ρ : ℝ} (hρ : 0 < ρ)
    {Ftilde : (Fin 2 → ℂ) → EuclideanSpace ℂ (Fin 2)}
    (hdiff : DifferentiableOn ℂ Ftilde (omegaStrip ρ))
    (hqp1 : ∀ z ∈ omegaStrip ρ, Ftilde (z + Pi.single 0 1) =
      Complex.exp (Real.pi * Complex.I * z 1) • mulVec2 pauliZ (Ftilde z))
    (hqp2 : ∀ z ∈ omegaStrip ρ, Ftilde (z + Pi.single 1 1) = mulVec2 pauliX (Ftilde z)) :
    IsStripHoloSection (fun x ω ↦ Ftilde (realPt x ω)) := by
  refine ⟨⟨contDiff_realPt_comp_holo hρ hdiff, fun x ω ↦ ?_, fun x ω ↦ ?_⟩,
    ρ, hρ, Ftilde, hdiff, fun _ _ ↦ rfl, hqp1, hqp2⟩
  · dsimp only; rw [realPt_add_left, Complex.ofReal_one, hqp1 _ (realPt_mem_omegaStrip hρ x ω),
      realPt_one]
  · dsimp only; rw [realPt_add_right, Complex.ofReal_one, hqp2 _ (realPt_mem_omegaStrip hρ x ω)]

theorem IsStripHoloSection.add {F₁ F₂ : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)}
    (h₁ : IsStripHoloSection F₁) (h₂ : IsStripHoloSection F₂) :
    IsStripHoloSection (fun x ω ↦ F₁ x ω + F₂ x ω) := by
  rcases h₁ with ⟨hv₁, ρ₁, hρ₁, G₁, hd₁, he₁, hq₁a, hq₁b⟩
  rcases h₂ with ⟨hv₂, ρ₂, hρ₂, G₂, hd₂, he₂, hq₂a, hq₂b⟩
  refine ⟨hv₁.add hv₂, min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun z ↦ G₁ z + G₂ z,
    (hd₁.mono (omegaStrip_mono (min_le_left _ _))).add
      (hd₂.mono (omegaStrip_mono (min_le_right _ _))),
    fun x ω ↦ by simp [he₁ x ω, he₂ x ω], fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · simp [hq₁a z (omegaStrip_mono (min_le_left _ _) hz),
      hq₂a z (omegaStrip_mono (min_le_right _ _) hz), mulVec2_add, smul_add]
  · simp [hq₁b z (omegaStrip_mono (min_le_left _ _) hz),
      hq₂b z (omegaStrip_mono (min_le_right _ _) hz), mulVec2_add]

theorem IsStripHoloSection.smul {F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)}
    (hF : IsStripHoloSection F) (c : ℂ) : IsStripHoloSection (fun x ω ↦ c • F x ω) := by
  rcases hF with ⟨hv, ρ, hρ, G, hd, he, hqa, hqb⟩
  refine ⟨hv.smul c, ρ, hρ, fun z ↦ c • G z, hd.const_smul c, fun x ω ↦ by simp [he x ω],
    fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · dsimp only; rw [hqa z hz, mulVec2_smul, smul_comm]
  · dsimp only; rw [hqb z hz, mulVec2_smul]

/-- A strip-holomorphic vector-Zak multiplier: `M ∈ ℳ` extends holomorphically to some `Ω_ρ`
(`ρ > 0`) and satisfies the complexified matrix quasi-periodicity relations on `Ω_ρ`. -/
def IsStripHoloMultiplier (M : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  IsVectorZakMultiplier M ∧ ∃ ρ > 0, ∃ Mtilde : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ,
    DifferentiableOn ℂ Mtilde (omegaStrip ρ) ∧ (∀ x ω : ℝ, Mtilde (realPt x ω) = M x ω) ∧
    (∀ z ∈ omegaStrip ρ, Mtilde (z + Pi.single 0 1) = pauliZ * Mtilde z * pauliZ) ∧
    (∀ z ∈ omegaStrip ρ, Mtilde (z + Pi.single 1 1) = pauliX * Mtilde z * pauliX)

theorem isStripHoloMultiplier_def (M : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) :
    IsStripHoloMultiplier M = (IsVectorZakMultiplier M ∧
      ∃ ρ > 0, ∃ Mtilde : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ,
        DifferentiableOn ℂ Mtilde (omegaStrip ρ) ∧ (∀ x ω : ℝ, Mtilde (realPt x ω) = M x ω) ∧
        (∀ z ∈ omegaStrip ρ, Mtilde (z + Pi.single 0 1) = pauliZ * Mtilde z * pauliZ) ∧
        (∀ z ∈ omegaStrip ρ, Mtilde (z + Pi.single 1 1) = pauliX * Mtilde z * pauliX)) := by rfl

@[simp, grind =] theorem isStripHoloMultiplier_iff {M : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ} :
    IsStripHoloMultiplier M ↔ IsVectorZakMultiplier M ∧
      ∃ ρ > 0, ∃ Mtilde : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ,
        DifferentiableOn ℂ Mtilde (omegaStrip ρ) ∧ (∀ x ω : ℝ, Mtilde (realPt x ω) = M x ω) ∧
        (∀ z ∈ omegaStrip ρ, Mtilde (z + Pi.single 0 1) = pauliZ * Mtilde z * pauliZ) ∧
        (∀ z ∈ omegaStrip ρ, Mtilde (z + Pi.single 1 1) = pauliX * Mtilde z * pauliX) := by rfl

theorem IsStripHoloMultiplier.isVectorZakMultiplier
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hM : IsStripHoloMultiplier M) :
    IsVectorZakMultiplier M := hM.1

theorem IsStripHoloMultiplier.exists_holoExt
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hM : IsStripHoloMultiplier M) :
    ∃ ρ > 0, ∃ Mtilde : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ,
      DifferentiableOn ℂ Mtilde (omegaStrip ρ) ∧ (∀ x ω : ℝ, Mtilde (realPt x ω) = M x ω) ∧
      (∀ z ∈ omegaStrip ρ, Mtilde (z + Pi.single 0 1) = pauliZ * Mtilde z * pauliZ) ∧
      (∀ z ∈ omegaStrip ρ, Mtilde (z + Pi.single 1 1) = pauliX * Mtilde z * pauliX) := hM.2

theorem isStripHoloMultiplier_of_holoExt {ρ : ℝ} (hρ : 0 < ρ)
    {Mtilde : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ}
    (hdiff : DifferentiableOn ℂ Mtilde (omegaStrip ρ))
    (hqp1 : ∀ z ∈ omegaStrip ρ, Mtilde (z + Pi.single 0 1) = pauliZ * Mtilde z * pauliZ)
    (hqp2 : ∀ z ∈ omegaStrip ρ, Mtilde (z + Pi.single 1 1) = pauliX * Mtilde z * pauliX) :
    IsStripHoloMultiplier (fun x ω ↦ Mtilde (realPt x ω)) := by
  refine ⟨⟨contDiff_realPt_comp_holo hρ hdiff, fun x ω ↦ ?_, fun x ω ↦ ?_⟩,
    ρ, hρ, Mtilde, hdiff, fun _ _ ↦ rfl, hqp1, hqp2⟩
  · dsimp only; rw [realPt_add_left, Complex.ofReal_one, hqp1 _ (realPt_mem_omegaStrip hρ x ω)]
  · dsimp only; rw [realPt_add_right, Complex.ofReal_one, hqp2 _ (realPt_mem_omegaStrip hρ x ω)]

theorem IsStripHoloMultiplier.mulVec2_section {M : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)}
    (hM : IsStripHoloMultiplier M) (hF : IsStripHoloSection F) :
    IsStripHoloSection (fun x ω ↦ mulVec2 (M x ω) (F x ω)) := by
  rcases hM with ⟨hMv, ρ₁, hρ₁, Mtilde, hdM, heM, hqM1, hqM2⟩
  rcases hF with ⟨hFv, ρ₂, hρ₂, Ftilde, hdF, heF, hqF1, hqF2⟩
  refine ⟨hMv.mulVec2_section hFv, min ρ₁ ρ₂, lt_min hρ₁ hρ₂,
    fun z ↦ mulVec2 (Mtilde z) (Ftilde z),
    differentiableOn_mulVec2 (hdM.mono (omegaStrip_mono (min_le_left _ _)))
      (hdF.mono (omegaStrip_mono (min_le_right _ _))),
    fun x ω ↦ by simp [heM x ω, heF x ω], fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · dsimp only; rw [hqM1 z (omegaStrip_mono (min_le_left _ _) hz),
      hqF1 z (omegaStrip_mono (min_le_right _ _) hz), mulVec2_smul, mulVec2_mul, mulVec2_mul,
      mulVec2_pauliZ_pauliZ]
  · dsimp only; rw [hqM2 z (omegaStrip_mono (min_le_left _ _) hz),
      hqF2 z (omegaStrip_mono (min_le_right _ _) hz), mulVec2_mul, mulVec2_mul,
      mulVec2_pauliX_pauliX]

/-- Complexified Fourier multiplier mode `L_{m,n}(z) = exp(π i (n z₀ - m z₁ + m n)) Z^m X^n`. -/
def vectorZakModeC (m n : ℤ) (z : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.exp (Real.pi * Complex.I *
      ((n : ℂ) * z 0 - (m : ℂ) * z 1 + ((m * n : ℤ) : ℂ))) •
    (pauliZPow m * pauliXPow n)

theorem vectorZakModeC_def (m n : ℤ) (z : Fin 2 → ℂ) :
    vectorZakModeC m n z =
      Complex.exp (Real.pi * Complex.I *
          ((n : ℂ) * z 0 - (m : ℂ) * z 1 + ((m * n : ℤ) : ℂ))) •
        (pauliZPow m * pauliXPow n) := by rfl

@[simp, grind =] theorem vectorZakModeC_apply (m n : ℤ) (z : Fin 2 → ℂ) (i j : Fin 2) :
    vectorZakModeC m n z i j =
      Complex.exp (Real.pi * Complex.I *
          ((n : ℂ) * z 0 - (m : ℂ) * z 1 + ((m * n : ℤ) : ℂ))) *
        (pauliZPow m * pauliXPow n) i j := by rfl

/-- Half-lattice vector-Zak multiplier mode `L_{m,n}(x, ω) = exp(π i (n x - m ω + m n)) Z^m X^n`. -/
def vectorZakMode (m n : ℤ) (x ω : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  vectorZakModeC m n (realPt x ω)

theorem vectorZakMode_def (m n : ℤ) (x ω : ℝ) :
    vectorZakMode m n x ω = Complex.exp (Real.pi * Complex.I *
        ((n : ℂ) * (x : ℂ) - (m : ℂ) * (ω : ℂ) + ((m * n : ℤ) : ℂ))) •
      (pauliZPow m * pauliXPow n) := by rfl

@[simp, grind =] theorem vectorZakMode_apply (m n : ℤ) (x ω : ℝ) (i j : Fin 2) :
    vectorZakMode m n x ω i j = Complex.exp (Real.pi * Complex.I *
        ((n : ℂ) * (x : ℂ) - (m : ℂ) * (ω : ℂ) + ((m * n : ℤ) : ℂ))) *
      (pauliZPow m * pauliXPow n) i j := by rfl

theorem differentiable_vectorZakModeC (m n : ℤ) : Differentiable ℂ (vectorZakModeC m n) :=
  (Differentiable.cexp ((differentiable_const _).mul
    ((((differentiable_const _).mul (differentiable_apply 0)).sub
      ((differentiable_const _).mul (differentiable_apply 1))).add
        (differentiable_const _)))).smul (differentiable_const _)

theorem vectorZakModeC_add_single_zero (m n : ℤ) (z : Fin 2 → ℂ) :
    vectorZakModeC m n (z + Pi.single 0 1) = pauliZ * vectorZakModeC m n z * pauliZ := by
  simp only [vectorZakModeC, Pi.add_apply, Pi.single_eq_same]
  rw [show (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) 1 = 0 by simp, add_zero,
    show Real.pi * Complex.I * ((n : ℂ) * (z 0 + 1) - (m : ℂ) * z 1 + ((m * n : ℤ) : ℂ)) =
      Real.pi * Complex.I * ((n : ℂ) * z 0 - (m : ℂ) * z 1 + ((m * n : ℤ) : ℂ)) +
        (n : ℂ) * (Real.pi * Complex.I) by ring,
    Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, pauliZ_mul_pauliZPow_mul_pauliXPow_mul_pauliZ, smul_smul, mul_comm]

theorem vectorZakModeC_add_single_one (m n : ℤ) (z : Fin 2 → ℂ) :
    vectorZakModeC m n (z + Pi.single 1 1) = pauliX * vectorZakModeC m n z * pauliX := by
  simp only [vectorZakModeC, Pi.add_apply, Pi.single_eq_same]
  rw [show (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) 0 = 0 by simp, add_zero]
  have hneg : ((-1 : ℂ) ^ (-m)) = (-1 : ℂ) ^ m := by
    rw [zpow_neg]; refine inv_eq_of_mul_eq_one_right ?_
    rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num
  rw [show Real.pi * Complex.I * ((n : ℂ) * z 0 - (m : ℂ) * (z 1 + 1) + ((m * n : ℤ) : ℂ)) =
      Real.pi * Complex.I * ((n : ℂ) * z 0 - (m : ℂ) * z 1 + ((m * n : ℤ) : ℂ)) +
        (-m : ℤ) * (Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, hneg, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, pauliX_mul_pauliZPow_mul_pauliXPow_mul_pauliX, smul_smul, mul_comm]

theorem isStripHoloMultiplier_vectorZakMode (m n : ℤ) :
    IsStripHoloMultiplier (vectorZakMode m n) :=
  isStripHoloMultiplier_of_holoExt zero_lt_one (differentiable_vectorZakModeC m n).differentiableOn
    (fun z _ ↦ vectorZakModeC_add_single_zero m n z)
    (fun z _ ↦ vectorZakModeC_add_single_one m n z)

theorem isVectorZakMultiplier_vectorZakMode (m n : ℤ) :
    IsVectorZakMultiplier (vectorZakMode m n) :=
  (isStripHoloMultiplier_vectorZakMode m n).isVectorZakMultiplier

theorem exp_mul_vectorZakModeC (m n p q : ℤ) (z : Fin 2 → ℂ) :
    Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * z 0 - (m : ℂ) * z 1)) •
        vectorZakModeC p q z = vectorZakModeC (2 * m + p) (2 * n + q) z := by
  simp only [vectorZakModeC, smul_smul, ← Complex.exp_add, pauliZPow_two_mul_add,
    pauliXPow_two_mul_add]
  congr 1
  have hexp : 2 * Real.pi * Complex.I * ((n : ℂ) * z 0 - (m : ℂ) * z 1) +
        Real.pi * Complex.I * ((q : ℂ) * z 0 - (p : ℂ) * z 1 + ((p * q : ℤ) : ℂ)) =
      Real.pi * Complex.I * (((2 * n + q : ℤ) : ℂ) * z 0 - ((2 * m + p : ℤ) : ℂ) * z 1 +
        (((2 * m + p) * (2 * n + q) : ℤ) : ℂ)) -
        ((2 * m * n + m * q + n * p : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [hexp, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]

theorem norm_vectorZakModeC_le (m n : ℤ) (z : Fin 2 → ℂ) :
    ‖vectorZakModeC m n z‖ ≤
      Real.exp (Real.pi * (|(n : ℝ)| * |(z 0).im| + |(m : ℝ)| * |(z 1).im|)) := by
  rw [vectorZakModeC, norm_smul, l2_opNorm_pauliZPow_mul_pauliXPow, mul_one, Complex.norm_exp,
    Real.exp_le_exp]
  have hre : (Real.pi * Complex.I * ((n : ℂ) * z 0 - (m : ℂ) * z 1 + ((m * n : ℤ) : ℂ))).re =
      Real.pi * (-(n : ℝ) * (z 0).im + (m : ℝ) * (z 1).im) := by
    simp [Complex.mul_re, Complex.mul_im, Complex.sub_im, Complex.add_im]; ring
  rw [hre]
  have h1 : -(n : ℝ) * (z 0).im ≤ |(n : ℝ)| * |(z 0).im| := by
    simpa [abs_neg, abs_mul] using le_abs_self (-(n : ℝ) * (z 0).im)
  have h2 : (m : ℝ) * (z 1).im ≤ |(m : ℝ)| * |(z 1).im| := by
    simpa [abs_mul] using le_abs_self ((m : ℝ) * (z 1).im)
  nlinarith [Real.pi_pos]

@[simp] theorem norm_vectorZakMode (m n : ℤ) (x ω : ℝ) : ‖vectorZakMode m n x ω‖ = 1 := by
  rw [vectorZakMode, vectorZakModeC, norm_smul, l2_opNorm_pauliZPow_mul_pauliXPow, mul_one,
    Complex.norm_exp]
  have hre : (Real.pi * Complex.I *
      ((n : ℂ) * (realPt x ω 0) - (m : ℂ) * (realPt x ω 1) + ((m * n : ℤ) : ℂ))).re = 0 := by
    simp [realPt]
  rw [hre, Real.exp_zero]

end Papers.arxiv_2608_13539
