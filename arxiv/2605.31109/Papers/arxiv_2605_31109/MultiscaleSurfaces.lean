module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabin-Viorel Anton, Bernardo Sousa Alves,
   Christian Siemes, Jose van den IJssel, Pieter N. A. M. Visser, "An extended scattering kernel
   formalism for multi-scale gas-surface dynamics", arXiv:2605.31109 (v2; prev. v1),
   https://arxiv.org/abs/2605.31109. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import PaperLib.Analysis.KineticTransport.SphericalTurnOperator
public import Papers.arxiv_2605_31109.Frames
public import Papers.arxiv_2605_31109.Surfaces

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases

/-!
# Multi-Scale Rough Surfaces, Height Addition, Shadowing, and Visible Flux

Formalizes `def:surface_multiscale`, `def:local_smoothness`, `def:surface_multiscale_height`,
`def:shadowing_multi_scale`, `eq:shadowing_multiscale`, and `def:visible_flux_multiscale` from
`sn-article.tex` (`arXiv:2605.31109v2`, lines 964–1294).
-/

public section
namespace Papers.arxiv_2605_31109
open Filter MeasureTheory KineticTransport
open scoped ENNReal InnerProductSpace ContDiff
noncomputable section

/-! ### 1. Conditional normal densities and multi-scale surfaces (`def:surface_multiscale`) -/

/-- Conditional normal PDF `p_n(nCurr | nPrev)` on `S² × S²` (`def:surface_multiscale`). -/
@[ext] structure ConditionalNormalDensity where
  /-- Density `(nCurr, nPrev) ↦ p_n(nCurr | nPrev)`. -/ toFun : UnitSphere 3 → UnitSphere 3 → ℝ
  /-- Joint Borel measurability. -/ measurable_toFun : Measurable (Function.uncurry toFun)
  /-- Non-negativity. -/ nonneg : ∀ nCurr nPrev, 0 ≤ toFun nCurr nPrev
  /-- Integrability in `nCurr` wrt `sphereMeasure 3`. -/
  integrable : ∀ nPrev, Integrable (fun nCurr ↦ toFun nCurr nPrev) (sphereMeasure 3)
  /-- Normalization `∫_{S²} p_n(nCurr | nPrev) dnCurr = 1`. -/
  integral_eq_one : ∀ nPrev, ∫ nCurr, toFun nCurr nPrev ∂(sphereMeasure 3) = 1

instance : CoeFun ConditionalNormalDensity (fun _ ↦ UnitSphere 3 → UnitSphere 3 → ℝ) where
  coe := ConditionalNormalDensity.toFun
namespace ConditionalNormalDensity
variable (p : ConditionalNormalDensity)
@[simp] theorem coe_mk (f : UnitSphere 3 → UnitSphere 3 → ℝ) (h1 h2 h3 h4) :
    ((mk f h1 h2 h3 h4 : ConditionalNormalDensity) : UnitSphere 3 → UnitSphere 3 → ℝ) = f := rfl
theorem apply_nonneg (nCurr nPrev : UnitSphere 3) : 0 ≤ p nCurr nPrev := p.nonneg nCurr nPrev
theorem measurable_left (nPrev : UnitSphere 3) : Measurable (fun nCurr ↦ p nCurr nPrev) :=
  p.measurable_toFun.comp (measurable_id.prodMk measurable_const)
/-- Marginal `NormalDensity` obtained by conditioning `p` on `nPrev`. -/
def toNormalDensity (nPrev : UnitSphere 3) : NormalDensity where
  toFun nCurr := p nCurr nPrev; nonneg nCurr := p.nonneg nCurr nPrev
  integrable := p.integrable nPrev; integral_eq_one := p.integral_eq_one nPrev
theorem toNormalDensity_def (nPrev : UnitSphere 3) :
    (p.toNormalDensity nPrev).toFun = fun nCurr ↦ p nCurr nPrev := by rw [toNormalDensity]
@[simp] theorem toNormalDensity_apply (nPrev nCurr : UnitSphere 3) :
    p.toNormalDensity nPrev nCurr = p nCurr nPrev := congrFun (p.toNormalDensity_def nPrev) nCurr
/-- Transition probability measure `(sphereMeasure 3).withDensity (p · nPrev)` on `S²`. -/
def toMeasure (nPrev : UnitSphere 3) : Measure (UnitSphere 3) :=
  (sphereMeasure 3).withDensity (fun nCurr ↦ ENNReal.ofReal (p nCurr nPrev))
theorem toMeasure_def (nPrev : UnitSphere 3) : p.toMeasure nPrev =
    (sphereMeasure 3).withDensity (fun nCurr ↦ ENNReal.ofReal (p nCurr nPrev)) := by rw [toMeasure]
@[simp] theorem toMeasure_apply (nPrev : UnitSphere 3) {s : Set (UnitSphere 3)}
    (hs : MeasurableSet s) :
    p.toMeasure nPrev s = ∫⁻ nCurr in s, ENNReal.ofReal (p nCurr nPrev) ∂(sphereMeasure 3) := by
  rw [toMeasure_def, withDensity_apply _ hs]
end ConditionalNormalDensity

instance instIsProbabilityMeasureConditionalToMeasure (p : ConditionalNormalDensity)
    (nPrev : UnitSphere 3) : IsProbabilityMeasure (p.toMeasure nPrev) := by
  refine ⟨?_⟩; rw [p.toMeasure_apply nPrev MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (p.integrable nPrev)
      (Filter.Eventually.of_forall fun nCurr ↦ p.nonneg nCurr nPrev),
    p.integral_eq_one nPrev, ENNReal.ofReal_one]

/-- Velocity-dependent conditional normal PDF `p_n(nCurr | nPrev, v)` on `S² × S² × ℝ³`. -/
@[ext] structure VelConditionalNormalDensity where
  /-- Density `(nCurr, nPrev, v) ↦ p_n(nCurr | nPrev, v)`. -/
  toFun : UnitSphere 3 → UnitSphere 3 → EuclideanSpace ℝ (Fin 3) → ℝ
  /-- Joint Borel measurability on `S² × S² × ℝ³`. -/ measurable_toFun : Measurable
    (fun q : UnitSphere 3 × UnitSphere 3 × EuclideanSpace ℝ (Fin 3) ↦ toFun q.1 q.2.1 q.2.2)
  /-- Non-negativity. -/ nonneg : ∀ nCurr nPrev v, 0 ≤ toFun nCurr nPrev v
  /-- Integrability in `nCurr` for fixed `(nPrev, v)`. -/
  integrable : ∀ nPrev v, Integrable (fun nCurr ↦ toFun nCurr nPrev v) (sphereMeasure 3)
  /-- Normalization `∫_{S²} p_n(nCurr | nPrev, v) dnCurr = 1`. -/
  integral_eq_one : ∀ nPrev v, ∫ nCurr, toFun nCurr nPrev v ∂(sphereMeasure 3) = 1

instance : CoeFun VelConditionalNormalDensity
    (fun _ ↦ UnitSphere 3 → UnitSphere 3 → EuclideanSpace ℝ (Fin 3) → ℝ) where
  coe := VelConditionalNormalDensity.toFun
namespace VelConditionalNormalDensity
variable (p : VelConditionalNormalDensity)
@[simp] theorem coe_mk (f : UnitSphere 3 → UnitSphere 3 → EuclideanSpace ℝ (Fin 3) → ℝ)
    (h1 h2 h3 h4) : ((mk f h1 h2 h3 h4 : VelConditionalNormalDensity) :
      UnitSphere 3 → UnitSphere 3 → EuclideanSpace ℝ (Fin 3) → ℝ) = f := rfl
theorem apply_nonneg (nCurr nPrev : UnitSphere 3) (v : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ p nCurr nPrev v := p.nonneg nCurr nPrev v
/-- Restrict a velocity-dependent conditional density to fixed velocity `v`. -/
def atVel (v : EuclideanSpace ℝ (Fin 3)) : ConditionalNormalDensity where
  toFun nCurr nPrev := p nCurr nPrev v
  measurable_toFun :=
    p.measurable_toFun.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  nonneg nCurr nPrev := p.nonneg nCurr nPrev v
  integrable nPrev := p.integrable nPrev v; integral_eq_one nPrev := p.integral_eq_one nPrev v
theorem atVel_def (v : EuclideanSpace ℝ (Fin 3)) :
    (p.atVel v).toFun = fun nCurr nPrev ↦ p nCurr nPrev v := by rw [atVel]
@[simp] theorem atVel_apply (v : EuclideanSpace ℝ (Fin 3)) (nCurr nPrev : UnitSphere 3) :
    p.atVel v nCurr nPrev = p nCurr nPrev v := congrFun (congrFun (p.atVel_def v) nCurr) nPrev
/-- Lift a velocity-independent `ConditionalNormalDensity` to `VelConditionalNormalDensity`. -/
def ofVelIndependent (q : ConditionalNormalDensity) : VelConditionalNormalDensity where
  toFun nCurr nPrev _ := q nCurr nPrev
  measurable_toFun :=
    q.measurable_toFun.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  nonneg nCurr nPrev _ := q.nonneg nCurr nPrev
  integrable nPrev _ := q.integrable nPrev; integral_eq_one nPrev _ := q.integral_eq_one nPrev
theorem ofVelIndependent_def (q : ConditionalNormalDensity) :
    (ofVelIndependent q).toFun = fun nCurr nPrev _ ↦ q nCurr nPrev := by rw [ofVelIndependent]
@[simp] theorem ofVelIndependent_apply (q : ConditionalNormalDensity) (nCurr nPrev : UnitSphere 3)
    (v : EuclideanSpace ℝ (Fin 3)) : ofVelIndependent q nCurr nPrev v = q nCurr nPrev :=
  congrFun (congrFun (congrFun (ofVelIndependent_def q) nCurr) nPrev) v
@[simp] theorem atVel_ofVelIndependent (q : ConditionalNormalDensity)
    (v : EuclideanSpace ℝ (Fin 3)) : (ofVelIndependent q).atVel v = q := by ext; simp
/-- Transition probability measure induced by `p(· | nPrev, v)` on `S²`. -/
def toMeasure (nPrev : UnitSphere 3) (v : EuclideanSpace ℝ (Fin 3)) : Measure (UnitSphere 3) :=
  (p.atVel v).toMeasure nPrev
theorem toMeasure_def (nPrev : UnitSphere 3) (v : EuclideanSpace ℝ (Fin 3)) :
    p.toMeasure nPrev v = (p.atVel v).toMeasure nPrev := by rw [toMeasure]
@[simp] theorem toMeasure_apply (nPrev : UnitSphere 3) (v : EuclideanSpace ℝ (Fin 3))
    {s : Set (UnitSphere 3)} (hs : MeasurableSet s) : p.toMeasure nPrev v s =
      ∫⁻ nCurr in s, ENNReal.ofReal (p nCurr nPrev v) ∂(sphereMeasure 3) := by
  rw [toMeasure_def, (p.atVel v).toMeasure_apply nPrev hs]; rfl
end VelConditionalNormalDensity

instance instIsProbabilityMeasureVelConditionalToMeasure (p : VelConditionalNormalDensity)
    (nPrev : UnitSphere 3) (v : EuclideanSpace ℝ (Fin 3)) :
    IsProbabilityMeasure (p.toMeasure nPrev v) := by
  rw [VelConditionalNormalDensity.toMeasure_def]; infer_instance

/-- Multi-scale surface `Ψ^{(m)}` of `m` surfaces and conditional PDFs
(`def:surface_multiscale`). -/
@[ext] structure MultiscaleSurface (m : ℕ) where
  /-- Component surfaces `Ψ₁, ..., Ψₘ`. -/ components : Fin m → GeneralSurface
  /-- Global normal `n_G = n^{(0)} ∈ S²`. -/ nG : UnitSphere 3
  /-- Scale conditional PDFs `p_{n_k}(n^{(k)} | n^{(k-1)})`. -/
  condPdfs : Fin m → ConditionalNormalDensity

/-- Recursive Chapman-Kolmogorov marginal normal PDF `p_n^{(m)}` (`def:surface_multiscale`).
Returns `0` at `m = 0` (flat deterministic normal is `Measure.dirac nG`, not an `S²`-density). -/
def multiscaleNormalPdf :
    ∀ (m : ℕ), (Fin m → ConditionalNormalDensity) → UnitSphere 3 → UnitSphere 3 → ℝ
  | 0, _, _, _ => 0 | 1, p, nG, n => p 0 n nG
  | m + 2, p, nG, n => ∫ nPrev, p (Fin.last (m + 1)) n nPrev *
      multiscaleNormalPdf (m + 1) (fun k ↦ p k.castSucc) nG nPrev ∂(sphereMeasure 3)
theorem multiscaleNormalPdf_def (m : ℕ) (p : Fin m → ConditionalNormalDensity)
    (nG n : UnitSphere 3) : multiscaleNormalPdf m p nG n = match m, p with
      | 0, _ => 0 | 1, p => p 0 n nG
      | m + 2, p => ∫ nPrev, p (Fin.last (m + 1)) n nPrev *
          multiscaleNormalPdf (m + 1) (fun k ↦ p k.castSucc) nG nPrev ∂(sphereMeasure 3) := by
  match m with | 0 => rfl | 1 => rfl | _ + 2 => rfl
@[simp] theorem multiscaleNormalPdf_zero (p : Fin 0 → ConditionalNormalDensity)
    (nG n : UnitSphere 3) : multiscaleNormalPdf 0 p nG n = 0 := by rw [multiscaleNormalPdf_def]
@[simp] theorem multiscaleNormalPdf_one (p : Fin 1 → ConditionalNormalDensity)
    (nG n : UnitSphere 3) : multiscaleNormalPdf 1 p nG n = p 0 n nG := by
  rw [multiscaleNormalPdf_def]
theorem multiscaleNormalPdf_succ_succ (m : ℕ) (p : Fin (m + 2) → ConditionalNormalDensity)
    (nG n : UnitSphere 3) : multiscaleNormalPdf (m + 2) p nG n = ∫ nPrev, p (Fin.last (m + 1))
      n nPrev * multiscaleNormalPdf (m + 1) (fun k ↦ p k.castSucc) nG nPrev ∂(sphereMeasure 3) := by
  rw [multiscaleNormalPdf_def]
theorem multiscaleNormalPdf_nonneg : ∀ (m : ℕ) (p : Fin m → ConditionalNormalDensity)
    (nG n : UnitSphere 3), 0 ≤ multiscaleNormalPdf m p nG n
  | 0, _, _, _ => by rw [multiscaleNormalPdf_zero]
  | 1, p, nG, n => by rw [multiscaleNormalPdf_one]; exact (p 0).nonneg n nG
  | m + 2, p, nG, n => by
    rw [multiscaleNormalPdf_succ_succ]; exact integral_nonneg fun nPrev ↦
      mul_nonneg ((p _).nonneg n nPrev) (multiscaleNormalPdf_nonneg (m + 1) _ nG nPrev)

private theorem bounded_kernel_swap {g f : UnitSphere 3 → ℝ} (q : ConditionalNormalDensity)
    (hgm : Measurable g) (hgn : ∀ a, 0 ≤ g a) {C : ℝ} (hgC : ∀ a, g a ≤ C)
    (hfm : Measurable f) (hfn : ∀ b, 0 ≤ f b) (hfi : Integrable f (sphereMeasure 3)) :
    Integrable (fun a ↦ g a * ∫ b, q a b * f b ∂(sphereMeasure 3)) (sphereMeasure 3) ∧
      ∫ a, g a * ∫ b, q a b * f b ∂(sphereMeasure 3) ∂(sphereMeasure 3) =
      ∫ b, (∫ a, g a * q a b ∂(sphereMeasure 3)) * f b ∂(sphereMeasure 3) := by
  let μ := sphereMeasure 3
  let F : UnitSphere 3 → UnitSphere 3 → ℝ := fun a b ↦ g a * (q a b * f b)
  have hFm : Measurable (Function.uncurry F) :=
    (hgm.comp measurable_fst).mul (q.measurable_toFun.mul (hfm.comp measurable_snd))
  have hFi : ∀ b, Integrable (fun a ↦ F a b) μ := fun b ↦ by
    simpa [F, mul_assoc] using ((q.integrable b).bdd_mul hgm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun a ↦ by
        rw [Real.norm_of_nonneg (hgn a)]; exact hgC a)).mul_const (f b)
  have hFb : Integrable (fun b ↦ ∫ a, ‖F a b‖ ∂μ) μ := by
    refine Integrable.mono' (hfi.const_mul C)
      hFm.norm.stronglyMeasurable.integral_prod_left.aestronglyMeasurable
      (Filter.Eventually.of_forall fun b ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    refine le_trans (integral_mono (hFi b).norm (((q.integrable b).mul_const (f b)).const_mul C)
      fun a ↦ ?_) (by simp_rw [← mul_assoc]; rw [integral_mul_const, integral_const_mul,
        q.integral_eq_one, mul_one])
    rw [Real.norm_of_nonneg (mul_nonneg (hgn a) (mul_nonneg (q.nonneg a b) (hfn b)))]
    exact mul_le_mul_of_nonneg_right (hgC a) (mul_nonneg (q.nonneg a b) (hfn b))
  have hp : Integrable (Function.uncurry F) (μ.prod μ) :=
    (integrable_prod_iff' hFm.aestronglyMeasurable).mpr ⟨Filter.Eventually.of_forall hFi, hFb⟩
  refine ⟨by simpa [F, ← integral_const_mul] using hp.integral_prod_left, ?_⟩
  have hl : (∫ a, g a * ∫ b, q a b * f b ∂μ ∂μ) = ∫ a, ∫ b, F a b ∂μ ∂μ := by
    congr 1 with a; simp [F, integral_const_mul]
  rw [hl, integral_integral_swap hp]; congr 1 with b; simp [μ, F, ← mul_assoc, integral_mul_const]

private theorem multiscaleNormalPdf_props :
    ∀ (m : ℕ) (p : Fin (m + 1) → ConditionalNormalDensity),
      Measurable (Function.uncurry (multiscaleNormalPdf (m + 1) p)) ∧
      (∀ nG, Integrable (multiscaleNormalPdf (m + 1) p nG) (sphereMeasure 3)) ∧
      (∀ nG, ∫ n, multiscaleNormalPdf (m + 1) p nG n ∂(sphereMeasure 3) = 1)
  | 0, p => by
    have heq : Function.uncurry (multiscaleNormalPdf 1 p) = fun q ↦ p 0 q.2 q.1 := by
      ext ⟨nG, n⟩; exact multiscaleNormalPdf_one p nG n
    refine ⟨by rw [heq]; exact (p 0).measurable_toFun.comp measurable_swap, fun nG ↦ ?_, ?_⟩
    · have : multiscaleNormalPdf 1 p nG = fun n ↦ p 0 n nG := by ext n; simp
      rw [this]; exact (p 0).integrable nG
    · intro nG; simp_rw [multiscaleNormalPdf_def]; exact (p 0).integral_eq_one nG
  | m + 1, p => by
    obtain ⟨ihm, ihi, ih1⟩ := multiscaleNormalPdf_props m (fun k ↦ p k.castSucc)
    let q := p (Fin.last (m + 1)); let f := multiscaleNormalPdf (m + 1) (fun k ↦ p k.castSucc)
    have hjoint : Measurable (Function.uncurry (multiscaleNormalPdf (m + 2) p)) := by
      have heq : Function.uncurry (multiscaleNormalPdf (m + 2) p) = fun gn ↦
          ∫ nPrev, q gn.2 nPrev * f gn.1 nPrev ∂(sphereMeasure 3) := by
        ext ⟨nG, n⟩; exact multiscaleNormalPdf_succ_succ m p nG n
      rw [heq]; exact ((q.measurable_toFun.comp ((measurable_snd.comp measurable_fst).prodMk
        measurable_snd)).mul (ihm.comp ((measurable_fst.comp measurable_fst).prodMk
          measurable_snd))).stronglyMeasurable.integral_prod_right.measurable
    have hk : ∀ nG, Integrable (fun a ↦ 1 * ∫ b, q a b * f nG b ∂(sphereMeasure 3))
        (sphereMeasure 3) ∧
        ∫ a, 1 * ∫ b, q a b * f nG b ∂(sphereMeasure 3) ∂(sphereMeasure 3) =
        ∫ b, (∫ a, 1 * q a b ∂(sphereMeasure 3)) * f nG b ∂(sphereMeasure 3) := fun nG ↦
      bounded_kernel_swap q measurable_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
        (ihm.comp (measurable_const.prodMk measurable_id))
        (multiscaleNormalPdf_nonneg (m + 1) _ nG) (ihi nG)
    refine ⟨hjoint, fun nG ↦ ?_, fun nG ↦ ?_⟩
    · have heq : multiscaleNormalPdf (m + 2) p nG =
          fun a ↦ 1 * ∫ b, q a b * f nG b ∂(sphereMeasure 3) := by
        ext a; rw [one_mul, multiscaleNormalPdf_succ_succ]
      rw [heq]; exact (hk nG).1
    · have h2 : ∫ n, multiscaleNormalPdf (m + 2) p nG n ∂(sphereMeasure 3) =
          ∫ a, 1 * ∫ b, q a b * f nG b ∂(sphereMeasure 3) ∂(sphereMeasure 3) := by
        congr 1 with a; rw [one_mul, multiscaleNormalPdf_succ_succ]
      rw [h2, (hk nG).2]; simp_rw [one_mul, q.integral_eq_one, one_mul]; exact ih1 nG

theorem multiscaleNormalPdf_measurable (m : ℕ) (p : Fin m → ConditionalNormalDensity)
    (nG : UnitSphere 3) : Measurable (multiscaleNormalPdf m p nG) := by
  cases m with
  | zero => have h : multiscaleNormalPdf 0 p nG = fun _ ↦ 0 := by ext n; simp
            rw [h]; exact measurable_const
  | succ m => exact (multiscaleNormalPdf_props m p).1.comp (measurable_const.prodMk measurable_id)
theorem multiscaleNormalPdf_integrable (m : ℕ) (p : Fin m → ConditionalNormalDensity)
    (nG : UnitSphere 3) : Integrable (multiscaleNormalPdf m p nG) (sphereMeasure 3) := by
  cases m with
  | zero => have h : multiscaleNormalPdf 0 p nG = fun _ ↦ 0 := by ext n; simp
            rw [h]; exact integrable_zero _ _ _
  | succ m => exact (multiscaleNormalPdf_props m p).2.1 nG
theorem multiscaleNormalPdf_integral_eq_one {m : ℕ} (hm : 1 ≤ m)
    (p : Fin m → ConditionalNormalDensity) (nG : UnitSphere 3) :
    ∫ n, multiscaleNormalPdf m p nG n ∂(sphereMeasure 3) = 1 := by
  cases m with | zero => omega | succ m => exact (multiscaleNormalPdf_props m p).2.2 nG

private theorem integral_mul_multiscaleNormalPdf_cons :
    ∀ (m : ℕ) (p : Fin (m + 2) → ConditionalNormalDensity) (nG : UnitSphere 3)
      (g : UnitSphere 3 → ℝ), Measurable g → (∀ n, 0 ≤ g n) → ∀ {C : ℝ}, (∀ n, g n ≤ C) →
      ∫ n, g n * multiscaleNormalPdf (m + 2) p nG n ∂(sphereMeasure 3) =
        ∫ n₁, (∫ n, g n * multiscaleNormalPdf (m + 1) (fun k ↦ p k.succ) n₁ n
          ∂(sphereMeasure 3)) * p 0 n₁ nG ∂(sphereMeasure 3)
  | 0, p, nG, g, hgm, hgn, _, hgC => by
    have hstep : ∀ n, multiscaleNormalPdf 2 p nG n =
        ∫ n₁, p 1 n n₁ * p 0 n₁ nG ∂(sphereMeasure 3) := fun n ↦ by
      rw [multiscaleNormalPdf_succ_succ]; simp_rw [multiscaleNormalPdf_def]; rfl
    simp_rw [hstep]
    rw [(bounded_kernel_swap (p 1) hgm hgn hgC ((p 0).measurable_left nG)
      (fun n₁ ↦ (p 0).nonneg n₁ nG) ((p 0).integrable nG)).2]
    simp_rw [multiscaleNormalPdf_def]; rfl
  | m + 1, p, nG, g, hgm, hgn, C, hgC => by
    let μ := sphereMeasure 3; let q := p (Fin.last (m + 2))
    let pCast : Fin (m + 2) → _ := fun k ↦ p k.castSucc
    have hstep : ∀ n, multiscaleNormalPdf (m + 3) p nG n =
        ∫ nPrev, q n nPrev * multiscaleNormalPdf (m + 2) pCast nG nPrev ∂μ :=
      fun n ↦ multiscaleNormalPdf_succ_succ (m + 1) p nG n
    simp_rw [hstep]
    rw [(bounded_kernel_swap q hgm hgn hgC (multiscaleNormalPdf_measurable (m + 2) pCast nG)
      (multiscaleNormalPdf_nonneg (m + 2) pCast nG)
      (multiscaleNormalPdf_integrable (m + 2) pCast nG)).2]
    let g' : UnitSphere 3 → ℝ := fun nPrev ↦ ∫ n, g n * q n nPrev ∂μ
    have hg'm : Measurable g' := ((hgm.comp measurable_fst).mul
      q.measurable_toFun).stronglyMeasurable.integral_prod_left.measurable
    have hg'C : ∀ nPrev, g' nPrev ≤ C := fun nPrev ↦ le_trans (integral_mono
      ((q.integrable nPrev).bdd_mul hgm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun n ↦ by rw [Real.norm_of_nonneg (hgn n)]; exact hgC n))
      ((q.integrable nPrev).const_mul C) fun n ↦
        mul_le_mul_of_nonneg_right (hgC n) (q.nonneg n nPrev))
      (by rw [integral_const_mul, q.integral_eq_one nPrev, mul_one])
    rw [integral_mul_multiscaleNormalPdf_cons m pCast nG g' hg'm
      (fun nPrev ↦ integral_nonneg fun n ↦ mul_nonneg (hgn n) (q.nonneg n nPrev)) hg'C]
    congr 1 with n₁; congr 1
    exact ((bounded_kernel_swap q hgm hgn hgC
      (multiscaleNormalPdf_measurable (m + 1) (fun k ↦ pCast k.succ) n₁)
      (multiscaleNormalPdf_nonneg (m + 1) (fun k ↦ pCast k.succ) n₁)
      (multiscaleNormalPdf_integrable (m + 1) (fun k ↦ pCast k.succ) n₁)).2).symm

/-- `NormalDensity` packaged from `multiscaleNormalPdf (m + 1) p nG`. -/
def multiscaleNormalDensity (m : ℕ) (p : Fin (m + 1) → ConditionalNormalDensity)
    (nG : UnitSphere 3) : NormalDensity where
  toFun := multiscaleNormalPdf (m + 1) p nG
  nonneg n := multiscaleNormalPdf_nonneg (m + 1) p nG n
  integrable := multiscaleNormalPdf_integrable (m + 1) p nG
  integral_eq_one := multiscaleNormalPdf_integral_eq_one (by omega) p nG
theorem multiscaleNormalDensity_def (m : ℕ) (p : Fin (m + 1) → ConditionalNormalDensity)
    (nG : UnitSphere 3) : (multiscaleNormalDensity m p nG).toFun =
      multiscaleNormalPdf (m + 1) p nG := by rw [multiscaleNormalDensity]
@[simp] theorem multiscaleNormalDensity_apply (m : ℕ) (p : Fin (m + 1) → ConditionalNormalDensity)
    (nG n : UnitSphere 3) : multiscaleNormalDensity m p nG n =
      multiscaleNormalPdf (m + 1) p nG n := congrFun (multiscaleNormalDensity_def m p nG) n

/-- Multi-scale marginal normal probability measure on `S²` (`Measure.dirac nG` at `m = 0`). -/
def multiscaleNormalMeasure :
    ∀ (m : ℕ), (Fin m → ConditionalNormalDensity) → UnitSphere 3 → Measure (UnitSphere 3)
  | 0, _, nG => Measure.dirac nG | m + 1, p, nG =>
    (sphereMeasure 3).withDensity (fun n ↦ ENNReal.ofReal (multiscaleNormalPdf (m + 1) p nG n))
theorem multiscaleNormalMeasure_def (m : ℕ) (p : Fin m → ConditionalNormalDensity)
    (nG : UnitSphere 3) : multiscaleNormalMeasure m p nG = match m, p with
      | 0, _ => Measure.dirac nG | m + 1, p => (sphereMeasure 3).withDensity
          (fun n ↦ ENNReal.ofReal (multiscaleNormalPdf (m + 1) p nG n)) := by
  match m with | 0 => rfl | _ + 1 => rfl
@[simp] theorem multiscaleNormalMeasure_zero (p : Fin 0 → ConditionalNormalDensity)
    (nG : UnitSphere 3) : multiscaleNormalMeasure 0 p nG = Measure.dirac nG := by
  rw [multiscaleNormalMeasure_def]
theorem multiscaleNormalMeasure_succ (m : ℕ) (p : Fin (m + 1) → ConditionalNormalDensity)
    (nG : UnitSphere 3) : multiscaleNormalMeasure (m + 1) p nG = (sphereMeasure 3).withDensity
      (fun n ↦ ENNReal.ofReal (multiscaleNormalPdf (m + 1) p nG n)) := by
  rw [multiscaleNormalMeasure_def]
@[simp] theorem multiscaleNormalMeasure_one (p : Fin 1 → ConditionalNormalDensity)
    (nG : UnitSphere 3) : multiscaleNormalMeasure 1 p nG = (p 0).toMeasure nG := by
  rw [multiscaleNormalMeasure_def, (p 0).toMeasure_def]; simp_rw [multiscaleNormalPdf_def]
instance instIsProbabilityMeasureMultiscaleNormalMeasure :
    ∀ (m : ℕ) (p : Fin m → ConditionalNormalDensity) (nG : UnitSphere 3),
      IsProbabilityMeasure (multiscaleNormalMeasure m p nG)
  | 0, _, nG => by rw [multiscaleNormalMeasure_zero]; infer_instance
  | m + 1, p, nG => by
    refine ⟨?_⟩; rw [multiscaleNormalMeasure_succ, withDensity_apply _ MeasurableSet.univ,
      setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal (multiscaleNormalPdf_integrable
        (m + 1) p nG) (Filter.Eventually.of_forall fun n ↦ multiscaleNormalPdf_nonneg _ p nG n),
      multiscaleNormalPdf_integral_eq_one (by omega), ENNReal.ofReal_one]

/-! ### 2. Local smoothness and visible flux of a measure (`def:local_smoothness`) -/

/-- Markov transition kernel of surface normals on `S²`. -/
abbrev NormalTransitionKernel := UnitSphere 3 → Measure (UnitSphere 3)
/-- Smoothness in the local frame: `κ nPrev = δ_{nPrev}` (`def:local_smoothness`). -/
def IsLocallySmoothKernel (κ : NormalTransitionKernel) : Prop :=
  ∀ nPrev, κ nPrev = Measure.dirac nPrev
theorem IsLocallySmoothKernel_def (κ : NormalTransitionKernel) :
    IsLocallySmoothKernel κ = (∀ nPrev, κ nPrev = Measure.dirac nPrev) := by
  rw [IsLocallySmoothKernel]
@[simp] theorem IsLocallySmoothKernel_iff (κ : NormalTransitionKernel) :
    IsLocallySmoothKernel κ ↔ ∀ nPrev, κ nPrev = Measure.dirac nPrev := by
  rw [IsLocallySmoothKernel_def]

/-- Visible particle flux with respect to a normal measure `μ` on `S²`. -/
def visibleFluxOfMeasure (μ : Measure (UnitSphere 3)) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ nL, visibleFluxSmooth v nL.1 ∂μ
theorem visibleFluxOfMeasure_def (μ : Measure (UnitSphere 3)) (v : EuclideanSpace ℝ (Fin 3)) :
    visibleFluxOfMeasure μ v = ∫ nL, visibleFluxSmooth v nL.1 ∂μ := by rw [visibleFluxOfMeasure]
theorem visibleFluxOfMeasure_nonneg (μ : Measure (UnitSphere 3))
    (v : EuclideanSpace ℝ (Fin 3)) : 0 ≤ visibleFluxOfMeasure μ v := by
  rw [visibleFluxOfMeasure_def]; exact integral_nonneg fun nL ↦ visibleFluxSmooth_nonneg v nL.1
@[simp] theorem visibleFluxOfMeasure_dirac (nG : UnitSphere 3) (v : EuclideanSpace ℝ (Fin 3)) :
    visibleFluxOfMeasure (Measure.dirac nG) v = visibleFluxSmooth v nG.1 := by
  rw [visibleFluxOfMeasure_def, integral_dirac]
theorem visibleFluxOfMeasure_isLocallySmooth {κ : NormalTransitionKernel}
    (hκ : IsLocallySmoothKernel κ) (nG : UnitSphere 3) (v : EuclideanSpace ℝ (Fin 3)) :
    visibleFluxOfMeasure (κ nG) v = visibleFluxSmooth v nG.1 := by
  rw [(IsLocallySmoothKernel_iff κ).mp hκ nG, visibleFluxOfMeasure_dirac]
theorem visibleFluxOfMeasure_density (pn : NormalDensity) (v : EuclideanSpace ℝ (Fin 3)) :
    visibleFluxOfMeasure ((sphereMeasure 3).withDensity (fun nL ↦ ENNReal.ofReal (pn nL))) v =
      visibleFlux pn v := by
  rw [visibleFluxOfMeasure_def, visibleFlux_def]
  let r : UnitSphere 3 → NNReal := fun nL ↦ Real.toNNReal (pn nL)
  have hr : AEMeasurable r (sphereMeasure 3) :=
    measurable_real_toNNReal.comp_aemeasurable pn.integrable.aestronglyMeasurable.aemeasurable
  have hcoe : (fun nL ↦ ENNReal.ofReal (pn nL)) = fun nL ↦ (r nL : ℝ≥0∞) := rfl
  rw [hcoe, integral_withDensity_eq_integral_smul₀ hr]; congr 1 with nL
  change (r nL : ℝ) * visibleFluxSmooth v nL.1 = visibleFluxSmooth v nL.1 * pn nL
  rw [Real.coe_toNNReal _ (pn.apply_nonneg nL), mul_comm]
theorem visibleFluxOfMeasure_multiscaleNormalMeasure (m : ℕ)
    (p : Fin (m + 1) → ConditionalNormalDensity) (nG : UnitSphere 3)
    (v : EuclideanSpace ℝ (Fin 3)) : visibleFluxOfMeasure (multiscaleNormalMeasure (m + 1) p nG)
      v = visibleFlux (multiscaleNormalPdf (m + 1) p nG) v := by
  rw [multiscaleNormalMeasure_succ]
  have h1 : (fun nL ↦ ENNReal.ofReal (multiscaleNormalPdf (m + 1) p nG nL)) =
      fun nL ↦ ENNReal.ofReal (multiscaleNormalDensity m p nG nL) := by
    ext nL; rw [multiscaleNormalDensity_apply]
  have h2 : (multiscaleNormalDensity m p nG : UnitSphere 3 → ℝ) =
      multiscaleNormalPdf (m + 1) p nG := by
    ext nL; exact multiscaleNormalDensity_apply m p nG nL
  rw [h1, visibleFluxOfMeasure_density (multiscaleNormalDensity m p nG) v, h2]

/-! ### 3. Multi-scale height representation (`def:surface_multiscale_height`) -/

instance : Zero HeightSurface where zero := ⟨0, contDiff_const⟩
instance : Add HeightSurface where add H₁ H₂ := ⟨H₁.ξ + H₂.ξ, H₁.contDiff_ξ.add H₂.contDiff_ξ⟩
instance : Neg HeightSurface where neg H := ⟨-H.ξ, H.contDiff_ξ.neg⟩
instance : Sub HeightSurface where sub H₁ H₂ := ⟨H₁.ξ - H₂.ξ, H₁.contDiff_ξ.sub H₂.contDiff_ξ⟩
instance : AddCommGroup HeightSurface where
  add_assoc a b c := by ext p; change a.ξ p + b.ξ p + c.ξ p = a.ξ p + (b.ξ p + c.ξ p); ring
  zero_add a := by ext p; change 0 + a.ξ p = a.ξ p; ring
  add_zero a := by ext p; change a.ξ p + 0 = a.ξ p; ring
  neg_add_cancel a := by ext p; change -a.ξ p + a.ξ p = 0; ring
  add_comm a b := by ext p; change a.ξ p + b.ξ p = b.ξ p + a.ξ p; ring
  sub_eq_add_neg a b := by ext p; change a.ξ p - b.ξ p = a.ξ p + -b.ξ p; ring
  nsmul := nsmulRec; zsmul := zsmulRec

namespace HeightSurface
@[simp] theorem zero_ξ (p : EuclideanSpace ℝ (Fin 2) × ℝ) : (0 : HeightSurface).ξ p = 0 := rfl
@[simp] theorem add_ξ (H₁ H₂ : HeightSurface) (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    (H₁ + H₂).ξ p = H₁.ξ p + H₂.ξ p := rfl
@[simp] theorem neg_ξ (H : HeightSurface) (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    (-H).ξ p = -H.ξ p := rfl
@[simp] theorem sub_ξ (H₁ H₂ : HeightSurface) (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    (H₁ - H₂).ξ p = H₁.ξ p - H₂.ξ p := rfl
theorem sum_ξ {ι : Type*} (s : Finset ι) (H : ι → HeightSurface)
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) : (∑ k ∈ s, H k).ξ p = ∑ k ∈ s, (H k).ξ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]
private theorem diff_slice (H : HeightSurface) (u v : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    Differentiable ℝ (fun s : ℝ ↦ H.ξ (u + s • v, t)) :=
  (H.contDiff_ξ.differentiable (by norm_num)).comp
    (((differentiable_const u).add (differentiable_id.smul_const v)).prodMk
      (differentiable_const t))
private theorem diff_x (H : HeightSurface) (y₁ t : ℝ) :
    Differentiable ℝ (fun x ↦ H.ξ (WithLp.toLp 2 ![x, y₁], t)) := by
  have h : (fun x ↦ H.ξ (WithLp.toLp 2 ![x, y₁], t)) = fun x ↦
      H.ξ (y₁ • EuclideanSpace.single 1 (1 : ℝ) + x • EuclideanSpace.single 0 1, t) := by
    ext x; congr 2; ext i; fin_cases i <;> simp
  rw [h]; exact H.diff_slice _ _ t
private theorem diff_y (H : HeightSurface) (x₀ t : ℝ) :
    Differentiable ℝ (fun y ↦ H.ξ (WithLp.toLp 2 ![x₀, y], t)) := by
  have h : (fun y ↦ H.ξ (WithLp.toLp 2 ![x₀, y], t)) = fun y ↦
      H.ξ (x₀ • EuclideanSpace.single 0 (1 : ℝ) + y • EuclideanSpace.single 1 1, t) := by
    ext y; congr 2; ext i; fin_cases i <;> simp
  rw [h]; exact H.diff_slice _ _ t

section
variable (xy : EuclideanSpace ℝ (Fin 2)) (t : ℝ)
/-- In-plane slope vector `(∂_x ξ, ∂_y ξ) ∈ ℝ²` of a `HeightSurface` at `(xy, t)`. -/
def slope (H : HeightSurface) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![deriv (fun x ↦ H.ξ (WithLp.toLp 2 ![x, xy 1], t)) (xy 0),
    deriv (fun y ↦ H.ξ (WithLp.toLp 2 ![xy 0, y], t)) (xy 1)]
theorem slope_def (H : HeightSurface) : H.slope xy t =
    WithLp.toLp 2 ![deriv (fun x ↦ H.ξ (WithLp.toLp 2 ![x, xy 1], t)) (xy 0),
      deriv (fun y ↦ H.ξ (WithLp.toLp 2 ![xy 0, y], t)) (xy 1)] := by rw [slope]
@[simp] theorem slope_zero_apply (H : HeightSurface) :
    H.slope xy t 0 = deriv (fun x ↦ H.ξ (WithLp.toLp 2 ![x, xy 1], t)) (xy 0) := by
  simp [slope_def]
@[simp] theorem slope_one_apply (H : HeightSurface) :
    H.slope xy t 1 = deriv (fun y ↦ H.ξ (WithLp.toLp 2 ![xy 0, y], t)) (xy 1) := by
  simp [slope_def]
theorem rawNormal_eq_vec3OfXY_neg_slope (H : HeightSurface) :
    H.rawNormal xy t = vec3OfXY (-H.slope xy t) 1 := by
  ext i; fin_cases i <;> simp [rawNormal_def, slope_def]
@[simp] theorem slope_zero : (0 : HeightSurface).slope xy t = 0 := by
  ext i; fin_cases i <;> simp
@[simp] theorem slope_add (H₁ H₂ : HeightSurface) :
    (H₁ + H₂).slope xy t = H₁.slope xy t + H₂.slope xy t := by
  ext i; fin_cases i <;> simp only [PiLp.add_apply]
  · exact deriv_add (H₁.diff_x (xy 1) t (xy 0)) (H₂.diff_x (xy 1) t (xy 0))
  · exact deriv_add (H₁.diff_y (xy 0) t (xy 1)) (H₂.diff_y (xy 0) t (xy 1))
@[simp] theorem slope_neg (H : HeightSurface) : (-H).slope xy t = -H.slope xy t := by
  ext i; fin_cases i <;> simp
@[simp] theorem slope_sub (H₁ H₂ : HeightSurface) :
    (H₁ - H₂).slope xy t = H₁.slope xy t - H₂.slope xy t := by
  rw [sub_eq_add_neg, slope_add, slope_neg, sub_eq_add_neg]
theorem slope_sum {ι : Type*} (s : Finset ι) (H : ι → HeightSurface) :
    (∑ k ∈ s, H k).slope xy t = ∑ k ∈ s, (H k).slope xy t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]
theorem rawNormal_add (H₁ H₂ : HeightSurface) :
    (H₁ + H₂).rawNormal xy t = H₁.rawNormal xy t + H₂.rawNormal xy t - stdE2 := by
  ext i; fin_cases i <;> simp [rawNormal_eq_vec3OfXY_neg_slope] <;> ring
theorem localNormal_add (H₁ H₂ : HeightSurface) :
    (H₁ + H₂).toLevelSetSurface.localNormal (vec3OfXY xy ((H₁ + H₂).ξ (xy, t))) t =
      ‖H₁.rawNormal xy t + H₂.rawNormal xy t - stdE2‖⁻¹ •
        (H₁.rawNormal xy t + H₂.rawNormal xy t - stdE2) := by
  rw [localNormal_heightSurface_eq, rawNormal_add]
end

/-- Local unit normal of `H` at `(xy, t)` rotated from local frame `F_{nG}` back to the global
frame (`def:surface_height`, `def:surface_multiscale_height`). -/
def localNormalInFrame (nG : UnitSphere 3) (H : HeightSurface)
    (xy : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : UnitSphere 3 :=
  ⟨(localFrameIsoOfNormal nG).symm
      ((H.toLevelSetSurface).localNormal (vec3OfXY xy (H.ξ (xy, t))) t),
    mem_sphere_zero_iff_norm.mpr (by
      rw [(localFrameIsoOfNormal nG).symm.norm_map]
      refine (H.toLevelSetSurface).norm_localNormal_eq_one ?_
      simp [LevelSetSurface.mem_spacetime_iff])⟩

theorem localNormalInFrame_def (nG : UnitSphere 3) (H : HeightSurface)
    (xy : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (H.localNormalInFrame nG xy t).1 =
      (localFrameIsoOfNormal nG).symm
        ((H.toLevelSetSurface).localNormal (vec3OfXY xy (H.ξ (xy, t))) t) := by
  rw [localNormalInFrame]

theorem localNormalInFrame_inner_pos (nG : UnitSphere 3) (H : HeightSurface)
    (xy : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    0 < ⟪(H.localNormalInFrame nG xy t).1, nG.1⟫_ℝ := by
  rw [localNormalInFrame_def]
  have hnG : nG.1 = (localFrameIsoOfNormal nG).symm stdE2 := by
    rw [← localFrameIsoOfNormal_apply_self nG, LinearIsometryEquiv.symm_apply_apply]
  rw [hnG, LinearIsometryEquiv.inner_map_map, localNormal_heightSurface_eq, inner_smul_left,
    real_inner_comm, stdE2_def, EuclideanSpace.inner_single_left]
  simp only [HeightSurface.rawNormal_two, conj_trivial, mul_one]
  have hne : H.rawNormal xy t ≠ 0 := fun h ↦ by
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
    simp at h2
  exact inv_pos.mpr (norm_pos_iff.mpr hne)

theorem localNormalInFrame_stdE2 {nG : UnitSphere 3} (hnG : nG.1 = stdE2) (H : HeightSurface)
    (xy : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (H.localNormalInFrame nG xy t).1 =
      (H.toLevelSetSurface).localNormal (vec3OfXY xy (H.ξ (xy, t))) t := by
  rw [localNormalInFrame_def]
  apply (localFrameIsoOfNormal nG).symm_apply_eq.mpr
  have hx : localFrameX nG.1 = stdE0 := by simp [hnG, localFrameX_def]
  have hy : localFrameY nG.1 = stdE1 := by
    rw [localFrameY_def, hx, hnG]; ext i; fin_cases i <;> simp [cross_apply]
  ext i; fin_cases i
  · simp [hx, stdE0_def, EuclideanSpace.inner_single_left]
  · simp [hy, stdE1_def, EuclideanSpace.inner_single_left]
  · simp [hnG, stdE2_def, EuclideanSpace.inner_single_left]
end HeightSurface

/-- Multi-scale surface admitting a height representation (`def:surface_multiscale_height`). -/
@[ext] structure MultiscaleHeightSurface (m : ℕ) where
  /-- Component height surfaces `Ψ₁, ..., Ψₘ`. -/ components : Fin m → HeightSurface
  /-- Global normal `n_G = n^{(0)} ∈ S²`. -/ nG : UnitSphere 3
  /-- Scale conditional PDFs `p_{n_k}(n^{(k)} | n^{(k-1)})`. -/
  condPdfs : Fin m → ConditionalNormalDensity
  /-- Open upper-hemisphere support `n^{(k)} · n_G > 0` for height-surface normal PDFs. -/
  upperHemisphere : ∀ (k : Fin m) (nCurr nPrev : UnitSphere 3),
    ⟪nCurr.1, nG.1⟫_ℝ ≤ 0 → condPdfs k nCurr nPrev = 0
  /-- Each scale height profile realizes a non-flat normal in the positive support of
  `condPdfs k`. -/
  componentRealized : ∀ k : Fin m, ∃ (xy : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
    (components k).slope xy t ≠ 0 ∧
    0 < condPdfs k ((components k).localNormalInFrame nG xy t) nG

namespace MultiscaleHeightSurface
variable {m : ℕ} (H : MultiscaleHeightSurface m)
/-- Total height surface `∑ k, Ψ_k` of a `MultiscaleHeightSurface`. -/
def totalHeight : HeightSurface := ∑ k : Fin m, H.components k
theorem totalHeight_def : H.totalHeight = ∑ k : Fin m, H.components k := by rw [totalHeight]
@[simp] theorem totalHeight_ξ (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    H.totalHeight.ξ p = ∑ k : Fin m, (H.components k).ξ p := by
  rw [totalHeight_def, HeightSurface.sum_ξ]
theorem slope_totalHeight (xy : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    H.totalHeight.slope xy t = ∑ k : Fin m, (H.components k).slope xy t := by
  rw [totalHeight_def, HeightSurface.slope_sum]
/-- View a `MultiscaleHeightSurface m` as a `MultiscaleSurface m`. -/
def toMultiscaleSurface : MultiscaleSurface m where
  components k := ⟨(H.components k).toLevelSetSurface,
    multiscaleNormalDensity k.1 (fun j ↦ H.condPdfs ⟨j.1, by omega⟩) H.nG⟩
  nG := H.nG; condPdfs := H.condPdfs
theorem toMultiscaleSurface_def : H.toMultiscaleSurface.components = fun k ↦
    ⟨(H.components k).toLevelSetSurface,
      multiscaleNormalDensity k.1 (fun j ↦ H.condPdfs ⟨j.1, by omega⟩) H.nG⟩ := by
  rw [toMultiscaleSurface]
@[simp] theorem toMultiscaleSurface_nG : H.toMultiscaleSurface.nG = H.nG := by
  rw [toMultiscaleSurface]
@[simp] theorem toMultiscaleSurface_condPdfs : H.toMultiscaleSurface.condPdfs = H.condPdfs := by
  rw [toMultiscaleSurface]
end MultiscaleHeightSurface

/-! ### 4. Multi-scale shadowing, masking, and hazard (`def:shadowing_multi_scale`) -/

/-- Scale-wise shadowing systems and velocity-dependent conditional normal PDFs
(`def:shadowing_multi_scale`). -/
@[ext] structure MultiscaleShadowingData (m : ℕ) where
  /-- Single-scale shadowing systems `S₁, ..., Sₘ`. -/ systems : Fin m → ShadowingSystem
  /-- Conditional normal PDFs `p_{n_k}(n^{(k)} | n^{(k-1)}, v^{(k-1)})`. -/
  condPdfs : Fin m → VelConditionalNormalDensity
  /-- Global normal `n_G = n^{(0)} ∈ S²`. -/ nG : UnitSphere 3

/-- Phase-space state in frame `F_k`: identity at `k = 0`, rotated via `localFrameIsoOfNormal`
for `k > 0`. -/
def framePhaseState {m : ℕ} (n : Fin m → UnitSphere 3) (φ : PhaseState) (k : Fin m) :
    PhaseState := if k.1 = 0 then φ else transformPhaseState (localFrameIsoOfNormal (n k)) φ
theorem framePhaseState_def {m : ℕ} (n : Fin m → UnitSphere 3) (φ : PhaseState) (k : Fin m) :
    framePhaseState n φ k =
      if k.1 = 0 then φ else transformPhaseState (localFrameIsoOfNormal (n k)) φ := by
  rw [framePhaseState]
@[simp] theorem framePhaseState_zero_idx {m : ℕ} (n : Fin m → UnitSphere 3) (φ : PhaseState)
    {k : Fin m} (hk : k.1 = 0) : framePhaseState n φ k = φ := by
  rw [framePhaseState_def, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
theorem framePhaseState_of_pos {m : ℕ} (n : Fin m → UnitSphere 3) (φ : PhaseState)
    {k : Fin m} (hk : 0 < k.1) :
    framePhaseState n φ k = transformPhaseState (localFrameIsoOfNormal (n k)) φ := by
  rw [framePhaseState_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.ne_of_gt hk))]

private theorem prod_nonneg_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hrest : ∏ i ∈ s, f i ≤ 1 := ih
      (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    have hnn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    exact (mul_le_of_le_one_left hnn (h1 a (Finset.mem_insert_self a s))).trans hrest

private theorem measure_pi_fin_one_dirac {α : Type*} [MeasurableSpace α] (x : Fin 1 → α) :
    Measure.pi (fun i : Fin 1 ↦ Measure.dirac (x i)) = Measure.dirac x := by
  refine Measure.pi_eq fun s hs ↦ ?_
  have hmem : x ∈ Set.pi Set.univ s ↔ x 0 ∈ s 0 := by simp [Fin.forall_fin_one]
  rw [Measure.dirac_apply' x (MeasurableSet.univ_pi hs), Fin.prod_univ_one]
  by_cases hx : x 0 ∈ s 0 <;> simp [hmem, hx, hs 0]

section
variable {m : ℕ} (data : MultiscaleShadowingData m)

/-- Multi-scale one-point masking function `M^{(m)}` (`def:shadowing_multi_scale`). -/
def multiscaleMasking (φi : PhaseState) (n : Fin m → UnitSphere 3) : ℝ :=
  ∏ k : Fin m, (data.systems k).masking (framePhaseState n φi k)
theorem multiscaleMasking_def (φi : PhaseState) (n : Fin m → UnitSphere 3) :
    multiscaleMasking data φi n =
      ∏ k : Fin m, (data.systems k).masking (framePhaseState n φi k) := by rw [multiscaleMasking]
theorem multiscaleMasking_nonneg (φi : PhaseState) (n : Fin m → UnitSphere 3) :
    0 ≤ multiscaleMasking data φi n := by
  rw [multiscaleMasking_def]; exact Finset.prod_nonneg fun k _ ↦ (data.systems k).masking_nonneg _
theorem multiscaleMasking_le_one (φi : PhaseState) (n : Fin m → UnitSphere 3) :
    multiscaleMasking data φi n ≤ 1 := by
  rw [multiscaleMasking_def]
  exact prod_nonneg_le_one Finset.univ _ (fun k _ ↦ (data.systems k).masking_nonneg _)
    (fun k _ ↦ (data.systems k).masking_le_one _)

/-- Multi-scale one-point shadowing function `S^{(m)}` (`def:shadowing_multi_scale`). -/
def multiscaleOnePointShadowing (φr : PhaseState) (n : Fin m → UnitSphere 3) : ℝ :=
  ∏ k : Fin m, (data.systems k).onePoint (framePhaseState n φr k)
theorem multiscaleOnePointShadowing_def (φr : PhaseState) (n : Fin m → UnitSphere 3) :
    multiscaleOnePointShadowing data φr n =
      ∏ k : Fin m, (data.systems k).onePoint (framePhaseState n φr k) := by
  rw [multiscaleOnePointShadowing]
theorem multiscaleOnePointShadowing_nonneg (φr : PhaseState) (n : Fin m → UnitSphere 3) :
    0 ≤ multiscaleOnePointShadowing data φr n := by
  rw [multiscaleOnePointShadowing_def]
  exact Finset.prod_nonneg fun k _ ↦ (data.systems k).onePoint_nonneg _
theorem multiscaleOnePointShadowing_le_one (φr : PhaseState) (n : Fin m → UnitSphere 3) :
    multiscaleOnePointShadowing data φr n ≤ 1 := by
  rw [multiscaleOnePointShadowing_def]
  exact prod_nonneg_le_one Finset.univ _ (fun k _ ↦ (data.systems k).onePoint_nonneg _)
    (fun k _ ↦ (data.systems k).onePoint_le_one _)

/-- Normal-averaged multi-scale masking `⟨M^{(m)}(φ_i)⟩` (`def:shadowing_multi_scale`),
integrating `n^{(1)}, ..., n^{(m-1)}` over `S²` with `n^{(0)} = n_G` fixed. -/
def normalAvgMultiscaleMasking (φi : PhaseState) : ℝ :=
  ∫ n : Fin m → UnitSphere 3, multiscaleMasking data φi n * (∏ k : Fin m, if 0 < k.1 then
    let kPrev : Fin m := ⟨k.1 - 1, by omega⟩
    data.condPdfs kPrev (n k) (n kPrev) (framePhaseState n φi kPrev).2.1 else 1)
    ∂(Measure.pi fun k : Fin m ↦ if k.1 = 0 then Measure.dirac data.nG else sphereMeasure 3)
theorem normalAvgMultiscaleMasking_def (φi : PhaseState) : normalAvgMultiscaleMasking data φi =
    ∫ n : Fin m → UnitSphere 3, multiscaleMasking data φi n * (∏ k : Fin m, if 0 < k.1 then
      let kPrev : Fin m := ⟨k.1 - 1, by omega⟩
      data.condPdfs kPrev (n k) (n kPrev) (framePhaseState n φi kPrev).2.1 else 1) ∂(Measure.pi
        fun k : Fin m ↦ if k.1 = 0 then Measure.dirac data.nG else sphereMeasure 3) := by
  rw [normalAvgMultiscaleMasking]
theorem normalAvgMultiscaleMasking_nonneg (φi : PhaseState) :
    0 ≤ normalAvgMultiscaleMasking data φi := by
  rw [normalAvgMultiscaleMasking_def]
  refine integral_nonneg fun n ↦ mul_nonneg (multiscaleMasking_nonneg data φi n)
    (Finset.prod_nonneg fun k _ ↦ ?_)
  split_ifs <;> [exact (data.condPdfs _).nonneg _ _ _; exact zero_le_one]

/-- Scalar integrand weight of the `j`-th summand in `eq:shadowing_multiscale`. -/
def multiscaleShadowingTermWeight (φi φr : PhaseState) (nPrev : Fin m → UnitSphere 3) (j : Fin m)
    (nCurr : Fin m → UnitSphere 3) : ℝ :=
  (∏ ℓ : Fin m, if j < ℓ then (data.systems ℓ).onePoint (framePhaseState nPrev φr ℓ) else 1) *
  (data.systems j).twoPoint (framePhaseState nPrev φi j) (framePhaseState nPrev φr j) *
  (∏ ℓ : Fin m, if j < ℓ then let ℓPrev : Fin m := ⟨ℓ.1 - 1, by omega⟩
    (data.systems ℓ).masking (framePhaseState nCurr φi ℓ) *
      data.condPdfs ℓPrev (nCurr ℓ) (nCurr ℓPrev) (framePhaseState nCurr φi ℓPrev).2.1 else 1)
theorem multiscaleShadowingTermWeight_def (φi φr : PhaseState) (nPrev : Fin m → UnitSphere 3)
    (j : Fin m) (nCurr : Fin m → UnitSphere 3) :
    multiscaleShadowingTermWeight data φi φr nPrev j nCurr =
      (∏ ℓ : Fin m, if j < ℓ then (data.systems ℓ).onePoint (framePhaseState nPrev φr ℓ) else 1) *
      (data.systems j).twoPoint (framePhaseState nPrev φi j) (framePhaseState nPrev φr j) *
      (∏ ℓ : Fin m, if j < ℓ then let ℓPrev : Fin m := ⟨ℓ.1 - 1, by omega⟩
        (data.systems ℓ).masking (framePhaseState nCurr φi ℓ) *
          data.condPdfs ℓPrev (nCurr ℓ) (nCurr ℓPrev) (framePhaseState nCurr φi ℓPrev).2.1
      else 1) := by rw [multiscaleShadowingTermWeight]
theorem multiscaleShadowingTermWeight_nonneg (φi φr : PhaseState) (nPrev : Fin m → UnitSphere 3)
    (j : Fin m) (nCurr : Fin m → UnitSphere 3) :
    0 ≤ multiscaleShadowingTermWeight data φi φr nPrev j nCurr := by
  rw [multiscaleShadowingTermWeight_def]
  refine mul_nonneg (mul_nonneg (Finset.prod_nonneg fun ℓ _ ↦ ?_)
    ((data.systems j).twoPoint_nonneg _ _)) (Finset.prod_nonneg fun ℓ _ ↦ ?_)
  · split_ifs <;> [exact (data.systems ℓ).onePoint_nonneg _; exact zero_le_one]
  · split_ifs
    · exact mul_nonneg ((data.systems ℓ).masking_nonneg _) ((data.condPdfs _).nonneg _ _ _)
    · exact zero_le_one

/-- `j`-th measure summand of `eq:shadowing_multiscale`: Dirac at `nPrev α` on `α ≤ j`,
and `sphereMeasure 3` weighted by `M_ℓ * p_{n_k}^{(ℓ-1)}` on scales `j < α`. -/
def multiscaleShadowingTerm (φi φr : PhaseState) (nPrev : Fin m → UnitSphere 3) (j : Fin m) :
    Measure (Fin m → UnitSphere 3) :=
  (Measure.pi fun α : Fin m ↦
    if α ≤ j then Measure.dirac (nPrev α) else sphereMeasure 3).withDensity
    (fun nCurr ↦ ENNReal.ofReal (multiscaleShadowingTermWeight data φi φr nPrev j nCurr))
theorem multiscaleShadowingTerm_def (φi φr : PhaseState) (nPrev : Fin m → UnitSphere 3)
    (j : Fin m) : multiscaleShadowingTerm data φi φr nPrev j =
      (Measure.pi fun α : Fin m ↦
        if α ≤ j then Measure.dirac (nPrev α) else sphereMeasure 3).withDensity (fun nCurr ↦
          ENNReal.ofReal (multiscaleShadowingTermWeight data φi φr nPrev j nCurr)) := by
  rw [multiscaleShadowingTerm]

/-- Multi-scale two-point shadowing measure `S^{(m)}` on `Fin m → S²`
(`eq:shadowing_multiscale`). -/
def multiscaleTwoPointShadowingMeasure (φi φr : PhaseState) (nPrev : Fin m → UnitSphere 3) :
    Measure (Fin m → UnitSphere 3) := ∑ j : Fin m, multiscaleShadowingTerm data φi φr nPrev j
theorem multiscaleTwoPointShadowingMeasure_def (φi φr : PhaseState)
    (nPrev : Fin m → UnitSphere 3) : multiscaleTwoPointShadowingMeasure data φi φr nPrev =
      ∑ j : Fin m, multiscaleShadowingTerm data φi φr nPrev j := by
  rw [multiscaleTwoPointShadowingMeasure]

/-- Multi-scale hazard rate `f_φ^{(m)}` (`def:shadowing_multi_scale`), differentiating
`log` of the normal-integrated multi-scale two-point shadowing mass in incident time `t`. -/
def multiscaleHazard (φi φr : PhaseState) (nPrev : Fin m → UnitSphere 3) : ℝ :=
  deriv (fun t ↦ Real.log
    ((multiscaleTwoPointShadowingMeasure data (φi.1, φi.2.1, t) φr nPrev).real Set.univ)) φi.2.2
theorem multiscaleHazard_def (φi φr : PhaseState) (nPrev : Fin m → UnitSphere 3) :
    multiscaleHazard data φi φr nPrev = deriv (fun t ↦ Real.log
      ((multiscaleTwoPointShadowingMeasure data (φi.1, φi.2.1, t) φr nPrev).real Set.univ))
      φi.2.2 := by rw [multiscaleHazard]
end

@[simp] theorem multiscaleMasking_zero (data : MultiscaleShadowingData 0) (φi : PhaseState)
    (n : Fin 0 → UnitSphere 3) : multiscaleMasking data φi n = 1 := by
  rw [multiscaleMasking_def]; simp
@[simp] theorem multiscaleMasking_one (data : MultiscaleShadowingData 1) (φi : PhaseState)
    (n : Fin 1 → UnitSphere 3) : multiscaleMasking data φi n = (data.systems 0).masking φi := by
  rw [multiscaleMasking_def, Fin.prod_univ_one, framePhaseState_zero_idx n φi (Fin.val_eq_zero 0)]
@[simp] theorem multiscaleOnePointShadowing_zero (data : MultiscaleShadowingData 0)
    (φr : PhaseState) (n : Fin 0 → UnitSphere 3) :
    multiscaleOnePointShadowing data φr n = 1 := by rw [multiscaleOnePointShadowing_def]; simp
@[simp] theorem multiscaleOnePointShadowing_one (data : MultiscaleShadowingData 1)
    (φr : PhaseState) (n : Fin 1 → UnitSphere 3) :
    multiscaleOnePointShadowing data φr n = (data.systems 0).onePoint φr := by
  rw [multiscaleOnePointShadowing_def, Fin.prod_univ_one,
    framePhaseState_zero_idx n φr (Fin.val_eq_zero 0)]
@[simp] theorem normalAvgMultiscaleMasking_one (data : MultiscaleShadowingData 1)
    (φi : PhaseState) : normalAvgMultiscaleMasking data φi = (data.systems 0).masking φi := by
  rw [normalAvgMultiscaleMasking_def]
  have hfun : (fun k : Fin 1 ↦ if k.1 = 0 then Measure.dirac data.nG else sphereMeasure 3) =
      fun k : Fin 1 ↦ Measure.dirac ((fun _ : Fin 1 ↦ data.nG) k) := by ext k; fin_cases k; simp
  rw [hfun, measure_pi_fin_one_dirac, integral_dirac]; simp
@[simp] theorem multiscaleTwoPointShadowingMeasure_zero (data : MultiscaleShadowingData 0)
    (φi φr : PhaseState) (nPrev : Fin 0 → UnitSphere 3) :
    multiscaleTwoPointShadowingMeasure data φi φr nPrev = 0 := by
  rw [multiscaleTwoPointShadowingMeasure_def]; simp
theorem multiscaleTwoPointShadowingMeasure_one (data : MultiscaleShadowingData 1)
    (φi φr : PhaseState) (nPrev : Fin 1 → UnitSphere 3) :
    multiscaleTwoPointShadowingMeasure data φi φr nPrev =
      ENNReal.ofReal ((data.systems 0).twoPoint φi φr) • Measure.dirac nPrev := by
  rw [multiscaleTwoPointShadowingMeasure_def, Fin.sum_univ_one, multiscaleShadowingTerm_def]
  have hfun : (fun α : Fin 1 ↦ if α ≤ 0 then Measure.dirac (nPrev α) else sphereMeasure 3) =
      fun α : Fin 1 ↦ Measure.dirac (nPrev α) := by ext α; fin_cases α; simp
  have hw : (fun nCurr : Fin 1 → UnitSphere 3 ↦
      ENNReal.ofReal (multiscaleShadowingTermWeight data φi φr nPrev 0 nCurr)) =
      fun _ ↦ ENNReal.ofReal ((data.systems 0).twoPoint φi φr) := by
    ext nCurr; rw [multiscaleShadowingTermWeight_def]; simp
  rw [hfun, measure_pi_fin_one_dirac, hw, withDensity_const]
theorem multiscaleHazard_one (data : MultiscaleShadowingData 1) (φi φr : PhaseState)
    (nPrev : Fin 1 → UnitSphere 3) : multiscaleHazard data φi φr nPrev =
      deriv (fun t ↦ Real.log ((data.systems 0).twoPoint (φi.1, φi.2.1, t) φr)) φi.2.2 := by
  rw [multiscaleHazard_def]; congr 1 with t; rw [multiscaleTwoPointShadowingMeasure_one]
  simp only [Measure.real, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one,
    ENNReal.toReal_ofReal ((data.systems 0).twoPoint_nonneg _ _)]

/-! ### 5. Multi-scale visible particle flux (`def:visible_flux_multiscale`) -/

/-- Recursive multi-scale visible flux `Q^{(m)}(v | n₀)` (`def:visible_flux_multiscale`). -/
def visibleFluxMultiscale :
    ∀ (m : ℕ), (Fin m → ConditionalNormalDensity) → EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ
  | 0, _, v, n₀ => visibleFluxSmooth v n₀.1
  | m + 1, p, v, n₀ =>
    ∫ n₁, visibleFluxMultiscale m (fun k ↦ p k.succ) v n₁ * p 0 n₁ n₀ ∂(sphereMeasure 3)
theorem visibleFluxMultiscale_def (m : ℕ) (p : Fin m → ConditionalNormalDensity)
    (v : EuclideanSpace ℝ (Fin 3)) (n₀ : UnitSphere 3) : visibleFluxMultiscale m p v n₀ =
      match m, p with
      | 0, _ => visibleFluxSmooth v n₀.1
      | m + 1, p =>
        ∫ n₁, visibleFluxMultiscale m (fun k ↦ p k.succ) v n₁ * p 0 n₁ n₀ ∂(sphereMeasure 3) := by
  match m with | 0 => rfl | _ + 1 => rfl
@[simp] theorem visibleFluxMultiscale_zero (p : Fin 0 → ConditionalNormalDensity)
    (v : EuclideanSpace ℝ (Fin 3)) (n₀ : UnitSphere 3) :
    visibleFluxMultiscale 0 p v n₀ = visibleFluxSmooth v n₀.1 := by rw [visibleFluxMultiscale_def]
theorem visibleFluxMultiscale_succ (m : ℕ) (p : Fin (m + 1) → ConditionalNormalDensity)
    (v : EuclideanSpace ℝ (Fin 3)) (n₀ : UnitSphere 3) : visibleFluxMultiscale (m + 1) p v n₀ =
      ∫ n₁, visibleFluxMultiscale m (fun k ↦ p k.succ) v n₁ * p 0 n₁ n₀ ∂(sphereMeasure 3) := by
  rw [visibleFluxMultiscale_def]
@[simp] theorem visibleFluxMultiscale_one (p : Fin 1 → ConditionalNormalDensity)
    (v : EuclideanSpace ℝ (Fin 3)) (n₀ : UnitSphere 3) :
    visibleFluxMultiscale 1 p v n₀ = visibleFlux (fun n₁ ↦ p 0 n₁ n₀) v := by
  rw [visibleFluxMultiscale_def, visibleFlux_def]; simp_rw [visibleFluxMultiscale_def]
theorem visibleFluxMultiscale_nonneg : ∀ (m : ℕ) (p : Fin m → ConditionalNormalDensity)
    (v : EuclideanSpace ℝ (Fin 3)) (n₀ : UnitSphere 3), 0 ≤ visibleFluxMultiscale m p v n₀
  | 0, _, v, n₀ => by rw [visibleFluxMultiscale_zero]; exact visibleFluxSmooth_nonneg v n₀.1
  | m + 1, p, v, n₀ => by
    rw [visibleFluxMultiscale_succ]; exact integral_nonneg fun n₁ ↦
      mul_nonneg (visibleFluxMultiscale_nonneg m _ v n₁) ((p 0).nonneg n₁ n₀)

private theorem visibleFluxSmooth_le_norm (v : EuclideanSpace ℝ (Fin 3)) (n : UnitSphere 3) :
    visibleFluxSmooth v n.1 ≤ ‖v‖ := by
  rw [visibleFluxSmooth_def]; split_ifs
  · calc |⟪v, n.1⟫_ℝ| ≤ ‖v‖ * ‖n.1‖ := abs_real_inner_le_norm v n.1
      _ = ‖v‖ := by rw [mem_sphere_zero_iff_norm.mp n.2, mul_one]
  · exact norm_nonneg v
private theorem continuous_visibleFluxSmooth (v : EuclideanSpace ℝ (Fin 3)) :
    Continuous (fun n : UnitSphere 3 ↦ visibleFluxSmooth v n.1) := by
  have heq : (fun n : UnitSphere 3 ↦ visibleFluxSmooth v n.1) =
      fun n ↦ max (-⟪v, n.1⟫_ℝ) 0 := by ext n; exact visibleFluxSmooth_eq_max v n.1
  rw [heq]; exact ((continuous_const.inner continuous_subtype_val).neg).max continuous_const

theorem visibleFluxMultiscale_measurable : ∀ (m : ℕ) (p : Fin m → ConditionalNormalDensity)
    (v : EuclideanSpace ℝ (Fin 3)), Measurable (visibleFluxMultiscale m p v)
  | 0, p, v => by
    have heq : visibleFluxMultiscale 0 p v = fun n₀ ↦ visibleFluxSmooth v n₀.1 := by
      ext n₀; exact visibleFluxMultiscale_zero p v n₀
    rw [heq]; exact (continuous_visibleFluxSmooth v).measurable
  | m + 1, p, v => by
    have heq : visibleFluxMultiscale (m + 1) p v = fun n₀ ↦
        ∫ n₁, visibleFluxMultiscale m (fun k ↦ p k.succ) v n₁ * p 0 n₁ n₀ ∂(sphereMeasure 3) := by
      ext n₀; exact visibleFluxMultiscale_succ m p v n₀
    rw [heq]
    exact (((visibleFluxMultiscale_measurable m _ v).comp measurable_snd).mul
      ((p 0).measurable_toFun.comp
        measurable_swap)).stronglyMeasurable.integral_prod_right.measurable

theorem visibleFluxMultiscale_le_norm : ∀ (m : ℕ) (p : Fin m → ConditionalNormalDensity)
    (v : EuclideanSpace ℝ (Fin 3)) (n₀ : UnitSphere 3), visibleFluxMultiscale m p v n₀ ≤ ‖v‖
  | 0, _, v, n₀ => by rw [visibleFluxMultiscale_zero]; exact visibleFluxSmooth_le_norm v n₀
  | m + 1, p, v, n₀ => by
    rw [visibleFluxMultiscale_succ]
    have hint : Integrable (fun n₁ ↦ visibleFluxMultiscale m (fun k ↦ p k.succ) v n₁ * p 0 n₁ n₀)
        (sphereMeasure 3) :=
      ((p 0).integrable n₀).bdd_mul (visibleFluxMultiscale_measurable m _ v).aestronglyMeasurable
        (Filter.Eventually.of_forall fun n₁ ↦ by
          rw [Real.norm_of_nonneg (visibleFluxMultiscale_nonneg m _ v n₁)]
          exact visibleFluxMultiscale_le_norm m _ v n₁)
    calc ∫ n₁, visibleFluxMultiscale m (fun k ↦ p k.succ) v n₁ * p 0 n₁ n₀ ∂(sphereMeasure 3)
        ≤ ∫ n₁, ‖v‖ * p 0 n₁ n₀ ∂(sphereMeasure 3) := integral_mono hint
          (((p 0).integrable n₀).const_mul ‖v‖) fun n₁ ↦ mul_le_mul_of_nonneg_right
            (visibleFluxMultiscale_le_norm m _ v n₁) ((p 0).nonneg n₁ n₀)
      _ = ‖v‖ := by rw [integral_const_mul, (p 0).integral_eq_one n₀, mul_one]

theorem visibleFluxMultiscale_dirac_step (m : ℕ) (p : Fin m → ConditionalNormalDensity)
    {κ : NormalTransitionKernel} (hκ : IsLocallySmoothKernel κ)
    (v : EuclideanSpace ℝ (Fin 3)) (n₀ : UnitSphere 3) :
    ∫ n₁, visibleFluxMultiscale m p v n₁ ∂(κ n₀) = visibleFluxMultiscale m p v n₀ := by
  rw [(IsLocallySmoothKernel_iff κ).mp hκ n₀, integral_dirac]

theorem visibleFluxMultiscale_eq_visibleFlux :
    ∀ (m : ℕ) (p : Fin (m + 1) → ConditionalNormalDensity)
      (v : EuclideanSpace ℝ (Fin 3)) (n₀ : UnitSphere 3),
      visibleFluxMultiscale (m + 1) p v n₀ = visibleFlux (multiscaleNormalPdf (m + 1) p n₀) v
  | 0, p, v, n₀ => visibleFluxMultiscale_one p v n₀
  | m + 1, p, v, n₀ => by
    rw [visibleFluxMultiscale_succ, visibleFlux_def]
    have hih : ∀ n₁, visibleFluxMultiscale (m + 1) (fun k ↦ p k.succ) v n₁ =
        ∫ n, visibleFluxSmooth v n.1 * multiscaleNormalPdf (m + 1) (fun k ↦ p k.succ) n₁ n
          ∂(sphereMeasure 3) := fun n₁ ↦ by
      rw [visibleFluxMultiscale_eq_visibleFlux m (fun k ↦ p k.succ) v n₁, visibleFlux_def]
    simp_rw [hih]
    exact (integral_mul_multiscaleNormalPdf_cons m p n₀ (fun n ↦ visibleFluxSmooth v n.1)
      (continuous_visibleFluxSmooth v).measurable (fun n ↦ visibleFluxSmooth_nonneg v n.1)
      (visibleFluxSmooth_le_norm v)).symm

theorem visibleFluxMultiscale_eq_visibleFluxOfMeasure :
    ∀ (m : ℕ) (p : Fin m → ConditionalNormalDensity)
      (v : EuclideanSpace ℝ (Fin 3)) (n₀ : UnitSphere 3),
      visibleFluxMultiscale m p v n₀ = visibleFluxOfMeasure (multiscaleNormalMeasure m p n₀) v
  | 0, p, v, n₀ => by
    rw [visibleFluxMultiscale_zero, multiscaleNormalMeasure_zero, visibleFluxOfMeasure_dirac]
  | m + 1, p, v, n₀ => by
    rw [visibleFluxMultiscale_eq_visibleFlux, visibleFluxOfMeasure_multiscaleNormalMeasure]

end
end Papers.arxiv_2605_31109
end
