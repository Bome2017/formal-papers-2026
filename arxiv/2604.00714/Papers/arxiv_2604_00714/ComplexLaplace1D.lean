module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, Marc Jornet,
   "Characterizations of fractional operators via integral transforms", arXiv:2604.00714,
   https://arxiv.org/abs/2604.00714. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.AEEqFun
public import Papers.arxiv_2604_00714.LaplaceCharacterization1D

import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Group.Measure

/-!
# Complex-Valued 1D Half-Line Laplace Characterizations (Remark 3.3, Section 4)

Formalization of Remark 3.3 (`[Complex-valued functions]`, `formato_plano_sin_color.tex` lines
282–284) applied to Section 4 (Theorems 4.1 and 4.2, lines 298–331) of *Characterizations of
fractional operators via integral transforms* (`arXiv:2604.00714v2`) by Daniel Cao Labora and Marc
Jornet, proved under standard Lean axioms.

Every $\mathbb{C}$-linear operator family on $\mathcal{L}((0, \infty), \mathbb{C})$ preserving
real-valued functions reduces to its real restriction on `LaplaceSpace1D`, yielding the complex
extensions `halfLine_convolution_rl_characterization_complex` (Theorem 4.1) and
`halfLine_general_rl_characterization_complex` (Theorem 4.2).
-/

namespace Papers.arxiv_2604_00714

open MeasureTheory Set Filter Topology

public section

open scoped ENNReal Topology

/-! ### 1. Complex 1D Laplace Space `LaplaceSpace1DComplex` -/

/-- Complex Laplace transformability on $(0, \infty)$: $s \mapsto \mathrm{e}^{-s x} f(s)$ is
Bochner integrable on $(0, \infty)$ for all $x > 0$. -/
def IsLaplaceTransformable1DComplex (f : ℝ → ℂ) : Prop :=
  ∀ x > 0, IntegrableOn (fun s ↦ Real.exp (-s * x) • f s) (Ioi 0) volume

/-- Definitional equivalence for `IsLaplaceTransformable1DComplex`. -/
@[simp, grind =] theorem isLaplaceTransformable1DComplex_iff {f : ℝ → ℂ} :
    IsLaplaceTransformable1DComplex f ↔
      ∀ x > 0, IntegrableOn (fun s ↦ Real.exp (-s * x) • f s) (Ioi 0) volume := by rfl

/-- Real-part transformability from `IsLaplaceTransformable1DComplex`. -/
theorem IsLaplaceTransformable1DComplex.re {f : ℝ → ℂ} (hf : IsLaplaceTransformable1DComplex f) :
    IsLaplaceTransformable1D (fun s ↦ (f s).re) :=
  isLaplaceTransformable1D_iff.mpr fun x hx ↦
    IntegrableOn.congr_fun (Complex.reCLM.integrable_comp (hf x hx)) (fun s _ ↦ by
      rw [Complex.reCLM_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, mul_comm (Real.exp _), neg_mul])
      measurableSet_Ioi

/-- Imaginary-part transformability from `IsLaplaceTransformable1DComplex`. -/
theorem IsLaplaceTransformable1DComplex.im {f : ℝ → ℂ} (hf : IsLaplaceTransformable1DComplex f) :
    IsLaplaceTransformable1D (fun s ↦ (f s).im) :=
  isLaplaceTransformable1D_iff.mpr fun x hx ↦
    IntegrableOn.congr_fun (Complex.imCLM.integrable_comp (hf x hx)) (fun s _ ↦ by
      rw [Complex.imCLM_apply, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, mul_comm (Real.exp _), neg_mul])
      measurableSet_Ioi

/-- Decomposition of `IsLaplaceTransformable1DComplex` into real and imaginary parts. -/
theorem isLaplaceTransformable1DComplex_iff_re_im {f : ℝ → ℂ} :
    IsLaplaceTransformable1DComplex f ↔
      IsLaplaceTransformable1D (fun s ↦ (f s).re) ∧
        IsLaplaceTransformable1D (fun s ↦ (f s).im) := by
  refine ⟨fun hf ↦ ⟨hf.re, hf.im⟩, fun ⟨hre, him⟩ x hx ↦ ?_⟩
  have h1 := Complex.ofRealCLM.integrable_comp (isLaplaceTransformable1D_iff.mp hre x hx)
  have h2 := (Complex.ofRealCLM.integrable_comp
    (isLaplaceTransformable1D_iff.mp him x hx)).smul Complex.I
  refine IntegrableOn.congr_fun (h1.add h2) (fun s _ ↦ ?_) measurableSet_Ioi
  simp only [Pi.add_apply, Pi.smul_apply, Complex.ofRealCLM_apply, smul_eq_mul, Complex.real_smul]
  apply Complex.ext <;> simp [neg_mul] <;> ring

/-- Every complex Laplace-transformable function is Bochner integrable on $(0, T)$ for $T > 0$. -/
theorem IsLaplaceTransformable1DComplex.integrableOn_Ioo {f : ℝ → ℂ}
    (hf : IsLaplaceTransformable1DComplex f) {T : ℝ} (hT : 0 < T) :
    IntegrableOn f (Ioo 0 T) volume := by
  have h1 := Complex.ofRealCLM.integrable_comp (hf.re.integrableOn_Ioo hT)
  have h2 := (Complex.ofRealCLM.integrable_comp (hf.im.integrableOn_Ioo hT)).smul Complex.I
  refine IntegrableOn.congr_fun (h1.add h2) (fun s _ ↦ ?_) measurableSet_Ioo
  simp only [Pi.add_apply, Pi.smul_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  rw [mul_comm Complex.I, Complex.re_add_im]

/-- Every complex Laplace-transformable function is a.e. strongly measurable on $(0, \infty)$. -/
theorem IsLaplaceTransformable1DComplex.aestronglyMeasurable {f : ℝ → ℂ}
    (hf : IsLaplaceTransformable1DComplex f) :
    AEStronglyMeasurable f (volume.restrict (Ioi 0)) := by
  have h1 := Complex.continuous_ofReal.comp_aestronglyMeasurable hf.re.aestronglyMeasurable
  have h2 := (Complex.continuous_ofReal.comp_aestronglyMeasurable
    hf.im.aestronglyMeasurable).const_smul Complex.I
  refine (h1.add h2).congr (Eventually.of_forall fun s ↦ ?_)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_comm Complex.I, Complex.re_add_im]

/-- Invariance of `IsLaplaceTransformable1DComplex` under a.e. equality on $(0, \infty)$. -/
theorem IsLaplaceTransformable1DComplex.congr_ae {f g : ℝ → ℂ}
    (hf : IsLaplaceTransformable1DComplex f) (hfg : f =ᵐ[volume.restrict (Ioi 0)] g) :
    IsLaplaceTransformable1DComplex g := fun x hx ↦
  (hf x hx).congr (hfg.mono fun _ hs ↦ by dsimp only; rw [hs])

/-- The zero function is complex Laplace-transformable on $(0, \infty)$. -/
theorem isLaplaceTransformable1DComplex_zero : IsLaplaceTransformable1DComplex 0 :=
  isLaplaceTransformable1DComplex_iff_re_im.mpr ⟨by simp, by simp⟩

/-- Closure of `IsLaplaceTransformable1DComplex` under addition. -/
theorem IsLaplaceTransformable1DComplex.add {f g : ℝ → ℂ}
    (hf : IsLaplaceTransformable1DComplex f) (hg : IsLaplaceTransformable1DComplex g) :
    IsLaplaceTransformable1DComplex (f + g) := fun x hx ↦
  IntegrableOn.congr_fun ((hf x hx).add (hg x hx)) (fun _ _ ↦ by simp [smul_add])
    measurableSet_Ioi

/-- Closure of `IsLaplaceTransformable1DComplex` under complex scalar multiplication. -/
theorem IsLaplaceTransformable1DComplex.smul (c : ℂ) {f : ℝ → ℂ}
    (hf : IsLaplaceTransformable1DComplex f) : IsLaplaceTransformable1DComplex (c • f) := by
  intro x hx
  refine IntegrableOn.congr_fun ((hf x hx).smul c) (fun s _ ↦ ?_) measurableSet_Ioi
  simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  ring

/-- Complex vector space $\mathcal{L}((0, \infty), \mathbb{C})$ modulo a.e. equality on
$(0, \infty)$. -/
noncomputable def LaplaceSpace1DComplex :
    Submodule ℂ (ℝ →ₘ[volume.restrict (Ioi (0 : ℝ))] ℂ) where
  carrier := {u | IsLaplaceTransformable1DComplex u}
  zero_mem' := isLaplaceTransformable1DComplex_zero.congr_ae AEEqFun.coeFn_zero.symm
  add_mem' {u v} hu hv := (hu.add hv).congr_ae (AEEqFun.coeFn_add u v).symm
  smul_mem' c {u} hu := (hu.smul c).congr_ae (AEEqFun.coeFn_smul c u).symm

/-- Membership in `LaplaceSpace1DComplex` is characterized by `IsLaplaceTransformable1DComplex`. -/
@[simp, grind =] theorem mem_laplaceSpace1DComplex_iff
    {u : ℝ →ₘ[volume.restrict (Ioi (0 : ℝ))] ℂ} :
    u ∈ LaplaceSpace1DComplex ↔ IsLaplaceTransformable1DComplex u := by rfl

/-- Constructor lifting a complex Laplace-transformable function to `LaplaceSpace1DComplex`. -/
noncomputable def mkLaplaceSpace1DComplex (f : ℝ → ℂ) (hf : IsLaplaceTransformable1DComplex f) :
    LaplaceSpace1DComplex :=
  ⟨AEEqFun.mk f hf.aestronglyMeasurable,
    hf.congr_ae (AEEqFun.coeFn_mk f hf.aestronglyMeasurable).symm⟩

/-- Almost-everywhere agreement on $(0, \infty)$ for `mkLaplaceSpace1DComplex`. -/
theorem coeFn_mkLaplaceSpace1DComplex (f : ℝ → ℂ) (hf : IsLaplaceTransformable1DComplex f) :
    ((mkLaplaceSpace1DComplex f hf).1 : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] f :=
  AEEqFun.coeFn_mk f hf.aestronglyMeasurable

/-- Extensionality on `LaplaceSpace1DComplex` via a.e. equality on $(0, \infty)$. -/
theorem laplaceSpace1DComplex_ext_iff {u v : LaplaceSpace1DComplex} :
    u = v ↔ (u.1 : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] (v.1 : ℝ → ℂ) :=
  Subtype.ext_iff.trans AEEqFun.ext_iff

private lemma coeFn_laplace1D_zero :
    ((0 : LaplaceSpace1D).1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] 0 := by
  rw [Submodule.coe_zero]; exact AEEqFun.coeFn_zero

private lemma coeFn_laplace1D_add (u v : LaplaceSpace1D) :
    ((u + v : LaplaceSpace1D).1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
      fun s ↦ (u.1 : ℝ → ℝ) s + (v.1 : ℝ → ℝ) s := by
  rw [Submodule.coe_add]; exact AEEqFun.coeFn_add u.1 v.1

private lemma coeFn_laplace1D_smul (c : ℝ) (u : LaplaceSpace1D) :
    ((c • u : LaplaceSpace1D).1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
      fun s ↦ c * (u.1 : ℝ → ℝ) s := by
  rw [Submodule.coe_smul]; exact AEEqFun.coeFn_smul c u.1

private lemma coeFn_laplace1D_sub (u v : LaplaceSpace1D) :
    ((u - v : LaplaceSpace1D).1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
      fun s ↦ (u.1 : ℝ → ℝ) s - (v.1 : ℝ → ℝ) s := by
  rw [Submodule.coe_sub]; exact AEEqFun.coeFn_sub u.1 v.1

private lemma coeFn_laplace1DComplex_add (u v : LaplaceSpace1DComplex) :
    ((u + v : LaplaceSpace1DComplex).1 : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)]
      fun s ↦ (u.1 : ℝ → ℂ) s + (v.1 : ℝ → ℂ) s := by
  rw [Submodule.coe_add]; exact AEEqFun.coeFn_add u.1 v.1

private lemma coeFn_laplace1DComplex_smul (c : ℂ) (u : LaplaceSpace1DComplex) :
    ((c • u : LaplaceSpace1DComplex).1 : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)]
      fun s ↦ c * (u.1 : ℝ → ℂ) s := by
  rw [Submodule.coe_smul]; exact AEEqFun.coeFn_smul c u.1

private lemma coeFn_laplace1DComplex_rsmul (c : ℝ) (u : LaplaceSpace1DComplex) :
    ((c • u : LaplaceSpace1DComplex).1 : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)]
      fun s ↦ (c : ℂ) * (u.1 : ℝ → ℂ) s := by
  change ((c • u.1 : ℝ →ₘ[volume.restrict (Ioi 0)] ℂ) : ℝ → ℂ) =ᵐ[_] _
  filter_upwards [AEEqFun.coeFn_smul c u.1] with s hs
  rw [hs, Pi.smul_apply, Complex.real_smul]

/-- Real-part projection `LaplaceSpace1DComplex →ₗ[ℝ] LaplaceSpace1D`. -/
noncomputable def laplace1DComplexRe : LaplaceSpace1DComplex →ₗ[ℝ] LaplaceSpace1D where
  toFun u := mkLaplaceSpace1D (fun s ↦ ((u.1 : ℝ → ℂ) s).re)
    (mem_laplaceSpace1DComplex_iff.mp u.2).re
  map_add' u v := by
    rw [laplaceSpace1D_ext_iff]
    let a := mkLaplaceSpace1D (fun s ↦ ((u.1 : ℝ → ℂ) s).re)
      (mem_laplaceSpace1DComplex_iff.mp u.2).re
    let b := mkLaplaceSpace1D (fun s ↦ ((v.1 : ℝ → ℂ) s).re)
      (mem_laplaceSpace1DComplex_iff.mp v.2).re
    filter_upwards [coeFn_mkLaplaceSpace1D _ (mem_laplaceSpace1DComplex_iff.mp (u + v).2).re,
      coeFn_mkLaplaceSpace1D _ (mem_laplaceSpace1DComplex_iff.mp u.2).re,
      coeFn_mkLaplaceSpace1D _ (mem_laplaceSpace1DComplex_iff.mp v.2).re,
      coeFn_laplace1DComplex_add u v, coeFn_laplace1D_add a b] with s h1 h2 h3 h4 h5
    change _ = ((a + b : LaplaceSpace1D).1 : ℝ → ℝ) s
    rw [h1, h4, Complex.add_re, h5, h2, h3]
  map_smul' c u := by
    rw [laplaceSpace1D_ext_iff]
    let a := mkLaplaceSpace1D (fun s ↦ ((u.1 : ℝ → ℂ) s).re)
      (mem_laplaceSpace1DComplex_iff.mp u.2).re
    filter_upwards [coeFn_mkLaplaceSpace1D _ (mem_laplaceSpace1DComplex_iff.mp (c • u).2).re,
      coeFn_mkLaplaceSpace1D _ (mem_laplaceSpace1DComplex_iff.mp u.2).re,
      coeFn_laplace1DComplex_rsmul c u, coeFn_laplace1D_smul c a] with s h1 h2 h3 h4
    change _ = ((c • a : LaplaceSpace1D).1 : ℝ → ℝ) s
    rw [h1, h3, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, h4, h2]

/-- Imaginary-part projection `LaplaceSpace1DComplex →ₗ[ℝ] LaplaceSpace1D`. -/
noncomputable def laplace1DComplexIm : LaplaceSpace1DComplex →ₗ[ℝ] LaplaceSpace1D where
  toFun u := mkLaplaceSpace1D (fun s ↦ ((u.1 : ℝ → ℂ) s).im)
    (mem_laplaceSpace1DComplex_iff.mp u.2).im
  map_add' u v := by
    rw [laplaceSpace1D_ext_iff]
    let a := mkLaplaceSpace1D (fun s ↦ ((u.1 : ℝ → ℂ) s).im)
      (mem_laplaceSpace1DComplex_iff.mp u.2).im
    let b := mkLaplaceSpace1D (fun s ↦ ((v.1 : ℝ → ℂ) s).im)
      (mem_laplaceSpace1DComplex_iff.mp v.2).im
    filter_upwards [coeFn_mkLaplaceSpace1D _ (mem_laplaceSpace1DComplex_iff.mp (u + v).2).im,
      coeFn_mkLaplaceSpace1D _ (mem_laplaceSpace1DComplex_iff.mp u.2).im,
      coeFn_mkLaplaceSpace1D _ (mem_laplaceSpace1DComplex_iff.mp v.2).im,
      coeFn_laplace1DComplex_add u v, coeFn_laplace1D_add a b] with s h1 h2 h3 h4 h5
    change _ = ((a + b : LaplaceSpace1D).1 : ℝ → ℝ) s
    rw [h1, h4, Complex.add_im, h5, h2, h3]
  map_smul' c u := by
    rw [laplaceSpace1D_ext_iff]
    let a := mkLaplaceSpace1D (fun s ↦ ((u.1 : ℝ → ℂ) s).im)
      (mem_laplaceSpace1DComplex_iff.mp u.2).im
    filter_upwards [coeFn_mkLaplaceSpace1D _ (mem_laplaceSpace1DComplex_iff.mp (c • u).2).im,
      coeFn_mkLaplaceSpace1D _ (mem_laplaceSpace1DComplex_iff.mp u.2).im,
      coeFn_laplace1DComplex_rsmul c u, coeFn_laplace1D_smul c a] with s h1 h2 h3 h4
    change _ = ((c • a : LaplaceSpace1D).1 : ℝ → ℝ) s
    rw [h1, h3, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, h4, h2]

/-- Real-to-complex embedding `LaplaceSpace1D →ₗ[ℝ] LaplaceSpace1DComplex`. -/
noncomputable def laplace1DRealToComplex : LaplaceSpace1D →ₗ[ℝ] LaplaceSpace1DComplex where
  toFun g := mkLaplaceSpace1DComplex (fun s ↦ ((g.1 : ℝ → ℝ) s : ℂ))
    (isLaplaceTransformable1DComplex_iff_re_im.mpr
      ⟨by simpa using mem_laplaceSpace1D_iff.mp g.2, by simp⟩)
  map_add' g₁ g₂ := by
    rw [laplaceSpace1DComplex_ext_iff]
    let a := mkLaplaceSpace1DComplex (fun s ↦ ((g₁.1 : ℝ → ℝ) s : ℂ))
      (isLaplaceTransformable1DComplex_iff_re_im.mpr
        ⟨by simpa using mem_laplaceSpace1D_iff.mp g₁.2, by simp⟩)
    let b := mkLaplaceSpace1DComplex (fun s ↦ ((g₂.1 : ℝ → ℝ) s : ℂ))
      (isLaplaceTransformable1DComplex_iff_re_im.mpr
        ⟨by simpa using mem_laplaceSpace1D_iff.mp g₂.2, by simp⟩)
    filter_upwards [coeFn_mkLaplaceSpace1DComplex (fun s ↦ (((g₁ + g₂).1 : ℝ → ℝ) s : ℂ)) _,
      coeFn_mkLaplaceSpace1DComplex (fun s ↦ ((g₁.1 : ℝ → ℝ) s : ℂ)) _,
      coeFn_mkLaplaceSpace1DComplex (fun s ↦ ((g₂.1 : ℝ → ℝ) s : ℂ)) _,
      coeFn_laplace1D_add g₁ g₂, coeFn_laplace1DComplex_add a b] with s h1 h2 h3 h4 h5
    change _ = ((a + b : LaplaceSpace1DComplex).1 : ℝ → ℂ) s
    rw [h1, h4, Complex.ofReal_add, h5, h2, h3]
  map_smul' c g := by
    rw [laplaceSpace1DComplex_ext_iff]
    let a := mkLaplaceSpace1DComplex (fun s ↦ ((g.1 : ℝ → ℝ) s : ℂ))
      (isLaplaceTransformable1DComplex_iff_re_im.mpr
        ⟨by simpa using mem_laplaceSpace1D_iff.mp g.2, by simp⟩)
    filter_upwards [coeFn_mkLaplaceSpace1DComplex (fun s ↦ (((c • g).1 : ℝ → ℝ) s : ℂ)) _,
      coeFn_mkLaplaceSpace1DComplex (fun s ↦ ((g.1 : ℝ → ℝ) s : ℂ)) _,
      coeFn_laplace1D_smul c g, coeFn_laplace1DComplex_rsmul c a] with s h1 h2 h3 h4
    change _ = ((c • a : LaplaceSpace1DComplex).1 : ℝ → ℂ) s
    rw [h1, h3, Complex.ofReal_mul, h4, h2]

/-- Almost-everywhere evaluation of `laplace1DComplexRe`. -/
theorem coeFn_laplace1DComplexRe (u : LaplaceSpace1DComplex) :
    ((laplace1DComplexRe u).1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] fun s ↦ ((u.1 : ℝ → ℂ) s).re :=
  coeFn_mkLaplaceSpace1D _ _

/-- Almost-everywhere evaluation of `laplace1DComplexIm`. -/
theorem coeFn_laplace1DComplexIm (u : LaplaceSpace1DComplex) :
    ((laplace1DComplexIm u).1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] fun s ↦ ((u.1 : ℝ → ℂ) s).im :=
  coeFn_mkLaplaceSpace1D _ _

/-- Almost-everywhere evaluation of `laplace1DRealToComplex`. -/
theorem coeFn_laplace1DRealToComplex (g : LaplaceSpace1D) :
    ((laplace1DRealToComplex g).1 : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)]
      fun s ↦ ((g.1 : ℝ → ℝ) s : ℂ) := by
  dsimp only [laplace1DRealToComplex, LinearMap.coe_mk, AddHom.coe_mk]
  exact coeFn_mkLaplaceSpace1DComplex _ _

/-- `laplace1DComplexRe` is left inverse to `laplace1DRealToComplex`. -/
@[simp, grind =] theorem laplace1DComplexRe_realToComplex (g : LaplaceSpace1D) :
    laplace1DComplexRe (laplace1DRealToComplex g) = g := by
  rw [laplaceSpace1D_ext_iff]
  filter_upwards [coeFn_laplace1DComplexRe (laplace1DRealToComplex g),
    coeFn_laplace1DRealToComplex g] with s h1 h2
  rw [h1, h2, Complex.ofReal_re]

/-- `laplace1DComplexIm` vanishes on `laplace1DRealToComplex`. -/
@[simp, grind =] theorem laplace1DComplexIm_realToComplex (g : LaplaceSpace1D) :
    laplace1DComplexIm (laplace1DRealToComplex g) = 0 := by
  rw [laplaceSpace1D_ext_iff]
  filter_upwards [coeFn_laplace1DComplexIm (laplace1DRealToComplex g),
    coeFn_laplace1DRealToComplex g, coeFn_laplace1D_zero] with s h1 h2 h0
  rw [h1, h2, Complex.ofReal_im]; exact h0.symm

/-- `laplace1DRealToComplex` is injective. -/
theorem laplace1DRealToComplex_injective : Function.Injective laplace1DRealToComplex :=
  fun _ _ h ↦ by simpa using congrArg laplace1DComplexRe h

/-- Decomposition $u = \iota(\mathrm{Re}\,u) + \mathrm{i}\iota(\mathrm{Im}\,u)$ in
`LaplaceSpace1DComplex`. -/
theorem laplace1DRealToComplex_re_add_I_smul_im (u : LaplaceSpace1DComplex) :
    laplace1DRealToComplex (laplace1DComplexRe u) +
      Complex.I • laplace1DRealToComplex (laplace1DComplexIm u) = u := by
  rw [laplaceSpace1DComplex_ext_iff]
  let a := laplace1DRealToComplex (laplace1DComplexRe u)
  let b := laplace1DRealToComplex (laplace1DComplexIm u)
  filter_upwards [coeFn_laplace1DComplex_add a (Complex.I • b),
    coeFn_laplace1DComplex_smul Complex.I b,
    coeFn_laplace1DRealToComplex (laplace1DComplexRe u), coeFn_laplace1DComplexRe u,
    coeFn_laplace1DRealToComplex (laplace1DComplexIm u), coeFn_laplace1DComplexIm u]
    with s hadd hsmul hre1 hre2 him1 him2
  change ((a + Complex.I • b : LaplaceSpace1DComplex).1 : ℝ → ℂ) s = (u.1 : ℝ → ℂ) s
  rw [hadd, hsmul, hre1, him1, hre2, him2, mul_comm Complex.I, Complex.re_add_im]

/-- Predicate asserting that $u \in \mathcal{L}((0, \infty), \mathbb{C})$ is a.e. real-valued. -/
def IsLaplace1DComplexReal (u : LaplaceSpace1DComplex) : Prop :=
  ∀ᵐ s ∂volume.restrict (Ioi 0), ((u.1 : ℝ → ℂ) s).im = 0

/-- Characterization of `IsLaplace1DComplexReal`. -/
@[simp, grind =] theorem isLaplace1DComplexReal_iff (u : LaplaceSpace1DComplex) :
    IsLaplace1DComplexReal u ↔ ∀ᵐ s ∂volume.restrict (Ioi 0), ((u.1 : ℝ → ℂ) s).im = 0 := by rfl

/-- Real-valued elements embedded via `laplace1DRealToComplex` satisfy `IsLaplace1DComplexReal`. -/
theorem isLaplace1DComplexReal_realToComplex (g : LaplaceSpace1D) :
    IsLaplace1DComplexReal (laplace1DRealToComplex g) := by
  filter_upwards [coeFn_laplace1DRealToComplex g] with s hs
  rw [hs, Complex.ofReal_im]

/-- Every element satisfying `IsLaplace1DComplexReal` equals `laplace1DRealToComplex (Re u)`. -/
theorem eq_realToComplex_re_of_isLaplace1DComplexReal {u : LaplaceSpace1DComplex}
    (hu : IsLaplace1DComplexReal u) :
    u = laplace1DRealToComplex (laplace1DComplexRe u) := by
  have him : laplace1DComplexIm u = 0 := by
    rw [laplaceSpace1D_ext_iff]
    filter_upwards [coeFn_laplace1DComplexIm u, hu, coeFn_laplace1D_zero] with s h1 h2 h0
    rw [h1, h2]; exact h0.symm
  calc u = laplace1DRealToComplex (laplace1DComplexRe u) +
          Complex.I • laplace1DRealToComplex (laplace1DComplexIm u) :=
        (laplace1DRealToComplex_re_add_I_smul_im u).symm
    _ = laplace1DRealToComplex (laplace1DComplexRe u) := by simp [him]

/-- Complex 1D Laplace transform on `LaplaceSpace1DComplex`. -/
noncomputable def laplaceSpaceTransform1DComplex (u : LaplaceSpace1DComplex) (x : ℝ) : ℂ :=
  ∫ s in Ioi (0 : ℝ), Real.exp (-s * x) • (u.1 : ℝ → ℂ) s

/-- Evaluation formula for `laplaceSpaceTransform1DComplex`. -/
@[simp, grind =] theorem laplaceSpaceTransform1DComplex_apply (u : LaplaceSpace1DComplex)
    (x : ℝ) :
    laplaceSpaceTransform1DComplex u x =
      ∫ s in Ioi (0 : ℝ), Real.exp (-s * x) • (u.1 : ℝ → ℂ) s := by rfl

/-- Real part of `laplaceSpaceTransform1DComplex` at $x > 0$. -/
theorem laplaceSpaceTransform1DComplex_re (u : LaplaceSpace1DComplex) {x : ℝ} (hx : 0 < x) :
    (laplaceSpaceTransform1DComplex u x).re = laplaceSpaceTransform1D (laplace1DComplexRe u) x := by
  have hcomp := Complex.reCLM.integral_comp_comm ((mem_laplaceSpace1DComplex_iff.mp u.2) x hx)
  rw [laplaceSpaceTransform1DComplex_apply, ← Complex.reCLM_apply, ← hcomp]
  rw [laplaceSpaceTransform1D_apply, laplace1D_congr_ae (coeFn_laplace1DComplexRe u) x,
    laplace1D_apply]
  exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
    rw [Complex.reCLM_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, mul_comm (Real.exp _), neg_mul]

/-- Imaginary part of `laplaceSpaceTransform1DComplex` at $x > 0$. -/
theorem laplaceSpaceTransform1DComplex_im (u : LaplaceSpace1DComplex) {x : ℝ} (hx : 0 < x) :
    (laplaceSpaceTransform1DComplex u x).im = laplaceSpaceTransform1D (laplace1DComplexIm u) x := by
  have hcomp := Complex.imCLM.integral_comp_comm ((mem_laplaceSpace1DComplex_iff.mp u.2) x hx)
  rw [laplaceSpaceTransform1DComplex_apply, ← Complex.imCLM_apply, ← hcomp]
  rw [laplaceSpaceTransform1D_apply, laplace1D_congr_ae (coeFn_laplace1DComplexIm u) x,
    laplace1D_apply]
  exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
    rw [Complex.imCLM_apply, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, mul_comm (Real.exp _), neg_mul]

/-- `laplaceSpaceTransform1DComplex` on `laplace1DRealToComplex g` at $x > 0$. -/
theorem laplaceSpaceTransform1DComplex_realToComplex (g : LaplaceSpace1D) {x : ℝ}
    (hx : 0 < x) :
    laplaceSpaceTransform1DComplex (laplace1DRealToComplex g) x =
      (laplaceSpaceTransform1D g x : ℂ) := by
  apply Complex.ext
  · rw [laplaceSpaceTransform1DComplex_re _ hx, laplace1DComplexRe_realToComplex, Complex.ofReal_re]
  · rw [laplaceSpaceTransform1DComplex_im _ hx, laplace1DComplexIm_realToComplex,
      laplaceSpaceTransform1D_zero, Complex.ofReal_im]

/-- **Complex 1D Laplace Uniqueness**: if $\widehat{u}(x) = \widehat{v}(x)$ for all $x > 0$, then
$u = v$ in `LaplaceSpace1DComplex`. -/
theorem eq_of_laplaceSpaceTransform1DComplex_eq {u v : LaplaceSpace1DComplex}
    (h : ∀ x > 0, laplaceSpaceTransform1DComplex u x = laplaceSpaceTransform1DComplex v x) :
    u = v := by
  have hre : laplace1DComplexRe u = laplace1DComplexRe v :=
    eq_of_laplaceSpaceTransform1D_eq fun x hx ↦ by
      rw [← laplaceSpaceTransform1DComplex_re u hx, ← laplaceSpaceTransform1DComplex_re v hx,
        h x hx]
  have him : laplace1DComplexIm u = laplace1DComplexIm v :=
    eq_of_laplaceSpaceTransform1D_eq fun x hx ↦ by
      rw [← laplaceSpaceTransform1DComplex_im u hx, ← laplaceSpaceTransform1DComplex_im v hx,
        h x hx]
  rw [← laplace1DRealToComplex_re_add_I_smul_im u, ← laplace1DRealToComplex_re_add_I_smul_im v,
    hre, him]

/-- Constant function $1$ in `LaplaceSpace1DComplex`. -/
noncomputable def laplaceConstOne1DComplex : LaplaceSpace1DComplex :=
  laplace1DRealToComplex laplaceConstOne1D

/-- Unfolding formula for `laplaceConstOne1DComplex`. -/
theorem laplaceConstOne1DComplex_def :
    laplaceConstOne1DComplex = laplace1DRealToComplex laplaceConstOne1D := by rfl

/-- Complex Laplace transform of `laplaceConstOne1DComplex`: $\widehat{1}(x) = 1 / x$ for
$x > 0$. -/
theorem laplaceSpaceTransform1DComplex_laplaceConstOne1DComplex {x : ℝ} (hx : 0 < x) :
    laplaceSpaceTransform1DComplex laplaceConstOne1DComplex x = (1 / x : ℝ) := by
  rw [laplaceConstOne1DComplex_def, laplaceSpaceTransform1DComplex_realToComplex _ hx,
    laplaceSpaceTransform1D_laplaceConstOne1D hx]

/-! ### 2. Real-Kernel Convolution, Complex 1D RL Operator, and Complex Theorems 4.1 & 4.2 -/

/-- Causal half-line convolution of a real kernel $K : \mathbb{R} \to \mathbb{R}$ with a
complex-valued function $f : \mathbb{R} \to \mathbb{C}$. -/
noncomputable def halfLineConvComplex (K : ℝ → ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ s in Ioo 0 t, K (t - s) • f s

/-- Pointwise evaluation of `halfLineConvComplex`. -/
@[simp, grind =] theorem halfLineConvComplex_apply (K : ℝ → ℝ) (f : ℝ → ℂ) (t : ℝ) :
    halfLineConvComplex K f t = ∫ s in Ioo 0 t, K (t - s) • f s := by rfl

private lemma laplace1DComplexRe_smul (c : ℂ) (f : LaplaceSpace1DComplex) :
    laplace1DComplexRe (c • f) = c.re • laplace1DComplexRe f - c.im • laplace1DComplexIm f := by
  rw [laplaceSpace1D_ext_iff]
  filter_upwards [coeFn_laplace1DComplexRe (c • f), coeFn_laplace1DComplex_smul c f,
    coeFn_laplace1D_sub (c.re • laplace1DComplexRe f) (c.im • laplace1DComplexIm f),
    coeFn_laplace1D_smul c.re (laplace1DComplexRe f),
    coeFn_laplace1D_smul c.im (laplace1DComplexIm f),
    coeFn_laplace1DComplexRe f, coeFn_laplace1DComplexIm f] with s h1 h2 h3 h4 h5 h6 h7
  rw [h1, h2, Complex.mul_re, h3, h4, h5, h6, h7]

private lemma laplace1DComplexIm_smul (c : ℂ) (f : LaplaceSpace1DComplex) :
    laplace1DComplexIm (c • f) = c.im • laplace1DComplexRe f + c.re • laplace1DComplexIm f := by
  rw [laplaceSpace1D_ext_iff]
  filter_upwards [coeFn_laplace1DComplexIm (c • f), coeFn_laplace1DComplex_smul c f,
    coeFn_laplace1D_add (c.im • laplace1DComplexRe f) (c.re • laplace1DComplexIm f),
    coeFn_laplace1D_smul c.im (laplace1DComplexRe f),
    coeFn_laplace1D_smul c.re (laplace1DComplexIm f),
    coeFn_laplace1DComplexRe f, coeFn_laplace1DComplexIm f] with s h1 h2 h3 h4 h5 h6 h7
  rw [h1, h2, Complex.mul_im, h3, h4, h5, h6, h7, add_comm]

/-- Bilinear real-kernel convolution `LaplaceSpace1D →ₗ[ℝ] LaplaceSpace1DComplex →ₗ[ℂ]
LaplaceSpace1DComplex`. -/
noncomputable def laplaceSpaceConv1DRealKer :
    LaplaceSpace1D →ₗ[ℝ] LaplaceSpace1DComplex →ₗ[ℂ] LaplaceSpace1DComplex where
  toFun K :=
    { toFun := fun f ↦
        laplace1DRealToComplex (laplaceSpaceConv1D K (laplace1DComplexRe f)) +
          Complex.I • laplace1DRealToComplex (laplaceSpaceConv1D K (laplace1DComplexIm f))
      map_add' := fun f₁ f₂ ↦ by simp only [map_add, smul_add]; abel
      map_smul' := fun c f ↦ by
        let u := laplace1DRealToComplex (laplaceSpaceConv1D K (laplace1DComplexRe f))
        let v := laplace1DRealToComplex (laplaceSpaceConv1D K (laplace1DComplexIm f))
        have hr : ∀ (r : ℝ) (w : LaplaceSpace1DComplex), r • w = (r : ℂ) • w :=
          fun r w ↦ (Complex.coe_smul r w).symm
        simp only [RingHom.id_apply, laplace1DComplexRe_smul, laplace1DComplexIm_smul,
          map_sub, map_add, map_smul]
        change (c.re • u - c.im • v) + Complex.I • (c.im • u + c.re • v) = c • (u + Complex.I • v)
        rw [hr c.re u, hr c.im v, hr c.im u, hr c.re v,
          smul_add, smul_add, smul_smul, smul_smul, smul_smul]
        have hcu : c • u = ((c.re : ℂ) + Complex.I * (c.im : ℂ)) • u := by
          congr 1; rw [mul_comm Complex.I, Complex.re_add_im]
        have hcv : (c * Complex.I) • v = (-(c.im : ℂ) + Complex.I * (c.re : ℂ)) • v := by
          congr 1; rw [← Complex.re_add_im c]; ring_nf; simp; ring
        rw [hcu, hcv, add_smul, add_smul, neg_smul]; abel }
  map_add' K₁ K₂ := LinearMap.ext fun f ↦ by
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add, smul_add]; abel
  map_smul' c K := LinearMap.ext fun f ↦ by
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, map_smul, RingHom.id_apply]
    rw [smul_add, smul_comm c Complex.I]

/-- Decomposition formula for `laplaceSpaceConv1DRealKer`. -/
@[simp, grind =] theorem laplaceSpaceConv1DRealKer_apply (K : LaplaceSpace1D)
    (f : LaplaceSpace1DComplex) :
    laplaceSpaceConv1DRealKer K f =
      laplace1DRealToComplex (laplaceSpaceConv1D K (laplace1DComplexRe f)) +
        Complex.I • laplace1DRealToComplex (laplaceSpaceConv1D K (laplace1DComplexIm f)) := by rfl

/-- Real-input restriction of `laplaceSpaceConv1DRealKer`. -/
theorem laplaceSpaceConv1DRealKer_realToComplex (K g : LaplaceSpace1D) :
    laplaceSpaceConv1DRealKer K (laplace1DRealToComplex g) =
      laplace1DRealToComplex (laplaceSpaceConv1D K g) := by
  simp [laplaceSpaceConv1DRealKer_apply]

private lemma integrableOn_halfLineConv_ae {K g : ℝ → ℝ} {T : ℝ}
    (hK : IntegrableOn K (Ioo 0 T) volume) (hg : IntegrableOn g (Ioo 0 T) volume) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      IntegrableOn (fun s ↦ K (t - s) * g s) (Ioo 0 t) volume := by
  let F := (Ioo 0 T).indicator K
  let G := (Ioo 0 T).indicator g
  have hF : Integrable F volume := (integrable_indicator_iff measurableSet_Ioo).mpr hK
  have hG : Integrable G volume := (integrable_indicator_iff measurableSet_Ioo).mpr hg
  have hae : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ConvolutionExistsAt F G t (ContinuousLinearMap.mul ℝ ℝ) volume :=
    ae_restrict_of_ae (hF.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) hG)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hae] with t ht hconv
  have hsub := ((volume.measurePreserving_sub_left t).integrable_comp_emb
    (Homeomorph.subLeft t).measurableEmbedding).mpr hconv.integrable
  refine (integrable_indicator_iff measurableSet_Ioo).mp
    (Integrable.congr hsub (Eventually.of_forall fun s ↦ ?_))
  dsimp only [Function.comp_apply, ContinuousLinearMap.mul_apply', F, G]
  rw [sub_sub_cancel]
  by_cases hs : s ∈ Ioo 0 t
  · have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have htsT : t - s ∈ Ioo 0 T := ⟨sub_pos.mpr hs.2, by linarith [hs.1, ht.2]⟩
    rw [indicator_of_mem hs, indicator_of_mem htsT, indicator_of_mem hsT]
  · rw [indicator_of_notMem hs]
    rcases le_or_gt s 0 with hs0 | hs0
    · have hnot : s ∉ Ioo 0 T := fun h ↦ hs0.not_gt h.1
      rw [indicator_of_notMem hnot, mul_zero]
    · have hts : t - s ∉ Ioo 0 T := fun h ↦
        h.1.not_ge (sub_nonpos.mpr (by rw [mem_Ioo] at hs; push Not at hs; exact hs hs0))
      rw [indicator_of_notMem hts, zero_mul]

private lemma integrableOn_halfLineConvComplex_ae {K : ℝ → ℝ} {f : ℝ → ℂ} {T : ℝ}
    (hK : IntegrableOn K (Ioo 0 T) volume)
    (hre : IntegrableOn (fun s ↦ (f s).re) (Ioo 0 T) volume)
    (him : IntegrableOn (fun s ↦ (f s).im) (Ioo 0 T) volume) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      IntegrableOn (fun s ↦ K (t - s) • f s) (Ioo 0 t) volume := by
  filter_upwards [integrableOn_halfLineConv_ae hK hre,
    integrableOn_halfLineConv_ae hK him] with t ht_re ht_im
  have h1 := Complex.ofRealCLM.integrable_comp ht_re
  have h2 := (Complex.ofRealCLM.integrable_comp ht_im).smul Complex.I
  refine IntegrableOn.congr_fun (h1.add h2) (fun s _ ↦ ?_) measurableSet_Ioo
  simp only [Pi.add_apply, Pi.smul_apply, Complex.ofRealCLM_apply, smul_eq_mul, Complex.real_smul]
  apply Complex.ext <;> simp

private lemma coeFn_laplaceSpaceConv1DRealKer_Ioo (K : LaplaceSpace1D)
    (f : LaplaceSpace1DComplex) (k : ℕ) :
    ((laplaceSpaceConv1DRealKer K f).1 : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (0 : ℝ) ((k : ℝ) + 1))]
      halfLineConvComplex (K.1 : ℝ → ℝ) (f.1 : ℝ → ℂ) := by
  let T : ℝ := (k : ℝ) + 1
  have hT : 0 < T := by positivity
  have hint_ae := integrableOn_halfLineConvComplex_ae
    ((mem_laplaceSpace1D_iff.mp K.2).integrableOn_Ioo hT)
    ((mem_laplaceSpace1DComplex_iff.mp f.2).re.integrableOn_Ioo hT)
    ((mem_laplaceSpace1DComplex_iff.mp f.2).im.integrableOn_Ioo hT)
  let u := laplace1DRealToComplex (laplaceSpaceConv1D K (laplace1DComplexRe f))
  let v := laplace1DRealToComplex (laplaceSpaceConv1D K (laplace1DComplexIm f))
  have hae_res : ∀ {p : ℝ → Prop}, (∀ᵐ s ∂volume.restrict (Ioi 0), p s) →
      ∀ᵐ s ∂volume.restrict (Ioo 0 T), p s := fun hp ↦
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hp
  filter_upwards [hint_ae, hae_res (coeFn_laplace1DComplex_add u (Complex.I • v)),
    hae_res (coeFn_laplace1DComplex_smul Complex.I v),
    hae_res (coeFn_laplace1DRealToComplex (laplaceSpaceConv1D K (laplace1DComplexRe f))),
    hae_res (coeFn_laplace1DRealToComplex (laplaceSpaceConv1D K (laplace1DComplexIm f))),
    hae_res (coeFn_laplaceSpaceConv1D K (laplace1DComplexRe f)),
    hae_res (coeFn_laplaceSpaceConv1D K (laplace1DComplexIm f))]
    with t hint_t hadd hsmul hre1 him1 hconv_re hconv_im
  have hre_int : (halfLineConvComplex (K.1 : ℝ → ℝ) (f.1 : ℝ → ℂ) t).re =
      halfLineConv (K.1 : ℝ → ℝ) ((laplace1DComplexRe f).1 : ℝ → ℝ) t := by
    rw [halfLineConvComplex_apply, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm hint_t,
      halfLineConv_congr_ae_pointwise (EventuallyEq.refl _ (K.1 : ℝ → ℝ))
        (coeFn_laplace1DComplexRe f) t,
      halfLineConv_apply]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
      rw [Complex.reCLM_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
  have him_int : (halfLineConvComplex (K.1 : ℝ → ℝ) (f.1 : ℝ → ℂ) t).im =
      halfLineConv (K.1 : ℝ → ℝ) ((laplace1DComplexIm f).1 : ℝ → ℝ) t := by
    rw [halfLineConvComplex_apply, ← Complex.imCLM_apply,
      ← Complex.imCLM.integral_comp_comm hint_t,
      halfLineConv_congr_ae_pointwise (EventuallyEq.refl _ (K.1 : ℝ → ℝ))
        (coeFn_laplace1DComplexIm f) t,
      halfLineConv_apply]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
      rw [Complex.imCLM_apply, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
  change ((u + Complex.I • v : LaplaceSpace1DComplex).1 : ℝ → ℂ) t = _
  rw [hadd, hsmul, hre1, him1, hconv_re, hconv_im, ← hre_int, ← him_int,
    mul_comm Complex.I, Complex.re_add_im]

/-- Almost-everywhere evaluation of `laplaceSpaceConv1DRealKer` as `halfLineConvComplex`. -/
theorem coeFn_laplaceSpaceConv1DRealKer (K : LaplaceSpace1D) (f : LaplaceSpace1DComplex) :
    ((laplaceSpaceConv1DRealKer K f).1 : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)]
      halfLineConvComplex (K.1 : ℝ → ℝ) (f.1 : ℝ → ℂ) := by
  have hcov : Ioi (0 : ℝ) = ⋃ k : ℕ, Ioo (0 : ℝ) ((k : ℝ) + 1) := by
    ext t; simp only [mem_Ioi, mem_iUnion, mem_Ioo]
    exact ⟨fun ht ↦ ⟨Nat.floor t, ht, Nat.lt_floor_add_one t⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
  let lhs : ℝ → ℂ := ((laplaceSpaceConv1DRealKer K f).1 : ℝ → ℂ)
  let rhs : ℝ → ℂ := halfLineConvComplex (K.1 : ℝ → ℝ) (f.1 : ℝ → ℂ)
  have hae_union : lhs =ᵐ[volume.restrict (⋃ k : ℕ, Ioo (0 : ℝ) ((k : ℝ) + 1))] rhs := by
    change ∀ᵐ s ∂(volume.restrict (⋃ k : ℕ, Ioo (0 : ℝ) ((k : ℝ) + 1))), lhs s = rhs s
    rw [ae_restrict_iUnion_iff]
    exact fun k ↦ coeFn_laplaceSpaceConv1DRealKer_Ioo K f k
  change lhs =ᵐ[volume.restrict (Ioi 0)] rhs
  exact hcov ▸ hae_union

/-- Complex Laplace transform of `laplaceSpaceConv1DRealKer K f` at $x > 0$. -/
theorem laplaceSpaceTransform1DComplex_convRealKer (K : LaplaceSpace1D)
    (f : LaplaceSpace1DComplex) {x : ℝ} (hx : 0 < x) :
    laplaceSpaceTransform1DComplex (laplaceSpaceConv1DRealKer K f) x =
      (laplaceSpaceTransform1D K x : ℂ) * laplaceSpaceTransform1DComplex f x := by
  apply Complex.ext
  · rw [laplaceSpaceTransform1DComplex_re _ hx, laplaceSpaceConv1DRealKer_apply, map_add,
      laplace1DComplexRe_smul, Complex.I_re, Complex.I_im, zero_smul, one_smul,
      laplace1DComplexIm_realToComplex, sub_zero, add_zero, laplace1DComplexRe_realToComplex,
      laplaceSpaceTransform1D_conv K _ hx, ← laplaceSpaceTransform1DComplex_re f hx,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  · rw [laplaceSpaceTransform1DComplex_im _ hx, laplaceSpaceConv1DRealKer_apply, map_add,
      laplace1DComplexIm_realToComplex, zero_add, laplace1DComplexIm_smul, Complex.I_re,
      Complex.I_im, one_smul, zero_smul, add_zero, laplace1DComplexRe_realToComplex,
      laplaceSpaceTransform1D_conv K _ hx, ← laplaceSpaceTransform1DComplex_im f hx,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

/-- Complex half-line Riemann–Liouville fractional integral operator
$I^\alpha : \mathcal{L}((0, \infty), \mathbb{C}) \to \mathcal{L}((0, \infty), \mathbb{C})$. -/
noncomputable def halfLineRLOpComplex (α : ℝ) :
    LaplaceSpace1DComplex →ₗ[ℂ] LaplaceSpace1DComplex :=
  laplaceSpaceConv1DRealKer (rlKernelElem1D α)

/-- Unfolding formula for `halfLineRLOpComplex`. -/
theorem halfLineRLOpComplex_def (α : ℝ) :
    halfLineRLOpComplex α = laplaceSpaceConv1DRealKer (rlKernelElem1D α) := by rfl

/-- `halfLineRLOpComplex` restricts to `halfLineRLOp` on real-valued functions. -/
@[simp] theorem halfLineRLOpComplex_realToComplex (α : ℝ) (g : LaplaceSpace1D) :
    halfLineRLOpComplex α (laplace1DRealToComplex g) =
      laplace1DRealToComplex (halfLineRLOp α g) := by
  rw [halfLineRLOpComplex_def, laplaceSpaceConv1DRealKer_realToComplex, halfLineRLOp_def]

/-- Semigroup law for `halfLineRLOpComplex`: $I^{\alpha + \beta} = I^\alpha \circ I^\beta$ for
$\alpha, \beta > 0$. -/
theorem halfLineRLOpComplex_add {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    halfLineRLOpComplex (α + β) = (halfLineRLOpComplex α).comp (halfLineRLOpComplex β) :=
  LinearMap.ext fun u ↦ eq_of_laplaceSpaceTransform1DComplex_eq fun x hx ↦ by
    simp only [LinearMap.comp_apply, halfLineRLOpComplex_def,
      laplaceSpaceTransform1DComplex_convRealKer _ _ hx]
    rw [laplaceSpaceTransform1D_rlKernelElem1D (add_pos hα hβ) hx,
      laplaceSpaceTransform1D_rlKernelElem1D hα hx,
      laplaceSpaceTransform1D_rlKernelElem1D hβ hx]
    have hpow : (1 / x ^ (α + β) : ℝ) = (1 / x ^ α) * (1 / x ^ β) := by
      rw [Real.rpow_add hx, div_mul_div_comm, one_mul]
    rw [hpow, Complex.ofReal_mul, mul_assoc]

/-- Complex local $L^1(0, T)$ seminorm $\|u\|_{L^1(0, T), \mathbb{C}} =
\int_0^T \|u(s)\|\,\mathrm{d}s$ on `LaplaceSpace1DComplex`. -/
noncomputable def laplaceL1Seminorm1DComplex (T : ℝ) (u : LaplaceSpace1DComplex) : ℝ :=
  ∫ s in Ioo 0 T, ‖(u.1 : ℝ → ℂ) s‖

/-- Evaluation formula for `laplaceL1Seminorm1DComplex`. -/
@[simp, grind =] theorem laplaceL1Seminorm1DComplex_apply (T : ℝ) (u : LaplaceSpace1DComplex) :
    laplaceL1Seminorm1DComplex T u = ∫ s in Ioo 0 T, ‖(u.1 : ℝ → ℂ) s‖ := by rfl

/-- `laplaceL1Seminorm1DComplex` equals `laplaceL1Seminorm1D` on real-valued functions. -/
theorem laplaceL1Seminorm1DComplex_realToComplex (T : ℝ) (g : LaplaceSpace1D) :
    laplaceL1Seminorm1DComplex T (laplace1DRealToComplex g) = laplaceL1Seminorm1D T g := by
  rw [laplaceL1Seminorm1DComplex_apply, laplaceL1Seminorm1D_apply]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self
    (coeFn_laplace1DRealToComplex g)] with s hs
  rw [hs, Complex.norm_real, Real.norm_eq_abs]

private lemma laplaceL1Seminorm1DComplex_nonneg (T : ℝ) (u : LaplaceSpace1DComplex) :
    0 ≤ laplaceL1Seminorm1DComplex T u :=
  integral_nonneg fun _ ↦ norm_nonneg _

private lemma laplaceL1Seminorm1DComplex_add_le {T : ℝ} (hT : 0 < T)
    (u v : LaplaceSpace1DComplex) :
    laplaceL1Seminorm1DComplex T (u + v) ≤
      laplaceL1Seminorm1DComplex T u + laplaceL1Seminorm1DComplex T v := by
  rw [laplaceL1Seminorm1DComplex_apply, laplaceL1Seminorm1DComplex_apply,
    laplaceL1Seminorm1DComplex_apply,
    ← integral_add ((u.2.integrableOn_Ioo hT).norm) ((v.2.integrableOn_Ioo hT).norm)]
  refine integral_mono_ae ((u + v).2.integrableOn_Ioo hT).norm
    (((u.2.integrableOn_Ioo hT).norm).add ((v.2.integrableOn_Ioo hT).norm)) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self
    (coeFn_laplace1DComplex_add u v)] with s hs
  rw [hs]
  exact norm_add_le _ _

private lemma laplaceL1Seminorm1DComplex_smul (T : ℝ) (c : ℂ) (u : LaplaceSpace1DComplex) :
    laplaceL1Seminorm1DComplex T (c • u) = ‖c‖ * laplaceL1Seminorm1DComplex T u := by
  rw [laplaceL1Seminorm1DComplex_apply, laplaceL1Seminorm1DComplex_apply, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self
    (coeFn_laplace1DComplex_smul c u)] with s hs
  rw [hs, norm_mul]

private lemma laplaceL1Seminorm1D_re_le {T : ℝ} (hT : 0 < T) (u : LaplaceSpace1DComplex) :
    laplaceL1Seminorm1D T (laplace1DComplexRe u) ≤ laplaceL1Seminorm1DComplex T u := by
  rw [laplaceL1Seminorm1D_apply, laplaceL1Seminorm1DComplex_apply]
  refine integral_mono_ae
    ((mem_laplaceSpace1D_iff.mp (laplace1DComplexRe u).2).integrableOn_Ioo hT).norm
    (u.2.integrableOn_Ioo hT).norm ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self
    (coeFn_laplace1DComplexRe u)] with s hs
  rw [hs]
  exact Complex.abs_re_le_norm _

private lemma laplaceL1Seminorm1D_im_le {T : ℝ} (hT : 0 < T) (u : LaplaceSpace1DComplex) :
    laplaceL1Seminorm1D T (laplace1DComplexIm u) ≤ laplaceL1Seminorm1DComplex T u := by
  rw [laplaceL1Seminorm1D_apply, laplaceL1Seminorm1DComplex_apply]
  refine integral_mono_ae
    ((mem_laplaceSpace1D_iff.mp (laplace1DComplexIm u).2).integrableOn_Ioo hT).norm
    (u.2.integrableOn_Ioo hT).norm ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self
    (coeFn_laplace1DComplexIm u)] with s hs
  rw [hs]
  exact Complex.abs_im_le_norm _

/-- Local $\mathrm{L}^1$-continuity of a $\mathbb{C}$-linear operator
$L : \mathcal{L}((0, \infty), \mathbb{C}) \to \mathcal{L}((0, \infty), \mathbb{C})$. -/
def IsLocallyL1Continuous1DComplex
    (L : LaplaceSpace1DComplex →ₗ[ℂ] LaplaceSpace1DComplex) : Prop :=
  ∀ T > 0, ∀ ε > 0, ∃ δ > 0, ∀ f₁ f₂ : LaplaceSpace1DComplex,
    laplaceL1Seminorm1DComplex T (f₁ - f₂) < δ →
      laplaceL1Seminorm1DComplex T (L f₁ - L f₂) < ε

/-- Real-preserving `IsLocallyL1Continuous1DComplex` operators restrict to
`IsLocallyL1Continuous1D` on `LaplaceSpace1D`. -/
theorem isLocallyL1Continuous1D_realRestriction
    (L : LaplaceSpace1DComplex →ₗ[ℂ] LaplaceSpace1DComplex)
    (hL : IsLocallyL1Continuous1DComplex L)
    (hreal : ∀ g : LaplaceSpace1D, IsLaplace1DComplexReal (L (laplace1DRealToComplex g))) :
    IsLocallyL1Continuous1D (laplace1DComplexRe.comp
      ((L.restrictScalars ℝ).comp laplace1DRealToComplex)) := by
  rw [isLocallyL1Continuous1D_iff]
  intro T hT ε hε
  obtain ⟨δ, hδ, hL_δ⟩ := hL T hT ε hε
  refine ⟨δ, hδ, fun g₁ g₂ hg ↦ ?_⟩
  have hreal_diff : IsLaplace1DComplexReal (L (laplace1DRealToComplex (g₁ - g₂))) :=
    hreal (g₁ - g₂)
  have heq : laplace1DRealToComplex (laplace1DComplexRe (L (laplace1DRealToComplex (g₁ - g₂)))) =
      L (laplace1DRealToComplex g₁) - L (laplace1DRealToComplex g₂) := by
    rw [← eq_realToComplex_re_of_isLaplace1DComplexReal hreal_diff, map_sub, map_sub]
  rw [← map_sub, ← laplaceL1Seminorm1DComplex_realToComplex T]
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply]
  rw [heq]
  refine hL_δ (laplace1DRealToComplex g₁) (laplace1DRealToComplex g₂) ?_
  rw [← map_sub, laplaceL1Seminorm1DComplex_realToComplex T]
  exact hg

/-- Every real-kernel convolution operator `laplaceSpaceConv1DRealKer K` is locally
$\mathrm{L}^1$-continuous on `LaplaceSpace1DComplex`. -/
theorem isLocallyL1Continuous1DComplex_convRealKer (K : LaplaceSpace1D) :
    IsLocallyL1Continuous1DComplex (laplaceSpaceConv1DRealKer K) := by
  intro T hT ε hε
  let M : ℝ := 2 * laplaceL1Seminorm1D T K + 1
  have hM_pos : 0 < M := by positivity [laplaceL1Seminorm1D_nonneg T K]
  refine ⟨ε / M, div_pos hε hM_pos, fun f₁ f₂ hlt ↦ ?_⟩
  rw [← map_sub]
  let f := f₁ - f₂
  have hbound : laplaceL1Seminorm1DComplex T (laplaceSpaceConv1DRealKer K f) ≤
      (2 * laplaceL1Seminorm1D T K) * laplaceL1Seminorm1DComplex T f := by
    rw [laplaceSpaceConv1DRealKer_apply]
    refine (laplaceL1Seminorm1DComplex_add_le hT _ _).trans ?_
    rw [laplaceL1Seminorm1DComplex_smul, Complex.norm_I, one_mul,
      laplaceL1Seminorm1DComplex_realToComplex, laplaceL1Seminorm1DComplex_realToComplex]
    have h1 := laplaceL1Seminorm1D_conv_le hT K (laplace1DComplexRe f)
    have h2 := laplaceL1Seminorm1D_conv_le hT K (laplace1DComplexIm f)
    have hK_nn := laplaceL1Seminorm1D_nonneg T K
    have hre := mul_le_mul_of_nonneg_left (laplaceL1Seminorm1D_re_le hT f) hK_nn
    have him := mul_le_mul_of_nonneg_left (laplaceL1Seminorm1D_im_le hT f) hK_nn
    linarith
  have hf_nn := laplaceL1Seminorm1DComplex_nonneg T f
  calc laplaceL1Seminorm1DComplex T (laplaceSpaceConv1DRealKer K f)
      ≤ (2 * laplaceL1Seminorm1D T K) * laplaceL1Seminorm1DComplex T f := hbound
    _ ≤ M * laplaceL1Seminorm1DComplex T f :=
      mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) hf_nn
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hlt hM_pos
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

/-- `halfLineRLOpComplex α` is locally $\mathrm{L}^1$-continuous for every
$\alpha \in \mathbb{R}$. -/
theorem isLocallyL1Continuous1DComplex_halfLineRLOpComplex (α : ℝ) :
    IsLocallyL1Continuous1DComplex (halfLineRLOpComplex α) :=
  isLocallyL1Continuous1DComplex_convRealKer (rlKernelElem1D α)

/-- **Complex Theorem 4.1 (`\label{th1}`, Remark 3.3)**: characterization of the complex 1D
Riemann–Liouville convolution operator family on $\mathcal{L}((0, \infty), \mathbb{C})$. -/
theorem halfLine_convolution_rl_characterization_complex {K : ℝ → LaplaceSpace1D}
    {J : ℝ → LaplaceSpace1DComplex →ₗ[ℂ] LaplaceSpace1DComplex}
    (hJ : ∀ α > 0, J α = laplaceSpaceConv1DRealKer (K α)) (hid : K 1 = laplaceConstOne1D)
    (hindex : ∀ α > 0, ∀ β > 0, J (α + β) = (J α).comp (J β))
    (hcont : ∀ x > 0, ∃ α₀ > 0,
      ContinuousWithinAt (fun α ↦ laplaceSpaceTransform1D (K α) x) (Ioi 0) α₀) :
    (∀ α > 0, K α = rlKernelElem1D α) ∧ (∀ α > 0, J α = halfLineRLOpComplex α) := by
  have hindex_real : ∀ α > 0, ∀ β > 0,
      laplaceSpaceConv1D (K (α + β)) =
        (laplaceSpaceConv1D (K α)).comp (laplaceSpaceConv1D (K β)) := by
    intro α hα β hβ
    refine LinearMap.ext fun g ↦ laplace1DRealToComplex_injective ?_
    have hcomp := congrArg (fun T ↦ T (laplace1DRealToComplex g)) (hindex α hα β hβ)
    rw [hJ (α + β) (add_pos hα hβ), hJ α hα, hJ β hβ] at hcomp
    simpa [LinearMap.comp_apply] using hcomp
  have hK := (halfLine_convolution_rl_characterization (fun _ _ ↦ rfl) hid hindex_real hcont).1
  refine ⟨hK, fun α hα ↦ ?_⟩
  rw [hJ α hα, hK α hα, halfLineRLOpComplex_def]

/-- **Complex Theorem 4.2 (`\label{th1_cor33}`, Remark 3.3)**: general characterization of
locally $L^1$-continuous, real-preserving $\mathbb{C}$-linear semigroups on
$\mathcal{L}((0, \infty), \mathbb{C})$. -/
theorem halfLine_general_rl_characterization_complex
    {J : ℝ → LaplaceSpace1DComplex →ₗ[ℂ] LaplaceSpace1DComplex}
    (hcont_L1 : ∀ α > 0, IsLocallyL1Continuous1DComplex (J α))
    (hreal : ∀ α > 0, ∀ g : LaplaceSpace1D, IsLaplace1DComplexReal (J α (laplace1DRealToComplex g)))
    (hid : J 1 = halfLineRLOpComplex 1)
    (hindex : ∀ α > 0, ∀ β > 0, J (α + β) = (J α).comp (J β))
    (hcont : ∀ x > 0, ∃ α₀ > 0, ContinuousWithinAt
      (fun α ↦ laplaceSpaceTransform1DComplex (J α laplaceConstOne1DComplex) x) (Ioi 0) α₀) :
    ∀ α > 0, J α = halfLineRLOpComplex α := by
  let R : ℝ → LaplaceSpace1D →ₗ[ℝ] LaplaceSpace1D := fun α ↦
    laplace1DComplexRe.comp (((J α).restrictScalars ℝ).comp laplace1DRealToComplex)
  have hR_L1 : ∀ α > 0, IsLocallyL1Continuous1D (R α) :=
    fun α hα ↦ isLocallyL1Continuous1D_realRestriction (J α) (hcont_L1 α hα) (hreal α hα)
  have hR_id : R 1 = halfLineRLOp 1 := by
    refine LinearMap.ext fun g ↦ ?_
    simp [R, hid, halfLineRLOpComplex_realToComplex]
  have hR_idx : ∀ α > 0, ∀ β > 0, R (α + β) = (R α).comp (R β) := by
    intro α hα β hβ
    refine LinearMap.ext fun g ↦ ?_
    have hJβ := eq_realToComplex_re_of_isLaplace1DComplexReal (hreal β hβ g)
    change laplace1DComplexRe (J (α + β) (laplace1DRealToComplex g)) =
      laplace1DComplexRe (J α (laplace1DRealToComplex (R β g)))
    rw [hindex α hα β hβ, LinearMap.comp_apply, hJβ]; rfl
  have hR_cont : ∀ x > 0, ∃ α₀ > 0, ContinuousWithinAt
      (fun α ↦ laplaceSpaceTransform1D (R α laplaceConstOne1D) x) (Ioi 0) α₀ := by
    intro x hx
    obtain ⟨α₀, hα₀, hcx⟩ := hcont x hx
    refine ⟨α₀, hα₀, ?_⟩
    have hre : ContinuousWithinAt
        (fun α ↦ (laplaceSpaceTransform1DComplex (J α laplaceConstOne1DComplex) x).re)
        (Ioi 0) α₀ :=
      Complex.continuous_re.continuousAt.comp_continuousWithinAt hcx
    refine hre.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with α hα
      have hJα := eq_realToComplex_re_of_isLaplace1DComplexReal (hreal α hα laplaceConstOne1D)
      rw [laplaceConstOne1DComplex_def, hJα, laplaceSpaceTransform1DComplex_realToComplex _ hx,
        Complex.ofReal_re]; rfl
    · have hJα₀ := eq_realToComplex_re_of_isLaplace1DComplexReal (hreal α₀ hα₀ laplaceConstOne1D)
      rw [laplaceConstOne1DComplex_def, hJα₀, laplaceSpaceTransform1DComplex_realToComplex _ hx,
        Complex.ofReal_re]; rfl
  have hR_eq := halfLine_general_rl_characterization hR_L1 hR_id hR_idx hR_cont
  intro α hα
  refine LinearMap.ext fun f ↦ ?_
  have hintertwine : ∀ g : LaplaceSpace1D,
      J α (laplace1DRealToComplex g) = laplace1DRealToComplex (halfLineRLOp α g) := fun g ↦ by
    rw [eq_realToComplex_re_of_isLaplace1DComplexReal (hreal α hα g)]
    exact congrArg laplace1DRealToComplex (congrArg (fun T ↦ T g) (hR_eq α hα))
  conv_lhs => rw [← laplace1DRealToComplex_re_add_I_smul_im f]
  rw [map_add, map_smul, hintertwine, hintertwine, ← halfLineRLOpComplex_realToComplex,
    ← halfLineRLOpComplex_realToComplex, ← map_smul, ← map_add,
    laplace1DRealToComplex_re_add_I_smul_im]

/-- Joint intended-domain non-vacuity witness: `(rlKernelElem1D, halfLineRLOpComplex)` jointly
satisfies all hypotheses of `halfLine_convolution_rl_characterization_complex` (Complex Theorem 4.1)
and `halfLine_general_rl_characterization_complex` (Complex Theorem 4.2). -/
theorem complexLaplace1D_hypotheses_jointly_satisfied :
    (∀ α > 0, halfLineRLOpComplex α = laplaceSpaceConv1DRealKer (rlKernelElem1D α)) ∧
    rlKernelElem1D 1 = laplaceConstOne1D ∧
    (∀ α > 0, IsLocallyL1Continuous1DComplex (halfLineRLOpComplex α)) ∧
    (∀ α > 0, ∀ g : LaplaceSpace1D,
      IsLaplace1DComplexReal (halfLineRLOpComplex α (laplace1DRealToComplex g))) ∧
    halfLineRLOpComplex 1 = halfLineRLOpComplex 1 ∧
    (∀ α > 0, ∀ β > 0,
      halfLineRLOpComplex (α + β) =
        (halfLineRLOpComplex α).comp (halfLineRLOpComplex β)) ∧
    (∀ x > 0, ∃ α₀ > 0,
      ContinuousWithinAt (fun α ↦ laplaceSpaceTransform1D (rlKernelElem1D α) x) (Ioi 0) α₀) ∧
    (∀ x > 0, ∃ α₀ > 0, ContinuousWithinAt
      (fun α ↦ laplaceSpaceTransform1DComplex (halfLineRLOpComplex α laplaceConstOne1DComplex) x)
      (Ioi 0) α₀) := by
  refine ⟨fun _ _ ↦ rfl, rlKernelElem1D_one,
    fun α _ ↦ isLocallyL1Continuous1DComplex_halfLineRLOpComplex α,
    fun α _ g ↦ ?_, rfl, fun _ hα _ hβ ↦ halfLineRLOpComplex_add hα hβ,
    halfLineRLOp_satisfies_hypotheses.2.2.2.2.2.1, fun x hx ↦ ?_⟩
  · rw [halfLineRLOpComplex_realToComplex]
    exact isLaplace1DComplexReal_realToComplex _
  · obtain ⟨α₀, hα₀, hcont⟩ := halfLineRLOp_satisfies_hypotheses.2.2.2.2.2.2 x hx
    refine ⟨α₀, hα₀, (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt hcont).congr
      (fun α _ ↦ ?_) ?_⟩
    · rw [laplaceConstOne1DComplex_def, halfLineRLOpComplex_realToComplex,
        laplaceSpaceTransform1DComplex_realToComplex _ hx]; rfl
    · rw [laplaceConstOne1DComplex_def, halfLineRLOpComplex_realToComplex,
        laplaceSpaceTransform1DComplex_realToComplex _ hx]; rfl

end

end Papers.arxiv_2604_00714
