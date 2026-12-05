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
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.MeasureTheory.Function.AEEqFun
public import Papers.arxiv_2604_00714.LaplaceCharacterizationMultidim
public import Papers.arxiv_2604_00714.MultidimBoxKernel

/-!
# Complex-Valued Multidimensional Orthant Laplace Characterizations (Remark 3.3, Section 5)

Formalization of Remark 3.3 (`[Complex-valued functions]`, `formato_plano_sin_color.tex` lines
282–284) applied to Section 5 (Theorems 5.1, 5.2, and 5.4, lines 433–493) of *Characterizations
of fractional operators via integral transforms* (`arXiv:2604.00714v2`) by Daniel Cao Labora and
Marc Jornet, proved under standard Lean axioms.

Every $\mathbb{C}$-linear operator family on $\mathcal{L}((0, \infty)^n, \mathbb{C})$ preserving
real-valued functions reduces to its real restriction on `LaplaceSpace n`, yielding the complex
extensions `orthant_convolution_rl_characterization_v1_complex` (Theorem 5.1),
`orthant_convolution_rl_characterization_v2_complex` (Theorem 5.2), and
`orthant_general_rl_characterization_complex` (Theorem 5.4), plus a 2D joint non-vacuity witness.
-/

namespace Papers.arxiv_2604_00714

open MeasureTheory Set Filter Topology

public section

open scoped ENNReal Topology

/-! ### 1. Complex Multivariate Orthant Laplace Space `LaplaceSpaceComplex n` -/

private lemma sum_mul_comm {n : ℕ} (s x : Fin n → ℝ) : ∑ i, s i * x i = ∑ i, x i * s i :=
  Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Complex multivariate Laplace transformability on $(0, \infty)^n$:
$s \mapsto \mathrm{e}^{-\sum_i s_i x_i} f(s)$ is Bochner integrable on $(0, \infty)^n$ for all
$x \in (0, \infty)^n$. -/
def IsLaplaceTransformableComplex {n : ℕ} (f : (Fin n → ℝ) → ℂ) : Prop :=
  ∀ x ∈ posOrthant n, IntegrableOn (fun s ↦ Real.exp (-∑ i, s i * x i) • f s) (posOrthant n) volume

/-- Definitional equivalence for `IsLaplaceTransformableComplex`. -/
@[simp, grind =] theorem isLaplaceTransformableComplex_iff {n : ℕ} {f : (Fin n → ℝ) → ℂ} :
    IsLaplaceTransformableComplex f ↔
      ∀ x ∈ posOrthant n,
        IntegrableOn (fun s ↦ Real.exp (-∑ i, s i * x i) • f s) (posOrthant n) volume := by rfl

/-- Real-part transformability from `IsLaplaceTransformableComplex`. -/
theorem IsLaplaceTransformableComplex.re {n : ℕ} {f : (Fin n → ℝ) → ℂ}
    (hf : IsLaplaceTransformableComplex f) :
    IsLaplaceTransformable (fun s ↦ (f s).re) :=
  isLaplaceTransformable_iff.mpr fun x hx ↦ by
    rw [orthantLaplaceIntegrableAt_iff]
    refine IntegrableOn.congr_fun (Complex.reCLM.integrable_comp (hf x hx)) (fun s _ ↦ by
      rw [Complex.reCLM_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, sum_mul_comm])
      (measurableSet_posOrthant n)

/-- Imaginary-part transformability from `IsLaplaceTransformableComplex`. -/
theorem IsLaplaceTransformableComplex.im {n : ℕ} {f : (Fin n → ℝ) → ℂ}
    (hf : IsLaplaceTransformableComplex f) :
    IsLaplaceTransformable (fun s ↦ (f s).im) :=
  isLaplaceTransformable_iff.mpr fun x hx ↦ by
    rw [orthantLaplaceIntegrableAt_iff]
    refine IntegrableOn.congr_fun (Complex.imCLM.integrable_comp (hf x hx)) (fun s _ ↦ by
      rw [Complex.imCLM_apply, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, sum_mul_comm])
      (measurableSet_posOrthant n)

/-- Decomposition of `IsLaplaceTransformableComplex` into real and imaginary parts. -/
theorem isLaplaceTransformableComplex_iff_re_im {n : ℕ} {f : (Fin n → ℝ) → ℂ} :
    IsLaplaceTransformableComplex f ↔
      IsLaplaceTransformable (fun s ↦ (f s).re) ∧
        IsLaplaceTransformable (fun s ↦ (f s).im) := by
  refine ⟨fun hf ↦ ⟨hf.re, hf.im⟩, fun ⟨hre, him⟩ x hx ↦ ?_⟩
  have h1 := Complex.ofRealCLM.integrable_comp (isLaplaceTransformable_iff.mp hre x hx)
  have h2 := (Complex.ofRealCLM.integrable_comp
    (isLaplaceTransformable_iff.mp him x hx)).smul Complex.I
  refine IntegrableOn.congr_fun (h1.add h2) (fun s _ ↦ ?_) (measurableSet_posOrthant n)
  simp only [Pi.add_apply, Pi.smul_apply, Complex.ofRealCLM_apply,
    smul_eq_mul, Complex.real_smul, sum_mul_comm]
  apply Complex.ext <;> simp <;> ring

/-- Every complex Laplace-transformable function is Bochner integrable on `openBox 0 T` for
$T \in (0, \infty)^n$. -/
theorem IsLaplaceTransformableComplex.integrableOn_openBox {n : ℕ} {f : (Fin n → ℝ) → ℂ}
    (hf : IsLaplaceTransformableComplex f) {T : Fin n → ℝ} (hT : T ∈ posOrthant n) :
    IntegrableOn f (openBox 0 T) volume := by
  have h1 := Complex.ofRealCLM.integrable_comp (hf.re.integrableOn_openBox hT)
  have h2 := (Complex.ofRealCLM.integrable_comp (hf.im.integrableOn_openBox hT)).smul Complex.I
  refine IntegrableOn.congr_fun (h1.add h2) (fun s _ ↦ ?_) (measurableSet_openBox 0 T)
  simp only [Pi.add_apply, Pi.smul_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  rw [mul_comm Complex.I, Complex.re_add_im]

/-- Every complex Laplace-transformable function is a.e. strongly measurable on $(0, \infty)^n$. -/
theorem IsLaplaceTransformableComplex.aestronglyMeasurable {n : ℕ} {f : (Fin n → ℝ) → ℂ}
    (hf : IsLaplaceTransformableComplex f) :
    AEStronglyMeasurable f (volume.restrict (posOrthant n)) := by
  have h1 := Complex.continuous_ofReal.comp_aestronglyMeasurable hf.re.aestronglyMeasurable
  have h2 := (Complex.continuous_ofReal.comp_aestronglyMeasurable
    hf.im.aestronglyMeasurable).const_smul Complex.I
  refine (h1.add h2).congr (Eventually.of_forall fun s ↦ ?_)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_comm Complex.I, Complex.re_add_im]

/-- Invariance of `IsLaplaceTransformableComplex` under a.e. equality on $(0, \infty)^n$. -/
theorem IsLaplaceTransformableComplex.congr_ae {n : ℕ} {f g : (Fin n → ℝ) → ℂ}
    (hf : IsLaplaceTransformableComplex f) (hfg : f =ᵐ[volume.restrict (posOrthant n)] g) :
    IsLaplaceTransformableComplex g := fun x hx ↦
  (hf x hx).congr (hfg.mono fun _ hs ↦ by dsimp only; rw [hs])

/-- The zero function is complex Laplace-transformable on $(0, \infty)^n$. -/
theorem isLaplaceTransformableComplex_zero {n : ℕ} :
    IsLaplaceTransformableComplex (0 : (Fin n → ℝ) → ℂ) :=
  isLaplaceTransformableComplex_iff_re_im.mpr ⟨by simp, by simp⟩

/-- Closure of `IsLaplaceTransformableComplex` under addition. -/
theorem IsLaplaceTransformableComplex.add {n : ℕ} {f g : (Fin n → ℝ) → ℂ}
    (hf : IsLaplaceTransformableComplex f) (hg : IsLaplaceTransformableComplex g) :
    IsLaplaceTransformableComplex (f + g) := fun x hx ↦
  IntegrableOn.congr_fun ((hf x hx).add (hg x hx)) (fun _ _ ↦ by simp [smul_add])
    (measurableSet_posOrthant n)

/-- Closure of `IsLaplaceTransformableComplex` under complex scalar multiplication. -/
theorem IsLaplaceTransformableComplex.smul {n : ℕ} (c : ℂ) {f : (Fin n → ℝ) → ℂ}
    (hf : IsLaplaceTransformableComplex f) : IsLaplaceTransformableComplex (c • f) := fun x hx ↦ by
  refine IntegrableOn.congr_fun ((hf x hx).smul c) (fun s _ ↦ ?_) (measurableSet_posOrthant n)
  simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  ring

/-- Complex vector space $\mathcal{L}((0, \infty)^n, \mathbb{C})$ modulo a.e. equality on
$(0, \infty)^n$. -/
noncomputable def LaplaceSpaceComplex (n : ℕ) :
    Submodule ℂ ((Fin n → ℝ) →ₘ[volume.restrict (posOrthant n)] ℂ) where
  carrier := {u | IsLaplaceTransformableComplex u}
  zero_mem' := isLaplaceTransformableComplex_zero.congr_ae AEEqFun.coeFn_zero.symm
  add_mem' {u v} hu hv := (hu.add hv).congr_ae (AEEqFun.coeFn_add u v).symm
  smul_mem' c {u} hu := (hu.smul c).congr_ae (AEEqFun.coeFn_smul c u).symm

/-- Membership in `LaplaceSpaceComplex n` is characterized by `IsLaplaceTransformableComplex`. -/
@[simp, grind =] theorem mem_laplaceSpaceComplex_iff {n : ℕ}
    {u : (Fin n → ℝ) →ₘ[volume.restrict (posOrthant n)] ℂ} :
    u ∈ LaplaceSpaceComplex n ↔ IsLaplaceTransformableComplex u := by rfl

/-- Constructor lifting a complex Laplace-transformable function to `LaplaceSpaceComplex n`. -/
noncomputable def mkLaplaceSpaceComplex {n : ℕ} (f : (Fin n → ℝ) → ℂ)
    (hf : IsLaplaceTransformableComplex f) : LaplaceSpaceComplex n :=
  ⟨AEEqFun.mk f hf.aestronglyMeasurable,
    hf.congr_ae (AEEqFun.coeFn_mk f hf.aestronglyMeasurable).symm⟩

/-- Almost-everywhere agreement on $(0, \infty)^n$ for `mkLaplaceSpaceComplex`. -/
theorem coeFn_mkLaplaceSpaceComplex {n : ℕ} (f : (Fin n → ℝ) → ℂ)
    (hf : IsLaplaceTransformableComplex f) :
    ((mkLaplaceSpaceComplex f hf).1 : (Fin n → ℝ) → ℂ) =ᵐ[volume.restrict (posOrthant n)] f :=
  AEEqFun.coeFn_mk f hf.aestronglyMeasurable

/-- Extensionality on `LaplaceSpaceComplex n` via a.e. equality on $(0, \infty)^n$. -/
theorem laplaceSpaceComplex_ext_iff {n : ℕ} {u v : LaplaceSpaceComplex n} :
    u = v ↔ (u.1 : (Fin n → ℝ) → ℂ) =ᵐ[volume.restrict (posOrthant n)] (v.1 : (Fin n → ℝ) → ℂ) :=
  Subtype.ext_iff.trans AEEqFun.ext_iff

private lemma coeFn_laplace_zero {n : ℕ} :
    ((0 : LaplaceSpace n) : (Fin n → ℝ) → ℝ) =ᵐ[volume.restrict (posOrthant n)] 0 := by
  change ((0 : (Fin n → ℝ) →ₘ[volume.restrict (posOrthant n)] ℝ) : (Fin n → ℝ) → ℝ) =ᵐ[_] 0
  exact AEEqFun.coeFn_zero

private lemma coeFn_laplace_add {n : ℕ} (u v : LaplaceSpace n) :
    ((u + v : LaplaceSpace n) : (Fin n → ℝ) → ℝ) =ᵐ[volume.restrict (posOrthant n)]
      fun s ↦ (u : (Fin n → ℝ) → ℝ) s + (v : (Fin n → ℝ) → ℝ) s := by
  change ((u.1 + v.1 : (Fin n → ℝ) →ₘ[volume.restrict (posOrthant n)] ℝ) :
    (Fin n → ℝ) → ℝ) =ᵐ[_] _
  exact AEEqFun.coeFn_add u.1 v.1

private lemma coeFn_laplace_smul {n : ℕ} (c : ℝ) (u : LaplaceSpace n) :
    ((c • u : LaplaceSpace n) : (Fin n → ℝ) → ℝ) =ᵐ[volume.restrict (posOrthant n)]
      fun s ↦ c * (u : (Fin n → ℝ) → ℝ) s := by
  change ((c • u.1 : (Fin n → ℝ) →ₘ[volume.restrict (posOrthant n)] ℝ) :
    (Fin n → ℝ) → ℝ) =ᵐ[_] _
  exact AEEqFun.coeFn_smul c u.1

private lemma coeFn_laplace_sub {n : ℕ} (u v : LaplaceSpace n) :
    ((u - v : LaplaceSpace n) : (Fin n → ℝ) → ℝ) =ᵐ[volume.restrict (posOrthant n)]
      fun s ↦ (u : (Fin n → ℝ) → ℝ) s - (v : (Fin n → ℝ) → ℝ) s := by
  change ((u.1 - v.1 : (Fin n → ℝ) →ₘ[volume.restrict (posOrthant n)] ℝ) :
    (Fin n → ℝ) → ℝ) =ᵐ[_] _
  exact AEEqFun.coeFn_sub u.1 v.1

private lemma coeFn_laplaceComplex_add {n : ℕ} (u v : LaplaceSpaceComplex n) :
    ((u + v : LaplaceSpaceComplex n).1 : (Fin n → ℝ) → ℂ) =ᵐ[volume.restrict (posOrthant n)]
      fun s ↦ (u.1 : (Fin n → ℝ) → ℂ) s + (v.1 : (Fin n → ℝ) → ℂ) s := by
  rw [Submodule.coe_add]; exact AEEqFun.coeFn_add u.1 v.1

private lemma coeFn_laplaceComplex_smul {n : ℕ} (c : ℂ) (u : LaplaceSpaceComplex n) :
    ((c • u : LaplaceSpaceComplex n).1 : (Fin n → ℝ) → ℂ) =ᵐ[volume.restrict (posOrthant n)]
      fun s ↦ c * (u.1 : (Fin n → ℝ) → ℂ) s := by
  rw [Submodule.coe_smul]; exact AEEqFun.coeFn_smul c u.1

private lemma coeFn_laplaceComplex_rsmul {n : ℕ} (c : ℝ) (u : LaplaceSpaceComplex n) :
    ((c • u : LaplaceSpaceComplex n).1 : (Fin n → ℝ) → ℂ) =ᵐ[volume.restrict (posOrthant n)]
      fun s ↦ (c : ℂ) * (u.1 : (Fin n → ℝ) → ℂ) s := by
  change ((c • u.1 : (Fin n → ℝ) →ₘ[volume.restrict (posOrthant n)] ℂ) :
    (Fin n → ℝ) → ℂ) =ᵐ[_] _
  filter_upwards [AEEqFun.coeFn_smul c u.1] with s hs
  rw [hs, Pi.smul_apply, Complex.real_smul]

/-! ### 2. Real/Imaginary Projections, Real-to-Complex Embedding, and Complex Laplace Transform -/

/-- Real-part projection `LaplaceSpaceComplex n →ₗ[ℝ] LaplaceSpace n`. -/
noncomputable def laplaceComplexRe {n : ℕ} : LaplaceSpaceComplex n →ₗ[ℝ] LaplaceSpace n where
  toFun u := mkLaplaceSpace (fun s ↦ ((u.1 : (Fin n → ℝ) → ℂ) s).re)
    (mem_laplaceSpaceComplex_iff.mp u.2).re
  map_add' u v := by
    rw [laplaceSpace_ext_iff]
    let a := mkLaplaceSpace (fun s ↦ ((u.1 : (Fin n → ℝ) → ℂ) s).re)
      (mem_laplaceSpaceComplex_iff.mp u.2).re
    let b := mkLaplaceSpace (fun s ↦ ((v.1 : (Fin n → ℝ) → ℂ) s).re)
      (mem_laplaceSpaceComplex_iff.mp v.2).re
    filter_upwards [coeFn_mkLaplaceSpace _ (mem_laplaceSpaceComplex_iff.mp (u + v).2).re,
      coeFn_mkLaplaceSpace _ (mem_laplaceSpaceComplex_iff.mp u.2).re,
      coeFn_mkLaplaceSpace _ (mem_laplaceSpaceComplex_iff.mp v.2).re,
      coeFn_laplaceComplex_add u v, coeFn_laplace_add a b] with s h1 h2 h3 h4 h5
    change _ = ((a + b : LaplaceSpace n) : (Fin n → ℝ) → ℝ) s
    rw [h1, h4, Complex.add_re, h5, h2, h3]
  map_smul' c u := by
    rw [laplaceSpace_ext_iff]
    let a := mkLaplaceSpace (fun s ↦ ((u.1 : (Fin n → ℝ) → ℂ) s).re)
      (mem_laplaceSpaceComplex_iff.mp u.2).re
    filter_upwards [coeFn_mkLaplaceSpace _ (mem_laplaceSpaceComplex_iff.mp (c • u).2).re,
      coeFn_mkLaplaceSpace _ (mem_laplaceSpaceComplex_iff.mp u.2).re,
      coeFn_laplaceComplex_rsmul c u, coeFn_laplace_smul c a] with s h1 h2 h3 h4
    change _ = ((c • a : LaplaceSpace n) : (Fin n → ℝ) → ℝ) s
    rw [h1, h3, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, h4, h2]

/-- Imaginary-part projection `LaplaceSpaceComplex n →ₗ[ℝ] LaplaceSpace n`. -/
noncomputable def laplaceComplexIm {n : ℕ} : LaplaceSpaceComplex n →ₗ[ℝ] LaplaceSpace n where
  toFun u := mkLaplaceSpace (fun s ↦ ((u.1 : (Fin n → ℝ) → ℂ) s).im)
    (mem_laplaceSpaceComplex_iff.mp u.2).im
  map_add' u v := by
    rw [laplaceSpace_ext_iff]
    let a := mkLaplaceSpace (fun s ↦ ((u.1 : (Fin n → ℝ) → ℂ) s).im)
      (mem_laplaceSpaceComplex_iff.mp u.2).im
    let b := mkLaplaceSpace (fun s ↦ ((v.1 : (Fin n → ℝ) → ℂ) s).im)
      (mem_laplaceSpaceComplex_iff.mp v.2).im
    filter_upwards [coeFn_mkLaplaceSpace _ (mem_laplaceSpaceComplex_iff.mp (u + v).2).im,
      coeFn_mkLaplaceSpace _ (mem_laplaceSpaceComplex_iff.mp u.2).im,
      coeFn_mkLaplaceSpace _ (mem_laplaceSpaceComplex_iff.mp v.2).im,
      coeFn_laplaceComplex_add u v, coeFn_laplace_add a b] with s h1 h2 h3 h4 h5
    change _ = ((a + b : LaplaceSpace n) : (Fin n → ℝ) → ℝ) s
    rw [h1, h4, Complex.add_im, h5, h2, h3]
  map_smul' c u := by
    rw [laplaceSpace_ext_iff]
    let a := mkLaplaceSpace (fun s ↦ ((u.1 : (Fin n → ℝ) → ℂ) s).im)
      (mem_laplaceSpaceComplex_iff.mp u.2).im
    filter_upwards [coeFn_mkLaplaceSpace _ (mem_laplaceSpaceComplex_iff.mp (c • u).2).im,
      coeFn_mkLaplaceSpace _ (mem_laplaceSpaceComplex_iff.mp u.2).im,
      coeFn_laplaceComplex_rsmul c u, coeFn_laplace_smul c a] with s h1 h2 h3 h4
    change _ = ((c • a : LaplaceSpace n) : (Fin n → ℝ) → ℝ) s
    rw [h1, h3, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, h4, h2]

/-- Real-to-complex embedding `LaplaceSpace n →ₗ[ℝ] LaplaceSpaceComplex n`. -/
noncomputable def laplaceRealToComplex {n : ℕ} : LaplaceSpace n →ₗ[ℝ] LaplaceSpaceComplex n where
  toFun g := mkLaplaceSpaceComplex (fun s ↦ ((g : (Fin n → ℝ) → ℝ) s : ℂ))
    (isLaplaceTransformableComplex_iff_re_im.mpr
      ⟨by simpa using mem_laplaceSpace_iff.mp g.2, by simp⟩)
  map_add' g₁ g₂ := by
    rw [laplaceSpaceComplex_ext_iff]
    let a := mkLaplaceSpaceComplex (fun s ↦ ((g₁ : (Fin n → ℝ) → ℝ) s : ℂ))
      (isLaplaceTransformableComplex_iff_re_im.mpr
        ⟨by simpa using mem_laplaceSpace_iff.mp g₁.2, by simp⟩)
    let b := mkLaplaceSpaceComplex (fun s ↦ ((g₂ : (Fin n → ℝ) → ℝ) s : ℂ))
      (isLaplaceTransformableComplex_iff_re_im.mpr
        ⟨by simpa using mem_laplaceSpace_iff.mp g₂.2, by simp⟩)
    filter_upwards [coeFn_mkLaplaceSpaceComplex (fun s ↦ (((g₁ + g₂ : LaplaceSpace n) :
        (Fin n → ℝ) → ℝ) s : ℂ)) _,
      coeFn_mkLaplaceSpaceComplex (fun s ↦ ((g₁ : (Fin n → ℝ) → ℝ) s : ℂ)) _,
      coeFn_mkLaplaceSpaceComplex (fun s ↦ ((g₂ : (Fin n → ℝ) → ℝ) s : ℂ)) _,
      coeFn_laplace_add g₁ g₂, coeFn_laplaceComplex_add a b] with s h1 h2 h3 h4 h5
    change _ = ((a + b : LaplaceSpaceComplex n).1 : (Fin n → ℝ) → ℂ) s
    rw [h1, h4, Complex.ofReal_add, h5, h2, h3]
  map_smul' c g := by
    rw [laplaceSpaceComplex_ext_iff]
    let a := mkLaplaceSpaceComplex (fun s ↦ ((g : (Fin n → ℝ) → ℝ) s : ℂ))
      (isLaplaceTransformableComplex_iff_re_im.mpr
        ⟨by simpa using mem_laplaceSpace_iff.mp g.2, by simp⟩)
    filter_upwards [coeFn_mkLaplaceSpaceComplex (fun s ↦ (((c • g : LaplaceSpace n) :
        (Fin n → ℝ) → ℝ) s : ℂ)) _,
      coeFn_mkLaplaceSpaceComplex (fun s ↦ ((g : (Fin n → ℝ) → ℝ) s : ℂ)) _,
      coeFn_laplace_smul c g, coeFn_laplaceComplex_rsmul c a] with s h1 h2 h3 h4
    change _ = ((c • a : LaplaceSpaceComplex n).1 : (Fin n → ℝ) → ℂ) s
    rw [h1, h3, Complex.ofReal_mul, h4, h2]

/-- Almost-everywhere evaluation of `laplaceComplexRe`. -/
theorem coeFn_laplaceComplexRe {n : ℕ} (u : LaplaceSpaceComplex n) :
    ((laplaceComplexRe u : LaplaceSpace n) : (Fin n → ℝ) → ℝ) =ᵐ[volume.restrict (posOrthant n)]
      fun s ↦ ((u.1 : (Fin n → ℝ) → ℂ) s).re := by
  dsimp only [laplaceComplexRe, LinearMap.coe_mk, AddHom.coe_mk]; exact coeFn_mkLaplaceSpace _ _

/-- Almost-everywhere evaluation of `laplaceComplexIm`. -/
theorem coeFn_laplaceComplexIm {n : ℕ} (u : LaplaceSpaceComplex n) :
    ((laplaceComplexIm u : LaplaceSpace n) : (Fin n → ℝ) → ℝ) =ᵐ[volume.restrict (posOrthant n)]
      fun s ↦ ((u.1 : (Fin n → ℝ) → ℂ) s).im := by
  dsimp only [laplaceComplexIm, LinearMap.coe_mk, AddHom.coe_mk]; exact coeFn_mkLaplaceSpace _ _

/-- Almost-everywhere evaluation of `laplaceRealToComplex`. -/
theorem coeFn_laplaceRealToComplex {n : ℕ} (g : LaplaceSpace n) :
    ((laplaceRealToComplex g).1 : (Fin n → ℝ) → ℂ) =ᵐ[volume.restrict (posOrthant n)]
      fun s ↦ ((g : (Fin n → ℝ) → ℝ) s : ℂ) := by
  dsimp only [laplaceRealToComplex, LinearMap.coe_mk, AddHom.coe_mk]
  exact coeFn_mkLaplaceSpaceComplex _ _

/-- `laplaceComplexRe` is left inverse to `laplaceRealToComplex`. -/
@[simp, grind =] theorem laplaceComplexRe_realToComplex {n : ℕ} (g : LaplaceSpace n) :
    laplaceComplexRe (laplaceRealToComplex g) = g := by
  rw [laplaceSpace_ext_iff]
  filter_upwards [coeFn_laplaceComplexRe (laplaceRealToComplex g),
    coeFn_laplaceRealToComplex g] with s h1 h2
  rw [h1, h2, Complex.ofReal_re]

/-- `laplaceComplexIm` vanishes on `laplaceRealToComplex`. -/
@[simp, grind =] theorem laplaceComplexIm_realToComplex {n : ℕ} (g : LaplaceSpace n) :
    laplaceComplexIm (laplaceRealToComplex g) = 0 := by
  rw [laplaceSpace_ext_iff]
  filter_upwards [coeFn_laplaceComplexIm (laplaceRealToComplex g),
    coeFn_laplaceRealToComplex g, coeFn_laplace_zero] with s h1 h2 h0
  rw [h1, h2, Complex.ofReal_im]; exact h0.symm

/-- `laplaceRealToComplex` is injective. -/
theorem laplaceRealToComplex_injective {n : ℕ} :
    Function.Injective (laplaceRealToComplex (n := n)) :=
  fun _ _ h ↦ by simpa using congrArg laplaceComplexRe h

/-- Decomposition $u = \iota(\mathrm{Re}\,u) + \mathrm{i}\iota(\mathrm{Im}\,u)$ in
`LaplaceSpaceComplex n`. -/
theorem laplaceRealToComplex_re_add_I_smul_im {n : ℕ} (u : LaplaceSpaceComplex n) :
    laplaceRealToComplex (laplaceComplexRe u) +
      Complex.I • laplaceRealToComplex (laplaceComplexIm u) = u := by
  rw [laplaceSpaceComplex_ext_iff]
  let a := laplaceRealToComplex (laplaceComplexRe u)
  let b := laplaceRealToComplex (laplaceComplexIm u)
  filter_upwards [coeFn_laplaceComplex_add a (Complex.I • b),
    coeFn_laplaceComplex_smul Complex.I b,
    coeFn_laplaceRealToComplex (laplaceComplexRe u), coeFn_laplaceComplexRe u,
    coeFn_laplaceRealToComplex (laplaceComplexIm u), coeFn_laplaceComplexIm u]
    with s hadd hsmul hre1 hre2 him1 him2
  change ((a + Complex.I • b : LaplaceSpaceComplex n).1 : (Fin n → ℝ) → ℂ) s =
    (u.1 : (Fin n → ℝ) → ℂ) s
  rw [hadd, hsmul, hre1, him1, hre2, him2, mul_comm Complex.I, Complex.re_add_im]

private lemma laplaceComplexRe_smul {n : ℕ} (c : ℂ) (f : LaplaceSpaceComplex n) :
    laplaceComplexRe (c • f) = c.re • laplaceComplexRe f - c.im • laplaceComplexIm f := by
  rw [laplaceSpace_ext_iff]
  filter_upwards [coeFn_laplaceComplexRe (c • f), coeFn_laplaceComplex_smul c f,
    coeFn_laplace_sub (c.re • laplaceComplexRe f) (c.im • laplaceComplexIm f),
    coeFn_laplace_smul c.re (laplaceComplexRe f),
    coeFn_laplace_smul c.im (laplaceComplexIm f),
    coeFn_laplaceComplexRe f, coeFn_laplaceComplexIm f] with s h1 h2 h3 h4 h5 h6 h7
  rw [h1, h2, Complex.mul_re, h3, h4, h5, h6, h7]

private lemma laplaceComplexIm_smul {n : ℕ} (c : ℂ) (f : LaplaceSpaceComplex n) :
    laplaceComplexIm (c • f) = c.im • laplaceComplexRe f + c.re • laplaceComplexIm f := by
  rw [laplaceSpace_ext_iff]
  filter_upwards [coeFn_laplaceComplexIm (c • f), coeFn_laplaceComplex_smul c f,
    coeFn_laplace_add (c.im • laplaceComplexRe f) (c.re • laplaceComplexIm f),
    coeFn_laplace_smul c.im (laplaceComplexRe f),
    coeFn_laplace_smul c.re (laplaceComplexIm f),
    coeFn_laplaceComplexRe f, coeFn_laplaceComplexIm f] with s h1 h2 h3 h4 h5 h6 h7
  rw [h1, h2, Complex.mul_im, h3, h4, h5, h6, h7, add_comm]

/-- Predicate asserting that $u \in \mathcal{L}((0, \infty)^n, \mathbb{C})$ is a.e. real-valued. -/
def IsLaplaceComplexReal {n : ℕ} (u : LaplaceSpaceComplex n) : Prop :=
  ∀ᵐ s ∂volume.restrict (posOrthant n), ((u.1 : (Fin n → ℝ) → ℂ) s).im = 0

/-- Characterization of `IsLaplaceComplexReal`. -/
@[simp, grind =] theorem isLaplaceComplexReal_iff {n : ℕ} (u : LaplaceSpaceComplex n) :
    IsLaplaceComplexReal u ↔
      ∀ᵐ s ∂volume.restrict (posOrthant n), ((u.1 : (Fin n → ℝ) → ℂ) s).im = 0 := by rfl

/-- Real-valued elements embedded via `laplaceRealToComplex` satisfy `IsLaplaceComplexReal`. -/
theorem isLaplaceComplexReal_realToComplex {n : ℕ} (g : LaplaceSpace n) :
    IsLaplaceComplexReal (laplaceRealToComplex g) := by
  filter_upwards [coeFn_laplaceRealToComplex g] with s hs
  rw [hs, Complex.ofReal_im]

/-- Every element satisfying `IsLaplaceComplexReal` equals `laplaceRealToComplex (Re u)`. -/
theorem eq_realToComplex_re_of_isLaplaceComplexReal {n : ℕ} {u : LaplaceSpaceComplex n}
    (hu : IsLaplaceComplexReal u) :
    u = laplaceRealToComplex (laplaceComplexRe u) := by
  have him : laplaceComplexIm u = 0 := by
    rw [laplaceSpace_ext_iff]
    filter_upwards [coeFn_laplaceComplexIm u, hu, coeFn_laplace_zero] with s h1 h2 h0
    rw [h1, h2]; exact h0.symm
  calc u = laplaceRealToComplex (laplaceComplexRe u) +
          Complex.I • laplaceRealToComplex (laplaceComplexIm u) :=
        (laplaceRealToComplex_re_add_I_smul_im u).symm
    _ = laplaceRealToComplex (laplaceComplexRe u) := by simp [him]

/-- Complex multivariate orthant Laplace transform on `LaplaceSpaceComplex n`. -/
noncomputable def laplaceSpaceTransformComplex {n : ℕ} (u : LaplaceSpaceComplex n)
    (x : Fin n → ℝ) : ℂ :=
  ∫ s in posOrthant n, Real.exp (-∑ i, s i * x i) • (u.1 : (Fin n → ℝ) → ℂ) s

/-- Evaluation formula for `laplaceSpaceTransformComplex`. -/
@[simp, grind =] theorem laplaceSpaceTransformComplex_apply {n : ℕ} (u : LaplaceSpaceComplex n)
    (x : Fin n → ℝ) :
    laplaceSpaceTransformComplex u x =
      ∫ s in posOrthant n, Real.exp (-∑ i, s i * x i) • (u.1 : (Fin n → ℝ) → ℂ) s := by rfl

/-- Real part of `laplaceSpaceTransformComplex` at $x \in (0, \infty)^n$. -/
theorem laplaceSpaceTransformComplex_re {n : ℕ} (u : LaplaceSpaceComplex n) {x : Fin n → ℝ}
    (hx : x ∈ posOrthant n) :
    (laplaceSpaceTransformComplex u x).re = laplaceSpaceTransform (laplaceComplexRe u) x := by
  have hcomp := Complex.reCLM.integral_comp_comm ((mem_laplaceSpaceComplex_iff.mp u.2) x hx)
  rw [laplaceSpaceTransformComplex_apply, ← Complex.reCLM_apply, ← hcomp,
    laplaceSpaceTransform_apply, orthantLaplace_congr_ae (coeFn_laplaceComplexRe u),
    orthantLaplace_apply]
  exact setIntegral_congr_fun (measurableSet_posOrthant n) fun s _ ↦ by
    rw [Complex.reCLM_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, sum_mul_comm]

/-- Imaginary part of `laplaceSpaceTransformComplex` at $x \in (0, \infty)^n$. -/
theorem laplaceSpaceTransformComplex_im {n : ℕ} (u : LaplaceSpaceComplex n) {x : Fin n → ℝ}
    (hx : x ∈ posOrthant n) :
    (laplaceSpaceTransformComplex u x).im = laplaceSpaceTransform (laplaceComplexIm u) x := by
  have hcomp := Complex.imCLM.integral_comp_comm ((mem_laplaceSpaceComplex_iff.mp u.2) x hx)
  rw [laplaceSpaceTransformComplex_apply, ← Complex.imCLM_apply, ← hcomp,
    laplaceSpaceTransform_apply, orthantLaplace_congr_ae (coeFn_laplaceComplexIm u),
    orthantLaplace_apply]
  exact setIntegral_congr_fun (measurableSet_posOrthant n) fun s _ ↦ by
    rw [Complex.imCLM_apply, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, sum_mul_comm]

/-- `laplaceSpaceTransformComplex` on `laplaceRealToComplex g` at $x \in (0, \infty)^n$. -/
theorem laplaceSpaceTransformComplex_realToComplex {n : ℕ} (g : LaplaceSpace n)
    {x : Fin n → ℝ} (hx : x ∈ posOrthant n) :
    laplaceSpaceTransformComplex (laplaceRealToComplex g) x = (laplaceSpaceTransform g x : ℂ) := by
  apply Complex.ext
  · rw [laplaceSpaceTransformComplex_re _ hx, laplaceComplexRe_realToComplex, Complex.ofReal_re]
  · rw [laplaceSpaceTransformComplex_im _ hx, laplaceComplexIm_realToComplex,
      laplaceSpaceTransform_zero, Complex.ofReal_im]

/-- **Complex Multivariate Lerch Uniqueness**: if $\widehat{u}(x) = \widehat{v}(x)$ for all
$x \in (0, \infty)^n$, then $u = v$ in `LaplaceSpaceComplex n`. -/
theorem eq_of_laplaceSpaceTransformComplex_eq {n : ℕ} {u v : LaplaceSpaceComplex n}
    (h : ∀ x ∈ posOrthant n, laplaceSpaceTransformComplex u x = laplaceSpaceTransformComplex v x) :
    u = v := by
  have hre : laplaceComplexRe u = laplaceComplexRe v :=
    eq_of_laplaceSpaceTransform_eq fun x hx ↦ by
      rw [← laplaceSpaceTransformComplex_re u hx, ← laplaceSpaceTransformComplex_re v hx, h x hx]
  have him : laplaceComplexIm u = laplaceComplexIm v :=
    eq_of_laplaceSpaceTransform_eq fun x hx ↦ by
      rw [← laplaceSpaceTransformComplex_im u hx, ← laplaceSpaceTransformComplex_im v hx, h x hx]
  rw [← laplaceRealToComplex_re_add_I_smul_im u, ← laplaceRealToComplex_re_add_I_smul_im v,
    hre, him]

/-- Constant function $1$ in `LaplaceSpaceComplex n`. -/
noncomputable def laplaceConstOneComplex (n : ℕ) : LaplaceSpaceComplex n :=
  laplaceRealToComplex (laplaceConstOne n)

/-- Unfolding formula for `laplaceConstOneComplex`. -/
theorem laplaceConstOneComplex_def (n : ℕ) :
    laplaceConstOneComplex n = laplaceRealToComplex (laplaceConstOne n) := by rfl

/-- Complex Laplace transform of `laplaceConstOneComplex n` at $x \in (0, \infty)^n$. -/
theorem laplaceSpaceTransformComplex_laplaceConstOneComplex {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ posOrthant n) :
    laplaceSpaceTransformComplex (laplaceConstOneComplex n) x =
      ((∏ i : Fin n, (x i)⁻¹ : ℝ) : ℂ) := by
  rw [laplaceConstOneComplex_def, laplaceSpaceTransformComplex_realToComplex _ hx,
    laplaceSpaceTransform_laplaceConstOne hx]

/-! ### 3. Real-Kernel Convolution and Complex Multidimensional RL Operator -/

private noncomputable def complexifyLaplaceOp {n : ℕ} :
    (LaplaceSpace n →ₗ[ℝ] LaplaceSpace n) →ₗ[ℝ]
      (LaplaceSpaceComplex n →ₗ[ℂ] LaplaceSpaceComplex n) where
  toFun L :=
    { toFun := fun f ↦
        laplaceRealToComplex (L (laplaceComplexRe f)) +
          Complex.I • laplaceRealToComplex (L (laplaceComplexIm f))
      map_add' := fun f₁ f₂ ↦ by simp only [map_add, smul_add]; abel
      map_smul' := fun c f ↦ by
        let u := laplaceRealToComplex (L (laplaceComplexRe f))
        let v := laplaceRealToComplex (L (laplaceComplexIm f))
        have hr : ∀ (r : ℝ) (w : LaplaceSpaceComplex n), r • w = (r : ℂ) • w :=
          fun r w ↦ (Complex.coe_smul r w).symm
        simp only [RingHom.id_apply, laplaceComplexRe_smul, laplaceComplexIm_smul,
          map_sub, map_add, map_smul]
        change (c.re • u - c.im • v) + Complex.I • (c.im • u + c.re • v) = c • (u + Complex.I • v)
        rw [hr c.re u, hr c.im v, hr c.im u, hr c.re v,
          smul_add, smul_add, smul_smul, smul_smul, smul_smul]
        have hcu : c • u = ((c.re : ℂ) + Complex.I * (c.im : ℂ)) • u := by
          congr 1; rw [mul_comm Complex.I, Complex.re_add_im]
        have hcv : (c * Complex.I) • v = (-(c.im : ℂ) + Complex.I * (c.re : ℂ)) • v := by
          congr 1; rw [← Complex.re_add_im c]; ring_nf; simp; ring
        rw [hcu, hcv, add_smul, add_smul, neg_smul]; abel }
  map_add' L₁ L₂ := LinearMap.ext fun f ↦ by
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add, smul_add]; abel
  map_smul' c L := LinearMap.ext fun f ↦ by
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, map_smul, RingHom.id_apply]
    rw [smul_add, smul_comm c Complex.I]

private lemma complexifyLaplaceOp_realToComplex {n : ℕ} (L : LaplaceSpace n →ₗ[ℝ] LaplaceSpace n)
    (g : LaplaceSpace n) :
    complexifyLaplaceOp L (laplaceRealToComplex g) = laplaceRealToComplex (L g) := by
  change laplaceRealToComplex (L (laplaceComplexRe (laplaceRealToComplex g))) +
    Complex.I • laplaceRealToComplex (L (laplaceComplexIm (laplaceRealToComplex g))) = _
  simp

private lemma complexifyLaplaceOp_comp {n : ℕ}
    (L₁ L₂ : LaplaceSpace n →ₗ[ℝ] LaplaceSpace n) :
    complexifyLaplaceOp (L₁.comp L₂) =
      (complexifyLaplaceOp L₁).comp (complexifyLaplaceOp L₂) :=
  LinearMap.ext fun f ↦ by
    change laplaceRealToComplex (L₁ (L₂ (laplaceComplexRe f))) +
        Complex.I • laplaceRealToComplex (L₁ (L₂ (laplaceComplexIm f))) =
      complexifyLaplaceOp L₁
        (laplaceRealToComplex (L₂ (laplaceComplexRe f)) +
          Complex.I • laplaceRealToComplex (L₂ (laplaceComplexIm f)))
    rw [map_add, map_smul, complexifyLaplaceOp_realToComplex, complexifyLaplaceOp_realToComplex]

/-- Bilinear real-kernel causal box convolution
`LaplaceSpace n →ₗ[ℝ] LaplaceSpaceComplex n →ₗ[ℂ] LaplaceSpaceComplex n`. -/
noncomputable def laplaceSpaceConvRealKer {n : ℕ} :
    LaplaceSpace n →ₗ[ℝ] LaplaceSpaceComplex n →ₗ[ℂ] LaplaceSpaceComplex n :=
  complexifyLaplaceOp.comp laplaceSpaceConv

/-- Decomposition formula for `laplaceSpaceConvRealKer`. -/
@[simp, grind =] theorem laplaceSpaceConvRealKer_apply {n : ℕ} (K : LaplaceSpace n)
    (f : LaplaceSpaceComplex n) :
    laplaceSpaceConvRealKer K f =
      laplaceRealToComplex (laplaceSpaceConv K (laplaceComplexRe f)) +
        Complex.I • laplaceRealToComplex (laplaceSpaceConv K (laplaceComplexIm f)) := by rfl

/-- Real-input restriction of `laplaceSpaceConvRealKer`. -/
theorem laplaceSpaceConvRealKer_realToComplex {n : ℕ} (K g : LaplaceSpace n) :
    laplaceSpaceConvRealKer K (laplaceRealToComplex g) =
      laplaceRealToComplex (laplaceSpaceConv K g) := by
  simp [laplaceSpaceConvRealKer_apply]

/-- Complex orthant Laplace transform of `laplaceSpaceConvRealKer K f` at $x \in (0, \infty)^n$. -/
theorem laplaceSpaceTransformComplex_convRealKer {n : ℕ} (K : LaplaceSpace n)
    (f : LaplaceSpaceComplex n) {x : Fin n → ℝ} (hx : x ∈ posOrthant n) :
    laplaceSpaceTransformComplex (laplaceSpaceConvRealKer K f) x =
      (laplaceSpaceTransform K x : ℂ) * laplaceSpaceTransformComplex f x := by
  apply Complex.ext
  · rw [laplaceSpaceTransformComplex_re _ hx, laplaceSpaceConvRealKer_apply, map_add,
      laplaceComplexRe_smul, Complex.I_re, Complex.I_im, zero_smul, one_smul,
      laplaceComplexIm_realToComplex, sub_zero, add_zero, laplaceComplexRe_realToComplex,
      laplaceSpaceTransform_laplaceSpaceConv K _ hx, ← laplaceSpaceTransformComplex_re f hx,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  · rw [laplaceSpaceTransformComplex_im _ hx, laplaceSpaceConvRealKer_apply, map_add,
      laplaceComplexIm_realToComplex, zero_add, laplaceComplexIm_smul, Complex.I_re,
      Complex.I_im, one_smul, zero_smul, add_zero, laplaceComplexRe_realToComplex,
      laplaceSpaceTransform_laplaceSpaceConv K _ hx, ← laplaceSpaceTransformComplex_im f hx,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

/-- Complex multidimensional unital Riemann–Liouville fractional integral operator
$I^\alpha : \mathcal{L}((0, \infty)^n, \mathbb{C}) \to \mathcal{L}((0, \infty)^n, \mathbb{C})$,
defined by complexifying `orthantRLOp α`. -/
noncomputable def orthantRLOpComplex {n : ℕ} (α : Fin n → ℝ) :
    LaplaceSpaceComplex n →ₗ[ℂ] LaplaceSpaceComplex n :=
  complexifyLaplaceOp (orthantRLOp α)

/-- Decomposition formula for `orthantRLOpComplex`. -/
@[simp, grind =] theorem orthantRLOpComplex_apply {n : ℕ} (α : Fin n → ℝ)
    (f : LaplaceSpaceComplex n) :
    orthantRLOpComplex α f =
      laplaceRealToComplex (orthantRLOp α (laplaceComplexRe f)) +
        Complex.I • laplaceRealToComplex (orthantRLOp α (laplaceComplexIm f)) := by rfl

/-- `orthantRLOpComplex` restricts to `orthantRLOp` on real-valued functions. -/
theorem orthantRLOpComplex_realToComplex {n : ℕ} (α : Fin n → ℝ) (g : LaplaceSpace n) :
    orthantRLOpComplex α (laplaceRealToComplex g) = laplaceRealToComplex (orthantRLOp α g) :=
  complexifyLaplaceOp_realToComplex (orthantRLOp α) g

/-- At the zero multi-order, `orthantRLOpComplex 0` is the identity on `LaplaceSpaceComplex n`. -/
@[simp] theorem orthantRLOpComplex_zero {n : ℕ} :
    orthantRLOpComplex (0 : Fin n → ℝ) = LinearMap.id :=
  LinearMap.ext fun f ↦ by simp [orthantRLOpComplex_apply, laplaceRealToComplex_re_add_I_smul_im]

/-- Multi-order semigroup law for `orthantRLOpComplex` on `nonnegOrthant n`. -/
theorem orthantRLOpComplex_add {n : ℕ} {α β : Fin n → ℝ}
    (hα : α ∈ nonnegOrthant n) (hβ : β ∈ nonnegOrthant n) :
    orthantRLOpComplex (α + β) = (orthantRLOpComplex α).comp (orthantRLOpComplex β) := by
  dsimp only [orthantRLOpComplex]
  rw [orthantRLOp_add hα hβ, complexifyLaplaceOp_comp]

/-- For `α ∈ posOrthant n`, `orthantRLOpComplex α` coincides with real-kernel convolution
`laplaceSpaceConvRealKer (rlKernelElem α hα)`. -/
theorem orthantRLOpComplex_eq_conv_of_mem_posOrthant {n : ℕ} {α : Fin n → ℝ}
    (hα : α ∈ posOrthant n) :
    orthantRLOpComplex α = laplaceSpaceConvRealKer (rlKernelElem α hα) := by
  change complexifyLaplaceOp (orthantRLOp α) = complexifyLaplaceOp (laplaceSpaceConv _)
  rw [orthantRLOp_eq_conv_of_mem_posOrthant hα]

/-! ### 4. Complex Local $\mathrm{L}^1((0, T))$ Seminorms and Local $\mathrm{L}^1$-Continuity -/

/-- Complex local $\mathrm{L}^1((0, T))$ seminorm $\int_{(0, T)} \|u(s)\|\,\mathrm{d}s$ on
`LaplaceSpaceComplex n`. -/
noncomputable def laplaceL1SeminormComplex {n : ℕ} (T : Fin n → ℝ)
    (u : LaplaceSpaceComplex n) : ℝ :=
  ∫ s in openBox 0 T, ‖(u.1 : (Fin n → ℝ) → ℂ) s‖

/-- Evaluation formula for `laplaceL1SeminormComplex`. -/
@[simp, grind =] theorem laplaceL1SeminormComplex_apply {n : ℕ} (T : Fin n → ℝ)
    (u : LaplaceSpaceComplex n) :
    laplaceL1SeminormComplex T u = ∫ s in openBox 0 T, ‖(u.1 : (Fin n → ℝ) → ℂ) s‖ := by rfl

/-- `laplaceL1SeminormComplex` equals `laplaceL1Seminorm` on real-valued functions. -/
theorem laplaceL1SeminormComplex_realToComplex {n : ℕ} (T : Fin n → ℝ)
    (g : LaplaceSpace n) :
    laplaceL1SeminormComplex T (laplaceRealToComplex g) = laplaceL1Seminorm T g := by
  rw [laplaceL1SeminormComplex_apply, laplaceL1Seminorm_apply]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (openBox_zero_subset_posOrthant T)
    (coeFn_laplaceRealToComplex g)] with s hs
  rw [hs, Complex.norm_real, Real.norm_eq_abs]

private lemma laplaceL1SeminormComplex_nonneg {n : ℕ} (T : Fin n → ℝ)
    (u : LaplaceSpaceComplex n) : 0 ≤ laplaceL1SeminormComplex T u :=
  integral_nonneg fun _ ↦ norm_nonneg _

private lemma laplaceL1SeminormComplex_add_le {n : ℕ} {T : Fin n → ℝ} (hT : T ∈ posOrthant n)
    (u v : LaplaceSpaceComplex n) :
    laplaceL1SeminormComplex T (u + v) ≤
      laplaceL1SeminormComplex T u + laplaceL1SeminormComplex T v := by
  rw [laplaceL1SeminormComplex_apply, laplaceL1SeminormComplex_apply,
    laplaceL1SeminormComplex_apply,
    ← integral_add (u.2.integrableOn_openBox hT).norm (v.2.integrableOn_openBox hT).norm]
  refine integral_mono_ae ((u + v).2.integrableOn_openBox hT).norm
    ((u.2.integrableOn_openBox hT).norm.add (v.2.integrableOn_openBox hT).norm) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (openBox_zero_subset_posOrthant T)
    (coeFn_laplaceComplex_add u v)] with s hs
  rw [hs]
  exact norm_add_le _ _

private lemma laplaceL1SeminormComplex_smul {n : ℕ} (T : Fin n → ℝ) (c : ℂ)
    (u : LaplaceSpaceComplex n) :
    laplaceL1SeminormComplex T (c • u) = ‖c‖ * laplaceL1SeminormComplex T u := by
  rw [laplaceL1SeminormComplex_apply, laplaceL1SeminormComplex_apply, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (openBox_zero_subset_posOrthant T)
    (coeFn_laplaceComplex_smul c u)] with s hs
  rw [hs, norm_mul]

private lemma laplaceL1Seminorm_re_le {n : ℕ} {T : Fin n → ℝ} (hT : T ∈ posOrthant n)
    (u : LaplaceSpaceComplex n) :
    laplaceL1Seminorm T (laplaceComplexRe u) ≤ laplaceL1SeminormComplex T u := by
  rw [laplaceL1Seminorm_apply, laplaceL1SeminormComplex_apply]
  refine integral_mono_ae
    ((mem_laplaceSpace_iff.mp (laplaceComplexRe u).2).integrableOn_openBox hT).norm
    (u.2.integrableOn_openBox hT).norm ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (openBox_zero_subset_posOrthant T)
    (coeFn_laplaceComplexRe u)] with s hs
  rw [hs]
  exact Complex.abs_re_le_norm _

private lemma laplaceL1Seminorm_im_le {n : ℕ} {T : Fin n → ℝ} (hT : T ∈ posOrthant n)
    (u : LaplaceSpaceComplex n) :
    laplaceL1Seminorm T (laplaceComplexIm u) ≤ laplaceL1SeminormComplex T u := by
  rw [laplaceL1Seminorm_apply, laplaceL1SeminormComplex_apply]
  refine integral_mono_ae
    ((mem_laplaceSpace_iff.mp (laplaceComplexIm u).2).integrableOn_openBox hT).norm
    (u.2.integrableOn_openBox hT).norm ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (openBox_zero_subset_posOrthant T)
    (coeFn_laplaceComplexIm u)] with s hs
  rw [hs]
  exact Complex.abs_im_le_norm _

/-- Local $\mathrm{L}^1$-continuity of a $\mathbb{C}$-linear operator
$L : \mathcal{L}((0, \infty)^n, \mathbb{C}) \to \mathcal{L}((0, \infty)^n, \mathbb{C})$. -/
def IsLocallyL1ContinuousComplex {n : ℕ}
    (L : LaplaceSpaceComplex n →ₗ[ℂ] LaplaceSpaceComplex n) : Prop :=
  ∀ T ∈ posOrthant n, ∀ ε > 0, ∃ δ > 0, ∀ f₁ f₂ : LaplaceSpaceComplex n,
    laplaceL1SeminormComplex T (f₁ - f₂) < δ →
      laplaceL1SeminormComplex T (L f₁ - L f₂) < ε

/-- Characterization of `IsLocallyL1ContinuousComplex`. -/
@[simp, grind =] theorem isLocallyL1ContinuousComplex_iff {n : ℕ}
    {L : LaplaceSpaceComplex n →ₗ[ℂ] LaplaceSpaceComplex n} :
    IsLocallyL1ContinuousComplex L ↔
      ∀ T ∈ posOrthant n, ∀ ε > 0, ∃ δ > 0, ∀ f₁ f₂ : LaplaceSpaceComplex n,
        laplaceL1SeminormComplex T (f₁ - f₂) < δ →
          laplaceL1SeminormComplex T (L f₁ - L f₂) < ε := by rfl

/-- Real-preserving `IsLocallyL1ContinuousComplex` operators restrict to `IsLocallyL1Continuous`
on `LaplaceSpace n`. -/
theorem isLocallyL1Continuous_realRestriction {n : ℕ}
    (L : LaplaceSpaceComplex n →ₗ[ℂ] LaplaceSpaceComplex n)
    (hL : IsLocallyL1ContinuousComplex L)
    (hreal : ∀ g : LaplaceSpace n, IsLaplaceComplexReal (L (laplaceRealToComplex g))) :
    IsLocallyL1Continuous (laplaceComplexRe.comp
      ((L.restrictScalars ℝ).comp laplaceRealToComplex)) := by
  rw [isLocallyL1Continuous_iff]
  intro T hT ε hε
  obtain ⟨δ, hδ, hL_δ⟩ := hL T hT ε hε
  refine ⟨δ, hδ, fun g₁ g₂ hg ↦ ?_⟩
  have hreal_diff : IsLaplaceComplexReal (L (laplaceRealToComplex (g₁ - g₂))) := hreal (g₁ - g₂)
  have heq : laplaceRealToComplex (laplaceComplexRe (L (laplaceRealToComplex (g₁ - g₂)))) =
      L (laplaceRealToComplex g₁) - L (laplaceRealToComplex g₂) := by
    rw [← eq_realToComplex_re_of_isLaplaceComplexReal hreal_diff, map_sub, map_sub]
  rw [← map_sub, ← laplaceL1SeminormComplex_realToComplex T]
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply]
  rw [heq]
  refine hL_δ (laplaceRealToComplex g₁) (laplaceRealToComplex g₂) ?_
  rw [← map_sub, laplaceL1SeminormComplex_realToComplex T]
  exact hg

private lemma isLocallyL1ContinuousComplex_complexify {n : ℕ}
    {L : LaplaceSpace n →ₗ[ℝ] LaplaceSpace n} (hL : IsLocallyL1Continuous L) :
    IsLocallyL1ContinuousComplex (complexifyLaplaceOp L) := by
  intro T hT ε hε
  obtain ⟨C, hC_nn, hC⟩ := isLocallyL1Continuous_iff_exists_bound.mp hL T hT
  let M : ℝ := 2 * C + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨ε / M, div_pos hε hM_pos, fun f₁ f₂ hlt ↦ ?_⟩
  rw [← map_sub]
  let f := f₁ - f₂
  have hbound : laplaceL1SeminormComplex T (complexifyLaplaceOp L f) ≤
      (2 * C) * laplaceL1SeminormComplex T f := by
    change laplaceL1SeminormComplex T
      (laplaceRealToComplex (L (laplaceComplexRe f)) +
        Complex.I • laplaceRealToComplex (L (laplaceComplexIm f))) ≤ _
    refine (laplaceL1SeminormComplex_add_le hT _ _).trans ?_
    rw [laplaceL1SeminormComplex_smul, Complex.norm_I, one_mul,
      laplaceL1SeminormComplex_realToComplex, laplaceL1SeminormComplex_realToComplex]
    have h1 := (hC (laplaceComplexRe f)).trans
      (mul_le_mul_of_nonneg_left (laplaceL1Seminorm_re_le hT f) hC_nn)
    have h2 := (hC (laplaceComplexIm f)).trans
      (mul_le_mul_of_nonneg_left (laplaceL1Seminorm_im_le hT f) hC_nn)
    linarith
  have hf_nn := laplaceL1SeminormComplex_nonneg T f
  calc laplaceL1SeminormComplex T (complexifyLaplaceOp L f)
      ≤ (2 * C) * laplaceL1SeminormComplex T f := hbound
    _ ≤ M * laplaceL1SeminormComplex T f :=
      mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) hf_nn
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hlt hM_pos
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

/-- `orthantRLOpComplex α` is locally $\mathrm{L}^1$-continuous for every
$\alpha \in [0, \infty)^n$. -/
theorem isLocallyL1ContinuousComplex_orthantRLOpComplex {n : ℕ} {α : Fin n → ℝ}
    (hα : α ∈ nonnegOrthant n) :
    IsLocallyL1ContinuousComplex (orthantRLOpComplex α) :=
  isLocallyL1ContinuousComplex_complexify (isLocallyL1Continuous_orthantRLOp hα)

/-! ### 5. Complex Section 5 Characterizations (Remark 3.3) -/

private lemma index_real_of_complex_conv {n : ℕ} (K : (Fin n → ℝ) → LaplaceSpace n)
    {J : (Fin n → ℝ) → LaplaceSpaceComplex n →ₗ[ℂ] LaplaceSpaceComplex n}
    (hJ : ∀ α ∈ posOrthant n, J α = laplaceSpaceConvRealKer (K α))
    (hidx : ∀ α ∈ posOrthant n, ∀ β ∈ posOrthant n, J (α + β) = (J α).comp (J β)) :
    ∀ α ∈ posOrthant n, ∀ β ∈ posOrthant n,
      laplaceSpaceConv (K (α + β)) = (laplaceSpaceConv (K α)).comp (laplaceSpaceConv (K β)) := by
  intro α hα β hβ
  have hαβ : α + β ∈ posOrthant n := mem_posOrthant_iff.mpr fun i ↦
    add_pos (mem_posOrthant_iff.mp hα i) (mem_posOrthant_iff.mp hβ i)
  refine LinearMap.ext fun g ↦ laplaceRealToComplex_injective ?_
  have hcomp := congrArg (fun T ↦ T (laplaceRealToComplex g)) (hidx α hα β hβ)
  rw [hJ (α + β) hαβ, hJ α hα, hJ β hβ] at hcomp
  simpa [LinearMap.comp_apply] using hcomp

/-- **Complex Theorem 5.1 (`\label{thn}`, Remark 3.3)**: characterization of the complex
multidimensional Riemann–Liouville integral among real-kernel causal convolution operators on
`LaplaceSpaceComplex n` via coordinate-slice Laplace limits (`1 ≤ n`). -/
theorem orthant_convolution_rl_characterization_v1_complex {n : ℕ} (hn : 1 ≤ n)
    {K : (Fin n → ℝ) → LaplaceSpace n}
    {J : (Fin n → ℝ) → LaplaceSpaceComplex n →ₗ[ℂ] LaplaceSpaceComplex n}
    (hJ : ∀ α ∈ posOrthant n, J α = laplaceSpaceConvRealKer (K α))
    (hid : ∀ i : Fin n, ∀ x ∈ posOrthant n,
      Tendsto (fun α ↦ laplaceSpaceTransform (K α) x)
        (𝓝[{α ∈ posOrthant n | α i = 1}] (stdBasisVec i)) (𝓝 (1 / x i)))
    (hidx : ∀ α ∈ posOrthant n, ∀ β ∈ posOrthant n, J (α + β) = (J α).comp (J β))
    (hcont : ∀ x ∈ posOrthant n, ∃ α₀ ∈ posOrthant n,
      ContinuousWithinAt (fun α ↦ laplaceSpaceTransform (K α) x) (posOrthant n) α₀) :
    (∀ α ∈ posOrthant n, J α = orthantRLOpComplex α) ∧
      ∀ α (hα : α ∈ posOrthant n), K α = rlKernelElem α hα := by
  have hK := (orthant_convolution_rl_characterization_v1 hn K hid
    (index_real_of_complex_conv K hJ hidx) hcont).2
  refine ⟨fun α hα ↦ ?_, hK⟩
  rw [hJ α hα, hK α hα, orthantRLOpComplex_eq_conv_of_mem_posOrthant hα]

/-- **Complex Theorem 5.2 (`\label{thn22}`, Remark 3.3)**: characterization of the complex
multidimensional Riemann–Liouville integral among real-kernel causal convolution operators on
`LaplaceSpaceComplex n` via agreement at `n` linearly independent positive multi-orders. -/
theorem orthant_convolution_rl_characterization_v2_complex {n : ℕ} (hn : 1 ≤ n)
    {K : (Fin n → ℝ) → LaplaceSpace n}
    {J : (Fin n → ℝ) → LaplaceSpaceComplex n →ₗ[ℂ] LaplaceSpaceComplex n}
    (hJ : ∀ α ∈ posOrthant n, J α = laplaceSpaceConvRealKer (K α))
    {v : Fin n → Fin n → ℝ} (hli : LinearIndependent ℝ v)
    (hv_pos : ∀ j : Fin n, v j ∈ posOrthant n)
    (hid : ∀ j : Fin n, K (v j) = rlKernelElem (v j) (hv_pos j))
    (hidx : ∀ α ∈ posOrthant n, ∀ β ∈ posOrthant n, J (α + β) = (J α).comp (J β))
    (hcont : ∀ x ∈ posOrthant n, ∃ α₀ ∈ posOrthant n,
      ContinuousWithinAt (fun α ↦ laplaceSpaceTransform (K α) x) (posOrthant n) α₀) :
    (∀ α ∈ posOrthant n, J α = orthantRLOpComplex α) ∧
      ∀ α (hα : α ∈ posOrthant n), K α = rlKernelElem α hα := by
  have hK := (orthant_convolution_rl_characterization_v2 hn K hli hv_pos hid
    (index_real_of_complex_conv K hJ hidx) hcont).2
  refine ⟨fun α hα ↦ ?_, hK⟩
  rw [hJ α hα, hK α hα, orthantRLOpComplex_eq_conv_of_mem_posOrthant hα]

/-- **Complex Theorem 5.4 (`\label{thn_g}`, Remark 3.3)**: general characterization of locally
$\mathrm{L}^1$-continuous, real-preserving $\mathbb{C}$-linear semigroups on
`LaplaceSpaceComplex n` (`1 ≤ n`). -/
theorem orthant_general_rl_characterization_complex {n : ℕ} (hn : 1 ≤ n)
    {J : (Fin n → ℝ) → LaplaceSpaceComplex n →ₗ[ℂ] LaplaceSpaceComplex n}
    (hL1 : ∀ α ∈ nonnegOrthant n, IsLocallyL1ContinuousComplex (J α))
    (hreal : ∀ α ∈ nonnegOrthant n, ∀ g : LaplaceSpace n,
      IsLaplaceComplexReal (J α (laplaceRealToComplex g)))
    (hid : ∀ i : Fin n, J (stdBasisVec i) = orthantRLOpComplex (stdBasisVec i))
    (hidx : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J (α + β) = (J α).comp (J β))
    (hcont : ∀ x ∈ posOrthant n, ∃ α₀ ∈ posOrthant n,
      ContinuousWithinAt
        (fun α ↦ laplaceSpaceTransformComplex (J α (laplaceConstOneComplex n)) x)
        (posOrthant n) α₀) :
    ∀ α ∈ nonnegOrthant n, J α = orthantRLOpComplex α := by
  let R : (Fin n → ℝ) → LaplaceSpace n →ₗ[ℝ] LaplaceSpace n := fun α ↦
    laplaceComplexRe.comp (((J α).restrictScalars ℝ).comp laplaceRealToComplex)
  have hR_L1 : ∀ α ∈ nonnegOrthant n, IsLocallyL1Continuous (R α) :=
    fun α hα ↦ isLocallyL1Continuous_realRestriction (J α) (hL1 α hα) (hreal α hα)
  have hR_id : ∀ i : Fin n, R (stdBasisVec i) = orthantRLOp (stdBasisVec i) := fun i ↦
    LinearMap.ext fun g ↦ by simp [R, hid i]
  have hR_idx : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n,
      R (α + β) = (R α).comp (R β) := by
    intro α hα β hβ
    refine LinearMap.ext fun g ↦ ?_
    have hJβ := eq_realToComplex_re_of_isLaplaceComplexReal (hreal β hβ g)
    change laplaceComplexRe (J (α + β) (laplaceRealToComplex g)) =
      laplaceComplexRe (J α (laplaceRealToComplex (R β g)))
    rw [hidx α hα β hβ, LinearMap.comp_apply, hJβ]; rfl
  have hR_cont : ∀ x ∈ posOrthant n, ∃ α₀ ∈ posOrthant n, ContinuousWithinAt
      (fun α ↦ laplaceSpaceTransform (R α (laplaceConstOne n)) x) (posOrthant n) α₀ := by
    intro x hx
    obtain ⟨α₀, hα₀, hcx⟩ := hcont x hx
    refine ⟨α₀, hα₀, ?_⟩
    have hre : ContinuousWithinAt
        (fun α ↦ (laplaceSpaceTransformComplex (J α (laplaceConstOneComplex n)) x).re)
        (posOrthant n) α₀ :=
      Complex.continuous_re.continuousAt.comp_continuousWithinAt hcx
    have hpos_nn : ∀ {α : Fin n → ℝ}, α ∈ posOrthant n → α ∈ nonnegOrthant n := fun hα ↦
      mem_nonnegOrthant_iff.mpr fun i ↦ (mem_posOrthant_iff.mp hα i).le
    refine hre.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with α hα
      have hJα := eq_realToComplex_re_of_isLaplaceComplexReal
        (hreal α (hpos_nn hα) (laplaceConstOne n))
      rw [laplaceConstOneComplex_def, hJα, laplaceSpaceTransformComplex_realToComplex _ hx,
        Complex.ofReal_re]; rfl
    · have hJα₀ := eq_realToComplex_re_of_isLaplaceComplexReal
        (hreal α₀ (hpos_nn hα₀) (laplaceConstOne n))
      rw [laplaceConstOneComplex_def, hJα₀, laplaceSpaceTransformComplex_realToComplex _ hx,
        Complex.ofReal_re]; rfl
  have hR_eq := orthant_general_rl_characterization hn R hR_L1 hR_id hR_idx hR_cont
  intro α hα
  refine LinearMap.ext fun f ↦ ?_
  have hintertwine : ∀ g : LaplaceSpace n,
      J α (laplaceRealToComplex g) = laplaceRealToComplex (orthantRLOp α g) := fun g ↦ by
    rw [eq_realToComplex_re_of_isLaplaceComplexReal (hreal α hα g)]
    exact congrArg laplaceRealToComplex (congrArg (fun T ↦ T g) (hR_eq α hα))
  conv_lhs => rw [← laplaceRealToComplex_re_add_I_smul_im f]
  rw [map_add, map_smul, hintertwine, hintertwine, ← orthantRLOpComplex_realToComplex,
    ← orthantRLOpComplex_realToComplex, ← map_smul, ← map_add,
    laplaceRealToComplex_re_add_I_smul_im]

/-! ### 6. Two-Dimensional Joint Non-Vacuity Witness -/

/-- Joint non-vacuity witness in dimension `n = 2`: `orthantRLOpComplex`, the real kernel family
on `posOrthant 2`, and `v = ![![2, 1], ![1, 2]]` jointly satisfy all hypotheses of the three
complex Section 5 theorems. -/
theorem complexLaplaceMultidim_hypotheses_jointly_satisfied_two :
    let v : Fin 2 → Fin 2 → ℝ := ![![2, 1], ![1, 2]]
    (1 ≤ (2 : ℕ)) ∧
    (∃ K : (Fin 2 → ℝ) → LaplaceSpace 2,
      (∀ α ∈ posOrthant 2, orthantRLOpComplex α = laplaceSpaceConvRealKer (K α)) ∧
      (∀ i : Fin 2, ∀ x ∈ posOrthant 2,
        Tendsto (fun α ↦ laplaceSpaceTransform (K α) x)
          (𝓝[{α ∈ posOrthant 2 | α i = 1}] (stdBasisVec i)) (𝓝 (1 / x i))) ∧
      (∀ α ∈ posOrthant 2, ∀ β ∈ posOrthant 2,
        orthantRLOpComplex (n := 2) (α + β) =
          (orthantRLOpComplex α).comp (orthantRLOpComplex β)) ∧
      (∀ x ∈ posOrthant 2, ∃ α₀ ∈ posOrthant 2,
        ContinuousWithinAt (fun α ↦ laplaceSpaceTransform (K α) x) (posOrthant 2) α₀) ∧
      LinearIndependent ℝ v ∧
      ∃ hv_pos : ∀ j : Fin 2, v j ∈ posOrthant 2,
        ∀ j : Fin 2, K (v j) = rlKernelElem (v j) (hv_pos j)) ∧
    (∀ α ∈ nonnegOrthant 2, IsLocallyL1ContinuousComplex (orthantRLOpComplex (n := 2) α)) ∧
    (∀ α ∈ nonnegOrthant 2, ∀ g : LaplaceSpace 2,
      IsLaplaceComplexReal (orthantRLOpComplex (n := 2) α (laplaceRealToComplex g))) ∧
    (∀ i : Fin 2, orthantRLOpComplex (n := 2) (stdBasisVec i) =
      orthantRLOpComplex (stdBasisVec i)) ∧
    (∀ α ∈ nonnegOrthant 2, ∀ β ∈ nonnegOrthant 2,
      orthantRLOpComplex (n := 2) (α + β) =
        (orthantRLOpComplex α).comp (orthantRLOpComplex β)) ∧
    (∀ x ∈ posOrthant 2, ∃ α₀ ∈ posOrthant 2,
      ContinuousWithinAt
        (fun α ↦ laplaceSpaceTransformComplex
          (orthantRLOpComplex (n := 2) α (laplaceConstOneComplex 2)) x)
        (posOrthant 2) α₀) := by
  classical
  dsimp only
  obtain ⟨hn, ⟨K, hK_conv, hK_lim, _, hK_cont, hli, hv_pos, hK_v⟩, _, _, _, hRL_cont⟩ :=
    orthantRLOp_satisfies_hypotheses_two
  have hpos_nn : ∀ {α : Fin 2 → ℝ}, α ∈ posOrthant 2 → α ∈ nonnegOrthant 2 := fun hα ↦
    mem_nonnegOrthant_iff.mpr fun i ↦ (mem_posOrthant_iff.mp hα i).le
  refine ⟨hn, ⟨K, fun α hα ↦ ?_, hK_lim, fun α hα β hβ ↦ ?_, hK_cont, hli, hv_pos, hK_v⟩,
    fun α hα ↦ isLocallyL1ContinuousComplex_orthantRLOpComplex hα,
    fun α _ g ↦ ?_, fun _ ↦ rfl, fun α hα β hβ ↦ orthantRLOpComplex_add hα hβ, fun x hx ↦ ?_⟩
  · have heq : K α = rlKernelElem α hα :=
      (laplaceSpaceConv_eq_orthantRLOp_iff hα).mp (hK_conv α hα)
    rw [heq, orthantRLOpComplex_eq_conv_of_mem_posOrthant hα]
  · exact orthantRLOpComplex_add (hpos_nn hα) (hpos_nn hβ)
  · rw [orthantRLOpComplex_realToComplex]
    exact isLaplaceComplexReal_realToComplex _
  · obtain ⟨α₀, hα₀, hcx⟩ := hRL_cont x hx
    refine ⟨α₀, hα₀, (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt hcx).congr
      (fun α _ ↦ ?_) ?_⟩
    · rw [laplaceConstOneComplex_def, orthantRLOpComplex_realToComplex,
        laplaceSpaceTransformComplex_realToComplex _ hx]; rfl
    · rw [laplaceConstOneComplex_def, orthantRLOpComplex_realToComplex,
        laplaceSpaceTransformComplex_realToComplex _ hx]; rfl

end

end Papers.arxiv_2604_00714
