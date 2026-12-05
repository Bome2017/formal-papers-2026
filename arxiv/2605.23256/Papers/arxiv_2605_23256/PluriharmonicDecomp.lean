module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladan Jaguzović, Đorđije Vujadinović,
   "Toeplitz operators on pluriharmonic Fock spaces", arXiv:2605.23256,
   https://arxiv.org/abs/2605.23256. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23256.FockBasis
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# Pluriharmonicity and Global Poincaré Decomposition on $\mathbb{C}^n$

This module develops the pluriharmonic predicate, Poincaré decomposition, and global harmonicity
on $\mathbb{C}^n = \text{EuclideanSpace }\mathbb{C}\text{ (Fin }n\text{)}$:

1. **Pluriharmonicity (`IsPluriharmonic`)**: $f \in C^2(\mathbb{R})$ satisfies
   $\partial^2 f / \partial z_j \partial \overline{z}_k = 0$ for all coordinate indices $j, k$.
2. **Global Poincaré decomposition**: every pluriharmonic function $f : \mathbb{C}^n \to \mathbb{C}$
   decomposes uniquely as $f = g + \overline{h}$ with $g, h$ entire and $h(0) = 0$
   (`existsUnique_entire_decomp_of_isPluriharmonic`), constructed explicitly via the radial
   Poincaré integral of the holomorphic $(1,0)$-form $\overline{\bar\partial f}$.
3. **Smoothness and harmonicity**: consequently every pluriharmonic function is smooth ($C^\infty$)
   and globally harmonic (`IsPluriharmonic.harmonicOnNhd`).

## Source correspondence

From `Pluriharmonic-Fock-spaces.tex`:

* Section 2 (`Preliminares`, L107–111): pluriharmonicity
  $\partial^2 f / \partial z_j \partial \overline{z}_k = 0$ and unique decomposition
  $f = g + \overline{h}$ with $h(0) = 0$.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace
open scoped Real ENNReal ComplexConjugate Interval

namespace Papers.arxiv_2605_23256

/-! ### 1. Pluriharmonicity Definition and Wirtinger Identities -/

section PluriharmonicDef

/-- A function `f : EuclideanSpace ℂ (Fin n) → ℂ` is **pluriharmonic** if it is `C²` over `ℝ` and
all mixed second Wirtinger derivatives `∂²f / ∂z_j ∂(conj z_k)` vanish identically. -/
@[expose] def IsPluriharmonic {n : ℕ} (f : EuclideanSpace ℂ (Fin n) → ℂ) : Prop :=
  ContDiff ℝ 2 f ∧
    ∀ (z : EuclideanSpace ℂ (Fin n)) (j k : Fin n),
      TauCeti.wirtingerDeriv
        (fun y ↦ TauCeti.conjWirtingerDeriv f y (EuclideanSpace.single k 1))
        z (EuclideanSpace.single j 1) = 0

theorem isPluriharmonic_def {n : ℕ} (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    IsPluriharmonic f ↔
      ContDiff ℝ 2 f ∧
        ∀ (z : EuclideanSpace ℂ (Fin n)) (j k : Fin n),
          TauCeti.wirtingerDeriv
            (fun y ↦ TauCeti.conjWirtingerDeriv f y (EuclideanSpace.single k 1))
            z (EuclideanSpace.single j 1) = 0 :=
  Iff.rfl

private lemma fderiv_conj_comp_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : V → ℂ} {x : V} (hu : DifferentiableAt ℝ u x) (w : V) :
    fderiv ℝ (fun y ↦ conj (u y)) x w = conj (fderiv ℝ u x w) := by
  have hd : HasFDerivAt (fun y ↦ conj (u y))
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ u x)) x :=
    Complex.conjCLE.hasFDerivAt.comp x hu.hasFDerivAt
  rw [hd.fderiv]
  rfl

private lemma conjWirtingerDeriv_conj_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {u : V → ℂ} {x : V} (hu : DifferentiableAt ℝ u x) (v : V) :
    TauCeti.conjWirtingerDeriv (fun y ↦ conj (u y)) x v = conj (TauCeti.wirtingerDeriv u x v) := by
  rw [TauCeti.conjWirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply,
    fderiv_conj_comp_apply hu v, fderiv_conj_comp_apply hu (Complex.I • v)]
  simp only [smul_eq_mul, map_mul, map_inv₀, map_sub, Complex.conj_I, neg_mul, sub_neg_eq_add,
    Complex.conj_ofNat]

private lemma wirtingerDeriv_conj_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {u : V → ℂ} {x : V} (hu : DifferentiableAt ℝ u x) (v : V) :
    TauCeti.wirtingerDeriv (fun y ↦ conj (u y)) x v =
      conj (TauCeti.conjWirtingerDeriv u x v) := by
  rw [TauCeti.wirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply,
    fderiv_conj_comp_apply hu v, fderiv_conj_comp_apply hu (Complex.I • v)]
  simp only [smul_eq_mul, map_mul, map_inv₀, map_add, Complex.conj_I, neg_mul, ← sub_eq_add_neg,
    Complex.conj_ofNat]

private lemma euclideanSpace_eq_sum_single {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) :
    v = ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℂ) := by
  ext i
  have h0 : ∀ w : EuclideanSpace ℂ (Fin n),
      w i = (EuclideanSpace.equiv (Fin n) ℂ) w i := fun _ ↦ rfl
  rw [h0 (∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℂ)), map_sum, Finset.sum_apply]
  have hterm : ∀ j : Fin n,
      (EuclideanSpace.equiv (Fin n) ℂ) (v j • EuclideanSpace.single j (1 : ℂ)) i =
        if j = i then v i else 0 := fun j ↦ by
    change (v j • EuclideanSpace.single j (1 : ℂ)) i = _
    rw [PiLp.smul_apply, smul_eq_mul]
    by_cases hij : j = i
    · subst hij
      have hs : EuclideanSpace.single j (1 : ℂ) j = 1 := by
        change Pi.single (M := fun _ ↦ ℂ) j (1 : ℂ) j = 1
        simp
      rw [hs, mul_one]; simp
    · have hs : EuclideanSpace.single j (1 : ℂ) i = 0 := by
        change Pi.single (M := fun _ ↦ ℂ) j (1 : ℂ) i = 0
        exact Pi.single_eq_of_ne (Ne.symm hij) _
      rw [hs, mul_zero]; simp [hij]
  simp_rw [hterm]
  simp

/-- An entire function on `EuclideanSpace ℂ (Fin n)` is pluriharmonic. -/
theorem isPluriharmonic_of_differentiable {n : ℕ} {g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hg : Differentiable ℂ g) : IsPluriharmonic g := by
  refine ⟨(hg.contDiff_of_finiteDimensional (n := ⊤) |>.restrict_scalars ℝ).of_le le_top,
    fun z j k ↦ ?_⟩
  have h0 : (fun y ↦ TauCeti.conjWirtingerDeriv g y (EuclideanSpace.single k 1)) = 0 := by
    ext y
    simp [(hg y).conjWirtingerDeriv_eq_zero]
  simp [h0]

/-- An entire function on `EuclideanSpace ℂ (Fin n)` is pluriharmonic. -/
theorem Differentiable.isPluriharmonic {n : ℕ} {g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hg : Differentiable ℂ g) : IsPluriharmonic g :=
  isPluriharmonic_of_differentiable hg

/-- The complex conjugate of an entire function on `EuclideanSpace ℂ (Fin n)` is pluriharmonic. -/
theorem isPluriharmonic_conj_of_differentiable {n : ℕ} {h : EuclideanSpace ℂ (Fin n) → ℂ}
    (hh : Differentiable ℂ h) : IsPluriharmonic (fun z ↦ conj (h z)) := by
  have hc : ContDiff ℂ ⊤ h := hh.contDiff_of_finiteDimensional
  have hcr : ContDiff ℝ 2 h := (hc.restrict_scalars ℝ).of_le le_top
  refine ⟨Complex.conjCLE.contDiff.comp hcr, fun z j k ↦ ?_⟩
  have heq : (fun y ↦ TauCeti.conjWirtingerDeriv (fun w ↦ conj (h w)) y
      (EuclideanSpace.single k 1)) =
      fun y ↦ conj (fderiv ℂ h y (EuclideanSpace.single k 1)) := by
    ext y
    rw [conjWirtingerDeriv_conj_comp ((hh y).restrictScalars ℝ),
      (hh y).wirtingerDeriv_eq_fderiv]
  rw [heq]
  have hf_diff : Differentiable ℂ (fun y ↦ fderiv ℂ h y (EuclideanSpace.single k 1)) := by
    have hfd : ContDiff ℂ ⊤ (fderiv ℂ h) := hc.fderiv_right le_top
    exact (hfd.clm_apply contDiff_const).differentiable (by simp)
  rw [wirtingerDeriv_conj_comp ((hf_diff z).restrictScalars ℝ),
    (hf_diff z).conjWirtingerDeriv_eq_zero, zero_apply, map_zero]

theorem IsPluriharmonic.conj {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : IsPluriharmonic f) :
    IsPluriharmonic (fun z ↦ conj (f z)) := by
  refine ⟨Complex.conjCLE.contDiff.comp hf.1, fun z j k ↦ ?_⟩
  have hf_diff : ∀ y, DifferentiableAt ℝ f y := fun y ↦ hf.1.differentiable (by norm_num) y
  have heq : (fun y ↦ TauCeti.conjWirtingerDeriv (fun w ↦ conj (f w)) y
      (EuclideanSpace.single k 1)) =
      fun y ↦ conj (TauCeti.wirtingerDeriv f y (EuclideanSpace.single k 1)) := by
    ext y
    exact conjWirtingerDeriv_conj_comp (hf_diff y) _
  let ek : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single k 1
  have hw_diff : DifferentiableAt ℝ (fun y ↦ TauCeti.wirtingerDeriv f y ek) z := by
    have hDf : DifferentiableAt ℝ (fderiv ℝ f) z :=
      (hf.1.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hline : DifferentiableAt ℝ (fun y ↦
        (2 : ℂ)⁻¹ • (fderiv ℝ f y ek - Complex.I • fderiv ℝ f y (Complex.I • ek))) z :=
      ((hDf.clm_apply (differentiableAt_const ek)).sub
        ((hDf.clm_apply (differentiableAt_const (Complex.I • ek))).const_smul Complex.I)).const_smul
        (2 : ℂ)⁻¹
    refine hline.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    exact TauCeti.wirtingerDeriv_apply f y ek
  rw [heq, wirtingerDeriv_conj_comp hw_diff]
  have h1 : TauCeti.conjWirtingerDeriv (fun y ↦ TauCeti.wirtingerDeriv f y ek) z
      (EuclideanSpace.single j 1) =
      TauCeti.wirtingerDeriv
        (fun y ↦ TauCeti.conjWirtingerDeriv f y (EuclideanSpace.single j 1)) z ek := by
    have hf2 : ContDiffAt ℝ 2 f z := hf.1.contDiffAt
    have hsymm := hf2.isSymmSndFDerivAt (by simp)
    have hD1 : HasFDerivAt (fun y ↦ TauCeti.wirtingerDeriv f y ek)
        ((2 : ℂ)⁻¹ • ((fderiv ℝ (fderiv ℝ f) z).flip ek -
          Complex.I • (fderiv ℝ (fderiv ℝ f) z).flip (Complex.I • ek))) z := by
      have hDf : DifferentiableAt ℝ (fderiv ℝ f) z :=
        (hf2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      refine (((hDf.hasFDerivAt.clm_apply (hasFDerivAt_const ek z)).sub
        ((hDf.hasFDerivAt.clm_apply (hasFDerivAt_const (Complex.I • ek) z)).const_smul
          Complex.I)).const_smul (2 : ℂ)⁻¹).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ TauCeti.wirtingerDeriv_apply f y ek) |>.congr_fderiv ?_
      ext a
      simp
    rw [TauCeti.conjWirtingerDeriv_apply, hD1.fderiv,
      TauCeti.wirtingerDeriv_apply,
      (hf2.hasFDerivAt_conjWirtingerDeriv_apply (EuclideanSpace.single j 1)).fderiv]
    simp only [smul_apply, sub_apply, add_apply, ContinuousLinearMap.flip_apply,
      hsymm.eq (EuclideanSpace.single j 1) ek,
      hsymm.eq (Complex.I • EuclideanSpace.single j 1) ek,
      hsymm.eq (EuclideanSpace.single j 1) (Complex.I • ek),
      hsymm.eq (Complex.I • EuclideanSpace.single j 1) (Complex.I • ek)]
    module
  change conj (TauCeti.conjWirtingerDeriv (fun y ↦ TauCeti.wirtingerDeriv f y ek) z
    (EuclideanSpace.single j 1)) = 0
  rw [h1, hf.2 z k j, map_zero]

theorem IsPluriharmonic.add {n : ℕ} {f₁ f₂ : EuclideanSpace ℂ (Fin n) → ℂ}
    (h₁ : IsPluriharmonic f₁) (h₂ : IsPluriharmonic f₂) : IsPluriharmonic (f₁ + f₂) := by
  refine ⟨h₁.1.add h₂.1, fun z j k ↦ ?_⟩
  have hd1 : ∀ y, DifferentiableAt ℝ f₁ y := fun y ↦ h₁.1.differentiable (by norm_num) y
  have hd2 : ∀ y, DifferentiableAt ℝ f₂ y := fun y ↦ h₂.1.differentiable (by norm_num) y
  have heq : (fun y ↦ TauCeti.conjWirtingerDeriv (f₁ + f₂) y (EuclideanSpace.single k 1)) =
      (fun y ↦ TauCeti.conjWirtingerDeriv f₁ y (EuclideanSpace.single k 1)) +
        (fun y ↦ TauCeti.conjWirtingerDeriv f₂ y (EuclideanSpace.single k 1)) := by
    ext y
    rw [Pi.add_apply, TauCeti.conjWirtingerDeriv_add (hd1 y) (hd2 y), add_apply]
  have hcw1 : DifferentiableAt ℝ
      (fun y ↦ TauCeti.conjWirtingerDeriv f₁ y (EuclideanSpace.single k 1)) z :=
    (h₁.1.contDiffAt.conjWirtingerDeriv_apply (m := 1) (by norm_num) _).differentiableAt
      (by norm_num)
  have hcw2 : DifferentiableAt ℝ
      (fun y ↦ TauCeti.conjWirtingerDeriv f₂ y (EuclideanSpace.single k 1)) z :=
    (h₂.1.contDiffAt.conjWirtingerDeriv_apply (m := 1) (by norm_num) _).differentiableAt
      (by norm_num)
  rw [heq, TauCeti.wirtingerDeriv_add hcw1 hcw2, add_apply, h₁.2 z j k, h₂.2 z j k, zero_add]

theorem IsPluriharmonic.smul {n : ℕ} (c : ℂ) {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : IsPluriharmonic f) : IsPluriharmonic (c • f) := by
  refine ⟨hf.1.const_smul c, fun z j k ↦ ?_⟩
  have heq : (fun y ↦ TauCeti.conjWirtingerDeriv (c • f) y (EuclideanSpace.single k 1)) =
      c • (fun y ↦ TauCeti.conjWirtingerDeriv f y (EuclideanSpace.single k 1)) := by
    ext y
    rw [TauCeti.conjWirtingerDeriv_const_smul, Pi.smul_apply, smul_apply]
  have hcw : DifferentiableAt ℝ
      (fun y ↦ TauCeti.conjWirtingerDeriv f y (EuclideanSpace.single k 1)) z :=
    (hf.1.contDiffAt.conjWirtingerDeriv_apply (m := 1) (by norm_num) _).differentiableAt
      (by norm_num)
  have heq_fderiv : fderiv ℝ (c • fun y ↦ TauCeti.conjWirtingerDeriv f y
      (EuclideanSpace.single k 1)) z =
      c • fderiv ℝ (fun y ↦ TauCeti.conjWirtingerDeriv f y (EuclideanSpace.single k 1)) z :=
    fderiv_const_smul hcw c
  rw [heq]
  simp only [TauCeti.wirtingerDeriv_apply, heq_fderiv, smul_apply]
  have hz : TauCeti.wirtingerDeriv
      (fun y ↦ TauCeti.conjWirtingerDeriv f y (EuclideanSpace.single k 1)) z
      (EuclideanSpace.single j 1) = 0 := hf.2 z j k
  rw [TauCeti.wirtingerDeriv_apply] at hz
  calc (2 : ℂ)⁻¹ • (c • fderiv ℝ (fun y ↦ TauCeti.conjWirtingerDeriv f y
        (EuclideanSpace.single k 1)) z (EuclideanSpace.single j 1) -
      Complex.I • (c • fderiv ℝ (fun y ↦ TauCeti.conjWirtingerDeriv f y
        (EuclideanSpace.single k 1)) z (Complex.I • EuclideanSpace.single j 1)))
      = c • ((2 : ℂ)⁻¹ • (fderiv ℝ (fun y ↦ TauCeti.conjWirtingerDeriv f y
          (EuclideanSpace.single k 1)) z (EuclideanSpace.single j 1) -
        Complex.I • fderiv ℝ (fun y ↦ TauCeti.conjWirtingerDeriv f y
          (EuclideanSpace.single k 1)) z (Complex.I • EuclideanSpace.single j 1))) := by module
    _ = c • 0 := by rw [hz]
    _ = 0 := smul_zero c

theorem IsPluriharmonic.neg {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : IsPluriharmonic f) :
    IsPluriharmonic (-f) := by
  simpa using hf.smul (-1 : ℂ)

theorem IsPluriharmonic.sub {n : ℕ} {f₁ f₂ : EuclideanSpace ℂ (Fin n) → ℂ}
    (h₁ : IsPluriharmonic f₁) (h₂ : IsPluriharmonic f₂) : IsPluriharmonic (f₁ - f₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

theorem isPluriharmonic_of_differentiable_add_conj {n : ℕ}
    {g h : EuclideanSpace ℂ (Fin n) → ℂ} (hg : Differentiable ℂ g) (hh : Differentiable ℂ h) :
    IsPluriharmonic (fun z ↦ g z + conj (h z)) :=
  (isPluriharmonic_of_differentiable hg).add (isPluriharmonic_conj_of_differentiable hh)

end PluriharmonicDef

/-! ### 2. Global Poincaré Decomposition $f = g + \overline{h}$ -/

section PoincareDecomp

private def coordProjCLM (n : ℕ) (k : Fin n) : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj k).comp (EuclideanSpace.equiv (Fin n) ℂ).toContinuousLinearMap

private lemma coordProjCLM_apply (n : ℕ) (k : Fin n) (z : EuclideanSpace ℂ (Fin n)) :
    coordProjCLM n k z = z k := rfl

private lemma coordProjCLM_single (n : ℕ) (k j : Fin n) :
    coordProjCLM n k (EuclideanSpace.single j (1 : ℂ)) = if k = j then 1 else 0 := by
  simp [coordProjCLM_apply, EuclideanSpace.single]

/-- A function on `EuclideanSpace ℂ (Fin n)` that is both holomorphic and anti-holomorphic is
constant. -/
theorem eq_const_of_differentiable_and_conj {n : ℕ} {φ : EuclideanSpace ℂ (Fin n) → ℂ}
    (hφ : Differentiable ℂ φ) (hφ_conj : Differentiable ℂ (fun z ↦ conj (φ z)))
    (z w : EuclideanSpace ℂ (Fin n)) : φ z = φ w := by
  refine is_const_of_fderiv_eq_zero (hφ.restrictScalars ℝ) (fun x ↦ ?_) z w
  ext v
  rw [zero_apply, ← TauCeti.wirtingerDeriv_add_conjWirtingerDeriv φ x v,
    (hφ x).conjWirtingerDeriv_eq_zero, zero_apply, add_zero]
  have hc0 : TauCeti.conjWirtingerDeriv (fun y ↦ conj (φ y)) x v = 0 := by
    rw [(hφ_conj x).conjWirtingerDeriv_eq_zero, zero_apply]
  rw [conjWirtingerDeriv_conj_comp ((hφ x).restrictScalars ℝ)] at hc0
  have hc1 := congrArg conj hc0
  simpa using hc1

/-- **Uniqueness of the Poincaré decomposition**: if `g₁ + conj ∘ h₁ = g₂ + conj ∘ h₂` with
`gᵢ, hᵢ` entire and `h₁ 0 = 0`, `h₂ 0 = 0`, then `g₁ = g₂` and `h₁ = h₂`. -/
theorem entire_add_conj_unique {n : ℕ} {g₁ h₁ g₂ h₂ : EuclideanSpace ℂ (Fin n) → ℂ}
    (hg₁ : Differentiable ℂ g₁) (hh₁ : Differentiable ℂ h₁)
    (hg₂ : Differentiable ℂ g₂) (hh₂ : Differentiable ℂ h₂)
    (h₁0 : h₁ 0 = 0) (h₂0 : h₂ 0 = 0)
    (heq : ∀ z, g₁ z + conj (h₁ z) = g₂ z + conj (h₂ z)) :
    g₁ = g₂ ∧ h₁ = h₂ := by
  have hdiff : ∀ z, g₁ z - g₂ z = conj (h₂ z - h₁ z) := fun z ↦ by
    have := heq z
    rw [map_sub]
    linear_combination this
  have hg_conj : Differentiable ℂ (fun z ↦ conj (g₁ z - g₂ z)) := by
    have heq' : (fun z ↦ conj (g₁ z - g₂ z)) = fun z ↦ h₂ z - h₁ z := by
      ext z; rw [hdiff z, Complex.conj_conj]
    rw [heq']
    exact hh₂.sub hh₁
  have hconst : ∀ z, g₁ z - g₂ z = g₁ 0 - g₂ 0 :=
    fun z ↦ eq_const_of_differentiable_and_conj (hg₁.sub hg₂) hg_conj z 0
  have h0 : g₁ 0 - g₂ 0 = 0 := by
    rw [hdiff 0, h₁0, h₂0, sub_zero, map_zero]
  have hg_eq : g₁ = g₂ := by
    ext z
    exact sub_eq_zero.mp ((hconst z).trans h0)
  have hh_eq : h₁ = h₂ := by
    ext z
    have hsub := hdiff z
    rw [hg_eq, sub_self] at hsub
    have := congrArg conj hsub.symm
    rw [Complex.conj_conj, map_zero] at this
    exact (sub_eq_zero.mp this).symm
  exact ⟨hg_eq, hh_eq⟩

/-- **Existence of the global Poincaré decomposition**: every pluriharmonic function
`f : EuclideanSpace ℂ (Fin n) → ℂ` splits as `f z = g z + conj (h z)` for entire functions
`g, h` with `h 0 = 0`. -/
theorem exists_entire_decomp_of_isPluriharmonic {n : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : IsPluriharmonic f) :
    ∃ g h : EuclideanSpace ℂ (Fin n) → ℂ,
      Differentiable ℂ g ∧ Differentiable ℂ h ∧ h 0 = 0 ∧
        ∀ z, f z = g z + conj (h z) := by
  have hf_diff : ∀ y, DifferentiableAt ℝ f y := fun y ↦ hf.1.differentiable (by norm_num) y
  let F : Fin n → EuclideanSpace ℂ (Fin n) → ℂ :=
    fun k y ↦ TauCeti.conjWirtingerDeriv f y (EuclideanSpace.single k 1)
  let G : Fin n → EuclideanSpace ℂ (Fin n) → ℂ := fun k y ↦ conj (F k y)
  have hF_c1 : ∀ k, ContDiff ℝ 1 (F k) := fun k ↦
    contDiff_iff_contDiffAt.mpr fun y ↦
      (hf.1.contDiffAt (x := y)).conjWirtingerDeriv_apply (m := 1) (by norm_num) _
  have hF_diffR : ∀ k y, DifferentiableAt ℝ (F k) y := fun k y ↦
    (hF_c1 k).differentiable (by norm_num) y
  have hG_diffR : ∀ k y, DifferentiableAt ℝ (G k) y := fun k y ↦
    Complex.conjCLE.differentiableAt.comp y (hF_diffR k y)
  have hG_diffC : ∀ k, Differentiable ℂ (G k) := fun k z ↦ by
    refine (TauCeti.differentiableAt_iff_conjWirtingerDeriv_eq_zero (hG_diffR k z)).mpr ?_
    ext v
    rw [zero_apply, euclideanSpace_eq_sum_single v, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [ContinuousLinearMap.map_smulₛₗ, smul_eq_mul]
    have hcw : TauCeti.conjWirtingerDeriv (G k) z (EuclideanSpace.single j 1) = 0 := by
      dsimp [G]
      rw [conjWirtingerDeriv_conj_comp (hF_diffR k z), hf.2 z j k, map_zero]
    rw [hcw, mul_zero]
  have hG_symm : ∀ (z : EuclideanSpace ℂ (Fin n)) (j k : Fin n),
      fderiv ℂ (G k) z (EuclideanSpace.single j 1) =
        fderiv ℂ (G j) z (EuclideanSpace.single k 1) := fun z j k ↦ by
    rw [← (hG_diffC k z).wirtingerDeriv_eq_fderiv, ← (hG_diffC j z).wirtingerDeriv_eq_fderiv]
    dsimp [G]
    rw [wirtingerDeriv_conj_comp (hF_diffR k z), wirtingerDeriv_conj_comp (hF_diffR j z)]
    congr 1
    exact TauCeti.conjWirtingerDeriv_conjWirtingerDeriv_comm hf.1.contDiffAt _ _
  have hG_sum : ∀ (z w : EuclideanSpace ℂ (Fin n)) (j : Fin n),
      ∑ k : Fin n, z k * fderiv ℂ (G k) w (EuclideanSpace.single j 1) =
        fderiv ℂ (G j) w z := fun z w j ↦ by
    calc ∑ k : Fin n, z k * fderiv ℂ (G k) w (EuclideanSpace.single j 1)
        = ∑ k : Fin n, z k • fderiv ℂ (G j) w (EuclideanSpace.single k 1) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hG_symm w j k, smul_eq_mul]
      _ = fderiv ℂ (G j) w (∑ k : Fin n, z k • EuclideanSpace.single k 1) := by
          rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [map_smul]
      _ = fderiv ℂ (G j) w z := by rw [← euclideanSpace_eq_sum_single z]
  let Φ : EuclideanSpace ℂ (Fin n) → ℝ → ℂ :=
    fun z t ↦ ∑ k : Fin n, z k * G k ((t : ℂ) • z)
  let scaleL : ℝ → EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
    fun t ↦ (t : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n))
  let Φ' : EuclideanSpace ℂ (Fin n) → ℝ → EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ :=
    fun z t ↦ ∑ k : Fin n,
      (z k • ((fderiv ℂ (G k) ((t : ℂ) • z)).comp (scaleL t)) +
        G k ((t : ℂ) • z) • coordProjCLM n k)
  have hΦ_fderiv : ∀ z t, HasFDerivAt (fun y ↦ Φ y t) (Φ' z t) z := fun z t ↦ by
    refine HasFDerivAt.fun_sum fun k _ ↦ ?_
    have hcomp : HasFDerivAt (fun y : EuclideanSpace ℂ (Fin n) ↦ G k ((t : ℂ) • y))
        ((fderiv ℂ (G k) ((t : ℂ) • z)).comp (scaleL t)) z :=
      (hG_diffC k ((t : ℂ) • z)).hasFDerivAt.comp z (scaleL t).hasFDerivAt
    exact (coordProjCLM n k).hasFDerivAt.mul hcomp
  have hG_fderiv_cont : ∀ k, Continuous (fderiv ℂ (G k)) := fun k ↦
    ((hG_diffC k).contDiff_of_finiteDimensional (n := ⊤)).continuous_fderiv (by simp)
  have hΦ_cont : Continuous Φ.uncurry := by
    change Continuous fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦
      ∑ k : Fin n, p.1 k * G k ((p.2 : ℂ) • p.1)
    refine continuous_finsetSum _ fun k _ ↦ ?_
    have hk1 : Continuous fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦ p.1 k :=
      (coordProjCLM n k).continuous.comp continuous_fst
    have hk2 : Continuous fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦ (p.2 : ℂ) • p.1 :=
      (Complex.continuous_ofReal.comp continuous_snd).smul continuous_fst
    exact hk1.mul ((hG_diffC k).continuous.comp hk2)
  have hΦ'_cont : Continuous (fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦ Φ' p.1 p.2) := by
    refine continuous_finsetSum _ fun k _ ↦ Continuous.add ?_ ?_
    · have hc1 : Continuous fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦ p.1 k :=
        (coordProjCLM n k).continuous.comp continuous_fst
      have harg : Continuous fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦ (p.2 : ℂ) • p.1 :=
        (Complex.continuous_ofReal.comp continuous_snd).smul continuous_fst
      have hfd : Continuous fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦
          fderiv ℂ (G k) ((p.2 : ℂ) • p.1) := (hG_fderiv_cont k).comp harg
      have hsc : Continuous fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦ scaleL p.2 :=
        (Complex.continuous_ofReal.comp continuous_snd).smul continuous_const
      exact hc1.smul (hfd.clm_comp hsc)
    · have harg : Continuous fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦ (p.2 : ℂ) • p.1 :=
        (Complex.continuous_ofReal.comp continuous_snd).smul continuous_fst
      exact ((hG_diffC k).continuous.comp harg).smul continuous_const
  let h : EuclideanSpace ℂ (Fin n) → ℂ := fun z ↦ ∫ t in (0 : ℝ)..1, Φ z t
  have hh_fderiv : ∀ z, HasFDerivAt h (∫ t in (0 : ℝ)..1, Φ' z t) z := fun z ↦ by
    have hfderiv_eq : (fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦
        fderiv ℂ (fun y ↦ Φ y p.2) p.1) = fun p ↦ Φ' p.1 p.2 := by
      ext1 p
      exact (hΦ_fderiv p.1 p.2).fderiv
    have hres := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
      (μ := volume) (f := Φ) (x₀ := z) (u := univ) Filter.univ_mem (a := 0) (b := 1)
      hΦ_cont.continuousOn
      (fun t _ y _ ↦ (hΦ_fderiv y t).differentiableAt.differentiableWithinAt)
      (hfderiv_eq ▸ hΦ'_cont.continuousOn)
    refine hres.congr_fderiv ?_
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    exact (hΦ_fderiv z t).fderiv
  have hh_diff : Differentiable ℂ h := fun z ↦ (hh_fderiv z).differentiableAt
  have hh0 : h 0 = 0 := by simp [h, Φ]
  have hh_deriv_single : ∀ z j,
      fderiv ℂ h z (EuclideanSpace.single j 1) = G j z := fun z j ↦ by
    rw [(hh_fderiv z).fderiv]
    let evalJ : (EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ) →L[ℝ] ℂ :=
      (ContinuousLinearMap.apply ℂ ℂ (EuclideanSpace.single j 1)).restrictScalars ℝ
    have hint_Φ' : IntervalIntegrable (fun t ↦ Φ' z t) volume 0 1 :=
      (hΦ'_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.intervalIntegrable
    change evalJ (∫ t in (0 : ℝ)..1, Φ' z t) = G j z
    rw [← evalJ.intervalIntegral_comp_comm hint_Φ']
    have heval_eq : ∀ t : ℝ, evalJ (Φ' z t) =
        G j ((t : ℂ) • z) + (t : ℂ) * fderiv ℂ (G j) ((t : ℂ) • z) z := fun t ↦ by
      simp only [evalJ, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.apply_apply, Φ', sum_apply, add_apply, smul_apply,
        ContinuousLinearMap.comp_apply, coordProjCLM_single, scaleL, ContinuousLinearMap.id_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      rw [add_comm]
      congr 1
      calc ∑ k : Fin n, z k * fderiv ℂ (G k) ((t : ℂ) • z) ((t : ℂ) • EuclideanSpace.single j 1)
          = ∑ k : Fin n, (t : ℂ) * (z k * fderiv ℂ (G k) ((t : ℂ) • z)
              (EuclideanSpace.single j 1)) :=
            Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul]; ring
        _ = (t : ℂ) * ∑ k : Fin n, z k * fderiv ℂ (G k) ((t : ℂ) • z)
              (EuclideanSpace.single j 1) := (Finset.mul_sum ..).symm
        _ = (t : ℂ) * fderiv ℂ (G j) ((t : ℂ) • z) z := by rw [hG_sum z ((t : ℂ) • z) j]
    let ψ : ℝ → ℂ := fun t ↦ (t : ℂ) * G j ((t : ℂ) • z)
    have hψ_deriv : ∀ t ∈ [[(0 : ℝ), 1]], HasDerivAt ψ (evalJ (Φ' z t)) t := fun t _ ↦ by
      have hsmul : HasDerivAt (fun s : ℝ ↦ (s : ℂ) • z) z t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).smul_const z
      have hG_t : HasDerivAt (fun s : ℝ ↦ G j ((s : ℂ) • z))
          (fderiv ℂ (G j) ((t : ℂ) • z) z) t := by
        have hGjR : HasFDerivAt (G j) ((fderiv ℂ (G j) ((t : ℂ) • z)).restrictScalars ℝ)
            ((t : ℂ) • z) :=
          (hG_diffC j ((t : ℂ) • z)).hasFDerivAt.restrictScalars ℝ
        exact hGjR.comp_hasDerivAt t hsmul
      have hmul := (hasDerivAt_id' t).smul hG_t
      have hψ_eq : ((fun x : ℝ ↦ x) • fun s : ℝ ↦ G j ((s : ℂ) • z)) = ψ := by
        ext s; simp [ψ, Complex.real_smul]
      rw [hψ_eq] at hmul
      rw [heval_eq t]
      rw [add_comm, one_smul, Complex.real_smul] at hmul
      exact hmul
    have hint_eval : IntervalIntegrable (fun t ↦ evalJ (Φ' z t)) volume 0 1 := by
      refine Continuous.intervalIntegrable ?_ 0 1
      simp_rw [heval_eq]
      have harg : Continuous fun t : ℝ ↦ (t : ℂ) • z :=
        Complex.continuous_ofReal.smul continuous_const
      exact ((hG_diffC j).continuous.comp harg).add
        (Complex.continuous_ofReal.mul
          (((hG_fderiv_cont j).comp harg).clm_apply continuous_const))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_deriv hint_eval
    simpa [ψ] using hftc
  let g : EuclideanSpace ℂ (Fin n) → ℂ := fun z ↦ f z - conj (h z)
  have hg_diffR : ∀ z, DifferentiableAt ℝ g z := fun z ↦
    (hf_diff z).sub (Complex.conjCLE.differentiableAt.comp z ((hh_diff z).restrictScalars ℝ))
  have hg_diffC : Differentiable ℂ g := fun z ↦ by
    refine (TauCeti.differentiableAt_iff_conjWirtingerDeriv_eq_zero (hg_diffR z)).mpr ?_
    ext v
    rw [zero_apply, euclideanSpace_eq_sum_single v, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [ContinuousLinearMap.map_smulₛₗ, smul_eq_mul]
    have hcw : TauCeti.conjWirtingerDeriv g z (EuclideanSpace.single j 1) = 0 := by
      have hsub : TauCeti.conjWirtingerDeriv g z =
          TauCeti.conjWirtingerDeriv f z -
            TauCeti.conjWirtingerDeriv (fun y ↦ conj (h y)) z :=
        TauCeti.conjWirtingerDeriv_sub (hf_diff z)
          (Complex.conjCLE.differentiableAt.comp z ((hh_diff z).restrictScalars ℝ))
      rw [hsub, sub_apply, conjWirtingerDeriv_conj_comp ((hh_diff z).restrictScalars ℝ),
        (hh_diff z).wirtingerDeriv_eq_fderiv, hh_deriv_single z j]
      simp [G, F]
    rw [hcw, mul_zero]
  refine ⟨g, h, hg_diffC, hh_diff, hh0, fun z ↦ ?_⟩
  dsimp [g]
  ring

/-- **Existence and uniqueness of the Poincaré decomposition** on `EuclideanSpace ℂ (Fin n)`. -/
theorem existsUnique_entire_decomp_of_isPluriharmonic {n : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : IsPluriharmonic f) :
    ∃! p : (EuclideanSpace ℂ (Fin n) → ℂ) × (EuclideanSpace ℂ (Fin n) → ℂ),
      Differentiable ℂ p.1 ∧ Differentiable ℂ p.2 ∧ p.2 0 = 0 ∧
        ∀ z, f z = p.1 z + conj (p.2 z) := by
  obtain ⟨g, h, hg, hh, hh0, hdec⟩ := exists_entire_decomp_of_isPluriharmonic hf
  refine ⟨(g, h), ⟨hg, hh, hh0, hdec⟩, ?_⟩
  rintro ⟨g', h'⟩ ⟨hg', hh', hh'0, hdec'⟩
  have heq : ∀ z, g' z + conj (h' z) = g z + conj (h z) := fun z ↦ (hdec' z).symm.trans (hdec z)
  obtain ⟨h1, h2⟩ := entire_add_conj_unique hg' hh' hg hh hh'0 hh0 heq
  exact Prod.ext h1 h2

/-- A function on `EuclideanSpace ℂ (Fin n)` is pluriharmonic if and only if it decomposes globally
as `g + conj ∘ h` with `g, h` entire and `h 0 = 0`. -/
theorem isPluriharmonic_iff_exists_entire {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ} :
    IsPluriharmonic f ↔
      ∃ g h : EuclideanSpace ℂ (Fin n) → ℂ,
        Differentiable ℂ g ∧ Differentiable ℂ h ∧ h 0 = 0 ∧ f = fun z ↦ g z + conj (h z) := by
  constructor
  · intro hf
    obtain ⟨g, h, hg, hh, hh0, hdec⟩ := exists_entire_decomp_of_isPluriharmonic hf
    exact ⟨g, h, hg, hh, hh0, funext hdec⟩
  · rintro ⟨g, h, hg, hh, -, rfl⟩
    exact isPluriharmonic_of_differentiable_add_conj hg hh

/-- Every pluriharmonic function on `EuclideanSpace ℂ (Fin n)` is `C^∞` over `ℝ`. -/
theorem IsPluriharmonic.contDiff {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : IsPluriharmonic f) : ContDiff ℝ ⊤ f := by
  obtain ⟨g, h, hg, hh, -, heq⟩ := isPluriharmonic_iff_exists_entire.mp hf
  rw [heq]
  exact ((hg.contDiff_of_finiteDimensional (n := ⊤)).restrict_scalars ℝ).add
    (Complex.conjCLE.contDiff.comp
      ((hh.contDiff_of_finiteDimensional (n := ⊤)).restrict_scalars ℝ))

/-- Every pluriharmonic function on `EuclideanSpace ℂ (Fin n)` is continuous. -/
theorem IsPluriharmonic.continuous {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : IsPluriharmonic f) : Continuous f :=
  hf.1.continuous

/-- Every pluriharmonic function on `EuclideanSpace ℂ (Fin n)` is globally harmonic. -/
theorem IsPluriharmonic.harmonicOnNhd {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : IsPluriharmonic f) : HarmonicOnNhd f univ := by
  obtain ⟨g, h, hg, hh, -, heq⟩ := isPluriharmonic_iff_exists_entire.mp hf
  rw [heq]
  exact (differentiable_complex_harmonicOnNhd hg).add (differentiable_conj_comp_harmonicOnNhd hh)

end PoincareDecomp

end Papers.arxiv_2605_23256
