/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiantian Zhou, Yutian Lei, "Distribution
   solutions of a static dispersion Schrödinger equation", arXiv:2607.05919,
   https://arxiv.org/abs/2607.05919. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_05919/README.md.
-/

public import Papers.arxiv_2607_05919.CoulombDistribution
public import TauCeti.Analysis.Sobolev.D1p0.Basic

import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Core Definition and Structure of the Energy Space $\mathcal{D}$

This module defines the homogeneous second-order Sobolev space
$\mathcal{D} = \{u \in D^{1,2}(\mathbb{R}^3) : \Delta u \in L^2(\mathbb{R}^3)\}$ (`20236.tex`, §1),
its $a$-dependent Hilbert norm $\|u\|_{\mathcal{D}}$, the inclusion of test functions
`SpaceD.ofTestFunctionₗ`, and the canonical $L^\infty$ pairing representative `SpaceD.contFun`.

See `Papers/arxiv_2607_05919/SpaceD.lean` for $C_0^\infty(\mathbb{R}^3)$ approximation,
continuity and $C_0$-decay of `SpaceD.contFun`, the embedding inequality `\eqref{zhao}`, and the
distributional equations `IsDistSol` and `IsDistSuperSol`.

## Source correspondence

- §1 (`20236.tex:174-187`): `SpaceD`, `normD`, `ofTestFunctionₗ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_05919

open InnerProductSpace Laplacian MeasureTheory TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient RealInnerProductSpace

local instance instFactOneLeSix : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

/-! ### Sobolev Conjugate and Energy Space `SpaceD` -/

/-- Sobolev conjugate identity $1/6 + 1/3 = 1/2$ in $\mathbb{R}^3$. -/
theorem hexp32 :
    (6 : ℝ≥0∞)⁻¹ + (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
  have h3 : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞) = ENNReal.ofReal 3 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num, h3,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  norm_num

/-- Continuous linear Sobolev embedding $D^{1,2}(\mathbb{R}^3) \hookrightarrow L^6(\mathbb{R}^3)$.
-/
def sobolev6L :
    let : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
    TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) 2 →L[ℝ]
      Lp ℝ 6 ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin 3)))) :=
  TauCeti.D1p0.sobolevEmbeddingL (pstar := 6) hexp32

theorem sobolev6L_def :
    sobolev6L = TauCeti.D1p0.sobolevEmbeddingL (pstar := 6) hexp32 := by
  rw [sobolev6L]

/-- The homogeneous second-order Sobolev energy space
$\mathcal{D} = \{u \in D^{1,2}(\mathbb{R}^3) : \Delta u \in L^2(\mathbb{R}^3)\}$. -/
structure SpaceD where
  /-- The underlying homogeneous Sobolev $D^{1,2}(\mathbb{R}^3)$ element (recording $\nabla u$). -/
  d12 : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin 3)))
    (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) 2
  /-- The weak Laplacian $\Delta u \in L^2(\mathbb{R}^3)$. -/
  laplacian : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))
  /-- Distributional Laplacian compatibility $\int (\Delta \varphi) u = \int \varphi (\Delta u)$. -/
  weak_laplacian : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ),
    ∫ x, Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x * (sobolev6L d12 : _ → ℝ) x =
      ∫ x, (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x * laplacian x

namespace SpaceD

@[ext]
theorem ext {u v : SpaceD} (hd : u.d12 = v.d12) (hl : u.laplacian = v.laplacian) : u = v := by
  cases u; cases v; simp only [mk.injEq]; exact ⟨hd, hl⟩

/-- Underlying $L^6$ function representative of $u \in \mathcal{D}$. -/
def sobolevFun (u : SpaceD) : EuclideanSpace ℝ (Fin 3) → ℝ :=
  sobolev6L u.d12

/-- Underlying $L^2$ weak gradient representative $\nabla u$. -/
def gradFun (u : SpaceD) : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  (u.d12 : Lp (EuclideanSpace ℝ (Fin 3)) 2
    ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
      (⊤ : Opens (EuclideanSpace ℝ (Fin 3)))))

/-- Underlying $L^2$ weak Laplacian representative $\Delta u$. -/
def laplacianFun (u : SpaceD) : EuclideanSpace ℝ (Fin 3) → ℝ :=
  u.laplacian

theorem sobolevFun_def (u : SpaceD) : u.sobolevFun = (sobolev6L u.d12 : _ → ℝ) := by
  rw [sobolevFun]

theorem gradFun_def (u : SpaceD) :
    u.gradFun = (u.d12 : Lp (EuclideanSpace ℝ (Fin 3)) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin 3))))) := by
  rw [gradFun]

theorem laplacianFun_def (u : SpaceD) : u.laplacianFun = u.laplacian := by
  rw [laplacianFun]

theorem memLp_six_sobolevFun (u : SpaceD) : MemLp u.sobolevFun 6 volume := by
  rw [sobolevFun]
  simpa [Opens.coe_top] using Lp.memLp (sobolev6L u.d12)

theorem memLp_two_gradFun (u : SpaceD) : MemLp u.gradFun 2 volume := by
  rw [gradFun]
  simpa [Opens.coe_top] using
    Lp.memLp (u.d12 : Lp (EuclideanSpace ℝ (Fin 3)) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin 3)))))

theorem memLp_two_laplacianFun (u : SpaceD) : MemLp u.laplacianFun 2 volume := by
  rw [laplacianFun]
  exact Lp.memLp u.laplacian

theorem hasWeakFDerivOn_sobolevFun (u : SpaceD) :
    HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) u.sobolevFun
      (fun x ↦ innerSL ℝ (u.gradFun x)) := by
  rw [sobolevFun, sobolev6L, gradFun]
  exact TauCeti.D1p0.hasWeakFDerivOn_sobolevEmbeddingL ENNReal.ofNat_ne_top hexp32 u.d12

theorem integral_laplacian_mul_sobolevFun_eq_neg_grad (u : SpaceD)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    ∫ x, Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x * u.sobolevFun x =
      -∫ x, ⟪∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x, u.gradFun x⟫_ℝ := by
  simpa only [smul_eq_mul, Opens.coe_top, Measure.restrict_univ] using
    (u.hasWeakFDerivOn_sobolevFun).integral_laplacian_smul_eq_neg_integral_inner φ

theorem integral_laplacian_mul_sobolevFun_eq_laplacian (u : SpaceD)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    ∫ x, Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x * u.sobolevFun x =
      ∫ x, (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x * u.laplacianFun x := by
  rw [sobolevFun, laplacianFun]
  exact u.weak_laplacian φ

/-! ### Vector Space Structure -/

private lemma ae_top_iff {P : EuclideanSpace ℝ (Fin 3) → Prop} :
    (∀ᵐ x ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))), P x) ↔
      ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))), P x := by
  simp [Opens.coe_top]

instance instZero : Zero SpaceD where
  zero :=
    { d12 := 0
      laplacian := 0
      weak_laplacian := fun φ ↦ by
        have h1 : (sobolev6L (0 : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin 3)))
            (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) 2) : _ → ℝ) =ᵐ[volume] 0 := by
          rw [map_zero]
          exact ae_top_iff.mp (Lp.coeFn_zero ℝ 6
            ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
              (⊤ : Opens (EuclideanSpace ℝ (Fin 3)))))
        have h2 : (0 : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) =ᵐ[volume] 0 :=
          Lp.coeFn_zero ℝ 2 volume
        calc ∫ x, Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x *
              (sobolev6L (0 : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin 3)))
                (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) 2) : _ → ℝ) x
            = ∫ _x : EuclideanSpace ℝ (Fin 3), (0 : ℝ) :=
              integral_congr_ae (h1.mono fun x hx ↦ by dsimp only; rw [hx, Pi.zero_apply, mul_zero])
          _ = ∫ x, (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x *
                (0 : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) x :=
              (integral_congr_ae (h2.mono fun x hx ↦ by
                rw [hx, Pi.zero_apply, mul_zero])).symm }

@[simp] theorem zero_d12 : (0 : SpaceD).d12 = 0 := by rfl

@[simp] theorem zero_laplacian : (0 : SpaceD).laplacian = 0 := by rfl

instance instAdd : Add SpaceD where
  add u v :=
    { d12 := u.d12 + v.d12
      laplacian := u.laplacian + v.laplacian
      weak_laplacian := fun φ ↦ by
        have h6 : (sobolev6L (u.d12 + v.d12) : _ → ℝ) =ᵐ[volume]
            fun x ↦ u.sobolevFun x + v.sobolevFun x := by
          rw [map_add]
          exact (ae_top_iff.mp (Lp.coeFn_add (sobolev6L u.d12) (sobolev6L v.d12))).mono
            fun x hx ↦ by simpa [sobolevFun] using hx
        have h2 : (u.laplacian + v.laplacian : Lp ℝ 2 volume) =ᵐ[volume]
            fun x ↦ u.laplacian x + v.laplacian x :=
          (Lp.coeFn_add u.laplacian v.laplacian).mono fun x hx ↦ by simpa using hx
        have hφ2 : MemLp (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ))
            (ENNReal.conjExponent 6) volume := by
          have hc : Continuous (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) :=
            ((φ.contDiff.of_le (by simp)).laplacian
              (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous
          exact hc.memLp_of_hasCompactSupport φ.hasCompactSupport.laplacian
        have hφ0 : MemLp (φ : EuclideanSpace ℝ (Fin 3) → ℝ) 2 volume :=
          φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
        have hu6 : Integrable (fun x ↦ Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x *
            u.sobolevFun x) volume :=
          hφ2.integrable_mul u.memLp_six_sobolevFun
        have hv6 : Integrable (fun x ↦ Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x *
            v.sobolevFun x) volume :=
          hφ2.integrable_mul v.memLp_six_sobolevFun
        have hu2 : Integrable (fun x ↦ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x *
            u.laplacian x) volume :=
          hφ0.integrable_mul (Lp.memLp u.laplacian)
        have hv2 : Integrable (fun x ↦ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x *
            v.laplacian x) volume :=
          hφ0.integrable_mul (Lp.memLp v.laplacian)
        calc ∫ x, Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x * (sobolev6L (u.d12 + v.d12) : _ → ℝ) x
            = ∫ x, Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x * u.sobolevFun x +
                Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x * v.sobolevFun x :=
              integral_congr_ae (h6.mono fun x hx ↦ by dsimp only; rw [hx, mul_add])
          _ = (∫ x, Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x * u.sobolevFun x) +
                ∫ x, Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x * v.sobolevFun x :=
              integral_add hu6 hv6
          _ = (∫ x, (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x * u.laplacian x) +
                ∫ x, (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x * v.laplacian x := by
              simp_rw [sobolevFun]
              rw [u.weak_laplacian φ, v.weak_laplacian φ]
          _ = ∫ x, (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x * u.laplacian x +
                (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x * v.laplacian x :=
              (integral_add hu2 hv2).symm
          _ = ∫ x, (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x * (u.laplacian + v.laplacian) x :=
              integral_congr_ae (h2.mono fun x hx ↦ by dsimp only; rw [hx, mul_add]) }

@[simp] theorem add_d12 (u v : SpaceD) : (u + v).d12 = u.d12 + v.d12 := by rfl

@[simp] theorem add_laplacian (u v : SpaceD) :
    (u + v).laplacian = u.laplacian + v.laplacian := by rfl

instance instNeg : Neg SpaceD where
  neg u :=
    { d12 := -u.d12
      laplacian := -u.laplacian
      weak_laplacian := fun φ ↦ by
        have h6 : (sobolev6L (-u.d12) : _ → ℝ) =ᵐ[volume] fun x ↦ -u.sobolevFun x := by
          rw [map_neg]
          exact (ae_top_iff.mp (Lp.coeFn_neg (sobolev6L u.d12))).mono
            fun x hx ↦ by simpa [sobolevFun] using hx
        have h2 : (-u.laplacian : Lp ℝ 2 volume) =ᵐ[volume] fun x ↦ -u.laplacian x :=
          (Lp.coeFn_neg u.laplacian).mono fun x hx ↦ by simpa using hx
        calc ∫ x, Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x * (sobolev6L (-u.d12) : _ → ℝ) x
            = -∫ x, Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x * u.sobolevFun x := by
              rw [← integral_neg]
              exact integral_congr_ae (h6.mono fun x hx ↦ by dsimp only; rw [hx, mul_neg])
          _ = -∫ x, (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x * u.laplacian x := by
              rw [sobolevFun, u.weak_laplacian φ]
          _ = ∫ x, (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x * (-u.laplacian) x := by
              rw [← integral_neg]
              exact integral_congr_ae (h2.mono fun x hx ↦ by dsimp only; rw [hx, mul_neg]) }

@[simp] theorem neg_d12 (u : SpaceD) : (-u).d12 = -u.d12 := by rfl

@[simp] theorem neg_laplacian (u : SpaceD) : (-u).laplacian = -u.laplacian := by rfl

instance instSub : Sub SpaceD where
  sub u v := instAdd.add u (instNeg.neg v)

@[simp] theorem sub_d12 (u v : SpaceD) : (u - v).d12 = u.d12 - v.d12 := by
  rw [show (u - v).d12 = u.d12 + -v.d12 from rfl, sub_eq_add_neg]

@[simp] theorem sub_laplacian (u v : SpaceD) :
    (u - v).laplacian = u.laplacian - v.laplacian := by
  rw [show (u - v).laplacian = u.laplacian + -v.laplacian from rfl, sub_eq_add_neg]

instance instSMul : SMul ℝ SpaceD where
  smul c u :=
    { d12 := c • u.d12
      laplacian := c • u.laplacian
      weak_laplacian := fun φ ↦ by
        have h6 : (sobolev6L (c • u.d12) : _ → ℝ) =ᵐ[volume] fun x ↦ c * u.sobolevFun x := by
          rw [map_smul]
          exact (ae_top_iff.mp (Lp.coeFn_smul c (sobolev6L u.d12))).mono
            fun x hx ↦ by simpa [sobolevFun, smul_eq_mul] using hx
        have h2 : (c • u.laplacian : Lp ℝ 2 volume) =ᵐ[volume] fun x ↦ c * u.laplacian x :=
          (Lp.coeFn_smul c u.laplacian).mono fun x hx ↦ by simpa [smul_eq_mul] using hx
        calc ∫ x, Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x * (sobolev6L (c • u.d12) : _ → ℝ) x
            = c * ∫ x, Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x * u.sobolevFun x := by
              rw [← integral_const_mul]
              exact integral_congr_ae (h6.mono fun x hx ↦ by dsimp only; rw [hx]; ring)
          _ = c * ∫ x, (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x * u.laplacian x := by
              rw [sobolevFun, u.weak_laplacian φ]
          _ = ∫ x, (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x * (c • u.laplacian) x := by
              rw [← integral_const_mul]
              exact integral_congr_ae (h2.mono fun x hx ↦ by dsimp only; rw [hx]; ring) }

@[simp] theorem smul_d12 (c : ℝ) (u : SpaceD) : (c • u).d12 = c • u.d12 := by rfl

@[simp] theorem smul_laplacian (c : ℝ) (u : SpaceD) :
    (c • u).laplacian = c • u.laplacian := by rfl

instance instAddCommGroup : AddCommGroup SpaceD where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  nsmul_zero _ := by rfl
  nsmul_succ _ _ := by rfl
  zsmul := zsmulRec
  zsmul_zero' _ := by rfl
  zsmul_succ' _ _ := by rfl
  zsmul_neg' _ _ := by rfl

instance instModule : Module ℝ SpaceD where
  one_smul a := by ext <;> simp
  mul_smul c₁ c₂ a := by ext <;> simp [mul_smul]
  smul_zero c := by ext <;> simp
  smul_add c a b := by ext <;> simp [smul_add]
  add_smul c₁ c₂ a := by ext <;> simp [add_smul]
  zero_smul a := by ext <;> simp

theorem sobolevFun_add_ae (u v : SpaceD) :
    (u + v).sobolevFun =ᵐ[volume] fun x ↦ u.sobolevFun x + v.sobolevFun x := by
  rw [sobolevFun, add_d12, map_add]
  exact (ae_top_iff.mp (Lp.coeFn_add (sobolev6L u.d12) (sobolev6L v.d12))).mono
    fun x hx ↦ by simpa [sobolevFun] using hx

theorem sobolevFun_sub_ae (u v : SpaceD) :
    (u - v).sobolevFun =ᵐ[volume] fun x ↦ u.sobolevFun x - v.sobolevFun x := by
  rw [sobolevFun, sub_d12, map_sub]
  exact (ae_top_iff.mp (Lp.coeFn_sub (sobolev6L u.d12) (sobolev6L v.d12))).mono
    fun x hx ↦ by simpa [sobolevFun] using hx

theorem sobolevFun_smul_ae (c : ℝ) (u : SpaceD) :
    (c • u).sobolevFun =ᵐ[volume] fun x ↦ c * u.sobolevFun x := by
  rw [sobolevFun, smul_d12, map_smul]
  exact (ae_top_iff.mp (Lp.coeFn_smul c (sobolev6L u.d12))).mono
    fun x hx ↦ by simpa [sobolevFun, smul_eq_mul] using hx

private abbrev gradLp (u : SpaceD) :
    Lp (EuclideanSpace ℝ (Fin 3)) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin 3)))) :=
  u.d12

theorem gradFun_add_ae (u v : SpaceD) :
    (u + v).gradFun =ᵐ[volume] fun x ↦ u.gradFun x + v.gradFun x := by
  rw [gradFun, add_d12]
  exact (ae_top_iff.mp (Lp.coeFn_add (gradLp u) (gradLp v))).mono
    fun x hx ↦ by simpa [gradFun] using hx

theorem gradFun_sub_ae (u v : SpaceD) :
    (u - v).gradFun =ᵐ[volume] fun x ↦ u.gradFun x - v.gradFun x := by
  rw [gradFun, sub_d12]
  exact (ae_top_iff.mp (Lp.coeFn_sub (gradLp u) (gradLp v))).mono
    fun x hx ↦ by simpa [gradFun] using hx

theorem gradFun_smul_ae (c : ℝ) (u : SpaceD) :
    (c • u).gradFun =ᵐ[volume] fun x ↦ c • u.gradFun x := by
  rw [gradFun, smul_d12]
  exact (ae_top_iff.mp (Lp.coeFn_smul c (gradLp u))).mono
    fun x hx ↦ by simpa [gradFun] using hx

theorem laplacianFun_add_ae (u v : SpaceD) :
    (u + v).laplacianFun =ᵐ[volume] fun x ↦ u.laplacianFun x + v.laplacianFun x := by
  rw [laplacianFun, add_laplacian]
  exact (Lp.coeFn_add u.laplacian v.laplacian).mono fun x hx ↦ by
    simpa [laplacianFun] using hx

theorem laplacianFun_sub_ae (u v : SpaceD) :
    (u - v).laplacianFun =ᵐ[volume] fun x ↦ u.laplacianFun x - v.laplacianFun x := by
  rw [laplacianFun, sub_laplacian]
  exact (Lp.coeFn_sub u.laplacian v.laplacian).mono fun x hx ↦ by
    simpa [laplacianFun] using hx

theorem laplacianFun_smul_ae (c : ℝ) (u : SpaceD) :
    (c • u).laplacianFun =ᵐ[volume] fun x ↦ c * u.laplacianFun x := by
  rw [laplacianFun, smul_laplacian]
  exact (Lp.coeFn_smul c u.laplacian).mono fun x hx ↦ by
    simpa [laplacianFun, smul_eq_mul] using hx

/-! ### Energy Norm `normD` -/

/-- The $\mathcal{D}$-norm $\|u\|_{\mathcal{D}} = \sqrt{\|\nabla u\|_{L^2}^2 +
a^2 \|\Delta u\|_{L^2}^2}$ (`20236.tex:181-183`). -/
def normD (a : ℝ) (u : SpaceD) : ℝ :=
  √(‖u.d12‖ ^ 2 + a ^ 2 * ‖u.laplacian‖ ^ 2)

theorem normD_def (a : ℝ) (u : SpaceD) :
    normD a u = √(‖u.d12‖ ^ 2 + a ^ 2 * ‖u.laplacian‖ ^ 2) := by
  rw [normD]

theorem normD_nonneg (a : ℝ) (u : SpaceD) : 0 ≤ normD a u :=
  Real.sqrt_nonneg _

theorem normD_sq (a : ℝ) (u : SpaceD) :
    normD a u ^ 2 = ‖u.d12‖ ^ 2 + a ^ 2 * ‖u.laplacian‖ ^ 2 := by
  rw [normD_def, Real.sq_sqrt (by positivity)]

@[simp]
theorem normD_zero (a : ℝ) : normD a 0 = 0 := by
  simp [normD_def]

theorem norm_d12_le_normD (a : ℝ) (u : SpaceD) : ‖u.d12‖ ≤ normD a u := by
  rw [normD_def]
  exact Real.le_sqrt_of_sq_le (by linarith [mul_nonneg (sq_nonneg a) (sq_nonneg ‖u.laplacian‖)])

theorem mul_norm_laplacian_le_normD (a : ℝ) (u : SpaceD) :
    a * ‖u.laplacian‖ ≤ normD a u := by
  rw [normD_def]
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow]
  linarith [sq_nonneg ‖u.d12‖]

theorem normD_eq_zero_iff {a : ℝ} (ha : 0 < a) {u : SpaceD} : normD a u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  have hsq : ‖u.d12‖ ^ 2 + a ^ 2 * ‖u.laplacian‖ ^ 2 = 0 := by
    rw [← normD_sq a u, h, zero_pow two_ne_zero]
  have hd : u.d12 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖u.d12‖, sq_nonneg ‖u.laplacian‖])
  have hl : u.laplacian = 0 := by
    have h0 : a ^ 2 * ‖u.laplacian‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖u.d12‖]
    have hl2 : ‖u.laplacian‖ ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left (sq_pos_of_pos ha).ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hl2)
  exact ext (by simp [hd]) (by simp [hl])

theorem normD_smul (a c : ℝ) (u : SpaceD) : normD a (c • u) = |c| * normD a u := by
  rw [normD_def, normD_def, smul_d12, smul_laplacian, norm_smul, norm_smul, Real.norm_eq_abs,
    mul_pow, mul_pow, show |c| ^ 2 * ‖u.d12‖ ^ 2 + a ^ 2 * (|c| ^ 2 * ‖u.laplacian‖ ^ 2) =
      |c| ^ 2 * (‖u.d12‖ ^ 2 + a ^ 2 * ‖u.laplacian‖ ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg c)]

theorem normD_neg (a : ℝ) (u : SpaceD) : normD a (-u) = normD a u := by
  have h1 : (-u : SpaceD) = (-1 : ℝ) • u := by ext <;> simp
  rw [h1, normD_smul, abs_neg, abs_one, one_mul]

theorem normD_add_le {a : ℝ} (ha : 0 ≤ a) (u v : SpaceD) :
    normD a (u + v) ≤ normD a u + normD a v := by
  have h1 : ‖u.d12 + v.d12‖ ≤ ‖u.d12‖ + ‖v.d12‖ := norm_add_le _ _
  have h2 : a * ‖u.laplacian + v.laplacian‖ ≤ a * ‖u.laplacian‖ + a * ‖v.laplacian‖ := by
    linarith [mul_le_mul_of_nonneg_left (norm_add_le u.laplacian v.laplacian) ha]
  have hsq : normD a (u + v) ^ 2 ≤ (normD a u + normD a v) ^ 2 := by
    rw [normD_sq, add_d12, add_laplacian, add_sq, normD_sq, normD_sq]
    have h1sq : ‖u.d12 + v.d12‖ ^ 2 ≤ (‖u.d12‖ + ‖v.d12‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h2sq : a ^ 2 * ‖u.laplacian + v.laplacian‖ ^ 2 ≤
        (a * ‖u.laplacian‖ + a * ‖v.laplacian‖) ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg ha (norm_nonneg _)) h2 2
    have hcs : ‖u.d12‖ * ‖v.d12‖ + a * ‖u.laplacian‖ * (a * ‖v.laplacian‖) ≤
        normD a u * normD a v := by
      have hdiff : 0 ≤ (‖u.d12‖ * (a * ‖v.laplacian‖) - ‖v.d12‖ * (a * ‖u.laplacian‖)) ^ 2 :=
        sq_nonneg _
      have hcs2 : (‖u.d12‖ * ‖v.d12‖ + a * ‖u.laplacian‖ * (a * ‖v.laplacian‖)) ^ 2 ≤
          (normD a u * normD a v) ^ 2 := by
        rw [mul_pow, normD_sq, normD_sq]
        nlinarith
      nlinarith [mul_nonneg (normD_nonneg a u) (normD_nonneg a v),
        norm_nonneg u.d12, norm_nonneg v.d12, norm_nonneg u.laplacian, norm_nonneg v.laplacian]
    nlinarith
  nlinarith [normD_nonneg a (u + v), normD_nonneg a u, normD_nonneg a v]

theorem normD_one_le_of_pos {a : ℝ} (ha : 0 < a) (u : SpaceD) :
    normD 1 u ≤ max 1 a⁻¹ * normD a u := by
  have h1 : ‖u.d12‖ ^ 2 ≤ (max 1 a⁻¹) ^ 2 * ‖u.d12‖ ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) (by nlinarith [le_max_left (1 : ℝ) a⁻¹])
  have h2 : 1 ^ 2 * ‖u.laplacian‖ ^ 2 ≤ (max 1 a⁻¹) ^ 2 * (a ^ 2 * ‖u.laplacian‖ ^ 2) := by
    have hm : a⁻¹ ≤ max 1 a⁻¹ := le_max_right 1 a⁻¹
    have hm2 : 1 ≤ (max 1 a⁻¹ * a) ^ 2 := by
      have : 1 ≤ max 1 a⁻¹ * a := by
        calc (1 : ℝ) = a⁻¹ * a := (inv_mul_cancel₀ ha.ne').symm
          _ ≤ max 1 a⁻¹ * a := mul_le_mul_of_nonneg_right hm ha.le
      nlinarith
    calc 1 ^ 2 * ‖u.laplacian‖ ^ 2 = ‖u.laplacian‖ ^ 2 := by ring
      _ ≤ (max 1 a⁻¹ * a) ^ 2 * ‖u.laplacian‖ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hm2
      _ = (max 1 a⁻¹) ^ 2 * (a ^ 2 * ‖u.laplacian‖ ^ 2) := by ring
  rw [normD_def, normD_def]
  have hsq : ‖u.d12‖ ^ 2 + 1 ^ 2 * ‖u.laplacian‖ ^ 2 ≤
      (max 1 a⁻¹) ^ 2 * (‖u.d12‖ ^ 2 + a ^ 2 * ‖u.laplacian‖ ^ 2) := by linarith
  calc √(‖u.d12‖ ^ 2 + 1 ^ 2 * ‖u.laplacian‖ ^ 2)
      ≤ √((max 1 a⁻¹) ^ 2 * (‖u.d12‖ ^ 2 + a ^ 2 * ‖u.laplacian‖ ^ 2)) :=
        Real.sqrt_le_sqrt hsq
    _ = max 1 a⁻¹ * √(‖u.d12‖ ^ 2 + a ^ 2 * ‖u.laplacian‖ ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

theorem normD_le_of_pos {a : ℝ} (_ : 0 < a) (u : SpaceD) :
    normD a u ≤ max 1 a * normD 1 u := by
  have h1 : ‖u.d12‖ ^ 2 ≤ (max 1 a) ^ 2 * ‖u.d12‖ ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) (by nlinarith [le_max_left (1 : ℝ) a])
  have h2 : a ^ 2 * ‖u.laplacian‖ ^ 2 ≤ (max 1 a) ^ 2 * (1 ^ 2 * ‖u.laplacian‖ ^ 2) := by
    have hm : a ^ 2 ≤ (max 1 a) ^ 2 := by
      rw [← sq_abs a]
      exact pow_le_pow_left₀ (abs_nonneg a)
        (abs_le.mpr ⟨by linarith [le_max_left (1 : ℝ) a], le_max_right 1 a⟩) 2
    nlinarith [sq_nonneg ‖u.laplacian‖]
  rw [normD_def, normD_def]
  have hsq : ‖u.d12‖ ^ 2 + a ^ 2 * ‖u.laplacian‖ ^ 2 ≤
      (max 1 a) ^ 2 * (‖u.d12‖ ^ 2 + 1 ^ 2 * ‖u.laplacian‖ ^ 2) := by linarith
  calc √(‖u.d12‖ ^ 2 + a ^ 2 * ‖u.laplacian‖ ^ 2)
      ≤ √((max 1 a) ^ 2 * (‖u.d12‖ ^ 2 + 1 ^ 2 * ‖u.laplacian‖ ^ 2)) :=
        Real.sqrt_le_sqrt hsq
    _ = max 1 a * √(‖u.d12‖ ^ 2 + 1 ^ 2 * ‖u.laplacian‖ ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-! ### Embedding of Test Functions $C_0^\infty(\mathbb{R}^3) \hookrightarrow \mathcal{D}$ -/

/-- Canonical embedding of a smooth compactly supported test function into $\mathcal{D}$. -/
def ofTestFunction (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) : SpaceD where
  d12 := TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 φ
  laplacian := ((φ.contDiff.of_le (by simp)).continuous_laplacian.memLp_of_hasCompactSupport
    φ.hasCompactSupport.laplacian).toLp (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ))
  weak_laplacian ψ := by
    have h6 : (sobolev6L (TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 φ) : _ → ℝ) =ᵐ[volume]
        (φ : EuclideanSpace ℝ (Fin 3) → ℝ) := by
      rw [sobolev6L_def, TauCeti.D1p0.sobolevEmbeddingL_ofTestFunctionₗ ENNReal.ofNat_ne_top hexp32]
      exact ae_top_iff.mp (TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := ⊤) 6 φ)
    have h2 : ((((φ.contDiff.of_le (by simp)).continuous_laplacian.memLp_of_hasCompactSupport
        φ.hasCompactSupport.laplacian).toLp (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) :
          Lp ℝ 2 volume) : _ → ℝ) =ᵐ[volume] Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) :=
      MemLp.coeFn_toLp _
    calc ∫ x, Δ (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          (sobolev6L (TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 φ) : _ → ℝ) x
        = ∫ x, Δ (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) x * (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x :=
          integral_congr_ae (h6.mono fun x hx ↦ by dsimp only; rw [hx])
      _ = ∫ x, (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) x * Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
          have hibp :=
            (φ.contDiff.of_le (by simp)).contDiffOn
              |>.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) ψ
          simpa only [smul_eq_mul, mul_comm, Opens.coe_top, Measure.restrict_univ] using hibp
      _ = ∫ x, (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) x *
            ((((φ.contDiff.of_le (by simp)).continuous_laplacian.memLp_of_hasCompactSupport
              φ.hasCompactSupport.laplacian).toLp (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) :
                Lp ℝ 2 volume) : _ → ℝ) x :=
          integral_congr_ae (h2.symm.mono fun x hx ↦ by dsimp only; rw [hx])

theorem sobolevFun_ofTestFunction_ae (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    (ofTestFunction φ).sobolevFun =ᵐ[volume] (φ : EuclideanSpace ℝ (Fin 3) → ℝ) := by
  rw [sobolevFun, ofTestFunction, sobolev6L_def]
  dsimp only
  rw [TauCeti.D1p0.sobolevEmbeddingL_ofTestFunctionₗ ENNReal.ofNat_ne_top hexp32]
  exact ae_top_iff.mp (TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := ⊤) 6 φ)

theorem gradFun_ofTestFunction_ae (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    (ofTestFunction φ).gradFun =ᵐ[volume] ∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) := by
  rw [gradFun, ofTestFunction]
  dsimp only
  rw [TauCeti.D1p0.coe_ofTestFunctionₗ]
  exact ae_top_iff.mp (TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := ⊤) 2 φ)

theorem laplacianFun_ofTestFunction_ae (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    (ofTestFunction φ).laplacianFun =ᵐ[volume] Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) := by
  rw [laplacianFun, ofTestFunction]
  exact MemLp.coeFn_toLp
    ((φ.contDiff.of_le (by simp)).continuous_laplacian.memLp_of_hasCompactSupport
      φ.hasCompactSupport.laplacian)

/-- Linear map embedding test functions $C_0^\infty(\mathbb{R}^3) \to \mathcal{D}$. -/
def ofTestFunctionₗ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ) →ₗ[ℝ] SpaceD where
  toFun := ofTestFunction
  map_add' φ ψ := by
    refine SpaceD.ext ?_ ?_
    · rw [add_d12]; dsimp only [ofTestFunction]; rw [map_add]
    · rw [add_laplacian]
      refine Lp.ext ?_
      filter_upwards [laplacianFun_ofTestFunction_ae (φ + ψ),
        laplacianFun_ofTestFunction_ae φ, laplacianFun_ofTestFunction_ae ψ,
        Lp.coeFn_add (ofTestFunction φ).laplacian (ofTestFunction ψ).laplacian] with x h1 h2 h3 h4
      have h1' : (ofTestFunction (φ + ψ)).laplacian x = Δ (⇑(φ + ψ)) x := h1
      have h2' : (ofTestFunction φ).laplacian x = Δ (⇑φ) x := h2
      have h3' : (ofTestFunction ψ).laplacian x = Δ (⇑ψ) x := h3
      have h4' : ((ofTestFunction φ).laplacian + (ofTestFunction ψ).laplacian : Lp ℝ 2 volume) x =
          (ofTestFunction φ).laplacian x + (ofTestFunction ψ).laplacian x := h4
      rw [h1', FunLike.coe_add, (φ.contDiff.of_le (by simp)).contDiffAt.laplacian_add
        (ψ.contDiff.of_le (by simp)).contDiffAt, h4', h2', h3']
  map_smul' c φ := by
    refine SpaceD.ext ?_ ?_
    · rw [smul_d12]; dsimp only [ofTestFunction]; rw [map_smul, RingHom.id_apply]
    · rw [smul_laplacian, RingHom.id_apply]
      refine Lp.ext ?_
      filter_upwards [laplacianFun_ofTestFunction_ae (c • φ), laplacianFun_ofTestFunction_ae φ,
        Lp.coeFn_smul c (ofTestFunction φ).laplacian] with x h1 h2 h3
      have h1' : (ofTestFunction (c • φ)).laplacian x = Δ (⇑(c • φ)) x := h1
      have h2' : (ofTestFunction φ).laplacian x = Δ (⇑φ) x := h2
      have h3' : (c • (ofTestFunction φ).laplacian : Lp ℝ 2 volume) x =
          c * (ofTestFunction φ).laplacian x := by simpa [smul_eq_mul] using h3
      rw [h1', FunLike.coe_smul, laplacian_smul c (φ.contDiff.of_le (by simp)).contDiffAt,
        smul_eq_mul, h3', h2']

@[simp]
theorem ofTestFunctionₗ_apply (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    ofTestFunctionₗ φ = ofTestFunction φ := by
  rw [ofTestFunctionₗ, LinearMap.coe_mk, AddHom.coe_mk]

/-! ### Continuous Representative via Coulomb Pairing -/

/-- Canonical continuous representative of $u \in \mathcal{D}$, obtained by pairing $\nabla u$
and $\Delta u$ against $\nabla \mathcal{K}_1$ and $\Delta \mathcal{K}_1$ via `(4π)⁻¹`. -/
def contFun (u : SpaceD) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (4 * Real.pi)⁻¹ *
    ((-∫ y, ⟪coulombGrad 1 (x - y), u.gradFun y⟫_ℝ) +
      ∫ y, coulombLaplacian 1 (x - y) * u.laplacianFun y)

theorem contFun_def (u : SpaceD) (x : EuclideanSpace ℝ (Fin 3)) :
    contFun u x = (4 * Real.pi)⁻¹ *
      ((-∫ y, ⟪coulombGrad 1 (x - y), u.gradFun y⟫_ℝ) +
        ∫ y, coulombLaplacian 1 (x - y) * u.laplacianFun y) := by
  rw [contFun]

theorem contFun_ofTestFunction (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ))
    (x : EuclideanSpace ℝ (Fin 3)) :
    (ofTestFunction φ).contFun x = φ x := by
  rw [contFun_def]
  have h1 : (∫ y, ⟪coulombGrad 1 (x - y), (ofTestFunction φ).gradFun y⟫_ℝ) =
      ∫ y, ⟪coulombGrad 1 (x - y), ∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) y⟫_ℝ :=
    integral_congr_ae ((gradFun_ofTestFunction_ae φ).mono fun y hy ↦ by dsimp only; rw [hy])
  have h2 : (∫ y, coulombLaplacian 1 (x - y) * (ofTestFunction φ).laplacianFun y) =
      ∫ y, coulombLaplacian 1 (x - y) * Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) y :=
    integral_congr_ae ((laplacianFun_ofTestFunction_ae φ).mono fun y hy ↦ by dsimp only; rw [hy])
  rw [h1, h2]
  have hp := testFunction_eq_coulombPairing one_pos φ x
  rw [one_pow, one_mul] at hp
  rw [← hp]
  field_simp [Real.pi_ne_zero]

private lemma integrable_coulombGrad_inner (u : SpaceD) (x : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun y ↦ ⟪coulombGrad 1 (x - y), u.gradFun y⟫_ℝ) volume := by
  have hK : MemLp (fun y ↦ coulombGrad 1 (x - y)) 2 volume :=
    (memLp_coulombGrad one_pos).comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  have hnorm : Integrable (fun y ↦ ‖coulombGrad 1 (x - y)‖ * ‖u.gradFun y‖) volume :=
    hK.norm.integrable_mul u.memLp_two_gradFun.norm
  refine hnorm.mono' ((hK.aestronglyMeasurable.inner u.memLp_two_gradFun.aestronglyMeasurable))
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_real_inner_le_norm _ _

private lemma integrable_coulombLaplacian_mul (u : SpaceD) (x : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun y ↦ coulombLaplacian 1 (x - y) * u.laplacianFun y) volume := by
  have hK : MemLp (fun y ↦ coulombLaplacian 1 (x - y)) 2 volume :=
    (memLp_coulombLaplacian one_pos).comp_measurePreserving
      (Measure.measurePreserving_sub_left volume x)
  exact hK.integrable_mul u.memLp_two_laplacianFun

@[simp]
theorem contFun_zero (x : EuclideanSpace ℝ (Fin 3)) : (0 : SpaceD).contFun x = 0 := by
  have h0 : (0 : SpaceD) = ofTestFunction 0 := by
    refine SpaceD.ext ?_ ?_
    · rw [zero_d12]; dsimp only [ofTestFunction]
      exact (map_zero (TauCeti.D1p0.ofTestFunctionₗ
        (volume : Measure (EuclideanSpace ℝ (Fin 3)))
        (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) 2)).symm
    · rw [zero_laplacian]
      refine Lp.ext ?_
      filter_upwards [laplacianFun_ofTestFunction_ae 0, Lp.coeFn_zero ℝ 2 volume] with y hy h0
      have hy' : (ofTestFunction 0).laplacian y =
          Δ ((0 : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) : _ → ℝ) y := hy
      rw [h0, Pi.zero_apply, hy', FunLike.coe_zero]
      change (0 : ℝ) = Δ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)) y
      rw [laplacian_const (E := EuclideanSpace ℝ (Fin 3)) (c := (0 : ℝ)), Pi.zero_apply]
  rw [h0, contFun_ofTestFunction, FunLike.coe_zero, Pi.zero_apply]

theorem contFun_add (u v : SpaceD) (x : EuclideanSpace ℝ (Fin 3)) :
    (u + v).contFun x = u.contFun x + v.contFun x := by
  rw [contFun_def, contFun_def, contFun_def]
  have h1 : (∫ y, ⟪coulombGrad 1 (x - y), (u + v).gradFun y⟫_ℝ) =
      (∫ y, ⟪coulombGrad 1 (x - y), u.gradFun y⟫_ℝ) +
        ∫ y, ⟪coulombGrad 1 (x - y), v.gradFun y⟫_ℝ := by
    rw [← integral_add (integrable_coulombGrad_inner u x) (integrable_coulombGrad_inner v x)]
    refine integral_congr_ae ((gradFun_add_ae u v).mono fun y hy ↦ ?_)
    dsimp only; rw [hy, inner_add_right]
  have h2 : (∫ y, coulombLaplacian 1 (x - y) * (u + v).laplacianFun y) =
      (∫ y, coulombLaplacian 1 (x - y) * u.laplacianFun y) +
        ∫ y, coulombLaplacian 1 (x - y) * v.laplacianFun y := by
    rw [← integral_add (integrable_coulombLaplacian_mul u x) (integrable_coulombLaplacian_mul v x)]
    refine integral_congr_ae ((laplacianFun_add_ae u v).mono fun y hy ↦ ?_)
    dsimp only; rw [hy, mul_add]
  rw [h1, h2]
  ring

theorem contFun_smul (c : ℝ) (u : SpaceD) (x : EuclideanSpace ℝ (Fin 3)) :
    (c • u).contFun x = c * u.contFun x := by
  rw [contFun_def, contFun_def]
  have h1 : (∫ y, ⟪coulombGrad 1 (x - y), (c • u).gradFun y⟫_ℝ) =
      c * ∫ y, ⟪coulombGrad 1 (x - y), u.gradFun y⟫_ℝ := by
    rw [← integral_const_mul]
    refine integral_congr_ae ((gradFun_smul_ae c u).mono fun y hy ↦ ?_)
    dsimp only; rw [hy, inner_smul_right]
  have h2 : (∫ y, coulombLaplacian 1 (x - y) * (c • u).laplacianFun y) =
      c * ∫ y, coulombLaplacian 1 (x - y) * u.laplacianFun y := by
    rw [← integral_const_mul]
    refine integral_congr_ae ((laplacianFun_smul_ae c u).mono fun y hy ↦ ?_)
    dsimp only; rw [hy]; ring
  rw [h1, h2]
  ring

theorem contFun_neg (u : SpaceD) (x : EuclideanSpace ℝ (Fin 3)) :
    (-u).contFun x = -u.contFun x := by
  have h1 : (-u : SpaceD) = (-1 : ℝ) • u := by ext <;> simp
  rw [h1, contFun_smul, neg_one_mul]

theorem contFun_sub (u v : SpaceD) (x : EuclideanSpace ℝ (Fin 3)) :
    (u - v).contFun x = u.contFun x - v.contFun x := by
  rw [sub_eq_add_neg, contFun_add, contFun_neg, sub_eq_add_neg]

private theorem l2_inner_le {F : Type*} [NormedAddCommGroup F]
    {f g : EuclideanSpace ℝ (Fin 3) → F} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (∫ y, ‖f y‖ * ‖g y‖) ≤ (eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal := by
  have he1 : (eLpNorm f 2 volume).toReal ^ 2 = ∫ y, ‖f y‖ ^ 2 := by
    have hi : 0 ≤ ∫ y, ‖f y‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hi _), ← Real.rpow_natCast _ 2,
      Nat.cast_ofNat, Real.rpow_inv_rpow hi two_ne_zero]
  have he2 : (eLpNorm g 2 volume).toReal ^ 2 = ∫ y, ‖g y‖ ^ 2 := by
    have hi : 0 ≤ ∫ y, ‖g y‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    rw [hg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hi _), ← Real.rpow_natCast _ 2,
      Nat.cast_ofNat, Real.rpow_inv_rpow hi two_ne_zero]
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf.norm hg.norm
  rw [← he1, ← he2, ← mul_pow] at hcs
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hcs

/-- Canonical uniform $L^\infty$ embedding constant for `contFun` wrt `normD 1`. -/
def contFunBoundConst : ℝ :=
  (4 * Real.pi)⁻¹ * √((eLpNorm (coulombGrad 1) 2 volume).toReal ^ 2 +
    (eLpNorm (coulombLaplacian 1) 2 volume).toReal ^ 2)

theorem contFunBoundConst_nonneg : 0 ≤ contFunBoundConst := by
  rw [contFunBoundConst]
  positivity

theorem abs_contFun_le_normD (u : SpaceD) (x : EuclideanSpace ℝ (Fin 3)) :
    |u.contFun x| ≤ contFunBoundConst * normD 1 u := by
  have hK1 : MemLp (fun y ↦ coulombGrad 1 (x - y)) 2 volume :=
    (memLp_coulombGrad one_pos).comp_measurePreserving
      (Measure.measurePreserving_sub_left volume x)
  have hK2 : MemLp (fun y ↦ coulombLaplacian 1 (x - y)) 2 volume :=
    (memLp_coulombLaplacian one_pos).comp_measurePreserving
      (Measure.measurePreserving_sub_left volume x)
  have heK1 : eLpNorm (fun y ↦ coulombGrad 1 (x - y)) 2 volume =
      eLpNorm (coulombGrad 1) 2 volume :=
    eLpNorm_comp_measurePreserving (memLp_coulombGrad one_pos).aestronglyMeasurable
      (Measure.measurePreserving_sub_left volume x)
  have heK2 : eLpNorm (fun y ↦ coulombLaplacian 1 (x - y)) 2 volume =
      eLpNorm (coulombLaplacian 1) 2 volume :=
    eLpNorm_comp_measurePreserving (memLp_coulombLaplacian one_pos).aestronglyMeasurable
      (Measure.measurePreserving_sub_left volume x)
  have hnu1 : (eLpNorm u.gradFun 2 volume).toReal = ‖u.d12‖ := by
    have hnorm : ‖gradLp u‖ = ‖u.d12‖ := by rw [Submodule.norm_coe]
    rw [← hnorm, Lp.norm_def, gradFun]
    simp [Opens.coe_top]
  have hnu2 : (eLpNorm u.laplacianFun 2 volume).toReal = ‖u.laplacian‖ := by
    rw [Lp.norm_def, laplacianFun]
  have ht1 : |∫ y, ⟪coulombGrad 1 (x - y), u.gradFun y⟫_ℝ| ≤
      (eLpNorm (coulombGrad 1) 2 volume).toReal * ‖u.d12‖ := by
    calc |∫ y, ⟪coulombGrad 1 (x - y), u.gradFun y⟫_ℝ|
        = ‖∫ y, ⟪coulombGrad 1 (x - y), u.gradFun y⟫_ℝ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ y, ‖⟪coulombGrad 1 (x - y), u.gradFun y⟫_ℝ‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, ‖coulombGrad 1 (x - y)‖ * ‖u.gradFun y‖ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (hK1.norm.integrable_mul u.memLp_two_gradFun.norm)
            (ae_of_all _ fun y ↦ by
              dsimp only; rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
      _ ≤ (eLpNorm (fun y ↦ coulombGrad 1 (x - y)) 2 volume).toReal *
            (eLpNorm u.gradFun 2 volume).toReal :=
          l2_inner_le hK1 u.memLp_two_gradFun
      _ = (eLpNorm (coulombGrad 1) 2 volume).toReal * ‖u.d12‖ := by rw [heK1, hnu1]
  have ht2 : |∫ y, coulombLaplacian 1 (x - y) * u.laplacianFun y| ≤
      (eLpNorm (coulombLaplacian 1) 2 volume).toReal * ‖u.laplacian‖ := by
    calc |∫ y, coulombLaplacian 1 (x - y) * u.laplacianFun y|
        = ‖∫ y, coulombLaplacian 1 (x - y) * u.laplacianFun y‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ y, ‖coulombLaplacian 1 (x - y) * u.laplacianFun y‖ := norm_integral_le_integral_norm _
      _ = ∫ y, ‖coulombLaplacian 1 (x - y)‖ * ‖u.laplacianFun y‖ := by
          simp_rw [norm_mul]
      _ ≤ (eLpNorm (fun y ↦ coulombLaplacian 1 (x - y)) 2 volume).toReal *
            (eLpNorm u.laplacianFun 2 volume).toReal :=
          l2_inner_le hK2 u.memLp_two_laplacianFun
      _ = (eLpNorm (coulombLaplacian 1) 2 volume).toReal * ‖u.laplacian‖ := by rw [heK2, hnu2]
  have hcs_alg : (eLpNorm (coulombGrad 1) 2 volume).toReal * ‖u.d12‖ +
      (eLpNorm (coulombLaplacian 1) 2 volume).toReal * ‖u.laplacian‖ ≤
      √((eLpNorm (coulombGrad 1) 2 volume).toReal ^ 2 +
        (eLpNorm (coulombLaplacian 1) 2 volume).toReal ^ 2) * normD 1 u := by
    set A := (eLpNorm (coulombGrad 1) 2 volume).toReal
    set B := (eLpNorm (coulombLaplacian 1) 2 volume).toReal
    have hA : 0 ≤ A := ENNReal.toReal_nonneg
    have hB : 0 ≤ B := ENNReal.toReal_nonneg
    have hsq : (A * ‖u.d12‖ + B * ‖u.laplacian‖) ^ 2 ≤
        (√(A ^ 2 + B ^ 2) * normD 1 u) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), normD_sq, one_pow, one_mul]
      have hd : 0 ≤ (A * ‖u.laplacian‖ - B * ‖u.d12‖) ^ 2 := sq_nonneg _
      nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (Real.sqrt_nonneg _) (normD_nonneg 1 u)) hsq
  rw [contFun_def, abs_mul, abs_of_pos (inv_pos.mpr (by positivity : 0 < 4 * Real.pi)),
    contFunBoundConst, mul_assoc]
  have hsum : |(-∫ y, ⟪coulombGrad 1 (x - y), u.gradFun y⟫_ℝ) +
      ∫ y, coulombLaplacian 1 (x - y) * u.laplacianFun y| ≤
      |∫ y, ⟪coulombGrad 1 (x - y), u.gradFun y⟫_ℝ| +
        |∫ y, coulombLaplacian 1 (x - y) * u.laplacianFun y| := by
    simpa [abs_neg] using abs_add_le
      (-∫ y, ⟪coulombGrad 1 (x - y), u.gradFun y⟫_ℝ)
      (∫ y, coulombLaplacian 1 (x - y) * u.laplacianFun y)
  exact mul_le_mul_of_nonneg_left (hsum.trans ((add_le_add ht1 ht2).trans hcs_alg))
    (by positivity : 0 ≤ (4 * Real.pi)⁻¹)

theorem abs_contFun_le_normD_of_pos {a : ℝ} (ha : 0 < a) (u : SpaceD)
    (x : EuclideanSpace ℝ (Fin 3)) :
    |u.contFun x| ≤ contFunBoundConst * max 1 a⁻¹ * normD a u := by
  calc |u.contFun x| ≤ contFunBoundConst * normD 1 u := abs_contFun_le_normD u x
    _ ≤ contFunBoundConst * (max 1 a⁻¹ * normD a u) :=
        mul_le_mul_of_nonneg_left (normD_one_le_of_pos ha u) contFunBoundConst_nonneg
    _ = contFunBoundConst * max 1 a⁻¹ * normD a u := by ring

end SpaceD

end Papers.arxiv_2607_05919

end
