module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: İsmail Burak Ateş, Şengül Kuru, Javier
   Negro, Efe Serbest, "Pöschl-Teller type of Jaynes-Cummings Hamiltonians: SUSY
   transformations", arXiv:2610.39401 (v1), https://arxiv.org/abs/2610.39401v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39401.DecreasingHierarchy
public import PaperLib.Analysis.ODE.CrumDarboux
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Integral.Exp.Decay
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Hyperbolic Pöschl–Teller Hamiltonians, Bound States, and Coherent States

Formalization of the hyperbolic Pöschl–Teller (hPT) scalar shape-invariant hierarchy, its
realization on `C^∞(ℝ, ℂ)` as a `DecreasingHierarchy`, the finite orthonormal ladder of `L²(ℝ)`
bound states `ψ_ℓ^n` (`n < ℓ`), and Klauder–Perelomov coherent states `ψ_ξ^{hPT}` with unit
norm.

## Main declarations

* `Papers.arxiv_2610_39401.hptPotential`, `Papers.arxiv_2610_39401.hptOp`,
  `Papers.arxiv_2610_39401.hptBPlus`, `Papers.arxiv_2610_39401.hptBMinus`: hyperbolic
  Pöschl–Teller potential, Schrödinger operator via `ODE.schrodingerOp`, and ladder differential
  operators with pointwise double factorization (`hptOp_eq_hptBPlus_hptBMinus`,
  `hptOp_eq_hptBMinus_hptBPlus`) and Darboux link
  `darbouxPotential_zero_cosh_eq_hptPotential_one`.
* `Papers.arxiv_2610_39401.SmoothHPT`, `Papers.arxiv_2610_39401.hptOpSmooth`,
  `Papers.arxiv_2610_39401.hptBPlusSmooth`, `Papers.arxiv_2610_39401.hptBMinusSmooth`,
  `Papers.arxiv_2610_39401.hptHierarchy`: `DecreasingHierarchy` realization on `C^∞(ℝ, ℂ)`
  with `lam j = (j : ℝ) ^ 2`.
* `Papers.arxiv_2610_39401.hptBoundFn`, `Papers.arxiv_2610_39401.hptBoundLp`,
  `Papers.arxiv_2610_39401.orthonormal_hptBoundLp`: concrete `L²(ℝ)` bound states `ψ_ℓ^n`
  (`n < ℓ`), ladder actions, eigenvalue equation, and finite-ladder orthonormality.
* `Papers.arxiv_2610_39401.hptCoherentParam`, `Papers.arxiv_2610_39401.hptCoherentCoeff`,
  `Papers.arxiv_2610_39401.hptCoherentState`, `Papers.arxiv_2610_39401.norm_hptCoherentState`:
  Klauder–Perelomov parameter `ξ`, coherent expansion coefficients `C_ℓ^n(ξ)` and
  `C_{ℓ+k}^n(ξ)`, and normalized coherent states in `L²(ℝ)`.

## Source correspondence

- Compiled source `26_JC_PT_29octubre_arxiv.tex` (`arXiv:2610.39401v1`), §3.2 (`lines 885–916`)
  and §3.3 (`lines 966–993`):
  - Double factorization `\ref{hpt}`, `\ref{apt}` (`lines 888–895`);
  - Finite bound-state spectrum `E_ℓ^n = -(ℓ - n)²` for `n < ℓ` (`lines 896–902`);
  - Klauder–Perelomov coherent states `\ref{cohhptKP}`, `\ref{xih}`, `\ref{cohhptKPc}`
    (`lines 905–912`, `968–970`, `991–993`).

## Formalization Notes

The prose sentence on line 914 of `26_JC_PT_29octubre_arxiv.tex` writes `λ_ℓ = -ℓ²`, whereas
`\ref{apt}` (line 894) and `\ref{Hed}` (line 898) specify `λ_ℓ = ℓ²`; this module formalizes
`λ_ℓ = ℓ²`.
-/

public section

open Filter MeasureTheory
open scoped ContDiff Topology

namespace Papers.arxiv_2610_39401

/-! ### 1. Differential Operators and Double Factorization -/

/-- Hyperbolic Pöschl–Teller potential `U_ℓ(x) = -ℓ (ℓ + 1) / cosh(x)^2`. -/
noncomputable def hptPotential (ℓ x : ℝ) : ℝ :=
  -(ℓ * (ℓ + 1)) / Real.cosh x ^ 2

/-- Defining equality for `hptPotential`. -/
theorem hptPotential_def (ℓ : ℝ) :
    hptPotential ℓ = fun x ↦ -(ℓ * (ℓ + 1)) / Real.cosh x ^ 2 := by
  funext x; exact hptPotential.eq_1 ℓ x

@[simp]
theorem hptPotential_apply (ℓ x : ℝ) :
    hptPotential ℓ x = -(ℓ * (ℓ + 1)) / Real.cosh x ^ 2 := by
  exact hptPotential.eq_1 ℓ x

/-- Hyperbolic Pöschl–Teller Schrödinger operator `H_ℓ = -d²/dx² - ℓ(ℓ+1)/cosh²(x)`. -/
noncomputable def hptOp (ℓ : ℝ) : (ℝ → ℝ) → ℝ → ℝ :=
  ODE.schrodingerOp (hptPotential ℓ)

/-- Defining equality for `hptOp`. -/
theorem hptOp_def (ℓ : ℝ) : hptOp ℓ = ODE.schrodingerOp (hptPotential ℓ) := by
  exact hptOp.eq_1 ℓ

@[simp]
theorem hptOp_apply (ℓ : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    hptOp ℓ φ x = -deriv (deriv φ) x + -(ℓ * (ℓ + 1)) / Real.cosh x ^ 2 * φ x := by
  rw [hptOp_def, ODE.schrodingerOp_apply, hptPotential_apply]

/-- Raising first-order factorization operator `B_ℓ^+ φ(x) = -φ'(x) + ℓ tanh(x) φ(x)`. -/
noncomputable def hptBPlus (ℓ : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv φ x + ℓ * Real.tanh x * φ x

/-- Defining equality for `hptBPlus`. -/
theorem hptBPlus_def (ℓ : ℝ) (φ : ℝ → ℝ) :
    hptBPlus ℓ φ = fun x ↦ -deriv φ x + ℓ * Real.tanh x * φ x := by
  funext x; exact hptBPlus.eq_1 ℓ φ x

@[simp]
theorem hptBPlus_apply (ℓ : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    hptBPlus ℓ φ x = -deriv φ x + ℓ * Real.tanh x * φ x := by
  exact hptBPlus.eq_1 ℓ φ x

/-- Lowering first-order factorization operator `B_ℓ^- φ(x) = φ'(x) + ℓ tanh(x) φ(x)`. -/
noncomputable def hptBMinus (ℓ : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv φ x + ℓ * Real.tanh x * φ x

/-- Defining equality for `hptBMinus`. -/
theorem hptBMinus_def (ℓ : ℝ) (φ : ℝ → ℝ) :
    hptBMinus ℓ φ = fun x ↦ deriv φ x + ℓ * Real.tanh x * φ x := by
  funext x; exact hptBMinus.eq_1 ℓ φ x

@[simp]
theorem hptBMinus_apply (ℓ : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    hptBMinus ℓ φ x = deriv φ x + ℓ * Real.tanh x * φ x := by
  exact hptBMinus.eq_1 ℓ φ x

/-- Scalar homogeneity of `hptBPlus`. -/
theorem hptBPlus_smul (ℓ c : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    hptBPlus ℓ (fun t ↦ c * φ t) x = c * hptBPlus ℓ φ x := by
  simp [deriv_const_mul_field]; ring

/-- Scalar homogeneity of `hptBMinus`. -/
theorem hptBMinus_smul (ℓ c : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    hptBMinus ℓ (fun t ↦ c * φ t) x = c * hptBMinus ℓ φ x := by
  simp [deriv_const_mul_field]; ring

private lemma hasDerivAt_of_contDiffAt_two {φ : ℝ → ℝ} {x : ℝ} (hφ : ContDiffAt ℝ 2 φ x) :
    HasDerivAt φ (deriv φ x) x ∧ HasDerivAt (deriv φ) (deriv (deriv φ) x) x :=
  ⟨(hφ.differentiableAt (by simp)).hasDerivAt,
    ((hφ.derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt (by simp)).hasDerivAt⟩

/-- First hyperbolic Pöschl–Teller factorization `H_ℓ = B_ℓ^+ B_ℓ^- - ℓ²`. -/
theorem hptOp_eq_hptBPlus_hptBMinus {ℓ : ℝ} {φ : ℝ → ℝ} {x : ℝ} (hφ : ContDiffAt ℝ 2 φ x) :
    hptOp ℓ φ x = hptBPlus ℓ (hptBMinus ℓ φ) x - ℓ ^ 2 * φ x := by
  obtain ⟨hd1, hd2⟩ := hasDerivAt_of_contDiffAt_two hφ
  have hdBm : HasDerivAt (hptBMinus ℓ φ)
      (deriv (deriv φ) x +
        ((ℓ * (1 / Real.cosh x ^ 2)) * φ x + (ℓ * Real.tanh x) * deriv φ x)) x := by
    simpa only [hptBMinus_def] using
      hd2.fun_add (((Real.hasDerivAt_tanh x).const_mul ℓ).fun_mul hd1)
  have hsq : Real.tanh x * Real.tanh x = 1 - 1 / Real.cosh x ^ 2 := by
    linarith [Real.one_sub_tanh_sq x, show Real.tanh x ^ 2 = Real.tanh x * Real.tanh x from sq _]
  rw [hptBPlus_apply, hdBm.deriv, hptBMinus_apply, hptOp_apply]
  calc
    -deriv (deriv φ) x + -(ℓ * (ℓ + 1)) / Real.cosh x ^ 2 * φ x
      = -deriv (deriv φ) x - ℓ * (1 / Real.cosh x ^ 2) * φ x +
          ℓ ^ 2 * (1 - 1 / Real.cosh x ^ 2) * φ x - ℓ ^ 2 * φ x := by ring
    _ = -(deriv (deriv φ) x + (ℓ * (1 / Real.cosh x ^ 2) * φ x + ℓ * Real.tanh x * deriv φ x)) +
          ℓ * Real.tanh x * (deriv φ x + ℓ * Real.tanh x * φ x) - ℓ ^ 2 * φ x := by
        rw [← hsq]; ring

/-- Second hyperbolic Pöschl–Teller factorization `H_ℓ = B_{ℓ+1}^- B_{ℓ+1}^+ - (ℓ+1)²`. -/
theorem hptOp_eq_hptBMinus_hptBPlus {ℓ : ℝ} {φ : ℝ → ℝ} {x : ℝ} (hφ : ContDiffAt ℝ 2 φ x) :
    hptOp ℓ φ x = hptBMinus (ℓ + 1) (hptBPlus (ℓ + 1) φ) x - (ℓ + 1) ^ 2 * φ x := by
  obtain ⟨hd1, hd2⟩ := hasDerivAt_of_contDiffAt_two hφ
  have hdBp : HasDerivAt (hptBPlus (ℓ + 1) φ)
      (-deriv (deriv φ) x +
        (((ℓ + 1) * (1 / Real.cosh x ^ 2)) * φ x + ((ℓ + 1) * Real.tanh x) * deriv φ x)) x := by
    simpa only [hptBPlus_def] using
      hd2.fun_neg.fun_add (((Real.hasDerivAt_tanh x).const_mul (ℓ + 1)).fun_mul hd1)
  have hsq : Real.tanh x * Real.tanh x = 1 - 1 / Real.cosh x ^ 2 := by
    linarith [Real.one_sub_tanh_sq x, show Real.tanh x ^ 2 = Real.tanh x * Real.tanh x from sq _]
  rw [hptBMinus_apply, hdBp.deriv, hptBPlus_apply, hptOp_apply]
  calc
    -deriv (deriv φ) x + -(ℓ * (ℓ + 1)) / Real.cosh x ^ 2 * φ x
      = -deriv (deriv φ) x + (ℓ + 1) * (1 / Real.cosh x ^ 2) * φ x +
          (ℓ + 1) ^ 2 * (1 - 1 / Real.cosh x ^ 2) * φ x - (ℓ + 1) ^ 2 * φ x := by ring
    _ = (-deriv (deriv φ) x + ((ℓ + 1) * (1 / Real.cosh x ^ 2) * φ x +
            (ℓ + 1) * Real.tanh x * deriv φ x)) +
          (ℓ + 1) * Real.tanh x * (-deriv φ x + (ℓ + 1) * Real.tanh x * φ x) -
          (ℓ + 1) ^ 2 * φ x := by rw [← hsq]; ring

/-- Darboux link to `CrumDarboux`: the Darboux potential of `U = 0` at `φ₀ = cosh` equals
the `ℓ = 1` hyperbolic Pöschl–Teller potential. -/
theorem darbouxPotential_zero_cosh_eq_hptPotential_one (x : ℝ) :
    ODE.darbouxPotential 0 Real.cosh x = hptPotential 1 x := by
  rw [(ODE.freeParticle_cosh_poschlTeller_witness x).2.1, hptPotential_apply]; ring

/-- Smoothness of `t ↦ Real.cosh t ^ r` for any real exponent `r`. -/
theorem contDiff_cosh_rpow (r : ℝ) : ContDiff ℝ (∞ : ℕ∞ω) (fun t ↦ Real.cosh t ^ r) :=
  contDiff_iff_contDiffAt.mpr fun t ↦
    (Real.contDiffAt_rpow_const_of_ne (Real.cosh_pos t).ne').comp t Real.contDiff_cosh.contDiffAt

/-- Ground-state annihilation `B_j^- (cosh^{-j}) = 0` for every real `j`. -/
theorem hptBMinus_cosh_neg (j x : ℝ) : hptBMinus j (fun t ↦ Real.cosh t ^ (-j)) x = 0 := by
  have hd : HasDerivAt (fun t ↦ Real.cosh t ^ (-j))
      (-j * Real.cosh x ^ (-j - 1) * Real.sinh x) x :=
    ((Real.hasDerivAt_cosh x).rpow_const (Or.inl (Real.cosh_pos x).ne')).congr_deriv (by ring)
  have hrpow : Real.cosh x ^ (-j - 1) * Real.sinh x = Real.tanh x * Real.cosh x ^ (-j) := by
    rw [sub_eq_add_neg, Real.rpow_add (Real.cosh_pos x), Real.rpow_neg_one,
      Real.tanh_eq_sinh_div_cosh]; ring
  rw [hptBMinus_apply, hd.deriv,
    show -j * Real.cosh x ^ (-j - 1) * Real.sinh x =
      -j * (Real.cosh x ^ (-j - 1) * Real.sinh x) by ring, hrpow]; ring

/-- Ground-state eigenvalue equation `H_j (cosh^{-j}) = -j² cosh^{-j}` for every real `j`. -/
theorem hptOp_cosh_neg (j x : ℝ) :
    hptOp j (fun t ↦ Real.cosh t ^ (-j)) x = -(j ^ 2) * Real.cosh x ^ (-j) := by
  rw [hptOp_eq_hptBPlus_hptBMinus ((contDiff_cosh_rpow (-j)).contDiffAt.of_le (by simp)),
    show hptBMinus j (fun t ↦ Real.cosh t ^ (-j)) = 0 from funext (hptBMinus_cosh_neg j)]
  simp [hptBPlus_apply]

/-! ### 2. Smooth Carrier `SmoothHPT` and `DecreasingHierarchy` Realization -/

/-- Smooth complex-valued functions `C^∞(ℝ, ℂ)`, forming the domain of the hyperbolic
Pöschl–Teller differential hierarchy. -/
structure SmoothHPT where
  /-- Underlying smooth function `ℝ → ℂ`. -/
  toFun : ℝ → ℂ
  /-- Infinite differentiability witness. -/
  contDiff' : ContDiff ℝ (∞ : ℕ∞ω) toFun

instance : CoeFun SmoothHPT (fun _ ↦ ℝ → ℂ) := ⟨SmoothHPT.toFun⟩

/-- Extensionality for `SmoothHPT`. -/
@[ext]
theorem SmoothHPT.ext {f g : SmoothHPT} (h : ∀ x : ℝ, f x = g x) : f = g := by
  cases f; cases g; congr 1; exact funext h

/-- Injectivity of `SmoothHPT.toFun`. -/
theorem SmoothHPT.toFun_injective : Function.Injective SmoothHPT.toFun :=
  fun _ _ h ↦ SmoothHPT.ext (congrFun h)

instance : Zero SmoothHPT := ⟨⟨fun _ ↦ 0, contDiff_zero_fun⟩⟩
instance : Add SmoothHPT := ⟨fun f g ↦ ⟨f.toFun + g.toFun, ContDiff.add f.contDiff' g.contDiff'⟩⟩
instance : Neg SmoothHPT := ⟨fun f ↦ ⟨-f.toFun, ContDiff.neg f.contDiff'⟩⟩
instance : Sub SmoothHPT := ⟨fun f g ↦ ⟨f.toFun - g.toFun, ContDiff.sub f.contDiff' g.contDiff'⟩⟩
instance : SMul ℕ SmoothHPT := ⟨fun n f ↦ ⟨n • f.toFun, ContDiff.const_smul n f.contDiff'⟩⟩
instance : SMul ℤ SmoothHPT := ⟨fun n f ↦ ⟨n • f.toFun, ContDiff.const_smul n f.contDiff'⟩⟩
instance : SMul ℂ SmoothHPT := ⟨fun c f ↦ ⟨c • f.toFun, ContDiff.const_smul c f.contDiff'⟩⟩

instance : AddCommGroup SmoothHPT :=
  SmoothHPT.toFun_injective.addCommGroup SmoothHPT.toFun rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℂ SmoothHPT :=
  SmoothHPT.toFun_injective.module ℂ
    { toFun := SmoothHPT.toFun, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

@[simp]
theorem SmoothHPT.mk_apply (f : ℝ → ℂ) (hf : ContDiff ℝ (∞ : ℕ∞ω) f) (x : ℝ) :
    SmoothHPT.mk f hf x = f x := rfl

@[simp] theorem SmoothHPT.zero_apply (x : ℝ) : (0 : SmoothHPT) x = 0 := rfl
@[simp] theorem SmoothHPT.add_apply (f g : SmoothHPT) (x : ℝ) : (f + g) x = f x + g x := rfl
@[simp] theorem SmoothHPT.neg_apply (f : SmoothHPT) (x : ℝ) : (-f) x = -f x := rfl
@[simp] theorem SmoothHPT.sub_apply (f g : SmoothHPT) (x : ℝ) : (f - g) x = f x - g x := rfl
@[simp] theorem SmoothHPT.smul_apply (c : ℂ) (f : SmoothHPT) (x : ℝ) : (c • f) x = c * f x := rfl

private lemma contDiff_ofReal_comp {g : ℝ → ℝ} (hg : ContDiff ℝ (∞ : ℕ∞ω) g) :
    ContDiff ℝ (∞ : ℕ∞ω) (fun x : ℝ ↦ (g x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hg

private lemma contDiff_hptPotential (ℓ : ℝ) : ContDiff ℝ (∞ : ℕ∞ω) (hptPotential ℓ) := by
  rw [hptPotential_def]
  exact ContDiff.div contDiff_const (Real.contDiff_cosh.pow 2)
    fun x ↦ pow_ne_zero 2 (Real.cosh_pos x).ne'

private lemma contDiff_deriv_of_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ (∞ : ℕ∞ω) f) : ContDiff ℝ (∞ : ℕ∞ω) (deriv f) :=
  (contDiff_infty_iff_deriv.mp hf).2

private lemma deriv_add_smooth {f g : ℝ → ℂ}
    (hf : ContDiff ℝ (∞ : ℕ∞ω) f) (hg : ContDiff ℝ (∞ : ℕ∞ω) g) (x : ℝ) :
    deriv (f + g) x = deriv f x + deriv g x :=
  deriv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)

private lemma deriv_smul_smooth (c : ℂ) {f : ℝ → ℂ} (hf : ContDiff ℝ (∞ : ℕ∞ω) f) (x : ℝ) :
    deriv (c • f) x = c * deriv f x :=
  (by simpa [smul_eq_mul] using (hf.differentiable (by simp) x).hasDerivAt.const_mul c :
    HasDerivAt (fun t ↦ c * f t) (c * deriv f x) x).deriv

/-- Smooth Schrödinger operator `H_j` on `SmoothHPT`. -/
noncomputable def hptOpSmooth (j : ℤ) : SmoothHPT →ₗ[ℂ] SmoothHPT where
  toFun f :=
    ⟨fun x ↦ -deriv (deriv f) x + (hptPotential j x : ℂ) * f x,
      ContDiff.add
        (ContDiff.neg (contDiff_deriv_of_smooth (contDiff_deriv_of_smooth f.contDiff')))
        (ContDiff.mul (contDiff_ofReal_comp (contDiff_hptPotential j)) f.contDiff')⟩
  map_add' f g := by
    ext x; dsimp only
    have hd2 : deriv (deriv (f.toFun + g.toFun)) x =
        deriv (deriv f.toFun) x + deriv (deriv g.toFun) x := by
      rw [show deriv (f.toFun + g.toFun) = deriv f.toFun + deriv g.toFun from
        funext (deriv_add_smooth f.contDiff' g.contDiff')]
      exact deriv_add_smooth (contDiff_deriv_of_smooth f.contDiff')
        (contDiff_deriv_of_smooth g.contDiff') x
    change -deriv (deriv (f.toFun + g.toFun)) x + (hptPotential j x : ℂ) * (f x + g x) =
      (-deriv (deriv f.toFun) x + (hptPotential j x : ℂ) * f x) +
        (-deriv (deriv g.toFun) x + (hptPotential j x : ℂ) * g x)
    rw [hd2]; ring
  map_smul' c f := by
    ext x; dsimp only
    have hd2 : deriv (deriv (c • f.toFun)) x = c * deriv (deriv f.toFun) x := by
      rw [show deriv (c • f.toFun) = c • deriv f.toFun from
        funext (deriv_smul_smooth c f.contDiff')]
      exact deriv_smul_smooth c (contDiff_deriv_of_smooth f.contDiff') x
    change -deriv (deriv (c • f.toFun)) x + (hptPotential j x : ℂ) * (c * f x) =
      c * (-deriv (deriv f.toFun) x + (hptPotential j x : ℂ) * f x)
    rw [hd2]; ring

/-- Defining equality for `hptOpSmooth`. -/
theorem hptOpSmooth_def (j : ℤ) (f : SmoothHPT) (x : ℝ) :
    hptOpSmooth j f x = -deriv (deriv f) x + (hptPotential j x : ℂ) * f x :=
  congrFun (congrArg SmoothHPT.toFun (LinearMap.congr_fun (hptOpSmooth.eq_1 j) f)) x

@[simp]
theorem hptOpSmooth_apply (j : ℤ) (f : SmoothHPT) (x : ℝ) :
    hptOpSmooth j f x =
      -deriv (deriv f) x + -(j * (j + 1) : ℂ) / (Real.cosh x : ℂ) ^ 2 * f x := by
  rw [hptOpSmooth_def, hptPotential_apply]
  simp [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_pow, Complex.ofReal_intCast, Complex.ofReal_one]

/-- Smooth raising operator representing `B_{j+1}^+` on `SmoothHPT` (matching `Bp j`). -/
noncomputable def hptBPlusSmooth (j : ℤ) : SmoothHPT →ₗ[ℂ] SmoothHPT where
  toFun f :=
    ⟨fun x ↦ -deriv f x + ((j : ℂ) + 1) * (Real.tanh x : ℂ) * f x,
      ContDiff.add (ContDiff.neg (contDiff_deriv_of_smooth f.contDiff'))
        (ContDiff.mul (ContDiff.mul contDiff_const (contDiff_ofReal_comp Real.contDiff_tanh))
          f.contDiff')⟩
  map_add' f g := by
    ext x; dsimp only
    change -deriv (f.toFun + g.toFun) x + ((j : ℂ) + 1) * (Real.tanh x : ℂ) * (f x + g x) =
      (-deriv f.toFun x + ((j : ℂ) + 1) * (Real.tanh x : ℂ) * f x) +
        (-deriv g.toFun x + ((j : ℂ) + 1) * (Real.tanh x : ℂ) * g x)
    rw [deriv_add_smooth f.contDiff' g.contDiff' x]; ring
  map_smul' c f := by
    ext x; dsimp only
    change -deriv (c • f.toFun) x + ((j : ℂ) + 1) * (Real.tanh x : ℂ) * (c * f x) =
      c * (-deriv f.toFun x + ((j : ℂ) + 1) * (Real.tanh x : ℂ) * f x)
    rw [deriv_smul_smooth c f.contDiff' x]; ring

/-- Defining equality for `hptBPlusSmooth`. -/
theorem hptBPlusSmooth_def (j : ℤ) (f : SmoothHPT) (x : ℝ) :
    hptBPlusSmooth j f x = -deriv f x + ((j : ℂ) + 1) * (Real.tanh x : ℂ) * f x := by
  exact congrFun (congrArg SmoothHPT.toFun (LinearMap.congr_fun (hptBPlusSmooth.eq_1 j) f)) x

@[simp]
theorem hptBPlusSmooth_apply (j : ℤ) (f : SmoothHPT) (x : ℝ) :
    hptBPlusSmooth j f x = -deriv f x + ((j : ℂ) + 1) * (Real.tanh x : ℂ) * f x :=
  hptBPlusSmooth_def j f x

/-- Smooth lowering operator representing `B_{j+1}^-` on `SmoothHPT` (matching `Bm j`). -/
noncomputable def hptBMinusSmooth (j : ℤ) : SmoothHPT →ₗ[ℂ] SmoothHPT where
  toFun f :=
    ⟨fun x ↦ deriv f x + ((j : ℂ) + 1) * (Real.tanh x : ℂ) * f x,
      ContDiff.add (contDiff_deriv_of_smooth f.contDiff')
        (ContDiff.mul (ContDiff.mul contDiff_const (contDiff_ofReal_comp Real.contDiff_tanh))
          f.contDiff')⟩
  map_add' f g := by
    ext x; dsimp only
    change deriv (f.toFun + g.toFun) x + ((j : ℂ) + 1) * (Real.tanh x : ℂ) * (f x + g x) =
      (deriv f.toFun x + ((j : ℂ) + 1) * (Real.tanh x : ℂ) * f x) +
        (deriv g.toFun x + ((j : ℂ) + 1) * (Real.tanh x : ℂ) * g x)
    rw [deriv_add_smooth f.contDiff' g.contDiff' x]; ring
  map_smul' c f := by
    ext x; dsimp only
    change deriv (c • f.toFun) x + ((j : ℂ) + 1) * (Real.tanh x : ℂ) * (c * f x) =
      c * (deriv f.toFun x + ((j : ℂ) + 1) * (Real.tanh x : ℂ) * f x)
    rw [deriv_smul_smooth c f.contDiff' x]; ring

/-- Defining equality for `hptBMinusSmooth`. -/
theorem hptBMinusSmooth_def (j : ℤ) (f : SmoothHPT) (x : ℝ) :
    hptBMinusSmooth j f x = deriv f x + ((j : ℂ) + 1) * (Real.tanh x : ℂ) * f x := by
  exact congrFun (congrArg SmoothHPT.toFun (LinearMap.congr_fun (hptBMinusSmooth.eq_1 j) f)) x

@[simp]
theorem hptBMinusSmooth_apply (j : ℤ) (f : SmoothHPT) (x : ℝ) :
    hptBMinusSmooth j f x = deriv f x + ((j : ℂ) + 1) * (Real.tanh x : ℂ) * f x :=
  hptBMinusSmooth_def j f x

private lemma contDiff_re_of_smooth {f : ℝ → ℂ} (hf : ContDiff ℝ (∞ : ℕ∞ω) f) :
    ContDiff ℝ (∞ : ℕ∞ω) (fun x ↦ (f x).re) := Complex.reCLM.contDiff.comp hf

private lemma contDiff_im_of_smooth {f : ℝ → ℂ} (hf : ContDiff ℝ (∞ : ℕ∞ω) f) :
    ContDiff ℝ (∞ : ℕ∞ω) (fun x ↦ (f x).im) := Complex.imCLM.contDiff.comp hf

private lemma deriv_ofReal_comp {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (x : ℝ) :
    deriv (fun t ↦ (φ t : ℂ)) x = Complex.ofReal (deriv φ x) :=
  ((hφ x).hasDerivAt.ofReal_comp).deriv

private lemma deriv_re_add_im_mul_I {u v : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (x : ℝ) :
    deriv (fun t ↦ (u t : ℂ) + (v t : ℂ) * Complex.I) x =
      Complex.ofReal (deriv u x) + Complex.ofReal (deriv v x) * Complex.I :=
  (((hu x).hasDerivAt.ofReal_comp).fun_add
    (((hv x).hasDerivAt.ofReal_comp).mul_const Complex.I)).deriv

private lemma deriv_smooth_re_im {f : ℝ → ℂ} (hf : ContDiff ℝ (∞ : ℕ∞ω) f) (x : ℝ) :
    deriv f x =
      Complex.ofReal (deriv (fun t ↦ (f t).re) x) +
        Complex.ofReal (deriv (fun t ↦ (f t).im) x) * Complex.I := by
  have hfun : f = fun t ↦ ((f t).re : ℂ) + ((f t).im : ℂ) * Complex.I := by
    ext t; exact (Complex.re_add_im (f t)).symm
  conv_lhs => rw [hfun]
  exact deriv_re_add_im_mul_I ((contDiff_re_of_smooth hf).differentiable (by simp))
    ((contDiff_im_of_smooth hf).differentiable (by simp)) x

private lemma hptOpSmooth_re_im (j : ℤ) (f : SmoothHPT) (x : ℝ) :
    hptOpSmooth j f x =
      Complex.ofReal (hptOp j (fun t ↦ (f t).re) x) +
        Complex.ofReal (hptOp j (fun t ↦ (f t).im) x) * Complex.I := by
  have hfn : deriv f = fun t ↦ Complex.ofReal (deriv (fun s ↦ (f s).re) t) +
      Complex.ofReal (deriv (fun s ↦ (f s).im) t) * Complex.I :=
    funext (deriv_smooth_re_im f.contDiff')
  have hd2 : deriv (deriv f) x =
      Complex.ofReal (deriv (deriv (fun t ↦ (f t).re)) x) +
        Complex.ofReal (deriv (deriv (fun t ↦ (f t).im)) x) * Complex.I := by
    rw [hfn]
    exact deriv_re_add_im_mul_I
      ((contDiff_deriv_of_smooth (contDiff_re_of_smooth f.contDiff')).differentiable (by simp))
      ((contDiff_deriv_of_smooth (contDiff_im_of_smooth f.contDiff')).differentiable (by simp)) x
  rw [hptOpSmooth_def, hd2, hptOp_def, ODE.schrodingerOp_apply, ODE.schrodingerOp_apply]
  conv_lhs => rw [← Complex.re_add_im (f x)]
  simp only [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul]; ring

private lemma hptBPlusSmooth_re_im (j : ℤ) (f : SmoothHPT) (x : ℝ) :
    hptBPlusSmooth j f x =
      Complex.ofReal (hptBPlus ((j + 1 : ℤ) : ℝ) (fun t ↦ (f t).re) x) +
        Complex.ofReal (hptBPlus ((j + 1 : ℤ) : ℝ) (fun t ↦ (f t).im) x) * Complex.I := by
  rw [hptBPlusSmooth_def, deriv_smooth_re_im f.contDiff' x, hptBPlus_apply, hptBPlus_apply]
  have hj : (j : ℂ) + 1 = Complex.ofReal ((j + 1 : ℤ) : ℝ) := by push_cast; ring
  rw [hj]
  conv_lhs => rw [← Complex.re_add_im (f x)]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg]; ring

private lemma hptBMinusSmooth_re_im (j : ℤ) (f : SmoothHPT) (x : ℝ) :
    hptBMinusSmooth j f x =
      Complex.ofReal (hptBMinus ((j + 1 : ℤ) : ℝ) (fun t ↦ (f t).re) x) +
        Complex.ofReal (hptBMinus ((j + 1 : ℤ) : ℝ) (fun t ↦ (f t).im) x) * Complex.I := by
  rw [hptBMinusSmooth_def, deriv_smooth_re_im f.contDiff' x, hptBMinus_apply, hptBMinus_apply]
  have hj : (j : ℂ) + 1 = Complex.ofReal ((j + 1 : ℤ) : ℝ) := by push_cast; ring
  rw [hj]
  conv_lhs => rw [← Complex.re_add_im (f x)]
  simp only [Complex.ofReal_add, Complex.ofReal_mul]; ring

private lemma re_add_im_mul_I_re (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]; ring

private lemma re_add_im_mul_I_im (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
    Complex.I_im]; ring

private lemma smoothHPT_factor_right (j : ℤ) :
    hptOpSmooth (j + 1) =
      hptBPlusSmooth j ∘ₗ hptBMinusSmooth j - (((j + 1 : ℤ) : ℝ) ^ 2 : ℂ) • LinearMap.id := by
  apply LinearMap.ext; intro f; ext x
  let fr := fun t ↦ (f t).re
  let fi := fun t ↦ (f t).im
  have hfac_r := hptOp_eq_hptBPlus_hptBMinus (ℓ := ((j + 1 : ℤ) : ℝ))
    ((contDiff_re_of_smooth f.contDiff').contDiffAt (x := x) |>.of_le (by simp))
  have hfac_i := hptOp_eq_hptBPlus_hptBMinus (ℓ := ((j + 1 : ℤ) : ℝ))
    ((contDiff_im_of_smooth f.contDiff').contDiffAt (x := x) |>.of_le (by simp))
  have hre : (fun t ↦ (hptBMinusSmooth j f t).re) = hptBMinus ((j + 1 : ℤ) : ℝ) fr :=
    funext fun t ↦ by rw [hptBMinusSmooth_re_im, re_add_im_mul_I_re]
  have him : (fun t ↦ (hptBMinusSmooth j f t).im) = hptBMinus ((j + 1 : ℤ) : ℝ) fi :=
    funext fun t ↦ by rw [hptBMinusSmooth_re_im, re_add_im_mul_I_im]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]
  change hptOpSmooth (j + 1) f x =
    (hptBPlusSmooth j (hptBMinusSmooth j f) - (((j + 1 : ℤ) : ℝ) ^ 2 : ℂ) • f) x
  rw [SmoothHPT.sub_apply, SmoothHPT.smul_apply, hptOpSmooth_re_im, hptBPlusSmooth_re_im,
    hre, him, hfac_r, hfac_i]
  conv_rhs => rw [← Complex.re_add_im (f x)]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow]; ring

private lemma smoothHPT_factor_left (j : ℤ) :
    hptOpSmooth j =
      hptBMinusSmooth j ∘ₗ hptBPlusSmooth j - (((j + 1 : ℤ) : ℝ) ^ 2 : ℂ) • LinearMap.id := by
  apply LinearMap.ext; intro f; ext x
  let fr := fun t ↦ (f t).re
  let fi := fun t ↦ (f t).im
  have hfac_r := hptOp_eq_hptBMinus_hptBPlus (ℓ := (j : ℝ))
    ((contDiff_re_of_smooth f.contDiff').contDiffAt (x := x) |>.of_le (by simp))
  have hfac_i := hptOp_eq_hptBMinus_hptBPlus (ℓ := (j : ℝ))
    ((contDiff_im_of_smooth f.contDiff').contDiffAt (x := x) |>.of_le (by simp))
  have hre : (fun t ↦ (hptBPlusSmooth j f t).re) = hptBPlus ((j + 1 : ℤ) : ℝ) fr :=
    funext fun t ↦ by rw [hptBPlusSmooth_re_im, re_add_im_mul_I_re]
  have him : (fun t ↦ (hptBPlusSmooth j f t).im) = hptBPlus ((j + 1 : ℤ) : ℝ) fi :=
    funext fun t ↦ by rw [hptBPlusSmooth_re_im, re_add_im_mul_I_im]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]
  change hptOpSmooth j f x =
    (hptBMinusSmooth j (hptBPlusSmooth j f) - (((j + 1 : ℤ) : ℝ) ^ 2 : ℂ) • f) x
  rw [SmoothHPT.sub_apply, SmoothHPT.smul_apply, hptOpSmooth_re_im, hptBMinusSmooth_re_im,
    hre, him, show ((j + 1 : ℤ) : ℝ) = (j : ℝ) + 1 by push_cast; ring, hfac_r, hfac_i]
  conv_rhs => rw [← Complex.re_add_im (f x)]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow]; ring

/-- The hyperbolic Pöschl–Teller `DecreasingHierarchy` on `SmoothHPT` with `lam j = j²`. -/
noncomputable def hptHierarchy : DecreasingHierarchy (fun _ : ℤ ↦ SmoothHPT) where
  H := hptOpSmooth
  Bp := hptBPlusSmooth
  Bm := hptBMinusSmooth
  lam j := (j : ℝ) ^ 2
  factor_right j := by simpa using smoothHPT_factor_right j
  factor_left j := by simpa using smoothHPT_factor_left j

/-- Defining equalities for `hptHierarchy` components. -/
theorem hptHierarchy_def (j : ℤ) :
    hptHierarchy.H j = hptOpSmooth j ∧ hptHierarchy.Bp j = hptBPlusSmooth j ∧
      hptHierarchy.Bm j = hptBMinusSmooth j ∧ hptHierarchy.lam j = (j : ℝ) ^ 2 :=
  ⟨congrFun (congrArg DecreasingHierarchy.H hptHierarchy.eq_1) j,
   congrFun (congrArg DecreasingHierarchy.Bp hptHierarchy.eq_1) j,
   congrFun (congrArg DecreasingHierarchy.Bm hptHierarchy.eq_1) j,
   congrFun (congrArg DecreasingHierarchy.lam hptHierarchy.eq_1) j⟩

@[simp] theorem hptHierarchy_H (j : ℤ) : hptHierarchy.H j = hptOpSmooth j :=
  (hptHierarchy_def j).1
@[simp] theorem hptHierarchy_Bp (j : ℤ) : hptHierarchy.Bp j = hptBPlusSmooth j :=
  (hptHierarchy_def j).2.1
@[simp] theorem hptHierarchy_Bm (j : ℤ) : hptHierarchy.Bm j = hptBMinusSmooth j :=
  (hptHierarchy_def j).2.2.1
@[simp] theorem hptHierarchy_lam (j : ℤ) : hptHierarchy.lam j = (j : ℝ) ^ 2 :=
  (hptHierarchy_def j).2.2.2

/-- Action of `hptBPlusSmooth j` on a real smooth function equals `hptBPlus (j + 1)`. -/
theorem hptBPlusSmooth_ofReal (j : ℤ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (x : ℝ) :
    hptBPlusSmooth j (SmoothHPT.mk (fun t ↦ (φ t : ℂ)) (Complex.ofRealCLM.contDiff.comp hφ)) x =
      Complex.ofReal (hptBPlus ((j + 1 : ℤ) : ℝ) φ x) := by
  rw [hptBPlusSmooth_def, hptBPlus_apply]
  change -deriv (fun t ↦ (φ t : ℂ)) x + ((j : ℂ) + 1) * (Real.tanh x : ℂ) * (φ x : ℂ) = _
  rw [deriv_ofReal_comp (hφ.differentiable (by simp)) x,
    show (j : ℂ) + 1 = Complex.ofReal ((j + 1 : ℤ) : ℝ) by push_cast; ring]
  simp only [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul]

/-- Action of `hptBMinusSmooth j` on a real smooth function equals `hptBMinus (j + 1)`. -/
theorem hptBMinusSmooth_ofReal (j : ℤ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (x : ℝ) :
    hptBMinusSmooth j (SmoothHPT.mk (fun t ↦ (φ t : ℂ))
        (Complex.ofRealCLM.contDiff.comp hφ)) x =
      Complex.ofReal (hptBMinus ((j + 1 : ℤ) : ℝ) φ x) := by
  rw [hptBMinusSmooth_def, hptBMinus_apply]
  change deriv (fun t ↦ (φ t : ℂ)) x + ((j : ℂ) + 1) * (Real.tanh x : ℂ) * (φ x : ℂ) = _
  rw [deriv_ofReal_comp (hφ.differentiable (by simp)) x,
    show (j : ℂ) + 1 = Complex.ofReal ((j + 1 : ℤ) : ℝ) by push_cast; ring]
  simp only [Complex.ofReal_add, Complex.ofReal_mul]

/-! ### 3. Concrete `L²(ℝ)` Orthonormal Bound States `ψ_ℓ^n` (`n < ℓ`) -/

private lemma exp_abs_div_two_le_cosh (x : ℝ) : Real.exp |x| / 2 ≤ Real.cosh x := by
  rw [Real.cosh_eq]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-x)]
  · rw [abs_of_nonpos hx]; linarith [Real.exp_pos x]

/-- Exponential upper bound `cosh(x)^(-r) ≤ 2^r * exp(-r |x|)` for `0 ≤ r`. -/
theorem cosh_rpow_neg_le {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    Real.cosh x ^ (-r) ≤ 2 ^ r * Real.exp (-(r * |x|)) := by
  have hhalf : 0 < Real.exp |x| / 2 := by positivity
  have h1 : Real.cosh x ^ (-r) ≤ (Real.exp |x| / 2) ^ (-r) :=
    Real.rpow_le_rpow_of_nonpos hhalf (exp_abs_div_two_le_cosh x) (neg_nonpos.mpr hr)
  have h2 : (Real.exp |x| / 2) ^ (-r) = 2 ^ r * Real.exp (-(r * |x|)) := by
    rw [Real.rpow_neg hhalf.le, ← Real.inv_rpow hhalf.le, inv_div,
      Real.div_rpow (by positivity) (by positivity), ← Real.exp_mul, div_eq_mul_inv,
      ← Real.exp_neg]
    ring_nf
  exact h1.trans_eq h2

/-- Integrability of `cosh(x)^(-r)` on `ℝ` whenever `0 < r`. -/
theorem integrable_cosh_rpow_neg {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : ℝ ↦ Real.cosh x ^ (-r)) := by
  refine ((TauCeti.integrable_exp_neg_mul_abs hr).const_mul (2 ^ r)).mono'
    (contDiff_cosh_rpow (-r)).continuous.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.cosh_pos x).le _)]
  exact cosh_rpow_neg_le hr.le x

/-- Strict positivity of `∫ x, cosh(x)^(-r)` whenever `0 < r`. -/
theorem integral_cosh_rpow_neg_pos {r : ℝ} (hr : 0 < r) :
    0 < ∫ x : ℝ, Real.cosh x ^ (-r) := by
  rw [integral_pos_iff_support_of_nonneg
    (fun x ↦ Real.rpow_nonneg (Real.cosh_pos x).le _) (integrable_cosh_rpow_neg hr)]
  have hsupp : Function.support (fun x : ℝ ↦ Real.cosh x ^ (-r)) = Set.univ := by
    ext x; simp [(Real.rpow_pos_of_pos (Real.cosh_pos x) (-r)).ne']
  rw [hsupp]; simp

/-- Normalization constant `1 / √(∫ cosh(x)^(-2 j) dx)` for the ground state `ψ_j^0`. -/
noncomputable def hptGroundNormConst (j : ℕ) : ℝ :=
  (Real.sqrt (∫ x : ℝ, Real.cosh x ^ (-(2 * (j : ℝ)))))⁻¹

/-- Defining equality for `hptGroundNormConst`. -/
theorem hptGroundNormConst_def (j : ℕ) :
    hptGroundNormConst j = (Real.sqrt (∫ x : ℝ, Real.cosh x ^ (-(2 * (j : ℝ)))))⁻¹ :=
  hptGroundNormConst.eq_1 j

/-- Positivity of `hptGroundNormConst j` for `1 ≤ j`. -/
theorem hptGroundNormConst_pos {j : ℕ} (hj : 1 ≤ j) : 0 < hptGroundNormConst j := by
  rw [hptGroundNormConst_def]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (integral_cosh_rpow_neg_pos (by positivity)))

/-- Normalization identity `(hptGroundNormConst j)² ∫ cosh(x)^(-2 j) dx = 1` for `1 ≤ j`. -/
theorem hptGroundNormConst_sq_mul_integral {j : ℕ} (hj : 1 ≤ j) :
    hptGroundNormConst j ^ 2 * ∫ x : ℝ, Real.cosh x ^ (-(2 * (j : ℝ))) = 1 := by
  rw [hptGroundNormConst_def, inv_pow,
    Real.sq_sqrt (integral_cosh_rpow_neg_pos (by positivity)).le]
  exact inv_mul_cancel₀ (integral_cosh_rpow_neg_pos (by positivity)).ne'

/-- Polynomial factor `P_{j,n}` in `ψ_{j+n}^n(x) = cosh^{-(j+n)}(x) P_{j,n}(sinh x)`. -/
noncomputable def hptPoly (j : ℕ) : ℕ → Polynomial ℝ
  | 0 => Polynomial.C (hptGroundNormConst j)
  | n + 1 =>
      Polynomial.C ((Real.sqrt (((j + n + 1 : ℕ) : ℝ) ^ 2 - (j : ℝ) ^ 2))⁻¹) *
        (Polynomial.C (2 * ((j + n : ℕ) : ℝ) + 1) * Polynomial.X * hptPoly j n -
          (1 + Polynomial.X ^ 2) * (hptPoly j n).derivative)

/-- Defining recurrence for `hptPoly`. -/
theorem hptPoly_def (j n : ℕ) :
    hptPoly j n = match n with
      | 0 => Polynomial.C (hptGroundNormConst j)
      | m + 1 =>
          Polynomial.C ((Real.sqrt (((j + m + 1 : ℕ) : ℝ) ^ 2 - (j : ℝ) ^ 2))⁻¹) *
            (Polynomial.C (2 * ((j + m : ℕ) : ℝ) + 1) * Polynomial.X * hptPoly j m -
              (1 + Polynomial.X ^ 2) * (hptPoly j m).derivative) := by
  cases n <;> [exact hptPoly.eq_1 j; exact hptPoly.eq_2 j _]

@[simp]
theorem hptPoly_zero (j : ℕ) : hptPoly j 0 = Polynomial.C (hptGroundNormConst j) := hptPoly.eq_1 j

@[simp]
theorem hptPoly_succ (j n : ℕ) :
    hptPoly j (n + 1) =
      Polynomial.C ((Real.sqrt (((j + n + 1 : ℕ) : ℝ) ^ 2 - (j : ℝ) ^ 2))⁻¹) *
        (Polynomial.C (2 * ((j + n : ℕ) : ℝ) + 1) * Polynomial.X * hptPoly j n -
          (1 + Polynomial.X ^ 2) * (hptPoly j n).derivative) :=
  hptPoly.eq_2 j n

/-- Degree bound `(hptPoly j n).natDegree ≤ n`. -/
theorem natDegree_hptPoly_le (j : ℕ) : ∀ n : ℕ, (hptPoly j n).natDegree ≤ n
  | 0 => by simp
  | n + 1 => by
      have ih := natDegree_hptPoly_le j n
      rw [hptPoly_succ]
      refine (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_sub_le _ _).trans ?_)
      refine max_le ?_ ?_
      · calc
          (Polynomial.C (2 * ((j + n : ℕ) : ℝ) + 1) * Polynomial.X * hptPoly j n).natDegree
            ≤ (Polynomial.C (2 * ((j + n : ℕ) : ℝ) + 1) * Polynomial.X).natDegree +
                (hptPoly j n).natDegree := Polynomial.natDegree_mul_le
          _ ≤ ((Polynomial.C (2 * ((j + n : ℕ) : ℝ) + 1)).natDegree +
                Polynomial.X.natDegree) + n := by
              gcongr; exact Polynomial.natDegree_mul_le
          _ = 1 + n := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X, zero_add]
          _ = n + 1 := by omega
      · by_cases h0 : (hptPoly j n).natDegree = 0
        · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C, mul_zero,
            Polynomial.natDegree_zero]; omega
        · have hdegd := Polynomial.natDegree_derivative_lt h0
          have hsq : (1 + Polynomial.X ^ 2 : Polynomial ℝ).natDegree ≤ 2 := by compute_degree!
          calc
            ((1 + Polynomial.X ^ 2) * (hptPoly j n).derivative).natDegree
              ≤ (1 + Polynomial.X ^ 2 : Polynomial ℝ).natDegree +
                  (hptPoly j n).derivative.natDegree := Polynomial.natDegree_mul_le
            _ ≤ 2 + (hptPoly j n).derivative.natDegree := by gcongr
            _ ≤ n + 1 := by omega

/-- Concrete real-valued bound state `ψ_ℓ^n(x) = cosh^{-ℓ}(x) P_{ℓ-n, n}(sinh x)` for `n < ℓ`. -/
noncomputable def hptBoundFn (ℓ n : ℕ) (x : ℝ) : ℝ :=
  Real.cosh x ^ (-(ℓ : ℝ)) * (hptPoly (ℓ - n) n).eval (Real.sinh x)

/-- Defining equality for `hptBoundFn`. -/
theorem hptBoundFn_def (ℓ n : ℕ) :
    hptBoundFn ℓ n =
      fun x ↦ Real.cosh x ^ (-(ℓ : ℝ)) * (hptPoly (ℓ - n) n).eval (Real.sinh x) :=
  funext (hptBoundFn.eq_1 ℓ n)

@[simp]
theorem hptBoundFn_apply (ℓ n : ℕ) (x : ℝ) :
    hptBoundFn ℓ n x = Real.cosh x ^ (-(ℓ : ℝ)) * (hptPoly (ℓ - n) n).eval (Real.sinh x) :=
  hptBoundFn.eq_1 ℓ n x

private lemma contDiff_polynomial_eval (P : Polynomial ℝ) :
    ContDiff ℝ (∞ : ℕ∞ω) (fun x : ℝ ↦ P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa using ContDiff.add hp hq
  | monomial n a => simpa using ContDiff.mul contDiff_const (contDiff_id.pow n)

/-- Infinite smoothness of `hptBoundFn ℓ n` on `ℝ`. -/
theorem contDiff_hptBoundFn (ℓ n : ℕ) : ContDiff ℝ (∞ : ℕ∞ω) (hptBoundFn ℓ n) := by
  rw [hptBoundFn_def]
  exact ContDiff.mul (contDiff_cosh_rpow (-(ℓ : ℝ)))
    ((contDiff_polynomial_eval _).comp Real.contDiff_sinh)

/-- Ground-state annihilation `B_ℓ^- ψ_ℓ^0 = 0`. -/
theorem hptBMinus_hptBoundFn_zero (ℓ : ℕ) (x : ℝ) : hptBMinus ℓ (hptBoundFn ℓ 0) x = 0 := by
  have hfun : hptBoundFn ℓ 0 = fun t ↦ hptGroundNormConst ℓ * Real.cosh t ^ (-(ℓ : ℝ)) := by
    ext t; simp [hptBoundFn_apply, mul_comm]
  rw [hfun, hptBMinus_smul, hptBMinus_cosh_neg, mul_zero]

private lemma hptBPlus_cosh_mul_poly (ℓ : ℕ) (P : Polynomial ℝ) (x : ℝ) :
    hptBPlus ((ℓ : ℝ) + 1)
        (fun t ↦ Real.cosh t ^ (-(ℓ : ℝ)) * P.eval (Real.sinh t)) x =
      Real.cosh x ^ (-((ℓ : ℝ) + 1)) *
        ((2 * (ℓ : ℝ) + 1) * Real.sinh x * P.eval (Real.sinh x) -
          (1 + Real.sinh x ^ 2) * P.derivative.eval (Real.sinh x)) := by
  have hpos : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hd_cosh : HasDerivAt (fun t ↦ Real.cosh t ^ (-(ℓ : ℝ)))
      (-(ℓ : ℝ) * Real.cosh x ^ (-(ℓ : ℝ) - 1) * Real.sinh x) x :=
    ((Real.hasDerivAt_cosh x).rpow_const (Or.inl hpos)).congr_deriv (by ring)
  have hd : HasDerivAt (fun t ↦ Real.cosh t ^ (-(ℓ : ℝ)) * P.eval (Real.sinh t))
      ((-(ℓ : ℝ) * Real.cosh x ^ (-(ℓ : ℝ) - 1) * Real.sinh x) * P.eval (Real.sinh x) +
        Real.cosh x ^ (-(ℓ : ℝ)) * (P.derivative.eval (Real.sinh x) * Real.cosh x)) x := by
    simpa only [Function.comp_def] using
      hd_cosh.fun_mul ((P.hasDerivAt (Real.sinh x)).comp x (Real.hasDerivAt_sinh x))
  have hrpow1 : Real.cosh x ^ (-((ℓ : ℝ) + 1)) = Real.cosh x ^ (-(ℓ : ℝ) - 1) := by ring_nf
  have hrpow2 : Real.cosh x ^ (-(ℓ : ℝ)) * Real.cosh x =
      Real.cosh x ^ (-((ℓ : ℝ) + 1)) * Real.cosh x ^ 2 := by
    rw [hrpow1, sub_eq_add_neg, Real.rpow_add (Real.cosh_pos x), Real.rpow_neg_one]
    field_simp [hpos]
  have hcosh_sq : Real.cosh x ^ 2 = 1 + Real.sinh x ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq x]
  have htanh_mul : Real.tanh x * Real.cosh x ^ (-(ℓ : ℝ)) =
      Real.sinh x * Real.cosh x ^ (-((ℓ : ℝ) + 1)) := by
    rw [hrpow1, sub_eq_add_neg, Real.rpow_add (Real.cosh_pos x), Real.rpow_neg_one,
      Real.tanh_eq_sinh_div_cosh]; ring
  rw [hptBPlus_apply, hd.deriv]
  calc
    -((-(ℓ : ℝ) * Real.cosh x ^ (-(ℓ : ℝ) - 1) * Real.sinh x) * P.eval (Real.sinh x) +
        Real.cosh x ^ (-(ℓ : ℝ)) * (P.derivative.eval (Real.sinh x) * Real.cosh x)) +
        ((ℓ : ℝ) + 1) * Real.tanh x * (Real.cosh x ^ (-(ℓ : ℝ)) * P.eval (Real.sinh x))
      = (ℓ : ℝ) * (Real.cosh x ^ (-((ℓ : ℝ) + 1)) * Real.sinh x) * P.eval (Real.sinh x) -
          (Real.cosh x ^ (-((ℓ : ℝ) + 1)) * (1 + Real.sinh x ^ 2)) *
            P.derivative.eval (Real.sinh x) +
          ((ℓ : ℝ) + 1) * (Real.sinh x * Real.cosh x ^ (-((ℓ : ℝ) + 1))) *
            P.eval (Real.sinh x) := by
        rw [← hrpow1, mul_left_comm (Real.cosh x ^ (-(ℓ : ℝ))), hrpow2, hcosh_sq,
          mul_assoc ((ℓ : ℝ) + 1), ← mul_assoc (Real.tanh x), htanh_mul]
        ring
    _ = Real.cosh x ^ (-((ℓ : ℝ) + 1)) *
          ((2 * (ℓ : ℝ) + 1) * Real.sinh x * P.eval (Real.sinh x) -
            (1 + Real.sinh x ^ 2) * P.derivative.eval (Real.sinh x)) := by ring

/-- Pointwise raising action `\ref{bp}`:
`B_{ℓ+1}^+ ψ_ℓ^n = √((ℓ+1)² - (ℓ-n)²) ψ_{ℓ+1}^{n+1}` for `n < ℓ`. -/
theorem hptBPlus_hptBoundFn {ℓ n : ℕ} (h : n < ℓ) (x : ℝ) :
    hptBPlus (ℓ + 1) (hptBoundFn ℓ n) x =
      Real.sqrt (((ℓ + 1 : ℕ) : ℝ) ^ 2 - ((ℓ - n : ℕ) : ℝ) ^ 2) *
        hptBoundFn (ℓ + 1) (n + 1) x := by
  let S : ℝ := Real.sqrt (((ℓ + 1 : ℕ) : ℝ) ^ 2 - ((ℓ - n : ℕ) : ℝ) ^ 2)
  have hSpos : 0 < S := Real.sqrt_pos.mpr (by
    have hlt : ((ℓ - n : ℕ) : ℝ) < ((ℓ + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : ℓ - n < ℓ + 1)
    nlinarith [show (0 : ℝ) ≤ ((ℓ - n : ℕ) : ℝ) from Nat.cast_nonneg _])
  have hcalc := hptBPlus_cosh_mul_poly ℓ (hptPoly (ℓ - n) n) x
  rw [hptBoundFn_def ℓ n, hcalc, hptBoundFn_apply, show ℓ + 1 - (n + 1) = ℓ - n by omega,
    hptPoly_succ]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, show ℓ - n + n = ℓ by omega]
  have hcast : -(((ℓ + 1 : ℕ) : ℝ)) = -((ℓ : ℝ) + 1) := by push_cast; ring
  rw [hcast]
  set E : ℝ := (2 * (ℓ : ℝ) + 1) * Real.sinh x * (hptPoly (ℓ - n) n).eval (Real.sinh x) -
    (1 + Real.sinh x ^ 2) * (hptPoly (ℓ - n) n).derivative.eval (Real.sinh x)
  change Real.cosh x ^ (-((ℓ : ℝ) + 1)) * E = S * (Real.cosh x ^ (-((ℓ : ℝ) + 1)) * (S⁻¹ * E))
  field_simp [hSpos.ne']

private theorem hptOp_and_hptBMinus_hptBoundFn :
    ∀ n ℓ : ℕ, n < ℓ → ∀ x : ℝ,
      hptOp ℓ (hptBoundFn ℓ n) x = -(((ℓ - n : ℕ) : ℝ) ^ 2) * hptBoundFn ℓ n x ∧
        (∀ _hge : 1 ≤ n,
          hptBMinus ℓ (hptBoundFn ℓ n) x =
            Real.sqrt (((ℓ : ℕ) : ℝ) ^ 2 - ((ℓ - n : ℕ) : ℝ) ^ 2) *
              hptBoundFn (ℓ - 1) (n - 1) x)
  | 0, ℓ, _, x => by
      have hfun : hptBoundFn ℓ 0 = fun t ↦ hptGroundNormConst ℓ * Real.cosh t ^ (-(ℓ : ℝ)) := by
        ext t; simp [hptBoundFn_apply, mul_comm]
      refine ⟨?_, fun hge ↦ absurd hge (by omega)⟩
      rw [hfun, show hptOp ℓ (fun t ↦ hptGroundNormConst ℓ * Real.cosh t ^ (-(ℓ : ℝ))) x =
        hptGroundNormConst ℓ * hptOp ℓ (fun t ↦ Real.cosh t ^ (-(ℓ : ℝ))) x from by
          rw [hptOp_def, ODE.schrodingerOp_smul, ← hptOp_def],
        hptOp_cosh_neg, Nat.sub_zero]; ring
  | n + 1, ℓ', hlt, x => by
      obtain ⟨ℓ, rfl⟩ : ∃ ℓ, ℓ' = ℓ + 1 := ⟨ℓ' - 1, by omega⟩
      have hn : n < ℓ := by omega
      set S : ℝ := Real.sqrt (((ℓ + 1 : ℕ) : ℝ) ^ 2 - ((ℓ - n : ℕ) : ℝ) ^ 2)
      have hrad : 0 < ((ℓ + 1 : ℕ) : ℝ) ^ 2 - ((ℓ - n : ℕ) : ℝ) ^ 2 := by
        have hlt' : ((ℓ - n : ℕ) : ℝ) < ((ℓ + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : ℓ - n < ℓ + 1)
        nlinarith [show (0 : ℝ) ≤ ((ℓ - n : ℕ) : ℝ) from Nat.cast_nonneg _]
      have hSpos : 0 < S := Real.sqrt_pos.mpr hrad
      have hcast1 : ((ℓ + 1 : ℕ) : ℝ) = (ℓ : ℝ) + 1 := by push_cast; ring
      have hSsq : S ^ 2 = ((ℓ : ℝ) + 1) ^ 2 - ((ℓ - n : ℕ) : ℝ) ^ 2 := by
        rw [← hcast1]; exact Real.sq_sqrt hrad.le
      have hBp_fn : hptBoundFn (ℓ + 1) (n + 1) =
          fun t ↦ S⁻¹ * hptBPlus ((ℓ : ℝ) + 1) (hptBoundFn ℓ n) t := by
        ext t; rw [hptBPlus_hptBoundFn hn t, ← mul_assoc, inv_mul_cancel₀ hSpos.ne', one_mul]
      have hBm_fn : ∀ t, hptBMinus ((ℓ : ℝ) + 1) (hptBoundFn (ℓ + 1) (n + 1)) t =
          S * hptBoundFn ℓ n t := by
        intro t
        have ihOp := (hptOp_and_hptBMinus_hptBoundFn n ℓ hn t).1
        have hfac := hptOp_eq_hptBMinus_hptBPlus (ℓ := (ℓ : ℝ))
          ((contDiff_hptBoundFn ℓ n).contDiffAt (x := t) |>.of_le (by simp))
        have hBm_S : hptBMinus ((ℓ : ℝ) + 1) (hptBPlus ((ℓ : ℝ) + 1) (hptBoundFn ℓ n)) t =
            S ^ 2 * hptBoundFn ℓ n t := by
          calc
            hptBMinus ((ℓ : ℝ) + 1) (hptBPlus ((ℓ : ℝ) + 1) (hptBoundFn ℓ n)) t
              = hptOp (ℓ : ℝ) (hptBoundFn ℓ n) t + ((ℓ : ℝ) + 1) ^ 2 * hptBoundFn ℓ n t := by
                  linarith [hfac]
            _ = (((ℓ : ℝ) + 1) ^ 2 - ((ℓ - n : ℕ) : ℝ) ^ 2) * hptBoundFn ℓ n t := by
                  rw [ihOp]; ring
            _ = S ^ 2 * hptBoundFn ℓ n t := by rw [hSsq]
        rw [hBp_fn, hptBMinus_smul, hBm_S]
        field_simp [hSpos.ne']
      refine ⟨?_, fun _ ↦ ?_⟩
      · have hfac' := hptOp_eq_hptBPlus_hptBMinus (ℓ := (ℓ : ℝ) + 1)
          ((contDiff_hptBoundFn (ℓ + 1) (n + 1)).contDiffAt (x := x) |>.of_le (by simp))
        rw [hcast1, hfac', show hptBMinus ((ℓ : ℝ) + 1) (hptBoundFn (ℓ + 1) (n + 1)) =
          fun t ↦ S * hptBoundFn ℓ n t from funext hBm_fn, hptBPlus_smul,
          hptBPlus_hptBoundFn hn x, show ℓ + 1 - (n + 1) = ℓ - n by omega]
        calc
          S * (S * hptBoundFn (ℓ + 1) (n + 1) x) -
              ((ℓ : ℝ) + 1) ^ 2 * hptBoundFn (ℓ + 1) (n + 1) x
            = (S ^ 2 - ((ℓ : ℝ) + 1) ^ 2) * hptBoundFn (ℓ + 1) (n + 1) x := by ring
          _ = -(((ℓ - n : ℕ) : ℝ) ^ 2) * hptBoundFn (ℓ + 1) (n + 1) x := by rw [hSsq]; ring
      · simp only [Nat.add_sub_cancel, show ℓ + 1 - (n + 1) = ℓ - n by omega]
        conv_lhs => rw [hcast1]
        exact hBm_fn x

/-- Pointwise lowering action `\ref{bm}`:
`B_{ℓ+1}^- ψ_{ℓ+1}^{n+1} = √((ℓ+1)² - (ℓ-n)²) ψ_ℓ^n` for `n < ℓ`. -/
theorem hptBMinus_hptBoundFn {ℓ n : ℕ} (h : n < ℓ) (x : ℝ) :
    hptBMinus (ℓ + 1) (hptBoundFn (ℓ + 1) (n + 1)) x =
      Real.sqrt (((ℓ + 1 : ℕ) : ℝ) ^ 2 - ((ℓ - n : ℕ) : ℝ) ^ 2) *
        hptBoundFn ℓ n x := by
  have hcast : ((ℓ + 1 : ℕ) : ℝ) = (ℓ : ℝ) + 1 := by push_cast; ring
  simpa only [Nat.add_sub_cancel, show ℓ + 1 - (n + 1) = ℓ - n by omega, hcast] using
    (hptOp_and_hptBMinus_hptBoundFn (n + 1) (ℓ + 1) (by omega) x).2 (by omega)

/-- Eigenvalue equation `\ref{Hed}`: `H_ℓ ψ_ℓ^n = -(ℓ - n)² ψ_ℓ^n` for `n < ℓ`. -/
theorem hptOp_hptBoundFn {ℓ n : ℕ} (h : n < ℓ) (x : ℝ) :
    hptOp ℓ (hptBoundFn ℓ n) x = -(((ℓ - n : ℕ) : ℝ) ^ 2) * hptBoundFn ℓ n x :=
  (hptOp_and_hptBMinus_hptBoundFn n ℓ h x).1

/-- Ground states `ψ_0(k) ∈ SmoothHPT` across all integer levels `k : ℤ`. -/
noncomputable def hptGroundSmooth (k : ℤ) : SmoothHPT :=
  ⟨fun x ↦ ((if 0 < k then hptGroundNormConst k.natAbs else 1 : ℝ) : ℂ) *
      ((Real.cosh x ^ (-(k : ℝ)) : ℝ) : ℂ),
    ContDiff.mul contDiff_const (contDiff_ofReal_comp (contDiff_cosh_rpow (-(k : ℝ))))⟩

/-- Defining equality for `hptGroundSmooth`. -/
theorem hptGroundSmooth_def (k : ℤ) (x : ℝ) :
    hptGroundSmooth k x =
      ((if 0 < k then hptGroundNormConst k.natAbs else 1 : ℝ) : ℂ) *
        ((Real.cosh x ^ (-(k : ℝ)) : ℝ) : ℂ) := by
  exact congrFun (congrArg SmoothHPT.toFun (hptGroundSmooth.eq_1 k)) x

@[simp]
theorem hptGroundSmooth_apply (k : ℤ) (x : ℝ) :
    hptGroundSmooth k x =
      ((if 0 < k then hptGroundNormConst k.natAbs else 1 : ℝ) : ℂ) *
        ((Real.cosh x ^ (-(k : ℝ)) : ℝ) : ℂ) := hptGroundSmooth_def k x

/-- Annihilation of `hptGroundSmooth k` by `hptBMinusSmooth (k - 1)`. -/
theorem hptBMinusSmooth_hptGroundSmooth (k : ℤ) :
    hptBMinusSmooth (k - 1) (hptGroundSmooth k) = 0 := by
  ext x
  let c : ℝ := if 0 < k then hptGroundNormConst k.natAbs else 1
  have hreal : ContDiff ℝ (∞ : ℕ∞ω) (fun t ↦ c * Real.cosh t ^ (-(k : ℝ))) :=
    ContDiff.mul contDiff_const (contDiff_cosh_rpow (-(k : ℝ)))
  have heq : hptGroundSmooth k =
      SmoothHPT.mk (fun t ↦ ((c * Real.cosh t ^ (-(k : ℝ)) : ℝ) : ℂ))
        (Complex.ofRealCLM.contDiff.comp hreal) := by
    ext t; dsimp only [c]; simp only [hptGroundSmooth_apply, Complex.ofReal_mul]
  rw [heq, hptBMinusSmooth_ofReal (k - 1) hreal x,
    show ((k - 1 + 1 : ℤ) : ℝ) = (k : ℝ) by push_cast; ring,
    hptBMinus_smul, hptBMinus_cosh_neg, mul_zero, Complex.ofReal_zero]
  exact (SmoothHPT.zero_apply x).symm

/-- Ground-state eigenvalue equation for `hptGroundSmooth k` under `hptHierarchy.H k`. -/
theorem hptOpSmooth_hptGroundSmooth (k : ℤ) :
    hptHierarchy.H k (hptGroundSmooth k) = -(hptHierarchy.lam k : ℂ) • hptGroundSmooth k := by
  have hk : k - 1 + 1 = k := by ring
  have hann : hptHierarchy.Bm (k - 1) (hptGroundSmooth (k - 1 + 1)) = 0 := by
    simpa [hk] using hptBMinusSmooth_hptGroundSmooth k
  simpa [hk, hptHierarchy_lam] using H_ground_of_Bm_ann hptHierarchy hann

private lemma decEigenstate_hptHierarchy_aux (j₀ : ℕ) (hj₀ : 1 ≤ j₀) :
    ∀ m : ℕ, ∀ x : ℝ,
      (decEigenstate hptHierarchy hptGroundSmooth (j₀ : ℤ) m) x =
        (hptBoundFn (j₀ + m) m x : ℂ)
  | 0, x => by
      have hpos : (0 : ℤ) < (j₀ : ℤ) := by omega
      rw [decEigenstate_zero, hptGroundSmooth_apply,
        ite_eq_left_iff.mpr fun hnot ↦ absurd hpos hnot]
      simp [hptBoundFn_apply, mul_comm]
  | m + 1, x => by
      have hshift : shiftZ (j₀ : ℤ) m = ((j₀ + m : ℕ) : ℤ) := by
        rw [shiftZ_eq]; push_cast; ring
      have hgap_pos : 0 < hptHierarchy.lam (shiftZ (j₀ : ℤ) m + 1) -
          hptHierarchy.lam (j₀ : ℤ) := by
        rw [hptHierarchy_lam, hptHierarchy_lam, hshift]
        have h1 : (j₀ : ℝ) < (j₀ : ℝ) + (m : ℝ) + 1 := by
          linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]
        have h2 : (0 : ℝ) ≤ (j₀ : ℝ) := Nat.cast_nonneg j₀
        push_cast; nlinarith
      have ih_fn : decEigenstate hptHierarchy hptGroundSmooth (j₀ : ℤ) m =
          SmoothHPT.mk (fun t ↦ (hptBoundFn (j₀ + m) m t : ℂ))
            (Complex.ofRealCLM.contDiff.comp (contDiff_hptBoundFn (j₀ + m) m)) :=
        SmoothHPT.ext fun t ↦ decEigenstate_hptHierarchy_aux j₀ hj₀ m t
      have hS_eq : Real.sqrt (hptHierarchy.lam (shiftZ (j₀ : ℤ) m + 1) -
          hptHierarchy.lam (j₀ : ℤ)) =
          Real.sqrt (((j₀ + m + 1 : ℕ) : ℝ) ^ 2 - (((j₀ + m) - m : ℕ) : ℝ) ^ 2) := by
        rw [hptHierarchy_lam, hptHierarchy_lam, hshift, Nat.add_sub_cancel]; push_cast; ring_nf
      have hS_pos : 0 < Real.sqrt (hptHierarchy.lam (shiftZ (j₀ : ℤ) m + 1) -
          hptHierarchy.lam (j₀ : ℤ)) := Real.sqrt_pos.mpr hgap_pos
      rw [decEigenstate_succ_of_pos hptHierarchy hptGroundSmooth hgap_pos,
        SmoothHPT.smul_apply, hptHierarchy_Bp, ih_fn,
        hptBPlusSmooth_ofReal (shiftZ (j₀ : ℤ) m) (contDiff_hptBoundFn (j₀ + m) m) x,
        hshift, show (((((j₀ + m : ℕ) : ℤ) + 1 : ℤ) : ℝ)) = ((j₀ + m : ℕ) : ℝ) + 1 by
          push_cast; ring,
        hptBPlus_hptBoundFn (show m < j₀ + m by omega) x, ← hshift, ← hS_eq]
      simp only [Complex.ofReal_mul]
      rw [← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hS_pos.ne',
        Complex.ofReal_one, one_mul, add_assoc]

/-- Exact agreement of `decEigenstate hptHierarchy` with `hptBoundFn ℓ n` for `n < ℓ`. -/
theorem decEigenstate_hptHierarchy_eq {ℓ n : ℕ} (h : n < ℓ) (x : ℝ) :
    (decEigenstate hptHierarchy hptGroundSmooth ((ℓ - n : ℕ) : ℤ) n) x =
      (hptBoundFn ℓ n x : ℂ) := by
  have hj₀ : 1 ≤ ℓ - n := by omega
  simpa [show ℓ - n + n = ℓ by omega] using decEigenstate_hptHierarchy_aux (ℓ - n) hj₀ n x

private lemma abs_sinh_le_cosh (x : ℝ) : |Real.sinh x| ≤ Real.cosh x := by
  rw [Real.sinh_eq, Real.cosh_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  gcongr
  exact (abs_sub _ _).trans (by rw [abs_of_pos (Real.exp_pos x), abs_of_pos (Real.exp_pos (-x))])

private lemma polynomial_abs_eval_sinh_le (P : Polynomial ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |P.eval (Real.sinh x)| ≤ C * Real.cosh x ^ P.natDegree := by
  refine ⟨∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k|,
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun x ↦ ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [abs_mul, abs_pow]
  have hpow : |Real.sinh x| ^ k ≤ Real.cosh x ^ P.natDegree :=
    (pow_le_pow_left₀ (abs_nonneg _) (abs_sinh_le_cosh x) k).trans
      (pow_le_pow_right₀ (Real.one_le_cosh x) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  gcongr

/-- Exponential decay `|ψ_ℓ^n(x)| ≤ C exp(-|x|)` for every bound state `n < ℓ`. -/
theorem abs_hptBoundFn_le {ℓ n : ℕ} (h : n < ℓ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |hptBoundFn ℓ n x| ≤ C * Real.exp (-|x|) := by
  obtain ⟨Cp, hCp0, hCp⟩ := polynomial_abs_eval_sinh_le (hptPoly (ℓ - n) n)
  refine ⟨2 * Cp, by positivity, fun x ↦ ?_⟩
  have hcosh1 : 1 ≤ Real.cosh x := Real.one_le_cosh x
  have hpow : Real.cosh x ^ (hptPoly (ℓ - n) n).natDegree ≤ Real.cosh x ^ n :=
    pow_le_pow_right₀ hcosh1 (natDegree_hptPoly_le (ℓ - n) n)
  have hdiff1 : (1 : ℝ) ≤ ((ℓ - n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ - n)
  have hrpow_le : Real.cosh x ^ (-((ℓ - n : ℕ) : ℝ)) ≤ Real.cosh x ^ (-(1 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hcosh1 (by linarith)
  have hsplit : Real.cosh x ^ (-(ℓ : ℝ)) * Real.cosh x ^ n =
      Real.cosh x ^ (-((ℓ - n : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast (Real.cosh x) n, ← Real.rpow_add (Real.cosh_pos x)]
    congr 1; rw [Nat.cast_sub h.le]; ring
  rw [hptBoundFn_apply, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (Real.cosh_pos x) _)]
  calc
    Real.cosh x ^ (-(ℓ : ℝ)) * |(hptPoly (ℓ - n) n).eval (Real.sinh x)|
      ≤ Real.cosh x ^ (-(ℓ : ℝ)) * (Cp * Real.cosh x ^ n) := by
        gcongr; exact (hCp x).trans (mul_le_mul_of_nonneg_left hpow hCp0)
    _ = Cp * Real.cosh x ^ (-((ℓ - n : ℕ) : ℝ)) := by rw [← hsplit]; ring
    _ ≤ Cp * (2 * Real.exp (-|x|)) := by
        gcongr; exact hrpow_le.trans (by simpa using cosh_rpow_neg_le zero_le_one x)
    _ = 2 * Cp * Real.exp (-|x|) := by ring

/-- Exponential decay of `deriv (hptBoundFn ℓ n)` for `n < ℓ`. -/
theorem abs_deriv_hptBoundFn_le {ℓ n : ℕ} (h : n < ℓ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |deriv (hptBoundFn ℓ n) x| ≤ C * Real.exp (-|x|) := by
  obtain ⟨C1, hC1, hbound1⟩ := abs_hptBoundFn_le h
  obtain ⟨C2, hC2, hbound2⟩ := abs_hptBoundFn_le (show n + 1 < ℓ + 1 by omega)
  let S : ℝ := Real.sqrt (((ℓ + 1 : ℕ) : ℝ) ^ 2 - ((ℓ - n : ℕ) : ℝ) ^ 2)
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  refine ⟨((ℓ : ℝ) + 1) * C1 + S * C2, by positivity, fun x ↦ ?_⟩
  have heq : deriv (hptBoundFn ℓ n) x =
      ((ℓ : ℝ) + 1) * Real.tanh x * hptBoundFn ℓ n x - S * hptBoundFn (ℓ + 1) (n + 1) x := by
    have hBp := hptBPlus_hptBoundFn h x; rw [hptBPlus_apply] at hBp; linarith
  have htanh_abs : |Real.tanh x| ≤ 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x)]
    exact (div_le_one (Real.cosh_pos x)).mpr (abs_sinh_le_cosh x)
  rw [heq]
  calc
    |((ℓ : ℝ) + 1) * Real.tanh x * hptBoundFn ℓ n x - S * hptBoundFn (ℓ + 1) (n + 1) x|
      ≤ |((ℓ : ℝ) + 1) * Real.tanh x * hptBoundFn ℓ n x| +
          |S * hptBoundFn (ℓ + 1) (n + 1) x| := abs_sub _ _
    _ = ((ℓ : ℝ) + 1) * |Real.tanh x| * |hptBoundFn ℓ n x| +
          S * |hptBoundFn (ℓ + 1) (n + 1) x| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (ℓ : ℝ) + 1),
          abs_of_nonneg hS0]
    _ ≤ ((ℓ : ℝ) + 1) * 1 * (C1 * Real.exp (-|x|)) + S * (C2 * Real.exp (-|x|)) := by
        gcongr
        · exact hbound1 x
        · exact hbound2 x
    _ = (((ℓ : ℝ) + 1) * C1 + S * C2) * Real.exp (-|x|) := by ring

/-- Exponential decay of `deriv (deriv (hptBoundFn ℓ n))` for `n < ℓ`. -/
theorem abs_deriv_deriv_hptBoundFn_le {ℓ n : ℕ} (h : n < ℓ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : ℝ, |deriv (deriv (hptBoundFn ℓ n)) x| ≤ C * Real.exp (-|x|) := by
  obtain ⟨C, hC, hbound⟩ := abs_hptBoundFn_le h
  let M : ℝ := (ℓ : ℝ) * ((ℓ : ℝ) + 1) + ((ℓ - n : ℕ) : ℝ) ^ 2
  refine ⟨M * C, by positivity, fun x ↦ ?_⟩
  have hOp := hptOp_hptBoundFn h x; rw [hptOp_apply] at hOp
  have hdd : deriv (deriv (hptBoundFn ℓ n)) x =
      (-(ℓ * (ℓ + 1)) / Real.cosh x ^ 2 + ((ℓ - n : ℕ) : ℝ) ^ 2) * hptBoundFn ℓ n x := by
    linarith
  have hpot_le : |-(ℓ * (ℓ + 1)) / Real.cosh x ^ 2 + ((ℓ - n : ℕ) : ℝ) ^ 2| ≤ M := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (ℓ : ℝ) * ((ℓ : ℝ) + 1)),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.cosh x ^ 2),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((ℓ - n : ℕ) : ℝ) ^ 2)]
    linarith [div_le_self (by positivity : (0 : ℝ) ≤ (ℓ : ℝ) * ((ℓ : ℝ) + 1))
      (one_le_pow₀ (n := 2) (Real.one_le_cosh x))]
  rw [hdd, abs_mul]
  exact (mul_le_mul hpot_le (hbound x) (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma integrable_mul_of_exp_decay {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) {C₁ C₂ a : ℝ} (ha : 0 < a)
    (hb₁ : ∀ x : ℝ, |f x| ≤ C₁ * Real.exp (-(a * |x|)))
    (hb₂ : ∀ x : ℝ, |g x| ≤ C₂ * Real.exp (-(a * |x|))) :
    Integrable (fun x : ℝ ↦ f x * g x) := by
  refine ((TauCeti.integrable_exp_neg_mul_abs (by positivity : 0 < 2 * a)).const_mul
    (C₁ * C₂)).mono' (hf.mul hg).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc
    |f x| * |g x| ≤ (C₁ * Real.exp (-(a * |x|))) * (C₂ * Real.exp (-(a * |x|))) :=
      mul_le_mul (hb₁ x) (hb₂ x) (abs_nonneg _) (le_trans (abs_nonneg _) (hb₁ x))
    _ = C₁ * C₂ * Real.exp (-((2 * a) * |x|)) := by
      rw [mul_mul_mul_comm, ← Real.exp_add]; ring_nf

private lemma integrable_mul_exp_one {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) {C₁ C₂ : ℝ}
    (hb₁ : ∀ x : ℝ, |f x| ≤ C₁ * Real.exp (-|x|))
    (hb₂ : ∀ x : ℝ, |g x| ≤ C₂ * Real.exp (-|x|)) :
    Integrable (fun x : ℝ ↦ f x * g x) :=
  integrable_mul_of_exp_decay hf hg zero_lt_one (fun x ↦ by simpa using hb₁ x)
    (fun x ↦ by simpa using hb₂ x)

private lemma memLp_ofReal_of_exp_decay {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hb : ∀ x : ℝ, |f x| ≤ C * Real.exp (-|x|)) :
    MemLp (fun x : ℝ ↦ (f x : ℂ)) 2 (volume : Measure ℝ) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (f x : ℂ)) (volume : Measure ℝ) :=
    (Complex.continuous_ofReal.comp hf).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine ((TauCeti.integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 2)).const_mul
    (C ^ 2)).mono' (hmeas.norm.aemeasurable.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, abs_pow]
  calc
    f x ^ 2 = |f x| ^ 2 := (sq_abs _).symm
    _ ≤ (C * Real.exp (-|x|)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
    _ = C ^ 2 * Real.exp (-(2 * |x|)) := by rw [mul_pow, ← Real.exp_nat_mul]; ring_nf

/-- Square-integrability of `hptBoundFn ℓ n` in `L²(ℝ)` whenever `n < ℓ`. -/
theorem memLp_hptBoundFn {ℓ n : ℕ} (h : n < ℓ) :
    MemLp (fun x : ℝ ↦ (hptBoundFn ℓ n x : ℂ)) 2 (volume : Measure ℝ) := by
  obtain ⟨C, _, hbound⟩ := abs_hptBoundFn_le h
  exact memLp_ofReal_of_exp_decay (contDiff_hptBoundFn ℓ n).continuous hbound

/-- Bound states `ψ_ℓ^n` (`n < ℓ`) realized in `Lp ℂ 2 (volume : Measure ℝ)`. -/
noncomputable def hptBoundLp (ℓ n : ℕ) : Lp ℂ 2 (volume : Measure ℝ) :=
  if h : n < ℓ then (memLp_hptBoundFn h).toLp (fun x ↦ (hptBoundFn ℓ n x : ℂ)) else 0

/-- Defining formula for `hptBoundLp`. -/
theorem hptBoundLp_def (ℓ n : ℕ) :
    hptBoundLp ℓ n =
      if h : n < ℓ then (memLp_hptBoundFn h).toLp (fun x ↦ (hptBoundFn ℓ n x : ℂ)) else 0 := by
  exact hptBoundLp.eq_1 ℓ n

/-- Concrete `toLp` realization of `hptBoundLp ℓ n` when `n < ℓ`. -/
theorem hptBoundLp_of_lt {ℓ n : ℕ} (h : n < ℓ) :
    hptBoundLp ℓ n = (memLp_hptBoundFn h).toLp (fun x ↦ (hptBoundFn ℓ n x : ℂ)) := by
  rw [hptBoundLp_def]; split_ifs; rfl

@[simp]
theorem hptBoundLp_of_le {ℓ n : ℕ} (h : ℓ ≤ n) : hptBoundLp ℓ n = 0 := by
  rw [hptBoundLp_def]
  split_ifs with h'
  · exact absurd h' (Nat.not_lt.mpr h)
  · rfl

/-- Almost-everywhere equality between `hptBoundLp ℓ n` and `hptBoundFn ℓ n` for `n < ℓ`. -/
theorem hptBoundLp_ae_eq {ℓ n : ℕ} (h : n < ℓ) :
    hptBoundLp ℓ n =ᵐ[volume] fun x : ℝ ↦ (hptBoundFn ℓ n x : ℂ) := by
  rw [hptBoundLp_of_lt h]; exact (memLp_hptBoundFn h).coeFn_toLp

private lemma inner_toLp_ofReal_eq {u v : ℝ → ℝ}
    (huLp : MemLp (fun x ↦ (u x : ℂ)) 2 (volume : Measure ℝ))
    (hvLp : MemLp (fun x ↦ (v x : ℂ)) 2 (volume : Measure ℝ)) :
    inner ℂ (huLp.toLp (fun x ↦ (u x : ℂ))) (hvLp.toLp (fun x ↦ (v x : ℂ))) =
      ((∫ x : ℝ, u x * v x : ℝ) : ℂ) := by
  rw [L2.inner_def]
  have hae : (fun x : ℝ ↦ inner ℂ (huLp.toLp (fun t ↦ (u t : ℂ)) x)
      (hvLp.toLp (fun t ↦ (v t : ℂ)) x)) =ᵐ[volume]
      fun x : ℝ ↦ ((u x * v x : ℝ) : ℂ) := by
    filter_upwards [huLp.coeFn_toLp, hvLp.coeFn_toLp] with x hx₁ hx₂
    rw [hx₁, hx₂, RCLike.inner_apply, Complex.conj_ofReal, mul_comm, Complex.ofReal_mul]
  rw [integral_congr_ae hae]; exact integral_ofReal

/-- Inner product of two bound states in `L²(ℝ)` as a real integral. -/
theorem inner_hptBoundLp_eq_integral {ℓ₁ n₁ ℓ₂ n₂ : ℕ} (h₁ : n₁ < ℓ₁) (h₂ : n₂ < ℓ₂) :
    inner ℂ (hptBoundLp ℓ₁ n₁) (hptBoundLp ℓ₂ n₂) =
      ((∫ x : ℝ, hptBoundFn ℓ₁ n₁ x * hptBoundFn ℓ₂ n₂ x : ℝ) : ℂ) := by
  rw [hptBoundLp_of_lt h₁, hptBoundLp_of_lt h₂]
  exact inner_toLp_ofReal_eq (memLp_hptBoundFn h₁) (memLp_hptBoundFn h₂)

/-- Real integration-by-parts identity `∫ B_j^+ u · v = ∫ u · B_j^- v`. -/
theorem integral_hptBPlus_mul_eq (j : ℝ) {u v : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (huv : Integrable (fun x ↦ u x * v x))
    (huv' : Integrable (fun x ↦ u x * deriv v x))
    (hu'v : Integrable (fun x ↦ deriv u x * v x)) :
    ∫ x : ℝ, hptBPlus j u x * v x = ∫ x : ℝ, u x * hptBMinus j v x := by
  have htanh_int : Integrable (fun x ↦ j * Real.tanh x * u x * v x) := by
    refine (huv.norm.const_mul |j|).mono'
      (((continuous_const.mul Real.continuous_tanh).aestronglyMeasurable.mul
        hu.continuous.aestronglyMeasurable).mul hv.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    have ht : |Real.tanh x| ≤ 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x)]
      exact (div_le_one (Real.cosh_pos x)).mpr (abs_sinh_le_cosh x)
    simp only [Real.norm_eq_abs, abs_mul]
    calc
      |j| * |Real.tanh x| * |u x| * |v x| ≤ |j| * 1 * (|u x| * |v x|) := by
        rw [mul_assoc (|j| * |Real.tanh x|)]; gcongr
      _ = |j| * (|u x| * |v x|) := by rw [mul_one]
  have hibp : ∫ x : ℝ, u x * deriv v x = -∫ x : ℝ, deriv u x * v x :=
    MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ ↦ (hu x).hasDerivAt) (fun x _ ↦ (hv x).hasDerivAt) huv' hu'v huv
  rw [show (fun x ↦ hptBPlus j u x * v x) =
      fun x ↦ -(deriv u x * v x) + j * Real.tanh x * u x * v x from
      funext fun x ↦ by simp [hptBPlus_apply]; ring,
    show (fun x ↦ u x * hptBMinus j v x) =
      fun x ↦ u x * deriv v x + j * Real.tanh x * u x * v x from
      funext fun x ↦ by simp [hptBMinus_apply]; ring,
    integral_add hu'v.fun_neg htanh_int, integral_add huv' htanh_int, integral_neg, hibp]

/-- Adjointness `⟪B_j^+ u, v⟫ = ⟪u, B_j^- v⟫` in `L²(ℝ)` for exponentially decaying `C^1`
real functions. -/
theorem inner_hptBPlus_eq_hptBMinus (j : ℝ) {u v : ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    {Cu Cv a : ℝ} (ha : 0 < a)
    (hdu : ∀ x, |u x| ≤ Cu * Real.exp (-(a * |x|)) ∧
      |deriv u x| ≤ Cu * Real.exp (-(a * |x|)))
    (hdv : ∀ x, |v x| ≤ Cv * Real.exp (-(a * |x|)) ∧
      |deriv v x| ≤ Cv * Real.exp (-(a * |x|)))
    (hBp : MemLp (fun x ↦ (hptBPlus j u x : ℂ)) 2 (volume : Measure ℝ))
    (huLp : MemLp (fun x ↦ (u x : ℂ)) 2 (volume : Measure ℝ))
    (hBm : MemLp (fun x ↦ (hptBMinus j v x : ℂ)) 2 (volume : Measure ℝ))
    (hvLp : MemLp (fun x ↦ (v x : ℂ)) 2 (volume : Measure ℝ)) :
    inner ℂ (hBp.toLp (fun x ↦ (hptBPlus j u x : ℂ))) (hvLp.toLp (fun x ↦ (v x : ℂ))) =
      inner ℂ (huLp.toLp (fun x ↦ (u x : ℂ))) (hBm.toLp (fun x ↦ (hptBMinus j v x : ℂ))) := by
  have huv := integrable_mul_of_exp_decay hu.continuous hv.continuous ha
    (fun x ↦ (hdu x).1) (fun x ↦ (hdv x).1)
  have huv' := integrable_mul_of_exp_decay hu.continuous (hv.continuous_deriv le_rfl) ha
    (fun x ↦ (hdu x).1) (fun x ↦ (hdv x).2)
  have hu'v := integrable_mul_of_exp_decay (hu.continuous_deriv le_rfl) hv.continuous ha
    (fun x ↦ (hdu x).2) (fun x ↦ (hdv x).1)
  rw [inner_toLp_ofReal_eq hBp hvLp, inner_toLp_ofReal_eq huLp hBm,
    integral_hptBPlus_mul_eq j (hu.differentiable (by simp))
      (hv.differentiable (by simp)) huv huv' hu'v]

private lemma integral_sq_hptBoundFn_eq_one :
    ∀ n ℓ : ℕ, n < ℓ → ∫ x : ℝ, hptBoundFn ℓ n x * hptBoundFn ℓ n x = 1
  | 0, ℓ, hlt => by
      have hfn : (fun x : ℝ ↦ hptBoundFn ℓ 0 x * hptBoundFn ℓ 0 x) =
          fun x : ℝ ↦ hptGroundNormConst ℓ ^ 2 * Real.cosh x ^ (-(2 * (ℓ : ℝ))) := by
        ext x
        have hrpow : Real.cosh x ^ (-(ℓ : ℝ)) * Real.cosh x ^ (-(ℓ : ℝ)) =
            Real.cosh x ^ (-(2 * (ℓ : ℝ))) := by
          rw [← Real.rpow_add (Real.cosh_pos x)]; congr 1; ring
        simp only [hptBoundFn_apply, Nat.sub_zero, hptPoly_zero, Polynomial.eval_C]
        rw [← hrpow]; ring
      rw [hfn, integral_const_mul, hptGroundNormConst_sq_mul_integral hlt]
  | n + 1, ℓ', hlt => by
      obtain ⟨ℓ, rfl⟩ : ∃ ℓ, ℓ' = ℓ + 1 := ⟨ℓ' - 1, by omega⟩
      have hn : n < ℓ := by omega
      have ih := integral_sq_hptBoundFn_eq_one n ℓ hn
      let S : ℝ := Real.sqrt (((ℓ + 1 : ℕ) : ℝ) ^ 2 - ((ℓ - n : ℕ) : ℝ) ^ 2)
      have hSpos : 0 < S := Real.sqrt_pos.mpr (by
        have hlt' : ((ℓ - n : ℕ) : ℝ) < ((ℓ + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : ℓ - n < ℓ + 1)
        nlinarith [show (0 : ℝ) ≤ ((ℓ - n : ℕ) : ℝ) from Nat.cast_nonneg _])
      obtain ⟨C1, _, hb1⟩ := abs_hptBoundFn_le hn
      obtain ⟨C1', _, hb1'⟩ := abs_deriv_hptBoundFn_le hn
      obtain ⟨C2, _, hb2⟩ := abs_hptBoundFn_le hlt
      obtain ⟨C2', _, hb2'⟩ := abs_deriv_hptBoundFn_le hlt
      let v := fun t ↦ S * hptBoundFn (ℓ + 1) (n + 1) t
      have hdv_eq : deriv v = fun t ↦ S * deriv (hptBoundFn (ℓ + 1) (n + 1)) t :=
        funext fun _ ↦ deriv_const_mul_field S
      have hbv : ∀ x, |v x| ≤ (S * C2) * Real.exp (-|x|) := fun x ↦ by
        dsimp only [v]; rw [abs_mul, abs_of_nonneg hSpos.le, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hb2 x) hSpos.le
      have hbdv : ∀ x, |deriv v x| ≤ (S * C2') * Real.exp (-|x|) := fun x ↦ by
        rw [hdv_eq, abs_mul, abs_of_nonneg hSpos.le, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hb2' x) hSpos.le
      have hv_cont : Continuous v :=
        continuous_const.mul (contDiff_hptBoundFn (ℓ + 1) (n + 1)).continuous
      have hdv_cont : Continuous (deriv v) := by
        rw [hdv_eq]
        exact continuous_const.mul
          ((contDiff_hptBoundFn (ℓ + 1) (n + 1)).continuous_deriv (by simp))
      have hibp := integral_hptBPlus_mul_eq ((ℓ : ℝ) + 1)
        ((contDiff_hptBoundFn ℓ n).differentiable (by simp))
        (Differentiable.const_mul ((contDiff_hptBoundFn (ℓ + 1) (n + 1)).differentiable
          (by simp)) S)
        (integrable_mul_exp_one (contDiff_hptBoundFn ℓ n).continuous hv_cont hb1 hbv)
        (integrable_mul_exp_one (contDiff_hptBoundFn ℓ n).continuous hdv_cont hb1 hbdv)
        (integrable_mul_exp_one ((contDiff_hptBoundFn ℓ n).continuous_deriv (by simp))
          hv_cont hb1' hbv)
      have hL : (fun x ↦ hptBPlus ((ℓ : ℝ) + 1) (hptBoundFn ℓ n) x * v x) =
          fun x ↦ S ^ 2 * (hptBoundFn (ℓ + 1) (n + 1) x * hptBoundFn (ℓ + 1) (n + 1) x) := by
        ext x; simp only [v, hptBPlus_hptBoundFn hn x]; ring
      have hR : (fun x ↦ hptBoundFn ℓ n x * hptBMinus ((ℓ : ℝ) + 1) v x) =
          fun x ↦ S ^ 2 * (hptBoundFn ℓ n x * hptBoundFn ℓ n x) := by
        ext x; simp only [v, hptBMinus_smul, hptBMinus_hptBoundFn hn x]; ring
      rw [hL, hR, integral_const_mul, integral_const_mul, ih, mul_one] at hibp
      exact mul_left_cancel₀ (pow_ne_zero 2 hSpos.ne') (by linarith)

/-- Unit `L²(ℝ)` norm `‖ψ_ℓ^n‖ = 1` for every bound state `n < ℓ`. -/
theorem norm_hptBoundLp {ℓ n : ℕ} (h : n < ℓ) : ‖hptBoundLp ℓ n‖ = 1 := by
  have hsq : inner ℂ (hptBoundLp ℓ n) (hptBoundLp ℓ n) = ((‖hptBoundLp ℓ n‖ : ℝ) : ℂ) ^ 2 :=
    inner_self_eq_norm_sq_to_K _
  rw [inner_hptBoundLp_eq_integral h h, integral_sq_hptBoundFn_eq_one n ℓ h, Complex.ofReal_one]
    at hsq
  have hsqR : ‖hptBoundLp ℓ n‖ ^ 2 = 1 := by exact_mod_cast hsq.symm
  nlinarith [norm_nonneg (hptBoundLp ℓ n)]

/-- Orthogonality of distinct bound states `ψ_ℓ^{n₁}` and `ψ_ℓ^{n₂}` (`n₁, n₂ < ℓ`). -/
theorem inner_hptBoundLp_eq_zero {ℓ n₁ n₂ : ℕ} (h₁ : n₁ < ℓ) (h₂ : n₂ < ℓ) (hne : n₁ ≠ n₂) :
    inner ℂ (hptBoundLp ℓ n₁) (hptBoundLp ℓ n₂) = 0 := by
  obtain ⟨_, _, hbu⟩ := abs_hptBoundFn_le h₁
  obtain ⟨_, _, hbu'⟩ := abs_deriv_hptBoundFn_le h₁
  obtain ⟨_, _, hbu''⟩ := abs_deriv_deriv_hptBoundFn_le h₁
  obtain ⟨_, _, hbv⟩ := abs_hptBoundFn_le h₂
  obtain ⟨_, _, hbv'⟩ := abs_deriv_hptBoundFn_le h₂
  obtain ⟨_, _, hbv''⟩ := abs_deriv_deriv_hptBoundFn_le h₂
  have hcu := contDiff_hptBoundFn ℓ n₁
  have hcv := contDiff_hptBoundFn ℓ n₂
  have hcdu := contDiff_deriv_of_smooth hcu
  have hcdv := contDiff_deriv_of_smooth hcv
  have huv := integrable_mul_exp_one hcu.continuous hcv.continuous hbu hbv
  have huv' := integrable_mul_exp_one hcu.continuous hcdv.continuous hbu hbv'
  have hu'v := integrable_mul_exp_one hcdu.continuous hcv.continuous hbu' hbv
  have hu'v' := integrable_mul_exp_one hcdu.continuous hcdv.continuous hbu' hbv'
  have hu''v :=
    integrable_mul_exp_one (contDiff_deriv_of_smooth hcdu).continuous hcv.continuous hbu'' hbv
  have huv'' :=
    integrable_mul_exp_one hcu.continuous (contDiff_deriv_of_smooth hcdv).continuous hbu hbv''
  have hibp1 : ∫ x : ℝ, deriv (deriv (hptBoundFn ℓ n₁)) x * hptBoundFn ℓ n₂ x =
      -∫ x : ℝ, deriv (hptBoundFn ℓ n₁) x * deriv (hptBoundFn ℓ n₂) x := by
    linarith [MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ ↦ (hcdu.differentiable (by simp) x).hasDerivAt)
      (fun x _ ↦ (hcv.differentiable (by simp) x).hasDerivAt) hu'v' hu''v hu'v]
  have hibp2 : ∫ x : ℝ, hptBoundFn ℓ n₁ x * deriv (deriv (hptBoundFn ℓ n₂)) x =
      -∫ x : ℝ, deriv (hptBoundFn ℓ n₁) x * deriv (hptBoundFn ℓ n₂) x :=
    MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ ↦ (hcu.differentiable (by simp) x).hasDerivAt)
      (fun x _ ↦ (hcdv.differentiable (by simp) x).hasDerivAt) huv'' hu'v' huv'
  have hpot_int : Integrable (fun x : ℝ ↦ hptPotential ℓ x * (hptBoundFn ℓ n₁ x *
      hptBoundFn ℓ n₂ x)) := by
    refine (huv.norm.const_mul (|(ℓ : ℝ) * ((ℓ : ℝ) + 1)|)).mono'
      ((contDiff_hptPotential ℓ).continuous.aestronglyMeasurable.mul
        (hcu.continuous.mul hcv.continuous).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    have hpot_le : |hptPotential ℓ x| ≤ |(ℓ : ℝ) * ((ℓ : ℝ) + 1)| := by
      rw [hptPotential_apply, abs_div, abs_neg,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.cosh x ^ 2)]
      exact div_le_self (abs_nonneg _) (one_le_pow₀ (n := 2) (Real.one_le_cosh x))
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hpot_le (abs_nonneg _)
  have hOp_symm : ∫ x : ℝ, hptOp ℓ (hptBoundFn ℓ n₁) x * hptBoundFn ℓ n₂ x =
      ∫ x : ℝ, hptBoundFn ℓ n₁ x * hptOp ℓ (hptBoundFn ℓ n₂) x := by
    rw [show (fun x ↦ hptOp ℓ (hptBoundFn ℓ n₁) x * hptBoundFn ℓ n₂ x) =
        fun x ↦ -(deriv (deriv (hptBoundFn ℓ n₁)) x * hptBoundFn ℓ n₂ x) +
          hptPotential ℓ x * (hptBoundFn ℓ n₁ x * hptBoundFn ℓ n₂ x) from
        funext fun x ↦ by rw [hptOp_apply, hptPotential_apply]; ring,
      show (fun x ↦ hptBoundFn ℓ n₁ x * hptOp ℓ (hptBoundFn ℓ n₂) x) =
        fun x ↦ -(hptBoundFn ℓ n₁ x * deriv (deriv (hptBoundFn ℓ n₂)) x) +
          hptPotential ℓ x * (hptBoundFn ℓ n₁ x * hptBoundFn ℓ n₂ x) from
        funext fun x ↦ by rw [hptOp_apply, hptPotential_apply]; ring,
      integral_add hu''v.fun_neg hpot_int, integral_add huv''.fun_neg hpot_int,
      integral_neg, integral_neg, hibp1.trans hibp2.symm]
  have hL_eig : ∫ x : ℝ, hptOp ℓ (hptBoundFn ℓ n₁) x * hptBoundFn ℓ n₂ x =
      -(((ℓ - n₁ : ℕ) : ℝ) ^ 2) * ∫ x : ℝ, hptBoundFn ℓ n₁ x * hptBoundFn ℓ n₂ x := by
    rw [show (fun x ↦ hptOp ℓ (hptBoundFn ℓ n₁) x * hptBoundFn ℓ n₂ x) =
      fun x ↦ -(((ℓ - n₁ : ℕ) : ℝ) ^ 2) * (hptBoundFn ℓ n₁ x * hptBoundFn ℓ n₂ x) from
      funext fun x ↦ by rw [hptOp_hptBoundFn h₁ x]; ring, integral_const_mul]
  have hR_eig : ∫ x : ℝ, hptBoundFn ℓ n₁ x * hptOp ℓ (hptBoundFn ℓ n₂) x =
      -(((ℓ - n₂ : ℕ) : ℝ) ^ 2) * ∫ x : ℝ, hptBoundFn ℓ n₁ x * hptBoundFn ℓ n₂ x := by
    rw [show (fun x ↦ hptBoundFn ℓ n₁ x * hptOp ℓ (hptBoundFn ℓ n₂) x) =
      fun x ↦ -(((ℓ - n₂ : ℕ) : ℝ) ^ 2) * (hptBoundFn ℓ n₁ x * hptBoundFn ℓ n₂ x) from
      funext fun x ↦ by rw [hptOp_hptBoundFn h₂ x]; ring, integral_const_mul]
  have hdiff_ne : -(((ℓ - n₁ : ℕ) : ℝ) ^ 2) - -(((ℓ - n₂ : ℕ) : ℝ) ^ 2) ≠ 0 := by
    intro heq
    have hsq : ((ℓ - n₁ : ℕ) : ℝ) ^ 2 = ((ℓ - n₂ : ℕ) : ℝ) ^ 2 := by linarith
    have habs : ((ℓ - n₁ : ℕ) : ℝ) = ((ℓ - n₂ : ℕ) : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ ((ℓ - n₁ : ℕ) : ℝ) from Nat.cast_nonneg _,
        show (0 : ℝ) ≤ ((ℓ - n₂ : ℕ) : ℝ) from Nat.cast_nonneg _]
    have : ℓ - n₁ = ℓ - n₂ := by exact_mod_cast habs
    omega
  have hint_zero : ∫ x : ℝ, hptBoundFn ℓ n₁ x * hptBoundFn ℓ n₂ x = 0 :=
    (mul_eq_zero.mp (by linarith [hOp_symm, hL_eig, hR_eig] :
      (-(((ℓ - n₁ : ℕ) : ℝ) ^ 2) - -(((ℓ - n₂ : ℕ) : ℝ) ^ 2)) *
        ∫ x : ℝ, hptBoundFn ℓ n₁ x * hptBoundFn ℓ n₂ x = 0)).resolve_left hdiff_ne
  rw [inner_hptBoundLp_eq_integral h₁ h₂, hint_zero, Complex.ofReal_zero]

/-- Orthonormality of the finite bound-state family `{ ψ_ℓ^n | n < ℓ }` in `L²(ℝ)`. -/
theorem orthonormal_hptBoundLp (ℓ : ℕ) : Orthonormal ℂ (fun n : Fin ℓ ↦ hptBoundLp ℓ n) := by
  rw [orthonormal_iff_ite]
  intro i j
  split_ifs with hij
  · subst hij; rw [inner_self_eq_norm_sq_to_K, norm_hptBoundLp i.isLt]; simp
  · exact inner_hptBoundLp_eq_zero i.isLt j.isLt (Fin.val_ne_of_ne hij)

/-! ### 4. Klauder–Perelomov Coherent States -/

/-- Klauder–Perelomov coherent parameter `ξ(z) = -tan|z| e^{-i φ}` with `e^{i φ} = -z / |z|`
(`\ref{xih}`, simplified to `(tan|z| / |z|) z̄`). -/
noncomputable def hptCoherentParam (z : ℂ) : ℂ :=
  -(Real.tan ‖z‖ : ℂ) * (-starRingEnd ℂ z / (‖z‖ : ℂ))

/-- Defining equality for `hptCoherentParam`. -/
theorem hptCoherentParam_def (z : ℂ) :
    hptCoherentParam z = -(Real.tan ‖z‖ : ℂ) * (-starRingEnd ℂ z / (‖z‖ : ℂ)) := by
  exact hptCoherentParam.eq_1 z

@[simp]
theorem hptCoherentParam_zero : hptCoherentParam 0 = 0 := by simp [hptCoherentParam_def]

/-- Simplified polar form `ξ(z) = (tan|z| / |z|) * starRingEnd ℂ z`. -/
theorem hptCoherentParam_eq_tan_div_norm (z : ℂ) :
    hptCoherentParam z = ((Real.tan ‖z‖ / ‖z‖ : ℝ) : ℂ) * starRingEnd ℂ z := by
  rw [hptCoherentParam_def, Complex.ofReal_div]; ring

/-- Squared modulus `‖ξ(z)‖² = tan(|z|)²` (`\ref{xih}`). -/
theorem norm_sq_hptCoherentParam (z : ℂ) : ‖hptCoherentParam z‖ ^ 2 = Real.tan ‖z‖ ^ 2 := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [hptCoherentParam_eq_tan_div_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_conj, abs_div, abs_of_pos (norm_pos_iff.mpr hz),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz), sq_abs]

/-- Klauder–Perelomov expansion coefficient `C_ℓ^n(ξ)` (`\ref{cohhptKP}`, `\ref{cohhptKPc}`),
supported on `n < ℓ`. -/
noncomputable def hptCoherentCoeff (ℓ : ℕ) (ξ : ℂ) (n : ℕ) : ℂ :=
  if n < ℓ then
    (((1 + ‖ξ‖ ^ 2) ^ ((1 - (ℓ : ℝ)) / 2) : ℝ) : ℂ) * ξ ^ n *
      ((Real.sqrt (((ℓ - 1).factorial : ℝ) /
        (((ℓ - 1 - n).factorial * n.factorial : ℕ) : ℝ)) : ℝ) : ℂ)
  else 0

/-- Defining formula for `hptCoherentCoeff`. -/
theorem hptCoherentCoeff_def (ℓ : ℕ) (ξ : ℂ) (n : ℕ) :
    hptCoherentCoeff ℓ ξ n =
      if n < ℓ then
        (((1 + ‖ξ‖ ^ 2) ^ ((1 - (ℓ : ℝ)) / 2) : ℝ) : ℂ) * ξ ^ n *
          ((Real.sqrt (((ℓ - 1).factorial : ℝ) /
            (((ℓ - 1 - n).factorial * n.factorial : ℕ) : ℝ)) : ℝ) : ℂ)
      else 0 := by
  exact hptCoherentCoeff.eq_1 ℓ ξ n

/-- Closed-form expression for `C_ℓ^n(ξ)` when `n < ℓ`. -/
theorem hptCoherentCoeff_of_lt {ℓ n : ℕ} (h : n < ℓ) (ξ : ℂ) :
    hptCoherentCoeff ℓ ξ n =
      (((1 + ‖ξ‖ ^ 2) ^ ((1 - (ℓ : ℝ)) / 2) : ℝ) : ℂ) * ξ ^ n *
        ((Real.sqrt (((ℓ - 1).factorial : ℝ) /
          (((ℓ - 1 - n).factorial * n.factorial : ℕ) : ℝ)) : ℝ) : ℂ) := by
  rw [hptCoherentCoeff_def, ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot]

@[simp]
theorem hptCoherentCoeff_of_le {ℓ n : ℕ} (h : ℓ ≤ n) (ξ : ℂ) : hptCoherentCoeff ℓ ξ n = 0 := by
  rw [hptCoherentCoeff_def, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (Nat.not_lt.mpr h)]

/-- Partner coherent coefficient `C_{ℓ+k}^n(ξ)` (`\ref{cohhptKPc}`, `lines 991–993`) for
integer partner order `k : ℤ` with `1 ≤ (ℓ : ℤ) + k` and `n < ℓ + k`. -/
theorem hptCoherentCoeff_shift {ℓ n : ℕ} {k : ℤ}
    (hpos : 1 ≤ (ℓ : ℤ) + k) (hn : (n : ℤ) < (ℓ : ℤ) + k) (ξ : ℂ) :
    hptCoherentCoeff ((ℓ : ℤ) + k).toNat ξ n =
      (((1 + ‖ξ‖ ^ 2) ^ ((1 - ((ℓ : ℤ) + k : ℝ)) / 2) : ℝ) : ℂ) * ξ ^ n *
        ((Real.sqrt (((((ℓ : ℤ) + k).toNat - 1).factorial : ℝ) /
          (((((ℓ : ℤ) + k).toNat - 1 - n).factorial * n.factorial : ℕ) : ℝ)) : ℝ) : ℂ) := by
  have hn' : n < ((ℓ : ℤ) + k).toNat := by omega
  have hcast : ((((ℓ : ℤ) + k).toNat : ℕ) : ℝ) = ((ℓ : ℤ) + k : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega)
  rw [hptCoherentCoeff_of_lt hn', hcast]

/-- Squared modulus `‖C_ℓ^n(ξ)‖² = (1 + ‖ξ‖²)^{1-ℓ} C(ℓ-1, n) (‖ξ‖²)^n` for `n < ℓ`. -/
theorem norm_sq_hptCoherentCoeff {ℓ n : ℕ} (h₁ : 1 ≤ ℓ) (h₂ : n < ℓ) (ξ : ℂ) :
    ‖hptCoherentCoeff ℓ ξ n‖ ^ 2 =
      (1 + ‖ξ‖ ^ 2) ^ (-((ℓ - 1 : ℕ) : ℝ)) * (((ℓ - 1).choose n : ℝ) * (‖ξ‖ ^ 2) ^ n) := by
  have ha : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  have hexp : 2 * ((1 - (ℓ : ℝ)) / 2) = -((ℓ - 1 : ℕ) : ℝ) := by
    have hnat : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by simpa using Nat.cast_sub h₁
    linarith
  have hchoose : ((ℓ - 1).choose n : ℝ) =
      ((ℓ - 1).factorial : ℝ) / (((ℓ - 1 - n).factorial * n.factorial : ℕ) : ℝ) := by
    have hle : n ≤ ℓ - 1 := by omega
    rw [Nat.choose_eq_factorial_div_factorial hle, mul_comm (ℓ - 1 - n).factorial n.factorial]
    have hden : ((n.factorial * (ℓ - 1 - n).factorial : ℕ) : ℝ) ≠ 0 := by positivity
    exact_mod_cast Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hle) hden
  rw [hptCoherentCoeff_of_lt h₂, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    norm_pow, Real.norm_of_nonneg (Real.rpow_nonneg ha.le _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow,
    Real.sq_sqrt (by positivity), ← Real.rpow_two, ← Real.rpow_mul ha.le,
    mul_comm ((1 - (ℓ : ℝ)) / 2) 2, hexp, ← hchoose, ← pow_mul, mul_comm n 2, pow_mul]
  ring

/-- Normalization of Klauder–Perelomov coherent coefficients: `∑_{n < ℓ} ‖C_ℓ^n(ξ)‖² = 1`. -/
theorem sum_norm_sq_hptCoherentCoeff {ℓ : ℕ} (h : 1 ≤ ℓ) (ξ : ℂ) :
    ∑ n ∈ Finset.range ℓ, ‖hptCoherentCoeff ℓ ξ n‖ ^ 2 = 1 := by
  have hr : Finset.range ℓ = Finset.range ((ℓ - 1) + 1) := by congr 1; omega
  have hsum_eq : ∑ n ∈ Finset.range ℓ, ‖hptCoherentCoeff ℓ ξ n‖ ^ 2 =
      (1 + ‖ξ‖ ^ 2) ^ (-((ℓ - 1 : ℕ) : ℝ)) *
        ∑ n ∈ Finset.range ((ℓ - 1) + 1),
          (‖ξ‖ ^ 2) ^ n * (1 : ℝ) ^ ((ℓ - 1) - n) * ((ℓ - 1).choose n : ℝ) := by
    rw [Finset.mul_sum, hr]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [norm_sq_hptCoherentCoeff h (by have := Finset.mem_range.mp hn; omega) ξ]
    simp only [one_pow, mul_one]; ring
  have hbinom : ∑ n ∈ Finset.range ((ℓ - 1) + 1),
      (‖ξ‖ ^ 2) ^ n * (1 : ℝ) ^ ((ℓ - 1) - n) * ((ℓ - 1).choose n : ℝ) =
      (‖ξ‖ ^ 2 + 1) ^ (ℓ - 1) := (add_pow (‖ξ‖ ^ 2) 1 (ℓ - 1)).symm
  have ha : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  rw [hsum_eq, hbinom, add_comm (‖ξ‖ ^ 2) 1, Real.rpow_neg ha.le, Real.rpow_natCast]
  exact inv_mul_cancel₀ (pow_ne_zero (ℓ - 1) ha.ne')

/-- Klauder–Perelomov coherent state `\ref{cohhptKP}` in `L²(ℝ)`:
`ψ_ξ^{hPT} = ∑_{n < ℓ} C_ℓ^n(ξ) • ψ_ℓ^n`. -/
noncomputable def hptCoherentState (ℓ : ℕ) (ξ : ℂ) : Lp ℂ 2 (volume : Measure ℝ) :=
  ∑ n ∈ Finset.range ℓ, hptCoherentCoeff ℓ ξ n • hptBoundLp ℓ n

/-- Defining equality for `hptCoherentState`. -/
theorem hptCoherentState_def (ℓ : ℕ) (ξ : ℂ) :
    hptCoherentState ℓ ξ = ∑ n ∈ Finset.range ℓ, hptCoherentCoeff ℓ ξ n • hptBoundLp ℓ n := by
  exact hptCoherentState.eq_1 ℓ ξ

/-- Exact unit normalization `‖ψ_ξ^{hPT}‖ = 1` for every `1 ≤ ℓ` and `ξ : ℂ`. -/
theorem norm_hptCoherentState {ℓ : ℕ} (h : 1 ≤ ℓ) (ξ : ℂ) : ‖hptCoherentState ℓ ξ‖ = 1 := by
  have hstate : hptCoherentState ℓ ξ =
      ∑ n : Fin ℓ, hptCoherentCoeff ℓ ξ n • hptBoundLp ℓ n := by
    rw [hptCoherentState_def, Fin.sum_univ_eq_sum_range (fun n ↦ hptCoherentCoeff ℓ ξ n •
      hptBoundLp ℓ n)]
  have hinner : inner ℂ (hptCoherentState ℓ ξ) (hptCoherentState ℓ ξ) =
      ∑ n : Fin ℓ, ((‖hptCoherentCoeff ℓ ξ n‖ ^ 2 : ℝ) : ℂ) := by
    rw [hstate, (orthonormal_hptBoundLp ℓ).inner_sum
      (fun n : Fin ℓ ↦ hptCoherentCoeff ℓ ξ n) (fun n : Fin ℓ ↦ hptCoherentCoeff ℓ ξ n)
      Finset.univ]
    refine Finset.sum_congr rfl fun n _ ↦ by rw [Complex.conj_mul', Complex.ofReal_pow]
  have hsum : ∑ n : Fin ℓ, ((‖hptCoherentCoeff ℓ ξ n‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_sum,
      Fin.sum_univ_eq_sum_range (fun n ↦ ‖hptCoherentCoeff ℓ ξ n‖ ^ 2),
      sum_norm_sq_hptCoherentCoeff h ξ, Complex.ofReal_one]
  have hsq : inner ℂ (hptCoherentState ℓ ξ) (hptCoherentState ℓ ξ) =
      ((‖hptCoherentState ℓ ξ‖ : ℝ) : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _
  rw [hinner, hsum] at hsq
  have hsqR : ‖hptCoherentState ℓ ξ‖ ^ 2 = 1 := by exact_mod_cast hsq.symm
  nlinarith [norm_nonneg (hptCoherentState ℓ ξ)]

/-- Fourier coefficient extraction `⟪ψ_ℓ^n, ψ_ξ^{hPT}⟫ = C_ℓ^n(ξ)` for `n < ℓ`. -/
theorem inner_hptBoundLp_hptCoherentState {ℓ n : ℕ} (hn : n < ℓ) (ξ : ℂ) :
    inner ℂ (hptBoundLp ℓ n) (hptCoherentState ℓ ξ) = hptCoherentCoeff ℓ ξ n := by
  rw [hptCoherentState_def, ← Fin.sum_univ_eq_sum_range
    (fun m ↦ hptCoherentCoeff ℓ ξ m • hptBoundLp ℓ m)]
  change inner ℂ (hptBoundLp ℓ (⟨n, hn⟩ : Fin ℓ))
      (∑ m : Fin ℓ, hptCoherentCoeff ℓ ξ m • hptBoundLp ℓ m) = _
  rw [(orthonormal_hptBoundLp ℓ).inner_right_sum
    (fun m : Fin ℓ ↦ hptCoherentCoeff ℓ ξ m) (Finset.mem_univ ⟨n, hn⟩)]

end Papers.arxiv_2610_39401
