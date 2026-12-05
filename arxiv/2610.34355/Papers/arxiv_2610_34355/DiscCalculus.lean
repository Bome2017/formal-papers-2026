module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveen Gupta, "Lempert left inverses of the
   Royal and Flat geodesics of the symmetrized bidisc", arXiv:2610.34355,
   https://arxiv.org/abs/2610.34355. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.UnitDisc.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Complex Holomorphicity and Derivative Calculus on the Unit Disc and Domains

Subtypes `Complex.UnitDisc` (`𝔻`) and arbitrary subsets `D : Set E₁` of complex normed spaces
carry natural complex-differentiability predicates (`Disc.IsHolomorphic`, `IsHolomorphicOnDomain`)
and derivatives (`Disc.cderiv`, `domainFDeriv`) obtained via ambient extensions. This module
establishes algebraic closure rules, continuity, and chain rules needed throughout the formalization
of Naveen Gupta, *Lempert left inverses of the Royal and Flat geodesics of the symmetrized bidisc*
(`arXiv:2610.34355v1`).

## Main declarations

* `Papers.arxiv_2610_34355.Disc.IsHolomorphic`, `Papers.arxiv_2610_34355.Disc.cderiv`,
  `Papers.arxiv_2610_34355.Disc.cderiv_eq_deriv`,
  `Papers.arxiv_2610_34355.Disc.IsHolomorphic.cderiv`: holomorphic maps and complex derivatives
  on `𝔻` with algebraic closure and derivative holomorphicity.
* `Papers.arxiv_2610_34355.IsHolomorphicOnDomain`,
  `Papers.arxiv_2610_34355.domainFDeriv`,
  `Papers.arxiv_2610_34355.domainFDeriv_eq_fderiv`,
  `Papers.arxiv_2610_34355.cderiv_comp_domain`,
  `Papers.arxiv_2610_34355.domainFDeriv_comp`: holomorphic maps and Fréchet derivatives on
  subsets `D ⊆ E` with chain rules.

## Source correspondence

* Section 1 and Section 2 (`arXiv:2610.34355v1`): complex differentiability on `𝔻`, on open
  domains `D ⊆ E`, and coordinate/directional chain rules used in Sections 2 and 3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_34355

open Complex Filter Function Metric Set Topology
open scoped Complex.UnitDisc

namespace Disc

private lemma coe_mem_ball (z : 𝔻) : (z : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
  mem_ball_zero_iff.mpr z.norm_lt_one

section NormedTarget

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A map `φ : 𝔻 → E` on the open unit disc is holomorphic if it is the restriction of a map
`Φ : ℂ → E` complex-differentiable on `Metric.ball (0 : ℂ) 1`. -/
def IsHolomorphic (φ : 𝔻 → E) : Prop :=
  ∃ Φ : ℂ → E, DifferentiableOn ℂ Φ (Metric.ball 0 1) ∧ ∀ z : 𝔻, Φ (z : ℂ) = φ z

/-- Definitional unfolding of `Disc.IsHolomorphic`. -/
theorem isHolomorphic_def (φ : 𝔻 → E) :
    IsHolomorphic φ =
      (∃ Φ : ℂ → E, DifferentiableOn ℂ Φ (Metric.ball 0 1) ∧ ∀ z : 𝔻, Φ (z : ℂ) = φ z) := by rfl

@[grind =] theorem isHolomorphic_iff {φ : 𝔻 → E} :
    IsHolomorphic φ ↔
      ∃ Φ : ℂ → E, DifferentiableOn ℂ Φ (Metric.ball 0 1) ∧ ∀ z : 𝔻, Φ (z : ℂ) = φ z := by
  exact Iff.rfl

/-- The complex derivative of `φ : 𝔻 → E` at `z : 𝔻`, computed via zero-extension to `ℂ`. -/
noncomputable def cderiv (φ : 𝔻 → E) (z : 𝔻) : E :=
  _root_.deriv (fun w : ℂ ↦ if hw : ‖w‖ < 1 then φ (.mk w hw) else 0) (z : ℂ)

/-- Definitional unfolding of `Disc.cderiv`. -/
theorem cderiv_def (φ : 𝔻 → E) (z : 𝔻) :
    cderiv φ z =
      _root_.deriv (fun w : ℂ ↦ if hw : ‖w‖ < 1 then φ (.mk w hw) else 0) (z : ℂ) := by rfl

/-- For any ambient map `Φ : ℂ → E` agreeing with `φ` on `𝔻`, `cderiv φ z` equals
`_root_.deriv Φ (z : ℂ)`. -/
theorem cderiv_eq_deriv {φ : 𝔻 → E} {Φ : ℂ → E} (hΦ : ∀ w : 𝔻, Φ (w : ℂ) = φ w) (z : 𝔻) :
    cderiv φ z = _root_.deriv Φ (z : ℂ) := by
  rw [cderiv_def]
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds (coe_mem_ball z)] with w hw
  have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  simp [hw', ← hΦ (.mk w hw')]

/-- If an ambient representative `Φ : ℂ → E` of `φ : 𝔻 → E` has complex derivative `d` at
`(z : ℂ)`, then `cderiv φ z = d`. -/
theorem cderiv_eq_of_hasDerivAt {φ : 𝔻 → E} {Φ : ℂ → E} {d : E} {z : 𝔻}
    (h : HasDerivAt Φ d (z : ℂ)) (hΦ : ∀ w : 𝔻, Φ (w : ℂ) = φ w) : cderiv φ z = d :=
  (cderiv_eq_deriv hΦ z).trans h.deriv

/-- The canonical zero-extension of a holomorphic map `φ : 𝔻 → E` is complex-differentiable on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsHolomorphic.differentiableOn_extend {φ : 𝔻 → E} (hφ : IsHolomorphic φ) :
    DifferentiableOn ℂ (fun w : ℂ ↦ if hw : ‖w‖ < 1 then φ (.mk w hw) else 0)
      (Metric.ball 0 1) := by
  rcases hφ with ⟨Φ, hΦd, hΦ⟩
  refine hΦd.congr fun w hw ↦ ?_
  have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  simp [hw', ← hΦ (.mk w hw')]

/-- The canonical zero-extension of a holomorphic map `φ : 𝔻 → E` has derivative `cderiv φ z` at
`(z : ℂ)`. -/
theorem IsHolomorphic.hasDerivAt_extend {φ : 𝔻 → E} (hφ : IsHolomorphic φ) (z : 𝔻) :
    HasDerivAt (fun w : ℂ ↦ if hw : ‖w‖ < 1 then φ (.mk w hw) else 0) (cderiv φ z) (z : ℂ) :=
  (hφ.differentiableOn_extend.differentiableAt
    (Metric.isOpen_ball.mem_nhds (coe_mem_ball z))).hasDerivAt

/-- Every holomorphic map `φ : 𝔻 → E` is continuous. -/
theorem IsHolomorphic.continuous {φ : 𝔻 → E} (hφ : IsHolomorphic φ) : Continuous φ := by
  rcases hφ with ⟨Φ, hΦd, hΦ⟩
  exact (hΦd.continuousOn.comp_continuous UnitDisc.continuous_coe coe_mem_ball).congr hΦ

/-- Every constant map `𝔻 → E` is holomorphic. -/
@[simp] theorem isHolomorphic_const (c : E) : IsHolomorphic (fun _ : 𝔻 ↦ c) :=
  ⟨fun _ ↦ c, differentiableOn_const c, fun _ ↦ rfl⟩

/-- The complex derivative of a constant map on `𝔻` is zero. -/
@[simp] theorem cderiv_const (c : E) (z : 𝔻) : cderiv (fun _ : 𝔻 ↦ c) z = 0 := by
  rw [cderiv_eq_deriv (Φ := fun _ : ℂ ↦ c) (fun _ ↦ rfl) z, deriv_const]

/-- Holomorphic maps `𝔻 → E` are closed under pointwise addition. -/
theorem IsHolomorphic.add {φ ψ : 𝔻 → E} (hφ : IsHolomorphic φ) (hψ : IsHolomorphic ψ) :
    IsHolomorphic (fun z ↦ φ z + ψ z) := by
  rcases hφ with ⟨Φ, hΦd, hΦ⟩; rcases hψ with ⟨Ψ, hΨd, hΨ⟩
  exact ⟨fun w ↦ Φ w + Ψ w, hΦd.add hΨd, fun z ↦ by simp [hΦ z, hΨ z]⟩

/-- Derivative of a sum of holomorphic maps on `𝔻`. -/
theorem cderiv_add {φ ψ : 𝔻 → E} (hφ : IsHolomorphic φ) (hψ : IsHolomorphic ψ) (z : 𝔻) :
    cderiv (fun w ↦ φ w + ψ w) z = cderiv φ z + cderiv ψ z :=
  cderiv_eq_of_hasDerivAt ((hφ.hasDerivAt_extend z).add (hψ.hasDerivAt_extend z))
    fun w ↦ by simp [w.norm_lt_one]

/-- Holomorphic maps `𝔻 → E` are closed under pointwise negation. -/
theorem IsHolomorphic.neg {φ : 𝔻 → E} (hφ : IsHolomorphic φ) : IsHolomorphic (fun z ↦ -φ z) := by
  rcases hφ with ⟨Φ, hΦd, hΦ⟩
  exact ⟨fun w ↦ -Φ w, hΦd.neg, fun z ↦ by simp [hΦ z]⟩

/-- Derivative of the negation of a holomorphic map on `𝔻`. -/
theorem cderiv_neg {φ : 𝔻 → E} (hφ : IsHolomorphic φ) (z : 𝔻) :
    cderiv (fun w ↦ -φ w) z = -cderiv φ z :=
  cderiv_eq_of_hasDerivAt (hφ.hasDerivAt_extend z).neg fun w ↦ by simp [w.norm_lt_one]

/-- Holomorphic maps `𝔻 → E` are closed under pointwise subtraction. -/
theorem IsHolomorphic.sub {φ ψ : 𝔻 → E} (hφ : IsHolomorphic φ) (hψ : IsHolomorphic ψ) :
    IsHolomorphic (fun z ↦ φ z - ψ z) := by
  rcases hφ with ⟨Φ, hΦd, hΦ⟩; rcases hψ with ⟨Ψ, hΨd, hΨ⟩
  exact ⟨fun w ↦ Φ w - Ψ w, hΦd.sub hΨd, fun z ↦ by simp [hΦ z, hΨ z]⟩

/-- Derivative of a difference of holomorphic maps on `𝔻`. -/
theorem cderiv_sub {φ ψ : 𝔻 → E} (hφ : IsHolomorphic φ) (hψ : IsHolomorphic ψ) (z : 𝔻) :
    cderiv (fun w ↦ φ w - ψ w) z = cderiv φ z - cderiv ψ z :=
  cderiv_eq_of_hasDerivAt ((hφ.hasDerivAt_extend z).sub (hψ.hasDerivAt_extend z))
    fun w ↦ by simp [w.norm_lt_one]

/-- Holomorphic maps `𝔻 → E` are closed under scalar multiplication by a constant `c : ℂ`. -/
theorem IsHolomorphic.const_smul {φ : 𝔻 → E} (hφ : IsHolomorphic φ) (c : ℂ) :
    IsHolomorphic (fun z ↦ c • φ z) := by
  rcases hφ with ⟨Φ, hΦd, hΦ⟩
  exact ⟨fun w ↦ c • Φ w, hΦd.const_smul c, fun z ↦ by simp [hΦ z]⟩

/-- Holomorphic maps `𝔻 → E` are closed under scalar multiplication by a holomorphic scalar map
`η : 𝔻 → ℂ`. -/
theorem IsHolomorphic.smul {η : 𝔻 → ℂ} {φ : 𝔻 → E} (hη : IsHolomorphic η)
    (hφ : IsHolomorphic φ) : IsHolomorphic (fun z ↦ η z • φ z) := by
  rcases hη with ⟨H, hHd, hH⟩; rcases hφ with ⟨Φ, hΦd, hΦ⟩
  exact ⟨fun w ↦ H w • Φ w, hHd.smul hΦd, fun z ↦ by simp [hH z, hΦ z]⟩

/-- Derivative of a constant complex scalar multiple of a holomorphic map on `𝔻`. -/
theorem cderiv_const_smul {φ : 𝔻 → E} (hφ : IsHolomorphic φ) (c : ℂ) (z : 𝔻) :
    cderiv (fun w ↦ c • φ w) z = c • cderiv φ z :=
  cderiv_eq_of_hasDerivAt ((hφ.hasDerivAt_extend z).const_smul c) fun w ↦ by simp [w.norm_lt_one]

/-- Precomposition of a holomorphic map `φ : 𝔻 → E` with a holomorphic self-map `ψ : 𝔻 → 𝔻` is
holomorphic. -/
theorem IsHolomorphic.comp {φ : 𝔻 → E} (hφ : IsHolomorphic φ) {ψ : 𝔻 → 𝔻}
    (hψ : IsHolomorphic (fun z : 𝔻 ↦ (ψ z : ℂ))) : IsHolomorphic (φ ∘ ψ) := by
  rcases hφ with ⟨Φ, hΦd, hΦ⟩; rcases hψ with ⟨Ψ, hΨd, hΨ⟩
  have hmaps : MapsTo Ψ (Metric.ball 0 1) (Metric.ball 0 1) := fun w hw ↦ by
    have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have heq : Ψ w = (ψ (.mk w hw') : ℂ) := hΨ (.mk w hw')
    rw [heq]; exact coe_mem_ball (ψ (.mk w hw'))
  exact ⟨Φ ∘ Ψ, hΦd.comp hΨd hmaps, fun z ↦ by simp [Function.comp_apply, hΨ z, hΦ (ψ z)]⟩

end NormedTarget

section CompleteTarget

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- When `E` is complete, the complex derivative `cderiv φ` of a holomorphic map `φ : 𝔻 → E` is
again holomorphic on `𝔻`. -/
theorem IsHolomorphic.cderiv {φ : 𝔻 → E} (hφ : IsHolomorphic φ) : IsHolomorphic (cderiv φ) := by
  rcases hφ with ⟨Φ, hΦd, hΦ⟩
  exact ⟨_root_.deriv Φ, hΦd.deriv Metric.isOpen_ball, fun z ↦ (cderiv_eq_deriv hΦ z).symm⟩

end CompleteTarget

section ScalarAndProd

/-- The inclusion `z ↦ (z : ℂ)` on `𝔻` is holomorphic. -/
@[simp] theorem isHolomorphic_coe : IsHolomorphic (fun z : 𝔻 ↦ (z : ℂ)) :=
  ⟨id, differentiableOn_id, fun _ ↦ rfl⟩

/-- The complex derivative of `z ↦ (z : ℂ)` on `𝔻` is `1`. -/
@[simp, grind =] theorem cderiv_coe (z : 𝔻) : cderiv (fun w : 𝔻 ↦ (w : ℂ)) z = 1 := by
  rw [cderiv_eq_deriv (Φ := fun w : ℂ ↦ w) (fun _ ↦ rfl) z, deriv_id'']

/-- Holomorphic scalar maps `𝔻 → ℂ` are closed under pointwise multiplication. -/
theorem IsHolomorphic.mul {φ ψ : 𝔻 → ℂ} (hφ : IsHolomorphic φ) (hψ : IsHolomorphic ψ) :
    IsHolomorphic (fun z ↦ φ z * ψ z) := by
  rcases hφ with ⟨Φ, hΦd, hΦ⟩; rcases hψ with ⟨Ψ, hΨd, hΨ⟩
  exact ⟨fun w ↦ Φ w * Ψ w, hΦd.mul hΨd, fun z ↦ by simp [hΦ z, hΨ z]⟩

/-- Product rule for `cderiv` on holomorphic scalar maps `𝔻 → ℂ`. -/
theorem cderiv_mul {φ ψ : 𝔻 → ℂ} (hφ : IsHolomorphic φ) (hψ : IsHolomorphic ψ) (z : 𝔻) :
    cderiv (fun w ↦ φ w * ψ w) z = cderiv φ z * ψ z + φ z * cderiv ψ z := by
  have h := (hφ.hasDerivAt_extend z).mul (hψ.hasDerivAt_extend z)
  simp only [z.norm_lt_one, ↓reduceDIte, UnitDisc.mk_coe] at h
  exact cderiv_eq_of_hasDerivAt h fun w ↦ by simp [w.norm_lt_one]

/-- Holomorphic scalar maps `𝔻 → ℂ` are closed under natural-number powers. -/
theorem IsHolomorphic.pow {φ : 𝔻 → ℂ} (hφ : IsHolomorphic φ) (n : ℕ) :
    IsHolomorphic (fun z ↦ φ z ^ n) := by
  rcases hφ with ⟨Φ, hΦd, hΦ⟩
  exact ⟨fun w ↦ Φ w ^ n, hΦd.pow n, fun z ↦ by simp [hΦ z]⟩

/-- Holomorphic scalar maps `𝔻 → ℂ` are closed under pointwise division when the denominator is
nowhere vanishing on `𝔻`. -/
theorem IsHolomorphic.div {φ ψ : 𝔻 → ℂ} (hφ : IsHolomorphic φ) (hψ : IsHolomorphic ψ)
    (hψ0 : ∀ z : 𝔻, ψ z ≠ 0) : IsHolomorphic (fun z ↦ φ z / ψ z) := by
  rcases hφ with ⟨Φ, hΦd, hΦ⟩; rcases hψ with ⟨Ψ, hΨd, hΨ⟩
  refine ⟨fun w ↦ Φ w / Ψ w, hΦd.div hΨd fun w hw ↦ ?_, fun z ↦ by simp [hΦ z, hΨ z]⟩
  have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have heq : Ψ w = ψ (.mk w hw') := hΨ (.mk w hw')
  rw [heq]; exact hψ0 (.mk w hw')

/-- Quotient rule for `cderiv` on holomorphic scalar maps `𝔻 → ℂ` with nonvanishing denominator. -/
theorem cderiv_div {φ ψ : 𝔻 → ℂ} (hφ : IsHolomorphic φ) (hψ : IsHolomorphic ψ)
    (hψ0 : ∀ w : 𝔻, ψ w ≠ 0) (z : 𝔻) :
    cderiv (fun w ↦ φ w / ψ w) z = (cderiv φ z * ψ z - φ z * cderiv ψ z) / ψ z ^ 2 := by
  have hz0 : (if hw : ‖(z : ℂ)‖ < 1 then ψ (.mk (z : ℂ) hw) else 0) ≠ 0 := by
    simp [z.norm_lt_one, hψ0 z]
  have h := (hφ.hasDerivAt_extend z).div (hψ.hasDerivAt_extend z) hz0
  simp only [z.norm_lt_one, ↓reduceDIte, UnitDisc.mk_coe] at h
  exact cderiv_eq_of_hasDerivAt h fun w ↦ by simp [w.norm_lt_one]

/-- Pairing two holomorphic maps `φ₁ : 𝔻 → E₁` and `φ₂ : 𝔻 → E₂` produces a holomorphic map
`𝔻 → E₁ × E₂`. -/
theorem IsHolomorphic.prodMk {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    {φ₁ : 𝔻 → E₁} {φ₂ : 𝔻 → E₂} (h₁ : IsHolomorphic φ₁) (h₂ : IsHolomorphic φ₂) :
    IsHolomorphic (fun z ↦ (φ₁ z, φ₂ z)) := by
  rcases h₁ with ⟨Φ₁, hΦ₁d, hΦ₁⟩; rcases h₂ with ⟨Φ₂, hΦ₂d, hΦ₂⟩
  exact ⟨fun w ↦ (Φ₁ w, Φ₂ w), hΦ₁d.prodMk hΦ₂d, fun z ↦ by simp [hΦ₁ z, hΦ₂ z]⟩

/-- First-coordinate projection of a holomorphic map `𝔻 → E₁ × E₂`. -/
theorem IsHolomorphic.fst {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    {φ : 𝔻 → E₁ × E₂} (hφ : IsHolomorphic φ) : IsHolomorphic (fun z ↦ (φ z).1) := by
  rcases hφ with ⟨Φ, hΦd, hΦ⟩
  exact ⟨fun w ↦ (Φ w).1, hΦd.fst, fun z ↦ by simp [hΦ z]⟩

/-- Second-coordinate projection of a holomorphic map `𝔻 → E₁ × E₂`. -/
theorem IsHolomorphic.snd {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    {φ : 𝔻 → E₁ × E₂} (hφ : IsHolomorphic φ) : IsHolomorphic (fun z ↦ (φ z).2) := by
  rcases hφ with ⟨Φ, hΦd, hΦ⟩
  exact ⟨fun w ↦ (Φ w).2, hΦd.snd, fun z ↦ by simp [hΦ z]⟩

/-- Componentwise formula for `cderiv` of a pair of holomorphic maps `𝔻 → E₁ × E₂`. -/
theorem cderiv_prodMk {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    {φ₁ : 𝔻 → E₁} {φ₂ : 𝔻 → E₂} (h₁ : IsHolomorphic φ₁) (h₂ : IsHolomorphic φ₂) (z : 𝔻) :
    cderiv (fun w ↦ (φ₁ w, φ₂ w)) z = (cderiv φ₁ z, cderiv φ₂ z) :=
  cderiv_eq_of_hasDerivAt ((h₁.hasDerivAt_extend z).prodMk (h₂.hasDerivAt_extend z))
    fun w ↦ by simp [w.norm_lt_one]

end ScalarAndProd

end Disc

section DomainHolomorphic

variable {E₁ E₂ E₃ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
  [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]

/-- A map `g : D → E₂` defined on a subset `D : Set E₁` is holomorphic on `D` if it extends to an
ambient map `G : E₁ → E₂` complex-differentiable within `D`. -/
def IsHolomorphicOnDomain {D : Set E₁} (g : D → E₂) : Prop :=
  ∃ G : E₁ → E₂, DifferentiableOn ℂ G D ∧ ∀ q : D, G (q : E₁) = g q

/-- Definitional unfolding of `IsHolomorphicOnDomain`. -/
theorem isHolomorphicOnDomain_def {D : Set E₁} (g : D → E₂) :
    IsHolomorphicOnDomain g =
      (∃ G : E₁ → E₂, DifferentiableOn ℂ G D ∧ ∀ q : D, G (q : E₁) = g q) := by rfl

@[grind =] theorem isHolomorphicOnDomain_iff {D : Set E₁} {g : D → E₂} :
    IsHolomorphicOnDomain g ↔
      ∃ G : E₁ → E₂, DifferentiableOn ℂ G D ∧ ∀ q : D, G (q : E₁) = g q := by exact Iff.rfl

/-- The complex Fréchet derivative of `g : D → E₂` at `q : D`, computed via zero-extension to the
ambient space `E₁`. -/
noncomputable def domainFDeriv {D : Set E₁} (g : D → E₂) (q : D) : E₁ →L[ℂ] E₂ :=
  fderiv ℂ
    (fun x : E₁ ↦ @dite E₂ (x ∈ D) (Classical.propDecidable _) (fun hx ↦ g ⟨x, hx⟩) (fun _ ↦ 0))
    (q : E₁)

/-- Definitional unfolding of `domainFDeriv`. -/
theorem domainFDeriv_def {D : Set E₁} (g : D → E₂) (q : D) :
    domainFDeriv g q =
      fderiv ℂ
        (fun x : E₁ ↦ @dite E₂ (x ∈ D) (Classical.propDecidable _) (fun hx ↦ g ⟨x, hx⟩)
          (fun _ ↦ 0))
        (q : E₁) := by rfl

/-- On an open set `D ⊆ E₁`, `domainFDeriv g q` agrees with `fderiv ℂ G (q : E₁)` for any ambient
map `G : E₁ → E₂` extending `g`. -/
theorem domainFDeriv_eq_fderiv {D : Set E₁} (hD : IsOpen D) {g : D → E₂} {G : E₁ → E₂}
    (hG : ∀ r : D, G (r : E₁) = g r) (q : D) :
    domainFDeriv g q = fderiv ℂ G (q : E₁) := by
  classical
  rw [domainFDeriv_def]
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [hD.mem_nhds q.2] with x hx
  simp [hx, ← hG ⟨x, hx⟩]

/-- If `D` is open and an ambient representative `G` of `g : D → E₂` has Fréchet derivative `L` at
`(q : E₁)`, then `domainFDeriv g q = L`. -/
theorem domainFDeriv_eq_of_hasFDerivAt {D : Set E₁} (hD : IsOpen D) {g : D → E₂}
    {G : E₁ → E₂} {L : E₁ →L[ℂ] E₂} {q : D} (h : HasFDerivAt G L (q : E₁))
    (hG : ∀ r : D, G (r : E₁) = g r) : domainFDeriv g q = L :=
  (domainFDeriv_eq_fderiv hD hG q).trans h.fderiv

/-- On an open set `D`, the zero-extension of a holomorphic map `g : D → E₂` has Fréchet derivative
`domainFDeriv g q` at `(q : E₁)`. -/
theorem IsHolomorphicOnDomain.hasFDerivAt_extend {D : Set E₁} (hD : IsOpen D) {g : D → E₂}
    (hg : IsHolomorphicOnDomain g) (q : D) :
    HasFDerivAt
      (fun x : E₁ ↦ @dite E₂ (x ∈ D) (Classical.propDecidable _) (fun hx ↦ g ⟨x, hx⟩) (fun _ ↦ 0))
      (domainFDeriv g q) (q : E₁) := by
  classical
  rcases hg with ⟨G, hGd, hG⟩
  have hEq : (fun x : E₁ ↦ if hx : x ∈ D then g ⟨x, hx⟩ else 0) =ᶠ[𝓝 (q : E₁)] G := by
    filter_upwards [hD.mem_nhds q.2] with x hx
    simp [hx, ← hG ⟨x, hx⟩]
  rw [domainFDeriv_eq_fderiv hD hG q]
  exact ((hGd.differentiableAt (hD.mem_nhds q.2)).hasFDerivAt).congr_of_eventuallyEq hEq

/-- Every map `g : D → E₂` holomorphic on `D` is continuous in the subspace topology. -/
theorem IsHolomorphicOnDomain.continuous {D : Set E₁} {g : D → E₂}
    (hg : IsHolomorphicOnDomain g) : Continuous g := by
  rcases hg with ⟨G, hGd, hG⟩
  exact (hGd.continuousOn.comp_continuous continuous_subtype_val Subtype.prop).congr hG

/-- Constant maps on `D` are holomorphic. -/
@[simp] theorem isHolomorphicOnDomain_const {D : Set E₁} (c : E₂) :
    IsHolomorphicOnDomain (fun _ : D ↦ c) :=
  ⟨fun _ ↦ c, differentiableOn_const c, fun _ ↦ rfl⟩

/-- The ambient inclusion `q ↦ (q : E₁)` on `D` is holomorphic. -/
@[simp] theorem isHolomorphicOnDomain_coe (D : Set E₁) :
    IsHolomorphicOnDomain (fun q : D ↦ (q : E₁)) :=
  ⟨id, differentiableOn_id, fun _ ↦ rfl⟩

/-- Holomorphic maps on `D` are closed under pointwise addition. -/
theorem IsHolomorphicOnDomain.add {D : Set E₁} {g₁ g₂ : D → E₂}
    (h₁ : IsHolomorphicOnDomain g₁) (h₂ : IsHolomorphicOnDomain g₂) :
    IsHolomorphicOnDomain (fun q ↦ g₁ q + g₂ q) := by
  rcases h₁ with ⟨G₁, hG₁d, hG₁⟩; rcases h₂ with ⟨G₂, hG₂d, hG₂⟩
  exact ⟨fun x ↦ G₁ x + G₂ x, hG₁d.add hG₂d, fun q ↦ by simp [hG₁ q, hG₂ q]⟩

/-- Holomorphic maps on `D` are closed under pointwise negation. -/
theorem IsHolomorphicOnDomain.neg {D : Set E₁} {g : D → E₂} (hg : IsHolomorphicOnDomain g) :
    IsHolomorphicOnDomain (fun q ↦ -g q) := by
  rcases hg with ⟨G, hGd, hG⟩
  exact ⟨fun x ↦ -G x, hGd.neg, fun q ↦ by simp [hG q]⟩

/-- Holomorphic maps on `D` are closed under pointwise subtraction. -/
theorem IsHolomorphicOnDomain.sub {D : Set E₁} {g₁ g₂ : D → E₂}
    (h₁ : IsHolomorphicOnDomain g₁) (h₂ : IsHolomorphicOnDomain g₂) :
    IsHolomorphicOnDomain (fun q ↦ g₁ q - g₂ q) := by
  rcases h₁ with ⟨G₁, hG₁d, hG₁⟩; rcases h₂ with ⟨G₂, hG₂d, hG₂⟩
  exact ⟨fun x ↦ G₁ x - G₂ x, hG₁d.sub hG₂d, fun q ↦ by simp [hG₁ q, hG₂ q]⟩

/-- Holomorphic maps on `D` are closed under constant complex scalar multiplication. -/
theorem IsHolomorphicOnDomain.const_smul {D : Set E₁} {g : D → E₂}
    (hg : IsHolomorphicOnDomain g) (c : ℂ) :
    IsHolomorphicOnDomain (fun q ↦ c • g q) := by
  rcases hg with ⟨G, hGd, hG⟩
  exact ⟨fun x ↦ c • G x, hGd.const_smul c, fun q ↦ by simp [hG q]⟩

/-- Holomorphic scalar maps on `D` are closed under pointwise multiplication. -/
theorem IsHolomorphicOnDomain.mul {D : Set E₁} {g₁ g₂ : D → ℂ}
    (h₁ : IsHolomorphicOnDomain g₁) (h₂ : IsHolomorphicOnDomain g₂) :
    IsHolomorphicOnDomain (fun q ↦ g₁ q * g₂ q) := by
  rcases h₁ with ⟨G₁, hG₁d, hG₁⟩; rcases h₂ with ⟨G₂, hG₂d, hG₂⟩
  exact ⟨fun x ↦ G₁ x * G₂ x, hG₁d.mul hG₂d, fun q ↦ by simp [hG₁ q, hG₂ q]⟩

/-- Holomorphic scalar maps on `D` are closed under pointwise division when the denominator is
nowhere vanishing on `D`. -/
theorem IsHolomorphicOnDomain.div {D : Set E₁} {g₁ g₂ : D → ℂ}
    (h₁ : IsHolomorphicOnDomain g₁) (h₂ : IsHolomorphicOnDomain g₂) (h₂0 : ∀ q : D, g₂ q ≠ 0) :
    IsHolomorphicOnDomain (fun q ↦ g₁ q / g₂ q) := by
  rcases h₁ with ⟨G₁, hG₁d, hG₁⟩; rcases h₂ with ⟨G₂, hG₂d, hG₂⟩
  have hinv : DifferentiableOn ℂ (fun x ↦ G₁ x * (G₂ x)⁻¹) D :=
    hG₁d.mul (hG₂d.inv fun x hx ↦ by rw [hG₂ ⟨x, hx⟩]; exact h₂0 ⟨x, hx⟩)
  simp_rw [← div_eq_mul_inv] at hinv
  exact ⟨fun x ↦ G₁ x / G₂ x, hinv, fun q ↦ by simp [hG₁ q, hG₂ q]⟩

/-- Pairing two holomorphic maps `g₁ : D → E₂` and `g₂ : D → E₃` gives a holomorphic map
`D → E₂ × E₃`. -/
theorem IsHolomorphicOnDomain.prodMk {D : Set E₁} {g₁ : D → E₂} {g₂ : D → E₃}
    (h₁ : IsHolomorphicOnDomain g₁) (h₂ : IsHolomorphicOnDomain g₂) :
    IsHolomorphicOnDomain (fun q ↦ (g₁ q, g₂ q)) := by
  rcases h₁ with ⟨G₁, hG₁d, hG₁⟩; rcases h₂ with ⟨G₂, hG₂d, hG₂⟩
  exact ⟨fun x ↦ (G₁ x, G₂ x), hG₁d.prodMk hG₂d, fun q ↦ by simp [hG₁ q, hG₂ q]⟩

/-- Composition of a holomorphic map `g : D₂ → E₃` with `T : D₁ → D₂` whose ambient inclusion is
holomorphic on `D₁` is holomorphic on `D₁`. -/
theorem IsHolomorphicOnDomain.comp {D₁ : Set E₁} {D₂ : Set E₂} {g : D₂ → E₃}
    (hg : IsHolomorphicOnDomain g) {T : D₁ → D₂}
    (hT : IsHolomorphicOnDomain (fun q : D₁ ↦ (T q : E₂))) :
    IsHolomorphicOnDomain (g ∘ T) := by
  rcases hg with ⟨G, hGd, hG⟩; rcases hT with ⟨Φ, hΦd, hΦ⟩
  have hmaps : MapsTo Φ D₁ D₂ := fun x hx ↦ by
    have heq : Φ x = (T ⟨x, hx⟩ : E₂) := hΦ ⟨x, hx⟩
    rw [heq]; exact (T ⟨x, hx⟩).2
  exact ⟨G ∘ Φ, hGd.comp hΦd hmaps, fun q ↦ by simp [Function.comp_apply, hΦ q, hG (T q)]⟩

/-- Composition of a holomorphic map `g : D → E₂` with a holomorphic disc `f : 𝔻 → D` yields a
holomorphic map `g ∘ f : 𝔻 → E₂`. -/
theorem IsHolomorphicOnDomain.comp_unitDisc {D : Set E₁} {g : D → E₂}
    (hg : IsHolomorphicOnDomain g) {f : 𝔻 → D}
    (hf : Disc.IsHolomorphic (fun z : 𝔻 ↦ (f z : E₁))) :
    Disc.IsHolomorphic (g ∘ f) := by
  rcases hg with ⟨G, hGd, hG⟩; rcases hf with ⟨Φ, hΦd, hΦ⟩
  have hmaps : MapsTo Φ (Metric.ball 0 1) D := fun w hw ↦ by
    have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have heq : Φ w = (f (.mk w hw') : E₁) := hΦ (.mk w hw')
    rw [heq]; exact (f (.mk w hw')).2
  exact ⟨G ∘ Φ, hGd.comp hΦd hmaps, fun z ↦ by simp [Function.comp_apply, hΦ z, hG (f z)]⟩

/-- Chain rule for `Disc.cderiv (g ∘ f)` along a holomorphic disc `f : 𝔻 → D` into an open
set `D ⊆ E₁`. -/
theorem cderiv_comp_domain {D : Set E₁} (hD : IsOpen D) {f : 𝔻 → D}
    (hf : Disc.IsHolomorphic (fun w : 𝔻 ↦ (f w : E₁))) {g : D → E₂}
    (hg : IsHolomorphicOnDomain g) (z : 𝔻) :
    Disc.cderiv (g ∘ f) z =
      domainFDeriv g (f z) (Disc.cderiv (fun w : 𝔻 ↦ (f w : E₁)) z) := by
  classical
  have h1 := hg.hasFDerivAt_extend hD (f z)
  have h2 := hf.hasDerivAt_extend z
  have hEq : (if hw : ‖(z : ℂ)‖ < 1 then (f (.mk (z : ℂ) hw) : E₁) else 0) = (f z : E₁) := by
    simp [z.norm_lt_one]
  rw [← hEq] at h1
  exact Disc.cderiv_eq_of_hasDerivAt (h1.comp_hasDerivAt (z : ℂ) h2)
    fun w ↦ by dsimp [Function.comp_apply]; simp [w.norm_lt_one]

/-- Chain rule for `domainFDeriv (g ∘ T)` across open subsets `D₁ ⊆ E₁` and `D₂ ⊆ E₂`. -/
theorem domainFDeriv_comp {D₁ : Set E₁} {D₂ : Set E₂} (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂)
    {T : D₁ → D₂} (hT : IsHolomorphicOnDomain (fun q : D₁ ↦ (T q : E₂)))
    {g : D₂ → E₃} (hg : IsHolomorphicOnDomain g) (q : D₁) :
    domainFDeriv (g ∘ T) q =
      (domainFDeriv g (T q)).comp (domainFDeriv (fun r : D₁ ↦ (T r : E₂)) q) := by
  classical
  have h1 := hg.hasFDerivAt_extend hD₂ (T q)
  have h2 := hT.hasFDerivAt_extend hD₁ q
  have hEq : (if hx : (q : E₁) ∈ D₁ then (T ⟨(q : E₁), hx⟩ : E₂) else 0) = (T q : E₂) := by
    simp [q.2]
  rw [← hEq] at h1
  exact domainFDeriv_eq_of_hasFDerivAt hD₁ (h1.comp (q : E₁) h2)
    fun r ↦ by simp [r.2, (T r).2]

end DomainHolomorphic

end Papers.arxiv_2610_34355
