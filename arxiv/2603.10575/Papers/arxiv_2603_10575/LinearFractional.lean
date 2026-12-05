module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artur Blois, Ben-Hur Eidt, Paulo Lupatini,
   Osmar R. Severiano, "Shadowing phenomenon for composition operators on the Hardy space
   $H^2(\mathbb{D})$", arXiv:2603.10575, https://arxiv.org/abs/2603.10575v2, DOI:
   https://doi.org/10.4153/s000843952610280x. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.HardyCompositionBounds
public import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
public import PaperLib.Analysis.Fourier.HardyComposition
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Analysis.Complex.UnitDisc.Basic

public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.FixedPoint
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Classification

/-!
# Linear Fractional Self-Maps, Hardy Operators, and Riemann Sphere Extension

This module formalizes linear fractional self-maps of the open unit disk `Metric.ball (0 : ℂ) 1`,
their induced composition operators on `TauCeti.HardySpace` and `Complex.DiskHardySpace p`, the
unitary isomorphism `Complex.DiskHardySpace 2 ≃ₗᵢ[ℂ] TauCeti.HardySpace`, the Möbius extension to
the Riemann sphere `OnePoint ℂ`, and holomorphic disk automorphisms under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_10575.LinearFractionalSelfMap`: linear fractional self-maps
  `φ(z) = (a z + b) / (c z + d)` of `Metric.ball (0 : ℂ) 1` with `a d - b c ≠ 0` and pole-free
  denominator on the open unit disk.
- `Papers.arxiv_2603_10575.lftCompOp`, `Papers.arxiv_2603_10575.lftDiskHardyCompOp`: bounded
  composition operators induced by a linear fractional self-map on `TauCeti.HardySpace` and
  `Complex.DiskHardySpace p`, with `one_mem_spectrum_lftCompOp` (`1 ∈ σ(C_φ)`).
- `Papers.arxiv_2603_10575.diskHardySpaceTwoEquiv`: canonical unitary isomorphism
  `Complex.DiskHardySpace 2 ≃ₗᵢ[ℂ] TauCeti.HardySpace` intertwining `lftDiskHardyCompOp 2 φ` and
  `lftCompOp φ`.
- `Papers.arxiv_2603_10575.LinearFractionalSelfMap.mobiusMatrix`,
  `Papers.arxiv_2603_10575.LinearFractionalSelfMap.toRiemannSphere`,
  `Papers.arxiv_2603_10575.LinearFractionalSelfMap.fixedPoints`: extended Möbius bijection on
  `OnePoint ℂ` and its fixed-point set.
- `Papers.arxiv_2603_10575.LinearFractionalSelfMap.IsIdentityOnDisk`,
  `Papers.arxiv_2603_10575.LinearFractionalSelfMap.IsDiskAutomorphism`: identity and disk
  automorphism predicates with bijectivity and standard Möbius factor characterizations.

## Source correspondence

In `arXiv:2603.10575v2` (`Arquivo_corrigido.tex`):
- Subsection 2.2 (`Arquivo_corrigido.tex:173-203`, `\eqref{lft}`): Hardy space reproducing kernel
  fixed point `C_φ k_0 = k_0` and `LFT(𝔻)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_10575

open Complex Metric Set
open scoped ComplexConjugate OnePoint

/-! ### Linear fractional self-maps of the open unit disk -/

/-- A linear fractional self-map `φ(z) = (a z + b) / (c z + d)` of the open unit disk
`Metric.ball (0 : ℂ) 1`, guarded against poles on `Metric.ball (0 : ℂ) 1`. -/
@[ext]
structure LinearFractionalSelfMap where
  /-- Numerator linear coefficient. -/
  a : ℂ
  /-- Numerator constant coefficient. -/
  b : ℂ
  /-- Denominator linear coefficient. -/
  c : ℂ
  /-- Denominator constant coefficient. -/
  d : ℂ
  /-- Non-degeneracy of the Möbius matrix `[[a, b], [c, d]]`. -/
  det_ne_zero : a * d - b * c ≠ 0
  /-- Absence of poles in the open unit disk. -/
  denom_ne_zero : ∀ z ∈ Metric.ball (0 : ℂ) 1, c * z + d ≠ 0
  /-- Self-map property into the open unit disk. -/
  mapsTo_disk :
    Set.MapsTo (fun z : ℂ ↦ (a * z + b) / (c * z + d))
      (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)

/-- Pointwise evaluation of a `LinearFractionalSelfMap` on `ℂ`. -/
@[expose] def LinearFractionalSelfMap.eval (φ : LinearFractionalSelfMap) (z : ℂ) : ℂ :=
  (φ.a * z + φ.b) / (φ.c * z + φ.d)

/-- Coercion of a `LinearFractionalSelfMap` to a function `ℂ → ℂ`. -/
instance LinearFractionalSelfMap.instCoeFun :
    CoeFun LinearFractionalSelfMap (fun _ ↦ ℂ → ℂ) :=
  ⟨LinearFractionalSelfMap.eval⟩

theorem LinearFractionalSelfMap.coe_def (φ : LinearFractionalSelfMap) :
    (φ : ℂ → ℂ) = fun z : ℂ ↦ (φ.a * z + φ.b) / (φ.c * z + φ.d) := rfl

@[grind =]
theorem LinearFractionalSelfMap.apply_eq (φ : LinearFractionalSelfMap) (z : ℂ) :
    φ z = (φ.a * z + φ.b) / (φ.c * z + φ.d) := rfl

theorem LinearFractionalSelfMap.d_ne_zero (φ : LinearFractionalSelfMap) : φ.d ≠ 0 := by
  simpa using φ.denom_ne_zero 0 (mem_ball_self zero_lt_one)

theorem LinearFractionalSelfMap.norm_c_le_norm_d (φ : LinearFractionalSelfMap) :
    ‖φ.c‖ ≤ ‖φ.d‖ := by
  by_contra hlt
  push Not at hlt
  have hc : φ.c ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hlt)
  have hz : -φ.d / φ.c ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, norm_neg]
    exact (div_lt_one (norm_pos_iff.mpr hc)).mpr hlt
  exact φ.denom_ne_zero _ hz (by field_simp [hc]; ring)

theorem LinearFractionalSelfMap.apply_mem_disk (φ : LinearFractionalSelfMap) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : φ z ∈ Metric.ball (0 : ℂ) 1 :=
  φ.mapsTo_disk hz

/-- Every linear fractional self-map is holomorphic on the open unit disk. -/
theorem LinearFractionalSelfMap.differentiableOn_disk (φ : LinearFractionalSelfMap) :
    DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) :=
  ((differentiable_const φ.a |>.mul differentiable_id |>.add
      (differentiable_const φ.b)).differentiableOn).div
    ((differentiable_const φ.c |>.mul differentiable_id |>.add
      (differentiable_const φ.d)).differentiableOn)
    φ.denom_ne_zero

/-- Two linear fractional self-maps agreeing on `Metric.ball (0 : ℂ) 1` have proportional
coefficient quadruples `(a, b, c, d)`. -/
theorem LinearFractionalSelfMap.exists_proportional_of_eqOn
    {φ ψ : LinearFractionalSelfMap} (h : Set.EqOn φ ψ (Metric.ball (0 : ℂ) 1)) :
    ∃ μ : ℂ, μ ≠ 0 ∧ ψ.a = μ * φ.a ∧ ψ.b = μ * φ.b ∧ ψ.c = μ * φ.c ∧ ψ.d = μ * φ.d := by
  have hpoly : ∀ z ∈ ball (0 : ℂ) 1,
      (φ.a * z + φ.b) * (ψ.c * z + ψ.d) = (ψ.a * z + ψ.b) * (φ.c * z + φ.d) := fun z hz ↦ by
    have hz1 := φ.denom_ne_zero z hz
    have hz2 := ψ.denom_ne_zero z hz
    have heq : (φ.a * z + φ.b) / (φ.c * z + φ.d) = (ψ.a * z + ψ.b) / (ψ.c * z + ψ.d) := h hz
    exact (div_eq_div_iff hz1 hz2).mp heq
  have h0 := hpoly 0 (mem_ball_self zero_lt_one)
  have hp := hpoly (1 / 2) (by rw [mem_ball_zero_iff]; norm_num)
  have hm := hpoly (-1 / 2) (by rw [mem_ball_zero_iff]; norm_num)
  have hC : φ.b * ψ.d = ψ.b * φ.d := by simpa using h0
  have hB : φ.a * ψ.d + φ.b * ψ.c = ψ.a * φ.d + ψ.b * φ.c := by
    linear_combination hp - hm
  have hA : φ.a * ψ.c = ψ.a * φ.c := by
    linear_combination 2 * hp + 2 * hm - 4 * hC
  have hd1 : φ.d ≠ 0 := φ.d_ne_zero
  have hd2 : ψ.d ≠ 0 := ψ.d_ne_zero
  have hdet_mul : (φ.a * φ.d - φ.b * φ.c) * (ψ.c * φ.d - ψ.d * φ.c) = 0 := by
    linear_combination φ.d * φ.d * hA - φ.c * φ.d * hB + φ.c * φ.c * hC
  have hc_mul : ψ.c * φ.d = ψ.d * φ.c :=
    sub_eq_zero.mp ((mul_eq_zero.mp hdet_mul).resolve_left φ.det_ne_zero)
  have ha_mul : ψ.a * φ.d = ψ.d * φ.a := by
    have hmul : (ψ.a * φ.d - ψ.d * φ.a) * φ.d = 0 := by
      linear_combination -φ.d * hB + φ.b * hc_mul + φ.c * hC
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hd1)
  have hb_mul : ψ.b * φ.d = ψ.d * φ.b := by linear_combination -hC
  refine ⟨ψ.d / φ.d, div_ne_zero hd2 hd1, ?_, ?_, ?_, (div_mul_cancel₀ ψ.d hd1).symm⟩
  · exact (eq_div_of_mul_eq hd1 ha_mul).trans (mul_div_right_comm _ _ _)
  · exact (eq_div_of_mul_eq hd1 hb_mul).trans (mul_div_right_comm _ _ _)
  · exact (eq_div_of_mul_eq hd1 hc_mul).trans (mul_div_right_comm _ _ _)

/-! ### Identity, composition, iterates, and Hardy composition operators -/

/-- The identity linear fractional self-map `z ↦ z` of `Metric.ball (0 : ℂ) 1`. -/
@[expose] def idLFT : LinearFractionalSelfMap where
  a := 1
  b := 0
  c := 0
  d := 1
  det_ne_zero := by norm_num
  denom_ne_zero _ _ := by norm_num
  mapsTo_disk z hz := by simpa using hz

theorem idLFT_apply (z : ℂ) : idLFT z = z := by
  simp [idLFT, LinearFractionalSelfMap.apply_eq]

/-- Composition of two linear fractional self-maps via Möbius matrix multiplication. -/
@[expose] def LinearFractionalSelfMap.comp (φ ψ : LinearFractionalSelfMap) :
    LinearFractionalSelfMap where
  a := φ.a * ψ.a + φ.b * ψ.c
  b := φ.a * ψ.b + φ.b * ψ.d
  c := φ.c * ψ.a + φ.d * ψ.c
  d := φ.c * ψ.b + φ.d * ψ.d
  det_ne_zero := by
    have hmul := mul_ne_zero φ.det_ne_zero ψ.det_ne_zero
    intro h0
    apply hmul
    linear_combination h0
  denom_ne_zero z hz := by
    have hψd := ψ.denom_ne_zero z hz
    have hφd := φ.denom_ne_zero (ψ z) (ψ.apply_mem_disk hz)
    simp only [LinearFractionalSelfMap.apply_eq] at hφd
    have hfac : (φ.c * ψ.a + φ.d * ψ.c) * z + (φ.c * ψ.b + φ.d * ψ.d) =
        (φ.c * ((ψ.a * z + ψ.b) / (ψ.c * z + ψ.d)) + φ.d) * (ψ.c * z + ψ.d) := by
      field_simp [hψd]
      ring
    rw [hfac]
    exact mul_ne_zero hφd hψd
  mapsTo_disk z hz := by
    have hψd := ψ.denom_ne_zero z hz
    have hφd := φ.denom_ne_zero (ψ z) (ψ.apply_mem_disk hz)
    simp only [LinearFractionalSelfMap.apply_eq] at hφd
    have heq : ((φ.a * ψ.a + φ.b * ψ.c) * z + (φ.a * ψ.b + φ.b * ψ.d)) /
        ((φ.c * ψ.a + φ.d * ψ.c) * z + (φ.c * ψ.b + φ.d * ψ.d)) = φ (ψ z) := by
      simp only [LinearFractionalSelfMap.apply_eq]
      field_simp [hψd, hφd]
      ring
    dsimp only
    rw [heq]
    exact φ.apply_mem_disk (ψ.apply_mem_disk hz)

@[simp]
theorem LinearFractionalSelfMap.comp_apply_of_mem (φ ψ : LinearFractionalSelfMap) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : (φ.comp ψ) z = φ (ψ z) := by
  have hψd := ψ.denom_ne_zero z hz
  have hφd := φ.denom_ne_zero (ψ z) (ψ.apply_mem_disk hz)
  simp only [LinearFractionalSelfMap.comp, LinearFractionalSelfMap.apply_eq] at hφd ⊢
  field_simp [hψd, hφd]
  ring

/-- The `n`-th iterate of a `LinearFractionalSelfMap` as a `LinearFractionalSelfMap`. -/
@[expose] def LinearFractionalSelfMap.iterateLFT (φ : LinearFractionalSelfMap) :
    ℕ → LinearFractionalSelfMap
  | 0 => idLFT
  | n + 1 => φ.comp (φ.iterateLFT n)

@[simp]
theorem LinearFractionalSelfMap.iterateLFT_zero (φ : LinearFractionalSelfMap) :
    φ.iterateLFT 0 = idLFT := rfl

@[simp]
theorem LinearFractionalSelfMap.iterateLFT_succ (φ : LinearFractionalSelfMap) (n : ℕ) :
    φ.iterateLFT (n + 1) = φ.comp (φ.iterateLFT n) := rfl

@[simp]
theorem LinearFractionalSelfMap.iterateLFT_apply_of_mem (φ : LinearFractionalSelfMap) :
    ∀ (n : ℕ) {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 → (φ.iterateLFT n) z = (φ^[n]) z
  | 0, z, _ => by
    rw [LinearFractionalSelfMap.iterateLFT_zero, idLFT_apply, Function.iterate_zero, id_eq]
  | n + 1, z, hz => by
    rw [iterateLFT_succ, comp_apply_of_mem _ _ hz, iterateLFT_apply_of_mem φ n hz,
      Function.iterate_succ_apply']

/-- Bounded composition operator `C_φ` on `TauCeti.HardySpace` induced by a
`LinearFractionalSelfMap`. -/
def lftCompOp (φ : LinearFractionalSelfMap) : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
  TauCeti.HardySpace.compositionOp φ φ.differentiableOn_disk (fun _ hz ↦ φ.apply_mem_disk hz)

theorem lftCompOp_def (φ : LinearFractionalSelfMap) :
    lftCompOp φ = TauCeti.HardySpace.compositionOp φ φ.differentiableOn_disk
      (fun _ hz ↦ φ.apply_mem_disk hz) := by
  unfold lftCompOp
  rfl

@[simp]
theorem diskFunction_lftCompOp (φ : LinearFractionalSelfMap) (f : TauCeti.HardySpace) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (lftCompOp φ f).diskFunction z = f.diskFunction (φ z) :=
  TauCeti.HardySpace.diskFunction_compositionOp φ.differentiableOn_disk
    (fun _ hz ↦ φ.apply_mem_disk hz) f hz

theorem lftCompOp_congr {φ ψ : LinearFractionalSelfMap}
    (h : Set.EqOn φ ψ (Metric.ball (0 : ℂ) 1)) : lftCompOp φ = lftCompOp ψ :=
  TauCeti.HardySpace.compositionOp_congr _ _ _ _ h

@[simp]
theorem lftCompOp_idLFT : lftCompOp idLFT = ContinuousLinearMap.id ℂ TauCeti.HardySpace := by
  ext1 f
  rw [← sub_eq_zero, ← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]
  intro z hz
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [sub_eq_add_neg, TauCeti.HardySpace.diskFunction_add _ _ hz_norm,
    ← neg_one_smul ℂ (ContinuousLinearMap.id ℂ TauCeti.HardySpace f),
    TauCeti.HardySpace.diskFunction_smul, neg_one_mul,
    diskFunction_lftCompOp _ _ hz, idLFT_apply]
  simp

theorem lftCompOp_comp (φ ψ : LinearFractionalSelfMap) :
    lftCompOp (φ.comp ψ) = (lftCompOp ψ).comp (lftCompOp φ) := by
  rw [lftCompOp_def, lftCompOp_def, lftCompOp_def,
    ← TauCeti.HardySpace.compositionOp_comp φ.differentiableOn_disk
      (fun _ hz ↦ φ.apply_mem_disk hz) ψ.differentiableOn_disk (fun _ hz ↦ ψ.apply_mem_disk hz)]
  exact TauCeti.HardySpace.compositionOp_congr _ _ _ _ fun z hz ↦ φ.comp_apply_of_mem ψ hz

/-- Iteration identity `C_φ^n = C_{φ^{[n]}}` on `TauCeti.HardySpace`. -/
theorem lftCompOp_pow (φ : LinearFractionalSelfMap) :
    ∀ n : ℕ, (lftCompOp φ) ^ n = lftCompOp (φ.iterateLFT n)
  | 0 => by simp [ContinuousLinearMap.one_def]
  | n + 1 => by
    rw [pow_succ, lftCompOp_pow φ n, LinearFractionalSelfMap.iterateLFT_succ, lftCompOp_comp]
    rfl

@[simp]
theorem diskFunction_lftCompOp_pow (φ : LinearFractionalSelfMap) (n : ℕ)
    (f : TauCeti.HardySpace) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (((lftCompOp φ) ^ n) f).diskFunction z = f.diskFunction ((φ^[n]) z) := by
  rw [lftCompOp_pow, diskFunction_lftCompOp _ _ hz, φ.iterateLFT_apply_of_mem n hz]

/-- Every linear fractional composition operator fixes the reproducing kernel `k_0` at `0`. -/
@[simp]
theorem lftCompOp_reproducingKernel_zero (φ : LinearFractionalSelfMap) :
    lftCompOp φ (TauCeti.HardySpace.reproducingKernel ⟨0, mem_ball_self zero_lt_one⟩) =
      TauCeti.HardySpace.reproducingKernel ⟨0, mem_ball_self zero_lt_one⟩ := by
  set k0 := TauCeti.HardySpace.reproducingKernel ⟨0, mem_ball_self zero_lt_one⟩
  rw [← sub_eq_zero, ← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]
  intro z hz
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hφz_norm : ‖φ z‖ < 1 := mem_ball_zero_iff.mp (φ.apply_mem_disk hz)
  rw [sub_eq_add_neg, TauCeti.HardySpace.diskFunction_add _ _ hz_norm,
    ← neg_one_smul ℂ k0, TauCeti.HardySpace.diskFunction_smul, neg_one_mul,
    diskFunction_lftCompOp φ k0 hz,
    @TauCeti.HardySpace.diskFunction_reproducingKernel ⟨0, mem_ball_self zero_lt_one⟩
      (φ z) hφz_norm,
    @TauCeti.HardySpace.diskFunction_reproducingKernel ⟨0, mem_ball_self zero_lt_one⟩ z hz_norm]
  simp

/-- Because `C_φ k_0 = k_0` and `k_0 ≠ 0`, `1` lies in the spectrum of `C_φ`. -/
theorem one_mem_spectrum_lftCompOp (φ : LinearFractionalSelfMap) :
    (1 : ℂ) ∈ spectrum ℂ (lftCompOp φ) := by
  rw [spectrum.mem_iff]
  intro hunit
  obtain ⟨u, hu⟩ := hunit
  let k0 := TauCeti.HardySpace.reproducingKernel ⟨0, mem_ball_self zero_lt_one⟩
  have hzero :
      (algebraMap ℂ (TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) 1 - lftCompOp φ) k0 = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, one_smul, sub_apply, one_apply_eq_self,
      lftCompOp_reproducingKernel_zero, sub_self]
  have hu0 : (u : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) k0 = 0 := by
    rw [hu]
    exact hzero
  have hk0 : k0 = 0 := by
    calc
      k0 = ((↑u⁻¹ * ↑u : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)) k0 := by
        rw [Units.inv_mul]; rfl
      _ = (↑u⁻¹ : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)
          ((u : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) k0) := rfl
      _ = 0 := by rw [hu0, map_zero]
  exact TauCeti.HardySpace.reproducingKernel_ne_zero ⟨0, mem_ball_self zero_lt_one⟩ hk0

/-! ### Composition operators on `Complex.DiskHardySpace p` and $H^2$ equivalence -/

/-- Bounded composition operator `C_φ` on `Complex.DiskHardySpace p` ($1 \le p < \infty$) induced
by a `LinearFractionalSelfMap`. -/
def lftDiskHardyCompOp (p : ℝ) [Fact (1 ≤ p)] (φ : LinearFractionalSelfMap) :
    Complex.DiskHardySpace p →L[ℂ] Complex.DiskHardySpace p :=
  Complex.DiskHardySpace.compOp p φ.differentiableOn_disk (fun _ hz ↦ φ.apply_mem_disk hz)

theorem lftDiskHardyCompOp_def (p : ℝ) [Fact (1 ≤ p)] (φ : LinearFractionalSelfMap) :
    lftDiskHardyCompOp p φ =
      Complex.DiskHardySpace.compOp p φ.differentiableOn_disk (fun _ hz ↦ φ.apply_mem_disk hz) := by
  unfold lftDiskHardyCompOp
  rfl

@[simp]
theorem diskHardy_lftDiskHardyCompOp_apply (p : ℝ) [Fact (1 ≤ p)] (φ : LinearFractionalSelfMap)
    (f : Complex.DiskHardySpace p) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    lftDiskHardyCompOp p φ f z = f (φ z) :=
  Complex.DiskHardySpace.compOp_apply_of_mem p φ.differentiableOn_disk
    (fun _ hz ↦ φ.apply_mem_disk hz) f hz

theorem lftDiskHardyCompOp_congr (p : ℝ) [Fact (1 ≤ p)] {φ ψ : LinearFractionalSelfMap}
    (h : Set.EqOn φ ψ (Metric.ball (0 : ℂ) 1)) :
    lftDiskHardyCompOp p φ = lftDiskHardyCompOp p ψ := by
  ext1 f
  refine Complex.DiskHardySpace.ext fun z hz ↦ ?_
  rw [diskHardy_lftDiskHardyCompOp_apply p φ f hz,
    diskHardy_lftDiskHardyCompOp_apply p ψ f hz, h hz]

@[simp]
theorem lftDiskHardyCompOp_idLFT (p : ℝ) [Fact (1 ≤ p)] :
    lftDiskHardyCompOp p idLFT = ContinuousLinearMap.id ℂ (Complex.DiskHardySpace p) := by
  rw [show lftDiskHardyCompOp p idLFT =
        Complex.DiskHardySpace.compOp p differentiableOn_id (mapsTo_id (ball 0 1)) by
      ext1 f
      refine Complex.DiskHardySpace.ext fun z hz ↦ ?_
      rw [diskHardy_lftDiskHardyCompOp_apply p idLFT f hz, idLFT_apply,
        Complex.DiskHardySpace.compOp_apply_of_mem p differentiableOn_id
          (mapsTo_id (ball 0 1)) f hz, id_eq]]
  exact Complex.DiskHardySpace.compOp_id p

theorem lftDiskHardyCompOp_comp (p : ℝ) [Fact (1 ≤ p)] (φ ψ : LinearFractionalSelfMap) :
    lftDiskHardyCompOp p (φ.comp ψ) =
      (lftDiskHardyCompOp p ψ).comp (lftDiskHardyCompOp p φ) := by
  ext1 f
  refine Complex.DiskHardySpace.ext fun z hz ↦ ?_
  rw [diskHardy_lftDiskHardyCompOp_apply p _ f hz, φ.comp_apply_of_mem ψ hz,
    ContinuousLinearMap.comp_apply, diskHardy_lftDiskHardyCompOp_apply p ψ _ hz,
    diskHardy_lftDiskHardyCompOp_apply p φ f (ψ.apply_mem_disk hz)]

/-- Iteration identity `C_φ^n = C_{φ^{[n]}}` on `Complex.DiskHardySpace p`. -/
theorem lftDiskHardyCompOp_pow (p : ℝ) [Fact (1 ≤ p)] (φ : LinearFractionalSelfMap) :
    ∀ n : ℕ, (lftDiskHardyCompOp p φ) ^ n = lftDiskHardyCompOp p (φ.iterateLFT n)
  | 0 => by simp [ContinuousLinearMap.one_def]
  | n + 1 => by
    rw [pow_succ, lftDiskHardyCompOp_pow p φ n, LinearFractionalSelfMap.iterateLFT_succ,
      lftDiskHardyCompOp_comp]
    rfl

@[simp]
theorem diskHardy_lftDiskHardyCompOp_pow (p : ℝ) [Fact (1 ≤ p)] (φ : LinearFractionalSelfMap)
    (n : ℕ) (f : Complex.DiskHardySpace p) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (((lftDiskHardyCompOp p φ) ^ n) f) z = f ((φ^[n]) z) := by
  rw [lftDiskHardyCompOp_pow, diskHardy_lftDiskHardyCompOp_apply p _ f hz,
    φ.iterateLFT_apply_of_mem n hz]

@[simp]
theorem lftDiskHardyCompOp_monomial_zero (p : ℝ) [Fact (1 ≤ p)] (φ : LinearFractionalSelfMap) :
    lftDiskHardyCompOp p φ (Complex.DiskHardySpace.monomial p 0) =
      Complex.DiskHardySpace.monomial p 0 := by
  refine Complex.DiskHardySpace.ext fun z hz ↦ ?_
  rw [diskHardy_lftDiskHardyCompOp_apply p φ _ hz,
    Complex.DiskHardySpace.monomial_apply_of_mem 0 (φ.apply_mem_disk hz),
    Complex.DiskHardySpace.monomial_apply_of_mem 0 hz, pow_zero, pow_zero]

/-- On `Complex.DiskHardySpace p`, `1` lies in the spectrum of `C_φ` because `C_φ 1 = 1`. -/
theorem one_mem_spectrum_lftDiskHardyCompOp (p : ℝ) [Fact (1 ≤ p)]
    (φ : LinearFractionalSelfMap) :
    (1 : ℂ) ∈ spectrum ℂ (lftDiskHardyCompOp p φ) := by
  rw [spectrum.mem_iff]
  intro hunit
  obtain ⟨u, hu⟩ := hunit
  let e0 := Complex.DiskHardySpace.monomial p 0
  have hzero :
      (algebraMap ℂ (Complex.DiskHardySpace p →L[ℂ] Complex.DiskHardySpace p) 1 -
        lftDiskHardyCompOp p φ) e0 = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, one_smul, sub_apply, one_apply_eq_self,
      lftDiskHardyCompOp_monomial_zero, sub_self]
  have hu0 : (u : Complex.DiskHardySpace p →L[ℂ] Complex.DiskHardySpace p) e0 = 0 := by
    rw [hu]
    exact hzero
  have he0 : e0 = 0 := by
    calc
      e0 = ((↑u⁻¹ * ↑u : Complex.DiskHardySpace p →L[ℂ] Complex.DiskHardySpace p)) e0 := by
        rw [Units.inv_mul]; rfl
      _ = (↑u⁻¹ : Complex.DiskHardySpace p →L[ℂ] Complex.DiskHardySpace p)
          ((u : Complex.DiskHardySpace p →L[ℂ] Complex.DiskHardySpace p) e0) := rfl
      _ = 0 := by rw [hu0, map_zero]
  exact Complex.DiskHardySpace.monomial_zero_ne_zero p he0

private def diskHardyTwoToEllTwo :
    Complex.DiskHardySpace 2 →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun f :=
    ⟨fun n ↦ Complex.DiskHardySpace.taylorCoeffCLM 2 n f,
      memℓp_gen (by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (Complex.DiskHardySpace.parseval_diskHardySpace_two f).summable)⟩
  map_add' f g := by
    ext n
    simp only [lp.coeFn_add, Pi.add_apply, map_add]
  map_smul' c f := by
    ext n
    simp only [lp.coeFn_smul, Pi.smul_apply, map_smul, RingHom.id_apply]
  norm_map' f := by
    have hparse := Complex.DiskHardySpace.parseval_diskHardySpace_two f
    let y : lp (fun _ : ℕ ↦ ℂ) 2 :=
      ⟨fun n ↦ Complex.DiskHardySpace.taylorCoeffCLM 2 n f,
        memℓp_gen (by
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hparse.summable)⟩
    have hnorm : ‖y‖ ^ (2 : ℝ) = ∑' n : ℕ, ‖y n‖ ^ (2 : ℝ) :=
      lp.norm_rpow_eq_tsum (p := 2) (by norm_num) y
    have hy_sum : ∑' n : ℕ, ‖y n‖ ^ (2 : ℝ) = ‖f‖ ^ 2 := by
      simpa only [y, Real.rpow_two] using hparse.tsum_eq
    have hsq : ‖y‖ ^ 2 = ‖f‖ ^ 2 := by
      simpa only [Real.rpow_two] using hnorm.trans hy_sum
    exact (sq_eq_sq₀ (norm_nonneg y) (norm_nonneg f)).mp hsq

private def diskHardyTwoToTauCeti : Complex.DiskHardySpace 2 →ₗᵢ[ℂ] TauCeti.HardySpace :=
  TauCeti.hardyBasis.repr.symm.toLinearIsometry.comp diskHardyTwoToEllTwo

private lemma diskHardyTwoToTauCeti_monomial (n : ℕ) :
    diskHardyTwoToTauCeti (Complex.DiskHardySpace.monomial 2 n) = TauCeti.hardyBasis n := by
  apply TauCeti.hardyBasis.repr.injective
  ext k
  dsimp only [diskHardyTwoToTauCeti, LinearIsometry.coe_comp, Function.comp_apply,
    LinearIsometryEquiv.coe_toLinearIsometry]
  rw [TauCeti.hardyBasis.repr.apply_symm_apply]
  change Complex.DiskHardySpace.taylorCoeffCLM 2 k (Complex.DiskHardySpace.monomial 2 n) =
    (TauCeti.hardyBasis.repr (TauCeti.hardyBasis n)) k
  rw [Complex.DiskHardySpace.taylorCoeffCLM_monomial, TauCeti.hardyBasis.repr_self,
    lp.single_apply, Pi.single_apply]

private lemma diskHardyTwoToTauCeti_surjective :
    Function.Surjective diskHardyTwoToTauCeti := by
  have hclo : IsClosed (diskHardyTwoToTauCeti.toLinearMap.range : Set TauCeti.HardySpace) := by
    rw [LinearMap.coe_range]
    refine isSeqClosed_iff_isClosed.mp fun {u} {z} hu hz ↦ ?_
    choose x hx using hu
    have hcauch : CauchySeq x := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hz.cauchySeq) ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hmn : dist (diskHardyTwoToTauCeti (x m)) (diskHardyTwoToTauCeti (x n)) < ε := by
        simpa only [show diskHardyTwoToTauCeti (x m) = u m from hx m,
          show diskHardyTwoToTauCeti (x n) = u n from hx n] using hN m hm n hn
      rwa [diskHardyTwoToTauCeti.isometry.dist_eq] at hmn
    obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcauch
    have htw : Filter.Tendsto u Filter.atTop (nhds (diskHardyTwoToTauCeti w)) :=
      (diskHardyTwoToTauCeti.continuous.tendsto w |>.comp hw).congr (fun n ↦ hx n)
    exact ⟨w, (tendsto_nhds_unique hz htw).symm⟩
  have hsub : Set.range TauCeti.hardyBasis ⊆
      (diskHardyTwoToTauCeti.toLinearMap.range : Set TauCeti.HardySpace) := by
    rintro _ ⟨n, rfl⟩
    exact ⟨Complex.DiskHardySpace.monomial 2 n, diskHardyTwoToTauCeti_monomial n⟩
  have htop : diskHardyTwoToTauCeti.toLinearMap.range = ⊤ := by
    rw [eq_top_iff, ← TauCeti.hardyBasis.dense_span]
    exact Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr hsub) hclo
  intro y
  exact LinearMap.range_eq_top.mp htop y

/-- Canonical unitary isomorphism `Complex.DiskHardySpace 2 ≃ₗᵢ[ℂ] TauCeti.HardySpace` matching
Taylor coefficients with Fourier-Hardy coefficients. -/
def diskHardySpaceTwoEquiv : Complex.DiskHardySpace 2 ≃ₗᵢ[ℂ] TauCeti.HardySpace :=
  LinearIsometryEquiv.ofSurjective diskHardyTwoToTauCeti diskHardyTwoToTauCeti_surjective

@[simp]
theorem diskFunction_diskHardySpaceTwoEquiv (f : Complex.DiskHardySpace 2) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (diskHardySpaceTwoEquiv f).diskFunction z = f z := by
  have hfc : ∀ n : ℕ,
      fourierCoeff ((diskHardySpaceTwoEquiv f : TauCeti.HardySpace) :
        MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) n =
        Complex.DiskHardySpace.taylorCoeffCLM 2 n f := fun n ↦ by
    rw [← TauCeti.hardyBasis_repr]
    change (TauCeti.hardyBasis.repr (diskHardySpaceTwoEquiv f)) n = _
    rw [diskHardySpaceTwoEquiv, LinearIsometryEquiv.coe_ofSurjective]
    dsimp only [diskHardyTwoToTauCeti, LinearIsometry.coe_comp, Function.comp_apply,
      LinearIsometryEquiv.coe_toLinearIsometry]
    rw [TauCeti.hardyBasis.repr.apply_symm_apply]
    rfl
  rw [TauCeti.HardySpace.diskFunction_def]
  simp_rw [hfc]
  exact (Complex.DiskHardySpace.hasSum_taylorCoeffCLM_mul_pow f hz).tsum_eq

@[simp]
theorem diskHardySpaceTwoEquiv_symm_apply_of_mem (x : TauCeti.HardySpace) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (diskHardySpaceTwoEquiv.symm x) z = x.diskFunction z := by
  have h := diskFunction_diskHardySpaceTwoEquiv (diskHardySpaceTwoEquiv.symm x) hz
  rw [diskHardySpaceTwoEquiv.apply_symm_apply] at h
  exact h.symm

theorem diskHardySpaceTwoEquiv_lftDiskHardyCompOp (φ : LinearFractionalSelfMap)
    (f : Complex.DiskHardySpace 2) :
    diskHardySpaceTwoEquiv (lftDiskHardyCompOp 2 φ f) =
      lftCompOp φ (diskHardySpaceTwoEquiv f) := by
  rw [← sub_eq_zero, ← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]
  intro z hz
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [sub_eq_add_neg, TauCeti.HardySpace.diskFunction_add _ _ hz_norm,
    ← neg_one_smul ℂ (lftCompOp φ (diskHardySpaceTwoEquiv f)),
    TauCeti.HardySpace.diskFunction_smul, neg_one_mul,
    diskFunction_diskHardySpaceTwoEquiv _ hz, diskHardy_lftDiskHardyCompOp_apply 2 φ f hz,
    diskFunction_lftCompOp φ _ hz,
    diskFunction_diskHardySpaceTwoEquiv _ (φ.apply_mem_disk hz)]
  simp

/-! ### Riemann sphere Möbius extension, fixed points, and disk automorphisms -/

/-- The `GL (Fin 2) ℂ` matrix representing a `LinearFractionalSelfMap`. -/
@[expose] def LinearFractionalSelfMap.mobiusMatrix (φ : LinearFractionalSelfMap) :
    GL (Fin 2) ℂ where
  val := !![φ.a, φ.b; φ.c, φ.d]
  inv := (φ.a * φ.d - φ.b * φ.c)⁻¹ • !![φ.d, -φ.b; -φ.c, φ.a]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.smul_of, Matrix.smul_cons, smul_eq_mul, mul_neg, Matrix.smul_empty,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_fin_one, Matrix.cons_val_zero, Fin.sum_univ_two, Matrix.cons_val_one,
        Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
        not_false_eq_true]
    · calc _ = (φ.a * φ.d - φ.b * φ.c) * (φ.a * φ.d - φ.b * φ.c)⁻¹ := by ring
        _ = 1 := mul_inv_cancel₀ φ.det_ne_zero
    · ring
    · ring
    · calc _ = (φ.a * φ.d - φ.b * φ.c) * (φ.a * φ.d - φ.b * φ.c)⁻¹ := by ring
        _ = 1 := mul_inv_cancel₀ φ.det_ne_zero
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.smul_of, Matrix.smul_cons, smul_eq_mul, mul_neg, Matrix.smul_empty,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_fin_one, Matrix.cons_val_zero, Fin.sum_univ_two, Matrix.cons_val_one,
        neg_mul, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
        not_false_eq_true]
    · calc _ = (φ.a * φ.d - φ.b * φ.c) * (φ.a * φ.d - φ.b * φ.c)⁻¹ := by ring
        _ = 1 := mul_inv_cancel₀ φ.det_ne_zero
    · ring
    · ring
    · calc _ = (φ.a * φ.d - φ.b * φ.c) * (φ.a * φ.d - φ.b * φ.c)⁻¹ := by ring
        _ = 1 := mul_inv_cancel₀ φ.det_ne_zero

@[simp]
theorem LinearFractionalSelfMap.mobiusMatrix_00 (φ : LinearFractionalSelfMap) :
    φ.mobiusMatrix 0 0 = φ.a := rfl

@[simp]
theorem LinearFractionalSelfMap.mobiusMatrix_01 (φ : LinearFractionalSelfMap) :
    φ.mobiusMatrix 0 1 = φ.b := rfl

@[simp]
theorem LinearFractionalSelfMap.mobiusMatrix_10 (φ : LinearFractionalSelfMap) :
    φ.mobiusMatrix 1 0 = φ.c := rfl

@[simp]
theorem LinearFractionalSelfMap.mobiusMatrix_11 (φ : LinearFractionalSelfMap) :
    φ.mobiusMatrix 1 1 = φ.d := rfl

@[simp]
theorem LinearFractionalSelfMap.mobiusMatrix_idLFT : idLFT.mobiusMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [idLFT, LinearFractionalSelfMap.mobiusMatrix]

@[simp]
theorem LinearFractionalSelfMap.mobiusMatrix_comp (φ ψ : LinearFractionalSelfMap) :
    (φ.comp ψ).mobiusMatrix = φ.mobiusMatrix * ψ.mobiusMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearFractionalSelfMap.comp, LinearFractionalSelfMap.mobiusMatrix, Matrix.mul_apply,
      Fin.sum_univ_two]

/-- Extended Möbius bijection of a `LinearFractionalSelfMap` on the Riemann sphere `OnePoint ℂ`. -/
@[expose] def LinearFractionalSelfMap.toRiemannSphere (φ : LinearFractionalSelfMap) :
    OnePoint ℂ ≃ OnePoint ℂ :=
  MulAction.toPerm φ.mobiusMatrix

theorem LinearFractionalSelfMap.toRiemannSphere_def (φ : LinearFractionalSelfMap)
    (z : OnePoint ℂ) : φ.toRiemannSphere z = φ.mobiusMatrix • z := rfl

@[simp]
theorem LinearFractionalSelfMap.toRiemannSphere_idLFT :
    idLFT.toRiemannSphere = Equiv.refl (OnePoint ℂ) := by
  ext z
  simp [LinearFractionalSelfMap.toRiemannSphere]

theorem LinearFractionalSelfMap.toRiemannSphere_comp (φ ψ : LinearFractionalSelfMap)
    (z : OnePoint ℂ) :
    (φ.comp ψ).toRiemannSphere z = φ.toRiemannSphere (ψ.toRiemannSphere z) := by
  simp [LinearFractionalSelfMap.toRiemannSphere, mul_smul]

theorem LinearFractionalSelfMap.toRiemannSphere_coe_of_ne_zero (φ : LinearFractionalSelfMap)
    {z : ℂ} (hz : φ.c * z + φ.d ≠ 0) :
    φ.toRiemannSphere (z : OnePoint ℂ) = ((φ z : ℂ) : OnePoint ℂ) := by
  rw [LinearFractionalSelfMap.toRiemannSphere_def, OnePoint.smul_some_eq_ite]
  simp [hz, LinearFractionalSelfMap.apply_eq]

@[simp]
theorem LinearFractionalSelfMap.toRiemannSphere_coe_disk (φ : LinearFractionalSelfMap)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    φ.toRiemannSphere (z : OnePoint ℂ) = ((φ z : ℂ) : OnePoint ℂ) :=
  φ.toRiemannSphere_coe_of_ne_zero (φ.denom_ne_zero z hz)

theorem LinearFractionalSelfMap.toRiemannSphere_coe_eq_infty_iff (φ : LinearFractionalSelfMap)
    (z : ℂ) : φ.toRiemannSphere (z : OnePoint ℂ) = ∞ ↔ φ.c * z + φ.d = 0 := by
  rw [LinearFractionalSelfMap.toRiemannSphere_def, OnePoint.smul_some_eq_infty_iff]
  simp

theorem LinearFractionalSelfMap.toRiemannSphere_infty (φ : LinearFractionalSelfMap) :
    φ.toRiemannSphere ∞ = if φ.c = 0 then ∞ else ((φ.a / φ.c : ℂ) : OnePoint ℂ) := by
  rw [LinearFractionalSelfMap.toRiemannSphere_def, OnePoint.smul_infty_eq_ite]
  simp only [LinearFractionalSelfMap.mobiusMatrix_10, LinearFractionalSelfMap.mobiusMatrix_00]
  by_cases hc : φ.c = 0 <;> simp [hc]

theorem LinearFractionalSelfMap.toRiemannSphere_congr {φ ψ : LinearFractionalSelfMap}
    (h : Set.EqOn φ ψ (Metric.ball (0 : ℂ) 1)) :
    φ.toRiemannSphere = ψ.toRiemannSphere := by
  obtain ⟨μ, hμ, ha, hb, hc, hd⟩ := LinearFractionalSelfMap.exists_proportional_of_eqOn h
  have hmat : ψ.mobiusMatrix =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 μ hμ) * φ.mobiusMatrix := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearFractionalSelfMap.mobiusMatrix, Matrix.GeneralLinearGroup.scalar,
        ha, hb, hc, hd]
  ext z
  rw [LinearFractionalSelfMap.toRiemannSphere_def, LinearFractionalSelfMap.toRiemannSphere_def,
    hmat, mul_smul, TauCeti.scalar_smul_onePoint_eq_self]

/-- Fixed-point set of the extended Möbius map `φ.toRiemannSphere` on `OnePoint ℂ`. -/
def LinearFractionalSelfMap.fixedPoints (φ : LinearFractionalSelfMap) : Set (OnePoint ℂ) :=
  Function.fixedPoints φ.toRiemannSphere

theorem LinearFractionalSelfMap.mem_fixedPoints_iff (φ : LinearFractionalSelfMap)
    {p : OnePoint ℂ} : p ∈ φ.fixedPoints ↔ φ.toRiemannSphere p = p :=
  Iff.rfl

theorem LinearFractionalSelfMap.infty_mem_fixedPoints_iff (φ : LinearFractionalSelfMap) :
    ∞ ∈ φ.fixedPoints ↔ φ.c = 0 := by
  rw [LinearFractionalSelfMap.mem_fixedPoints_iff, φ.toRiemannSphere_infty]
  split_ifs with hc
  · simp [hc]
  · simp [hc, OnePoint.coe_ne_infty]

theorem LinearFractionalSelfMap.coe_mem_fixedPoints_iff (φ : LinearFractionalSelfMap) (z : ℂ) :
    (z : OnePoint ℂ) ∈ φ.fixedPoints ↔
      φ.c * z ^ 2 + (φ.d - φ.a) * z - φ.b = 0 := by
  rw [LinearFractionalSelfMap.mem_fixedPoints_iff, LinearFractionalSelfMap.toRiemannSphere_def,
    ← Matrix.GeneralLinearGroup.fixpointPolynomial_aeval_eq_zero_iff]
  simp only [Matrix.GeneralLinearGroup.fixpointPolynomial, map_sub, map_mul, map_add,
    Polynomial.aeval_X_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_self_apply, LinearFractionalSelfMap.mobiusMatrix_10,
    LinearFractionalSelfMap.mobiusMatrix_11, LinearFractionalSelfMap.mobiusMatrix_00,
    LinearFractionalSelfMap.mobiusMatrix_01]

theorem LinearFractionalSelfMap.coe_mem_fixedPoints_disk_iff (φ : LinearFractionalSelfMap)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (z : OnePoint ℂ) ∈ φ.fixedPoints ↔ φ z = z := by
  rw [LinearFractionalSelfMap.mem_fixedPoints_iff, φ.toRiemannSphere_coe_disk hz,
    OnePoint.coe_eq_coe]

/-- Predicate asserting that `φ` coincides with the identity map on `Metric.ball (0 : ℂ) 1`. -/
def LinearFractionalSelfMap.IsIdentityOnDisk (φ : LinearFractionalSelfMap) : Prop :=
  Set.EqOn φ id (Metric.ball (0 : ℂ) 1)

theorem LinearFractionalSelfMap.isIdentityOnDisk_iff (φ : LinearFractionalSelfMap) :
    φ.IsIdentityOnDisk ↔ Set.EqOn φ id (Metric.ball (0 : ℂ) 1) := Iff.rfl

theorem LinearFractionalSelfMap.isIdentityOnDisk_iff_coeffs (φ : LinearFractionalSelfMap) :
    φ.IsIdentityOnDisk ↔ φ.b = 0 ∧ φ.c = 0 ∧ φ.a = φ.d := by
  constructor
  · intro h
    have hid : Set.EqOn φ idLFT (Metric.ball (0 : ℂ) 1) := fun z hz ↦
      (h hz).trans (idLFT_apply z).symm
    obtain ⟨μ, hμ, ha, hb, hc, hd⟩ := LinearFractionalSelfMap.exists_proportional_of_eqOn hid
    simp only [idLFT] at ha hb hc hd
    refine ⟨?_, ?_, ?_⟩
    · exact (mul_eq_zero.mp hb.symm).resolve_left hμ
    · exact (mul_eq_zero.mp hc.symm).resolve_left hμ
    · exact mul_left_cancel₀ hμ (ha.symm.trans hd)
  · rintro ⟨hb, hc, had⟩ z _
    simp [LinearFractionalSelfMap.apply_eq, hb, hc, had, φ.d_ne_zero]

/-- Predicate asserting that `φ` is a holomorphic automorphism of `Metric.ball (0 : ℂ) 1` in
`LFT(𝔻)`. -/
def LinearFractionalSelfMap.IsDiskAutomorphism (φ : LinearFractionalSelfMap) : Prop :=
  ∃ ψ : LinearFractionalSelfMap,
    Set.EqOn (ψ ∘ φ) id (Metric.ball (0 : ℂ) 1) ∧
      Set.EqOn (φ ∘ ψ) id (Metric.ball (0 : ℂ) 1)

theorem LinearFractionalSelfMap.isDiskAutomorphism_iff_surjOn (φ : LinearFractionalSelfMap) :
    φ.IsDiskAutomorphism ↔
      Set.SurjOn φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
  constructor
  · rintro ⟨ψ, _, hφψ⟩ w hw
    exact ⟨ψ w, ψ.apply_mem_disk hw, hφψ hw⟩
  · intro hsurj
    let M : GL (Fin 2) ℂ := φ.mobiusMatrix⁻¹
    have hM_eq : ∀ w ∈ ball (0 : ℂ) 1,
        ∃ z ∈ ball (0 : ℂ) 1, M • (w : OnePoint ℂ) = (z : OnePoint ℂ) := by
      intro w hw
      obtain ⟨z, hz, hzw⟩ := hsurj hw
      refine ⟨z, hz, ?_⟩
      have h1 : φ.mobiusMatrix • (z : OnePoint ℂ) = (w : OnePoint ℂ) := by
        rw [← φ.toRiemannSphere_def, φ.toRiemannSphere_coe_disk hz, hzw]
      calc
        M • (w : OnePoint ℂ) = φ.mobiusMatrix⁻¹ • (φ.mobiusMatrix • (z : OnePoint ℂ)) := by
          rw [h1]
        _ = (z : OnePoint ℂ) := inv_smul_smul φ.mobiusMatrix (z : OnePoint ℂ)
    have hdenom : ∀ w ∈ ball (0 : ℂ) 1, M 1 0 * w + M 1 1 ≠ 0 := by
      intro w hw h0
      obtain ⟨z, _, hz⟩ := hM_eq w hw
      have hinf : M • (w : OnePoint ℂ) = ∞ := OnePoint.smul_some_eq_infty_iff.mpr h0
      rw [hz] at hinf
      exact OnePoint.coe_ne_infty z hinf
    let ψ : LinearFractionalSelfMap :=
      { a := M 0 0
        b := M 0 1
        c := M 1 0
        d := M 1 1
        det_ne_zero := by simpa [Matrix.det_fin_two] using M.det_ne_zero
        denom_ne_zero := hdenom
        mapsTo_disk := fun w hw ↦ by
          obtain ⟨z, hz, hzw⟩ := hM_eq w hw
          have hite : M • (w : OnePoint ℂ) =
              (((M 0 0 * w + M 0 1) / (M 1 0 * w + M 1 1) : ℂ) : OnePoint ℂ) := by
            rw [OnePoint.smul_some_eq_ite]
            simp [hdenom w hw]
          rw [hzw, OnePoint.coe_eq_coe] at hite
          simpa [← hite] using hz }
    refine ⟨ψ, fun z hz ↦ ?_, fun w hw ↦ ?_⟩
    · have hid : ψ.mobiusMatrix * φ.mobiusMatrix = 1 := by
        have hψM : ψ.mobiusMatrix = M := by
          ext i j
          fin_cases i <;> fin_cases j <;> rfl
        rw [hψM]
        exact inv_mul_cancel φ.mobiusMatrix
      have hsmul : (ψ.comp φ).toRiemannSphere (z : OnePoint ℂ) = (z : OnePoint ℂ) := by
        rw [LinearFractionalSelfMap.toRiemannSphere_def, LinearFractionalSelfMap.mobiusMatrix_comp,
          hid, one_smul]
      have hcoe : (ψ.comp φ).toRiemannSphere (z : OnePoint ℂ) =
          ((ψ (φ z) : ℂ) : OnePoint ℂ) := by
        rw [LinearFractionalSelfMap.toRiemannSphere_coe_disk _ hz,
          LinearFractionalSelfMap.comp_apply_of_mem _ _ hz]
      rw [hcoe, OnePoint.coe_eq_coe] at hsmul
      exact hsmul
    · have hid : φ.mobiusMatrix * ψ.mobiusMatrix = 1 := by
        have hψM : ψ.mobiusMatrix = M := by
          ext i j
          fin_cases i <;> fin_cases j <;> rfl
        rw [hψM]
        exact mul_inv_cancel φ.mobiusMatrix
      have hsmul : (φ.comp ψ).toRiemannSphere (w : OnePoint ℂ) = (w : OnePoint ℂ) := by
        rw [LinearFractionalSelfMap.toRiemannSphere_def, LinearFractionalSelfMap.mobiusMatrix_comp,
          hid, one_smul]
      have hcoe : (φ.comp ψ).toRiemannSphere (w : OnePoint ℂ) =
          ((φ (ψ w) : ℂ) : OnePoint ℂ) := by
        rw [LinearFractionalSelfMap.toRiemannSphere_coe_disk _ hw,
          LinearFractionalSelfMap.comp_apply_of_mem _ _ hw]
      rw [hcoe, OnePoint.coe_eq_coe] at hsmul
      exact hsmul

theorem LinearFractionalSelfMap.isDiskAutomorphism_iff_bijOn (φ : LinearFractionalSelfMap) :
    φ.IsDiskAutomorphism ↔
      Set.BijOn φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
  rw [φ.isDiskAutomorphism_iff_surjOn]
  refine ⟨fun hsurj ↦ ⟨φ.mapsTo_disk, fun x hx y hy hxy ↦ ?_, hsurj⟩, fun h ↦ h.surjOn⟩
  have h1 : φ.toRiemannSphere (x : OnePoint ℂ) = φ.toRiemannSphere (y : OnePoint ℂ) := by
    rw [φ.toRiemannSphere_coe_disk hx, φ.toRiemannSphere_coe_disk hy, hxy]
  exact OnePoint.coe_eq_coe.mp (φ.toRiemannSphere.injective h1)

theorem LinearFractionalSelfMap.isDiskAutomorphism_iff_standard (φ : LinearFractionalSelfMap) :
    φ.IsDiskAutomorphism ↔
      ∃ (u : Circle) (a : Complex.UnitDisc),
        Set.EqOn φ (fun z : ℂ ↦ (u : ℂ) * ((z - (a : ℂ)) / (1 - star (a : ℂ) * z)))
          (Metric.ball (0 : ℂ) 1) := by
  constructor
  · rintro ⟨ψ, hψφ, hφψ⟩
    obtain ⟨u, a, _, hform⟩ := TauCeti.exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv
      φ.differentiableOn_disk ψ.differentiableOn_disk φ.mapsTo_disk ψ.mapsTo_disk hψφ hφψ
    refine ⟨u, a, fun z hz ↦ ?_⟩
    have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    let uz : Complex.UnitDisc := Complex.UnitDisc.mk z hz'
    simpa [uz, TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply] using hform uz
  · rintro ⟨u, a, hform⟩
    rw [φ.isDiskAutomorphism_iff_surjOn]
    intro w hw
    have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    let uw : Complex.UnitDisc := Complex.UnitDisc.mk w hw'
    let uz : Complex.UnitDisc := (TauCeti.unitDiscStandardAutomorphismEquiv u a).symm uw
    have hz : (uz : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr uz.norm_lt_one
    refine ⟨uz, hz, ?_⟩
    rw [hform hz]
    have hback := congrArg (fun x : Complex.UnitDisc ↦ (x : ℂ))
      ((TauCeti.unitDiscStandardAutomorphismEquiv u a).apply_symm_apply uw)
    simpa [uz, uw, TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply] using hback

theorem LinearFractionalSelfMap.isDiskAutomorphism_idLFT : idLFT.IsDiskAutomorphism :=
  ⟨idLFT,
    fun z _ ↦ by rw [Function.comp_apply, idLFT_apply, idLFT_apply, id_eq],
    fun z _ ↦ by rw [Function.comp_apply, idLFT_apply, idLFT_apply, id_eq]⟩

theorem LinearFractionalSelfMap.isDiskAutomorphism_comp {φ ψ : LinearFractionalSelfMap}
    (hφ : φ.IsDiskAutomorphism) (hψ : ψ.IsDiskAutomorphism) :
    (φ.comp ψ).IsDiskAutomorphism := by
  obtain ⟨φ', h1, h2⟩ := hφ
  obtain ⟨ψ', h3, h4⟩ := hψ
  refine ⟨ψ'.comp φ', fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · simp only [Function.comp_apply, id_eq]
    rw [ψ'.comp_apply_of_mem φ' ((φ.comp ψ).apply_mem_disk hz),
      φ.comp_apply_of_mem ψ hz]
    rw [show φ' (φ (ψ z)) = (φ' ∘ φ) (ψ z) from rfl, h1 (ψ.apply_mem_disk hz)]
    exact h3 hz
  · simp only [Function.comp_apply, id_eq]
    rw [φ.comp_apply_of_mem ψ ((ψ'.comp φ').apply_mem_disk hz),
      ψ'.comp_apply_of_mem φ' hz,
      show ψ (ψ' (φ' z)) = (ψ ∘ ψ') (φ' z) from rfl, h4 (φ'.apply_mem_disk hz)]
    exact h2 hz

end Papers.arxiv_2603_10575
