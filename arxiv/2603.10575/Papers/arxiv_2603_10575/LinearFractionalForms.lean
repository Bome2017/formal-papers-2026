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

public import Papers.arxiv_2603_10575.LinearFractional
public import Papers.arxiv_2603_10575.ShadowingDefs

import Mathlib.Analysis.Complex.Schwarz

/-!
# Canonical Linear Fractional Forms and Conjugation Similarity

This module constructs inverses of disk automorphisms in `LinearFractionalSelfMap`, the induced
continuous linear equivalences and conjugation similarities on `TauCeti.HardySpace` and
`Complex.DiskHardySpace p`, standard disk automorphisms (`rotLFT`, `diskAutLFT`), and the
canonical forms from Table 1 of the source paper under standard Lean axioms.

## Main declarations

- `LinearFractionalSelfMap.invOfAut` (with `toRiemannSphere_invOfAut`, `invOfAut_comp_apply`,
  `comp_invOfAut_apply`, `isDiskAutomorphism_invOfAut`): inverse of a disk automorphism.
- `lftCompOpEquiv`, `lftDiskHardyCompOpEquiv`: continuous linear equivalences induced by a disk
  automorphism on `TauCeti.HardySpace` and `Complex.DiskHardySpace p`, plus `areSimilar_*_conj`.
- `rotLFT`, `diskAutLFT`: disk rotations and standard Blaschke-Möbius disk automorphisms.
- `parabolicForm`, `hyperbolicTypeIForm`, `hyperbolicAutForm`, `hyperbolicTypeIIForm`,
  `ellipticForm`, `loxodromicForm`: canonical forms for PA/PNA, HNA I, HA, HNA II, EA, and LOX.

## Source correspondence

In `arXiv:2603.10575v2` (`Arquivo_corrigido.tex`):
- Table 1 (`Arquivo_corrigido.tex:59-96`) and Subsection 2.2 (`Arquivo_corrigido.tex:204-214`):
  canonical forms for linear fractional self-maps of $\mathbb{D}$ and similarity reductions (with
  explicit non-degeneracy hypotheses $a \neq 0$ and $|a| < 1$ in `loxodromicForm` matching the
  prose definition at `Arquivo_corrigido.tex:201-202` and author note at `L99`).
- Subsection 3.2 (`Arquivo_corrigido.tex:262-269`): explicit formula for the
  $n$-th iterate of the parabolic canonical form.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_10575

open Complex Metric Set
open scoped ComplexConjugate OnePoint

/-! ### Disk automorphism inverses and conjugation similarity -/

private lemma add_one_ne_zero_of_norm_lt {w : ℂ} (hw : ‖w‖ < 1) : w + 1 ≠ 0 := fun h0 ↦ by
  rw [eq_neg_of_add_eq_zero_left h0, norm_neg, norm_one] at hw; exact lt_irrefl (1 : ℝ) hw

private lemma mem_ball_div_of_norm_lt {u v : ℂ} (h : ‖u‖ < ‖v‖) :
    u / v ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_div]; exact (div_lt_one ((norm_nonneg _).trans_lt h)).mpr h

private lemma mem_ball_div_of_normSq_lt {u v : ℂ}
    (h : Complex.normSq u < Complex.normSq v) : u / v ∈ Metric.ball (0 : ℂ) 1 := by
  refine mem_ball_div_of_norm_lt ?_
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]; exact h

private lemma mem_ball_affine_of_norm_add_le {a b z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (ha : a ≠ 0) (hab : ‖a‖ + ‖b‖ ≤ 1) : (a * z + b) / (0 * z + 1) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at hz ⊢
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  calc ‖(a * z + b) / (0 * z + 1)‖ = ‖a * z + b‖ := by simp
    _ ≤ ‖a‖ * ‖z‖ + ‖b‖ := (norm_add_le _ _).trans_eq (by rw [norm_mul])
    _ < ‖a‖ * 1 + ‖b‖ := by gcongr
    _ ≤ 1 := by simpa using hab

private lemma inv_mobiusMatrix_eq_coe {φ : LinearFractionalSelfMap}
    (hφ : φ.IsDiskAutomorphism) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ∃ z ∈ Metric.ball (0 : ℂ) 1, φ.mobiusMatrix⁻¹ • (w : OnePoint ℂ) = (z : OnePoint ℂ) := by
  obtain ⟨z, hz, hzw⟩ := (φ.isDiskAutomorphism_iff_surjOn.mp hφ) hw
  have h1 : φ.mobiusMatrix • (z : OnePoint ℂ) = (w : OnePoint ℂ) := by
    rw [← φ.toRiemannSphere_def, φ.toRiemannSphere_coe_disk hz, hzw]
  exact ⟨z, hz, by rw [← h1, inv_smul_smul]⟩

private lemma inv_mobiusMatrix_denom_ne_zero {φ : LinearFractionalSelfMap}
    (hφ : φ.IsDiskAutomorphism) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    φ.mobiusMatrix⁻¹ 1 0 * w + φ.mobiusMatrix⁻¹ 1 1 ≠ 0 := fun h0 ↦ by
  obtain ⟨z, _, hz⟩ := inv_mobiusMatrix_eq_coe hφ hw
  exact OnePoint.coe_ne_infty z (hz.symm.trans (OnePoint.smul_some_eq_infty_iff.mpr h0))

/-- The inverse linear fractional self-map of a disk automorphism, constructed from the inverse
Möbius matrix `φ.mobiusMatrix⁻¹`. -/
def LinearFractionalSelfMap.invOfAut (φ : LinearFractionalSelfMap)
    (hφ : φ.IsDiskAutomorphism) : LinearFractionalSelfMap where
  a := φ.mobiusMatrix⁻¹ 0 0
  b := φ.mobiusMatrix⁻¹ 0 1
  c := φ.mobiusMatrix⁻¹ 1 0
  d := φ.mobiusMatrix⁻¹ 1 1
  det_ne_zero := by
    have hdet := φ.mobiusMatrix⁻¹.det_ne_zero
    rwa [Matrix.det_fin_two] at hdet
  denom_ne_zero _ hw := inv_mobiusMatrix_denom_ne_zero hφ hw
  mapsTo_disk w hw := by
    obtain ⟨z, hz, hzw⟩ := inv_mobiusMatrix_eq_coe hφ hw
    have hdenom := inv_mobiusMatrix_denom_ne_zero hφ hw
    have hite : φ.mobiusMatrix⁻¹ • (w : OnePoint ℂ) =
        (((φ.mobiusMatrix⁻¹ 0 0 * w + φ.mobiusMatrix⁻¹ 0 1) /
          (φ.mobiusMatrix⁻¹ 1 0 * w + φ.mobiusMatrix⁻¹ 1 1) : ℂ) : OnePoint ℂ) := by
      rw [OnePoint.smul_some_eq_ite, ite_eq_right hdenom]
    rw [hzw, OnePoint.coe_eq_coe] at hite
    dsimp only; exact hite ▸ hz

/-- The Möbius matrix of `φ.invOfAut hφ` equals `φ.mobiusMatrix⁻¹`. -/
@[simp] theorem LinearFractionalSelfMap.invOfAut_mobiusMatrix (φ : LinearFractionalSelfMap)
    (hφ : φ.IsDiskAutomorphism) : (φ.invOfAut hφ).mobiusMatrix = φ.mobiusMatrix⁻¹ := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- On `OnePoint ℂ`, `(φ.invOfAut hφ).toRiemannSphere` is the inverse of `φ.toRiemannSphere`. -/
@[simp] theorem LinearFractionalSelfMap.toRiemannSphere_invOfAut (φ : LinearFractionalSelfMap)
    (hφ : φ.IsDiskAutomorphism) : (φ.invOfAut hφ).toRiemannSphere = φ.toRiemannSphere.symm := by
  ext z; change (φ.invOfAut hφ).mobiusMatrix • z = φ.mobiusMatrix⁻¹ • z
  rw [LinearFractionalSelfMap.invOfAut_mobiusMatrix]

/-- `φ.invOfAut hφ` is a left inverse to `φ` on `Metric.ball (0 : ℂ) 1`. -/
theorem LinearFractionalSelfMap.invOfAut_comp_apply (φ : LinearFractionalSelfMap)
    (hφ : φ.IsDiskAutomorphism) : Set.EqOn (φ.invOfAut hφ ∘ φ) id (Metric.ball (0 : ℂ) 1) := by
  intro z hz; refine OnePoint.coe_eq_coe.mp ?_; dsimp only [Function.comp_apply, id_eq]
  rw [← (φ.invOfAut hφ).toRiemannSphere_coe_disk (φ.apply_mem_disk hz),
    ← φ.toRiemannSphere_coe_disk hz, LinearFractionalSelfMap.toRiemannSphere_invOfAut]
  exact φ.toRiemannSphere.symm_apply_apply (z : OnePoint ℂ)

/-- `φ.invOfAut hφ` is a right inverse to `φ` on `Metric.ball (0 : ℂ) 1`. -/
theorem LinearFractionalSelfMap.comp_invOfAut_apply (φ : LinearFractionalSelfMap)
    (hφ : φ.IsDiskAutomorphism) : Set.EqOn (φ ∘ φ.invOfAut hφ) id (Metric.ball (0 : ℂ) 1) := by
  intro w hw; refine OnePoint.coe_eq_coe.mp ?_; dsimp only [Function.comp_apply, id_eq]
  rw [← φ.toRiemannSphere_coe_disk ((φ.invOfAut hφ).apply_mem_disk hw),
    ← (φ.invOfAut hφ).toRiemannSphere_coe_disk hw,
    LinearFractionalSelfMap.toRiemannSphere_invOfAut]
  exact φ.toRiemannSphere.apply_symm_apply (w : OnePoint ℂ)

/-- The inverse of a disk automorphism is again a disk automorphism. -/
theorem LinearFractionalSelfMap.isDiskAutomorphism_invOfAut (φ : LinearFractionalSelfMap)
    (hφ : φ.IsDiskAutomorphism) : (φ.invOfAut hφ).IsDiskAutomorphism :=
  (φ.invOfAut hφ).isDiskAutomorphism_iff_surjOn.mpr fun z hz ↦
    ⟨φ z, φ.apply_mem_disk hz, φ.invOfAut_comp_apply hφ hz⟩

private lemma lftCompOp_comp_eq_id {α β : LinearFractionalSelfMap}
    (h : Set.EqOn (α ∘ β) id (Metric.ball (0 : ℂ) 1)) :
    (lftCompOp β).comp (lftCompOp α) = ContinuousLinearMap.id ℂ TauCeti.HardySpace := by
  rw [← lftCompOp_comp, ← lftCompOp_idLFT]
  refine lftCompOp_congr fun z hz ↦ ?_
  rw [LinearFractionalSelfMap.comp_apply_of_mem _ _ hz, idLFT_apply]; exact h hz

/-- Continuous linear equivalence on `TauCeti.HardySpace` induced by a disk automorphism `φ`. -/
def lftCompOpEquiv (φ : LinearFractionalSelfMap) (hφ : φ.IsDiskAutomorphism) :
    TauCeti.HardySpace ≃L[ℂ] TauCeti.HardySpace where
  toLinearEquiv :=
    { toFun := lftCompOp φ
      map_add' := (lftCompOp φ).map_add
      map_smul' := (lftCompOp φ).map_smul
      invFun := lftCompOp (φ.invOfAut hφ)
      left_inv := fun f ↦ DFunLike.congr_fun (lftCompOp_comp_eq_id (φ.comp_invOfAut_apply hφ)) f
      right_inv :=
        fun f ↦ DFunLike.congr_fun (lftCompOp_comp_eq_id (φ.invOfAut_comp_apply hφ)) f }
  continuous_toFun := (lftCompOp φ).continuous
  continuous_invFun := (lftCompOp (φ.invOfAut hφ)).continuous

@[simp] theorem toContinuousLinearMap_lftCompOpEquiv (φ : LinearFractionalSelfMap)
    (hφ : φ.IsDiskAutomorphism) :
    (lftCompOpEquiv φ hφ).toContinuousLinearMap = lftCompOp φ := by ext _; rfl

@[simp] theorem symm_toContinuousLinearMap_lftCompOpEquiv (φ : LinearFractionalSelfMap)
    (hφ : φ.IsDiskAutomorphism) :
    (lftCompOpEquiv φ hφ).symm.toContinuousLinearMap = lftCompOp (φ.invOfAut hφ) := by ext _; rfl

@[simp] theorem lftCompOpEquiv_apply (φ : LinearFractionalSelfMap) (hφ : φ.IsDiskAutomorphism)
    (f : TauCeti.HardySpace) : lftCompOpEquiv φ hφ f = lftCompOp φ f := by rfl

@[simp] theorem lftCompOpEquiv_symm_apply (φ : LinearFractionalSelfMap)
    (hφ : φ.IsDiskAutomorphism) (f : TauCeti.HardySpace) :
    (lftCompOpEquiv φ hφ).symm f = lftCompOp (φ.invOfAut hφ) f := by rfl

private lemma lftDiskHardyCompOp_comp_eq_id (p : ℝ) [Fact (1 ≤ p)]
    {α β : LinearFractionalSelfMap} (h : Set.EqOn (α ∘ β) id (Metric.ball (0 : ℂ) 1)) :
    (lftDiskHardyCompOp p β).comp (lftDiskHardyCompOp p α) =
      ContinuousLinearMap.id ℂ (Complex.DiskHardySpace p) := by
  rw [← lftDiskHardyCompOp_comp, ← lftDiskHardyCompOp_idLFT]
  refine lftDiskHardyCompOp_congr p fun z hz ↦ ?_
  rw [LinearFractionalSelfMap.comp_apply_of_mem _ _ hz, idLFT_apply]; exact h hz

/-- Continuous linear equivalence on `Complex.DiskHardySpace p` induced by a disk automorphism
`φ`. -/
def lftDiskHardyCompOpEquiv (p : ℝ) [Fact (1 ≤ p)] (φ : LinearFractionalSelfMap)
    (hφ : φ.IsDiskAutomorphism) :
    Complex.DiskHardySpace p ≃L[ℂ] Complex.DiskHardySpace p where
  toLinearEquiv :=
    { toFun := lftDiskHardyCompOp p φ
      map_add' := (lftDiskHardyCompOp p φ).map_add
      map_smul' := (lftDiskHardyCompOp p φ).map_smul
      invFun := lftDiskHardyCompOp p (φ.invOfAut hφ)
      left_inv := fun f ↦
        DFunLike.congr_fun (lftDiskHardyCompOp_comp_eq_id p (φ.comp_invOfAut_apply hφ)) f
      right_inv := fun f ↦
        DFunLike.congr_fun (lftDiskHardyCompOp_comp_eq_id p (φ.invOfAut_comp_apply hφ)) f }
  continuous_toFun := (lftDiskHardyCompOp p φ).continuous
  continuous_invFun := (lftDiskHardyCompOp p (φ.invOfAut hφ)).continuous

@[simp] theorem toContinuousLinearMap_lftDiskHardyCompOpEquiv (p : ℝ) [Fact (1 ≤ p)]
    (φ : LinearFractionalSelfMap) (hφ : φ.IsDiskAutomorphism) :
    (lftDiskHardyCompOpEquiv p φ hφ).toContinuousLinearMap = lftDiskHardyCompOp p φ := by
  ext _; rfl

@[simp] theorem symm_toContinuousLinearMap_lftDiskHardyCompOpEquiv (p : ℝ) [Fact (1 ≤ p)]
    (φ : LinearFractionalSelfMap) (hφ : φ.IsDiskAutomorphism) :
    (lftDiskHardyCompOpEquiv p φ hφ).symm.toContinuousLinearMap =
      lftDiskHardyCompOp p (φ.invOfAut hφ) := by ext _; rfl

@[simp] theorem lftDiskHardyCompOpEquiv_apply (p : ℝ) [Fact (1 ≤ p)] (φ : LinearFractionalSelfMap)
    (hφ : φ.IsDiskAutomorphism) (f : Complex.DiskHardySpace p) :
    lftDiskHardyCompOpEquiv p φ hφ f = lftDiskHardyCompOp p φ f := by rfl

@[simp] theorem lftDiskHardyCompOpEquiv_symm_apply (p : ℝ) [Fact (1 ≤ p)]
    (φ : LinearFractionalSelfMap) (hφ : φ.IsDiskAutomorphism) (f : Complex.DiskHardySpace p) :
    (lftDiskHardyCompOpEquiv p φ hφ).symm f = lftDiskHardyCompOp p (φ.invOfAut hφ) f := by rfl

/-- Similarity of `C_φ` and `C_{σ⁻¹ ∘ φ ∘ σ}` on `TauCeti.HardySpace`. -/
theorem areSimilar_lftCompOp_conj (φ σ : LinearFractionalSelfMap) (hσ : σ.IsDiskAutomorphism) :
    AreSimilar (lftCompOp φ) (lftCompOp ((σ.invOfAut hσ).comp (φ.comp σ))) := by
  refine ⟨lftCompOpEquiv σ hσ, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hid (g : TauCeti.HardySpace) : lftCompOp (σ.invOfAut hσ) (lftCompOp σ g) = g := by
    simpa using DFunLike.congr_fun (lftCompOp_comp_eq_id (σ.comp_invOfAut_apply hσ)) g
  simp [lftCompOp_comp, hid]

/-- Similarity of `C_φ` and `C_{σ ∘ φ ∘ σ⁻¹}` on `TauCeti.HardySpace`. -/
theorem areSimilar_lftCompOp_conj' (φ σ : LinearFractionalSelfMap) (hσ : σ.IsDiskAutomorphism) :
    AreSimilar (lftCompOp φ) (lftCompOp (σ.comp (φ.comp (σ.invOfAut hσ)))) := by
  refine ⟨(lftCompOpEquiv σ hσ).symm, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hid (g : TauCeti.HardySpace) : lftCompOp σ (lftCompOp (σ.invOfAut hσ) g) = g := by
    simpa using DFunLike.congr_fun (lftCompOp_comp_eq_id (σ.invOfAut_comp_apply hσ)) g
  simp [lftCompOp_comp, hid]

/-- Similarity of `C_φ` and `C_{σ⁻¹ ∘ φ ∘ σ}` on `Complex.DiskHardySpace p`. -/
theorem areSimilar_lftDiskHardyCompOp_conj (p : ℝ) [Fact (1 ≤ p)]
    (φ σ : LinearFractionalSelfMap) (hσ : σ.IsDiskAutomorphism) :
    AreSimilar (lftDiskHardyCompOp p φ)
      (lftDiskHardyCompOp p ((σ.invOfAut hσ).comp (φ.comp σ))) := by
  refine ⟨lftDiskHardyCompOpEquiv p σ hσ, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hid (g : Complex.DiskHardySpace p) :
      lftDiskHardyCompOp p (σ.invOfAut hσ) (lftDiskHardyCompOp p σ g) = g := by
    simpa using DFunLike.congr_fun (lftDiskHardyCompOp_comp_eq_id p (σ.comp_invOfAut_apply hσ)) g
  simp [lftDiskHardyCompOp_comp, hid]

/-- Similarity of `C_φ` and `C_{σ ∘ φ ∘ σ⁻¹}` on `Complex.DiskHardySpace p`. -/
theorem areSimilar_lftDiskHardyCompOp_conj' (p : ℝ) [Fact (1 ≤ p)]
    (φ σ : LinearFractionalSelfMap) (hσ : σ.IsDiskAutomorphism) :
    AreSimilar (lftDiskHardyCompOp p φ)
      (lftDiskHardyCompOp p (σ.comp (φ.comp (σ.invOfAut hσ)))) := by
  refine ⟨(lftDiskHardyCompOpEquiv p σ hσ).symm, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hid (g : Complex.DiskHardySpace p) :
      lftDiskHardyCompOp p σ (lftDiskHardyCompOp p (σ.invOfAut hσ) g) = g := by
    simpa using DFunLike.congr_fun (lftDiskHardyCompOp_comp_eq_id p (σ.invOfAut_comp_apply hσ)) g
  simp [lftDiskHardyCompOp_comp, hid]

/-! ### Rotations and standard Blaschke-Möbius disk automorphisms -/

/-- Disk rotation `z ↦ ζ * z` for a unimodular complex number `‖ζ‖ = 1`. -/
def rotLFT (ζ : ℂ) (hζ : ‖ζ‖ = 1) : LinearFractionalSelfMap where
  a := ζ
  b := 0
  c := 0
  d := 1
  det_ne_zero := by simpa using norm_pos_iff.mp (hζ ▸ zero_lt_one)
  denom_ne_zero _ _ := by norm_num
  mapsTo_disk z hz := by rw [mem_ball_zero_iff] at hz ⊢; simpa [norm_mul, hζ] using hz

@[simp] theorem rotLFT_apply (ζ : ℂ) (hζ : ‖ζ‖ = 1) (z : ℂ) : rotLFT ζ hζ z = ζ * z := by
  simp [rotLFT, LinearFractionalSelfMap.apply_eq]

/-- Every disk rotation is a disk automorphism. -/
theorem rotLFT_isDiskAutomorphism (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    (rotLFT ζ hζ).IsDiskAutomorphism := by
  have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (hζ ▸ zero_lt_one)
  refine (rotLFT ζ hζ).isDiskAutomorphism_iff_surjOn.mpr fun w hw ↦ ⟨ζ⁻¹ * w, ?_, ?_⟩
  · rw [mem_ball_zero_iff] at hw ⊢; simpa [norm_mul, hζ] using hw
  · rw [rotLFT_apply, ← mul_assoc, mul_inv_cancel₀ hζ0, one_mul]

@[simp] theorem rotLFT_toRiemannSphere_coe (ζ : ℂ) (hζ : ‖ζ‖ = 1) (z : ℂ) :
    (rotLFT ζ hζ).toRiemannSphere (z : OnePoint ℂ) = ((ζ * z : ℂ) : OnePoint ℂ) := by
  rw [(rotLFT ζ hζ).toRiemannSphere_coe_of_ne_zero (by simp [rotLFT]), rotLFT_apply]

@[simp] theorem rotLFT_toRiemannSphere_infty (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    (rotLFT ζ hζ).toRiemannSphere ∞ = ∞ := by
  rw [(rotLFT ζ hζ).toRiemannSphere_infty]; simp [rotLFT]

/-- Any non-trivial disk rotation `ζ ≠ 1` has fixed-point set `{0, ∞}` on `OnePoint ℂ`. -/
theorem rotLFT_fixedPoints (ζ : ℂ) (hζ : ‖ζ‖ = 1) (hζ1 : ζ ≠ 1) :
    (rotLFT ζ hζ).fixedPoints = {((0 : ℂ) : OnePoint ℂ), ∞} := by
  ext p; refine OnePoint.rec ?_ (fun z ↦ ?_) p
  · simp [LinearFractionalSelfMap.infty_mem_fixedPoints_iff, rotLFT]
  · rw [LinearFractionalSelfMap.coe_mem_fixedPoints_iff]
    simp [rotLFT, mul_eq_zero, sub_ne_zero.mpr hζ1.symm]

/-- Standard Blaschke-Möbius disk automorphism `z ↦ u * (z - a) / (1 - star a * z)`. -/
def diskAutLFT (u : Circle) (a : Complex.UnitDisc) : LinearFractionalSelfMap where
  a := (u : ℂ)
  b := -(u : ℂ) * (a : ℂ)
  c := -star (a : ℂ)
  d := 1
  det_ne_zero := by
    have ha : Complex.normSq (a : ℂ) < 1 := by
      rw [← Complex.sq_norm]; nlinarith [norm_nonneg (a : ℂ), a.norm_lt_one]
    have hmul : (u : ℂ) * 1 - (-(u : ℂ) * (a : ℂ)) * (-star (a : ℂ)) =
        (u : ℂ) * (1 - ((Complex.normSq (a : ℂ) : ℝ) : ℂ)) := by
      apply Complex.ext <;> simp [Complex.normSq_apply] <;> ring
    rw [hmul]; exact mul_ne_zero u.coe_ne_zero (by exact_mod_cast (sub_pos.mpr ha).ne')
  denom_ne_zero z hz := add_one_ne_zero_of_norm_lt (by
    rw [mem_ball_zero_iff] at hz; rw [norm_mul, norm_neg, norm_star]
    nlinarith [norm_nonneg (a : ℂ), norm_nonneg z, a.norm_lt_one])
  mapsTo_disk z hz := by
    rw [mem_ball_zero_iff] at hz
    have hu : Complex.normSq (u : ℂ) = 1 := by rw [← Complex.sq_norm, Circle.norm_coe, one_pow]
    have hdiff : Complex.normSq ((-star (a : ℂ)) * z + 1) -
        Complex.normSq ((u : ℂ) * z + (-(u : ℂ) * (a : ℂ))) =
        (1 - Complex.normSq (a : ℂ)) * (1 - Complex.normSq z) := by
      rw [show (u : ℂ) * z + (-(u : ℂ) * (a : ℂ)) = (u : ℂ) * (z - (a : ℂ)) by ring,
        Complex.normSq_mul, hu, one_mul]
      simp [Complex.normSq_apply]; ring
    have ha : Complex.normSq (a : ℂ) < 1 := by
      rw [← Complex.sq_norm]; nlinarith [norm_nonneg (a : ℂ), a.norm_lt_one]
    have hz' : Complex.normSq z < 1 := by rw [← Complex.sq_norm]; nlinarith [norm_nonneg z]
    exact mem_ball_div_of_normSq_lt (by linarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hz')])

@[simp] theorem diskAutLFT_apply (u : Circle) (a : Complex.UnitDisc) (z : ℂ) :
    diskAutLFT u a z = (u : ℂ) * (z - (a : ℂ)) / (1 - star (a : ℂ) * z) := by
  simp only [diskAutLFT, LinearFractionalSelfMap.apply_eq]; ring

theorem diskAutLFT_apply_mem_disk (u : Circle) (a : Complex.UnitDisc) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : diskAutLFT u a z ∈ Metric.ball (0 : ℂ) 1 :=
  (diskAutLFT u a).apply_mem_disk hz

/-- Every `diskAutLFT u a` is a disk automorphism. -/
theorem diskAutLFT_isDiskAutomorphism (u : Circle) (a : Complex.UnitDisc) :
    (diskAutLFT u a).IsDiskAutomorphism :=
  (diskAutLFT u a).isDiskAutomorphism_iff_standard.mpr
    ⟨u, a, fun z _ ↦ by rw [diskAutLFT_apply, mul_div_assoc]⟩

theorem diskAutLFT_toRiemannSphere_of_ne (u : Circle) (a : Complex.UnitDisc) {z : ℂ}
    (hz : 1 - star (a : ℂ) * z ≠ 0) :
    (diskAutLFT u a).toRiemannSphere (z : OnePoint ℂ) =
      (((u : ℂ) * (z - (a : ℂ)) / (1 - star (a : ℂ) * z) : ℂ) : OnePoint ℂ) := by
  have hz' : (diskAutLFT u a).c * z + (diskAutLFT u a).d ≠ 0 := by
    simpa [diskAutLFT, sub_eq_neg_add] using hz
  rw [(diskAutLFT u a).toRiemannSphere_coe_of_ne_zero hz', diskAutLFT_apply]

theorem diskAutLFT_toRiemannSphere_coe_eq_infty_iff (u : Circle) (a : Complex.UnitDisc) (z : ℂ) :
    (diskAutLFT u a).toRiemannSphere (z : OnePoint ℂ) = ∞ ↔ 1 - star (a : ℂ) * z = 0 := by
  rw [(diskAutLFT u a).toRiemannSphere_coe_eq_infty_iff]
  simp [diskAutLFT, sub_eq_neg_add]

/-! ### Canonical linear fractional forms -/

private lemma parabolicForm_normSq_diff {a z : ℂ} (ha_re : 0 ≤ a.re)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < Complex.normSq (-a * z + (2 + a)) - Complex.normSq ((2 - a) * z + a) := by
  have hdiff : Complex.normSq (-a * z + (2 + a)) - Complex.normSq ((2 - a) * z + a) =
      4 * (1 - Complex.normSq z) + 4 * Complex.normSq (1 - z) * a.re := by
    simp [Complex.normSq_apply]; ring
  rw [mem_ball_zero_iff] at hz
  have hz' : Complex.normSq z < 1 := by rw [← Complex.sq_norm]; nlinarith [norm_nonneg z]
  rw [hdiff]; linarith [mul_nonneg (Complex.normSq_nonneg (1 - z)) ha_re]

/-- Canonical parabolic self-map `φ(z) = ((2 - a) * z + a) / (-a * z + (2 + a))` with
`0 ≤ a.re` and `a ≠ 0` (covering both parabolic automorphisms and non-automorphisms). -/
def parabolicForm (a : ℂ) (ha_re : 0 ≤ a.re) (_ha_ne : a ≠ 0) : LinearFractionalSelfMap where
  a := 2 - a
  b := a
  c := -a
  d := 2 + a
  det_ne_zero := by rw [show (2 - a) * (2 + a) - a * (-a) = (4 : ℂ) from by ring]; norm_num
  denom_ne_zero z hz := Complex.normSq_pos.mp
    (by linarith [parabolicForm_normSq_diff ha_re hz, Complex.normSq_nonneg ((2 - a) * z + a)])
  mapsTo_disk z hz := mem_ball_div_of_normSq_lt (sub_pos.mp (parabolicForm_normSq_diff ha_re hz))

@[simp] theorem parabolicForm_apply (a : ℂ) (ha_re : 0 ≤ a.re) (ha_ne : a ≠ 0) (z : ℂ) :
    parabolicForm a ha_re ha_ne z = ((2 - a) * z + a) / (-a * z + (2 + a)) := by
  simp [parabolicForm, LinearFractionalSelfMap.apply_eq]

/-- The parabolic canonical form has unique fixed point `1` on `OnePoint ℂ`. -/
theorem parabolicForm_fixedPoints (a : ℂ) (ha_re : 0 ≤ a.re) (ha_ne : a ≠ 0) :
    (parabolicForm a ha_re ha_ne).fixedPoints = {((1 : ℂ) : OnePoint ℂ)} := by
  ext p; refine OnePoint.rec ?_ (fun z ↦ ?_) p
  · simp [LinearFractionalSelfMap.infty_mem_fixedPoints_iff, parabolicForm, ha_ne]
  · rw [LinearFractionalSelfMap.coe_mem_fixedPoints_iff]; dsimp only [parabolicForm]
    rw [show (-a) * z ^ 2 + ((2 + a) - (2 - a)) * z - a = -a * (z - 1) ^ 2 by ring]
    simp [mul_eq_zero, ha_ne, sub_eq_zero]

private lemma parabolicForm_iterateLFT_coeffs (a : ℂ) (ha_re : 0 ≤ a.re) (ha_ne : a ≠ 0)
    (n : ℕ) :
    2 * ((parabolicForm a ha_re ha_ne).iterateLFT n).a = (2 : ℂ) ^ n * (2 - (n : ℂ) * a) ∧
      2 * ((parabolicForm a ha_re ha_ne).iterateLFT n).b = (2 : ℂ) ^ n * ((n : ℂ) * a) ∧
      2 * ((parabolicForm a ha_re ha_ne).iterateLFT n).c = (2 : ℂ) ^ n * (-(n : ℂ) * a) ∧
      2 * ((parabolicForm a ha_re ha_ne).iterateLFT n).d = (2 : ℂ) ^ n * (2 + (n : ℂ) * a) := by
  have hca (ψ : LinearFractionalSelfMap) :
      ((parabolicForm a ha_re ha_ne).comp ψ).a = (2 - a) * ψ.a + a * ψ.c := rfl
  have hcb (ψ : LinearFractionalSelfMap) :
      ((parabolicForm a ha_re ha_ne).comp ψ).b = (2 - a) * ψ.b + a * ψ.d := rfl
  have hcc (ψ : LinearFractionalSelfMap) :
      ((parabolicForm a ha_re ha_ne).comp ψ).c = -a * ψ.a + (2 + a) * ψ.c := rfl
  have hcd (ψ : LinearFractionalSelfMap) :
      ((parabolicForm a ha_re ha_ne).comp ψ).d = -a * ψ.b + (2 + a) * ψ.d := rfl
  induction n with
  | zero =>
    rw [LinearFractionalSelfMap.iterateLFT_zero, show idLFT.a = 1 from rfl,
      show idLFT.b = 0 from rfl, show idLFT.c = 0 from rfl, show idLFT.d = 1 from rfl]
    simp
  | succ n ih =>
    rcases ih with ⟨iha, ihb, ihc, ihd⟩
    rw [LinearFractionalSelfMap.iterateLFT_succ, hca, hcb, hcc, hcd]
    simp only [Nat.cast_add, Nat.cast_one, pow_succ]
    exact ⟨by linear_combination (2 - a) * iha + a * ihc,
      by linear_combination (2 - a) * ihb + a * ihd,
      by linear_combination -a * iha + (2 + a) * ihc,
      by linear_combination -a * ihb + (2 + a) * ihd⟩

/-- Closed-form Möbius formula for the `n`-th iterate of `parabolicForm`. -/
theorem parabolicForm_iterateLFT (a : ℂ) (ha_re : 0 ≤ a.re) (ha_ne : a ≠ 0) (n : ℕ) :
    Set.EqOn ((parabolicForm a ha_re ha_ne).iterateLFT n)
      (fun z ↦ ((2 - (n : ℂ) * a) * z + (n : ℂ) * a) / (-(n : ℂ) * a * z + (2 + (n : ℂ) * a)))
      (Metric.ball (0 : ℂ) 1) := by
  intro z _
  rcases parabolicForm_iterateLFT_coeffs a ha_re ha_ne n with ⟨ha, hb, hc, hd⟩
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  rw [LinearFractionalSelfMap.apply_eq, ← mul_div_mul_left _ _ h2]
  have hnum : 2 * (((parabolicForm a ha_re ha_ne).iterateLFT n).a * z +
      ((parabolicForm a ha_re ha_ne).iterateLFT n).b) =
      (2 : ℂ) ^ n * ((2 - (n : ℂ) * a) * z + (n : ℂ) * a) := by linear_combination z * ha + hb
  have hden : 2 * (((parabolicForm a ha_re ha_ne).iterateLFT n).c * z +
      ((parabolicForm a ha_re ha_ne).iterateLFT n).d) =
      (2 : ℂ) ^ n * (-(n : ℂ) * a * z + (2 + (n : ℂ) * a)) := by linear_combination z * hc + hd
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero n h2)]

/-- `parabolicForm a` is a disk automorphism if and only if `a.re = 0`. -/
theorem parabolicForm_isDiskAutomorphism_iff (a : ℂ) (ha_re : 0 ≤ a.re) (ha_ne : a ≠ 0) :
    (parabolicForm a ha_re ha_ne).IsDiskAutomorphism ↔ a.re = 0 := by
  constructor
  · intro haut; by_contra hre0
    have hre_pos : 0 < a.re := lt_of_le_of_ne ha_re (Ne.symm hre0)
    set c : ℝ := min (1 / 2) (a.re / 2)
    have hc0 : 0 < c := lt_min (by norm_num) (half_pos hre_pos)
    have hca : c < a.re := (min_le_right _ _).trans_lt (half_lt_self hre_pos)
    let w : ℂ := (((c - 1) / (c + 1) : ℝ) : ℂ)
    have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos (by linarith : 0 < c + 1)]
      exact (div_lt_one (by linarith)).mpr (abs_lt.mpr ⟨by linarith, by linarith⟩)
    obtain ⟨z, hz_ball, hzw⟩ :=
      ((parabolicForm a ha_re ha_ne).isDiskAutomorphism_iff_surjOn.mp haut) hw_ball
    have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz_ball
    have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      rw [← h, norm_one] at hz_norm; exact lt_irrefl (1 : ℝ) hz_norm
    have hden_ne : -a * z + (2 + a) ≠ 0 := (parabolicForm a ha_re ha_ne).denom_ne_zero z hz_ball
    have hcw : (1 + w) / (1 - w) = (c : ℂ) := by
      have hc1' : (c : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : c + 1 ≠ 0)
      dsimp only [w]; push_cast; field_simp [hc1']; ring
    have hcayley : (1 + parabolicForm a ha_re ha_ne z) / (1 - parabolicForm a ha_re ha_ne z) =
        (1 + z) / (1 - z) + a := by
      rw [parabolicForm_apply, one_sub_div hden_ne,
        show (-a * z + (2 + a)) - ((2 - a) * z + a) = 2 * (1 - z) by ring, one_add_div hden_ne,
        show (-a * z + (2 + a)) + ((2 - a) * z + a) = 2 * (1 + z) + 2 * a * (1 - z) by ring,
        div_div_div_cancel_right₀ hden_ne]
      field_simp [h1z]
    have heq_re : ((1 + z) / (1 - z)).re + a.re = c := by
      have hre := congrArg Complex.re (hcayley.symm.trans (by rw [hzw, hcw]))
      rwa [Complex.add_re, Complex.ofReal_re] at hre
    have hz_re_pos : 0 < ((1 + z) / (1 - z)).re := by
      have hre_num : ((1 + z) * (starRingEnd ℂ) (1 - z)).re = 1 - Complex.normSq z := by
        simp [Complex.normSq_apply]; ring
      have hz_sq : Complex.normSq z < 1 := by rw [← Complex.sq_norm]; nlinarith [norm_nonneg z]
      rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hre_num]
      exact mul_pos (sub_pos.mpr hz_sq) (inv_pos.mpr (Complex.normSq_pos.mpr h1z))
    linarith
  · intro ha_re0
    have ha_neg_re : 0 ≤ (-a).re := by simp [ha_re0]
    have ha_neg_ne : -a ≠ 0 := neg_ne_zero.mpr ha_ne
    refine (parabolicForm a ha_re ha_ne).isDiskAutomorphism_iff_surjOn.mpr fun z hz ↦
      ⟨parabolicForm (-a) ha_neg_re ha_neg_ne z,
        (parabolicForm (-a) ha_neg_re ha_neg_ne).apply_mem_disk hz, ?_⟩
    have hv : a * z + (2 - a) ≠ 0 := by
      have hden := (parabolicForm (-a) ha_neg_re ha_neg_ne).denom_ne_zero z hz
      dsimp only [parabolicForm] at hden; intro h0; apply hden; linear_combination h0
    rw [parabolicForm_apply, parabolicForm_apply]
    set u : ℂ := (2 + a) * z - a; set v : ℂ := a * z + (2 - a)
    rw [show (2 - -a) * z + -a = u from by dsimp only [u]; ring,
      show - -a * z + (2 + -a) = v from by dsimp only [v]; ring,
      mul_div_assoc', div_add' _ _ _ hv, mul_div_assoc', div_add' _ _ _ hv,
      div_div_div_cancel_right₀ hv, show (2 - a) * u + a * v = 4 * z by dsimp only [u, v]; ring,
      show -a * u + (2 + a) * v = 4 by dsimp only [u, v]; ring]
    exact mul_div_cancel_left₀ z (by norm_num : (4 : ℂ) ≠ 0)

/-- Canonical hyperbolic non-automorphism of type I `φ(z) = r * z + (1 - r)` with
`0 < r < 1`. -/
def hyperbolicTypeIForm (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) : LinearFractionalSelfMap where
  a := (r : ℂ)
  b := ((1 - r : ℝ) : ℂ)
  c := 0
  d := 1
  det_ne_zero := by simpa using hr0.ne'
  denom_ne_zero _ _ := by norm_num
  mapsTo_disk z hz := mem_ball_affine_of_norm_add_le hz (by exact_mod_cast hr0.ne') (by
    rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      Real.norm_of_nonneg (sub_pos.mpr hr1).le]; linarith)

@[simp] theorem hyperbolicTypeIForm_apply (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (z : ℂ) :
    hyperbolicTypeIForm r hr0 hr1 z = (r : ℂ) * z + (1 - (r : ℂ)) := by
  simp [hyperbolicTypeIForm, LinearFractionalSelfMap.apply_eq]

/-- `hyperbolicTypeIForm r` has fixed-point set `{1, ∞}` on `OnePoint ℂ`. -/
theorem hyperbolicTypeIForm_fixedPoints (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    (hyperbolicTypeIForm r hr0 hr1).fixedPoints = {((1 : ℂ) : OnePoint ℂ), ∞} := by
  ext p; refine OnePoint.rec ?_ (fun z ↦ ?_) p
  · simp [LinearFractionalSelfMap.infty_mem_fixedPoints_iff, hyperbolicTypeIForm]
  · rw [LinearFractionalSelfMap.coe_mem_fixedPoints_iff]; dsimp only [hyperbolicTypeIForm]
    rw [show (0 : ℂ) * z ^ 2 + (1 - (r : ℂ)) * z - ((1 - r : ℝ) : ℂ) =
      (1 - (r : ℂ)) * (z - 1) by push_cast; ring]
    have h1r : (1 - (r : ℂ)) ≠ 0 := by exact_mod_cast (sub_pos.mpr hr1).ne'
    simp [mul_eq_zero, h1r, sub_eq_zero]

/-- `hyperbolicTypeIForm r` is not a disk automorphism. -/
theorem hyperbolicTypeIForm_not_isDiskAutomorphism (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    ¬ (hyperbolicTypeIForm r hr0 hr1).IsDiskAutomorphism := by
  intro haut
  have hw : (-r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hr1
  obtain ⟨z, hz, hzw⟩ :=
    ((hyperbolicTypeIForm r hr0 hr1).isDiskAutomorphism_iff_surjOn.mp haut) hw
  rw [hyperbolicTypeIForm_apply] at hzw
  have hnorm : r * ‖z‖ = 1 := by
    rw [← Real.norm_of_nonneg hr0.le, ← Complex.norm_real, ← norm_mul,
      show (r : ℂ) * z = -1 by linear_combination hzw, norm_neg, norm_one]
  nlinarith [mem_ball_zero_iff.mp hz]

/-- Canonical hyperbolic disk automorphism `φ(z) = (z + r) / (r * z + 1)` with `0 < r < 1`. -/
def hyperbolicAutForm (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) : LinearFractionalSelfMap where
  a := 1
  b := (r : ℂ)
  c := (r : ℂ)
  d := 1
  det_ne_zero := by
    rw [show (1 : ℂ) * 1 - (r : ℂ) * (r : ℂ) = ((1 - r ^ 2 : ℝ) : ℂ) by push_cast; ring]
    exact_mod_cast (by nlinarith : (1 : ℝ) - r ^ 2 ≠ 0)
  denom_ne_zero z hz := add_one_ne_zero_of_norm_lt (by
    rw [mem_ball_zero_iff] at hz
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]; nlinarith [norm_nonneg z])
  mapsTo_disk z hz := by
    rw [mem_ball_zero_iff] at hz
    have hdiff : Complex.normSq ((r : ℂ) * z + 1) - Complex.normSq (1 * z + (r : ℂ)) =
        (1 - r ^ 2) * (1 - Complex.normSq z) := by simp [Complex.normSq_apply]; ring
    have hz' : Complex.normSq z < 1 := by rw [← Complex.sq_norm]; nlinarith [norm_nonneg z]
    exact mem_ball_div_of_normSq_lt
      (by linarith [mul_pos (by nlinarith : 0 < 1 - r ^ 2) (sub_pos.mpr hz')])

@[simp] theorem hyperbolicAutForm_apply (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (z : ℂ) :
    hyperbolicAutForm r hr0 hr1 z = (z + (r : ℂ)) / ((r : ℂ) * z + 1) := by
  simp [hyperbolicAutForm, LinearFractionalSelfMap.apply_eq]

/-- `hyperbolicAutForm r` has fixed-point set `{1, -1}` on `OnePoint ℂ`. -/
theorem hyperbolicAutForm_fixedPoints (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    (hyperbolicAutForm r hr0 hr1).fixedPoints =
      {((1 : ℂ) : OnePoint ℂ), ((-1 : ℂ) : OnePoint ℂ)} := by
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  ext p; refine OnePoint.rec ?_ (fun z ↦ ?_) p
  · simp [LinearFractionalSelfMap.infty_mem_fixedPoints_iff, hyperbolicAutForm, hr]
  · rw [LinearFractionalSelfMap.coe_mem_fixedPoints_iff]; dsimp only [hyperbolicAutForm]
    rw [show (r : ℂ) * z ^ 2 + (1 - 1) * z - (r : ℂ) = (r : ℂ) * (z - 1) * (z + 1) by ring]
    simp [mul_eq_zero, hr, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- Every `hyperbolicAutForm r` is a disk automorphism. -/
theorem hyperbolicAutForm_isDiskAutomorphism (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    (hyperbolicAutForm r hr0 hr1).IsDiskAutomorphism := by
  rw [LinearFractionalSelfMap.isDiskAutomorphism_iff_standard]
  let a : Complex.UnitDisc := Complex.UnitDisc.mk (-r : ℂ) (by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hr1)
  refine ⟨1, a, fun z _ ↦ ?_⟩
  have hstar : star (a : ℂ) = -(r : ℂ) := by simp [a]
  rw [hyperbolicAutForm_apply, hstar]
  change (z + (r : ℂ)) / ((r : ℂ) * z + 1) = (1 : ℂ) * ((z - (-r : ℂ)) / (1 - -(r : ℂ) * z))
  ring

/-- Derivative of `hyperbolicAutForm r` at its attracting fixed point `1` is `(1 - r) / (1 + r)`. -/
theorem deriv_hyperbolicAutForm_one (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    deriv (hyperbolicAutForm r hr0 hr1) 1 = ((1 - r) / (1 + r) : ℂ) := by
  have hden0 : (r : ℂ) * 1 + 1 ≠ 0 := by exact_mod_cast (by linarith : r * 1 + 1 ≠ 0)
  have hdiv : HasDerivAt (fun z : ℂ ↦ (z + (r : ℂ)) / ((r : ℂ) * z + 1))
      ((1 * ((r : ℂ) * 1 + 1) - (1 + (r : ℂ)) * (r : ℂ)) / ((r : ℂ) * 1 + 1) ^ 2) 1 :=
    ((hasDerivAt_id (1 : ℂ)).add_const (r : ℂ)).div
      (by simpa using ((hasDerivAt_id (1 : ℂ)).const_mul (r : ℂ)).add_const (1 : ℂ)) hden0
  have heq : (hyperbolicAutForm r hr0 hr1 : ℂ → ℂ) =
      fun z : ℂ ↦ (z + (r : ℂ)) / ((r : ℂ) * z + 1) :=
    funext (hyperbolicAutForm_apply r hr0 hr1)
  rw [heq, hdiv.deriv, show (r : ℂ) * 1 + 1 = 1 + (r : ℂ) by ring]
  have h1r : (1 : ℂ) + (r : ℂ) ≠ 0 := by exact_mod_cast (by linarith : 1 + r ≠ 0)
  field_simp [h1r]

/-- Canonical hyperbolic non-automorphism of type II `φ(z) = (r * z) / (-(1 - r) * z + 1)` with
`0 < r < 1`. -/
def hyperbolicTypeIIForm (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) : LinearFractionalSelfMap where
  a := (r : ℂ)
  b := 0
  c := -((1 - r : ℝ) : ℂ)
  d := 1
  det_ne_zero := by simpa using hr0.ne'
  denom_ne_zero z hz := add_one_ne_zero_of_norm_lt (by
    rw [mem_ball_zero_iff] at hz
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr hr1).le]
    nlinarith [norm_nonneg z])
  mapsTo_disk z hz := by
    rw [mem_ball_zero_iff] at hz
    have h1r : ‖((1 - r : ℝ) : ℂ) * z‖ = (1 - r) * ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr hr1).le]
    have hlow : 1 - (1 - r) * ‖z‖ ≤ ‖-((1 - r : ℝ) : ℂ) * z + 1‖ :=
      (by rw [norm_one, h1r] : 1 - (1 - r) * ‖z‖ = ‖(1 : ℂ)‖ - ‖((1 - r : ℝ) : ℂ) * z‖).trans_le
        ((norm_sub_norm_le _ _).trans_eq (congrArg norm (by ring)))
    refine mem_ball_div_of_norm_lt ?_
    rw [add_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]; linarith

@[simp] theorem hyperbolicTypeIIForm_apply (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (z : ℂ) :
    hyperbolicTypeIIForm r hr0 hr1 z = ((r : ℂ) * z) / (-(1 - (r : ℂ)) * z + 1) := by
  simp [hyperbolicTypeIIForm, LinearFractionalSelfMap.apply_eq]

/-- `hyperbolicTypeIIForm r` has fixed-point set `{0, 1}` on `OnePoint ℂ`. -/
theorem hyperbolicTypeIIForm_fixedPoints (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    (hyperbolicTypeIIForm r hr0 hr1).fixedPoints =
      {((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ)} := by
  ext p; refine OnePoint.rec ?_ (fun z ↦ ?_) p
  · have hc : (r : ℂ) - 1 ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr hr1.ne)
    simp [LinearFractionalSelfMap.infty_mem_fixedPoints_iff, hyperbolicTypeIIForm, hc]
  · rw [LinearFractionalSelfMap.coe_mem_fixedPoints_iff]; dsimp only [hyperbolicTypeIIForm]
    rw [show -((1 - r : ℝ) : ℂ) * z ^ 2 + (1 - (r : ℂ)) * z - 0 =
      (1 - (r : ℂ)) * z * (1 - z) by push_cast; ring]
    have h1r : (1 - (r : ℂ)) ≠ 0 := by exact_mod_cast (sub_pos.mpr hr1).ne'
    simp only [mem_insert_iff, mem_singleton_iff, OnePoint.coe_eq_coe, mul_eq_zero, h1r,
      false_or, sub_eq_zero]
    exact or_congr_right eq_comm

/-- `hyperbolicTypeIIForm r` is not a disk automorphism. -/
theorem hyperbolicTypeIIForm_not_isDiskAutomorphism (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    ¬ (hyperbolicTypeIIForm r hr0 hr1).IsDiskAutomorphism := by
  intro haut
  let t : ℝ := (1 + r) / 2
  have ht0 : 0 < t := by dsimp [t]; linarith
  have hw : (-t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    dsimp [t]; linarith
  obtain ⟨z, hz, hzw⟩ :=
    ((hyperbolicTypeIIForm r hr0 hr1).isDiskAutomorphism_iff_surjOn.mp haut) hw
  have hden : -(1 - (r : ℂ)) * z + 1 ≠ 0 := by
    simpa [hyperbolicTypeIIForm] using (hyperbolicTypeIIForm r hr0 hr1).denom_ne_zero z hz
  rw [hyperbolicTypeIIForm_apply] at hzw
  have hmul : (r : ℂ) * z = (-t : ℂ) * (-(1 - (r : ℂ)) * z + 1) := (div_eq_iff hden).mp hzw
  have heq : (((r - (1 - r) * t : ℝ) : ℂ)) * z = (-t : ℂ) := by push_cast; linear_combination hmul
  have hlt_abs : |r - (1 - r) * t| < t := abs_lt.mpr ⟨by nlinarith, by dsimp [t]; nlinarith⟩
  have hnorm : |r - (1 - r) * t| * ‖z‖ = t := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul, heq, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg ht0.le]
  nlinarith [abs_nonneg (r - (1 - r) * t), norm_nonneg z, mem_ball_zero_iff.mp hz]

/-- Canonical elliptic disk automorphism `φ(z) = ω * z` with `‖ω‖ = 1` and `ω ≠ 1`. -/
def ellipticForm (ω : ℂ) (hω : ‖ω‖ = 1) (_hω1 : ω ≠ 1) : LinearFractionalSelfMap := rotLFT ω hω

@[simp] theorem ellipticForm_apply (ω : ℂ) (hω : ‖ω‖ = 1) (hω1 : ω ≠ 1) (z : ℂ) :
    ellipticForm ω hω hω1 z = ω * z := rotLFT_apply ω hω z

/-- `ellipticForm ω` has fixed-point set `{0, ∞}` on `OnePoint ℂ`. -/
theorem ellipticForm_fixedPoints (ω : ℂ) (hω : ‖ω‖ = 1) (hω1 : ω ≠ 1) :
    (ellipticForm ω hω hω1).fixedPoints = {((0 : ℂ) : OnePoint ℂ), ∞} :=
  rotLFT_fixedPoints ω hω hω1

/-- Every `ellipticForm ω` is a disk automorphism. -/
theorem ellipticForm_isDiskAutomorphism (ω : ℂ) (hω : ‖ω‖ = 1) (hω1 : ω ≠ 1) :
    (ellipticForm ω hω hω1).IsDiskAutomorphism := rotLFT_isDiskAutomorphism ω hω

/-- Canonical loxodromic self-map `φ(z) = a * (z - c) + c` with `‖c‖ < 1`, `a ≠ 0`, `‖a‖ < 1`,
and `‖a‖ + ‖1 - a‖ * ‖c‖ ≤ 1`. -/
def loxodromicForm (a c : ℂ) (_hc : ‖c‖ < 1) (ha0 : a ≠ 0) (_ha1 : ‖a‖ < 1)
    (hac : ‖a‖ + ‖1 - a‖ * ‖c‖ ≤ 1) : LinearFractionalSelfMap where
  a := a
  b := (1 - a) * c
  c := 0
  d := 1
  det_ne_zero := by simpa using ha0
  denom_ne_zero _ _ := by norm_num
  mapsTo_disk z hz := mem_ball_affine_of_norm_add_le hz ha0 (by simpa [norm_mul] using hac)

@[simp] theorem loxodromicForm_apply (a c : ℂ) (hc : ‖c‖ < 1) (ha0 : a ≠ 0) (ha1 : ‖a‖ < 1)
    (hac : ‖a‖ + ‖1 - a‖ * ‖c‖ ≤ 1) (z : ℂ) :
    loxodromicForm a c hc ha0 ha1 hac z = a * (z - c) + c := by
  simp only [loxodromicForm, LinearFractionalSelfMap.apply_eq]; ring

/-- `loxodromicForm a c` has fixed-point set `{c, ∞}` on `OnePoint ℂ`. -/
theorem loxodromicForm_fixedPoints (a c : ℂ) (hc : ‖c‖ < 1) (ha0 : a ≠ 0) (ha1 : ‖a‖ < 1)
    (hac : ‖a‖ + ‖1 - a‖ * ‖c‖ ≤ 1) :
    (loxodromicForm a c hc ha0 ha1 hac).fixedPoints = {(c : OnePoint ℂ), ∞} := by
  ext p; refine OnePoint.rec ?_ (fun z ↦ ?_) p
  · simp [LinearFractionalSelfMap.infty_mem_fixedPoints_iff, loxodromicForm]
  · rw [LinearFractionalSelfMap.coe_mem_fixedPoints_iff]; dsimp only [loxodromicForm]
    rw [show (0 : ℂ) * z ^ 2 + (1 - a) * z - (1 - a) * c = (1 - a) * (z - c) by ring]
    have ha1_ne : 1 - a ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      rw [← h, norm_one] at ha1; exact lt_irrefl (1 : ℝ) ha1
    simp [mul_eq_zero, ha1_ne, sub_eq_zero]

/-- `loxodromicForm a c` is not a disk automorphism. -/
theorem loxodromicForm_not_isDiskAutomorphism (a c : ℂ) (hc : ‖c‖ < 1) (ha0 : a ≠ 0)
    (ha1 : ‖a‖ < 1) (hac : ‖a‖ + ‖1 - a‖ * ‖c‖ ≤ 1) :
    ¬ (loxodromicForm a c hc ha0 ha1 hac).IsDiskAutomorphism := by
  intro haut
  let r : ℝ := (1 + ‖a‖) / 2
  have hr_gt : ‖a‖ < r := by dsimp [r]; linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hr_pos : 0 < r := (norm_nonneg a).trans_lt hr_gt
  let u : ℂ := (1 - a) * c
  let w : ℂ := if u = 0 then (r : ℂ) else (-r / ‖u‖ : ℂ) * u
  have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    by_cases hu : u = 0
    · simpa [w, hu, Real.norm_of_nonneg hr_pos.le] using hr_lt
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      simpa [w, hu, Real.norm_of_nonneg hr_pos.le, Real.norm_of_nonneg hu_pos.le,
        div_mul_cancel₀ _ hu_pos.ne'] using hr_lt
  obtain ⟨z, hz, hzw⟩ :=
    ((loxodromicForm a c hc ha0 ha1 hac).isDiskAutomorphism_iff_surjOn.mp haut) hw_ball
  rw [loxodromicForm_apply] at hzw
  have hsub : w - u = a * z := by dsimp only [u]; linear_combination -hzw
  have hwu : r ≤ ‖w - u‖ := by
    by_cases hu : u = 0
    · simp [w, hu, Real.norm_of_nonneg hr_pos.le]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hw' : w - u = (-(r / ‖u‖ + 1 : ℝ) : ℂ) * u := by
        simp only [w, hu, ↓reduceIte]; push_cast; ring
      rw [hw', norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ r / ‖u‖ + 1), add_mul,
        div_mul_cancel₀ _ hu_pos.ne', one_mul]
      exact le_add_of_nonneg_right hu_pos.le
  have haz : ‖a * z‖ ≤ ‖a‖ := by
    rw [norm_mul]; nlinarith [norm_nonneg a, mem_ball_zero_iff.mp hz]
  linarith [hsub ▸ hwu]

end Papers.arxiv_2603_10575
