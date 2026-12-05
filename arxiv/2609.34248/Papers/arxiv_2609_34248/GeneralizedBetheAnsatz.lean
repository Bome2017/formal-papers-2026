/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parameshwar R. Pasnoori, "RG Limit Cycles
   in BKT Flows $\equiv$ Periodic Real-Time Dynamics in the Current-Current Perturbed $SU(2)_1$
   WZW Model", arXiv:2609.34248 (v1), https://arxiv.org/abs/2609.34248. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_34248.Defs
public import PaperLib.Algebra.QuantumGroup.SixVertex
public import PaperLib.Analysis.Distribution.OneDimDistribution
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Generalized Bethe Ansatz Wavefunction and Exponential Bridge to XXZ $R$-Matrices

Formalizes Section 3.1 (, `RGcycle.tex`, `arXiv:2609.34248v1`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Light-cone coordinates, $2$- and $N$-particle chiral transport annihilation, and the 1D
   distributional Heaviside jump forcing the scattering amplitude discontinuity.
2. Bell-basis diagonalization of $\mathcal{A}(g_\parallel, g_\perp)$ and the exact $4 \times 4$
   matrix-exponential bridge to `xxzRMatrix` and `xxzTrigRMatrix`.

## Source correspondence

* , , , , ,
  : `rightLightCone`, `leftLightCone`, `crossingTime`, `chiralCoords`,
  `twoParticle_chiralTransport_zero`, `nParticle_chiralTransport_zero`, `heavisideRefl`,
  `lineDerivOp_heaviside_linearCombo`, `heaviside_jump_of_delta_eq`, `bellBasisMatrix`,
  `anisoMatrix_bell_diag`, `exp_half_I_anisoMatrix`, `xxzRMatrix_eq_exp_anisoMatrix`,
  `xxzRMatrix_eq_exp_anisoMatrix_neg`, `xxzTrigRMatrix_eq_exp_anisoMatrix`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_34248

open scoped Distributions Matrix SchwartzMap
open Filter LineDeriv MeasureTheory SixVertex

/-! ### 1. Light-cone coordinates, free chiral transport, and distributional jump -/

/-- Right-moving light-cone coordinate $z = x - t$. -/
def rightLightCone (x t : ℝ) : ℝ := x - t

theorem rightLightCone_def (x t : ℝ) : rightLightCone x t = x - t := by rfl
@[simp, grind =] theorem rightLightCone_apply (x t : ℝ) : rightLightCone x t = x - t := by rfl

/-- Left-moving light-cone coordinate $\bar z = x + t$. -/
def leftLightCone (x t : ℝ) : ℝ := x + t

theorem leftLightCone_def (x t : ℝ) : leftLightCone x t = x + t := by rfl
@[simp, grind =] theorem leftLightCone_apply (x t : ℝ) : leftLightCone x t = x + t := by rfl

/-- Physical crossing time $t = (\bar z_2 - z_1) / 2$ of a right and left mover. -/
noncomputable def crossingTime (z1 z2Bar : ℝ) : ℝ := (z2Bar - z1) / 2

theorem crossingTime_def (z1 z2Bar : ℝ) : crossingTime z1 z2Bar = (z2Bar - z1) / 2 := by rfl
@[simp, grind =] theorem crossingTime_apply (z1 z2Bar : ℝ) :
    crossingTime z1 z2Bar = (z2Bar - z1) / 2 := by rfl

theorem crossingTime_lightCone (x1 x2 t : ℝ) :
    crossingTime (rightLightCone x1 t) (leftLightCone x2 t) = t + (x2 - x1) / 2 := by
  simp only [crossingTime_apply, rightLightCone_apply, leftLightCone_apply]; ring

theorem crossingTime_lightCone_eq (x t : ℝ) :
    crossingTime (rightLightCone x t) (leftLightCone x t) = t := by
  simp only [crossingTime_apply, rightLightCone_apply, leftLightCone_apply]; ring

theorem rightLightCone_sub (x1 x2 t : ℝ) : rightLightCone x2 t - rightLightCone x1 t = x2 - x1 := by
  simp only [rightLightCone_apply]; ring

theorem leftLightCone_sub (x1 x2 t : ℝ) : leftLightCone x2 t - leftLightCone x1 t = x2 - x1 := by
  simp only [leftLightCone_apply]; ring

/-- $N$-particle chiral coordinate vector (`N_L` left movers `x_k + t`, rest right movers). -/
def chiralCoords (N N_L : ℕ) (x : Fin N → ℝ) (t : ℝ) : Fin N → ℝ :=
  fun m ↦ if m.1 < N_L then leftLightCone (x m) t else rightLightCone (x m) t

theorem chiralCoords_def (N N_L : ℕ) (x : Fin N → ℝ) (t : ℝ) :
    chiralCoords N N_L x t =
      fun m ↦ if m.1 < N_L then leftLightCone (x m) t else rightLightCone (x m) t := by rfl

@[simp, grind =] theorem chiralCoords_apply (N N_L : ℕ) (x : Fin N → ℝ) (t : ℝ) (m : Fin N) :
    chiralCoords N N_L x t m =
      if m.1 < N_L then leftLightCone (x m) t else rightLightCone (x m) t := by rfl

theorem chiralCoords_lt {N N_L : ℕ} (x : Fin N → ℝ) (t : ℝ) {m : Fin N} (hm : m.1 < N_L) :
    chiralCoords N N_L x t m = x m + t := by simp [hm]

theorem chiralCoords_ge {N N_L : ℕ} (x : Fin N → ℝ) (t : ℝ) {m : Fin N} (hm : N_L ≤ m.1) :
    chiralCoords N N_L x t m = x m - t := by simp [Nat.not_lt.mpr hm]

/-- Directional derivatives of a differentiable two-particle amplitude `g(z₁, z̄₂)`. -/
theorem twoParticle_chiral_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ × ℝ → F} {D : ℝ × ℝ →L[ℝ] F} {x1 x2 t : ℝ}
    (hg : HasFDerivAt g D (rightLightCone x1 t, leftLightCone x2 t)) :
    HasDerivAt (fun s ↦ g (rightLightCone x1 s, leftLightCone x2 s)) (-D (1, 0) + D (0, 1)) t ∧
      HasDerivAt (fun s ↦ g (rightLightCone s t, leftLightCone x2 t)) (D (1, 0)) x1 ∧
      HasDerivAt (fun s ↦ g (rightLightCone x1 t, leftLightCone s t)) (D (0, 1)) x2 := by
  have ht1 : HasDerivAt (fun s ↦ rightLightCone x1 s) (-1) t := by
    simpa [rightLightCone_apply, sub_eq_add_neg] using (hasDerivAt_id t).neg.const_add x1
  have ht2 : HasDerivAt (fun s ↦ leftLightCone x2 s) 1 t := by
    simpa [leftLightCone_apply] using (hasDerivAt_id t).const_add x2
  have hx1 : HasDerivAt (fun s ↦ rightLightCone s t) 1 x1 := by
    simpa [rightLightCone_apply] using (hasDerivAt_id x1).sub_const t
  have hx2 : HasDerivAt (fun s ↦ leftLightCone s t) 1 x2 := by
    simpa [leftLightCone_apply] using (hasDerivAt_id x2).add_const t
  refine ⟨(hg.comp_hasDerivAt t (ht1.prodMk ht2)).congr_deriv ?_,
    (hg.comp_hasDerivAt x1 (hx1.prodMk (hasDerivAt_const x1 _))).congr_deriv rfl,
    (hg.comp_hasDerivAt x2 ((hasDerivAt_const x2 _).prodMk hx2)).congr_deriv rfl⟩
  rw [show ((-1 : ℝ), (1 : ℝ)) = -((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) by ext <;> norm_num,
    map_add, map_neg]

/-- Free two-particle chiral transport annihilation
$(\partial_t + \partial_{x_1} - \partial_{x_2}) g(x_1 - t, x_2 + t) = 0$. -/
theorem twoParticle_chiralTransport_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ × ℝ → F} {D : ℝ × ℝ →L[ℝ] F} {x1 x2 t : ℝ}
    (hg : HasFDerivAt g D (rightLightCone x1 t, leftLightCone x2 t)) :
    deriv (fun s ↦ g (rightLightCone x1 s, leftLightCone x2 s)) t +
      deriv (fun s ↦ g (rightLightCone s t, leftLightCone x2 t)) x1 -
      deriv (fun s ↦ g (rightLightCone x1 t, leftLightCone s t)) x2 = 0 := by
  obtain ⟨ht, hx1, hx2⟩ := twoParticle_chiral_hasDerivAt hg
  rw [ht.deriv, hx1.deriv, hx2.deriv]; abel

/-- Time and single-coordinate derivatives of a differentiable $N$-particle amplitude. -/
theorem nParticle_chiral_hasDerivAt {N N_L : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : (Fin N → ℝ) → F} {D : (Fin N → ℝ) →L[ℝ] F}
    {x : Fin N → ℝ} {t : ℝ} (hg : HasFDerivAt g D (chiralCoords N N_L x t)) :
    HasDerivAt (fun s ↦ g (chiralCoords N N_L x s))
        (D (fun m ↦ if m.1 < N_L then (1 : ℝ) else -1)) t ∧
      ∀ m : Fin N, HasDerivAt (fun s ↦ g (chiralCoords N N_L (Function.update x m s) t))
        (D (Pi.single m (1 : ℝ))) (x m) := by
  refine ⟨hg.comp_hasDerivAt t (hasDerivAt_pi.mpr fun m ↦ ?_), fun m ↦ ?_⟩
  · by_cases hm : m.1 < N_L
    · simpa [hm, leftLightCone_apply] using (hasDerivAt_id t).const_add (x m)
    · simpa [hm, rightLightCone_apply, sub_eq_add_neg] using (hasDerivAt_id t).neg.const_add (x m)
  · have hcoord : HasDerivAt (fun s ↦ chiralCoords N N_L (Function.update x m s) t)
        (Pi.single m (1 : ℝ)) (x m) := hasDerivAt_pi.mpr fun k ↦ by
      by_cases hkm : k = m
      · subst hkm; simp only [Pi.single_eq_same]
        by_cases hk : k.1 < N_L
        · simpa [hk, leftLightCone_apply] using (hasDerivAt_id (x k)).add_const t
        · simpa [hk, rightLightCone_apply] using (hasDerivAt_id (x k)).sub_const t
      · simp only [chiralCoords_apply, Function.update_of_ne hkm, Pi.single_eq_of_ne hkm]
        exact hasDerivAt_const (x m) _
    have hat : chiralCoords N N_L (Function.update x m (x m)) t = chiralCoords N N_L x t := by simp
    exact (hat ▸ hg).comp_hasDerivAt (x m) hcoord

/-- General $N$-particle free chiral transport annihilation. -/
theorem nParticle_chiralTransport_zero {N N_L : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : (Fin N → ℝ) → F} {D : (Fin N → ℝ) →L[ℝ] F}
    {x : Fin N → ℝ} {t : ℝ} (hg : HasFDerivAt g D (chiralCoords N N_L x t)) :
    deriv (fun s ↦ g (chiralCoords N N_L x s)) t +
      (∑ j : Fin N, if N_L ≤ j.1 then
        deriv (fun s ↦ g (chiralCoords N N_L (Function.update x j s) t)) (x j) else 0) -
      (∑ k : Fin N, if k.1 < N_L then
        deriv (fun s ↦ g (chiralCoords N N_L (Function.update x k s) t)) (x k) else 0) = 0 := by
  obtain ⟨ht, hx⟩ := nParticle_chiral_hasDerivAt hg
  rw [ht.deriv]; simp_rw [fun m ↦ (hx m).deriv]
  have hsum : (fun m : Fin N ↦ if m.1 < N_L then (1 : ℝ) else -1) +
        (∑ j : Fin N, if N_L ≤ j.1 then Pi.single j (1 : ℝ) else 0) -
        (∑ k : Fin N, if k.1 < N_L then Pi.single k (1 : ℝ) else 0) = 0 := by
    ext m; simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, Finset.sum_apply]
    have h1 : (∑ j : Fin N, (if N_L ≤ j.1 then Pi.single j (1 : ℝ) else 0) m) =
        if N_L ≤ m.1 then 1 else 0 := by
      rw [Finset.sum_eq_single m (fun b _ hbm ↦ by
        split_ifs <;> simp [Pi.single_eq_of_ne hbm.symm]) (fun hm ↦ absurd (Finset.mem_univ m) hm)]
      split_ifs <;> simp
    have h2 : (∑ k : Fin N, (if k.1 < N_L then Pi.single k (1 : ℝ) else 0) m) =
        if m.1 < N_L then 1 else 0 := by
      rw [Finset.sum_eq_single m (fun b _ hbm ↦ by
        split_ifs <;> simp [Pi.single_eq_of_ne hbm.symm]) (fun hm ↦ absurd (Finset.mem_univ m) hm)]
      split_ifs <;> simp
    rw [h1, h2]
    by_cases hm : m.1 < N_L
    · simp [hm, Nat.not_le.mpr hm]
    · simp [hm, Nat.not_lt.mp hm]
  have hmap := congrArg D hsum
  rw [map_zero, map_sub, map_add, map_sum, map_sum] at hmap
  have hite : ∀ (P : Fin N → Prop) [DecidablePred P],
      (∑ j : Fin N, D (if P j then Pi.single j (1 : ℝ) else 0)) =
        ∑ j : Fin N, if P j then D (Pi.single j (1 : ℝ)) else 0 :=
    fun P _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  rwa [hite (fun j ↦ N_L ≤ j.1), hite (fun k ↦ k.1 < N_L)] at hmap

/-- Reflected 1D Heaviside step function $\theta(-x)$ pairing with $\int_{(-\infty,0)} \varphi$. -/
noncomputable def heavisideRefl : 𝓢'(ℝ, ℂ) :=
  @Measure.toTemperedDistribution ℝ _ _ _ _ _ (volume.restrict (Set.Iio (0 : ℝ)))
    ⟨⟨Measure.integrablePower (volume : Measure ℝ),
      (Measure.integrable_pow_neg_integrablePower (volume : Measure ℝ)).restrict⟩⟩

theorem heavisideRefl_def :
    heavisideRefl =
      @Measure.toTemperedDistribution ℝ _ _ _ _ _ (volume.restrict (Set.Iio (0 : ℝ)))
        ⟨⟨Measure.integrablePower (volume : Measure ℝ),
          (Measure.integrable_pow_neg_integrablePower (volume : Measure ℝ)).restrict⟩⟩ := by
  rfl

@[simp, grind =] theorem heavisideRefl_apply (φ : 𝓢(ℝ, ℂ)) :
    heavisideRefl φ = ∫ t in Set.Iio (0 : ℝ), φ t := by
  let _ : (volume.restrict (Set.Iio (0 : ℝ))).HasTemperateGrowth :=
    ⟨⟨Measure.integrablePower (volume : Measure ℝ),
      (Measure.integrable_pow_neg_integrablePower (volume : Measure ℝ)).restrict⟩⟩
  exact Measure.toTemperedDistribution_apply (volume.restrict (Set.Iio (0 : ℝ))) φ

/-- Distributional derivative of $\theta(-x)$ is $-\delta_0$. -/
@[simp] theorem lineDerivOp_heavisideRefl :
    ∂_{(1 : ℝ)} heavisideRefl = -(TemperedDistribution.delta (0 : ℝ)) := by
  ext φ
  rw [TemperedDistribution.lineDerivOp_apply_apply, map_neg, heavisideRefl_apply,
    neg_apply, TemperedDistribution.delta_apply]
  have hderiv : ∀ t ∈ Set.Iic (0 : ℝ), HasDerivAt (φ : ℝ → ℂ) ((∂_{(1 : ℝ)} φ) t) t :=
    fun t _ ↦ by simpa [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv] using
      φ.hasDerivAt t
  rw [← integral_Iic_eq_integral_Iio,
    integral_Iic_of_hasDerivAt_of_tendsto' hderiv (∂_{(1 : ℝ)} φ).integrable.integrableOn
      (φ.tendsto_cocompact.mono_left atBot_le_cocompact)]
  simp

/-- Distributional derivative of $c_1 \theta(x) + c_2 \theta(-x)$ is $(c_1 - c_2) \delta_0$. -/
theorem lineDerivOp_heaviside_linearCombo (c₁ c₂ : ℂ) :
    ∂_{(1 : ℝ)} (c₁ • TemperedDistribution.heavisideReal + c₂ • heavisideRefl) =
      (c₁ - c₂) • TemperedDistribution.delta (0 : ℝ) := by
  rw [lineDerivOp_add, lineDerivOp_smul, lineDerivOp_smul,
    TemperedDistribution.lineDerivOp_heavisideReal, lineDerivOp_heavisideRefl,
    smul_neg, sub_eq_add_neg, add_smul, neg_smul]

theorem delta_zero_ne_zero : TemperedDistribution.delta (0 : ℝ) ≠ (0 : 𝓢'(ℝ, ℂ)) := by
  intro h0
  have h1 := congrArg TemperedDistribution.realToFin1CLE h0
  rw [TemperedDistribution.realToFin1CLE_delta, map_zero] at h1
  have hzero : EuclideanSpace.single (0 : Fin 1) (0 : ℝ) = 0 := by ext i; simp
  rw [hzero, ← TemperedDistribution.diracDeriv1D_zero] at h1
  exact TemperedDistribution.linearIndependent_diracDeriv1D.ne_zero 0 h1

/-- Amplitude jump forced by equating $\partial_x(c_1\theta(x)+c_2\theta(-x))$ with
$j\,\delta_0$. -/
theorem heaviside_jump_of_delta_eq {c₁ c₂ j : ℂ}
    (h : ∂_{(1 : ℝ)} (c₁ • TemperedDistribution.heavisideReal + c₂ • heavisideRefl) =
      j • TemperedDistribution.delta (0 : ℝ)) : c₁ - c₂ = j := by
  rw [lineDerivOp_heaviside_linearCombo] at h
  have hdiff : ((c₁ - c₂) - j) • TemperedDistribution.delta (0 : ℝ) = 0 := by
    rw [sub_smul, h, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right delta_zero_ne_zero)

theorem heaviside_vec_jump_of_delta_eq {ι : Type*} {c₁ c₂ j : ι → ℂ}
    (h : ∀ p, ∂_{(1 : ℝ)} (c₁ p • TemperedDistribution.heavisideReal + c₂ p • heavisideRefl) =
      j p • TemperedDistribution.delta (0 : ℝ)) (p : ι) : c₁ p - c₂ p = j p :=
  heaviside_jump_of_delta_eq (h p)

/-! ### 2. Bell-basis diagonalization and $4 \times 4$ exponential bridge to XXZ $R$-matrices -/

private lemma pauliX_entry : pauliX = !![0, 1; 1, 0] := by
  rw [pauliX_def, TauCeti.pauli_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma pauliY_entry : pauliY = !![0, -Complex.I; Complex.I, 0] := by
  rw [pauliY_def, TauCeti.pauli_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma pauliZ_entry : pauliZ = !![1, 0; 0, -1] := by
  rw [pauliZ_def, TauCeti.pauli_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Identification of $\mathcal{A}(g_\parallel, g_\perp)$ as a symmetric six-vertex matrix. -/
theorem anisoMatrix_eq_sixVertexMatrix (gPar gPerp : ℂ) :
    anisoMatrix gPar gPerp = sixVertexMatrix gPar (-gPar) (2 * gPerp) := by
  ext ⟨a, c⟩ ⟨b, d⟩
  rw [anisoMatrix_apply, anisoTensor_def, sixVertexMatrix_apply, pauliX_entry, pauliY_entry,
    pauliZ_entry]
  fin_cases a <;> fin_cases c <;> fin_cases b <;> fin_cases d <;> simp <;> ring

/-- Bell-basis transformation matrix with columns `{(1,0,0,0), (0,1,1,0), (0,1,-1,0), (0,0,0,1)}`.
-/
noncomputable def bellBasisMatrix : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦ match p, q with
    | (0, 0), (0, 0) | (1, 1), (1, 1) | (0, 1), (0, 1) | (0, 1), (1, 0) | (1, 0), (0, 1) => 1
    | (1, 0), (1, 0) => -1 | _, _ => 0

theorem bellBasisMatrix_def :
    bellBasisMatrix = Matrix.of fun p q ↦ match p, q with
      | (0, 0), (0, 0) | (1, 1), (1, 1) | (0, 1), (0, 1) | (0, 1), (1, 0) | (1, 0), (0, 1) => 1
      | (1, 0), (1, 0) => -1 | _, _ => 0 := by rfl

/-- Explicit inverse of `bellBasisMatrix`. -/
noncomputable def bellBasisInv : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦ match p, q with
    | (0, 0), (0, 0) | (1, 1), (1, 1) => 1
    | (0, 1), (0, 1) | (0, 1), (1, 0) | (1, 0), (0, 1) => 1 / 2
    | (1, 0), (1, 0) => -(1 / 2) | _, _ => 0

theorem bellBasisInv_def :
    bellBasisInv = Matrix.of fun p q ↦ match p, q with
      | (0, 0), (0, 0) | (1, 1), (1, 1) => 1
      | (0, 1), (0, 1) | (0, 1), (1, 0) | (1, 0), (0, 1) => 1 / 2
      | (1, 0), (1, 0) => -(1 / 2) | _, _ => 0 := by rfl

theorem bellBasisMatrix_mul_inv : bellBasisMatrix * bellBasisInv = 1 := by
  ext ⟨a, c⟩ ⟨b, d⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, bellBasisMatrix_def, bellBasisInv_def]
  fin_cases a <;> fin_cases c <;> fin_cases b <;> fin_cases d <;>
    simp [Fin.sum_univ_two] <;> norm_num

theorem bellBasisInv_mul_matrix : bellBasisInv * bellBasisMatrix = 1 := by
  ext ⟨a, c⟩ ⟨b, d⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, bellBasisMatrix_def, bellBasisInv_def]
  fin_cases a <;> fin_cases c <;> fin_cases b <;> fin_cases d <;>
    simp [Fin.sum_univ_two] <;> norm_num

/-- Eigenvalues `(gPar, -gPar + 2*gPerp, -gPar - 2*gPerp, gPar)` of `anisoMatrix gPar gPerp`. -/
def bellEigenvalues (gPar gPerp : ℂ) : Fin 2 × Fin 2 → ℂ
  | (0, 0) | (1, 1) => gPar | (0, 1) => -gPar + 2 * gPerp | (1, 0) => -gPar - 2 * gPerp

theorem bellEigenvalues_def (gPar gPerp : ℂ) :
    bellEigenvalues gPar gPerp = fun p ↦ match p with
      | (0, 0) | (1, 1) => gPar | (0, 1) => -gPar + 2 * gPerp | (1, 0) => -gPar - 2 * gPerp := by
  rfl

@[simp, grind =] theorem bellEigenvalues_apply (gPar gPerp : ℂ) (p : Fin 2 × Fin 2) :
    bellEigenvalues gPar gPerp p = match p with
      | (0, 0) | (1, 1) => gPar | (0, 1) => -gPar + 2 * gPerp | (1, 0) => -gPar - 2 * gPerp := by
  rfl

private lemma bell_conj_diag (d : Fin 2 × Fin 2 → ℂ) (hd : d (0, 0) = d (1, 1)) :
    bellBasisMatrix * Matrix.diagonal d * bellBasisInv =
      sixVertexMatrix (d (0, 0)) ((d (0, 1) + d (1, 0)) / 2) ((d (0, 1) - d (1, 0)) / 2) := by
  ext ⟨a, c⟩ ⟨b, d'⟩
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fintype.sum_prod_type,
    sixVertexMatrix_apply, bellBasisMatrix_def, bellBasisInv_def]
  fin_cases a <;> fin_cases c <;> fin_cases b <;> fin_cases d' <;>
    simp [Fin.sum_univ_two, hd] <;> ring

/-- Explicit Bell-basis diagonalization of `anisoMatrix gPar gPerp`. -/
theorem anisoMatrix_bell_diag (gPar gPerp : ℂ) :
    bellBasisMatrix * Matrix.diagonal (bellEigenvalues gPar gPerp) * bellBasisInv =
      anisoMatrix gPar gPerp := by
  rw [anisoMatrix_eq_sixVertexMatrix, bell_conj_diag _ rfl]
  simp only [bellEigenvalues_apply]
  congr 1 <;> ring

/-- Exact $4 \times 4$ matrix exponential $\exp\bigl(\frac{i}{2}\mathcal{A}(g_\parallel,
g_\perp)\bigr)$ as a six-vertex matrix. -/
theorem exp_half_I_anisoMatrix (gPar gPerp : ℂ) :
    NormedSpace.exp ((Complex.I / 2) • anisoMatrix gPar gPerp) =
      sixVertexMatrix (Complex.exp (Complex.I * gPar / 2))
        (Complex.exp (-Complex.I * gPar / 2) * Complex.cos gPerp)
        (Complex.I * Complex.exp (-Complex.I * gPar / 2) * Complex.sin gPerp) := by
  let U : (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)ˣ :=
    ⟨bellBasisMatrix, bellBasisInv, bellBasisMatrix_mul_inv, bellBasisInv_mul_matrix⟩
  have hdiag : (Complex.I / 2) • Matrix.diagonal (bellEigenvalues gPar gPerp) =
      Matrix.diagonal (fun p ↦ (Complex.I / 2) * bellEigenvalues gPar gPerp p) := by
    ext p q; by_cases hpq : p = q <;> simp [hpq]
  have hconj : (Complex.I / 2) • anisoMatrix gPar gPerp =
      (U : Matrix _ _ ℂ) *
        Matrix.diagonal (fun p ↦ (Complex.I / 2) * bellEigenvalues gPar gPerp p) *
        ((U⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) := by
    calc (Complex.I / 2) • anisoMatrix gPar gPerp
        = (Complex.I / 2) •
            (bellBasisMatrix * Matrix.diagonal (bellEigenvalues gPar gPerp) * bellBasisInv) := by
          rw [anisoMatrix_bell_diag]
      _ = bellBasisMatrix * ((Complex.I / 2) • Matrix.diagonal (bellEigenvalues gPar gPerp)) *
            bellBasisInv := by rw [← smul_mul_assoc, mul_smul_comm]
      _ = _ := by rw [hdiag]; rfl
  rw [hconj, Matrix.exp_units_conj, Matrix.exp_diagonal]
  have hexp_fn : NormedSpace.exp (fun p ↦ (Complex.I / 2) * bellEigenvalues gPar gPerp p) =
      fun p ↦ Complex.exp ((Complex.I / 2) * bellEigenvalues gPar gPerp p) := by
    ext p; rw [Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
  have hU : (U : Matrix _ _ ℂ) = bellBasisMatrix := rfl
  have hUi : ((U⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) = bellBasisInv := rfl
  rw [hU, hUi, hexp_fn, bell_conj_diag _ (by simp [bellEigenvalues_apply])]
  simp only [bellEigenvalues_apply]
  have hcos : Complex.cos gPerp =
      (Complex.exp (gPerp * Complex.I) + Complex.exp (-gPerp * Complex.I)) / 2 :=
    eq_div_of_mul_eq two_ne_zero (by rw [mul_comm, Complex.two_cos])
  have hsin : Complex.sin gPerp =
      (Complex.exp (-gPerp * Complex.I) - Complex.exp (gPerp * Complex.I)) * Complex.I / 2 :=
    eq_div_of_mul_eq two_ne_zero (by rw [mul_comm, Complex.two_sin])
  have hp : Complex.exp ((Complex.I / 2) * (-gPar + 2 * gPerp)) =
      Complex.exp (-Complex.I * gPar / 2) * Complex.exp (gPerp * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hm : Complex.exp ((Complex.I / 2) * (-gPar - 2 * gPerp)) =
      Complex.exp (-Complex.I * gPar / 2) * Complex.exp (-gPerp * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  congr 1
  · congr 1; ring
  · rw [hp, hm, hcos]; ring
  · rw [hp, hm, hsin]
    linear_combination (Complex.exp (-Complex.I * gPar / 2) *
      (Complex.exp (gPerp * Complex.I) - Complex.exp (-gPerp * Complex.I)) / 2) * Complex.I_sq

/-- Denominator identity $\sinh(f + iu)\cos g_\perp = \sinh f \cdot e^{i g_\parallel}$. -/
theorem sinh_add_I_mul_cos_eq {u f gPar gPerp : ℂ}
    (hCross : SatisfiesCrossingRel u gPar gPerp) (hSpec : SatisfiesSpectralRel u f gPar gPerp) :
    Complex.sinh (f + Complex.I * u) * Complex.cos gPerp =
      Complex.sinh f * Complex.exp (Complex.I * gPar) := by
  rw [satisfiesCrossingRel_def] at hCross; rw [satisfiesSpectralRel_def] at hSpec
  rw [Complex.sinh_add, show Complex.cosh (Complex.I * u) = Complex.cos u by
      simpa [mul_comm] using Complex.cosh_mul_I u,
    show Complex.sinh (Complex.I * u) = Complex.sin u * Complex.I by
      simpa [mul_comm] using Complex.sinh_mul_I u,
    mul_comm Complex.I gPar, Complex.exp_mul_I]
  calc (Complex.sinh f * Complex.cos u + Complex.cosh f * (Complex.sin u * Complex.I)) *
        Complex.cos gPerp
      = Complex.sinh f * (Complex.cos u * Complex.cos gPerp) +
          (Complex.sin u * Complex.cosh f * Complex.cos gPerp) * Complex.I := by ring
    _ = Complex.sinh f * (Complex.cos gPar + Complex.sin gPar * Complex.I) := by
          rw [hCross, hSpec]; ring

theorem sinh_add_I_ne_zero_of_rel {u f gPar gPerp : ℂ}
    (hCross : SatisfiesCrossingRel u gPar gPerp) (hSpec : SatisfiesSpectralRel u f gPar gPerp)
    (hf : Complex.sinh f ≠ 0) : Complex.sinh (f + Complex.I * u) ≠ 0 := fun h0 ↦ by
  have h := sinh_add_I_mul_cos_eq hCross hSpec
  rw [h0, zero_mul] at h
  exact (mul_ne_zero hf (Complex.exp_ne_zero _)) h.symm

/-- Exact $b$-entry equality $\frac{\sinh f}{\sinh(f + iu)} = e^{-i g_\parallel}\cos g_\perp$. -/
theorem xxz_b_eq_of_rel {u f gPar gPerp : ℂ}
    (hCross : SatisfiesCrossingRel u gPar gPerp) (hSpec : SatisfiesSpectralRel u f gPar gPerp)
    (hf : Complex.sinh f ≠ 0) :
    Complex.sinh f / Complex.sinh (f + Complex.I * u) =
      Complex.exp (-Complex.I * gPar) * Complex.cos gPerp := by
  have hden := sinh_add_I_ne_zero_of_rel hCross hSpec hf
  have hid := sinh_add_I_mul_cos_eq hCross hSpec
  rw [div_eq_iff hden]
  calc Complex.sinh f
      = (Complex.sinh f * Complex.exp (Complex.I * gPar)) * Complex.exp (-Complex.I * gPar) := by
        rw [mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, mul_one]
    _ = Complex.exp (-Complex.I * gPar) * Complex.cos gPerp * Complex.sinh (f + Complex.I * u) := by
        rw [← hid]; ring

theorem sin_u_mul_cos_sq_eq_sinh_f_mul_sin_sq {u f gPar gPerp : ℂ}
    (hCross : SatisfiesCrossingRel u gPar gPerp) (hSpec : SatisfiesSpectralRel u f gPar gPerp) :
    (Complex.sin u * Complex.cos gPerp) ^ 2 = (Complex.sinh f * Complex.sin gPerp) ^ 2 := by
  rw [satisfiesCrossingRel_def] at hCross; rw [satisfiesSpectralRel_def] at hSpec
  have h1 := Complex.sin_sq_add_cos_sq u; have h2 := Complex.sin_sq_add_cos_sq gPar
  have h3 := Complex.sin_sq_add_cos_sq gPerp; have h4 := Complex.cosh_sq_sub_sinh_sq f
  have hc : (Complex.cos u * Complex.cos gPerp) ^ 2 = Complex.cos gPar ^ 2 := by rw [hCross]
  have hs : (Complex.sin u * Complex.cosh f * Complex.cos gPerp) ^ 2 =
      (Complex.sin gPar * Complex.sinh f) ^ 2 := by rw [hSpec]
  have hsq1 : (Complex.sin u * Complex.cos gPerp) ^ 2 =
      Complex.sin gPar ^ 2 - Complex.sin gPerp ^ 2 := by
    linear_combination Complex.cos gPerp ^ 2 * h1 - hc - h2 + h3
  linear_combination hs - Complex.sinh f ^ 2 * hsq1 - (Complex.sin u * Complex.cos gPerp) ^ 2 * h4

/-- Exact squared $c$-entry equality. -/
theorem xxz_c_sq_eq_of_rel {u f gPar gPerp : ℂ}
    (hCross : SatisfiesCrossingRel u gPar gPerp) (hSpec : SatisfiesSpectralRel u f gPar gPerp)
    (hf : Complex.sinh f ≠ 0) (hg : Complex.cos gPerp ≠ 0) :
    (Complex.I * Complex.sin u / Complex.sinh (f + Complex.I * u)) ^ 2 =
      (Complex.I * Complex.exp (-Complex.I * gPar) * Complex.sin gPerp) ^ 2 := by
  have hden := sinh_add_I_ne_zero_of_rel hCross hSpec hf
  have hid := sinh_add_I_mul_cos_eq hCross hSpec
  have hsq := sin_u_mul_cos_sq_eq_sinh_f_mul_sin_sq hCross hSpec
  have hexp : Complex.exp (-Complex.I * gPar) ^ 2 * Complex.exp (Complex.I * gPar) ^ 2 = 1 := by
    rw [← mul_pow, ← Complex.exp_add, show -Complex.I * gPar + Complex.I * gPar = 0 by ring,
      Complex.exp_zero, one_pow]
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hden)]
  apply mul_right_cancel₀ (pow_ne_zero 2 hg)
  calc (Complex.I * Complex.sin u) ^ 2 * Complex.cos gPerp ^ 2
      = Complex.I ^ 2 * (Complex.sinh f * Complex.sin gPerp) ^ 2 *
          (Complex.exp (-Complex.I * gPar) ^ 2 * Complex.exp (Complex.I * gPar) ^ 2) := by
        rw [← hsq, hexp]; ring
    _ = (Complex.I * Complex.exp (-Complex.I * gPar) * Complex.sin gPerp) ^ 2 *
          (Complex.sinh (f + Complex.I * u) * Complex.cos gPerp) ^ 2 := by rw [hid]; ring
    _ = (Complex.I * Complex.exp (-Complex.I * gPar) * Complex.sin gPerp) ^ 2 *
          Complex.sinh (f + Complex.I * u) ^ 2 * Complex.cos gPerp ^ 2 := by ring

/-- Exact exponential bridge (`+` branch):
$e^{i g_\parallel / 2} R_{\mathrm{XXZ}}(u, f) = \exp\bigl(\frac{i}{2}\mathcal{A}(g_\parallel,
g_\perp)\bigr)$. -/
theorem xxzRMatrix_eq_exp_anisoMatrix {u f gPar gPerp : ℂ}
    (hCross : SatisfiesCrossingRel u gPar gPerp) (hSpec : SatisfiesSpectralRel u f gPar gPerp)
    (hf : Complex.sinh f ≠ 0) (hg : Complex.cos gPerp ≠ 0)
    (hsign : Complex.sin u * Complex.cos gPerp = Complex.sinh f * Complex.sin gPerp) :
    Complex.exp (Complex.I * gPar / 2) • xxzRMatrix u f =
      NormedSpace.exp ((Complex.I / 2) • anisoMatrix gPar gPerp) := by
  have hden := sinh_add_I_ne_zero_of_rel hCross hSpec hf
  have hid := sinh_add_I_mul_cos_eq hCross hSpec
  have hexp : Complex.exp (-Complex.I * gPar) * Complex.exp (Complex.I * gPar) = 1 := by
    rw [← Complex.exp_add, show -Complex.I * gPar + Complex.I * gPar = 0 by ring, Complex.exp_zero]
  have hc : Complex.I * Complex.sin u / Complex.sinh (f + Complex.I * u) =
      Complex.I * Complex.exp (-Complex.I * gPar) * Complex.sin gPerp := by
    rw [div_eq_iff hden]; apply mul_right_cancel₀ hg
    calc Complex.I * Complex.sin u * Complex.cos gPerp
        = Complex.I * (Complex.sinh f * Complex.sin gPerp) *
            (Complex.exp (-Complex.I * gPar) * Complex.exp (Complex.I * gPar)) := by
          rw [← hsign, hexp]; ring
      _ = Complex.I * Complex.exp (-Complex.I * gPar) * Complex.sin gPerp *
            (Complex.sinh (f + Complex.I * u) * Complex.cos gPerp) := by rw [hid]; ring
      _ = Complex.I * Complex.exp (-Complex.I * gPar) * Complex.sin gPerp *
            Complex.sinh (f + Complex.I * u) * Complex.cos gPerp := by ring
  rw [xxzRMatrix_def, sixVertexMatrix_smul, exp_half_I_anisoMatrix,
    xxz_b_eq_of_rel hCross hSpec hf, hc]
  have hexp_half : Complex.exp (Complex.I * gPar / 2) * Complex.exp (-Complex.I * gPar) =
      Complex.exp (-Complex.I * gPar / 2) := by rw [← Complex.exp_add]; congr 1; ring
  congr 1
  · simp
  · rw [← mul_assoc, hexp_half]
  · calc Complex.exp (Complex.I * gPar / 2) *
          (Complex.I * Complex.exp (-Complex.I * gPar) * Complex.sin gPerp)
        = Complex.I * (Complex.exp (Complex.I * gPar / 2) * Complex.exp (-Complex.I * gPar)) *
            Complex.sin gPerp := by ring
      _ = Complex.I * Complex.exp (-Complex.I * gPar / 2) * Complex.sin gPerp := by rw [hexp_half]

/-- Exact exponential bridge (`-` branch):
$e^{i g_\parallel / 2} R_{\mathrm{XXZ}}(u, f) = \exp\bigl(\frac{i}{2}\mathcal{A}(g_\parallel,
-g_\perp)\bigr)$. -/
theorem xxzRMatrix_eq_exp_anisoMatrix_neg {u f gPar gPerp : ℂ}
    (hCross : SatisfiesCrossingRel u gPar gPerp) (hSpec : SatisfiesSpectralRel u f gPar gPerp)
    (hf : Complex.sinh f ≠ 0) (hg : Complex.cos gPerp ≠ 0)
    (hsign : Complex.sin u * Complex.cos gPerp = -(Complex.sinh f * Complex.sin gPerp)) :
    Complex.exp (Complex.I * gPar / 2) • xxzRMatrix u f =
      NormedSpace.exp ((Complex.I / 2) • anisoMatrix gPar (-gPerp)) :=
  xxzRMatrix_eq_exp_anisoMatrix
    (by simpa [satisfiesCrossingRel_def, Complex.cos_neg] using hCross)
    (by simpa [satisfiesSpectralRel_def, Complex.cos_neg] using hSpec)
    hf (by simpa [Complex.cos_neg] using hg)
    (by simpa [Complex.cos_neg, Complex.sin_neg, mul_neg] using hsign)

/-- Trigonometric exponential bridge (`|g_\parallel| < |g_\perp|`, $u \mapsto i\bar u$,
$f \mapsto i\bar f$). -/
theorem xxzTrigRMatrix_eq_exp_anisoMatrix {uBar fBar gPar gPerp : ℂ}
    (hCross : SatisfiesCrossingRel (Complex.I * uBar) gPar gPerp)
    (hSpec : SatisfiesSpectralRel (Complex.I * uBar) (Complex.I * fBar) gPar gPerp)
    (hf : Complex.sin fBar ≠ 0) (hg : Complex.cos gPerp ≠ 0)
    (hsign : Complex.sinh uBar * Complex.cos gPerp = Complex.sin fBar * Complex.sin gPerp) :
    Complex.exp (Complex.I * gPar / 2) • xxzTrigRMatrix uBar fBar =
      NormedSpace.exp ((Complex.I / 2) • anisoMatrix gPar gPerp) := by
  rw [xxzTrigRMatrix_def]
  have hsf : Complex.sinh (Complex.I * fBar) ≠ 0 := by
    rw [mul_comm, Complex.sinh_mul_I]; exact mul_ne_zero hf Complex.I_ne_zero
  have hsgn : Complex.sin (Complex.I * uBar) * Complex.cos gPerp =
      Complex.sinh (Complex.I * fBar) * Complex.sin gPerp := by
    rw [mul_comm Complex.I uBar, Complex.sin_mul_I, mul_comm Complex.I fBar, Complex.sinh_mul_I]
    linear_combination Complex.I * hsign
  exact xxzRMatrix_eq_exp_anisoMatrix hCross hSpec hsf hg hsgn

end Papers.arxiv_2609_34248
