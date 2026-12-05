module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Liu, Fabrice Deluzet, Chang Yang, "An
   Asymptotic-Preserving Micro--Macro Scheme for Plasma Simulations in Quasi-Neutral and
   Low-Mach-Number Regimes with Kinetic Upgrades", arXiv:2608.07197,
   https://arxiv.org/abs/2608.07197. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07197.ProjectionIdentities3D

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Equivalence of 3D Micro--Macro and Vlasov--BGK--Poisson Systems

Formalization of Proposition `prop:equivalence` (Section 2.3, `\eqref{MMd}`--`\eqref{MMp}`) of
`arXiv:2608.07197` under standard Lean axioms.

## Main declarations

- `maxwellianProjMD_dimlessKineticResidual3D_iff`
- `maxwellianProjPerpMD_dimlessKineticResidual3D_iff`
- `solvesMicroMacro3D_iff_solvesDimlessVlasovBGKPoisson3D`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07197

open KineticTransport MeasureTheory Filter Real
open scoped Matrix Topology

section Equivalence

private lemma spatialMoment_dom {gE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ} {t : ℝ} {x : Fin 3 → ℝ}
    {s : Set (Fin 3 → ℝ)} {φ b : (Fin 3 → ℝ) → ℝ} (hs : s ∈ nhds x)
    (hgm : ∀ᶠ y in nhds x, AEStronglyMeasurable (gE t y) volume)
    (hφm : AEStronglyMeasurable φ volume) (hgi : Integrable (fun w ↦ φ w * gE t x w) volume)
    (hgd : ∀ᵐ w ∂volume, ∀ y ∈ s, DifferentiableAt ℝ (fun z ↦ gE t z w) y)
    (hF'm : AEStronglyMeasurable (fun w ↦ fderiv ℝ (fun z ↦ gE t z w) x) volume)
    (hb : ∀ᵐ w ∂volume, ∀ y ∈ s, ‖φ w • fderiv ℝ (fun z ↦ gE t z w) y‖ ≤ b w)
    (hbi : Integrable b volume) (k : Fin 3) :
    Integrable (fun w ↦ φ w * spatialPartial (fun τ z ↦ gE τ z w) t x k) volume ∧
      spatialPartial (fun τ y ↦ ∫ w, φ w * gE τ y w) t x k =
        ∫ w, φ w * spatialPartial (fun τ z ↦ gE τ z w) t x k := by
  have hfderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le hs
    (hgm.mono fun _ hy ↦ hφm.mul hy) hgi (hφm.smul hF'm) hb hbi
    (hgd.mono fun w hw y hy ↦ (hw y hy).hasFDerivAt.const_mul (φ w))
  have hf : Integrable (fun w ↦ φ w • fderiv ℝ (fun z ↦ gE t z w) x) volume :=
    hbi.mono' (hφm.smul hF'm) (hb.mono fun _ hw ↦ hw x (mem_of_mem_nhds hs))
  refine ⟨by simpa [spatialPartial_apply, smul_eq_mul] using
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ))).integrable_comp hf, ?_⟩
  change HasFDerivAt (fun y ↦ ∫ w, φ w * gE t y w) _ x at hfderiv
  rw [spatialPartial_apply, hfderiv.fderiv, ContinuousLinearMap.integral_apply hf]
  simp [spatialPartial_apply, smul_eq_mul]

private lemma spatialMoment_dom1 {gE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ} {t : ℝ} {x : Fin 3 → ℝ}
    (hS : SpatialMomentDiffAt3D gE t x) (j k : Fin 3) :
    Integrable (fun w ↦ w j * spatialPartial (fun τ z ↦ gE τ z w) t x k) volume ∧
      spatialPartial (fun τ y ↦ ∫ w, w j * gE τ y w) t x k =
        ∫ w, w j * spatialPartial (fun τ z ↦ gE τ z w) t x k :=
  let ⟨_, _, _, hs, hgm, hg1, _, hgd, hF'm, hb1, b1i, _⟩ :=
    (spatialMomentDiffAt3D_iff gE t x).mp hS
  spatialMoment_dom hs hgm (continuous_apply j).aestronglyMeasurable
    (hg1 j) hgd hF'm (hb1 j) (b1i j) k

private lemma spatialMoment_dom2 {gE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ} {t : ℝ} {x : Fin 3 → ℝ}
    (hS : SpatialMomentDiffAt3D gE t x) (i j k : Fin 3) :
    Integrable (fun w ↦ w i * w j * spatialPartial (fun τ z ↦ gE τ z w) t x k) volume ∧
      spatialPartial (fun τ y ↦ ∫ w, w i * w j * gE τ y w) t x k =
        ∫ w, w i * w j * spatialPartial (fun τ z ↦ gE τ z w) t x k :=
  let ⟨_, _, _, hs, hgm, _, hg2, hgd, hF'm, _, _, hb2, b2i⟩ :=
    (spatialMomentDiffAt3D_iff gE t x).mp hS
  spatialMoment_dom hs hgm
    ((continuous_apply i : Continuous fun w : Fin 3 → ℝ ↦ w i).mul
      (continuous_apply j)).aestronglyMeasurable (hg2 i j) hgd hF'm (hb2 i j) (b2i i j) k

private lemma hasFDerivAt_cross_coord (B0 : Fin 3 → ℝ) (j : Fin 3) (w : Fin 3 → ℝ) :
    ∃ L : (Fin 3 → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun z : Fin 3 → ℝ ↦ crossProduct z B0 j) L w ∧ L (Pi.single j 1) = 0 := by
  let p := fun k : Fin 3 ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k
  have hlin : ∀ a b : Fin 3, HasFDerivAt (fun z : Fin 3 → ℝ ↦ z a * B0 b - z b * B0 a)
      (B0 b • p a - B0 a • p b) w := fun a b ↦ by
    convert ((p a).hasFDerivAt.const_mul (B0 b)).sub ((p b).hasFDerivAt.const_mul (B0 a)) using 1
    ext z; simp [p]; ring
  fin_cases j <;> simp only [cross_apply] <;> exact ⟨_, hlin _ _, by simp [p]⟩

private lemma integrable_cross_mul (B0 : Fin 3 → ℝ) (φ : (Fin 3 → ℝ) → ℝ)
    (hφ : ∀ k : Fin 3, Integrable (fun w ↦ w k * φ w) volume) (j : Fin 3) :
    Integrable (fun w ↦ crossProduct w B0 j * φ w) volume := by
  have hlin : ∀ a b : Fin 3, Integrable (fun w ↦ (w a * B0 b - w b * B0 a) * φ w) volume :=
    fun a b ↦ (((hφ a).const_mul (B0 b)).sub ((hφ b).const_mul (B0 a))).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring)
  fin_cases j <;> simp only [cross_apply] <;> exact hlin _ _

private lemma integral_vel_mul_cross_dot_velGrad {g : (Fin 3 → ℝ) → ℝ}
    (hg_diff : Differentiable ℝ g) (B0 : Fin 3 → ℝ) (i : Fin 3)
    (hg1_int : ∀ k : Fin 3, Integrable (fun w ↦ w k * g w) volume)
    (hg2_int : ∀ k : Fin 3, Integrable (fun w ↦ w i * (w k * g w)) volume)
    (hd2_int : ∀ k j : Fin 3,
      Integrable (fun w ↦ w i * (w k * fderiv ℝ g w (Pi.single j 1))) volume) :
    (∫ w, w i * dotProduct (crossProduct w B0) (fun j ↦ fderiv ℝ g w (Pi.single j 1))) =
      -(crossProduct (fun k ↦ ∫ w, w k * g w) B0 i) := by
  have hterm_int : ∀ j : Fin 3, Integrable (fun w ↦
      crossProduct w B0 j * (w i * fderiv ℝ g w (Pi.single j 1))) volume := fun j ↦
    integrable_cross_mul B0 (fun w ↦ w i * fderiv ℝ g w (Pi.single j 1))
      (fun k ↦ (hd2_int k j).congr (Eventually.of_forall fun _ ↦ by dsimp only; ring)) j
  rw [show (fun w ↦ w i * dotProduct (crossProduct w B0) (fun j ↦ fderiv ℝ g w (Pi.single j 1))) =
        fun w ↦ ∑ j, crossProduct w B0 j * (w i * fderiv ℝ g w (Pi.single j 1)) by
      funext w; simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    integral_finsetSum _ fun j _ ↦ hterm_int j]
  have hterm : ∀ j : Fin 3, (∫ w, crossProduct w B0 j * (w i * fderiv ℝ g w (Pi.single j 1))) =
      if j = i then -(∫ w, crossProduct w B0 i * g w) else 0 := fun j ↦ by
    let h : (Fin 3 → ℝ) → ℝ := fun w ↦ (w i * crossProduct w B0 j) * g w
    have hp_diff : Differentiable ℝ (fun w ↦ w i * crossProduct w B0 j) := fun w ↦
      let ⟨_, hL, _⟩ := hasFDerivAt_cross_coord B0 j w
      (differentiable_apply i w).mul hL.differentiableAt
    have hh_int : Integrable h volume :=
      (integrable_cross_mul B0 (fun w ↦ w i * g w)
        (fun k ↦ (hg2_int k).congr (Eventually.of_forall fun _ ↦ by dsimp only; ring)) j).congr
        (Eventually.of_forall fun _ ↦ by dsimp only [h]; ring)
    have hfderiv : ∀ w, fderiv ℝ h w (Pi.single j 1) =
        (if j = i then crossProduct w B0 i * g w else 0) +
          crossProduct w B0 j * (w i * fderiv ℝ g w (Pi.single j 1)) := fun w ↦ by
      obtain ⟨L, hL, hL0⟩ := hasFDerivAt_cross_coord B0 j w
      have hprod := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt
        (x := w)).fun_mul hL).fun_mul (hg_diff w).hasFDerivAt
      change HasFDerivAt h _ w at hprod; rw [hprod.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        Pi.single_apply, hL0, mul_zero]; by_cases hji : j = i <;> simp [hji, Ne.symm] <;> ring
    have h1_int : Integrable (fun w ↦ if j = i then crossProduct w B0 i * g w else 0) volume := by
      by_cases hji : j = i; · subst hji; simpa using integrable_cross_mul B0 g hg1_int j
      · simp [hji]
    have hz := integral_velPartial_eq_zero (hp_diff.mul hg_diff) hh_int j
      ((h1_int.add (hterm_int j)).congr (Eventually.of_forall fun w ↦ (hfderiv w).symm))
    change (∫ w, fderiv ℝ h w (Pi.single j 1)) = 0 at hz
    simp_rw [hfderiv] at hz; rw [integral_add h1_int (hterm_int j)] at hz
    by_cases hji : j = i
    · subst hji; simp only [ite_true] at hz ⊢; linarith
    · simp only [hji, ite_false, integral_zero, zero_add] at hz ⊢; exact hz
  have hcm : (∫ w, crossProduct w B0 i * g w) = crossProduct (fun k ↦ ∫ w, w k * g w) B0 i := by
    have hlin : ∀ a b : Fin 3, (∫ w, (w a * B0 b - w b * B0 a) * g w) =
        (∫ w, w a * g w) * B0 b - (∫ w, w b * g w) * B0 a := fun a b ↦ by
      rw [show (fun w ↦ (w a * B0 b - w b * B0 a) * g w) =
          fun w ↦ B0 b * (w a * g w) - B0 a * (w b * g w) by funext w; ring,
        integral_sub ((hg1_int a).const_mul _) ((hg1_int b).const_mul _),
        integral_const_mul, integral_const_mul]; ring
    fin_cases i <;> simp [cross_apply, hlin]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hcm]

private lemma maxwellianProjMD_sum {d : ℕ} {ι : Type*} (s : Finset ι) (M T n : ℝ)
    (u : Fin d → ℝ) (F : ι → (Fin d → ℝ) → ℝ) (h0 : ∀ i ∈ s, Integrable (F i) volume)
    (h1 : ∀ i ∈ s, ∀ j : Fin d, Integrable (fun w ↦ w j * F i w) volume) (v : Fin d → ℝ) :
    maxwellianProjMD d M T n u (fun w ↦ ∑ i ∈ s, F i w) v =
      ∑ i ∈ s, maxwellianProjMD d M T n u (F i) v := by
  have hsub : ∀ j, (∫ w, (w j - M * u j) * ∑ i ∈ s, F i w) =
      ∑ i ∈ s, ∫ w, (w j - M * u j) * F i w := fun j ↦ by
    simp_rw [Finset.mul_sum]
    exact integral_finsetSum s fun i hi ↦ ((h1 i hi j).sub ((h0 i hi).const_mul (M * u j))).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring)
  simp_rw [maxwellianProjMD_apply]
  rw [integral_finsetSum s h0]
  simp_rw [hsub, dotProduct, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

private lemma residual_analysis {M eta OmegaE kappa T0 : ℝ}
    {nE phi nuEE : ℝ → (Fin 3 → ℝ) → ℝ} {uE B : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ}
    {gE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ} {t : ℝ} {x : Fin 3 → ℝ}
    (hT : 0 < T0) (hn0 : nE t x ≠ 0) (hg : HasZeroMoments3D gE)
    (hnt : DifferentiableAt ℝ (fun τ ↦ nE τ x) t)
    (hut : ∀ i : Fin 3, DifferentiableAt ℝ (fun τ ↦ uE τ x i) t)
    (hnx : DifferentiableAt ℝ (fun y ↦ nE t y) x)
    (hux : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ uE t y i) x)
    (hgt : ∀ w : Fin 3 → ℝ, DifferentiableAt ℝ (fun τ ↦ gE τ x w) t)
    (hgx : ∀ w : Fin 3 → ℝ, DifferentiableAt ℝ (fun y ↦ gE t y w) x)
    (hgv : Differentiable ℝ (gE t x))
    (hTg : TimeMomentDiffAt3D gE t x) (hSg : SpatialMomentDiffAt3D gE t x)
    (hgv0 : ∀ j : Fin 3, Integrable (fun w ↦ velPartial gE t x w j) volume)
    (hgv1 : ∀ k j : Fin 3, Integrable (fun w ↦ w k * velPartial gE t x w j) volume)
    (hgv2 : ∀ i k j : Fin 3, Integrable (fun w ↦ w i * (w k * velPartial gE t x w j)) volume) :
    let me := fun τ y z ↦ dimlessMaxwellian 3 M T0 (nE τ y) (uE τ y) z
    let fE := fun τ y z ↦ me τ y z + gE τ y z
    let E := -(spatialGrad phi t x)
    let transM := fun w ↦ dotProduct w (spatialGrad (fun τ y ↦ me τ y w) t x) -
      OmegaE * M * dotProduct (crossProduct w (B t x)) (velGrad me t x w)
    let transG := fun w ↦ dotProduct w (spatialGrad (fun τ y ↦ gE τ y w) t x) -
      OmegaE * M * dotProduct (crossProduct w (B t x)) (velGrad gE t x w)
    let R := dimlessKineticResidual3D M eta OmegaE kappa fE nE uE T0 phi B nuEE t x
    Integrable R volume ∧ (∀ k : Fin 3, Integrable (fun w ↦ w k * R w) volume) ∧
      ((∫ w, R w) =
        M * (deriv (fun τ ↦ nE τ x) t + spatialDiv (fun τ y j ↦ nE τ y * uE τ y j) t x)) ∧
      (∀ i : Fin 3, (∫ w, w i * R w) =
        M ^ 2 * (deriv (fun τ ↦ nE τ x * uE τ x i) t +
          tensorDiv (fun τ y a b ↦ nE τ y * uE τ y a * uE τ y b) t x i) +
          T0 * spatialPartial nE t x i - eta * nE t x * spatialPartial phi t x i +
          OmegaE * M ^ 2 * nE t x * crossProduct (uE t x) (B t x) i +
          tensorDiv (fun τ y a b ↦ ∫ v : Fin 3 → ℝ, v a * v b * gE τ y v) t x i) ∧
      (∀ v, maxwellianProjPerpMD 3 M T0 (nE t x) (uE t x) R v =
        M * deriv (fun τ ↦ gE τ x v) t +
          maxwellianProjPerpMD 3 M T0 (nE t x) (uE t x) transG v -
          eta * dotProduct E (velGrad gE t x v) + (M / kappa) * nuEE t x * gE t x v +
          maxwellianProjPerpMD 3 M T0 (nE t x) (uE t x) transM v) := by
  intro me fE E transM transG R
  have ⟨_, _, _, _, _, hg0_int, _, _, _, _, hg1_int, _⟩ := (timeMomentDiffAt3D_iff gE t x).mp hTg
  have ⟨_, _, _, _, _, _, hg2_int, _⟩ := (spatialMomentDiffAt3D_iff gE t x).mp hSg
  have ⟨hgt0, hgt1, hgtz0, hgtz1⟩ := timeMoment_zero hg hTg
  have hme_diff : Differentiable ℝ (me t x) := fun w ↦
    (hasFDerivAt_dimlessMaxwellian_vel M hT.ne' (nE t x) (uE t x) w).differentiableAt
  have hme_lin : me t x = maxwellianBasisComb M T0 (nE t x) (uE t x) (nE t x) 0 := funext fun w ↦ by
    simp [me, maxwellianBasisComb_apply, dimlessMaxwellian_apply]
  have hme_m := maxwellianBasisComb_moments M hT (nE t x) (uE t x) (nE t x) 0
  have hme_int : Integrable (me t x) volume := hme_lin ▸ hme_m.1
  have hme1_int : ∀ k, Integrable (fun w ↦ w k * me t x w) volume := fun k ↦
    by simpa only [← hme_lin] using hme_m.2.1 k
  have hme2_int : ∀ i k, Integrable (fun w ↦ w i * w k * me t x w) volume := fun i k ↦
    by simpa only [← hme_lin] using hme_m.2.2.1 i k
  have hme_dv : (∀ j, Integrable (fun w ↦ velPartial me t x w j) volume) ∧
      (∀ k j, Integrable (fun w ↦ w k * velPartial me t x w j) volume) ∧
      (∀ i k j, Integrable (fun w ↦ w i * (w k * velPartial me t x w j)) volume) := by
    have hEq : ∀ j w, velPartial me t x w j =
        maxwellianBasisComb M T0 (nE t x) (uE t x) 0 (fun a ↦ if a = j then -1 / T0 else 0) w :=
      fun j w ↦ by
        rw [velPartial_dimlessMaxwellian M hT.ne' nE uE, maxwellianBasisComb_apply]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_mul, zero_mul, zero_add]
        ring
    refine ⟨fun j ↦ (maxwellianBasisComb_moments M hT (nE t x) (uE t x) _ _).1.congr
        (Eventually.of_forall fun w ↦ (hEq j w).symm),
      fun k j ↦ ((maxwellianBasisComb_moments M hT (nE t x) (uE t x) _ _).2.1 k).congr
        (Eventually.of_forall fun w ↦ by dsimp only; rw [hEq j w]),
      fun i k j ↦ ((maxwellianBasisComb_moments M hT (nE t x) (uE t x) _ _).2.2.1 i k).congr
        (Eventually.of_forall fun w ↦ by dsimp only; rw [hEq j w]; ring)⟩
  have hdtM_eq : ∀ w, deriv (fun τ ↦ me τ x w) t = maxwellianBasisComb M T0 (nE t x) (uE t x)
      (deriv (fun τ ↦ nE τ x) t) (fun i ↦ M * deriv (fun τ ↦ uE τ x i) t / T0) w := fun w ↦
    (hasDerivAt_dimlessMaxwellian_param M hT.ne' hnt.hasDerivAt
      (fun i ↦ (hut i).hasDerivAt) w).deriv
  have hdtM := maxwellianBasisComb_moments (d := 3) M hT (nE t x) (uE t x)
    (deriv (fun τ ↦ nE τ x) t) (fun i ↦ M * deriv (fun τ ↦ uE τ x i) t / T0)
  have hspM : ∀ j : Fin 3, _ := fun j ↦ maxwellianBasisComb_moments (d := 3) M hT (nE t x) (uE t x)
    (spatialPartial nE t x j) (fun a ↦ M * spatialPartial (fun τ y ↦ uE τ y a) t x j / T0)
  have hspM1 : ∀ j, Integrable (fun w ↦ w j * spatialPartial (fun τ y ↦ me τ y w) t x j) volume :=
    fun j ↦ ((hspM j).2.1 j).congr (Eventually.of_forall fun w ↦ by
      dsimp only [me]; rw [spatialPartial_dimlessMaxwellian M hT.ne' hnx hux])
  have hspM2 : ∀ k j, Integrable
      (fun w ↦ w k * w j * spatialPartial (fun τ y ↦ me τ y w) t x j) volume := fun k j ↦
    ((hspM j).2.2.1 k j).congr (Eventually.of_forall fun w ↦ by
      dsimp only [me]; rw [spatialPartial_dimlessMaxwellian M hT.ne' hnx hux])
  have htr : ∀ {F : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ},
      (∀ j, Integrable (fun w ↦ w j * spatialPartial (fun τ y ↦ F τ y w) t x j) volume) →
      (∀ k j, Integrable (fun w ↦ w k * w j * spatialPartial (fun τ y ↦ F τ y w) t x j) volume) →
      (∀ k j, Integrable (fun w ↦ w k * velPartial F t x w j) volume) →
      (∀ i k j, Integrable (fun w ↦ w i * (w k * velPartial F t x w j)) volume) →
      Integrable (fun w ↦ dotProduct w (spatialGrad (fun τ y ↦ F τ y w) t x)) volume ∧
      Integrable (fun w ↦ dotProduct (crossProduct w (B t x)) (velGrad F t x w)) volume ∧
      (∀ k, Integrable (fun w ↦ w k * dotProduct w (spatialGrad (fun τ y ↦ F τ y w) t x))
        volume) ∧
      (∀ k, Integrable (fun w ↦ w k * dotProduct (crossProduct w (B t x)) (velGrad F t x w))
        volume) ∧
      Integrable (fun w ↦ dotProduct w (spatialGrad (fun τ y ↦ F τ y w) t x) -
        OmegaE * M * dotProduct (crossProduct w (B t x)) (velGrad F t x w)) volume ∧
      (∀ k, Integrable (fun w ↦ w k * (dotProduct w (spatialGrad (fun τ y ↦ F τ y w) t x) -
        OmegaE * M * dotProduct (crossProduct w (B t x)) (velGrad F t x w))) volume) :=
    fun {F} hx0 hx1 hv1 hv2 ↦ by
      have hs0 : Integrable (fun w ↦ dotProduct w (spatialGrad (fun τ y ↦ F τ y w) t x))
          volume := by
        simp only [dotProduct, spatialGrad_apply]; exact integrable_finsetSum _ fun j _ ↦ hx0 j
      have hl0 : Integrable (fun w ↦ dotProduct (crossProduct w (B t x)) (velGrad F t x w))
          volume := by
        simp only [dotProduct, velGrad_apply]
        exact integrable_finsetSum _ fun j _ ↦ integrable_cross_mul (B t x) _ (fun k ↦ hv1 k j) j
      have hs1 : ∀ k, Integrable
          (fun w ↦ w k * dotProduct w (spatialGrad (fun τ y ↦ F τ y w) t x)) volume := fun k ↦ by
        simp only [dotProduct, spatialGrad_apply, Finset.mul_sum]
        exact integrable_finsetSum _ fun j _ ↦
          (hx1 k j).congr (Eventually.of_forall fun _ ↦ by dsimp only; ring)
      have hl1 : ∀ k, Integrable
          (fun w ↦ w k * dotProduct (crossProduct w (B t x)) (velGrad F t x w))
          volume := fun k ↦ by
        simp only [dotProduct, velGrad_apply, Finset.mul_sum]
        exact integrable_finsetSum _ fun j _ ↦ (integrable_cross_mul (B t x)
          (fun w ↦ w k * velPartial F t x w j) (fun r ↦ (hv2 k r j).congr
            (Eventually.of_forall fun _ ↦ by dsimp only; ring)) j).congr
          (Eventually.of_forall fun _ ↦ by dsimp only; ring)
      exact ⟨hs0, hl0, hs1, hl1, hs0.sub (hl0.const_mul (OmegaE * M)), fun k ↦
        ((hs1 k).sub ((hl1 k).const_mul (OmegaE * M))).congr
          (Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring)⟩
  have ⟨hsM0, hlM0, hsM1, hlM1, htrM0, htrM1⟩ := htr hspM1 hspM2 hme_dv.2.1 hme_dv.2.2
  have ⟨hsG0, hlG0, hsG1, hlG1, htrG0, htrG1⟩ := htr (fun j ↦ (spatialMoment_dom1 hSg j j).1)
    (fun k j ↦ (spatialMoment_dom2 hSg k j j).1) hgv1 hgv2
  let tDtM := fun w ↦ M * deriv (fun τ ↦ me τ x w) t
  let tDtG := fun w ↦ M * deriv (fun τ ↦ gE τ x w) t
  let tElM := fun w ↦ ∑ j : Fin 3, (-eta * E j) * velPartial me t x w j
  let tElG := fun w ↦ ∑ j : Fin 3, (-eta * E j) * velPartial gE t x w j
  let tCol := fun w ↦ ((M / kappa) * nuEE t x) * gE t x w
  have hR_eq : ∀ w, R w = tDtM w + tDtG w + transM w + transG w + tElM w + tElG w + tCol w :=
    fun w ↦ by
      have hmt := (hasDerivAt_dimlessMaxwellian_param M hT.ne' hnt.hasDerivAt
        (fun i ↦ (hut i).hasDerivAt) w).differentiableAt
      have hmx := (hasFDerivAt_dimlessMaxwellian_param M hT.ne' hnx.hasFDerivAt
        (fun i ↦ (hux i).hasFDerivAt) w).differentiableAt
      have hdt : deriv (fun τ ↦ fE τ x w) t = deriv (fun τ ↦ me τ x w) t +
          deriv (fun τ ↦ gE τ x w) t := (hmt.hasDerivAt.add (hgt w).hasDerivAt).deriv
      have hgx' : spatialGrad (fun τ y ↦ fE τ y w) t x =
          spatialGrad (fun τ y ↦ me τ y w) t x + spatialGrad (fun τ y ↦ gE τ y w) t x := by
        ext j; simp only [spatialGrad_apply, spatialPartial_apply, Pi.add_apply]
        rw [show (fun y ↦ fE t y w) = fun y ↦ me t y w + gE t y w from rfl,
          (hmx.hasFDerivAt.fun_add (hgx w).hasFDerivAt).fderiv, _root_.add_apply]
      have hgv' : velGrad fE t x w = velGrad me t x w + velGrad gE t x w := by
        ext j; simp only [velGrad_apply, velPartial_apply, Pi.add_apply]
        rw [show (fun z ↦ fE t x z) = fun z ↦ me t x z + gE t x z from rfl,
          ((hme_diff w).hasFDerivAt.fun_add (hgv w).hasFDerivAt).fderiv, _root_.add_apply]
      dsimp only [R]; rw [dimlessKineticResidual3D_apply, hdt, hgx', hgv', dotProduct_add,
        dotProduct_add, dotProduct_add]
      simp only [tDtM, tDtG, transM, transG, tElM, tElG, tCol, fE, me, E, dotProduct,
        velGrad_apply, Fin.sum_univ_three]; ring
  have iDtM0 : Integrable tDtM volume :=
    (hdtM.1.const_mul M).congr (Eventually.of_forall fun w ↦ by dsimp only [tDtM]; rw [hdtM_eq w])
  have iDtG0 : Integrable tDtG volume := hgt0.const_mul M
  have iElM0 : Integrable tElM volume := integrable_finsetSum _ fun j _ ↦ (hme_dv.1 j).const_mul _
  have iElG0 : Integrable tElG volume := integrable_finsetSum _ fun j _ ↦ (hgv0 j).const_mul _
  have iCol0 : Integrable tCol volume := hg0_int.const_mul _
  have iDtM1 : ∀ k, Integrable (fun w ↦ w k * tDtM w) volume := fun k ↦
    ((hdtM.2.1 k).const_mul M).congr (Eventually.of_forall fun w ↦ by
      dsimp only [tDtM]; rw [hdtM_eq w]; ring)
  have iDtG1 : ∀ k, Integrable (fun w ↦ w k * tDtG w) volume := fun k ↦
    ((hgt1 k).const_mul M).congr (Eventually.of_forall fun _ ↦ by dsimp only [tDtG]; ring)
  have iElM1 : ∀ k, Integrable (fun w ↦ w k * tElM w) volume := fun k ↦ by
    simp_rw [tElM, Finset.mul_sum]; exact integrable_finsetSum _ fun j _ ↦
      ((hme_dv.2.1 k j).const_mul (-eta * E j)).congr (Eventually.of_forall fun _ ↦ by
        dsimp only; ring)
  have iElG1 : ∀ k, Integrable (fun w ↦ w k * tElG w) volume := fun k ↦ by
    simp_rw [tElG, Finset.mul_sum]; exact integrable_finsetSum _ fun j _ ↦
      ((hgv1 k j).const_mul (-eta * E j)).congr (Eventually.of_forall fun _ ↦ by
        dsimp only; ring)
  have iCol1 : ∀ k, Integrable (fun w ↦ w k * tCol w) volume := fun k ↦
    ((hg1_int k).const_mul ((M / kappa) * nuEE t x)).congr (Eventually.of_forall fun _ ↦ by
      dsimp only [tCol]; ring)
  let pieces : Fin 7 → (Fin 3 → ℝ) → ℝ := ![tDtM, tDtG, transM, transG, tElM, tElG, tCol]
  have hp0I : ∀ a : Fin 7, Integrable (pieces a) volume := fun a ↦ by
    fin_cases a <;> [exact iDtM0; exact iDtG0; exact htrM0; exact htrG0;
      exact iElM0; exact iElG0; exact iCol0]
  have hp1I : ∀ a : Fin 7, ∀ k : Fin 3, Integrable (fun w ↦ w k * pieces a w) volume :=
    fun a k ↦ by fin_cases a <;> [exact iDtM1 k; exact iDtG1 k; exact htrM1 k;
      exact htrG1 k; exact iElM1 k; exact iElG1 k; exact iCol1 k]
  have hR_sum : ∀ w, R w = ∑ a : Fin 7, pieces a w := fun w ↦ by
    simp only [Fin.sum_univ_seven, pieces, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; exact hR_eq w
  have hR0 : Integrable R volume :=
    (integrable_finsetSum Finset.univ fun a _ ↦ hp0I a).congr (Eventually.of_forall fun w ↦ by
      simpa using (hR_sum w).symm)
  have hR1 : ∀ k, Integrable (fun w ↦ w k * R w) volume := fun k ↦
    (integrable_finsetSum Finset.univ fun a _ ↦ hp1I a k).congr (Eventually.of_forall fun w ↦ by
      simpa only [Finset.sum_apply, Finset.mul_sum] using congrArg (w k * ·) (hR_sum w).symm)
  have hEl_z0 : ∀ {g : (Fin 3 → ℝ) → ℝ}, Differentiable ℝ g → Integrable g volume →
      (∀ j, Integrable (fun w ↦ fderiv ℝ g w (Pi.single j 1)) volume) →
      (∫ w, ∑ j : Fin 3, (-eta * E j) * fderiv ℝ g w (Pi.single j 1)) = 0 := fun hgD hgI hdI ↦ by
    rw [integral_finsetSum _ fun j _ ↦ (hdI j).const_mul (-eta * E j)]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [integral_const_mul, integral_velPartial_eq_zero hgD hgI j (hdI j), mul_zero]
  have hEl_m1 : ∀ {g : (Fin 3 → ℝ) → ℝ} (i : Fin 3), Differentiable ℝ g → Integrable g volume →
      Integrable (fun w ↦ w i * g w) volume →
      (∀ j, Integrable (fun w ↦ w i * fderiv ℝ g w (Pi.single j 1)) volume) →
      (∫ w, w i * ∑ j : Fin 3, (-eta * E j) * fderiv ℝ g w (Pi.single j 1)) =
        eta * E i * ∫ w, g w := fun {g} i hgD hgI hg1 hd1 ↦ by
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ fun j _ ↦ ((hd1 j).const_mul (-eta * E j)).congr
      (Eventually.of_forall fun _ ↦ by dsimp only; ring)]
    simp_rw [show ∀ j w, w i * ((-eta * E j) * fderiv ℝ g w (Pi.single j 1)) =
        (-eta * E j) * (w i * fderiv ℝ g w (Pi.single j 1)) from fun _ _ ↦ by ring,
      integral_const_mul, integral_vel_mul_velPartial_eq hgD hgI i _ hg1 (hd1 _)]
    simp
  have hLz0 : ∀ {g : (Fin 3 → ℝ) → ℝ}, Differentiable ℝ g →
      (∀ k, Integrable (fun w ↦ w k * g w) volume) →
      (∀ k j, Integrable (fun w ↦ w k * fderiv ℝ g w (Pi.single j 1)) volume) →
      (∫ w, dotProduct (crossProduct w (B t x)) (fun j ↦ fderiv ℝ g w (Pi.single j 1))) = 0 :=
    fun {g} hgD hg1 hd1 ↦ by
      simp only [dotProduct]
      rw [integral_finsetSum _ fun j _ ↦ integrable_cross_mul (B t x) _ (fun k ↦ hd1 k j) j]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hd : Differentiable ℝ (fun w ↦ crossProduct w (B t x) j * g w) := fun w ↦
        let ⟨_, hL, _⟩ := hasFDerivAt_cross_coord (B t x) j w; hL.differentiableAt.mul (hgD w)
      have hfderiv : ∀ w, fderiv ℝ (fun z ↦ crossProduct z (B t x) j * g z) w (Pi.single j 1) =
          crossProduct w (B t x) j * fderiv ℝ g w (Pi.single j 1) := fun w ↦ by
        obtain ⟨L, hL, hL0⟩ := hasFDerivAt_cross_coord (B t x) j w
        rw [(hL.fun_mul (hgD w).hasFDerivAt).fderiv]; simp [hL0]
      simpa [hfderiv] using integral_velPartial_eq_zero hd
        (integrable_cross_mul (B t x) g hg1 j) j
        (by simpa [hfderiv] using integrable_cross_mul (B t x) _ (fun k ↦ hd1 k j) j)
  refine ⟨hR0, hR1, ?_, fun i ↦ ?_, fun v ↦ ?_⟩
  · have h6 : ∫ w, R w = (∫ w, tDtM w) + (∫ w, tDtG w) + (∫ w, transM w) + (∫ w, transG w) +
        (∫ w, tElM w) + (∫ w, tElG w) + ∫ w, tCol w := by
      rw [show R = fun w ↦ ∑ a : Fin 7, pieces a w from funext hR_sum,
        integral_finsetSum _ fun a _ ↦ hp0I a, Fin.sum_univ_seven]
      simp only [pieces, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have i0 : ∫ w, tDtM w = M * deriv (fun τ ↦ nE τ x) t := by
      rw [integral_const_mul, show (fun w ↦ deriv (fun τ ↦ me τ x w) t) = _ from funext hdtM_eq,
        hdtM.2.2.2.1]
    have i2 : ∫ w, transM w = M * spatialDiv (fun τ y j ↦ nE τ y * uE τ y j) t x := by
      have hs : ∫ w, dotProduct w (spatialGrad (fun τ y ↦ me τ y w) t x) =
          M * spatialDiv (fun τ y j ↦ nE τ y * uE τ y j) t x := by
        simp only [dotProduct, spatialGrad_apply, spatialDiv_apply, me,
          spatialPartial_dimlessMaxwellian M hT.ne' hnx hux]
        rw [integral_finsetSum _ fun j _ ↦
          (maxwellianBasisComb_moments M hT (nE t x) (uE t x) _ _).2.1 j, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [(maxwellianBasisComb_moments M hT (nE t x) (uE t x) _ _).2.2.2.2.2.1 j]
        simp only [spatialPartial_apply, (hnx.hasFDerivAt.fun_mul (hux j).hasFDerivAt).fderiv,
          _root_.add_apply, _root_.smul_apply, smul_eq_mul]; field_simp [hT.ne']
      have hLzM : ∫ w, dotProduct (crossProduct w (B t x)) (velGrad me t x w) = 0 := by
        simpa only [velGrad_def, velPartial_apply] using
          hLz0 hme_diff hme1_int (fun k j ↦ by simpa [velPartial_apply] using hme_dv.2.1 k j)
      rw [show transM = fun w ↦ dotProduct w (spatialGrad (fun τ y ↦ me τ y w) t x) -
            (OmegaE * M) * dotProduct (crossProduct w (B t x)) (velGrad me t x w) from rfl,
        integral_sub hsM0 (hlM0.const_mul _), hs, integral_const_mul, hLzM, mul_zero, sub_zero]
    have i3 : ∫ w, transG w = 0 := by
      have hsz : ∫ w, dotProduct w (spatialGrad (fun τ y ↦ gE τ y w) t x) = 0 := by
        simp only [dotProduct, spatialGrad_apply]
        rw [integral_finsetSum _ fun j _ ↦ (spatialMoment_dom1 hSg j j).1]
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [← (spatialMoment_dom1 hSg j j).2]
          simp [spatialPartial_apply, show (fun y ↦ ∫ w, w j * gE t y w) = fun _ ↦ 0 from
            funext fun y ↦ ((hasZeroMoments3D_iff gE).mp hg).2 t y j]
      have hLzG : ∫ w, dotProduct (crossProduct w (B t x)) (velGrad gE t x w) = 0 := by
        simpa only [velGrad_def, velPartial_apply] using
          hLz0 hgv hg1_int (fun k j ↦ by simpa [velPartial_apply] using hgv1 k j)
      rw [show transG = fun w ↦ dotProduct w (spatialGrad (fun τ y ↦ gE τ y w) t x) -
            (OmegaE * M) * dotProduct (crossProduct w (B t x)) (velGrad gE t x w) from rfl,
        integral_sub hsG0 (hlG0.const_mul _), hsz, integral_const_mul, hLzG, mul_zero, sub_zero]
    have i4 : ∫ w, tElM w = 0 := by
      simpa only [tElM, velPartial_apply] using hEl_z0 hme_diff hme_int
        (fun j ↦ by simpa [velPartial_apply] using hme_dv.1 j)
    have i5 : ∫ w, tElG w = 0 := by
      simpa only [tElG, velPartial_apply] using hEl_z0 hgv hg0_int
        (fun j ↦ by simpa [velPartial_apply] using hgv0 j)
    rw [h6, i0, integral_const_mul, hgtz0, mul_zero, i2, i3, i4, i5, integral_const_mul,
      ((hasZeroMoments3D_iff gE).mp hg).1 t x, mul_zero]; ring
  · have hsum : ∫ w, w i * R w = (∫ w, w i * tDtM w) + (∫ w, w i * tDtG w) +
        (∫ w, w i * transM w) + (∫ w, w i * transG w) + (∫ w, w i * tElM w) +
        (∫ w, w i * tElG w) + ∫ w, w i * tCol w := by
      rw [show (fun w ↦ w i * R w) = fun w ↦ ∑ a : Fin 7, w i * pieces a w from funext fun w ↦ by
          rw [hR_sum w, Finset.mul_sum],
        integral_finsetSum _ fun a _ ↦ hp1I a i, Fin.sum_univ_seven]
      simp only [pieces, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have i0 : ∫ w, w i * tDtM w = M ^ 2 * deriv (fun τ ↦ nE τ x * uE τ x i) t := by
      rw [show (fun w ↦ w i * tDtM w) = fun w ↦ M * (w i * maxwellianBasisComb M T0 (nE t x)
          (uE t x) (deriv (fun τ ↦ nE τ x) t) (fun j ↦ M * deriv (fun τ ↦ uE τ x j) t / T0) w) from
        funext fun w ↦ by dsimp only [tDtM]; rw [hdtM_eq w]; ring,
        integral_const_mul, hdtM.2.2.2.2.2.1 i, (hnt.hasDerivAt.fun_mul (hut i).hasDerivAt).deriv]
      field_simp [hT.ne']; ring
    have i1 : ∫ w, w i * tDtG w = 0 := by
      rw [show (fun w ↦ w i * tDtG w) = fun w ↦ M * (w i * deriv (fun τ ↦ gE τ x w) t) by
        funext w; dsimp only [tDtG]; ring, integral_const_mul, hgtz1 i, mul_zero]
    have i2 : ∫ w, w i * transM w =
        M ^ 2 * tensorDiv (fun τ y a b ↦ nE τ y * uE τ y a * uE τ y b) t x i +
          T0 * spatialPartial nE t x i +
          OmegaE * M ^ 2 * nE t x * crossProduct (uE t x) (B t x) i := by
      have hs : ∫ w, w i * dotProduct w (spatialGrad (fun τ y ↦ me τ y w) t x) =
          M ^ 2 * tensorDiv (fun τ y a b ↦ nE τ y * uE τ y a * uE τ y b) t x i +
            T0 * spatialPartial nE t x i := by
        rw [show (fun w ↦ w i * dotProduct w (spatialGrad (fun τ y ↦ me τ y w) t x)) = fun w ↦
            ∑ j, w i * w j * spatialPartial (fun τ y ↦ me τ y w) t x j by
          funext w; simp only [dotProduct, spatialGrad_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring]
        simp_rw [show ∀ j w, spatialPartial (fun τ y ↦ me τ y w) t x j =
            maxwellianBasisComb M T0 (nE t x) (uE t x) (spatialPartial nE t x j)
              (fun a ↦ M * spatialPartial (fun τ y ↦ uE τ y a) t x j / T0) w from
          fun j w ↦ spatialPartial_dimlessMaxwellian M hT.ne' hnx hux w j]
        rw [integral_finsetSum _ fun j _ ↦ (hspM j).2.2.1 i j]
        have hterm : ∀ j : Fin 3, (∫ w, w i * w j * maxwellianBasisComb M T0 (nE t x) (uE t x)
              (spatialPartial nE t x j)
              (fun a ↦ M * spatialPartial (fun τ y ↦ uE τ y a) t x j / T0) w) =
            M ^ 2 * spatialPartial (fun τ y ↦ nE τ y * uE τ y i * uE τ y j) t x j +
              if i = j then T0 * spatialPartial nE t x j else 0 := fun j ↦ by
          rw [(hspM j).2.2.2.2.2.2 i j]
          simp only [spatialPartial_apply,
            ((hnx.hasFDerivAt.fun_mul (hux i).hasFDerivAt).fun_mul (hux j).hasFDerivAt).fderiv,
            _root_.add_apply, _root_.smul_apply, smul_eq_mul]
          split_ifs <;> field_simp [hT.ne'] <;> ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true, tensorDiv_apply]
      have hL : ∫ w, w i * dotProduct (crossProduct w (B t x)) (velGrad me t x w) =
          -((M * nE t x) * crossProduct (uE t x) (B t x) i) := by
        rw [show (∫ w, w i * dotProduct (crossProduct w (B t x)) (velGrad me t x w)) =
            -(crossProduct (fun k ↦ ∫ w, w k * me t x w) (B t x) i) by
          simpa only [velGrad_def, velPartial_apply] using
            integral_vel_mul_cross_dot_velGrad hme_diff (B t x) i hme1_int
              (fun k ↦ (hme2_int i k).congr
                (Eventually.of_forall fun _ ↦ by dsimp only; ring))
              (fun k j ↦ by simpa [velPartial_apply] using hme_dv.2.2 i k j),
          show (fun k ↦ ∫ w, w k * me t x w) = (M * nE t x) • uE t x by
            ext k; simp only [me, Pi.smul_apply, smul_eq_mul,
              integral_vel_mul_dimlessMaxwellian_eq M hT]]
        fin_cases i <;> simp [cross_apply, Pi.smul_apply, smul_eq_mul]
      rw [show (fun w ↦ w i * transM w) = fun w ↦
            w i * dotProduct w (spatialGrad (fun τ y ↦ me τ y w) t x) -
              (OmegaE * M) * (w i * dotProduct (crossProduct w (B t x)) (velGrad me t x w)) by
          funext w; dsimp only [transM]; ring,
        integral_sub (hsM1 i) ((hlM1 i).const_mul _), hs, integral_const_mul, hL]; ring
    have i3 : ∫ w, w i * transG w =
        tensorDiv (fun τ y a b ↦ ∫ v : Fin 3 → ℝ, v a * v b * gE τ y v) t x i := by
      have hs : ∫ w, w i * dotProduct w (spatialGrad (fun τ y ↦ gE τ y w) t x) =
          tensorDiv (fun τ y a b ↦ ∫ v : Fin 3 → ℝ, v a * v b * gE τ y v) t x i := by
        simp only [dotProduct, spatialGrad_apply, tensorDiv_apply, Finset.mul_sum]
        rw [integral_finsetSum _ fun j _ ↦ (spatialMoment_dom2 hSg i j j).1.congr
          (Eventually.of_forall fun _ ↦ by dsimp only; ring)]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [(spatialMoment_dom2 hSg i j j).2]; congr 1; funext w; ring
      have hL : ∫ w, w i * dotProduct (crossProduct w (B t x)) (velGrad gE t x w) = 0 := by
        rw [show (∫ w, w i * dotProduct (crossProduct w (B t x)) (velGrad gE t x w)) =
            -(crossProduct (fun k ↦ ∫ w, w k * gE t x w) (B t x) i) by
          simpa only [velGrad_def, velPartial_apply] using
            integral_vel_mul_cross_dot_velGrad hgv (B t x) i hg1_int
              (fun k ↦ (hg2_int i k).congr (Eventually.of_forall fun _ ↦ by dsimp only; ring))
              (fun k j ↦ by simpa [velPartial_apply] using hgv2 i k j),
          show (fun k ↦ ∫ w, w k * gE t x w) = 0 from
            funext fun k ↦ ((hasZeroMoments3D_iff gE).mp hg).2 t x k]; simp
      rw [show (fun w ↦ w i * transG w) = fun w ↦
            w i * dotProduct w (spatialGrad (fun τ y ↦ gE τ y w) t x) -
              (OmegaE * M) * (w i * dotProduct (crossProduct w (B t x)) (velGrad gE t x w)) by
          funext w; dsimp only [transG]; ring,
        integral_sub (hsG1 i) ((hlG1 i).const_mul _), hs, integral_const_mul, hL]; ring
    have i4 : ∫ w, w i * tElM w = -(eta * nE t x * spatialPartial phi t x i) := by
      have h := hEl_m1 i hme_diff hme_int (hme1_int i)
        (fun j ↦ by simpa [velPartial_apply] using hme_dv.2.1 i j)
      dsimp only [me] at h; rw [integral_dimlessMaxwellian_eq M hT] at h
      simp only [tElM, velPartial_apply] at h ⊢
      rw [h]; simp only [E, spatialGrad_apply, Pi.neg_apply]; ring
    have i5 : ∫ w, w i * tElG w = 0 := by
      simpa only [tElG, velPartial_apply, ((hasZeroMoments3D_iff gE).mp hg).1 t x, mul_zero]
        using hEl_m1 i hgv hg0_int (hg1_int i)
          (fun j ↦ by simpa [velPartial_apply] using hgv1 i j)
    have i6 : ∫ w, w i * tCol w = 0 := by
      rw [show (fun w ↦ w i * tCol w) = fun w ↦ ((M / kappa) * nuEE t x) * (w i * gE t x w) by
        funext w; dsimp only [tCol]; ring, integral_const_mul,
        ((hasZeroMoments3D_iff gE).mp hg).2 t x i, mul_zero]
    rw [hsum, i0, i1, i2, i3, i4, i5, i6]; ring
  · have hp0 : maxwellianProjMD 3 M T0 (nE t x) (uE t x) tDtM v = tDtM v := by
      rw [show tDtM = fun w ↦ M * deriv (fun τ ↦ me τ x w) t from rfl, maxwellianProjMD_smul,
        maxwellianProjMD_dt_dimlessMaxwellian M hT hn0 hnt hut]
    have hp1 : maxwellianProjMD 3 M T0 (nE t x) (uE t x) tDtG v = 0 := by
      rw [show tDtG = fun w ↦ M * deriv (fun τ ↦ gE τ x w) t from rfl, maxwellianProjMD_smul,
        maxwellianProjMD_dt_micro hg hTg, mul_zero]
    have hp4 : maxwellianProjMD 3 M T0 (nE t x) (uE t x) tElM v = tElM v := by
      rw [show tElM = fun w ↦ ∑ j : Fin 3, (-eta * E j) * velPartial me t x w j from rfl,
        maxwellianProjMD_sum Finset.univ M T0 (nE t x) (uE t x) _
          (fun j _ ↦ (hme_dv.1 j).const_mul (-eta * E j))
          (fun j _ k ↦ ((hme_dv.2.1 k j).const_mul (-eta * E j)).congr
            (Eventually.of_forall fun _ ↦ by dsimp only; ring))]
      refine Finset.sum_congr rfl fun j _ ↦ by
        rw [maxwellianProjMD_smul]; congr 1
        simpa only [velPartial_apply, me] using
          maxwellianProjMD_dv_dimlessMaxwellian M hT hn0 (uE t x) t x v j
    have hp5 : maxwellianProjMD 3 M T0 (nE t x) (uE t x) tElG v = 0 := by
      rw [show tElG = fun w ↦ ∑ j : Fin 3, (-eta * E j) * velPartial gE t x w j from rfl,
        maxwellianProjMD_sum Finset.univ M T0 (nE t x) (uE t x) _
          (fun j _ ↦ (hgv0 j).const_mul (-eta * E j))
          (fun j _ k ↦ ((hgv1 k j).const_mul (-eta * E j)).congr
            (Eventually.of_forall fun _ ↦ by dsimp only; ring))]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [maxwellianProjMD_smul,
          maxwellianProjMD_dv_micro hg hgv hg0_int hg1_int j (hgv0 j) (fun k ↦ hgv1 k j),
          mul_zero]
    have hp6 : maxwellianProjMD 3 M T0 (nE t x) (uE t x) tCol v = 0 := by
      rw [show tCol = fun w ↦ ((M / kappa) * nuEE t x) * gE t x w from rfl,
        maxwellianProjMD_smul, maxwellianProjMD_micro hg hg0_int hg1_int, mul_zero]
    have hproj : maxwellianProjMD 3 M T0 (nE t x) (uE t x) R v =
        tDtM v + maxwellianProjMD 3 M T0 (nE t x) (uE t x) transM v +
          maxwellianProjMD 3 M T0 (nE t x) (uE t x) transG v + tElM v := by
      rw [show R = fun w ↦ ∑ a : Fin 7, pieces a w from funext hR_sum,
        maxwellianProjMD_sum Finset.univ M T0 (nE t x) (uE t x) pieces (fun a _ ↦ hp0I a)
          (fun a _ ↦ hp1I a) v, Fin.sum_univ_seven]
      simp only [pieces, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hp0, hp1, hp4, hp5, hp6]; ring
    rw [maxwellianProjPerpMD_apply, hproj, hR_eq v, maxwellianProjPerpMD_apply,
      maxwellianProjPerpMD_apply]
    simp only [tDtM, tDtG, tElM, tElG, tCol, dotProduct, velGrad_apply, Fin.sum_univ_three]; ring

/-- Hydrodynamic projection `Π_M(R) = 0` of the kinetic residual is equivalent at `(t, x)` to
continuity `\eqref{MMd}` and momentum `\eqref{MMm}` (Proposition `prop:equivalence`). -/
theorem maxwellianProjMD_dimlessKineticResidual3D_iff {M eta OmegaE kappa T0 : ℝ} (hM : M ≠ 0)
    (hT : 0 < T0) {nE phi nuEE : ℝ → (Fin 3 → ℝ) → ℝ} {uE B : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ}
    {gE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ} {t : ℝ} {x : Fin 3 → ℝ} (hn0 : nE t x ≠ 0)
    (hg : HasZeroMoments3D gE) (hnt : DifferentiableAt ℝ (fun τ ↦ nE τ x) t)
    (hut : ∀ i : Fin 3, DifferentiableAt ℝ (fun τ ↦ uE τ x i) t)
    (hnx : DifferentiableAt ℝ (fun y ↦ nE t y) x)
    (hux : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ uE t y i) x)
    (hgt : ∀ w : Fin 3 → ℝ, DifferentiableAt ℝ (fun τ ↦ gE τ x w) t)
    (hgx : ∀ w : Fin 3 → ℝ, DifferentiableAt ℝ (fun y ↦ gE t y w) x)
    (hgv : Differentiable ℝ (gE t x)) (hTg : TimeMomentDiffAt3D gE t x)
    (hSg : SpatialMomentDiffAt3D gE t x)
    (hgv0 : ∀ j : Fin 3, Integrable (fun w ↦ velPartial gE t x w j) volume)
    (hgv1 : ∀ k j : Fin 3, Integrable (fun w ↦ w k * velPartial gE t x w j) volume)
    (hgv2 : ∀ i k j : Fin 3, Integrable (fun w ↦ w i * (w k * velPartial gE t x w j)) volume) :
    let fE := fun τ y z ↦ dimlessMaxwellian 3 M T0 (nE τ y) (uE τ y) z + gE τ y z
    (∀ v, maxwellianProjMD 3 M T0 (nE t x) (uE t x)
        (dimlessKineticResidual3D M eta OmegaE kappa fE nE uE T0 phi B nuEE t x) v = 0) ↔
      (deriv (fun τ ↦ nE τ x) t + spatialDiv (fun τ y j ↦ nE τ y * uE τ y j) t x = 0) ∧
      (∀ i : Fin 3,
        M ^ 2 * (deriv (fun τ ↦ nE τ x * uE τ x i) t +
          tensorDiv (fun τ y a b ↦ nE τ y * uE τ y a * uE τ y b) t x i) +
          T0 * spatialPartial nE t x i - eta * nE t x * spatialPartial phi t x i +
          OmegaE * M ^ 2 * nE t x * crossProduct (uE t x) (B t x) i =
          -(tensorDiv (fun τ y a b ↦ ∫ v : Fin 3 → ℝ, v a * v b * gE τ y v) t x i)) := by
  intro fE
  rcases residual_analysis (eta := eta) (OmegaE := OmegaE) (kappa := kappa) (phi := phi)
    (B := B) (nuEE := nuEE) hT hn0 hg hnt hut hnx hux hgt hgx hgv hTg hSg hgv0 hgv1 hgv2 with
    ⟨hR0, hR1, hm0, hm1, _⟩
  rw [show (∀ v, maxwellianProjMD 3 M T0 (nE t x) (uE t x) _ v = 0) ↔
      (∫ w, dimlessKineticResidual3D M eta OmegaE kappa fE nE uE T0 phi B nuEE t x w) = 0 ∧
      ∀ j, (∫ w, w j *
        dimlessKineticResidual3D M eta OmegaE kappa fE nE uE T0 phi B nuEE t x w) = 0 from
      ⟨fun hp ↦ ⟨by
          rw [← integral_maxwellianProjMD_eq M hT hn0 (uE t x),
            integral_congr_ae (Eventually.of_forall hp), integral_zero],
        fun j ↦ by
          rw [← integral_vel_mul_maxwellianProjMD_eq M hT hn0 (uE t x) hR0 j (hR1 j)]
          simp only [hp, mul_zero, integral_zero]⟩,
        fun ⟨hz0, hz1⟩ v ↦ maxwellianProjMD_eq_zero_of_moments_zero M T0 (nE t x) (uE t x)
          hR0 hR1 hz0 hz1 v⟩, hm0]
  exact and_congr (mul_eq_zero.trans (or_iff_right hM))
    (forall_congr' fun i ↦ by rw [hm1 i]; exact add_eq_zero_iff_eq_neg)

/-- Microscopic projection `Π_M^⊥(R) = 0` of the kinetic residual is equivalent at `(t, x)` to
the microscopic equation `\eqref{MMk}` (Proposition `prop:equivalence`). -/
theorem maxwellianProjPerpMD_dimlessKineticResidual3D_iff {M eta OmegaE kappa T0 : ℝ}
    (hT : 0 < T0) {nE phi nuEE : ℝ → (Fin 3 → ℝ) → ℝ} {uE B : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ}
    {gE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ} {t : ℝ} {x : Fin 3 → ℝ} (hn0 : nE t x ≠ 0)
    (hg : HasZeroMoments3D gE) (hnt : DifferentiableAt ℝ (fun τ ↦ nE τ x) t)
    (hut : ∀ i : Fin 3, DifferentiableAt ℝ (fun τ ↦ uE τ x i) t)
    (hnx : DifferentiableAt ℝ (fun y ↦ nE t y) x)
    (hux : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ uE t y i) x)
    (hgt : ∀ w : Fin 3 → ℝ, DifferentiableAt ℝ (fun τ ↦ gE τ x w) t)
    (hgx : ∀ w : Fin 3 → ℝ, DifferentiableAt ℝ (fun y ↦ gE t y w) x)
    (hgv : Differentiable ℝ (gE t x)) (hTg : TimeMomentDiffAt3D gE t x)
    (hSg : SpatialMomentDiffAt3D gE t x)
    (hgv0 : ∀ j : Fin 3, Integrable (fun w ↦ velPartial gE t x w j) volume)
    (hgv1 : ∀ k j : Fin 3, Integrable (fun w ↦ w k * velPartial gE t x w j) volume)
    (hgv2 : ∀ i k j : Fin 3, Integrable (fun w ↦ w i * (w k * velPartial gE t x w j)) volume) :
    let fE := fun τ y z ↦ dimlessMaxwellian 3 M T0 (nE τ y) (uE τ y) z + gE τ y z
    let E := -(spatialGrad phi t x)
    let me := fun τ y w ↦ dimlessMaxwellian 3 M T0 (nE τ y) (uE τ y) w
    let transG := fun w ↦ dotProduct w (spatialGrad (fun τ y ↦ gE τ y w) t x) -
      OmegaE * M * dotProduct (crossProduct w (B t x)) (velGrad gE t x w)
    let transM := fun w ↦ dotProduct w (spatialGrad (fun τ y ↦ me τ y w) t x) -
      OmegaE * M * dotProduct (crossProduct w (B t x)) (velGrad me t x w)
    (∀ v, maxwellianProjPerpMD 3 M T0 (nE t x) (uE t x)
        (dimlessKineticResidual3D M eta OmegaE kappa fE nE uE T0 phi B nuEE t x) v = 0) ↔
      (∀ v, M * deriv (fun τ ↦ gE τ x v) t +
          maxwellianProjPerpMD 3 M T0 (nE t x) (uE t x) transG v -
          eta * dotProduct E (velGrad gE t x v) =
          -((M / kappa) * nuEE t x * gE t x v) -
          maxwellianProjPerpMD 3 M T0 (nE t x) (uE t x) transM v) := by
  intro fE E me transG transM
  rcases residual_analysis (eta := eta) (OmegaE := OmegaE) (kappa := kappa) (phi := phi)
    (B := B) (nuEE := nuEE) hT hn0 hg hnt hut hnx hux hgt hgx hgv hTg hSg hgv0 hgv1 hgv2 with
    ⟨_, _, _, _, hperp⟩
  exact forall_congr' fun v ↦ by rw [hperp v]; constructor <;> intro hv <;> linarith

/-- Equivalence between the 3D isothermal micro--macro system and the dimensionless 3D
Vlasov--BGK--Poisson system (Proposition `prop:equivalence`, lines 396--422). -/
theorem solvesMicroMacro3D_iff_solvesDimlessVlasovBGKPoisson3D {M lam eta OmegaE kappa T0 : ℝ}
    (hM : M ≠ 0) (hT : 0 < T0) {nE phi nuEE nI : ℝ → (Fin 3 → ℝ) → ℝ}
    {uE B : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ} {gE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ}
    (hn0 : ∀ t x, nE t x ≠ 0) (hg : HasZeroMoments3D gE)
    (hnt : ∀ t x, DifferentiableAt ℝ (fun τ ↦ nE τ x) t)
    (hut : ∀ t x i, DifferentiableAt ℝ (fun τ ↦ uE τ x i) t)
    (hnx : ∀ t x, DifferentiableAt ℝ (fun y ↦ nE t y) x)
    (hux : ∀ t x i, DifferentiableAt ℝ (fun y ↦ uE t y i) x)
    (hgt : ∀ t x w, DifferentiableAt ℝ (fun τ ↦ gE τ x w) t)
    (hgx : ∀ t x w, DifferentiableAt ℝ (fun y ↦ gE t y w) x)
    (hgv : ∀ t x, Differentiable ℝ (gE t x)) (hTg : ∀ t x, TimeMomentDiffAt3D gE t x)
    (hSg : ∀ t x, SpatialMomentDiffAt3D gE t x)
    (hgv0 : ∀ t x j, Integrable (fun w ↦ velPartial gE t x w j) volume)
    (hgv1 : ∀ t x k j, Integrable (fun w ↦ w k * velPartial gE t x w j) volume)
    (hgv2 : ∀ t x i k j, Integrable (fun w ↦ w i * (w k * velPartial gE t x w j)) volume) :
    let fE := fun τ y z ↦ dimlessMaxwellian 3 M T0 (nE τ y) (uE τ y) z + gE τ y z
    SolvesMicroMacro3D M lam eta OmegaE kappa T0 nE uE gE phi B nuEE nI ↔
      SolvesDimlessVlasovBGKPoisson3D M lam eta OmegaE kappa fE nE uE (fun _ _ ↦ T0) phi B nuEE
        nI := by
  intro fE; rw [solvesMicroMacro3D_iff, solvesDimlessVlasovBGKPoisson3D_iff]
  have hP := fun t x ↦ maxwellianProjMD_dimlessKineticResidual3D_iff (eta := eta)
    (OmegaE := OmegaE) (kappa := kappa) (phi := phi) (B := B) (nuEE := nuEE) hM hT (hn0 t x) hg
    (hnt t x) (hut t x) (hnx t x) (hux t x) (hgt t x) (hgx t x) (hgv t x) (hTg t x) (hSg t x)
    (hgv0 t x) (hgv1 t x) (hgv2 t x)
  have hQ := fun t x ↦ maxwellianProjPerpMD_dimlessKineticResidual3D_iff (M := M) (eta := eta)
    (OmegaE := OmegaE) (kappa := kappa) (phi := phi) (B := B) (nuEE := nuEE) hT (hn0 t x) hg
    (hnt t x) (hut t x) (hnx t x) (hux t x) (hgt t x) (hgx t x) (hgv t x) (hTg t x) (hSg t x)
    (hgv0 t x) (hgv1 t x) (hgv2 t x)
  have hsplit : ∀ (t : ℝ) (x : Fin 3 → ℝ) (φ : (Fin 3 → ℝ) → ℝ), (∀ v, φ v = 0) ↔
      (∀ v, maxwellianProjMD 3 M T0 (nE t x) (uE t x) φ v = 0) ∧
      (∀ v, maxwellianProjPerpMD 3 M T0 (nE t x) (uE t x) φ v = 0) := fun t x φ ↦
    ⟨fun hφ ↦ ⟨fun v ↦ by rw [show φ = fun _ ↦ 0 from funext hφ, maxwellianProjMD_apply]; simp,
      fun v ↦ by rw [maxwellianProjPerpMD_apply, show φ = fun _ ↦ 0 from funext hφ,
        maxwellianProjMD_apply]; simp⟩,
      fun ⟨hp, hperp⟩ v ↦ by
        have h := hperp v; rw [maxwellianProjPerpMD_apply] at h; linarith [hp v]⟩
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨fun t x v ↦ sub_eq_zero.mp ((hsplit t x _).mpr
      ⟨(hP t x).mpr ⟨h1 t x, h2 t x⟩, (hQ t x).mpr (h3 t x)⟩ v), h4⟩, fun ⟨hK, h4⟩ ↦ ?_⟩
  have hr := fun t x ↦ (hsplit t x _).mp fun v ↦ sub_eq_zero.mpr (hK t x v)
  exact ⟨fun t x ↦ ((hP t x).mp (hr t x).1).1, fun t x ↦ ((hP t x).mp (hr t x).1).2,
    fun t x ↦ (hQ t x).mp (hr t x).2, h4⟩

end Equivalence

end Papers.arxiv_2608_07197
