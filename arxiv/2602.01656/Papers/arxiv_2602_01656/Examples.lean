module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahat Pandapotan Nainggolan, Julius Fergy
   Tiongson Rabago, Hirofumi Notsu, "Numerical methods for diffusion coefficient recovery",
   arXiv:2602.01656 (v1), https://arxiv.org/abs/2602.01656. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_01656.SobolevGradient
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Section 5.2 Piecewise-Constant Parametrization and Examples for `arxiv-2602.01656`

This module formalizes Section 5.2 (`subsec:experiments_piecewise_diffusion`) of Nainggolan,
Rabago, and Notsu, *Numerical methods for diffusion coefficient recovery* (`arXiv:2602.01656v1`),
under standard Lean axioms:

* The open square domain `squareDomain2D = (-1, 1)² ⊂ ℝ²` and its area computation.
* Measurable subregion partitions, the piecewise-constant coefficient operator
  `piecewiseConstCoeff`, its finite-dimensional subspace and Assumption 2.9 box subsets, and the
  pick-a-point restriction operator `pickAPointProj` (`Π_pc`), including idempotence on
  piecewise-constant profiles, admissibility preservation, and non-orthogonality in `L²(Ω)`.
* Algorithm 2 (`alg:H1_grad_descent_pc`) and Examples 5.1, 5.2, and 5.3 (`main.tex:2026-2327`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_01656

/-! ### Square Domain, Piecewise-Constant Parametrization, `Π_pc`, and Examples 5.1–5.3 -/

section SquareDomain

/-- Helper constructing a point in `ℝ² = EuclideanSpace ℝ (Fin 2)` from its two coordinates. -/
@[expose] def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

@[simp]
theorem pt2_zero (x y : ℝ) : pt2 x y 0 = x := rfl

@[simp]
theorem pt2_one (x y : ℝ) : pt2 x y 1 = y := rfl

/-- The open square domain `Ω_sq = (-1, 1)² ⊂ ℝ²` used in Section 5.2 (`main.tex:2075`). -/
@[expose] def squareDomain2D : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{x | x 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (-1 : ℝ) 1},
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1))⟩

/-- Membership characterization for `squareDomain2D`. -/
@[simp]
theorem mem_squareDomain2D_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ squareDomain2D ↔
      x 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (-1 : ℝ) 1 :=
  Iff.rfl

/-- `squareDomain2D` is nonempty (it contains `0`). -/
theorem squareDomain2D_nonempty : (squareDomain2D : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
  ⟨0, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-- `squareDomain2D` is bounded in `ℝ²`. -/
theorem isBounded_squareDomain2D :
    IsBounded (squareDomain2D : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2)).subset
    fun x hx ↦ ?_
  rw [Metric.mem_ball, dist_zero_right]
  have hsq : ‖x‖ ^ 2 < (2 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 : ‖x 0‖ < 1 := by rw [Real.norm_eq_abs, abs_lt]; exact hx.1
    have h1 : ‖x 1‖ < 1 := by rw [Real.norm_eq_abs, abs_lt]; exact hx.2
    nlinarith [norm_nonneg (x 0), norm_nonneg (x 1)]
  nlinarith [norm_nonneg x]

private lemma volume_rect_prod {s₀ s₁ : Set ℝ} (h₀ : MeasurableSet s₀) (h₁ : MeasurableSet s₁) :
    volume {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ s₀ ∧ x 1 ∈ s₁} = volume s₀ * volume s₁ := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  let s : Fin 2 → Set ℝ := ![s₀, s₁]
  have hpre : {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ s₀ ∧ x 1 ∈ s₁} = e ⁻¹' Set.univ.pi s := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      Fin.forall_fin_two, s, Matrix.cons_val_zero, Matrix.cons_val_one, e]
    rfl
  have hm : MeasurableSet (Set.univ.pi s) :=
    MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> [exact h₀; exact h₁]
  rw [hpre, hmp.measure_preimage hm.nullMeasurableSet, volume_pi, Measure.pi_pi,
    Fin.prod_univ_two]
  simp [s]

/-- The Lebesgue area of `squareDomain2D = (-1, 1)²` is `4`. -/
theorem volume_squareDomain2D :
    volume (squareDomain2D : Set (EuclideanSpace ℝ (Fin 2))) = 4 := by
  change volume {x : EuclideanSpace ℝ (Fin 2) |
      x 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (-1 : ℝ) 1} = 4
  rw [volume_rect_prod measurableSet_Ioo measurableSet_Ioo, Real.volume_Ioo]
  norm_num

/-- `squareDomain2D` has positive Lebesgue measure. -/
theorem volume_squareDomain2D_pos :
    0 < volume (squareDomain2D : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [volume_squareDomain2D]; norm_num

/-- `squareDomain2D` has finite Lebesgue measure. -/
theorem volume_squareDomain2D_lt_top :
    volume (squareDomain2D : Set (EuclideanSpace ℝ (Fin 2))) < ⊤ := by
  rw [volume_squareDomain2D]; exact ENNReal.ofNat_lt_top

end SquareDomain

section PiecewiseConstantParametrization

variable {d m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Pointwise piecewise-constant profile `∑ j, 1_{P j} · v j` on a family of subregions `P`. -/
@[expose] def piecewiseConstFun (P : Fin m → Set (EuclideanSpace ℝ (Fin d))) (v : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin m, (P j).indicator (fun _ ↦ v j) x

/-- On a pairwise-disjoint family `P`, `piecewiseConstFun P v` evaluates to `v k` on `P k`. -/
theorem piecewiseConstFun_apply_of_mem {P : Fin m → Set (EuclideanSpace ℝ (Fin d))}
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j)) (v : Fin m → ℝ) {k : Fin m}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P k) :
    piecewiseConstFun P v x = v k := by
  rw [piecewiseConstFun, Finset.sum_eq_single k]
  · exact Set.indicator_of_mem hx _
  · intro j _ hjk
    exact Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj hjk.symm) hx) _
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma memLp_piecewiseConstFun (P : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (hmeas : ∀ j, MeasurableSet (P j)) (v : Fin m → ℝ) :
    MemLp (piecewiseConstFun P v) ∞
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hfun : piecewiseConstFun P v = ∑ j : Fin m, (P j).indicator (fun _ ↦ v j) := by
    funext x; simp [piecewiseConstFun]
  have hm : AEStronglyMeasurable (piecewiseConstFun P v)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    rw [hfun]
    exact Finset.aestronglyMeasurable_sum Finset.univ fun j _ ↦
      aestronglyMeasurable_const.indicator (hmeas j)
  refine memLp_top_of_bound hm (∑ j : Fin m, |v j|) (Eventually.of_forall fun x ↦ ?_)
  rw [piecewiseConstFun, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  by_cases hx : x ∈ P j
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, abs_zero]; exact abs_nonneg _

/-- Piecewise-constant diffusion coefficient in `L^∞(Ω)` associated to subregion values
`v : Fin m → ℝ` (`main.tex:2030-2032`). -/
def piecewiseConstCoeff (P : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (hmeas : ∀ j, MeasurableSet (P j)) (v : Fin m → ℝ) : LInftyDomain Ω :=
  (memLp_piecewiseConstFun (Ω := Ω) P hmeas v).toLp (piecewiseConstFun P v)

/-- `piecewiseConstCoeff` agrees a.e. in `Ω` with `piecewiseConstFun`. -/
theorem piecewiseConstCoeff_ae_eq (P : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (hmeas : ∀ j, MeasurableSet (P j)) (v : Fin m → ℝ) :
    (piecewiseConstCoeff (Ω := Ω) P hmeas v : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] piecewiseConstFun P v :=
  (memLp_piecewiseConstFun (Ω := Ω) P hmeas v).coeFn_toLp

/-- Additivity of `piecewiseConstCoeff` in the subregion-value vector `v`. -/
theorem piecewiseConstCoeff_add (P : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (hmeas : ∀ j, MeasurableSet (P j)) (v w : Fin m → ℝ) :
    piecewiseConstCoeff (Ω := Ω) P hmeas (v + w) =
      piecewiseConstCoeff (Ω := Ω) P hmeas v + piecewiseConstCoeff (Ω := Ω) P hmeas w := by
  apply Lp.ext
  filter_upwards [piecewiseConstCoeff_ae_eq (Ω := Ω) P hmeas (v + w),
    piecewiseConstCoeff_ae_eq (Ω := Ω) P hmeas v, piecewiseConstCoeff_ae_eq (Ω := Ω) P hmeas w,
    Lp.coeFn_add (piecewiseConstCoeff (Ω := Ω) P hmeas v)
      (piecewiseConstCoeff (Ω := Ω) P hmeas w)] with x hvw hv hw hadd
  rw [hvw, hadd, Pi.add_apply, hv, hw, piecewiseConstFun, piecewiseConstFun, piecewiseConstFun,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hx : x ∈ P j <;> simp [hx]

/-- Scalar homogeneity of `piecewiseConstCoeff` in the subregion-value vector `v`. -/
theorem piecewiseConstCoeff_smul (P : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (hmeas : ∀ j, MeasurableSet (P j)) (r : ℝ) (v : Fin m → ℝ) :
    piecewiseConstCoeff (Ω := Ω) P hmeas (r • v) =
      r • piecewiseConstCoeff (Ω := Ω) P hmeas v := by
  apply Lp.ext
  filter_upwards [piecewiseConstCoeff_ae_eq (Ω := Ω) P hmeas (r • v),
    piecewiseConstCoeff_ae_eq (Ω := Ω) P hmeas v,
    Lp.coeFn_smul r (piecewiseConstCoeff (Ω := Ω) P hmeas v)] with x hrv hv hsm
  rw [hrv, hsm, Pi.smul_apply, hv, smul_eq_mul, piecewiseConstFun, piecewiseConstFun,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hx : x ∈ P j <;> simp [hx]

/-- Upper `L^∞` norm bound `‖piecewiseConstCoeff P hmeas v‖ ≤ ‖v‖` on a pairwise-disjoint
partition. -/
theorem norm_piecewiseConstCoeff_le {P : Fin m → Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : ∀ j, MeasurableSet (P j)) (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (v : Fin m → ℝ) :
    ‖piecewiseConstCoeff (Ω := Ω) P hmeas v‖ ≤ ‖v‖ := by
  refine norm_top_le_of_ae_abs_le (norm_nonneg v) ?_
  filter_upwards [piecewiseConstCoeff_ae_eq (Ω := Ω) P hmeas v] with x hx
  rw [hx]
  by_cases hex : ∃ k : Fin m, x ∈ P k
  · obtain ⟨k, hk⟩ := hex
    rw [piecewiseConstFun_apply_of_mem hdisj v hk]
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm v k
  · push Not at hex
    have h0 : piecewiseConstFun P v x = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (hex j) _
    rw [h0, abs_zero]; exact norm_nonneg v

/-- Exact `L^∞` norm characterization `‖piecewiseConstCoeff P hmeas v‖ = ‖v‖` (`= sup_j |v j|`)
whenever the subregions are pairwise disjoint and each `P j ∩ Ω` has positive Lebesgue measure. -/
theorem norm_piecewiseConstCoeff_eq {P : Fin m → Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : ∀ j, MeasurableSet (P j)) (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hpos : ∀ j : Fin m, 0 < volume (P j ∩ (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : Fin m → ℝ) :
    ‖piecewiseConstCoeff (Ω := Ω) P hmeas v‖ = ‖v‖ := by
  refine le_antisymm (norm_piecewiseConstCoeff_le hmeas hdisj v) ?_
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro j
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let Good : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | piecewiseConstCoeff (Ω := Ω) P hmeas v x = piecewiseConstFun P v x ∧
      |piecewiseConstCoeff (Ω := Ω) P hmeas v x| ≤ ‖piecewiseConstCoeff (Ω := Ω) P hmeas v‖}
  have hae : ∀ᵐ x ∂μΩ, x ∈ Good :=
    (piecewiseConstCoeff_ae_eq (Ω := Ω) P hmeas v).and (ae_abs_le_norm_top _)
  have hμ_pos : 0 < μΩ (P j) := by rw [Measure.restrict_apply (hmeas j)]; exact hpos j
  have hne : (P j ∩ Good).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : P j ⊆ {x | x ∉ Good} := fun x hx hgood ↦ by
      have hmem : x ∈ P j ∩ Good := ⟨hx, hgood⟩
      rwa [hemp] at hmem
    exact hμ_pos.ne' (measure_mono_null hsub (ae_iff.mp hae))
  obtain ⟨x, hxj, heq, hle⟩ := hne
  rw [Real.norm_eq_abs, ← piecewiseConstFun_apply_of_mem hdisj v hxj, ← heq]
  exact hle

/-- Continuous linear parametrization map `(Fin m → ℝ) →L[ℝ] L^∞(Ω)` for a pairwise-disjoint
measurable partition `P`. -/
def piecewiseConstCoeffL (P : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (hmeas : ∀ j, MeasurableSet (P j)) (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j)) :
    (Fin m → ℝ) →L[ℝ] LInftyDomain Ω :=
  LinearMap.mkContinuous
    { toFun := piecewiseConstCoeff P hmeas
      map_add' := piecewiseConstCoeff_add P hmeas
      map_smul' := fun r v ↦ by
        simp only [RingHom.id_apply]; exact piecewiseConstCoeff_smul P hmeas r v }
    1 (fun v ↦ by rw [one_mul]; exact norm_piecewiseConstCoeff_le hmeas hdisj v)

/-- Evaluation formula for `piecewiseConstCoeffL`. -/
@[simp]
theorem piecewiseConstCoeffL_apply (P : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (hmeas : ∀ j, MeasurableSet (P j)) (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (v : Fin m → ℝ) :
    piecewiseConstCoeffL (Ω := Ω) P hmeas hdisj v = piecewiseConstCoeff (Ω := Ω) P hmeas v := by
  rw [piecewiseConstCoeffL]; rfl

/-- The finite-dimensional subspace of `P`-piecewise-constant coefficients in `L^∞(Ω)`. -/
def piecewiseConstSubspace (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (P : Fin m → Set (EuclideanSpace ℝ (Fin d))) (hmeas : ∀ j, MeasurableSet (P j))
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j)) : Submodule ℝ (LInftyDomain Ω) :=
  LinearMap.range (piecewiseConstCoeffL (Ω := Ω) P hmeas hdisj).toLinearMap

/-- Membership characterization of `piecewiseConstSubspace`. -/
@[simp]
theorem mem_piecewiseConstSubspace_iff (P : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (hmeas : ∀ j, MeasurableSet (P j)) (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (α : LInftyDomain Ω) :
    α ∈ piecewiseConstSubspace Ω P hmeas hdisj ↔
      ∃ v : Fin m → ℝ, piecewiseConstCoeff (Ω := Ω) P hmeas v = α := by
  rw [piecewiseConstSubspace]; rfl

/-- `piecewiseConstSubspace` is finite-dimensional over `ℝ`. -/
theorem finiteDimensional_piecewiseConstSubspace (P : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (hmeas : ∀ j, MeasurableSet (P j)) (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j)) :
    FiniteDimensional ℝ (piecewiseConstSubspace Ω P hmeas hdisj) :=
  Module.Finite.range (piecewiseConstCoeffL (Ω := Ω) P hmeas hdisj).toLinearMap

/-- Strict box bounds `αMin < v j < αMax` place `piecewiseConstCoeff P hmeas v` in
`admissibleSet Ω αMin αMax`. -/
theorem piecewiseConstCoeff_mem_admissibleSet {P : Fin m → Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : ∀ j, MeasurableSet (P j)) (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hcov : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ ⋃ j : Fin m, P j)
    {αMin αMax : ℝ} {v : Fin m → ℝ} (hv : ∀ j, αMin < v j ∧ v j < αMax) :
    piecewiseConstCoeff (Ω := Ω) P hmeas v ∈ admissibleSet Ω αMin αMax := by
  filter_upwards [piecewiseConstCoeff_ae_eq (Ω := Ω) P hmeas v,
    ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov hxΩ)
  rw [hx, piecewiseConstFun_apply_of_mem hdisj v hj]
  exact hv j

/-- Closed box subset of `piecewiseConstSubspace` with subregion values in `[a, b]`. -/
@[expose] def piecewiseConstBox (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (P : Fin m → Set (EuclideanSpace ℝ (Fin d))) (hmeas : ∀ j, MeasurableSet (P j))
    (a b : ℝ) : Set (LInftyDomain Ω) :=
  piecewiseConstCoeff (Ω := Ω) P hmeas '' {v : Fin m → ℝ | ∀ j, v j ∈ Set.Icc a b}

/-- Any box of piecewise-constant coefficients with `αMin < a ≤ b < αMax` satisfies Assumption 2.9
(`IsAdmissibleSubset`). -/
theorem isAdmissibleSubset_piecewiseConstBox {P : Fin m → Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : ∀ j, MeasurableSet (P j)) (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hcov : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ ⋃ j : Fin m, P j)
    {αMin αMax a b : ℝ} (hab : a ≤ b) (ha : αMin < a) (hb : b < αMax) :
    IsAdmissibleSubset Ω αMin αMax (piecewiseConstBox Ω P hmeas a b) := by
  let B : Set (Fin m → ℝ) := Set.univ.pi fun _ : Fin m ↦ Set.Icc a b
  have hBeq : {v : Fin m → ℝ | ∀ j, v j ∈ Set.Icc a b} = B := by
    ext v; simp only [Set.mem_ofPred_eq, B, Set.mem_pi, Set.mem_univ, forall_true_left]
  refine isAdmissibleSubset_of_subset_admissibleSet Ω
    ⟨piecewiseConstCoeff P hmeas (fun _ ↦ a), fun _ ↦ a, fun _ ↦ ⟨le_rfl, hab⟩, rfl⟩
    (by
      rintro _ ⟨v, hv, rfl⟩
      exact piecewiseConstCoeff_mem_admissibleSet hmeas hdisj hcov fun j ↦
        ⟨lt_of_lt_of_le ha (hv j).1, lt_of_le_of_lt (hv j).2 hb⟩) ?_ ?_ ?_
  · have himg : piecewiseConstBox Ω P hmeas a b =
        (piecewiseConstCoeffL (Ω := Ω) P hmeas hdisj) '' B := by
      rw [piecewiseConstBox, hBeq]; rfl
    rw [himg]
    exact ((isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (piecewiseConstCoeffL (Ω := Ω) P hmeas hdisj).continuous).isClosed
  · have himg : piecewiseConstBox Ω P hmeas a b =
        (piecewiseConstCoeffL (Ω := Ω) P hmeas hdisj).toLinearMap '' B := by
      rw [piecewiseConstBox, hBeq]; rfl
    rw [himg]
    exact (convex_pi fun _ _ ↦ convex_Icc a b).linear_image _
  · have hle : Submodule.span ℝ (piecewiseConstBox Ω P hmeas a b) ≤
        piecewiseConstSubspace Ω P hmeas hdisj := by
      rw [Submodule.span_le]
      rintro _ ⟨v, _, rfl⟩
      exact (mem_piecewiseConstSubspace_iff P hmeas hdisj _).mpr ⟨v, rfl⟩
    have : FiniteDimensional ℝ (piecewiseConstSubspace Ω P hmeas hdisj) :=
      finiteDimensional_piecewiseConstSubspace P hmeas hdisj
    exact Submodule.finiteDimensional_of_le hle

/-- Pointwise pick-a-point restriction operator `Π_pc` (`main.tex:2059-2067`): evaluates `f` at a
prescribed sampling point `pts j` in each subregion and assigns `f (pts j)` uniformly on `P j`. -/
@[expose] def pickAPointProjFun (P : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (pts : Fin m → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  piecewiseConstFun P (fun j ↦ f (pts j))

/-- `L^∞(Ω)`-valued pick-a-point restriction operator `Π_pc` (`main.tex:2059-2067`). -/
def pickAPointProj (P : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (hmeas : ∀ j, MeasurableSet (P j)) (pts : Fin m → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : LInftyDomain Ω :=
  piecewiseConstCoeff (Ω := Ω) P hmeas (fun j ↦ f (pts j))

/-- Definitional formula for `pickAPointProj`. -/
theorem pickAPointProj_def (P : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (hmeas : ∀ j, MeasurableSet (P j)) (pts : Fin m → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    pickAPointProj (Ω := Ω) P hmeas pts f =
      piecewiseConstCoeff (Ω := Ω) P hmeas (fun j ↦ f (pts j)) := by
  rw [pickAPointProj]

/-- The range of `pickAPointProj` lies inside `piecewiseConstSubspace`. -/
theorem pickAPointProj_mem_subspace (P : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (hmeas : ∀ j, MeasurableSet (P j)) (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (pts : Fin m → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    pickAPointProj (Ω := Ω) P hmeas pts f ∈ piecewiseConstSubspace Ω P hmeas hdisj :=
  (mem_piecewiseConstSubspace_iff P hmeas hdisj _).mpr ⟨fun j ↦ f (pts j), rfl⟩

/-- **Exact recovery / idempotence of `Π_pc` on piecewise-constant profiles**
(`main.tex:2059-2067`): when `pts j ∈ P j` for every `j`, `pickAPointProj` fixes every
`P`-piecewise-constant profile. -/
theorem pickAPointProj_piecewiseConstFun {P : Fin m → Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : ∀ j, MeasurableSet (P j)) (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    {pts : Fin m → EuclideanSpace ℝ (Fin d)} (hpts : ∀ j, pts j ∈ P j) (v : Fin m → ℝ) :
    pickAPointProj (Ω := Ω) P hmeas pts (piecewiseConstFun P v) =
      piecewiseConstCoeff (Ω := Ω) P hmeas v := by
  rw [pickAPointProj_def]; congr 1; funext j
  exact piecewiseConstFun_apply_of_mem hdisj v (hpts j)

/-- Pointwise idempotence `Π_pc (Π_pc f) = Π_pc f` whenever `pts j ∈ P j`. -/
theorem pickAPointProjFun_idem {P : Fin m → Set (EuclideanSpace ℝ (Fin d))}
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j)) {pts : Fin m → EuclideanSpace ℝ (Fin d)}
    (hpts : ∀ j, pts j ∈ P j) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    pickAPointProjFun P pts (pickAPointProjFun P pts f) = pickAPointProjFun P pts f := by
  funext x; simp only [pickAPointProjFun]; congr 1; funext j
  exact piecewiseConstFun_apply_of_mem hdisj (fun k ↦ f (pts k)) (hpts j)

/-- `pickAPointProj` preserves admissibility box bounds `αMin < f (pts j) < αMax`. -/
theorem pickAPointProj_mem_admissibleSet {P : Fin m → Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : ∀ j, MeasurableSet (P j)) (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hcov : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ ⋃ j : Fin m, P j)
    {pts : Fin m → EuclideanSpace ℝ (Fin d)} {αMin αMax : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ j, αMin < f (pts j) ∧ f (pts j) < αMax) :
    pickAPointProj (Ω := Ω) P hmeas pts f ∈ admissibleSet Ω αMin αMax :=
  piecewiseConstCoeff_mem_admissibleSet hmeas hdisj hcov hf

/-- `pickAPointProj` preserves closed box bounds `f (pts j) ∈ [a, b]`. -/
theorem pickAPointProj_mem_piecewiseConstBox (P : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (hmeas : ∀ j, MeasurableSet (P j)) (pts : Fin m → EuclideanSpace ℝ (Fin d))
    {a b : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ j, f (pts j) ∈ Set.Icc a b) :
    pickAPointProj (Ω := Ω) P hmeas pts f ∈ piecewiseConstBox Ω P hmeas a b :=
  ⟨fun j ↦ f (pts j), hf, rfl⟩

/-! #### Algorithm 2 (`alg:H1_grad_descent_pc`, `main.tex:2036-2065`) -/

/-- One step of **Algorithm 2 (`alg:H1_grad_descent_pc`, `main.tex:2049-2060`)**: performs the
regularized Sobolev-gradient update `α̃^[k+1] = α^[k] - t ∇_{H¹} J(α^[k]) + t ρ regu'(α^[k])`
followed by the restriction operator `Π_pc` (`projPC`). -/
@[expose] def pcSobolevGradStep {μ : ℝ} (hμ : 0 < μ) (J : RealH1 Ω → ℝ)
    (reguGrad : RealH1 Ω → RealH1 Ω) (projPC : RealH1 Ω → RealH1 Ω) (t ρ : ℝ)
    (α : RealH1 Ω) : RealH1 Ω :=
  projPC (sobolevGradStepPlusTikhonov hμ J reguGrad t ρ α)

/-- Iterates `{α^[k]}` generated by **Algorithm 2 (`alg:H1_grad_descent_pc`,
`main.tex:2036-2065`)**. -/
@[expose] def pcSobolevGradIter {μ : ℝ} (hμ : 0 < μ) (J : RealH1 Ω → ℝ)
    (reguGrad : RealH1 Ω → RealH1 Ω) (projPC : RealH1 Ω → RealH1 Ω) (t ρ : ℕ → ℝ)
    (α₀ : RealH1 Ω) : ℕ → RealH1 Ω
  | 0 => α₀
  | k + 1 => pcSobolevGradStep hμ J reguGrad projPC (t k) (ρ k)
      (pcSobolevGradIter hμ J reguGrad projPC t ρ α₀ k)

@[simp]
theorem pcSobolevGradIter_zero {μ : ℝ} (hμ : 0 < μ) (J : RealH1 Ω → ℝ)
    (reguGrad : RealH1 Ω → RealH1 Ω) (projPC : RealH1 Ω → RealH1 Ω) (t ρ : ℕ → ℝ)
    (α₀ : RealH1 Ω) :
    pcSobolevGradIter hμ J reguGrad projPC t ρ α₀ 0 = α₀ :=
  rfl

@[simp]
theorem pcSobolevGradIter_succ {μ : ℝ} (hμ : 0 < μ) (J : RealH1 Ω → ℝ)
    (reguGrad : RealH1 Ω → RealH1 Ω) (projPC : RealH1 Ω → RealH1 Ω) (t ρ : ℕ → ℝ)
    (α₀ : RealH1 Ω) (k : ℕ) :
    pcSobolevGradIter hμ J reguGrad projPC t ρ α₀ (k + 1) =
      projPC (sobolevGradStepPlusTikhonov hμ J reguGrad (t k) (ρ k)
        (pcSobolevGradIter hμ J reguGrad projPC t ρ α₀ k)) :=
  rfl

/-- Concrete `L^∞(Ω)` piecewise-constant restriction of one regularized Sobolev-gradient step via
`pickAPointProj` (`main.tex:2059-2067`). -/
def pcSobolevGradStepLInfty (P : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (hmeas : ∀ j, MeasurableSet (P j)) (pts : Fin m → EuclideanSpace ℝ (Fin d))
    {μ : ℝ} (hμ : 0 < μ) (J : RealH1 Ω → ℝ) (reguGrad : RealH1 Ω → RealH1 Ω)
    (t ρ : ℝ) (α : RealH1 Ω) : LInftyDomain Ω :=
  pickAPointProj (Ω := Ω) P hmeas pts
    (TauCeti.W1p.value (sobolevGradStepPlusTikhonov hμ J reguGrad t ρ α))

/-- Every `pcSobolevGradStepLInfty` output lands in `piecewiseConstSubspace`. -/
theorem pcSobolevGradStepLInfty_mem_subspace (P : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (hmeas : ∀ j, MeasurableSet (P j)) (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (pts : Fin m → EuclideanSpace ℝ (Fin d)) {μ : ℝ} (hμ : 0 < μ) (J : RealH1 Ω → ℝ)
    (reguGrad : RealH1 Ω → RealH1 Ω) (t ρ : ℝ) (α : RealH1 Ω) :
    pcSobolevGradStepLInfty P hmeas pts hμ J reguGrad t ρ α ∈
      piecewiseConstSubspace Ω P hmeas hdisj :=
  pickAPointProj_mem_subspace P hmeas hdisj pts _

end PiecewiseConstantParametrization

/-! ### Section 5.2 Examples: Common Data and Examples 5.1, 5.2, and 5.3 -/

section Section52Examples

/-- Common source function `f(x₁, x₂) = x₁ + x₂ + 2` for Examples 5.1–5.3 (`main.tex:2069`). -/
@[expose] def squareSourceFun (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 + x 1 + 2

/-- Boundary data `g(x₁, x₂) = 1 + 0.5 sin(π x₁) sin(π x₂)` for Example 5.1 (`main.tex:2073`). -/
@[expose] def ex51BoundaryFun (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 + (1 / 2 : ℝ) * Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1)

/-- Boundary data `g(x₁, x₂) = exp(sin(π x₁) sin(π x₂))` for Examples 5.2 and 5.3
(`main.tex:2139, 2303`). -/
@[expose] def ex52BoundaryFun (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1))

/-! #### Example 5.1 (`ex:two_subregions`, `main.tex:2074-2089`) -/

/-- Two-subregion partition `Ω_L = {x₁ < 0}`, `Ω_R = {x₁ ≥ 0}` of Example 5.1. -/
@[expose] def ex51Partition : Fin 2 → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => {x | x 0 < 0}
  | 1 => {x | 0 ≤ x 0}

/-- Exact diffusion values `(0.75, 0.50)` for Example 5.1 (`main.tex:2081-2085`). -/
@[expose] def ex51Values : Fin 2 → ℝ
  | 0 => 3 / 4
  | 1 => 1 / 2

/-- Interior sampling points `(-0.95, 0)` and `(0.95, 0)` for Example 5.1 (`main.tex:2088`). -/
@[expose] def ex51Points : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => pt2 (-19 / 20) 0
  | 1 => pt2 (19 / 20) 0

/-- Each subregion of Example 5.1 is measurable. -/
theorem ex51Partition_measurable : ∀ j : Fin 2, MeasurableSet (ex51Partition j) := by
  intro j; fin_cases j
  · exact measurableSet_lt (PiLp.continuous_apply 2 _ 0).measurable measurable_const
  · exact measurableSet_le measurable_const (PiLp.continuous_apply 2 _ 0).measurable

/-- The two subregions of Example 5.1 are pairwise disjoint. -/
theorem ex51Partition_pairwise_disjoint :
    Pairwise fun i j ↦ Disjoint (ex51Partition i) (ex51Partition j) := by
  intro i j hij; rw [Set.disjoint_left]
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | (intro x h1 h2; simp only [ex51Partition, Set.mem_ofPred_eq] at h1 h2; linarith)

/-- The two subregions of Example 5.1 cover `squareDomain2D`. -/
theorem ex51Partition_cover :
    (squareDomain2D : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ⋃ j : Fin 2, ex51Partition j :=
  fun x _ ↦ by
    by_cases hx : x 0 < 0
    · exact Set.mem_iUnion.mpr ⟨0, hx⟩
    · exact Set.mem_iUnion.mpr ⟨1, le_of_not_gt hx⟩

/-- Both subregions of Example 5.1 have positive Lebesgue area inside `squareDomain2D`. -/
theorem ex51Partition_volume_pos :
    ∀ j : Fin 2,
      0 < volume (ex51Partition j ∩ (squareDomain2D : Set (EuclideanSpace ℝ (Fin 2)))) := by
  intro j; fin_cases j
  · refine lt_of_lt_of_le (by
      rw [volume_rect_prod measurableSet_Ioo measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo]
      norm_num) (measure_mono (s := {x | x 0 ∈ Set.Ioo (-1 : ℝ) 0 ∧ x 1 ∈ Set.Ioo (-1 : ℝ) 1}) ?_)
    exact fun x hx ↦ ⟨hx.1.2, ⟨hx.1.1, hx.1.2.trans zero_lt_one⟩, hx.2⟩
  · refine lt_of_lt_of_le (by
      rw [volume_rect_prod measurableSet_Ioo measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo]
      norm_num) (measure_mono (s := {x | x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (-1 : ℝ) 1}) ?_)
    exact fun x hx ↦ ⟨hx.1.1.le, ⟨by linarith [hx.1.1], hx.1.2⟩, hx.2⟩

/-- Both sampling points of Example 5.1 lie strictly inside their respective subregions of
`squareDomain2D`. -/
theorem ex51Points_mem :
    ∀ j : Fin 2,
      ex51Points j ∈ ex51Partition j ∩ (squareDomain2D : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro j; fin_cases j <;>
    simp only [ex51Points, ex51Partition, Set.mem_inter_iff, Set.mem_ofPred_eq, SetLike.mem_coe,
      mem_squareDomain2D_iff, pt2_zero, pt2_one, Set.mem_Ioo] <;>
    norm_num

/-- Exact piecewise-constant diffusion coefficient of Example 5.1 in `L^∞((-1, 1)²)`. -/
def ex51Coeff : LInftyDomain squareDomain2D :=
  piecewiseConstCoeff ex51Partition ex51Partition_measurable ex51Values

/-- Example 5.1 profile is admissible in `admissibleSet squareDomain2D (1/10) 2`, recovered
exactly by `Π_pc`, and its closed box `[1/5, 3/2]²` satisfies Assumption 2.9. -/
theorem ex51_admissible_and_recovery :
    ex51Coeff ∈ admissibleSet squareDomain2D (1 / 10) 2 ∧
    pickAPointProj (Ω := squareDomain2D) ex51Partition ex51Partition_measurable ex51Points
      (piecewiseConstFun ex51Partition ex51Values) = ex51Coeff ∧
    IsAdmissibleSubset squareDomain2D (1 / 10) 2
      (piecewiseConstBox squareDomain2D ex51Partition ex51Partition_measurable (1 / 5) (3 / 2)) :=
  ⟨piecewiseConstCoeff_mem_admissibleSet ex51Partition_measurable ex51Partition_pairwise_disjoint
      ex51Partition_cover (fun j ↦ by fin_cases j <;> dsimp only [ex51Values] <;> norm_num),
    pickAPointProj_piecewiseConstFun ex51Partition_measurable ex51Partition_pairwise_disjoint
      (fun j ↦ (ex51Points_mem j).1) ex51Values,
    isAdmissibleSubset_piecewiseConstBox ex51Partition_measurable ex51Partition_pairwise_disjoint
      ex51Partition_cover (by norm_num) (by norm_num) (by norm_num)⟩

/-- **Non-orthogonality of the pick-a-point projection `Π_pc` in `L²((-1, 1)²)`
(`main.tex:2032, 2067`)**: for the smooth test profile `f(x) = (x₀ - 0.95)²` and the indicator
`v = 1_{Ω_R}` in the piecewise-constant subspace, `⟪f - Π_pc(f), v⟫_{L²(Ω)} > 0`, showing that
`Π_pc` is not the `L²`-orthogonal projection onto the piecewise-constant subspace. -/
theorem pickAPointProj_ex51_not_l2_orthogonal :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : MemLp f 2
      (volume.restrict (squareDomain2D : Set (EuclideanSpace ℝ (Fin 2))))),
      ContDiff ℝ (⊤ : ℕ∞) f ∧
      ∃ v ∈ piecewiseConstSubspace squareDomain2D ex51Partition ex51Partition_measurable
          ex51Partition_pairwise_disjoint,
        ⟪hf.toLp f - lInftyToL2L volume_squareDomain2D_lt_top
            (pickAPointProj (Ω := squareDomain2D) ex51Partition ex51Partition_measurable
              ex51Points f),
          lInftyToL2L volume_squareDomain2D_lt_top v⟫_ℝ ≠ 0 := by
  let μΩ := volume.restrict (squareDomain2D : Set (EuclideanSpace ℝ (Fin 2)))
  have : IsFiniteMeasure μΩ :=
    ⟨by
      dsimp only [μΩ]
      simpa only [Measure.restrict_apply_univ] using volume_squareDomain2D_lt_top⟩
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0 - 19 / 20 : ℝ) ^ 2
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub contDiff_const).pow 2
  have hf_mem : MemLp f 2 μΩ := by
    refine MemLp.of_bound hf_smooth.continuous.aestronglyMeasurable 4 ?_
    filter_upwards [ae_restrict_mem squareDomain2D.isOpen.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hx0 : -1 < x 0 ∧ x 0 < 1 := hx.1
    dsimp only [f]; nlinarith
  let v : LInftyDomain squareDomain2D :=
    piecewiseConstCoeff ex51Partition ex51Partition_measurable ![0, 1]
  refine ⟨f, hf_mem, hf_smooth, v,
    (mem_piecewiseConstSubspace_iff ex51Partition ex51Partition_measurable
      ex51Partition_pairwise_disjoint v).mpr ⟨![0, 1], rfl⟩, ?_⟩
  have hinner_eq :
      ⟪hf_mem.toLp f - lInftyToL2L volume_squareDomain2D_lt_top
          (pickAPointProj (Ω := squareDomain2D) ex51Partition ex51Partition_measurable
            ex51Points f),
        lInftyToL2L volume_squareDomain2D_lt_top v⟫_ℝ =
      ∫ x in (squareDomain2D : Set (EuclideanSpace ℝ (Fin 2))),
        (ex51Partition 1).indicator f x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (hf_mem.toLp f) _, hf_mem.coeFn_toLp,
      lInftyToL2L_ae_eq volume_squareDomain2D_lt_top
        (pickAPointProj (Ω := squareDomain2D) ex51Partition ex51Partition_measurable
          ex51Points f),
      piecewiseConstCoeff_ae_eq (Ω := squareDomain2D) ex51Partition ex51Partition_measurable
        (fun j ↦ f (ex51Points j)),
      lInftyToL2L_ae_eq volume_squareDomain2D_lt_top v,
      piecewiseConstCoeff_ae_eq (Ω := squareDomain2D) ex51Partition ex51Partition_measurable
        ![0, 1]] with x hsub hf_x hp1 hp2 hv1 hv2
    rw [hsub, Pi.sub_apply, hf_x, hp1, pickAPointProj_def, hp2, hv1, hv2,
      RCLike.inner_apply, conj_trivial]
    by_cases hx1 : x ∈ ex51Partition 1
    · have hvx : piecewiseConstFun ex51Partition ![0, 1] x = 1 :=
        piecewiseConstFun_apply_of_mem ex51Partition_pairwise_disjoint ![0, 1] hx1
      have hpx : piecewiseConstFun ex51Partition (fun j ↦ f (ex51Points j)) x = 0 := by
        rw [piecewiseConstFun_apply_of_mem ex51Partition_pairwise_disjoint _ hx1]
        simp [f, ex51Points, pt2]
      rw [hvx, hpx, Set.indicator_of_mem hx1]; ring
    · have hx0 : x ∈ ex51Partition 0 := lt_of_not_ge (show ¬ (0 ≤ x 0) from hx1)
      have hvx : piecewiseConstFun ex51Partition ![0, 1] x = 0 :=
        piecewiseConstFun_apply_of_mem ex51Partition_pairwise_disjoint ![0, 1] hx0
      rw [hvx, Set.indicator_of_notMem hx1, zero_mul]
  rw [hinner_eq]
  let Rsub : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ x 1 ∈ Set.Ioo (-1 : ℝ) 1}
  have hRsub_meas : MeasurableSet Rsub :=
    (measurableSet_Ioo.preimage (PiLp.continuous_apply 2 _ 0).measurable).inter
      (measurableSet_Ioo.preimage (PiLp.continuous_apply 2 _ 1).measurable)
  have hRsub_sub : Rsub ⊆ (squareDomain2D : Set (EuclideanSpace ℝ (Fin 2))) := fun x hx ↦
    ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, hx.2⟩
  have hRsub_vol : volume Rsub = 1 := by
    have hvol := volume_rect_prod (s₀ := Set.Ioo (0 : ℝ) (1 / 2)) (s₁ := Set.Ioo (-1 : ℝ) 1)
      measurableSet_Ioo measurableSet_Ioo
    change volume Rsub = _ at hvol
    rw [hvol, Real.volume_Ioo, Real.volume_Ioo,
      show (1 / 2 : ℝ) - 0 = 1 / 2 by norm_num, show (1 : ℝ) - -1 = 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hint_ind : IntegrableOn ((ex51Partition 1).indicator f)
      (squareDomain2D : Set (EuclideanSpace ℝ (Fin 2))) volume :=
    (hf_mem.integrable one_le_two).indicator (ex51Partition_measurable 1)
  have h1 : ∫ _ in Rsub, ((9 / 20 : ℝ) ^ 2) ≤
      ∫ x in Rsub, (ex51Partition 1).indicator f x := by
    refine setIntegral_mono_on
      (integrableOn_const (hs := by rw [hRsub_vol]; exact ENNReal.one_ne_top))
      (hint_ind.mono_set hRsub_sub) hRsub_meas fun x hx ↦ ?_
    rw [Set.indicator_of_mem (show x ∈ ex51Partition 1 from hx.1.1.le)]
    dsimp only [f]; nlinarith [hx.1.2]
  have h2 : ∫ x in Rsub, (ex51Partition 1).indicator f x ≤
      ∫ x in (squareDomain2D : Set (EuclideanSpace ℝ (Fin 2))),
        (ex51Partition 1).indicator f x :=
    setIntegral_mono_set hint_ind
      (Eventually.of_forall fun x ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) x)
      (Eventually.of_forall hRsub_sub)
  have hconst : ∫ _ in Rsub, ((9 / 20 : ℝ) ^ 2) = (9 / 20 : ℝ) ^ 2 := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, hRsub_vol]; norm_num
  exact ne_of_gt (by linarith [h1, h2, hconst])

/-! #### Example 5.2 (Three-subregions case, `main.tex:2141-2161`) -/

/-- Three-subregion partition of `(-1, 1)²` into central disk `Ω_C`, left exterior `Ω_L`, and
right exterior `Ω_R` for radius `R` (`main.tex:2145-2147`). -/
@[expose] def ex52Partition (R : ℝ) : Fin 3 → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => {x | x 0 ^ 2 + x 1 ^ 2 ≤ R ^ 2}
  | 1 => {x | x 0 < 0 ∧ R ^ 2 < x 0 ^ 2 + x 1 ^ 2}
  | 2 => {x | 0 ≤ x 0 ∧ R ^ 2 < x 0 ^ 2 + x 1 ^ 2}

/-- Exact diffusion values `(1.5, 0.75, 0.50)` for Example 5.2 (`main.tex:2152-2157`). -/
@[expose] def ex52Values : Fin 3 → ℝ
  | 0 => 3 / 2
  | 1 => 3 / 4
  | 2 => 1 / 2

/-- Interior sampling points `(0, 0)`, `(-0.95, 0)`, `(0.95, 0)` for Example 5.2
(`main.tex:2159`). -/
@[expose] def ex52Points : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => pt2 0 0
  | 1 => pt2 (-19 / 20) 0
  | 2 => pt2 (19 / 20) 0

/-- Each subregion of Example 5.2 is measurable. -/
theorem ex52Partition_measurable (R : ℝ) : ∀ j : Fin 3, MeasurableSet (ex52Partition R j) := by
  have hsq : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 + x 1 ^ 2) :=
    ((PiLp.continuous_apply 2 _ 0).measurable.pow_const 2).add
      ((PiLp.continuous_apply 2 _ 1).measurable.pow_const 2)
  intro j; fin_cases j
  · exact measurableSet_le hsq measurable_const
  · exact (measurableSet_lt (PiLp.continuous_apply 2 _ 0).measurable measurable_const).inter
      (measurableSet_lt measurable_const hsq)
  · exact (measurableSet_le measurable_const (PiLp.continuous_apply 2 _ 0).measurable).inter
      (measurableSet_lt measurable_const hsq)

/-- The three subregions of Example 5.2 are pairwise disjoint. -/
theorem ex52Partition_pairwise_disjoint (R : ℝ) :
    Pairwise fun i j ↦ Disjoint (ex52Partition R i) (ex52Partition R j) := by
  intro i j hij; rw [Set.disjoint_left]
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | (intro x h1 h2; simp only [ex52Partition, Set.mem_ofPred_eq] at h1 h2; linarith)

/-- The three subregions of Example 5.2 cover `squareDomain2D`. -/
theorem ex52Partition_cover (R : ℝ) :
    (squareDomain2D : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ⋃ j : Fin 3, ex52Partition R j :=
  fun x _ ↦ by
    by_cases hr : x 0 ^ 2 + x 1 ^ 2 ≤ R ^ 2
    · exact Set.mem_iUnion.mpr ⟨0, hr⟩
    · have hgt : R ^ 2 < x 0 ^ 2 + x 1 ^ 2 := lt_of_not_ge hr
      by_cases hx : x 0 < 0
      · exact Set.mem_iUnion.mpr ⟨1, hx, hgt⟩
      · exact Set.mem_iUnion.mpr ⟨2, le_of_not_gt hx, hgt⟩

/-- For `0 < R < 0.95`, all three subregions of Example 5.2 have positive Lebesgue area in
`squareDomain2D`. -/
theorem ex52Partition_volume_pos {R : ℝ} (hR0 : 0 < R) (hR1 : R < 19 / 20) :
    ∀ j : Fin 3,
      0 < volume (ex52Partition R j ∩ (squareDomain2D : Set (EuclideanSpace ℝ (Fin 2)))) := by
  intro j; fin_cases j
  · let r : ℝ := R / 2
    have hr0 : 0 < r := half_pos hR0
    have hr1 : r < 1 := by dsimp only [r]; linarith
    refine lt_of_lt_of_le (by
      rw [volume_rect_prod measurableSet_Ioo measurableSet_Ioo, Real.volume_Ioo]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne'
        (ENNReal.ofReal_pos.mpr (by linarith)).ne')
      (measure_mono (s := {x | x 0 ∈ Set.Ioo (-r) r ∧ x 1 ∈ Set.Ioo (-r) r}) ?_)
    intro x hx
    refine ⟨?_, ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩,
      ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩
    change x 0 ^ 2 + x 1 ^ 2 ≤ R ^ 2
    have h0 : x 0 ^ 2 ≤ r ^ 2 := by nlinarith [hx.1.1, hx.1.2]
    have h1 : x 1 ^ 2 ≤ r ^ 2 := by nlinarith [hx.2.1, hx.2.2]
    dsimp only [r] at h0 h1; nlinarith
  · refine lt_of_lt_of_le (by
      rw [volume_rect_prod measurableSet_Ioo measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo]
      norm_num)
      (measure_mono (s := {x | x 0 ∈ Set.Ioo (-1 : ℝ) (-19 / 20) ∧ x 1 ∈ Set.Ioo (-1 : ℝ) 1}) ?_)
    exact fun x hx ↦ ⟨⟨by linarith [hx.1.2], by nlinarith [hx.1.2, sq_nonneg (x 1)]⟩,
      ⟨hx.1.1, by linarith [hx.1.2]⟩, hx.2⟩
  · refine lt_of_lt_of_le (by
      rw [volume_rect_prod measurableSet_Ioo measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo]
      norm_num)
      (measure_mono (s := {x | x 0 ∈ Set.Ioo (19 / 20 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (-1 : ℝ) 1}) ?_)
    exact fun x hx ↦ ⟨⟨by linarith [hx.1.1], by nlinarith [hx.1.1, sq_nonneg (x 1)]⟩,
      ⟨by linarith [hx.1.1], hx.1.2⟩, hx.2⟩

/-- For `0 < R < 0.95`, all three sampling points of Example 5.2 lie strictly inside their
respective subregions of `squareDomain2D`. -/
theorem ex52Points_mem {R : ℝ} (hR0 : 0 < R) (hR1 : R < 19 / 20) :
    ∀ j : Fin 3,
      ex52Points j ∈ ex52Partition R j ∩ (squareDomain2D : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro j; fin_cases j <;>
    simp only [ex52Points, ex52Partition, Set.mem_inter_iff, Set.mem_ofPred_eq, SetLike.mem_coe,
      mem_squareDomain2D_iff, pt2_zero, pt2_one, Set.mem_Ioo]
  · exact ⟨by nlinarith, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨⟨by norm_num, by nlinarith⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨⟨by norm_num, by nlinarith⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-- Exact piecewise-constant diffusion coefficient of Example 5.2 in `L^∞((-1, 1)²)`. -/
def ex52Coeff (R : ℝ) : LInftyDomain squareDomain2D :=
  piecewiseConstCoeff (ex52Partition R) (ex52Partition_measurable R) ex52Values

/-- Example 5.2 profile is admissible in `admissibleSet squareDomain2D (1/10) 2`, recovered
exactly by `Π_pc`, and its closed box `[1/5, 7/4]³` satisfies Assumption 2.9. -/
theorem ex52_admissible_and_recovery {R : ℝ} (hR0 : 0 < R) (hR1 : R < 19 / 20) :
    ex52Coeff R ∈ admissibleSet squareDomain2D (1 / 10) 2 ∧
    pickAPointProj (Ω := squareDomain2D) (ex52Partition R) (ex52Partition_measurable R) ex52Points
      (piecewiseConstFun (ex52Partition R) ex52Values) = ex52Coeff R ∧
    IsAdmissibleSubset squareDomain2D (1 / 10) 2
      (piecewiseConstBox squareDomain2D (ex52Partition R) (ex52Partition_measurable R)
        (1 / 5) (7 / 4)) :=
  ⟨piecewiseConstCoeff_mem_admissibleSet (ex52Partition_measurable R)
      (ex52Partition_pairwise_disjoint R) (ex52Partition_cover R)
      (fun j ↦ by fin_cases j <;> dsimp only [ex52Values] <;> norm_num),
    pickAPointProj_piecewiseConstFun (ex52Partition_measurable R)
      (ex52Partition_pairwise_disjoint R) (fun j ↦ (ex52Points_mem hR0 hR1 j).1) ex52Values,
    isAdmissibleSubset_piecewiseConstBox (ex52Partition_measurable R)
      (ex52Partition_pairwise_disjoint R) (ex52Partition_cover R)
      (by norm_num) (by norm_num) (by norm_num)⟩

/-! #### Example 5.3 (Four-subregions quadrant case, `main.tex:2305-2327`) -/

/-- Four-quadrant partition `Ω_{Q1}, Ω_{Q2}, Ω_{Q3}, Ω_{Q4}` of Example 5.3
(`main.tex:2309-2312`). -/
@[expose] def ex53Partition : Fin 4 → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => {x | 0 ≤ x 0 ∧ 0 ≤ x 1}
  | 1 => {x | x 0 < 0 ∧ 0 ≤ x 1}
  | 2 => {x | x 0 < 0 ∧ x 1 < 0}
  | 3 => {x | 0 ≤ x 0 ∧ x 1 < 0}

/-- Exact diffusion values `(0.25, 0.50, 0.75, 1.00)` for Example 5.3 (`main.tex:2317-2320`). -/
@[expose] def ex53Values : Fin 4 → ℝ
  | 0 => 1 / 4
  | 1 => 1 / 2
  | 2 => 3 / 4
  | 3 => 1

/-- Sampling points `(ξ, ξ), (-ξ, ξ), (-ξ, -ξ), (ξ, -ξ)` for Example 5.3
(`main.tex:2323-2326`). -/
@[expose] def ex53Points (ξ : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => pt2 ξ ξ
  | 1 => pt2 (-ξ) ξ
  | 2 => pt2 (-ξ) (-ξ)
  | 3 => pt2 ξ (-ξ)

/-- Each quadrant of Example 5.3 is measurable. -/
theorem ex53Partition_measurable : ∀ j : Fin 4, MeasurableSet (ex53Partition j) := by
  have h0 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (PiLp.continuous_apply 2 _ 0).measurable
  have h1 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (PiLp.continuous_apply 2 _ 1).measurable
  intro j; fin_cases j
  · exact (measurableSet_le measurable_const h0).inter (measurableSet_le measurable_const h1)
  · exact (measurableSet_lt h0 measurable_const).inter (measurableSet_le measurable_const h1)
  · exact (measurableSet_lt h0 measurable_const).inter (measurableSet_lt h1 measurable_const)
  · exact (measurableSet_le measurable_const h0).inter (measurableSet_lt h1 measurable_const)

/-- The four quadrants of Example 5.3 are pairwise disjoint. -/
theorem ex53Partition_pairwise_disjoint :
    Pairwise fun i j ↦ Disjoint (ex53Partition i) (ex53Partition j) := by
  intro i j hij; rw [Set.disjoint_left]
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | (intro x h1 h2; simp only [ex53Partition, Set.mem_ofPred_eq] at h1 h2; linarith)

/-- The four quadrants of Example 5.3 cover `squareDomain2D`. -/
theorem ex53Partition_cover :
    (squareDomain2D : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ⋃ j : Fin 4, ex53Partition j :=
  fun x _ ↦ by
    by_cases h0 : 0 ≤ x 0 <;> by_cases h1 : 0 ≤ x 1
    · exact Set.mem_iUnion.mpr ⟨0, h0, h1⟩
    · exact Set.mem_iUnion.mpr ⟨3, h0, lt_of_not_ge h1⟩
    · exact Set.mem_iUnion.mpr ⟨1, lt_of_not_ge h0, h1⟩
    · exact Set.mem_iUnion.mpr ⟨2, lt_of_not_ge h0, lt_of_not_ge h1⟩

private lemma volume_eq_one_of_sandwich {S : Set (EuclideanSpace ℝ (Fin 2))} {a₀ b₀ a₁ b₁ : ℝ}
    (hb0 : b₀ - a₀ = 1) (hb1 : b₁ - a₁ = 1)
    (hlo : {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo a₀ b₀ ∧ x 1 ∈ Set.Ioo a₁ b₁} ⊆ S)
    (hhi : S ⊆ {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc a₀ b₀ ∧ x 1 ∈ Set.Icc a₁ b₁}) :
    volume S = 1 :=
  le_antisymm
    ((measure_mono hhi).trans (by
      rw [volume_rect_prod measurableSet_Icc measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
        hb0, hb1]; norm_num))
    ((by
      rw [volume_rect_prod measurableSet_Ioo measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo,
        hb0, hb1]; norm_num : (1 : ℝ≥0∞) ≤ _).trans (measure_mono hlo))

/-- Each quadrant of `squareDomain2D` in Example 5.3 has exact Lebesgue area `1`. -/
theorem ex53Partition_volume :
    ∀ j : Fin 4,
      volume (ex53Partition j ∩ (squareDomain2D : Set (EuclideanSpace ℝ (Fin 2)))) = 1 := by
  intro j; fin_cases j
  · exact volume_eq_one_of_sandwich (a₀ := 0) (b₀ := 1) (a₁ := 0) (b₁ := 1) (by norm_num)
      (by norm_num)
      (fun x hx ↦ ⟨⟨hx.1.1.le, hx.2.1.le⟩, ⟨by linarith [hx.1.1], hx.1.2⟩,
        ⟨by linarith [hx.2.1], hx.2.2⟩⟩)
      (fun x hx ↦ ⟨⟨hx.1.1, hx.2.1.2.le⟩, ⟨hx.1.2, hx.2.2.2.le⟩⟩)
  · exact volume_eq_one_of_sandwich (a₀ := -1) (b₀ := 0) (a₁ := 0) (b₁ := 1) (by norm_num)
      (by norm_num)
      (fun x hx ↦ ⟨⟨hx.1.2, hx.2.1.le⟩, ⟨hx.1.1, by linarith [hx.1.2]⟩,
        ⟨by linarith [hx.2.1], hx.2.2⟩⟩)
      (fun x hx ↦ ⟨⟨hx.2.1.1.le, hx.1.1.le⟩, ⟨hx.1.2, hx.2.2.2.le⟩⟩)
  · exact volume_eq_one_of_sandwich (a₀ := -1) (b₀ := 0) (a₁ := -1) (b₁ := 0) (by norm_num)
      (by norm_num)
      (fun x hx ↦ ⟨⟨hx.1.2, hx.2.2⟩, ⟨hx.1.1, by linarith [hx.1.2]⟩,
        ⟨hx.2.1, by linarith [hx.2.2]⟩⟩)
      (fun x hx ↦ ⟨⟨hx.2.1.1.le, hx.1.1.le⟩, ⟨hx.2.2.1.le, hx.1.2.le⟩⟩)
  · exact volume_eq_one_of_sandwich (a₀ := 0) (b₀ := 1) (a₁ := -1) (b₁ := 0) (by norm_num)
      (by norm_num)
      (fun x hx ↦ ⟨⟨hx.1.1.le, hx.2.2⟩, ⟨by linarith [hx.1.1], hx.1.2⟩,
        ⟨hx.2.1, by linarith [hx.2.2]⟩⟩)
      (fun x hx ↦ ⟨⟨hx.1.1, hx.2.1.2.le⟩, ⟨hx.2.2.1.le, hx.1.2.le⟩⟩)

/-- For every `ξ ∈ (0, 1)`, all four sampling points of Example 5.3 lie strictly inside their
respective quadrants of `squareDomain2D`. -/
theorem ex53Points_mem {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ j : Fin 4,
      ex53Points ξ j ∈ ex53Partition j ∩ (squareDomain2D : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro j; fin_cases j <;>
    simp only [ex53Points, ex53Partition, Set.mem_inter_iff, Set.mem_ofPred_eq, SetLike.mem_coe,
      mem_squareDomain2D_iff, pt2_zero, pt2_one, Set.mem_Ioo] <;>
    exact ⟨⟨by linarith [hξ.1], by linarith [hξ.1]⟩,
      ⟨by linarith [hξ.1, hξ.2], by linarith [hξ.1, hξ.2]⟩,
      ⟨by linarith [hξ.1, hξ.2], by linarith [hξ.1, hξ.2]⟩⟩

/-- Exact piecewise-constant diffusion coefficient of Example 5.3 in `L^∞((-1, 1)²)`. -/
def ex53Coeff : LInftyDomain squareDomain2D :=
  piecewiseConstCoeff ex53Partition ex53Partition_measurable ex53Values

/-- Example 5.3 profile is admissible in `admissibleSet squareDomain2D (1/10) 2`, recovered
exactly by `Π_pc` for every `ξ ∈ (0, 1)`, and its closed box `[1/5, 3/2]⁴` satisfies
Assumption 2.9. -/
theorem ex53_admissible_and_recovery {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    ex53Coeff ∈ admissibleSet squareDomain2D (1 / 10) 2 ∧
    pickAPointProj (Ω := squareDomain2D) ex53Partition ex53Partition_measurable (ex53Points ξ)
      (piecewiseConstFun ex53Partition ex53Values) = ex53Coeff ∧
    IsAdmissibleSubset squareDomain2D (1 / 10) 2
      (piecewiseConstBox squareDomain2D ex53Partition ex53Partition_measurable (1 / 5) (3 / 2)) :=
  ⟨piecewiseConstCoeff_mem_admissibleSet ex53Partition_measurable ex53Partition_pairwise_disjoint
      ex53Partition_cover (fun j ↦ by fin_cases j <;> dsimp only [ex53Values] <;> norm_num),
    pickAPointProj_piecewiseConstFun ex53Partition_measurable ex53Partition_pairwise_disjoint
      (fun j ↦ (ex53Points_mem hξ j).1) ex53Values,
    isAdmissibleSubset_piecewiseConstBox ex53Partition_measurable ex53Partition_pairwise_disjoint
      ex53Partition_cover (by norm_num) (by norm_num) (by norm_num)⟩

end Section52Examples

end Papers.arxiv_2602_01656
