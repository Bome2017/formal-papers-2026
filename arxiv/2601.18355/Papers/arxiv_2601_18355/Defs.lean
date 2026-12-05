/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Bonafini, Van Phu Cuong Le, Riccardo
   Molinarolo, "On fractional semilinear wave equations in non-cylindrical domains",
   arXiv:2601.18355, https://arxiv.org/abs/2601.18355, DOI:
   https://doi.org/10.1016/j.jmaa.2026.130729. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18355.GeometryPotential
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Weak Solution Formulations and Wave Energies on Moving and Cylindrical Domains

Variational weak solution and wave energy definitions for the fractional semilinear wave equation
$\ddot{u} + (-\Delta)^s u + \nabla W(u) = f$ on non-cylindrical domains $\mathcal{O}$ (Section 3)
and cylindrical domains $(a, b) \times \Omega$ (Appendix A) of `arXiv:2601.18355v3`, formalized
under standard Lean axioms.

## Main declarations

* `IsNonCylTestFunction`, `IsNonCylTestFunction.eq_zero_endpoints_of_continuousOn`,
  `IsNonCylTestFunction.exists_continuousOn_Icc_eq_zero_endpoints`,
  `IsNonCylTestFunction.exists_uniformPartition_zeroOutside`.
* `IsNonCylWeakSolution`, `isNonCylWeakSolution_add_const_iff`, `nonCylEnergy`,
  `nonCylInitialEnergy`, `nonCylEnergy_zero_eq`, `nonCylEnergy_of_nonneg`,
  `nonCylInitialEnergy_of_nonneg`.
* `IsCylWeakSolutionOn`, `IsCylWeakSolution`, `isCylWeakSolutionOn_add_const_iff`,
  `isCylWeakSolution_add_const_iff`, `cylEnergy`, `cylEnergy_eq_nonCylInitialEnergy`,
  `cylEnergy_of_nonneg`.

## Source correspondence

`Revision_BoLeMo.tex` (`arXiv:2601.18355v3`):

* `\label{property of W}`: `isNonCylWeakSolution_add_const_iff`,
  `isCylWeakSolutionOn_add_const_iff`, `isCylWeakSolution_add_const_iff`.
* `\label{defweaksolu}`, `\label{def eq u weak sol}`, `\label{def energy}`, `\label{def:weak}`:
  `IsNonCylTestFunction`, `IsNonCylTestFunction.eq_zero_endpoints_of_continuousOn`,
  `IsNonCylTestFunction.exists_continuousOn_Icc_eq_zero_endpoints`,
  `IsNonCylTestFunction.exists_uniformPartition_zeroOutside`, `IsNonCylWeakSolution`,
  `nonCylEnergy`, `nonCylInitialEnergy`, `nonCylEnergy_zero_eq`, `nonCylEnergy_of_nonneg`,
  `nonCylInitialEnergy_of_nonneg`, `IsCylWeakSolutionOn`, `IsCylWeakSolution`, `cylEnergy`,
  `cylEnergy_eq_nonCylInitialEnergy`, `cylEnergy_of_nonneg`.
-/

public section
noncomputable section
namespace Papers.arxiv_2601_18355

open Bornology Filter FractionalSobolev Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Non-Cylindrical and Cylindrical Weak Solutions and Energies -/

/-- Admissible test-function pair `(φ, φ')` on `nonCylindricalDomain T Ω` vanishing outside some
space-time closed set `K ⊆ nonCylindricalDomain T Ω`. -/
def IsNonCylTestFunction (d m : ℕ) (s T : ℝ) (Ω : ℝ → Set (EuclideanSpace ℝ (Fin d)))
    (φ : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s (Ω T))
    (φ' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω T))) : Prop :=
  Integrable φ (volume.restrict (Ioo 0 T)) ∧ Integrable φ' (volume.restrict (Ioo 0 T)) ∧
    HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s (Ω T) (φ t)) φ' 1 ∧
    ∃ K : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))), IsClosed K ∧
      K ⊆ nonCylindricalDomain T Ω ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume,
        WithLp.toLp 2 (t, x) ∉ K → (φ t).1.toLp x = 0
theorem isNonCylTestFunction_def (d m : ℕ) (s T : ℝ) (Ω : ℝ → Set (EuclideanSpace ℝ (Fin d)))
    (φ : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s (Ω T))
    (φ' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω T))) :
    IsNonCylTestFunction d m s T Ω φ φ' =
      (Integrable φ (volume.restrict (Ioo 0 T)) ∧ Integrable φ' (volume.restrict (Ioo 0 T)) ∧
        HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
          (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s (Ω T) (φ t)) φ' 1 ∧
        ∃ K : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))), IsClosed K ∧
          K ⊆ nonCylindricalDomain T Ω ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume,
            WithLp.toLp 2 (t, x) ∉ K → (φ t).1.toLp x = 0) := by rfl

section WeakDefs
variable {d m : ℕ}

section TestProps
variable {s T : ℝ} {Ω : ℝ → Set (EuclideanSpace ℝ (Fin d))}
  {φ : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s (Ω T)}
  {φ' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω T))}
@[simp, grind =] theorem isNonCylTestFunction_iff :
    IsNonCylTestFunction d m s T Ω φ φ' ↔
      Integrable φ (volume.restrict (Ioo 0 T)) ∧ Integrable φ' (volume.restrict (Ioo 0 T)) ∧
        HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
          (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s (Ω T) (φ t)) φ' 1 ∧
        ∃ K : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))), IsClosed K ∧
          K ⊆ nonCylindricalDomain T Ω ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume,
            WithLp.toLp 2 (t, x) ∉ K → (φ t).1.toLp x = 0 := by rfl
/-- Every continuous representative `φ_cont ∈ C([0, T]; L²(Ω_T))` of an admissible non-cylindrical
test function `(φ, φ')` vanishes at `t = 0` and `t = T`. -/
theorem IsNonCylTestFunction.eq_zero_endpoints_of_continuousOn (hT : 0 < T)
    (hmono : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T → Ω t₁ ⊆ Ω t₂) (hbdd : IsBounded (Ω T))
    {φ_cont : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω T))}
    (hφ : IsNonCylTestFunction d m s T Ω φ φ') (hcont : ContinuousOn φ_cont (Icc 0 T))
    (hae : (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s (Ω T) (φ t))
      =ᵐ[volume.restrict (Ioo 0 T)] φ_cont) : φ_cont 0 = 0 ∧ φ_cont T = 0 := by
  obtain ⟨-, -, -, K, hK_closed, hK_sub, hK_zero⟩ := hφ
  obtain ⟨δ, hδ_pos, hδ_lt, hK_margin⟩ :=
    exists_time_margin_of_isClosed_subset_nonCylindricalDomain hT hmono hbdd hK_closed hK_sub
  have hzero_of_disj : ∀ {a b : ℝ}, a < b → 0 ≤ a → b ≤ T →
      (∀ t ∈ Ioo a b, ∀ p ∈ K, p.fst ≠ t) → EqOn φ_cont 0 (Icc a b) := by
    intro a b hab ha0 hbT hdisj
    have hsub : Ioo a b ⊆ Ioo 0 T := Ioo_subset_Ioo ha0 hbT
    have hae_ab : φ_cont =ᵐ[volume.restrict (Ioo a b)] 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hae,
        ae_restrict_of_ae_restrict_of_subset hsub hK_zero,
        ae_restrict_mem measurableSet_Ioo] with t ht_eq ht_zero ht_ab
      rw [Pi.zero_apply, ← ht_eq]; refine Lp.ext ?_
      filter_upwards [VecFracSobolev.toL2DomainCLM_ae (φ t), ae_restrict_of_ae ht_zero,
        Lp.coeFn_zero (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω T))] with x hx1 hx2 hx0
      rw [hx1, hx0, Pi.zero_apply]; exact hx2 fun hmemK ↦ hdisj t ht_ab _ hmemK rfl
    have hsub_Icc : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha0 hbT
    exact (Measure.eqOn_open_of_ae_eq hae_ab isOpen_Ioo
      (hcont.mono (Ioo_subset_Icc_self.trans hsub_Icc)) continuousOn_const).of_subset_closure
      (hcont.mono hsub_Icc) continuousOn_const Ioo_subset_Icc_self (closure_Ioo hab.ne).ge
  exact ⟨hzero_of_disj hδ_pos le_rfl (by linarith)
      (fun t ht p hpK hpt ↦ (hpt ▸ (hK_margin p hpK).1).not_gt ht.2) ⟨le_rfl, hδ_pos.le⟩,
    hzero_of_disj (by linarith : T - δ < T) (by linarith) le_rfl
      (fun t ht p hpK hpt ↦ (hpt ▸ (hK_margin p hpK).2).not_gt ht.1) ⟨by linarith, le_rfl⟩⟩
/-- Every admissible non-cylindrical test function `(φ, φ')` admits `φ_cont ∈ C([0, T]; L²(Ω_T))`
satisfying `φ_cont 0 = 0` and `φ_cont T = 0`. -/
theorem IsNonCylTestFunction.exists_continuousOn_Icc_eq_zero_endpoints (hT : 0 < T)
    (hmono : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T → Ω t₁ ⊆ Ω t₂) (hbdd : IsBounded (Ω T))
    (hφ : IsNonCylTestFunction d m s T Ω φ φ') :
    ∃ φ_cont : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω T)),
      ContinuousOn φ_cont (Icc 0 T) ∧
      (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s (Ω T) (φ t))
        =ᵐ[volume.restrict (Ioo 0 T)] φ_cont ∧ φ_cont 0 = 0 ∧ φ_cont T = 0 := by
  obtain ⟨φ_cont, hcont, hae⟩ := hφ.2.2.1.exists_continuousOn_ae_eq hφ.2.1
  obtain ⟨h0, hT_eq⟩ := hφ.eq_zero_endpoints_of_continuousOn hT hmono hbdd hcont hae
  exact ⟨φ_cont, hcont, hae, h0, hT_eq⟩
/-- Uniform-partition spatial support exhaustion for an admissible non-cylindrical test function. -/
theorem IsNonCylTestFunction.exists_uniformPartition_zeroOutside (hT : 0 < T)
    (hmono : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T → Ω t₁ ⊆ Ω t₂)
    (hOpen : IsOpen (nonCylindricalDomain T Ω)) (hbdd : IsBounded (Ω T))
    (hφ : IsNonCylTestFunction d m s T Ω φ φ') :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ∀ᵐ t ∂volume.restrict (Ioo (uniformPartitionTime T n (k - 1)) (uniformPartitionTime T n k)),
        (φ t).1 ∈ VecFracSobolev.zeroOutsideSubmodule _ m s
          (Ω (uniformPartitionTime T n (k - 1))) := by
  obtain ⟨-, -, -, K, hK_closed, hK_sub, hK_zero⟩ := hφ
  obtain ⟨N, hN1, hN_exh⟩ :=
    exists_uniformPartition_slice_mem_of_isClosed_subset hT hmono hOpen hbdd hK_closed hK_sub
  refine ⟨N, hN1, fun n hn k hk1 hkn ↦ ?_⟩
  have hsub_Ioo : Ioo (uniformPartitionTime T n (k - 1)) (uniformPartitionTime T n k) ⊆ Ioo 0 T :=
    Ioo_subset_Ioo (uniformPartitionTime_mem_Icc hT.le (Nat.sub_le k 1 |>.trans hkn)).1
      (uniformPartitionTime_mem_Icc hT.le hkn).2
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_Ioo hK_zero,
    ae_restrict_mem measurableSet_Ioo] with t ht_zero ht_slab
  rw [VecFracSobolev.mem_zeroOutsideSubmodule_iff]
  filter_upwards [ht_zero] with x hx_zero hx_not_mem
  exact hx_zero fun hmemK ↦
    hx_not_mem (hN_exh n hn (WithLp.toLp 2 (t, x)) hmemK k hk1 hkn (Ioo_subset_Icc_self ht_slab))
end TestProps

section NonCylExplicit
variable (T s : ℝ) (Ω : ℝ → Set (EuclideanSpace ℝ (Fin d))) (W : EuclideanSpace ℝ (Fin m) → ℝ)
  (f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
  (u₀ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s (Ω 0))
  (v₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω 0)))
  (u : ℝ → VecFracSobolev (EuclideanSpace ℝ (Fin d)) m s)
  (u' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
/-- Weak solution `(u, u')` to `ü + (-Δ)^s u + ∇W(u) = f` on `nonCylindricalDomain T Ω` with
homogeneous exterior Dirichlet condition and initial data `(u₀, v₀)` on `Ω(0)`. -/
def IsNonCylWeakSolution : Prop :=
  MemLp u ⊤ (volume.restrict (Ioo 0 T)) ∧
    (∀ t ∈ Icc 0 T, u t ∈ VecFracSobolev.zeroOutsideSubmodule _ m s (Ω t)) ∧
    MemLp u' ⊤ (volume.restrict (Ioo 0 T)) ∧ (∀ t ∈ Icc 0 T, ∀ᵐ x ∂volume, x ∉ Ω t → u' t x = 0) ∧
    HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ LpToLpRestrictCLM _ _ ℝ volume 2 (Ω T) (u t).toLp)
      (fun t ↦ LpToLpRestrictCLM _ _ ℝ volume 2 (Ω T) (u' t)) 1 ∧
    ContinuousOn (fun t ↦ LpToLpRestrictCLM _ _ ℝ volume 2 (Ω T) (u t).toLp) (Icc 0 T) ∧
    ContinuousOn (fun t ↦ VecFracSobolev.l2ToDualCLM _ m s (Ω 0)
      (LpToLpRestrictCLM _ _ ℝ volume 2 (Ω 0) (u' t))) (Icc 0 T) ∧
    u 0 = u₀.1 ∧ LpToLpRestrictCLM _ _ ℝ volume 2 (Ω 0) (u' 0) = v₀ ∧
    ∀ φ φ', IsNonCylTestFunction d m s T Ω φ φ' →
      -(∫ t in Ioo 0 T, ⟪LpToLpRestrictCLM _ _ ℝ volume 2 (Ω T) (u' t), φ' t⟫_ℝ) +
        (∫ t in Ioo 0 T, (u t).fracDirichletForm (φ t).1) +
        (∫ t in Ioo 0 T, ∫ x in Ω T, ⟪gradient W ((u t).toLp x), (φ t).1.toLp x⟫_ℝ) =
      ∫ t in Ioo 0 T, ⟪LpToLpRestrictCLM _ _ ℝ volume 2 (Ω T) (f t),
        VecFracSobolev.toL2DomainCLM _ m s (Ω T) (φ t)⟫_ℝ
theorem isNonCylWeakSolution_def : IsNonCylWeakSolution T s Ω W f u₀ v₀ u u' =
    (MemLp u ⊤ (volume.restrict (Ioo 0 T)) ∧
      (∀ t ∈ Icc 0 T, u t ∈ VecFracSobolev.zeroOutsideSubmodule _ m s (Ω t)) ∧
      MemLp u' ⊤ (volume.restrict (Ioo 0 T)) ∧ (∀ t ∈ Icc 0 T, ∀ᵐ x ∂volume, x ∉ Ω t → u' t x = 0) ∧
      HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
        (fun t ↦ LpToLpRestrictCLM _ _ ℝ volume 2 (Ω T) (u t).toLp)
        (fun t ↦ LpToLpRestrictCLM _ _ ℝ volume 2 (Ω T) (u' t)) 1 ∧
      ContinuousOn (fun t ↦ LpToLpRestrictCLM _ _ ℝ volume 2 (Ω T) (u t).toLp) (Icc 0 T) ∧
      ContinuousOn (fun t ↦ VecFracSobolev.l2ToDualCLM _ m s (Ω 0)
        (LpToLpRestrictCLM _ _ ℝ volume 2 (Ω 0) (u' t))) (Icc 0 T) ∧
      u 0 = u₀.1 ∧ LpToLpRestrictCLM _ _ ℝ volume 2 (Ω 0) (u' 0) = v₀ ∧
      ∀ φ φ', IsNonCylTestFunction d m s T Ω φ φ' →
        -(∫ t in Ioo 0 T, ⟪LpToLpRestrictCLM _ _ ℝ volume 2 (Ω T) (u' t), φ' t⟫_ℝ) +
          (∫ t in Ioo 0 T, (u t).fracDirichletForm (φ t).1) +
          (∫ t in Ioo 0 T, ∫ x in Ω T, ⟪gradient W ((u t).toLp x), (φ t).1.toLp x⟫_ℝ) =
        ∫ t in Ioo 0 T, ⟪LpToLpRestrictCLM _ _ ℝ volume 2 (Ω T) (f t),
          VecFracSobolev.toL2DomainCLM _ m s (Ω T) (φ t)⟫_ℝ) := by rfl
end NonCylExplicit
/-- Instantaneous wave energy on the moving domain `Ω(t)`. -/
def nonCylEnergy {s : ℝ} (Ω : ℝ → Set (EuclideanSpace ℝ (Fin d))) (W : EuclideanSpace ℝ (Fin m) → ℝ)
    (u : ℝ → VecFracSobolev (EuclideanSpace ℝ (Fin d)) m s)
    (u' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (t : ℝ) : ℝ := (1 / 2 : ℝ) * ‖LpToLpRestrictCLM _ _ ℝ volume 2 (Ω t) (u' t)‖ ^ 2 +
  (1 / 2 : ℝ) * (u t).fracSeminormSq + ∫ x in Ω t, |W ((u t).toLp x)|
theorem nonCylEnergy_def {s : ℝ} (Ω : ℝ → Set (EuclideanSpace ℝ (Fin d)))
    (W : EuclideanSpace ℝ (Fin m) → ℝ) (u : ℝ → VecFracSobolev (EuclideanSpace ℝ (Fin d)) m s)
    (u' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (t : ℝ) : nonCylEnergy Ω W u u' t =
  (1 / 2 : ℝ) * ‖LpToLpRestrictCLM _ _ ℝ volume 2 (Ω t) (u' t)‖ ^ 2 +
    (1 / 2 : ℝ) * (u t).fracSeminormSq + ∫ x in Ω t, |W ((u t).toLp x)| := by rfl
/-- Initial wave energy `E₀ = (1/2) ‖v₀‖²_{L²(Ω₀)} + (1/2) [u₀]_s² + ‖W(u₀)‖_{L¹(Ω₀)}` on `Ω₀`. -/
def nonCylInitialEnergy {s : ℝ} (Ω₀ : Set (EuclideanSpace ℝ (Fin d)))
    (W : EuclideanSpace ℝ (Fin m) → ℝ)
    (u₀ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω₀)
    (v₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω₀)) : ℝ :=
  (1 / 2 : ℝ) * ‖v₀‖ ^ 2 + (1 / 2 : ℝ) * u₀.1.fracSeminormSq + ∫ x in Ω₀, |W (u₀.1.toLp x)|
theorem nonCylInitialEnergy_def {s : ℝ} (Ω₀ : Set (EuclideanSpace ℝ (Fin d)))
    (W : EuclideanSpace ℝ (Fin m) → ℝ)
    (u₀ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω₀)
    (v₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω₀)) : nonCylInitialEnergy Ω₀ W u₀ v₀ =
  (1 / 2 : ℝ) * ‖v₀‖ ^ 2 + (1 / 2 : ℝ) * u₀.1.fracSeminormSq + ∫ x in Ω₀, |W (u₀.1.toLp x)| := by
  rfl
/-- For `W ≥ 0`, `|W|` inside `nonCylEnergy` simplifies to `W`. -/
theorem nonCylEnergy_of_nonneg {s : ℝ} (Ω : ℝ → Set (EuclideanSpace ℝ (Fin d)))
    {W : EuclideanSpace ℝ (Fin m) → ℝ} (hW : ∀ y, 0 ≤ W y)
    (u : ℝ → VecFracSobolev (EuclideanSpace ℝ (Fin d)) m s)
    (u' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (t : ℝ) : nonCylEnergy Ω W u u' t =
  (1 / 2 : ℝ) * ‖LpToLpRestrictCLM _ _ ℝ volume 2 (Ω t) (u' t)‖ ^ 2 +
    (1 / 2 : ℝ) * (u t).fracSeminormSq + ∫ x in Ω t, W ((u t).toLp x) := by
  rw [nonCylEnergy_def]; simp_rw [abs_of_nonneg (hW _)]
/-- For `W ≥ 0`, `|W|` inside `nonCylInitialEnergy` simplifies to `W`. -/
theorem nonCylInitialEnergy_of_nonneg {s : ℝ} (Ω₀ : Set (EuclideanSpace ℝ (Fin d)))
    {W : EuclideanSpace ℝ (Fin m) → ℝ} (hW : ∀ y, 0 ≤ W y)
    (u₀ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω₀)
    (v₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω₀)) : nonCylInitialEnergy Ω₀ W u₀ v₀ =
  (1 / 2 : ℝ) * ‖v₀‖ ^ 2 + (1 / 2 : ℝ) * u₀.1.fracSeminormSq + ∫ x in Ω₀, W (u₀.1.toLp x) := by
  rw [nonCylInitialEnergy_def]; simp_rw [abs_of_nonneg (hW _)]

section NonCylAPI
variable {T s : ℝ} {Ω : ℝ → Set (EuclideanSpace ℝ (Fin d))} {W : EuclideanSpace ℝ (Fin m) → ℝ}
  {f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
  {u₀ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s (Ω 0)}
  {v₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω 0))}
  {u : ℝ → VecFracSobolev (EuclideanSpace ℝ (Fin d)) m s}
  {u' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
@[simp, grind =] theorem isNonCylWeakSolution_iff : IsNonCylWeakSolution T s Ω W f u₀ v₀ u u' ↔
    MemLp u ⊤ (volume.restrict (Ioo 0 T)) ∧
      (∀ t ∈ Icc 0 T, u t ∈ VecFracSobolev.zeroOutsideSubmodule _ m s (Ω t)) ∧
      MemLp u' ⊤ (volume.restrict (Ioo 0 T)) ∧ (∀ t ∈ Icc 0 T, ∀ᵐ x ∂volume, x ∉ Ω t → u' t x = 0) ∧
      HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
        (fun t ↦ LpToLpRestrictCLM _ _ ℝ volume 2 (Ω T) (u t).toLp)
        (fun t ↦ LpToLpRestrictCLM _ _ ℝ volume 2 (Ω T) (u' t)) 1 ∧
      ContinuousOn (fun t ↦ LpToLpRestrictCLM _ _ ℝ volume 2 (Ω T) (u t).toLp) (Icc 0 T) ∧
      ContinuousOn (fun t ↦ VecFracSobolev.l2ToDualCLM _ m s (Ω 0)
        (LpToLpRestrictCLM _ _ ℝ volume 2 (Ω 0) (u' t))) (Icc 0 T) ∧
      u 0 = u₀.1 ∧ LpToLpRestrictCLM _ _ ℝ volume 2 (Ω 0) (u' 0) = v₀ ∧
      ∀ φ φ', IsNonCylTestFunction d m s T Ω φ φ' →
        -(∫ t in Ioo 0 T, ⟪LpToLpRestrictCLM _ _ ℝ volume 2 (Ω T) (u' t), φ' t⟫_ℝ) +
          (∫ t in Ioo 0 T, (u t).fracDirichletForm (φ t).1) +
          (∫ t in Ioo 0 T, ∫ x in Ω T, ⟪gradient W ((u t).toLp x), (φ t).1.toLp x⟫_ℝ) =
        ∫ t in Ioo 0 T, ⟪LpToLpRestrictCLM _ _ ℝ volume 2 (Ω T) (f t),
          VecFracSobolev.toL2DomainCLM _ m s (Ω T) (φ t)⟫_ℝ := by rfl
/-- Shifting `W` by a constant `c : ℝ` leaves `IsNonCylWeakSolution` invariant. -/
theorem isNonCylWeakSolution_add_const_iff (c : ℝ) :
    IsNonCylWeakSolution T s Ω (fun y ↦ W y + c) f u₀ v₀ u u' ↔
      IsNonCylWeakSolution T s Ω W f u₀ v₀ u u' := by
  rw [isNonCylWeakSolution_def, isNonCylWeakSolution_def, gradient_add_const]
/-- When `(u 0, u' 0)` attains `(u₀, v₀)` on `Ω(0)`, `nonCylEnergy` at `0` equals
`nonCylInitialEnergy`. -/
theorem nonCylEnergy_zero_eq (hu0 : u 0 = u₀.1)
    (hv0 : LpToLpRestrictCLM _ _ ℝ volume 2 (Ω 0) (u' 0) = v₀) :
    nonCylEnergy Ω W u u' 0 = nonCylInitialEnergy (Ω 0) W u₀ v₀ := by
  rw [nonCylEnergy_def, nonCylInitialEnergy_def, hu0, hv0]
end NonCylAPI

section CylOnExplicit
variable (a b s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) (W : EuclideanSpace ℝ (Fin m) → ℝ)
  (f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω))
  (u₀ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω)
  (v₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω))
  (u : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω)
  (u' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω))
  (u'' : ℝ → StrongDual ℝ (VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω))
/-- Weak solution `(u, u', u'')` on `[a, b] × Ω` with initial data `(u₀, v₀)` at `t = a`. -/
def IsCylWeakSolutionOn : Prop :=
  MemLp u ⊤ (volume.restrict (Ioo a b)) ∧ MemLp u' ⊤ (volume.restrict (Ioo a b)) ∧
    MemLp u'' ⊤ (volume.restrict (Ioo a b)) ∧
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (u t)) u' 1 ∧
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ VecFracSobolev.l2ToDualCLM _ m s Ω (u' t)) u'' 1 ∧ u a = u₀ ∧ u' a = v₀ ∧
    ∀ (φ : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω)
      (φ_cont φ' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)),
      Integrable φ (volume.restrict (Ioo a b)) → Integrable φ' (volume.restrict (Ioo a b)) →
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
        (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (φ t)) φ' 1 → ContinuousOn φ_cont (Icc a b) →
      (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (φ t)) =ᵐ[volume.restrict (Ioo a b)] φ_cont →
      -(∫ t in Ioo a b, ⟪u' t, φ' t⟫_ℝ) + (∫ t in Ioo a b, (u t).1.fracDirichletForm (φ t).1) +
          (∫ t in Ioo a b, ∫ x in Ω, ⟪gradient W ((u t).1.toLp x), (φ t).1.toLp x⟫_ℝ) =
        ⟪u' a, φ_cont a⟫_ℝ - ⟪u' b, φ_cont b⟫_ℝ +
          ∫ t in Ioo a b, ⟪f t, VecFracSobolev.toL2DomainCLM _ m s Ω (φ t)⟫_ℝ
theorem isCylWeakSolutionOn_def : IsCylWeakSolutionOn a b s Ω W f u₀ v₀ u u' u'' =
    (MemLp u ⊤ (volume.restrict (Ioo a b)) ∧ MemLp u' ⊤ (volume.restrict (Ioo a b)) ∧
      MemLp u'' ⊤ (volume.restrict (Ioo a b)) ∧
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
        (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (u t)) u' 1 ∧
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
        (fun t ↦ VecFracSobolev.l2ToDualCLM _ m s Ω (u' t)) u'' 1 ∧ u a = u₀ ∧ u' a = v₀ ∧
      ∀ (φ : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω)
        (φ_cont φ' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)),
        Integrable φ (volume.restrict (Ioo a b)) → Integrable φ' (volume.restrict (Ioo a b)) →
        HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
          (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (φ t)) φ' 1 →
        ContinuousOn φ_cont (Icc a b) → (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (φ t))
          =ᵐ[volume.restrict (Ioo a b)] φ_cont →
        -(∫ t in Ioo a b, ⟪u' t, φ' t⟫_ℝ) + (∫ t in Ioo a b, (u t).1.fracDirichletForm (φ t).1) +
            (∫ t in Ioo a b, ∫ x in Ω, ⟪gradient W ((u t).1.toLp x), (φ t).1.toLp x⟫_ℝ) =
          ⟪u' a, φ_cont a⟫_ℝ - ⟪u' b, φ_cont b⟫_ℝ +
            ∫ t in Ioo a b, ⟪f t, VecFracSobolev.toL2DomainCLM _ m s Ω (φ t)⟫_ℝ) := by rfl
end CylOnExplicit

section CylZeroExplicit
variable (T s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) (W : EuclideanSpace ℝ (Fin m) → ℝ)
  (f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω))
  (u₀ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω)
  (v₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω))
  (u : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω)
  (u' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω))
  (u'' : ℝ → StrongDual ℝ (VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω))
/-- Weak solution `(u, u', u'')` on `[0, T] × Ω` (`IsCylWeakSolutionOn 0 T ...`). -/
def IsCylWeakSolution : Prop := IsCylWeakSolutionOn 0 T s Ω W f u₀ v₀ u u' u''
theorem isCylWeakSolution_def : IsCylWeakSolution T s Ω W f u₀ v₀ u u' u'' =
    IsCylWeakSolutionOn 0 T s Ω W f u₀ v₀ u u' u'' := by rfl
end CylZeroExplicit

section CylAPI
variable {a b T s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {W : EuclideanSpace ℝ (Fin m) → ℝ}
  {f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
  {u₀ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω}
  {v₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
  {u : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω}
  {u' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
  {u'' : ℝ → StrongDual ℝ (VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω)}
@[simp, grind =] theorem isCylWeakSolutionOn_iff :
    IsCylWeakSolutionOn a b s Ω W f u₀ v₀ u u' u'' ↔
      MemLp u ⊤ (volume.restrict (Ioo a b)) ∧ MemLp u' ⊤ (volume.restrict (Ioo a b)) ∧
        MemLp u'' ⊤ (volume.restrict (Ioo a b)) ∧
        HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
          (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (u t)) u' 1 ∧
        HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
          (fun t ↦ VecFracSobolev.l2ToDualCLM _ m s Ω (u' t)) u'' 1 ∧ u a = u₀ ∧ u' a = v₀ ∧
        ∀ (φ : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω)
          (φ_cont φ' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)),
          Integrable φ (volume.restrict (Ioo a b)) → Integrable φ' (volume.restrict (Ioo a b)) →
          HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
            (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (φ t)) φ' 1 →
          ContinuousOn φ_cont (Icc a b) → (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (φ t))
            =ᵐ[volume.restrict (Ioo a b)] φ_cont →
          -(∫ t in Ioo a b, ⟪u' t, φ' t⟫_ℝ) + (∫ t in Ioo a b, (u t).1.fracDirichletForm (φ t).1) +
              (∫ t in Ioo a b, ∫ x in Ω, ⟪gradient W ((u t).1.toLp x), (φ t).1.toLp x⟫_ℝ) =
            ⟪u' a, φ_cont a⟫_ℝ - ⟪u' b, φ_cont b⟫_ℝ +
              ∫ t in Ioo a b, ⟪f t, VecFracSobolev.toL2DomainCLM _ m s Ω (φ t)⟫_ℝ := by rfl
/-- Shifting `W` by a constant leaves `IsCylWeakSolutionOn` invariant. -/
theorem isCylWeakSolutionOn_add_const_iff (c : ℝ) :
    IsCylWeakSolutionOn a b s Ω (fun y ↦ W y + c) f u₀ v₀ u u' u'' ↔
      IsCylWeakSolutionOn a b s Ω W f u₀ v₀ u u' u'' := by
  rw [isCylWeakSolutionOn_def, isCylWeakSolutionOn_def, gradient_add_const]
@[simp, grind =] theorem isCylWeakSolution_iff :
    IsCylWeakSolution T s Ω W f u₀ v₀ u u' u'' ↔
      IsCylWeakSolutionOn 0 T s Ω W f u₀ v₀ u u' u'' := by rfl
/-- Shifting `W` by a constant leaves `IsCylWeakSolution` invariant. -/
theorem isCylWeakSolution_add_const_iff (c : ℝ) :
    IsCylWeakSolution T s Ω (fun y ↦ W y + c) f u₀ v₀ u u' u'' ↔
      IsCylWeakSolution T s Ω W f u₀ v₀ u u' u'' := isCylWeakSolutionOn_add_const_iff c
end CylAPI
/-- Cylindrical wave energy `E(u, v) = (1/2) ‖v‖²_{L²(Ω)} + (1/2) [u]_s² + ‖W(u)‖_{L¹(Ω)}`. -/
def cylEnergy {s : ℝ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (W : EuclideanSpace ℝ (Fin m) → ℝ)
    (u : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω)
    (v : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) : ℝ :=
  (1 / 2 : ℝ) * ‖v‖ ^ 2 + (1 / 2 : ℝ) * u.1.fracSeminormSq + ∫ x in Ω, |W (u.1.toLp x)|
theorem cylEnergy_def {s : ℝ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (W : EuclideanSpace ℝ (Fin m) → ℝ)
    (u : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω)
    (v : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) : cylEnergy Ω W u v =
  (1 / 2 : ℝ) * ‖v‖ ^ 2 + (1 / 2 : ℝ) * u.1.fracSeminormSq + ∫ x in Ω, |W (u.1.toLp x)| := by rfl
@[simp, grind =] theorem cylEnergy_eq_nonCylInitialEnergy {s : ℝ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (W : EuclideanSpace ℝ (Fin m) → ℝ)
    (u : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω)
    (v : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    cylEnergy Ω W u v = nonCylInitialEnergy Ω W u v := by rfl
/-- For `W ≥ 0`, `|W|` inside `cylEnergy` simplifies to `W`. -/
theorem cylEnergy_of_nonneg {s : ℝ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {W : EuclideanSpace ℝ (Fin m) → ℝ} (hW : ∀ y, 0 ≤ W y)
    (u : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω)
    (v : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) : cylEnergy Ω W u v =
  (1 / 2 : ℝ) * ‖v‖ ^ 2 + (1 / 2 : ℝ) * u.1.fracSeminormSq + ∫ x in Ω, W (u.1.toLp x) :=
  nonCylInitialEnergy_of_nonneg Ω hW u v
end WeakDefs

end Papers.arxiv_2601_18355
