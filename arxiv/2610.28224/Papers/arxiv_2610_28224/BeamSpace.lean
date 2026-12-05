module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Dózsa, Andrea Angino, Rolf Krause,
   Matthias Voigt, "Norm-optimal model order reduction in reproducing kernel Hilbert spaces",
   arXiv:2610.28224, https://arxiv.org/abs/2610.28224. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ReproducingKernel.TaylorSobolev.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Clamped--Free Euler--Bernoulli Beam RKHS and Galerkin Weak Formulation

Formalization of the clamped--free beam Sobolev RKHS (`eq:pdeRKHS`, `eq:sobker`), the prescribed
analytic test function (`eq:trueSol`), and the weak PDE, Galerkin system, Cea optimality, and
boundary-augmented subspace (`eq:weakpde`, `eq:Vr1`) from Section 7.4 of
*Norm-optimal model order reduction in reproducing kernel Hilbert spaces* (`arXiv:2610.28224`).

## Main declarations

- Clamped--free beam RKHS (`eq:pdeRKHS`, `eq:sobker`, `eq:trueSol`): `beamInitJetCLM`,
  `beamSubmodule`, `beamKernelFun`, `beamKer`, `beamKer_topDeriv_ae`,
  `scalarKer_beamSubmodule_eq`, `beamKer_apply`, `scalarKer_beamSubmodule_apply`,
  `beamKer_zero_eq_zero`, `beamScalarKer_linearIndependent_Ioc`, `beamScalarKer_linearIndependent`,
  `beamOfContDiffOn`, `beamPrescribedSol`, `beamPrescribedElem`, `beamPrescribedSol_bc_zero`,
  `beamPrescribedSol_not_clampedFree_bc`.
- Weak PDE, Galerkin system, Cea optimality, and boundary augmentation (`eq:weakpde`, `eq:Vr1`):
  `beamEvalExt`, `beamBilinear`, `beamLoad`, `beamBilinear_coercive`, `beamBilinear_continuous`,
  `beamBilinear_eq_load_of_contDiffOn`, `beamGalerkinSubspace`, `beamGalerkinMatrix`,
  `beamGalerkinMatrix_posDef`, `beamGalerkin_linearSystem_iff`, `beamGalerkin_orthogonality`,
  `beamGalerkin_eq_starProjection`, `beamGalerkin_cea`, `beamAugmentedNodes`,
  `beamAugmentedSubspace`, `beamAugmented_linearIndependent`, `beamAugmented_interp`.

## Formalization Notes

The prescribed test solution `eq:trueSol` (`experiments.tex:996-1000`) satisfies
`G(0) = G'(0) = G(1) = G'(1) = 0` and lies in `beamSubmodule`, while at `x = 1` its derivatives
are `G''(1) = 2 exp(-25/2) ≠ 0` and `G'''(1) = -588 exp(-25/2) ≠ 0` rather than identically zero
as in `eq:bc` (`beamPrescribedSol_not_clampedFree_bc`).
-/

@[expose] public section
noncomputable section

open Filter InnerProductSpace MeasureTheory Set Submodule
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2610_28224

section BeamRKHS

/-- Continuous linear map extracting the initial 2-jet `(u(0), u'(0))` in
`TaylorSobolev.TaylorSobolevSpace 2 0 1`. -/
def beamInitJetCLM : TaylorSobolev.TaylorSobolevSpace 2 0 1 →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := TaylorSobolev.TaylorSobolevSpace.initJet
      map_add' := TaylorSobolev.initJet_add
      map_smul' := TaylorSobolev.initJet_smul }
    1 fun u ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), TaylorSobolev.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      exact le_add_of_nonneg_right (sq_nonneg _)

@[simp, grind =]
theorem beamInitJetCLM_apply (u : TaylorSobolev.TaylorSobolevSpace 2 0 1) :
    beamInitJetCLM u = u.initJet := rfl

/-- The clamped--free beam Sobolev RKHS `{v ∈ W₂²[0, 1] | v(0) = v'(0) = 0}` (`eq:pdeRKHS`),
realized as the closed kernel of `beamInitJetCLM` in `TaylorSobolev.TaylorSobolevSpace 2 0 1`. -/
def beamSubmodule : Submodule ℝ (TaylorSobolev.TaylorSobolevSpace 2 0 1) :=
  LinearMap.ker beamInitJetCLM.toLinearMap

@[simp, grind =]
theorem mem_beamSubmodule_iff {u : TaylorSobolev.TaylorSobolevSpace 2 0 1} :
    u ∈ beamSubmodule ↔ u.initJet = 0 := Iff.rfl

/-- `beamSubmodule` is closed in `TaylorSobolev.TaylorSobolevSpace 2 0 1`. -/
theorem isClosed_beamSubmodule :
    IsClosed (beamSubmodule : Set (TaylorSobolev.TaylorSobolevSpace 2 0 1)) :=
  beamInitJetCLM.isClosed_ker

/-- `beamSubmodule` is a complete Hilbert space. -/
instance instCompleteSpaceBeamSubmodule : CompleteSpace beamSubmodule :=
  isClosed_beamSubmodule.completeSpace_coe

/-- Explicit integral of a quadratic polynomial on `[0, d]`. -/
theorem beam_integral_poly2 (c0 c1 c2 d : ℝ) :
    ∫ t in (0 : ℝ)..d, (c0 + c1 * t + c2 * t ^ 2) =
      c0 * d + c1 * d ^ 2 / 2 + c2 * d ^ 3 / 3 := by
  have h0 : IntervalIntegrable (fun _ : ℝ ↦ c0) volume 0 d :=
    continuous_const.intervalIntegrable _ _
  have h1 : IntervalIntegrable (fun t : ℝ ↦ c1 * t) volume 0 d :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun t : ℝ ↦ c2 * t ^ 2) volume 0 d :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (h0.add h1) h2, intervalIntegral.integral_add h0 h1,
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const_mul,
    integral_pow]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, Nat.reduceAdd,
    Nat.cast_ofNat]
  ring

/-- Interval integral congruence from agreement on the open interval `(a, b)`. -/
theorem beam_intervalIntegral_congr_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : Set.EqOn f g (Ioo a b)) : ∫ x in a..b, f x = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

/-- Integral of an `Ioo 0 b`-indicator over `Ioo 0 a`. -/
theorem beam_integral_Ioo_indicator_Ioo {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (f : ℝ → ℝ) :
    ∫ t in Ioo (0 : ℝ) a, (Ioo (0 : ℝ) b).indicator f t = ∫ t in (0 : ℝ)..min a b, f t := by
  have hinter : Ioo (0 : ℝ) b ∩ Ioo (0 : ℝ) a = Ioo (0 : ℝ) (min a b) := by
    ext t; simp only [mem_inter_iff, mem_Ioo, lt_min_iff]; tauto
  rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo, hinter,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (le_min ha hb)]

/-- Pointwise evaluation formula for elements of `beamSubmodule`:
`u(x) = ∫ t in (0, x), (x - t) * u''(t)`. -/
theorem beamSubmodule_coe_apply (u : beamSubmodule) (x : Icc (0 : ℝ) 1) :
    u x = ∫ t in Ioo (0 : ℝ) (x : ℝ), ((x : ℝ) - t) * u.1.topDeriv t := by
  change (u : TaylorSobolev.TaylorSobolevSpace 2 0 1) x = _
  rw [TaylorSobolev.coe_eq_evalCLM, TaylorSobolev.evalCLM_apply]
  simp [mem_beamSubmodule_iff.mp u.2]

/-- Inner product on `beamSubmodule` agrees with the `L²((0, 1))` inner product of second
derivatives. -/
theorem beamSubmodule_inner_eq (u v : beamSubmodule) :
    ⟪u, v⟫_ℝ = ⟪u.1.topDeriv, v.1.topDeriv⟫_ℝ := by
  change ⟪u.1, v.1⟫_ℝ = _
  rw [TaylorSobolev.inner_eq, mem_beamSubmodule_iff.mp u.2, mem_beamSubmodule_iff.mp v.2]
  simp

/-- Integral inner product formula on `beamSubmodule`:
`⟪u, v⟫_ℝ = ∫ x in Ioo (0 : ℝ) 1, u''(x) * v''(x)` (`eq:pdeRKHS`). -/
theorem beamSubmodule_inner_eq_integral (u v : beamSubmodule) :
    ⟪u, v⟫_ℝ = ∫ x in Ioo (0 : ℝ) 1, u.1.topDeriv x * v.1.topDeriv x := by
  rw [beamSubmodule_inner_eq, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Closed-form reproducing kernel of the clamped--free beam RKHS (`eq:sobker`):
`ξ(x, λ) = (1/2) * min(x, λ)^2 * max(x, λ) - (1/6) * min(x, λ)^3`. -/
def beamKernelFun (x lam : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (min x lam) ^ 2 * max x lam - (1 / 6 : ℝ) * (min x lam) ^ 3

theorem beamKernelFun_def (x lam : ℝ) :
    beamKernelFun x lam =
      (1 / 2 : ℝ) * (min x lam) ^ 2 * max x lam - (1 / 6 : ℝ) * (min x lam) ^ 3 := rfl

theorem beamKernelFun_symm (x lam : ℝ) : beamKernelFun x lam = beamKernelFun lam x := by
  simp only [beamKernelFun, min_comm, max_comm]

/-- Reproducing kernel slice element `ξ_λ ∈ beamSubmodule` for `λ ∈ [0, 1]`. -/
def beamKer (lam : Icc (0 : ℝ) 1) : beamSubmodule :=
  ⟨TaylorSobolev.mkPair 0 ((TaylorSobolev.memLp_peanoKernel 2 0 1 lam).toLp _), by simp⟩

/-- Almost-everywhere indicator formula for `(beamKer lam).1.topDeriv` on `(0, 1)`. -/
theorem beamKer_topDeriv_ae_indicator (lam : Icc (0 : ℝ) 1) :
    (beamKer lam).1.topDeriv =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      (Ioo (0 : ℝ) (lam : ℝ)).indicator (fun t ↦ (lam : ℝ) - t) := by
  have htop : (beamKer lam).1.topDeriv = (TaylorSobolev.memLp_peanoKernel 2 0 1 lam).toLp _ :=
    TaylorSobolev.topDeriv_mkPair _ _
  filter_upwards [(TaylorSobolev.memLp_peanoKernel 2 0 1 lam).coeFn_toLp] with t ht
  rw [htop, ht]; by_cases hmem : t ∈ Ioo (0 : ℝ) (lam : ℝ) <;> simp [hmem]

/-- Almost-everywhere piecewise formula for the second derivative of `beamKer lam`
(`experiments.tex:1055-1058`): `ξ_λ''(x) = λ - x` if `x ≤ λ` else `0` on `(0, 1)`. -/
theorem beamKer_topDeriv_ae (lam : Icc (0 : ℝ) 1) :
    (beamKer lam).1.topDeriv =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ if x ≤ (lam : ℝ) then (lam : ℝ) - x else 0 := by
  filter_upwards [beamKer_topDeriv_ae_indicator lam, ae_restrict_mem measurableSet_Ioo]
    with x hx hxoo
  rw [hx]
  by_cases hle : x ≤ (lam : ℝ)
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    · simp [Set.indicator_of_mem (show x ∈ Ioo (0 : ℝ) (lam : ℝ) from ⟨hxoo.1, hlt⟩), hle]
  · have hnot : x ∉ Ioo (0 : ℝ) (lam : ℝ) := fun h ↦ hle h.2.le
    simp [Set.indicator_of_notMem hnot, hle]

/-- `RKHS.scalarKer beamSubmodule lam` equals `beamKer lam`. -/
@[simp, grind =]
theorem scalarKer_beamSubmodule_eq (lam : Icc (0 : ℝ) 1) :
    RKHS.scalarKer beamSubmodule lam = beamKer lam := by
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [RKHS.inner_scalarKer_left, beamSubmodule_coe_apply, beamSubmodule_inner_eq_integral]
  have hcongr :
      (fun t ↦ (beamKer lam).1.topDeriv t * u.1.topDeriv t) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        (Ioo (0 : ℝ) (lam : ℝ)).indicator (fun t ↦ ((lam : ℝ) - t) * u.1.topDeriv t) :=
    (beamKer_topDeriv_ae_indicator lam).mono fun t ht ↦ by
      dsimp only; rw [ht, Set.indicator_mul_left]
  rw [integral_congr_ae hcongr, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo,
    Set.inter_eq_self_of_subset_left (Ioo_subset_Ioo_right lam.2.2)]

/-- Explicit evaluation formula `beamKer lam x = beamKernelFun x lam` (`eq:sobker`). -/
@[simp, grind =]
theorem beamKer_apply (lam x : Icc (0 : ℝ) 1) :
    beamKer lam x = beamKernelFun x.1 lam.1 := by
  rw [beamSubmodule_coe_apply]
  have hcongr : (fun t ↦ ((x : ℝ) - t) * (beamKer lam).1.topDeriv t)
        =ᵐ[volume.restrict (Ioo (0 : ℝ) (x : ℝ))]
      (Ioo (0 : ℝ) (lam : ℝ)).indicator (fun t ↦ ((x : ℝ) - t) * ((lam : ℝ) - t)) := by
    have hae := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right x.2.2)
      (beamKer_topDeriv_ae_indicator lam)
    filter_upwards [hae] with t ht
    rw [ht]; by_cases hmem : t ∈ Ioo (0 : ℝ) (lam : ℝ) <;> simp [hmem]
  rw [integral_congr_ae hcongr, beam_integral_Ioo_indicator_Ioo x.2.1 lam.2.1]
  simp_rw [show ∀ t : ℝ, ((x : ℝ) - t) * ((lam : ℝ) - t) =
      (x : ℝ) * (lam : ℝ) + (-((x : ℝ) + (lam : ℝ))) * t + 1 * t ^ 2 from fun _ ↦ by ring]
  rw [beam_integral_poly2]
  rcases le_total (x : ℝ) (lam : ℝ) with h | h
  · simp only [beamKernelFun, min_eq_left h, max_eq_right h]; ring
  · simp only [beamKernelFun, min_eq_right h, max_eq_left h]; ring

/-- Explicit kernel evaluation formula `RKHS.scalarKer beamSubmodule lam x = beamKernelFun x lam`
(`eq:sobker`). -/
theorem scalarKer_beamSubmodule_apply (lam x : Icc (0 : ℝ) 1) :
    RKHS.scalarKer beamSubmodule lam x = beamKernelFun x.1 lam.1 := by
  rw [scalarKer_beamSubmodule_eq, beamKer_apply]

/-- The kernel slice at `0` vanishes identically (`experiments.tex:1153`). -/
theorem beamKer_zero_eq_zero : beamKer ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0 := by
  apply RKHS.ext; intro x
  simp only [beamKer_apply, beamKernelFun, min_eq_right x.2.1, max_eq_left x.2.1]
  change (1 / 2 : ℝ) * 0 ^ 2 * (x : ℝ) - (1 / 6 : ℝ) * 0 ^ 3 = (0 : beamSubmodule) x; simp

private lemma topDeriv_sum_beamKer_ae {n : ℕ} (c : Fin n → ℝ)
    (lam : Fin n → Icc (0 : ℝ) 1) :
    (∑ j : Fin n, c j • beamKer (lam j)).1.topDeriv =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t ↦ ∑ j : Fin n, c j * if t ≤ (lam j).1 then (lam j).1 - t else 0 := by
  let T : beamSubmodule →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    { toFun := fun w ↦ w.1.topDeriv
      map_add' := fun u v ↦ TaylorSobolev.topDeriv_add u.1 v.1
      map_smul' := fun r u ↦ TaylorSobolev.topDeriv_smul r u.1 }
  change T (∑ j : Fin n, c j • beamKer (lam j)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] _
  rw [map_sum]
  suffices ∀ s : Finset (Fin n),
      (∑ j ∈ s, T (c j • beamKer (lam j))) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun t ↦ ∑ j ∈ s, c j * if t ≤ (lam j).1 then (lam j).1 - t else 0 from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))] with t ht
    change (0 : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) t = 0 at ht; simpa using ht
  | @insert k s hks ih =>
    have hk : T (c k • beamKer (lam k)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun t ↦ c k * if t ≤ (lam k).1 then (lam k).1 - t else 0 := by
      rw [map_smul]
      change c k • (beamKer (lam k)).1.topDeriv =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] _
      filter_upwards [Lp.coeFn_smul (c k) (beamKer (lam k)).1.topDeriv,
        beamKer_topDeriv_ae (lam k)] with t hsm hker
      rw [hsm, Pi.smul_apply, smul_eq_mul, hker]
    filter_upwards [ih, hk, Lp.coeFn_add (T (c k • beamKer (lam k)))
      (∑ j ∈ s, T (c j • beamKer (lam j)))] with t hih hkt haddt
    rw [Finset.sum_insert hks]
    change (T (c k • beamKer (lam k)) + ∑ j ∈ s, T (c j • beamKer (lam j))) t = _
    rw [haddt, Pi.add_apply, hkt, hih, Finset.sum_insert hks]

/-- Kernel slices `{ξ_{λ_j} | j : Fin n}` at pairwise distinct nodes `λ_j ∈ (0, 1]` are
linearly independent in `beamSubmodule`. -/
theorem beamScalarKer_linearIndependent_Ioc {n : ℕ} {lam : Fin n → Ioc (0 : ℝ) 1}
    (hlam : Function.Injective lam) :
    LinearIndependent ℝ (fun j : Fin n ↦
      RKHS.scalarKer beamSubmodule ⟨(lam j).1, Ioc_subset_Icc_self (lam j).2⟩) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro c hc; by_contra hne
  let S : Finset (Fin n) := Finset.univ.filter (c · ≠ 0)
  have hS : S.Nonempty := by
    by_contra hE; rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hE
    exact hne fun j ↦ not_not.mp (hE (Finset.mem_univ j))
  obtain ⟨j₀, hj₀S, hj₀_max⟩ := Finset.exists_max_image S (fun j ↦ (lam j).1) hS
  have hc₀ : c j₀ ≠ 0 := (Finset.mem_filter.mp hj₀S).2
  let S' := S.erase j₀
  let pts' : Finset ℝ := S'.image fun j ↦ (lam j).1
  let a : ℝ := if h' : S'.Nonempty then pts'.max' (h'.image _) else 0
  have ha_bounds : 0 ≤ a ∧ a < (lam j₀).1 := by
    by_cases h' : S'.Nonempty
    · obtain ⟨j₁, hj₁, hj₁_eq⟩ := Finset.mem_image.mp (Finset.max'_mem pts' (h'.image _))
      have ha_eq : a = (lam j₁).1 := by simp [a, h', hj₁_eq]
      exact ⟨ha_eq ▸ (lam j₁).2.1.le, ha_eq ▸ lt_of_le_of_ne
        (hj₀_max j₁ (Finset.mem_erase.mp hj₁).2)
        fun heq ↦ (Finset.mem_erase.mp hj₁).1 (hlam (Subtype.ext heq))⟩
    · simp only [a, h', ↓reduceDIte]; exact ⟨le_rfl, (lam j₀).2.1⟩
  have hsub : Ioo a (lam j₀).1 ⊆ Ioo (0 : ℝ) 1 := fun _ ht ↦
    ⟨lt_of_le_of_lt ha_bounds.1 ht.1, lt_of_lt_of_le ht.2 (lam j₀).2.2⟩
  let lamIcc : Fin n → Icc (0 : ℝ) 1 := fun j ↦ ⟨(lam j).1, Ioc_subset_Icc_self (lam j).2⟩
  have hae_zero : (∑ j : Fin n, c j • beamKer (lamIcc j)).1.topDeriv
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
    have hu0 : (∑ j : Fin n, c j • beamKer (lamIcc j)) = 0 := by
      simpa only [lamIcc, scalarKer_beamSubmodule_eq] using hc
    rw [hu0]; change (0 : TaylorSobolev.TaylorSobolevSpace 2 0 1).topDeriv =ᵐ[_] (0 : ℝ → ℝ)
    rw [TaylorSobolev.topDeriv_zero]; exact Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))
  have hae_sub : ∀ᵐ t ∂(volume.restrict (Ioo a (lam j₀).1)),
      (∑ j : Fin n, c j * if t ≤ (lam j).1 then (lam j).1 - t else 0) = 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (topDeriv_sum_beamKer_ae c lamIcc),
      ae_restrict_of_ae_restrict_of_subset hsub hae_zero] with t ht1 ht2
    exact ht1.symm.trans ht2
  have hne_bot : (ae (volume.restrict (Ioo a (lam j₀).1))).NeBot := by
    rw [Filter.neBot_iff, ne_eq, ae_eq_bot, Measure.restrict_eq_zero]
    exact (Real.volume_Ioo ▸ ENNReal.ofReal_pos.mpr (sub_pos.mpr ha_bounds.2)).ne'
  obtain ⟨t, hsum_t, htoo⟩ := (hae_sub.and (ae_restrict_mem measurableSet_Ioo)).exists
  have hsingle : (∑ j : Fin n, c j * if t ≤ (lam j).1 then (lam j).1 - t else 0) =
      c j₀ * ((lam j₀).1 - t) := by
    rw [Finset.sum_eq_single j₀]
    · simp [htoo.2.le]
    · intro j _ hjj₀
      by_cases hcj : c j = 0
      · simp [hcj]
      · have hjS' : j ∈ S' :=
          Finset.mem_erase.mpr ⟨hjj₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩⟩
        have hle_a : (lam j).1 ≤ a := by
          have h' : S'.Nonempty := ⟨j, hjS'⟩
          simpa [a, h'] using Finset.le_max' pts' (lam j).1 (Finset.mem_image_of_mem _ hjS')
        simp [not_le.mpr (lt_of_le_of_lt hle_a htoo.1)]
    · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
  rw [hsingle, mul_eq_zero] at hsum_t
  exact hsum_t.elim hc₀ (sub_pos.mpr htoo.2).ne'

/-- Kernel slices `{ξ_{λ_j} | j : Fin r}` at pairwise distinct interior nodes
`λ_j ∈ (0, 1)` are linearly independent in `beamSubmodule`. -/
theorem beamScalarKer_linearIndependent {r : ℕ} {lam : Fin r → Ioo (0 : ℝ) 1}
    (hlam : Function.Injective lam) :
    LinearIndependent ℝ (fun j : Fin r ↦
      RKHS.scalarKer beamSubmodule ⟨(lam j).1, Ioo_subset_Icc_self (lam j).2⟩) :=
  beamScalarKer_linearIndependent_Ioc (lam := fun j ↦ ⟨(lam j).1, Ioo_subset_Ioc_self (lam j).2⟩)
    fun _ _ heq ↦ hlam (Subtype.ext (congrArg (Subtype.val : Ioc (0 : ℝ) 1 → ℝ) heq))

/-- Embed a `C^2` function on `[0, 1]` satisfying `G(0) = G'(0) = 0` into `beamSubmodule`. -/
def beamOfContDiffOn (G : ℝ → ℝ) (hG : ContDiffOn ℝ 2 G (Icc (0 : ℝ) 1))
    (h0 : G 0 = 0) (h1 : iteratedDerivWithin 1 G (Icc (0 : ℝ) 1) 0 = 0) : beamSubmodule :=
  ⟨TaylorSobolev.ofContDiffOn 2 0 1 G hG, by
    rw [mem_beamSubmodule_iff]; ext i; fin_cases i
    · change (TaylorSobolev.ofContDiffOn 2 0 1 G hG).initJet 0 = 0
      rw [TaylorSobolev.initJet_ofContDiffOn]; simpa [iteratedDerivWithin_zero] using h0
    · change (TaylorSobolev.ofContDiffOn 2 0 1 G hG).initJet 1 = 0
      rw [TaylorSobolev.initJet_ofContDiffOn]; simpa using h1⟩

@[simp, grind =]
theorem beamOfContDiffOn_apply (G : ℝ → ℝ) (hG : ContDiffOn ℝ 2 G (Icc (0 : ℝ) 1))
    (h0 : G 0 = 0) (h1 : iteratedDerivWithin 1 G (Icc (0 : ℝ) 1) 0 = 0) (x : Icc (0 : ℝ) 1) :
    beamOfContDiffOn G hG h0 h1 x = G x := by
  change (TaylorSobolev.ofContDiffOn 2 0 1 G hG) x = G x
  exact TaylorSobolev.ofContDiffOn_apply 2 0 1 G hG x

/-- Prescribed analytic test solution from `eq:trueSol` (`σ = 1/20`):
`G(x) = x^2 (1 - x)^2 exp(-(x - 3/4)^2 / (2 (1/20)^2))`. -/
def beamPrescribedSol (x : ℝ) : ℝ :=
  x ^ 2 * (1 - x) ^ 2 * Real.exp (-((x - 3 / 4) ^ 2) / (2 * (1 / 20 : ℝ) ^ 2))

theorem beamPrescribedSol_def (x : ℝ) :
    beamPrescribedSol x =
      x ^ 2 * (1 - x) ^ 2 * Real.exp (-((x - 3 / 4) ^ 2) / (2 * (1 / 20 : ℝ) ^ 2)) := rfl

/-- `beamPrescribedSol` is `C^∞` on `ℝ`. -/
theorem contDiff_beamPrescribedSol : ContDiff ℝ ⊤ beamPrescribedSol := by
  change ContDiff ℝ ⊤ fun x : ℝ ↦
    x ^ 2 * (1 - x) ^ 2 * Real.exp (-((x - 3 / 4) ^ 2) / (2 * (1 / 20 : ℝ) ^ 2))
  fun_prop

private lemma hasDerivAt_beamPoly (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ 2 * (1 - t) ^ 2) (2 * x - 6 * x ^ 2 + 4 * x ^ 3) x := by
  rw [show (fun t : ℝ ↦ t ^ 2 * (1 - t) ^ 2) = fun t : ℝ ↦ t ^ 2 - 2 * t ^ 3 + t ^ 4 from
    funext fun t ↦ by ring]
  exact (((hasDerivAt_pow 2 x).fun_sub ((hasDerivAt_pow 3 x).const_mul 2)).fun_add
    (hasDerivAt_pow 4 x)).congr_deriv (by ring)

/-- Boundary values of `beamPrescribedSol`: `G(0) = G'(0) = G(1) = G'(1) = 0`. -/
theorem beamPrescribedSol_bc_zero :
    beamPrescribedSol 0 = 0 ∧ deriv beamPrescribedSol 0 = 0 ∧
      beamPrescribedSol 1 = 0 ∧ deriv beamPrescribedSol 1 = 0 := by
  let p : ℝ → ℝ := fun x ↦ x ^ 2 * (1 - x) ^ 2
  let q : ℝ → ℝ := fun x ↦ Real.exp (-((x - 3 / 4) ^ 2) / (2 * (1 / 20 : ℝ) ^ 2))
  have hq_diff : Differentiable ℝ q := by fun_prop
  have hG_deriv : ∀ x : ℝ,
      HasDerivAt beamPrescribedSol ((2 * x - 6 * x ^ 2 + 4 * x ^ 3) * q x + p x * deriv q x) x :=
    fun x ↦ (hasDerivAt_beamPoly x).fun_mul (hq_diff x).hasDerivAt
  refine ⟨by norm_num [beamPrescribedSol], ?_, by norm_num [beamPrescribedSol], ?_⟩
  · rw [(hG_deriv 0).deriv]; norm_num [p]
  · rw [(hG_deriv 1).deriv]; norm_num [p]

/-- `beamPrescribedSol` embedded as an element of `beamSubmodule`. -/
def beamPrescribedElem : beamSubmodule :=
  beamOfContDiffOn beamPrescribedSol (contDiff_beamPrescribedSol.contDiffOn.of_le le_top)
    beamPrescribedSol_bc_zero.1 (by
      have hd := (contDiff_beamPrescribedSol.differentiable (by simp) 0).hasDerivAt
      rw [iteratedDerivWithin_one, hd.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.mpr zero_le_one))]
      exact beamPrescribedSol_bc_zero.2.1)

@[simp, grind =]
theorem beamPrescribedElem_apply (x : Icc (0 : ℝ) 1) :
    beamPrescribedElem x = beamPrescribedSol x :=
  beamOfContDiffOn_apply _ _ _ _ x

/-- At `x = 1`, `beamPrescribedSol` (`eq:trueSol`) has nonzero second and third derivatives
`2 * exp(-25/2)` and `-588 * exp(-25/2)`, so the free-end boundary conditions `eq:bc` hold only
approximately (`exp(-25/2) ≈ 3.7 × 10⁻⁶`) rather than identically. -/
theorem beamPrescribedSol_not_clampedFree_bc :
    iteratedDeriv 2 beamPrescribedSol 1 = 2 * Real.exp (-25 / 2) ∧
      iteratedDeriv 2 beamPrescribedSol 1 ≠ 0 ∧
      iteratedDeriv 3 beamPrescribedSol 1 = -588 * Real.exp (-25 / 2) ∧
      iteratedDeriv 3 beamPrescribedSol 1 ≠ 0 := by
  let p : ℝ → ℝ := fun x ↦ x ^ 2 * (1 - x) ^ 2
  let q : ℝ → ℝ := fun x ↦ Real.exp (-((x - 3 / 4) ^ 2) / (2 * (1 / 20 : ℝ) ^ 2))
  let p1 : ℝ → ℝ := fun x ↦ 2 * x - 6 * x ^ 2 + 4 * x ^ 3
  let p2 : ℝ → ℝ := fun x ↦ 2 - 12 * x + 12 * x ^ 2
  have hp01 : deriv p = p1 := funext fun x ↦ (hasDerivAt_beamPoly x).deriv
  have hp12 : deriv p1 = p2 := funext fun x ↦
    ((((((hasDerivAt_id' x).const_mul 2).fun_sub ((hasDerivAt_pow 2 x).const_mul 6))).fun_add
      ((hasDerivAt_pow 3 x).const_mul 4)).congr_deriv (by dsimp only [p2]; ring)).deriv
  have hp23 : deriv p2 1 = 12 :=
    ((((hasDerivAt_const (1 : ℝ) 2).fun_sub ((hasDerivAt_id' 1).const_mul 12)).fun_add
      ((hasDerivAt_pow 2 1).const_mul 12)).congr_deriv (by norm_num)).deriv
  have hp1 : deriv p 1 = 0 := by rw [hp01]; norm_num [p1]
  have hp2 : iteratedDeriv 2 p 1 = 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hp01, hp12]; norm_num [p2]
  have hp3 : iteratedDeriv 3 p 1 = 12 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hp01, hp12, hp23]
  have hq1 : q 1 = Real.exp (-25 / 2) := by norm_num [q]
  have hq_deriv : HasDerivAt q (-100 * Real.exp (-25 / 2)) 1 := by
    have h2 : HasDerivAt (fun x : ℝ ↦ (x - 3 / 4) ^ 2) (1 / 2) 1 := by
      rw [show (fun x : ℝ ↦ (x - 3 / 4) ^ 2) = fun x : ℝ ↦ x ^ 2 - (3 / 2) * x + 9 / 16 from
        funext fun x ↦ by ring]
      exact (((hasDerivAt_pow 2 (1 : ℝ)).fun_sub ((hasDerivAt_id' 1).const_mul (3 / 2))).fun_add
        (hasDerivAt_const 1 (9 / 16))).congr_deriv (by norm_num)
    have hexp_arg : HasDerivAt (fun x : ℝ ↦ -((x - 3 / 4) ^ 2) / (2 * (1 / 20 : ℝ) ^ 2))
        (-100) 1 :=
      (h2.neg.div_const (2 * (1 / 20 : ℝ) ^ 2)).congr_deriv (by norm_num)
    exact (hexp_arg.exp).congr_deriv (by
      rw [show -((1 - 3 / 4 : ℝ) ^ 2) / (2 * (1 / 20 : ℝ) ^ 2) = -25 / 2 by norm_num]; ring)
  have hp_cd : ContDiff ℝ ⊤ p := by fun_prop
  have hq_cd : ContDiff ℝ ⊤ q := by fun_prop
  have hmul2 : iteratedDeriv 2 beamPrescribedSol 1 = 2 * Real.exp (-25 / 2) := by
    change iteratedDeriv 2 (p * q) 1 = _
    rw [iteratedDeriv_mul (hp_cd.contDiffAt.of_le le_top) (hq_cd.contDiffAt.of_le le_top),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [p, hp1, hp2, hq1]
  have hmul3 : iteratedDeriv 3 beamPrescribedSol 1 = -588 * Real.exp (-25 / 2) := by
    change iteratedDeriv 3 (p * q) 1 = _
    rw [iteratedDeriv_mul (hp_cd.contDiffAt.of_le le_top) (hq_cd.contDiffAt.of_le le_top),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [p, hp1, hp2, hp3, hq1, hq_deriv.deriv]; ring
  refine ⟨hmul2, by rw [hmul2]; positivity, hmul3, ?_⟩
  rw [hmul3]; exact mul_ne_zero (by norm_num) (Real.exp_pos _).ne'

end BeamRKHS

section WeakPDEAndGalerkin

/-- Zero-extended pointwise evaluation `ℝ → ℝ` for `v : beamSubmodule` on `[0, 1]`. -/
def beamEvalExt (v : beamSubmodule) (x : ℝ) : ℝ := by
  classical exact if hx : x ∈ Icc (0 : ℝ) 1 then v ⟨x, hx⟩ else 0

theorem beamEvalExt_def (v : beamSubmodule) (x : ℝ) :
    beamEvalExt v x = by classical exact if hx : x ∈ Icc (0 : ℝ) 1 then v ⟨x, hx⟩ else 0 := rfl

@[simp, grind =]
theorem beamEvalExt_apply_mem (v : beamSubmodule) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    beamEvalExt v x = v ⟨x, hx⟩ := by
  classical simp [beamEvalExt_def, hx]

theorem beamEvalExt_eq_integral (v : beamSubmodule) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    beamEvalExt v x = ∫ t in (0 : ℝ)..x, (x - t) * v.1.topDeriv t := by
  rw [beamEvalExt_apply_mem v hx, beamSubmodule_coe_apply,
    intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo]

/-- Continuity of `beamEvalExt v` on `[0, 1]`. -/
theorem continuousOn_beamEvalExt (v : beamSubmodule) : ContinuousOn (beamEvalExt v) (Icc 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hsub : (Icc (0 : ℝ) 1).domRestrict (beamEvalExt v) = (v.1 : Icc (0 : ℝ) 1 → ℝ) := by
    ext x; exact beamEvalExt_apply_mem v x.2
  rw [hsub]; exact TaylorSobolev.continuous_coe 2 0 1 v.1

/-- Beam bilinear form `a(u, v) = ∫_0^1 u''(x) v''(x) dx = ⟪u, v⟫_ℝ` (`eq:weakpde`). -/
def beamBilinear (u v : beamSubmodule) : ℝ := ⟪u, v⟫_ℝ

theorem beamBilinear_def (u v : beamSubmodule) : beamBilinear u v = ⟪u, v⟫_ℝ := rfl

/-- Beam load functional `f(v) = ∫_0^1 F(x) v(x) dx` (`eq:weakpde`). -/
def beamLoad (F : ℝ → ℝ) (v : beamSubmodule) : ℝ :=
  ∫ x in (0 : ℝ)..1, F x * beamEvalExt v x

theorem beamLoad_def (F : ℝ → ℝ) (v : beamSubmodule) :
    beamLoad F v = ∫ x in (0 : ℝ)..1, F x * beamEvalExt v x := rfl

/-- Exact energy identity `a(H, H) = ‖H‖^2`. -/
theorem beamBilinear_self_eq (H : beamSubmodule) : beamBilinear H H = ‖H‖ ^ 2 :=
  real_inner_self_eq_norm_sq H

/-- Coercivity of `beamBilinear` with constant `1` (`experiments.tex:1062-1065`). -/
theorem beamBilinear_coercive (H : beamSubmodule) : 1 * ‖H‖ ^ 2 ≤ beamBilinear H H := by
  rw [one_mul, beamBilinear_self_eq]

/-- Continuity of `beamBilinear` with constant `1` (`experiments.tex:1066-1067`). -/
theorem beamBilinear_continuous (u v : beamSubmodule) : |beamBilinear u v| ≤ 1 * ‖u‖ * ‖v‖ := by
  rw [beamBilinear_def, one_mul]; exact abs_real_inner_le_norm u v

/-- Integration-by-parts identity for `∫_t^1 G^{(4)}(x) (x - t) dx` on `[0, 1]`. -/
theorem beam_integral_sub_mul_iteratedDerivWithin_four (G : ℝ → ℝ)
    (hG : ContDiffOn ℝ 4 G (Icc (0 : ℝ) 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∫ x in t..1, iteratedDerivWithin 4 G (Icc (0 : ℝ) 1) x * (x - t) =
      iteratedDerivWithin 3 G (Icc (0 : ℝ) 1) 1 * (1 - t) -
        iteratedDerivWithin 2 G (Icc (0 : ℝ) 1) 1 +
        iteratedDerivWithin 2 G (Icc (0 : ℝ) 1) t := by
  let I : Set ℝ := Icc (0 : ℝ) 1
  have hU : UniqueDiffOn ℝ I := uniqueDiffOn_Icc zero_lt_one
  have hc2 := hG.continuousOn_iteratedDerivWithin (m := 2) (by norm_num) hU
  have hc3 := hG.continuousOn_iteratedDerivWithin (m := 3) (by norm_num) hU
  have hc4 := hG.continuousOn_iteratedDerivWithin (m := 4) le_rfl hU
  have hd_mem : ∀ k < 4, ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (iteratedDerivWithin k G I) (iteratedDerivWithin (k + 1) G I x) x := by
    intro k hk x hx
    have hdiff := (hG.differentiableOn_iteratedDerivWithin (by exact_mod_cast hk) hU) x
      (Ioo_subset_Icc_self hx)
    rw [iteratedDerivWithin_succ]
    exact hdiff.hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hsub_uIcc : uIcc t 1 ⊆ I := by rw [uIcc_of_le ht.2]; exact Icc_subset_Icc_left ht.1
  have hsub_oo : Ioo (min t 1) (max t 1) ⊆ Ioo (0 : ℝ) 1 := by
    rw [min_eq_left ht.2, max_eq_right ht.2]; exact Ioo_subset_Ioo_left ht.1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun x ↦ x - t) (u' := fun _ ↦ (1 : ℝ))
    (v := iteratedDerivWithin 3 G I) (v' := iteratedDerivWithin 4 G I)
    (ContinuousOn.sub continuousOn_id continuousOn_const) (hc3.mono hsub_uIcc)
    (fun x _ ↦ (hasDerivAt_id x).sub_const t)
    (fun x hx ↦ hd_mem 3 (by norm_num) x (hsub_oo hx))
    (continuous_const.intervalIntegrable t 1)
    ((hc4.mono hsub_uIcc).intervalIntegrable : IntervalIntegrable _ volume t 1)
  have hftc : ∫ x in t..1, iteratedDerivWithin 3 G I x =
      iteratedDerivWithin 2 G I 1 - iteratedDerivWithin 2 G I t :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right (hc2.mono hsub_uIcc)
      (fun x hx ↦ (hd_mem 2 (by norm_num) x (hsub_oo hx)).hasDerivWithinAt)
      ((hc3.mono hsub_uIcc).intervalIntegrable : IntervalIntegrable _ volume t 1)
  rw [intervalIntegral.integral_congr (fun x _ ↦ mul_comm _ _), hibp,
    show ∫ x in t..1, (1 : ℝ) * iteratedDerivWithin 3 G I x =
      iteratedDerivWithin 2 G I 1 - iteratedDerivWithin 2 G I t by simpa only [one_mul] using hftc]
  ring

/-- `L¹((0, 1))` integrability of `v.1.topDeriv` for `v : beamSubmodule`. -/
theorem beam_integrable_topDeriv_Ioo (v : beamSubmodule) :
    IntegrableOn (v.1.topDeriv : ℝ → ℝ) (Ioo (0 : ℝ) 1) volume := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  exact (Lp.memLp v.1.topDeriv).integrable one_le_two

private lemma fubini_beam_integral {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (v : beamSubmodule) :
    ∫ x in Ioo (0 : ℝ) 1, f x * ∫ t in Ioo (0 : ℝ) x, (x - t) * v.1.topDeriv t =
      ∫ t in Ioo (0 : ℝ) 1, (∫ x in Ioo t 1, f x * (x - t)) * v.1.topDeriv t := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  let C₀ : ℝ := max C 0
  have hg_snd : Integrable (fun p : ℝ × ℝ ↦ (v.1.topDeriv : ℝ → ℝ) p.2) (μ.prod μ) :=
    (beam_integrable_topDeriv_Ioo v).comp_snd μ
  let K : ℝ → ℝ → ℝ := fun x t ↦ if t < x then f x * (x - t) * v.1.topDeriv t else 0
  have hK_meas : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ) := by
    have hf_m : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ f p.1) (μ.prod μ) :=
      ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).comp_fst
    rw [show Function.uncurry K = {p : ℝ × ℝ | p.2 < p.1}.indicator
        (fun p : ℝ × ℝ ↦ f p.1 * (p.1 - p.2) * v.1.topDeriv p.2) from
      funext fun ⟨x, t⟩ ↦ by by_cases hlt : t < x <;> simp [K, hlt]]
    exact ((hf_m.mul (continuous_fst.sub continuous_snd).aestronglyMeasurable).mul
      hg_snd.aestronglyMeasurable).indicator (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hK_int : Integrable (Function.uncurry K) (μ.prod μ) := by
    refine (hg_snd.norm.const_mul C₀).mono' hK_meas ?_
    have hμp : μ.prod μ = (volume.prod volume).restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
      simp only [μ, Measure.prod_restrict]
    filter_upwards [hμp ▸ ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)]
      with p ⟨hp1, hp2⟩
    dsimp only [Function.uncurry, K]
    by_cases hlt : p.2 < p.1
    · simp only [hlt, ↓reduceIte, Real.norm_eq_abs, abs_mul]
      have hfx : |f p.1| ≤ C₀ := (hC p.1 (Ioo_subset_Icc_self hp1)).trans (le_max_left C 0)
      have hxt : |p.1 - p.2| ≤ 1 := by
        rw [abs_of_pos (sub_pos.mpr hlt)]; linarith [hp1.2, hp2.1]
      calc |f p.1| * |p.1 - p.2| * |v.1.topDeriv p.2|
          ≤ C₀ * 1 * ‖v.1.topDeriv p.2‖ := by gcongr; exact Real.norm_eq_abs _ ▸ le_rfl
        _ = C₀ * ‖v.1.topDeriv p.2‖ := by ring
    · simp only [hlt, ↓reduceIte, norm_zero]; exact mul_nonneg (le_max_right C 0) (norm_nonneg _)
  have hlhs : (∫ x, (∫ t, K x t ∂μ) ∂μ) =
      ∫ x in Ioo (0 : ℝ) 1, f x * ∫ t in Ioo (0 : ℝ) x, (x - t) * v.1.topDeriv t :=
    setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      rw [show (fun t ↦ K x t) = (Iio x).indicator (fun t ↦ f x * ((x - t) * v.1.topDeriv t)) from
          funext fun t ↦ by by_cases hlt : t < x <;> simp [K, hlt, mul_assoc],
        integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        show Iio x ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) x from Set.ext fun _ ↦
          ⟨fun ⟨htx, h0, _⟩ ↦ ⟨h0, htx⟩, fun ⟨h0, htx⟩ ↦ ⟨htx, h0, htx.trans hx.2⟩⟩,
        integral_const_mul]
  have hrhs : (∫ t, (∫ x, K x t ∂μ) ∂μ) =
      ∫ t in Ioo (0 : ℝ) 1, (∫ x in Ioo t 1, f x * (x - t)) * v.1.topDeriv t :=
    setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
      rw [show (fun x ↦ K x t) = (Ioi t).indicator (fun x ↦ (f x * (x - t)) * v.1.topDeriv t) from
          funext fun x ↦ by by_cases hlt : t < x <;> simp [K, hlt],
        integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        show Ioi t ∩ Ioo (0 : ℝ) 1 = Ioo t 1 from Set.ext fun _ ↦
          ⟨fun ⟨htx, _, hx1⟩ ↦ ⟨htx, hx1⟩, fun ⟨htx, hx1⟩ ↦ ⟨htx, ht.1.trans htx, hx1⟩⟩,
        integral_mul_const]
  rw [← hlhs, ← hrhs, MeasureTheory.integral_integral_swap hK_int]

/-- Weak PDE characterization (`eq:weakpde`): a `C^4` solution of `G^{(4)} = F` on `(0, 1)`
satisfying `G(0) = G'(0) = G''(1) = G'''(1) = 0` satisfies `a(G, v) = f(v)` for all
`v ∈ beamSubmodule`. -/
theorem beamBilinear_eq_load_of_contDiffOn (G F : ℝ → ℝ)
    (hG : ContDiffOn ℝ 4 G (Icc (0 : ℝ) 1)) (h0 : G 0 = 0)
    (h1 : iteratedDerivWithin 1 G (Icc (0 : ℝ) 1) 0 = 0)
    (h2 : iteratedDerivWithin 2 G (Icc (0 : ℝ) 1) 1 = 0)
    (h3 : iteratedDerivWithin 3 G (Icc (0 : ℝ) 1) 1 = 0)
    (hF : ∀ x ∈ Ioo (0 : ℝ) 1, iteratedDerivWithin 4 G (Icc (0 : ℝ) 1) x = F x)
    (v : beamSubmodule) :
    beamBilinear (beamOfContDiffOn G (hG.of_le (by norm_num)) h0 h1) v = beamLoad F v := by
  let Ge := beamOfContDiffOn G (hG.of_le (by norm_num)) h0 h1
  have hGe_top : Ge.1.topDeriv =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      iteratedDerivWithin 2 G (Icc (0 : ℝ) 1) :=
    TaylorSobolev.topDeriv_ofContDiffOn_ae 2 0 1 G (hG.of_le (by norm_num))
  have hlhs : beamBilinear Ge v =
      ∫ t in Ioo (0 : ℝ) 1, iteratedDerivWithin 2 G (Icc (0 : ℝ) 1) t * v.1.topDeriv t := by
    rw [beamBilinear_def, beamSubmodule_inner_eq_integral]
    exact integral_congr_ae (hGe_top.mono fun t ht ↦ by dsimp only; rw [ht])
  have hload : beamLoad F v =
      ∫ x in Ioo (0 : ℝ) 1, iteratedDerivWithin 4 G (Icc (0 : ℝ) 1) x *
        ∫ t in Ioo (0 : ℝ) x, (x - t) * v.1.topDeriv t := by
    rw [beamLoad_def, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      rw [hF x hx, beamEvalExt_apply_mem v (Ioo_subset_Icc_self hx), beamSubmodule_coe_apply]
  have hc4 := hG.continuousOn_iteratedDerivWithin (m := 4) le_rfl (uniqueDiffOn_Icc zero_lt_one)
  rw [hlhs, hload, fubini_beam_integral hc4 v]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hibp := beam_integral_sub_mul_iteratedDerivWithin_four G hG (Ioo_subset_Icc_self ht)
  rw [h2, h3, zero_mul, sub_zero, zero_add,
    intervalIntegral.integral_of_le ht.2.le, integral_Ioc_eq_integral_Ioo] at hibp
  rw [hibp]

/-- Finite-dimensional Galerkin subspace `V_r^{λ̃} = span {ξ_{λ̃_0}, ..., ξ_{λ̃_{r-1}}}` inside
`beamSubmodule` (`experiments.tex:1044`). -/
def beamGalerkinSubspace {r : ℕ} (lam : Fin r → Ioo (0 : ℝ) 1) : Submodule ℝ beamSubmodule :=
  Submodule.span ℝ (Set.range fun j : Fin r ↦
    RKHS.scalarKer beamSubmodule ⟨(lam j).1, Ioo_subset_Icc_self (lam j).2⟩)

theorem beamGalerkinSubspace_def {r : ℕ} (lam : Fin r → Ioo (0 : ℝ) 1) :
    beamGalerkinSubspace lam = Submodule.span ℝ (Set.range fun j : Fin r ↦
      RKHS.scalarKer beamSubmodule ⟨(lam j).1, Ioo_subset_Icc_self (lam j).2⟩) := rfl

instance instCompleteSpaceBeamGalerkinSubspace {r : ℕ} (lam : Fin r → Ioo (0 : ℝ) 1) :
    CompleteSpace (beamGalerkinSubspace lam) := by
  have : Module.Finite ℝ (beamGalerkinSubspace lam) :=
    Module.Finite.span_of_finite ℝ (Set.finite_range _)
  exact FiniteDimensional.completeSpace ℝ _

/-- Galerkin Gram matrix `A_{k, j} = a(ξ_{λ_j}, ξ_{λ_k}) = ξ(λ_k, λ_j)`
(`experiments.tex:1053`). -/
def beamGalerkinMatrix {r : ℕ} (lam : Fin r → Ioo (0 : ℝ) 1) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun k j ↦
    beamBilinear (RKHS.scalarKer beamSubmodule ⟨(lam j).1, Ioo_subset_Icc_self (lam j).2⟩)
      (RKHS.scalarKer beamSubmodule ⟨(lam k).1, Ioo_subset_Icc_self (lam k).2⟩)

theorem beamGalerkinMatrix_apply {r : ℕ} (lam : Fin r → Ioo (0 : ℝ) 1) (k j : Fin r) :
    beamGalerkinMatrix lam k j = beamKernelFun (lam k).1 (lam j).1 := by
  change beamBilinear _ _ = _
  rw [beamBilinear_def, RKHS.inner_scalarKer_left, scalarKer_beamSubmodule_apply,
    beamKernelFun_symm]

/-- For pairwise distinct nodes `lam : Fin r → Ioo (0 : ℝ) 1`, the Galerkin matrix
`beamGalerkinMatrix lam` is positive definite. -/
theorem beamGalerkinMatrix_posDef {r : ℕ} {lam : Fin r → Ioo (0 : ℝ) 1}
    (hlam : Function.Injective lam) : (beamGalerkinMatrix lam).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext k j; simp [beamGalerkinMatrix_apply, beamKernelFun_symm]
  · let lamIcc : Fin r → Icc (0 : ℝ) 1 := fun j ↦ ⟨(lam j).1, Ioo_subset_Icc_self (lam j).2⟩
    have hquad : star x ⬝ᵥ (beamGalerkinMatrix lam *ᵥ x) =
        ‖∑ j : Fin r, x j • RKHS.scalarKer beamSubmodule (lamIcc j)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner, dotProduct]
      simp_rw [inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
        Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hentry : beamGalerkinMatrix lam k j =
          ⟪RKHS.scalarKer beamSubmodule (lamIcc j), RKHS.scalarKer beamSubmodule (lamIcc k)⟫_ℝ :=
        rfl
      rw [hentry, real_inner_comm]; ring
    rw [hquad, sq_pos_iff, norm_ne_zero_iff]
    exact fun hzero ↦
      hx (funext ((Fintype.linearIndependent_iff.mp (beamScalarKer_linearIndependent hlam)) x
        hzero))

/-- Galerkin linear system equivalence (`experiments.tex:1049-1053`): for a weak solution `G` of
`beamBilinear G · = beamLoad F ·`, `G_r = ∑ j, c_j ξ_{λ_j}` is the orthogonal projection of `G`
onto `V_r^{λ̃}` iff `A *ᵥ c = f`. -/
theorem beamGalerkin_linearSystem_iff {r : ℕ} (G : beamSubmodule) (F : ℝ → ℝ)
    (hweak : ∀ v : beamSubmodule, beamBilinear G v = beamLoad F v)
    (lam : Fin r → Ioo (0 : ℝ) 1) (c : Fin r → ℝ) :
    let lamIcc : Fin r → Icc (0 : ℝ) 1 := fun j ↦ ⟨(lam j).1, Ioo_subset_Icc_self (lam j).2⟩
    let Gr : beamSubmodule := ∑ j : Fin r, c j • RKHS.scalarKer beamSubmodule (lamIcc j)
    Gr = (beamGalerkinSubspace lam).starProjection G ↔
      (beamGalerkinMatrix lam) *ᵥ c =
        fun k ↦ beamLoad F (RKHS.scalarKer beamSubmodule (lamIcc k)) := by
  intro lamIcc Gr
  have hGr_mem : Gr ∈ beamGalerkinSubspace lam :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hmul : ∀ k : Fin r, ((beamGalerkinMatrix lam) *ᵥ c) k =
      beamBilinear Gr (RKHS.scalarKer beamSubmodule (lamIcc k)) := fun k ↦ by
    rw [Matrix.mulVec, dotProduct, beamBilinear_def]
    change ∑ j : Fin r, beamBilinear (RKHS.scalarKer beamSubmodule (lamIcc j))
        (RKHS.scalarKer beamSubmodule (lamIcc k)) * c j = ⟪Gr, _⟫_ℝ
    rw [sum_inner]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [inner_smul_left, starRingEnd_apply, star_trivial, beamBilinear_def]; ring
  constructor
  · intro hproj; ext k
    rw [hmul k, hproj, ← hweak, beamBilinear_def, beamBilinear_def]
    have horth := (beamGalerkinSubspace lam).starProjection_inner_eq_zero G _
      (Submodule.subset_span ⟨k, rfl⟩)
    rw [inner_sub_left, sub_eq_zero] at horth
    rw [real_inner_comm, horth, real_inner_comm]
  · intro hsys; symm
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hGr_mem fun w hw ↦ ?_
    rw [beamGalerkinSubspace_def, Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨d, rfl⟩ := hw; rw [inner_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [inner_smul_right, inner_sub_left]
    have hfk := congrFun hsys k
    rw [hmul k, ← hweak, beamBilinear_def, beamBilinear_def] at hfk
    rw [hfk, sub_self, mul_zero]

/-- Galerkin orthogonality (`experiments.tex:1070-1081`). -/
theorem beamGalerkin_orthogonality {r : ℕ} (G Gr : beamSubmodule) (F : ℝ → ℝ)
    (hweak : ∀ v : beamSubmodule, beamBilinear G v = beamLoad F v)
    (lam : Fin r → Ioo (0 : ℝ) 1)
    (hgal : ∀ k : Fin r,
      beamBilinear Gr (RKHS.scalarKer beamSubmodule ⟨(lam k).1, Ioo_subset_Icc_self (lam k).2⟩) =
        beamLoad F (RKHS.scalarKer beamSubmodule ⟨(lam k).1, Ioo_subset_Icc_self (lam k).2⟩))
    {H : beamSubmodule} (hH : H ∈ beamGalerkinSubspace lam) :
    beamBilinear (G - Gr) H = 0 := by
  rw [beamGalerkinSubspace_def, Submodule.mem_span_range_iff_exists_fun] at hH
  obtain ⟨d, rfl⟩ := hH; rw [beamBilinear_def, inner_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [inner_smul_right, inner_sub_left, ← beamBilinear_def, ← beamBilinear_def,
    hweak, hgal k, sub_self, mul_zero]

/-- Identification of the Galerkin solution with the orthogonal projection `P_{V_r}[G]`
(`experiments.tex:1082-1083`). -/
theorem beamGalerkin_eq_starProjection {r : ℕ} (G Gr : beamSubmodule) (F : ℝ → ℝ)
    (hweak : ∀ v : beamSubmodule, beamBilinear G v = beamLoad F v)
    (lam : Fin r → Ioo (0 : ℝ) 1) (hGr : Gr ∈ beamGalerkinSubspace lam)
    (hgal : ∀ k : Fin r,
      beamBilinear Gr (RKHS.scalarKer beamSubmodule ⟨(lam k).1, Ioo_subset_Icc_self (lam k).2⟩) =
        beamLoad F (RKHS.scalarKer beamSubmodule ⟨(lam k).1, Ioo_subset_Icc_self (lam k).2⟩)) :
    Gr = (beamGalerkinSubspace lam).starProjection G :=
  (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hGr fun _ hw ↦
    beamGalerkin_orthogonality G Gr F hweak lam hgal hw).symm

/-- Cea optimality (`experiments.tex:1084-1094`): the Galerkin projection minimizes
`‖G - H‖` over `H ∈ V_r^{λ̃}`. -/
theorem beamGalerkin_cea {r : ℕ} (G : beamSubmodule) (lam : Fin r → Ioo (0 : ℝ) 1) :
    let Gr : beamSubmodule := (beamGalerkinSubspace lam).starProjection G
    (∀ H ∈ beamGalerkinSubspace lam, ‖G - Gr‖ ≤ ‖G - H‖) ∧
      ‖G - Gr‖ = ⨅ H : beamGalerkinSubspace lam, ‖G - (H : beamSubmodule)‖ := by
  intro Gr
  refine ⟨fun H hH ↦ ?_, (beamGalerkinSubspace lam).starProjection_minimal G⟩
  have horth : ⟪G - Gr, Gr - H⟫_ℝ = 0 :=
    (beamGalerkinSubspace lam).starProjection_inner_eq_zero G _
      (Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ G) hH)
  have horth' : ⟪Gr - H, G - Gr⟫_ℝ = 0 := (real_inner_comm _ _).trans horth
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, show G - H = (G - Gr) + (Gr - H) by abel,
    inner_add_left, inner_add_right, inner_add_right, horth, horth']
  nlinarith [real_inner_self_nonneg (x := Gr - H)]

/-- Augmented node tuple `(λ̃_0, ..., λ̃_{r-1}, 1)` in `(0, 1]` (`eq:Vr1`). -/
def beamAugmentedNodes {r : ℕ} (lam : Fin r → Ioo (0 : ℝ) 1) : Fin (r + 1) → Ioc (0 : ℝ) 1 :=
  Fin.snoc (fun j ↦ ⟨(lam j).1, Ioo_subset_Ioc_self (lam j).2⟩)
    ⟨1, right_mem_Ioc.mpr zero_lt_one⟩

/-- Augmented Galerkin subspace `V_{r+1}^{(λ̃, 1)} = span {ξ_{λ̃_0}, ..., ξ_{λ̃_{r-1}}, ξ_1}`
(`eq:Vr1`). -/
def beamAugmentedSubspace {r : ℕ} (lam : Fin r → Ioo (0 : ℝ) 1) : Submodule ℝ beamSubmodule :=
  Submodule.span ℝ (Set.range fun j : Fin (r + 1) ↦ RKHS.scalarKer beamSubmodule
    ⟨(beamAugmentedNodes lam j).1, Ioc_subset_Icc_self (beamAugmentedNodes lam j).2⟩)

instance instCompleteSpaceBeamAugmentedSubspace {r : ℕ} (lam : Fin r → Ioo (0 : ℝ) 1) :
    CompleteSpace (beamAugmentedSubspace lam) := by
  have : Module.Finite ℝ (beamAugmentedSubspace lam) :=
    Module.Finite.span_of_finite ℝ (Set.finite_range _)
  exact FiniteDimensional.completeSpace ℝ _

/-- Linear independence of the augmented kernel basis `{ξ_{λ̃_0}, ..., ξ_{λ̃_{r-1}}, ξ_1}`
for pairwise distinct interior nodes `λ̃_j ∈ (0, 1)`. -/
theorem beamAugmented_linearIndependent {r : ℕ} {lam : Fin r → Ioo (0 : ℝ) 1}
    (hlam : Function.Injective lam) :
    LinearIndependent ℝ (fun j : Fin (r + 1) ↦ RKHS.scalarKer beamSubmodule
      ⟨(beamAugmentedNodes lam j).1, Ioc_subset_Icc_self (beamAugmentedNodes lam j).2⟩) := by
  refine beamScalarKer_linearIndependent_Ioc fun j₁ j₂ heq ↦ ?_
  induction j₁ using Fin.lastCases with
  | last =>
    induction j₂ using Fin.lastCases with
    | last => rfl
    | cast k₂ =>
      simp only [beamAugmentedNodes, Fin.snoc_last, Fin.snoc_castSucc] at heq
      linarith [(lam k₂).2.2, congrArg (Subtype.val : Ioc (0 : ℝ) 1 → ℝ) heq]
  | cast k₁ =>
    induction j₂ using Fin.lastCases with
    | last =>
      simp only [beamAugmentedNodes, Fin.snoc_last, Fin.snoc_castSucc] at heq
      linarith [(lam k₁).2.2, congrArg (Subtype.val : Ioc (0 : ℝ) 1 → ℝ) heq]
    | cast k₂ =>
      simp only [beamAugmentedNodes, Fin.snoc_castSucc] at heq
      rw [hlam (Subtype.ext (congrArg (Subtype.val : Ioc (0 : ℝ) 1 → ℝ) heq))]

/-- Orthogonal projection onto `V_{r+1}^{(λ̃, 1)}` interpolates `G` at `x = 1` as well as at
every interior center `λ̃_j` (`experiments.tex:1146-1149`). -/
theorem beamAugmented_interp {r : ℕ} (lam : Fin r → Ioo (0 : ℝ) 1) (G : beamSubmodule) :
    let Gr : beamSubmodule := (beamAugmentedSubspace lam).starProjection G
    Gr ⟨1, right_mem_Icc.mpr zero_le_one⟩ = G ⟨1, right_mem_Icc.mpr zero_le_one⟩ ∧
      ∀ j : Fin r,
        Gr ⟨(lam j).1, Ioo_subset_Icc_self (lam j).2⟩ =
          G ⟨(lam j).1, Ioo_subset_Icc_self (lam j).2⟩ := by
  intro Gr
  have hinterp : ∀ k : Fin (r + 1),
      Gr ⟨(beamAugmentedNodes lam k).1, Ioc_subset_Icc_self (beamAugmentedNodes lam k).2⟩ =
        G ⟨(beamAugmentedNodes lam k).1, Ioc_subset_Icc_self (beamAugmentedNodes lam k).2⟩ := by
    intro k
    rw [← sub_eq_zero, ← RKHS.inner_scalarKer_left, ← RKHS.inner_scalarKer_left,
      ← inner_sub_right, real_inner_comm, ← neg_sub G Gr, inner_neg_left,
      (beamAugmentedSubspace lam).starProjection_inner_eq_zero G _ (Submodule.subset_span ⟨k, rfl⟩),
      neg_zero]
  exact ⟨by simpa [beamAugmentedNodes] using hinterp (Fin.last r),
    fun j ↦ by simpa [beamAugmentedNodes] using hinterp j.castSucc⟩

end WeakPDEAndGalerkin

end Papers.arxiv_2610_28224
