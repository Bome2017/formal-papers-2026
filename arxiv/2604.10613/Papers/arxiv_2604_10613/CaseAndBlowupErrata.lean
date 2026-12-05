module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arushi Arushi, Naresh Kumar, "A High-Order
   Conformal FEM for Multidimensional Nonlinear Collisional Breakage Equations: Analysis and
   Computation", arXiv:2604.10613v1, https://arxiv.org/abs/2604.10613. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_10613.Benchmarks
public import Papers.arxiv_2604_10613.ErrataCounterexamples
public import Papers.arxiv_2604_10613.ExactBenchmarks

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Blow-Up Refutation of Global Semidiscrete Existence and Test Case 3–4 Disproofs

Constructs machine-checked counterexamples in `TruncL2 xMax1` and on $\mathbb{R}_+^1$ refuting
three unguarded claims in `arXiv:2604.10613v1` (`NCFE.tex`):

1. **Section 3.1 global `[0, T]` semidiscrete existence** (`NCFE.tex:449–454`):
   - On `P1Submodule` ($\mathcal{D} = (0, 1)$, $\Gamma \equiv 1$, $\beta \equiv 0$, and initial
     datum $u_0 \equiv -1$), `blowupNegUh t = -(1 - t)⁻¹ • 1` is an exact `IsSemidiscreteSolution`
     on `[0, T]` for every `T < 1`, refuting global existence on `[0, 2]`
     (`semidiscrete_global_existence_false`).
   - On the constant conforming subspace `P0Submodule = span {1} ⊆ P1Submodule` ($\Gamma \equiv 1$,
     $\beta(x, y, z) = 12 \max(0, y_0 - x_0)$, strictly positive initial datum $u_0 \equiv 1$),
     `blowupPosUh t = (1 - t)⁻¹ • 1` is an exact `IsSemidiscreteSolution` on `[0, T]` for every
     `T < 1`, refuting global `[0, 2]` existence even for nonnegative data
     (`semidiscrete_global_existence_nonneg_false`).
2. **Section 5.1, Test Case 3** (`NCFE.tex:1679–1682`):
   For $\beta(x, y; z) = \frac{3}{2} x^{1/2} y^{1/2}$ (`ceCase3Beta`), $\Gamma(x, y) = x y$, and
   $u_0(x) = e^{-x}$:
   - $\int_0^y \beta = y^2$ ($= 1 < 2$ at $y = 1$, refuting `HasFragmentMultiplicity`) and
     $\int_0^y x \beta = \frac{3}{5} y^3$ ($= \frac{3}{5} \ne 1$ at $y = 1$, refuting
     `ConservesFragmentHypervolume`);
   - the initial moment rates at $t = 0$ are $\mathcal{M}_0'(0) = 5 \ne 1$ and
     $\mathcal{M}_1'(0) = \frac{62}{5} \ne 0$, contradicting $\mathcal{M}_0(t) = 1 + t$ and
     $\mathcal{M}_1(t) = 1$ (`ceCase3_rate_totalNumber_eq`, `ceCase3_rate_totalHypervol_eq`).
3. **Section 5.1, Test Case 4** (`NCFE.tex:1791–1793`):
   For the polymerization kernel $\Gamma(x, y) = x^{1/3} y^{1/3}$ (`ceCase4Gamma`), $u_0(x) =
   e^{-x}$, and *any* binary breakage kernel ($\nu \equiv 2$), the exact initial zeroth-moment rate
   satisfies $0 \le \mathcal{M}_0'(0) \le (\frac{377}{384})^2 < \frac{49}{50}$
   (`ceCase4_rate_totalNumber_lt`, instantiated unconditionally on `binaryBreakage1D` in
   `ceCase4_uniform_binary_rate_lt`), contradicting $\mathcal{M}_0(t) = 1 + \frac{49}{50} t$.
-/

public section

namespace Papers.arxiv_2604_10613

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

private def euc1C : Euc[1] ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma euc1C_apply (x : Euc[1]) : euc1C x = x 0 := rfl

private lemma euc1C_symm_apply (r : ℝ) (i : Fin 1) : euc1C.symm r i = r := by
  rw [Fin.eq_zero i, ← euc1C_apply, euc1C.apply_symm_apply]

private lemma measurePreserving_euc1C : MeasurePreserving euc1C volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ)

private lemma measurePreserving_euc1C_symm : MeasurePreserving euc1C.symm volume volume :=
  measurePreserving_euc1C.symm

private lemma preimage_posOrthant1C : euc1C ⁻¹' Ioi (0 : ℝ) = posOrthant 1 := by
  ext x; simp [euc1C_apply, Fin.forall_fin_one]

private lemma preimage_lowerBox1C (y : Euc[1]) : euc1C ⁻¹' Ioc 0 (y 0) = lowerBox y := by
  ext x; simp [euc1C_apply, Fin.forall_fin_one]

private lemma preimage_truncDomain_xMax1C :
    euc1C.symm ⁻¹' (truncDomain xMax1 : Set Euc[1]) = Ioo (0 : ℝ) 1 := by
  ext r; simp [mem_truncDomain_iff, euc1C_symm_apply]

private lemma preimage_upperTruncBox_xMax1C (x : Euc[1]) :
    euc1C.symm ⁻¹' upperTruncBox xMax1 x = Ico (x 0) 1 := by
  ext r; simp [mem_upperTruncBox_iff, euc1C_symm_apply]

private lemma setIntegral_posOrthant1C (g : ℝ → ℝ) :
    (∫ x in posOrthant 1, g (x 0)) = ∫ r in Ioi (0 : ℝ), g r := by
  rw [← preimage_posOrthant1C]
  exact measurePreserving_euc1C.setIntegral_preimage_emb euc1C.measurableEmbedding g (Ioi 0)

private lemma setIntegral_lowerBox1C (y : Euc[1]) (g : ℝ → ℝ) :
    (∫ x in lowerBox y, g (x 0)) = ∫ r in Ioc 0 (y 0), g r := by
  rw [← preimage_lowerBox1C y]
  exact measurePreserving_euc1C.setIntegral_preimage_emb euc1C.measurableEmbedding g (Ioc 0 (y 0))

private lemma integrableOn_posOrthant1C {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi (0 : ℝ))) :
    IntegrableOn (fun x : Euc[1] ↦ g (x 0)) (posOrthant 1) := by
  rw [← preimage_posOrthant1C]
  exact (measurePreserving_euc1C.integrableOn_comp_preimage euc1C.measurableEmbedding).mpr hg

private lemma integral_truncMeasure_xMax1C (f : ℝ → ℝ) :
    (∫ x, f (x 0) ∂truncMeasure xMax1) = ∫ r in (0 : ℝ)..1, f r := by
  rw [truncMeasure_def, ← measurePreserving_euc1C_symm.setIntegral_preimage_emb
    euc1C.symm.measurableEmbedding (fun x : Euc[1] ↦ f (x 0)) (truncDomain xMax1 : Set Euc[1])]
  simp only [euc1C_symm_apply, preimage_truncDomain_xMax1C,
    MeasureTheory.restrict_Ioo_eq_restrict_Ioc, intervalIntegral.integral_of_le (zero_le_one' ℝ)]

private lemma integral_upperTruncBox_xMax1C {x : Euc[1]} (hx : x ∈ truncDomain xMax1)
    (f : ℝ → ℝ) : (∫ y in upperTruncBox xMax1 x, f (y 0)) = ∫ r in (x 0)..1, f r := by
  have hx1 : x 0 ≤ 1 := by
    simpa only [xMax1_apply] using (mem_truncDomain_iff.mp hx 0).2.le
  rw [← measurePreserving_euc1C_symm.setIntegral_preimage_emb
    euc1C.symm.measurableEmbedding (fun y : Euc[1] ↦ f (y 0)) (upperTruncBox xMax1 x)]
  simp only [euc1C_symm_apply, preimage_upperTruncBox_xMax1C,
    MeasureTheory.restrict_Ico_eq_restrict_Ioc, intervalIntegral.integral_of_le hx1]

/-! ### 1. Section 3.1 Blow-Up Refuting Global `[0, T]` Semidiscrete Existence -/

section SemidiscreteBlowup

private lemma ae_truncDomain1C : ∀ᵐ x ∂truncMeasure xMax1, x ∈ truncDomain xMax1 := by
  rw [truncMeasure_def]; exact ae_restrict_mem (measurableSet_truncDomain xMax1)

/-- Exact finite-time blow-up trajectory $u_h(t) = -(1 - t)^{-1} \mathbf{1}$ on $[0, T]$ for
`ce4Beta ≡ 0`, `ce1Gamma ≡ 1`, and negative initial datum $u_0 = -\mathbf{1}$. -/
def blowupNegUh (t : ℝ) : TruncL2 xMax1 := (-(1 - t)⁻¹) • truncConstOneL2 xMax1

/-- Time derivative $u_h'(t) = -(1 - t)^{-2} \mathbf{1}$ of `blowupNegUh`. -/
def blowupNegUhDeriv (t : ℝ) : TruncL2 xMax1 := (-((1 - t) ^ 2)⁻¹) • truncConstOneL2 xMax1

theorem blowupNegUh_def :
    blowupNegUh = fun t : ℝ ↦ (-(1 - t)⁻¹) • truncConstOneL2 xMax1 := by rfl
@[simp, grind =] theorem blowupNegUh_apply (t : ℝ) :
    blowupNegUh t = (-(1 - t)⁻¹) • truncConstOneL2 xMax1 := by rfl

theorem blowupNegUhDeriv_def :
    blowupNegUhDeriv = fun t : ℝ ↦ (-((1 - t) ^ 2)⁻¹) • truncConstOneL2 xMax1 := by rfl
@[simp, grind =] theorem blowupNegUhDeriv_apply (t : ℝ) :
    blowupNegUhDeriv t = (-((1 - t) ^ 2)⁻¹) • truncConstOneL2 xMax1 := by rfl

/-- On any horizon $[0, T]$ with $T < 1$, `blowupNegUh` is an exact `IsSemidiscreteSolution` on
`P1Submodule` for `ce4Beta ≡ 0`, `ce1Gamma ≡ 1`, and $u_0 = -\mathbf{1}$. -/
theorem isSemidiscreteSolution_blowupNegUh {T : ℝ} (hT : T < 1) :
    IsSemidiscreteSolution xMax1 ce4Beta ce1Gamma P1Submodule
      blowupNegUh blowupNegUhDeriv (-truncConstOneL2 xMax1) T := by
  rw [isSemidiscreteSolution_iff]
  refine ⟨fun t _ ↦ P1Submodule.smul_mem _ truncConstOneL2_mem_P1Submodule, fun t ht ↦ ?_,
    ?_, fun t ht φ_h _ ↦ ?_⟩
  · have hne : 1 - t ≠ 0 := by linarith [ht.2]
    have hSub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hInv : HasDerivAt (fun s : ℝ ↦ -(1 - s)⁻¹) (-((1 - t) ^ 2)⁻¹) t :=
      ((hSub.inv hne).neg).congr_deriv (by ring)
    exact (hInv.smul_const (truncConstOneL2 xMax1)).hasDerivWithinAt
  · rw [blowupNegUh_apply, sub_zero, inv_one, neg_one_smul]
    exact (Submodule.starProjection_eq_self_iff.mpr
      (P1Submodule.neg_mem truncConstOneL2_mem_P1Submodule)).symm
  · have hne : 1 - t ≠ 0 := by linarith [ht.2]
    rw [blowupNegUhDeriv_apply, blowupNegUh_apply, real_inner_smul_left,
      aggForm_smul_left, aggForm_smul_middle, aggForm_ce1Gamma_constOne, breakForm_ce4Beta_zero]
    have hCoeff : -((1 - t) ^ 2)⁻¹ + (-(1 - t)⁻¹) * (-(1 - t)⁻¹) = 0 := by
      field_simp [hne]; ring
    calc -((1 - t) ^ 2)⁻¹ * inner ℝ (truncConstOneL2 xMax1) φ_h +
          -(1 - t)⁻¹ * (-(1 - t)⁻¹ * inner ℝ (truncConstOneL2 xMax1) φ_h)
        = (-((1 - t) ^ 2)⁻¹ + (-(1 - t)⁻¹) * (-(1 - t)⁻¹)) *
            inner ℝ (truncConstOneL2 xMax1) φ_h := by ring
      _ = 0 := by rw [hCoeff, zero_mul]

/-- Disproof of the unguarded global `[0, T]` existence claim in `NCFE.tex:449–454` on
`P1Submodule` ($\Gamma \equiv 1$, $\beta \equiv 0$, $u_0 = -\mathbf{1}$, $T = 2$). -/
theorem semidiscrete_global_existence_false :
    ¬ ∃ u_h u_h_deriv : ℝ → TruncL2 xMax1,
      IsSemidiscreteSolution xMax1 ce4Beta ce1Gamma P1Submodule
        u_h u_h_deriv (-truncConstOneL2 xMax1) 2 := by
  rintro ⟨u_h, u_h_deriv, hSol⟩
  rw [isSemidiscreteSolution_iff] at hSol
  have hCont : ContinuousOn (fun t : ℝ ↦ ‖u_h t‖) (Icc 0 2) :=
    continuous_norm.comp_continuousOn fun t ht ↦ (hSol.2.1 t ht).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hCont
  let R : ℝ := max M 0 + 2
  have hRpos : 0 < R := by positivity
  let t : ℝ := 1 - R⁻¹
  have htPos : 0 < t := by
    have hInv : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [le_max_right M 0])
    linarith
  have htLt1 : t < 1 := by
    have hInv : 0 < R⁻¹ := inv_pos.mpr hRpos
    linarith
  have htIcc : t ∈ Icc (0 : ℝ) t := ⟨htPos.le, le_rfl⟩
  have hSub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) 2 := Icc_subset_Icc_right (by linarith)
  have hSolT : IsSemidiscreteSolution xMax1 ce4Beta ce1Gamma P1Submodule
      u_h u_h_deriv (-truncConstOneL2 xMax1) t := by
    rw [isSemidiscreteSolution_iff]
    exact ⟨fun s hs ↦ hSol.1 s (hSub hs), fun s hs ↦ (hSol.2.1 s (hSub hs)).mono hSub,
      hSol.2.2.1, fun s hs φ hφ ↦ hSol.2.2.2 s (hSub hs) φ hφ⟩
  have hEq := semidiscreteSolution_unique xMax1_nonneg isBoundedBreakageKernel_ce4Beta
    isBoundedCollisionKernel_ce1Gamma hSolT (isSemidiscreteSolution_blowupNegUh htLt1) t htIcc
  have hNorm1 : ‖truncConstOneL2 xMax1‖ = 1 := by
    have hSq := norm_sq_truncConstOneL2_xMax1
    nlinarith [norm_nonneg (truncConstOneL2 xMax1)]
  have hNormUt : ‖u_h t‖ = R := by
    rw [hEq, blowupNegUh_apply, norm_smul, hNorm1, mul_one, Real.norm_eq_abs, abs_neg,
      abs_of_pos (inv_pos.mpr (by linarith)), show 1 - t = R⁻¹ by ring, inv_inv]
  have hBound : ‖u_h t‖ ≤ M := by
    simpa only [Real.norm_of_nonneg (norm_nonneg (u_h t))] using hM t ⟨htPos.le, by linarith⟩
  linarith [le_max_left M 0]

/-- Conforming constant finite-element subspace $P_0((0, 1)) = \mathrm{span}\{1\} \subseteq
P_1((0, 1))$. -/
def P0Submodule : Submodule ℝ (TruncL2 xMax1) := Submodule.span ℝ {truncConstOneL2 xMax1}
theorem P0Submodule_def : P0Submodule = Submodule.span ℝ {truncConstOneL2 xMax1} := by rfl

instance instFiniteDimensionalP0Submodule : FiniteDimensional ℝ P0Submodule :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_singleton (truncConstOneL2 xMax1))

theorem P0Submodule_le_P1Submodule : P0Submodule ≤ P1Submodule := by
  rw [P0Submodule_def, Submodule.span_singleton_le_iff_mem]
  exact truncConstOneL2_mem_P1Submodule

private lemma breakForm_ce3Beta_constOne :
    breakForm xMax1 ce3Beta ce1Gamma (truncConstOneL2 xMax1) (truncConstOneL2 xMax1)
      (truncConstOneL2 xMax1) = 2 := by
  rw [breakForm_apply]
  have hCongrX : (fun x : Euc[1] ↦ (truncConstOneL2 xMax1 : Euc[1] → ℝ) x *
      ∫ y in upperTruncBox xMax1 x,
        ∫ z, ce3Beta x y z * ce1Gamma y z *
          (truncConstOneL2 xMax1 : Euc[1] → ℝ) y * (truncConstOneL2 xMax1 : Euc[1] → ℝ) z
          ∂truncMeasure xMax1) =ᵐ[truncMeasure xMax1]
      fun x : Euc[1] ↦ 6 * (1 - x 0) ^ 2 := by
    filter_upwards [ae_truncDomain1C, coeFn_truncConstOneL2 xMax1] with x hx hx1
    have hx1le : x 0 ≤ 1 := by
      simpa only [xMax1_apply] using (mem_truncDomain_iff.mp hx 0).2.le
    have hy1_ae : ∀ᵐ y ∂volume.restrict (upperTruncBox xMax1 x),
        (truncConstOneL2 xMax1 : Euc[1] → ℝ) y = 1 := by
      have hRestr : volume.restrict (upperTruncBox xMax1 x) =
          (truncMeasure xMax1).restrict (upperTruncBox xMax1 x) := by
        rw [truncMeasure_def, Measure.restrict_restrict (measurableSet_upperTruncBox xMax1 x),
          inter_eq_self_of_subset_left (upperTruncBox_subset_truncDomain hx)]
      rw [hRestr]; exact ae_restrict_of_ae (coeFn_truncConstOneL2 xMax1)
    have hY_ae : (fun y : Euc[1] ↦ ∫ z, ce3Beta x y z * ce1Gamma y z *
          (truncConstOneL2 xMax1 : Euc[1] → ℝ) y * (truncConstOneL2 xMax1 : Euc[1] → ℝ) z
          ∂truncMeasure xMax1) =ᵐ[volume.restrict (upperTruncBox xMax1 x)]
        fun y : Euc[1] ↦ 12 * (y 0 - x 0) := by
      filter_upwards [ae_restrict_mem (measurableSet_upperTruncBox xMax1 x),
        hy1_ae] with y hyBox hy1
      have hyx : x 0 ≤ y 0 := (mem_upperTruncBox_iff.mp hyBox 0).1
      have hZ_ae : (fun z : Euc[1] ↦ ce3Beta x y z * ce1Gamma y z *
            (truncConstOneL2 xMax1 : Euc[1] → ℝ) y * (truncConstOneL2 xMax1 : Euc[1] → ℝ) z) =ᵐ[
            truncMeasure xMax1]
          fun _ ↦ 12 * (y 0 - x 0) := by
        filter_upwards [coeFn_truncConstOneL2 xMax1] with z hz1
        simp only [ce3Beta_apply, ce1Gamma_apply, hy1, hz1, max_eq_right (sub_nonneg.mpr hyx)]
        ring
      rw [integral_congr_ae hZ_ae,
        integral_truncMeasure_xMax1C (fun _ ↦ 12 * (y 0 - x 0)),
        intervalIntegral.integral_const, sub_zero, one_smul]
    rw [hx1, one_mul, setIntegral_congr_ae (measurableSet_upperTruncBox xMax1 x)
        (ae_imp_of_ae_restrict hY_ae),
      integral_upperTruncBox_xMax1C hx (fun r ↦ 12 * (r - x 0))]
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := x 0) (b := 1) (f := fun r : ℝ ↦ 6 * (r - x 0) ^ 2)
      (f' := fun r : ℝ ↦ 12 * (r - x 0))
      (fun r _ ↦ ((((hasDerivAt_id r).sub_const (x 0)).pow 2).const_mul 6).congr_deriv
        (by simp; ring))
      (Continuous.intervalIntegrable (by fun_prop) (x 0) 1)
    rw [hFTC]; ring
  rw [integral_congr_ae hCongrX, integral_truncMeasure_xMax1C (fun r ↦ 6 * (1 - r) ^ 2)]
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 1) (f := fun r : ℝ ↦ (-2 : ℝ) * (1 - r) ^ 3)
    (f' := fun r : ℝ ↦ 6 * (1 - r) ^ 2)
    (fun r _ ↦
      ((((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).pow 3).const_mul (-2)).congr_deriv
        (by simp; ring))
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [hFTC]; norm_num

/-- Positive finite-time blow-up trajectory $u_h(t) = (1 - t)^{-1} \mathbf{1}$ on $[0, T]$ for
`ce3Beta`, `ce1Gamma ≡ 1`, and strictly positive initial datum $u_0 = \mathbf{1}$. -/
def blowupPosUh (t : ℝ) : TruncL2 xMax1 := (1 - t)⁻¹ • truncConstOneL2 xMax1

/-- Time derivative $u_h'(t) = (1 - t)^{-2} \mathbf{1}$ of `blowupPosUh`. -/
def blowupPosUhDeriv (t : ℝ) : TruncL2 xMax1 := ((1 - t) ^ 2)⁻¹ • truncConstOneL2 xMax1

theorem blowupPosUh_def :
    blowupPosUh = fun t : ℝ ↦ (1 - t)⁻¹ • truncConstOneL2 xMax1 := by rfl
@[simp, grind =] theorem blowupPosUh_apply (t : ℝ) :
    blowupPosUh t = (1 - t)⁻¹ • truncConstOneL2 xMax1 := by rfl

theorem blowupPosUhDeriv_def :
    blowupPosUhDeriv = fun t : ℝ ↦ ((1 - t) ^ 2)⁻¹ • truncConstOneL2 xMax1 := by rfl
@[simp, grind =] theorem blowupPosUhDeriv_apply (t : ℝ) :
    blowupPosUhDeriv t = ((1 - t) ^ 2)⁻¹ • truncConstOneL2 xMax1 := by rfl

/-- Nonnegativity a.e. of `blowupPosUh t` for $t < 1$. -/
theorem blowupPosUh_nonneg_ae {t : ℝ} (ht : t < 1) :
    0 ≤ᵐ[truncMeasure xMax1] (blowupPosUh t : Euc[1] → ℝ) := by
  have hInv : 0 ≤ (1 - t)⁻¹ := (inv_pos.mpr (by linarith)).le
  filter_upwards [Lp.coeFn_smul (1 - t)⁻¹ (truncConstOneL2 xMax1),
    coeFn_truncConstOneL2 xMax1] with x hsmul h1
  rw [blowupPosUh_apply, hsmul, Pi.smul_apply, smul_eq_mul, h1, mul_one]
  exact hInv

/-- On any horizon $[0, T]$ with $T < 1$, `blowupPosUh` is an exact nonnegative
`IsSemidiscreteSolution` on `P0Submodule` for `ce3Beta`, `ce1Gamma ≡ 1`, and $u_0 = \mathbf{1}$. -/
theorem isSemidiscreteSolution_blowupPosUh {T : ℝ} (hT : T < 1) :
    IsSemidiscreteSolution xMax1 ce3Beta ce1Gamma P0Submodule
      blowupPosUh blowupPosUhDeriv (truncConstOneL2 xMax1) T := by
  rw [isSemidiscreteSolution_iff]
  have hMem1 : truncConstOneL2 xMax1 ∈ P0Submodule :=
    Submodule.subset_span (Set.mem_singleton _)
  refine ⟨fun t _ ↦ P0Submodule.smul_mem _ hMem1, fun t ht ↦ ?_, ?_, fun t ht φ_h hφ ↦ ?_⟩
  · have hne : 1 - t ≠ 0 := by linarith [ht.2]
    have hSub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hInv : HasDerivAt (fun s : ℝ ↦ (1 - s)⁻¹) ((1 - t) ^ 2)⁻¹ t :=
      (hSub.inv hne).congr_deriv (by ring)
    exact (hInv.smul_const (truncConstOneL2 xMax1)).hasDerivWithinAt
  · rw [blowupPosUh_apply, sub_zero, inv_one, one_smul]
    exact (Submodule.starProjection_eq_self_iff.mpr hMem1).symm
  · have hne : 1 - t ≠ 0 := by linarith [ht.2]
    rcases Submodule.mem_span_singleton.mp hφ with ⟨a, rfl⟩
    rw [blowupPosUhDeriv_apply, blowupPosUh_apply, inner_smul_right, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_sq_truncConstOneL2_xMax1, mul_one,
      aggForm_smul_right, aggForm_smul_left, aggForm_smul_middle, aggForm_ce1Gamma_constOne,
      real_inner_self_eq_norm_sq, norm_sq_truncConstOneL2_xMax1,
      breakForm_smul_right, breakForm_smul_left, breakForm_smul_middle,
      breakForm_ce3Beta_constOne]
    have hId : ((1 - t) ^ 2)⁻¹ + (1 - t)⁻¹ * ((1 - t)⁻¹ * 1) =
        (1 - t)⁻¹ * ((1 - t)⁻¹ * 2) := by
      field_simp [hne]; ring
    calc a * ((1 - t) ^ 2)⁻¹ + a * ((1 - t)⁻¹ * ((1 - t)⁻¹ * 1))
        = a * (((1 - t) ^ 2)⁻¹ + (1 - t)⁻¹ * ((1 - t)⁻¹ * 1)) := by ring
      _ = a * ((1 - t)⁻¹ * ((1 - t)⁻¹ * 2)) := by rw [hId]
      _ = _ := by ring

/-- Disproof of the unguarded global `[0, T]` existence claim in `NCFE.tex:449–454` even for
strictly positive initial data $u_0 = \mathbf{1} \ge 0$ and bounded nonnegative kernels
(`ce3Beta`, `ce1Gamma`) on `P0Submodule` ($T = 2$). -/
theorem semidiscrete_global_existence_nonneg_false :
    ¬ ∃ u_h u_h_deriv : ℝ → TruncL2 xMax1,
      IsSemidiscreteSolution xMax1 ce3Beta ce1Gamma P0Submodule
        u_h u_h_deriv (truncConstOneL2 xMax1) 2 := by
  rintro ⟨u_h, u_h_deriv, hSol⟩
  rw [isSemidiscreteSolution_iff] at hSol
  have hCont : ContinuousOn (fun t : ℝ ↦ ‖u_h t‖) (Icc 0 2) :=
    continuous_norm.comp_continuousOn fun t ht ↦ (hSol.2.1 t ht).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hCont
  let R : ℝ := max M 0 + 2
  have hRpos : 0 < R := by positivity
  let t : ℝ := 1 - R⁻¹
  have htPos : 0 < t := by
    have hInv : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [le_max_right M 0])
    linarith
  have htLt1 : t < 1 := by
    have hInv : 0 < R⁻¹ := inv_pos.mpr hRpos
    linarith
  have htIcc : t ∈ Icc (0 : ℝ) t := ⟨htPos.le, le_rfl⟩
  have hSub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) 2 := Icc_subset_Icc_right (by linarith)
  have hSolT : IsSemidiscreteSolution xMax1 ce3Beta ce1Gamma P0Submodule
      u_h u_h_deriv (truncConstOneL2 xMax1) t := by
    rw [isSemidiscreteSolution_iff]
    exact ⟨fun s hs ↦ hSol.1 s (hSub hs), fun s hs ↦ (hSol.2.1 s (hSub hs)).mono hSub,
      hSol.2.2.1, fun s hs φ hφ ↦ hSol.2.2.2 s (hSub hs) φ hφ⟩
  have hEq := semidiscreteSolution_unique xMax1_nonneg isBoundedBreakageKernel_ce3Beta
    isBoundedCollisionKernel_ce1Gamma hSolT (isSemidiscreteSolution_blowupPosUh htLt1) t htIcc
  have hNorm1 : ‖truncConstOneL2 xMax1‖ = 1 := by
    have hSq := norm_sq_truncConstOneL2_xMax1
    nlinarith [norm_nonneg (truncConstOneL2 xMax1)]
  have hNormUt : ‖u_h t‖ = R := by
    rw [hEq, blowupPosUh_apply, norm_smul, hNorm1, mul_one, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (by linarith)), show 1 - t = R⁻¹ by ring, inv_inv]
  have hBound : ‖u_h t‖ ≤ M := by
    simpa only [Real.norm_of_nonneg (norm_nonneg (u_h t))] using hM t ⟨htPos.le, by linarith⟩
  linarith [le_max_left M 0]

end SemidiscreteBlowup

/-! ### 2. Shared Exponential-Moment and Continuous Fubini Helpers -/

section MomentIntegralsAndFubini

private lemma hasDerivAt_expPolyTail (n : ℕ) {a : ℝ} (ha : 0 < a) (r : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ -((n.factorial : ℝ) / a ^ (n + 1)) *
        ((∑ k ∈ Finset.range (n + 1), (a * s) ^ k / (k.factorial : ℝ)) * Real.exp (-a * s)))
      (r ^ n * Real.exp (-a * r)) r := by
  let S : ℝ → ℝ := fun u ↦ ∑ k ∈ Finset.range (n + 1), u ^ k / (k.factorial : ℝ)
  have hS : HasDerivAt S (∑ k ∈ Finset.range n, (a * r) ^ k / (k.factorial : ℝ)) (a * r) := by
    have hEq : S = fun u : ℝ ↦ 1 + ∑ k ∈ Finset.range n, u ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      ext u; dsimp only [S]; rw [Finset.sum_range_succ']; simp [add_comm]
    rw [hEq]
    have hTerm : ∀ k ∈ Finset.range n,
        HasDerivAt (fun u : ℝ ↦ u ^ (k + 1) / ((k + 1).factorial : ℝ))
          ((a * r) ^ k / (k.factorial : ℝ)) (a * r) := fun k _ ↦ by
      have h := (hasDerivAt_pow (k + 1) (a * r)).div_const ((k + 1).factorial : ℝ)
      refine h.congr_deriv ?_
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.factorial_succ, Nat.cast_mul]
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hk1, hkf]
    simpa only using (HasDerivAt.fun_sum hTerm).const_add (1 : ℝ)
  have hComp : HasDerivAt (fun s : ℝ ↦ S (a * s))
      ((∑ k ∈ Finset.range n, (a * r) ^ k / (k.factorial : ℝ)) * a) r := by
    have hu : HasDerivAt (fun s : ℝ ↦ a * s) a r :=
      ((hasDerivAt_id r).const_mul a).congr_deriv (mul_one a)
    exact hS.comp r hu
  have hExp : HasDerivAt (fun s : ℝ ↦ Real.exp (-a * s)) (-a * Real.exp (-a * r)) r :=
    (((hasDerivAt_id r).const_mul (-a)).exp).congr_deriv (by simp; ring)
  have hProd := (hComp.mul hExp).const_mul (-((n.factorial : ℝ) / a ^ (n + 1)))
  refine hProd.congr_deriv ?_
  have hSub : ∑ k ∈ Finset.range n, (a * r) ^ k / (k.factorial : ℝ) - S (a * r) =
      -((a * r) ^ n / (n.factorial : ℝ)) := by
    dsimp only [S]; rw [Finset.sum_range_succ]; ring
  have hAlg : (∑ k ∈ Finset.range n, (a * r) ^ k / (k.factorial : ℝ)) * a * Real.exp (-a * r) +
      S (a * r) * (-a * Real.exp (-a * r)) =
      a * Real.exp (-a * r) *
        (∑ k ∈ Finset.range n, (a * r) ^ k / (k.factorial : ℝ) - S (a * r)) := by ring
  rw [hAlg, hSub]
  have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have ha0 : a ≠ 0 := ha.ne'
  rw [mul_pow, pow_succ]
  field_simp [hf, ha0]

private lemma tendsto_expPolyTail (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto
      (fun s : ℝ ↦ -((n.factorial : ℝ) / a ^ (n + 1)) *
        ((∑ k ∈ Finset.range (n + 1), (a * s) ^ k / (k.factorial : ℝ)) * Real.exp (-a * s)))
      atTop (𝓝 0) := by
  have hScale : Tendsto (fun s : ℝ ↦ a * s) atTop atTop := tendsto_id.const_mul_atTop ha
  have hTerm : ∀ k : ℕ,
      Tendsto (fun s : ℝ ↦ (a * s) ^ k * Real.exp (-a * s) / (k.factorial : ℝ)) atTop (𝓝 0) :=
    fun k ↦ by
      have h0 : Tendsto (fun s : ℝ ↦ (a * s) ^ k * Real.exp (-(a * s)) / (k.factorial : ℝ))
          atTop (𝓝 (0 / (k.factorial : ℝ))) :=
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hScale).div_const _
      simpa only [zero_div, neg_mul] using h0
  have hSumGen : ∀ m : ℕ, Tendsto
      (fun s : ℝ ↦ ∑ k ∈ Finset.range m, (a * s) ^ k * Real.exp (-a * s) / (k.factorial : ℝ))
      atTop (𝓝 0) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      simp_rw [Finset.sum_range_succ]
      simpa only [add_zero] using ih.add (hTerm m)
  have h0 := (hSumGen (n + 1)).const_mul (-((n.factorial : ℝ) / a ^ (n + 1)))
  simp only [mul_zero] at h0
  refine h0.congr fun s ↦ ?_
  rw [Finset.sum_mul]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma integrableOn_pow_mul_exp_neg_Ioi (n : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r : ℝ ↦ r ^ n * Real.exp (-a * r)) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun r _ ↦ hasDerivAt_expPolyTail n ha r)
    (fun _ hr ↦ mul_nonneg (pow_nonneg hr.le n) (Real.exp_pos _).le) (tendsto_expPolyTail n ha)

private lemma integral_pow_mul_exp_neg_Ioi (n : ℕ) {a : ℝ} (ha : 0 < a) :
    (∫ r in Ioi (0 : ℝ), r ^ n * Real.exp (-a * r)) = (n.factorial : ℝ) / a ^ (n + 1) := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ ↦ hasDerivAt_expPolyTail n ha r)
    (integrableOn_pow_mul_exp_neg_Ioi n ha) (tendsto_expPolyTail n ha)]
  have hSum0 : (∑ k ∈ Finset.range (1 + n), (k.factorial : ℝ)⁻¹ * (0 : ℝ) ^ k) = 1 := by
    rw [add_comm 1 n, Finset.sum_range_succ']
    simp [zero_pow (Nat.succ_ne_zero _)]
  simp only [mul_zero, Real.exp_zero, mul_one, inv_mul_eq_div] at hSum0 ⊢
  rw [add_comm 1 n] at hSum0
  rw [hSum0]
  ring

private lemma integral_weight_mul_contGain_ce (β : Euc[1] → Euc[1] → Euc[1] → ℝ)
    (Γ : Euc[1] → Euc[1] → ℝ) (w u : Euc[1] → ℝ)
    (hGain : IntegrableOn (fun p : Euc[1] × Euc[1] × Euc[1] ↦
      w p.1 * (β p.1 p.2.1 p.2.2 * Γ p.2.1 p.2.2 * u p.2.1 * u p.2.2)) (contGainDomain 1)) :
    IntegrableOn (fun x ↦ w x * contGain β Γ u x) (posOrthant 1) ∧
      IntegrableOn (fun q : Euc[1] × Euc[1] ↦
        (∫ x in lowerBox q.1, w x * β x q.1 q.2) * (Γ q.1 q.2 * u q.1 * u q.2))
        (posOrthant 1 ×ˢ posOrthant 1) ∧
      (∫ x in posOrthant 1, w x * contGain β Γ u x) =
        ∫ z in posOrthant 1, ∫ y in posOrthant 1,
          (∫ x in lowerBox y, w x * β x y z) * (Γ y z * u y * u z) := by
  let G := (contGainDomain 1).indicator fun p : Euc[1] × Euc[1] × Euc[1] ↦
    w p.1 * (β p.1 p.2.1 p.2.2 * Γ p.2.1 p.2.2 * u p.2.1 * u p.2.2)
  have hGi : Integrable G ((volume : Measure Euc[1]).prod (volume : Measure (Euc[1] × Euc[1]))) :=
    (integrable_indicator_iff (measurableSet_contGainDomain 1)).mpr hGain
  have hSliceX : (fun x ↦ ∫ q, G (x, q)) =ᵐ[volume]
      (posOrthant 1).indicator (fun x ↦ w x * contGain β Γ u x) := by
    filter_upwards [hGi.prod_right_ae] with x hxInt
    by_cases hx : x ∈ posOrthant 1
    · rw [indicator_of_mem hx]
      trans (∫ z, ∫ y, G (x, (y, z)))
      · exact MeasureTheory.integral_prod_symm (fun q ↦ G (x, q)) hxInt
      have hInner : (fun z ↦ ∫ y, G (x, (y, z))) = (posOrthant 1).indicator
          (fun z ↦ ∫ y in upperRay x, w x * (β x y z * Γ y z * u y * u z)) := by
        ext z; by_cases hz : z ∈ posOrthant 1
        · rw [indicator_of_mem hz, ← integral_indicator (measurableSet_upperRay x)]
          congr 1; ext y; by_cases hy : y ∈ upperRay x <;> simp [G, hx, hy, hz]
        · simp [hz, show (fun y ↦ G (x, (y, z))) = 0 by ext; simp [G, hz]]
      rw [hInner, integral_indicator (measurableSet_posOrthant 1)]
      simp_rw [integral_const_mul]; rw [contGain_apply]
    · simp [hx, show (fun q ↦ G (x, q)) = 0 by ext; simp [G, hx]]
  have hIntX := (integrable_indicator_iff (measurableSet_posOrthant 1)).mp
    (hGi.integral_prod_left.congr hSliceX)
  have hSliceYZ : (fun q : Euc[1] × Euc[1] ↦ ∫ x, G (x, q)) =
      (posOrthant 1 ×ˢ posOrthant 1).indicator fun q ↦
        (∫ x in lowerBox q.1, w x * β x q.1 q.2) * (Γ q.1 q.2 * u q.1 * u q.2) := by
    ext ⟨y, z⟩; by_cases hyz : (y, z) ∈ posOrthant 1 ×ˢ posOrthant 1
    · rw [indicator_of_mem hyz]; rcases hyz with ⟨hy, hz⟩
      have hInd : (fun x ↦ G (x, (y, z))) =
          (lowerBox y).indicator fun x ↦ (w x * β x y z) * (Γ y z * u y * u z) := by
        ext x
        have hiff : (x, (y, z)) ∈ contGainDomain 1 ↔ x ∈ lowerBox y := by
          rw [mem_contGainDomain_iff]
          exact ⟨fun ⟨hx, hxy, _⟩ ↦ (mem_posOrthant_and_mem_upperRay_iff.mp ⟨hx, hxy⟩).2,
            fun hx ↦ ⟨(mem_posOrthant_and_mem_upperRay_iff.mpr ⟨hy, hx⟩).1,
              (mem_posOrthant_and_mem_upperRay_iff.mpr ⟨hy, hx⟩).2, hz⟩⟩
        by_cases hx : x ∈ lowerBox y
        · simp only [G, hx, indicator_of_mem, indicator_of_mem (hiff.mpr hx)]; ring
        · simp [G, hx, indicator_of_notMem (fun h ↦ hx (hiff.mp h))]
      rw [hInd, integral_indicator (measurableSet_lowerBox y), integral_mul_const]
    · have h0 : (fun x ↦ G (x, (y, z))) = 0 := funext fun x ↦
        indicator_of_notMem (fun h : (x, (y, z)) ∈ contGainDomain 1 ↦ by
          rw [mem_contGainDomain_iff] at h
          exact hyz ⟨(mem_posOrthant_and_mem_upperRay_iff.mp ⟨h.1, h.2.1⟩).1, h.2.2⟩) _
      simp [hyz, h0]
  have hMeasYZ := (measurableSet_posOrthant 1).prod (measurableSet_posOrthant 1)
  have hIntYZ : IntegrableOn (fun q : Euc[1] × Euc[1] ↦
      (∫ x in lowerBox q.1, w x * β x q.1 q.2) * (Γ q.1 q.2 * u q.1 * u q.2))
      (posOrthant 1 ×ˢ posOrthant 1) := by
    refine (integrable_indicator_iff hMeasYZ).mp ?_
    rw [← hSliceYZ]; exact hGi.integral_prod_right
  have hIntYZProd : Integrable (fun q : Euc[1] × Euc[1] ↦
      (∫ x in lowerBox q.1, w x * β x q.1 q.2) * (Γ q.1 q.2 * u q.1 * u q.2))
      ((volume.restrict (posOrthant 1)).prod (volume.restrict (posOrthant 1))) := by
    rwa [Measure.prod_restrict]
  have hMeasR : (volume : Measure (Euc[1] × Euc[1])).restrict (posOrthant 1 ×ˢ posOrthant 1) =
      (volume.restrict (posOrthant 1)).prod (volume.restrict (posOrthant 1)) := by
    rw [Measure.prod_restrict]; rfl
  refine ⟨hIntX, hIntYZ, ?_⟩
  rw [← integral_indicator (measurableSet_posOrthant 1), integral_congr_ae hSliceX.symm,
    ← MeasureTheory.integral_prod G hGi, MeasureTheory.integral_prod_symm G hGi, hSliceYZ,
    integral_indicator hMeasYZ, hMeasR]
  exact MeasureTheory.integral_prod_symm _ hIntYZProd

end MomentIntegralsAndFubini

/-! ### 3. Section 5.1, Test Case 3 Disproof -/

section TestCase3Disproof

/-- Ternary-labeled breakage kernel $\beta(x, y; z) = \frac{3}{2} x^{1/2} y^{1/2}$ from Section 5.1,
Test Case 3 (`NCFE.tex:1681`). -/
def ceCase3Beta (x y _z : Euc[1]) : ℝ :=
  if 0 < x 0 ∧ x 0 ≤ y 0 then (3 / 2 : ℝ) * Real.sqrt (x 0) * Real.sqrt (y 0) else 0

theorem ceCase3Beta_def : ceCase3Beta = fun x y _z : Euc[1] ↦
    if 0 < x 0 ∧ x 0 ≤ y 0 then (3 / 2 : ℝ) * Real.sqrt (x 0) * Real.sqrt (y 0) else 0 := by rfl

@[simp, grind =] theorem ceCase3Beta_apply (x y z : Euc[1]) :
    ceCase3Beta x y z =
      if 0 < x 0 ∧ x 0 ≤ y 0 then (3 / 2 : ℝ) * Real.sqrt (x 0) * Real.sqrt (y 0) else 0 := by rfl

theorem hasNoOversizeFragments_ceCase3Beta :
    HasNoOversizeFragments (posOrthant 1) ceCase3Beta := by
  rw [hasNoOversizeFragments_iff]
  rintro x _ y _ z _ ⟨i, hxy⟩
  rw [Subsingleton.elim i 0] at hxy
  rw [ceCase3Beta_apply, ite_eq_right_iff]
  rintro ⟨_, hle⟩; linarith

/-- Exact daughter-number integral $\int_0^y \beta(x, y, z)\, dx = y^2$ for `ceCase3Beta`. -/
theorem ceCase3Beta_integral_lowerBox {y : Euc[1]} (hy : y ∈ posOrthant 1) (z : Euc[1]) :
    (∫ x in lowerBox y, ceCase3Beta x y z) = (y 0) ^ 2 := by
  have hy0 : 0 < y 0 := mem_posOrthant_iff.mp hy 0
  have hEq : EqOn (fun x : Euc[1] ↦ ceCase3Beta x y z)
      (fun x : Euc[1] ↦ (3 / 2 : ℝ) * Real.sqrt (y 0) * Real.sqrt (x 0)) (lowerBox y) := by
    intro x hx; have hx0 := mem_lowerBox_iff.mp hx 0
    simp only [ceCase3Beta_apply, hx0, and_self, ↓reduceIte]; ring
  rw [setIntegral_congr_fun (measurableSet_lowerBox y) hEq,
    setIntegral_lowerBox1C y (fun r ↦ (3 / 2 : ℝ) * Real.sqrt (y 0) * Real.sqrt r)]
  have hCongr : (∫ r in Ioc 0 (y 0), (3 / 2 : ℝ) * Real.sqrt (y 0) * Real.sqrt r) =
      ∫ r in Ioc 0 (y 0), (3 / 2 : ℝ) * Real.sqrt (y 0) * r ^ (((3 : ℝ) / 2) - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
    rw [show ((3 : ℝ) / 2) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  rw [hCongr, ← intervalIntegral.integral_of_le hy0.le]
  have hDer : ∀ r : ℝ, HasDerivAt (fun s : ℝ ↦ Real.sqrt (y 0) * s ^ ((3 : ℝ) / 2))
      ((3 / 2 : ℝ) * Real.sqrt (y 0) * r ^ (((3 : ℝ) / 2) - 1)) r := fun r ↦ by
    have h := (Real.hasDerivAt_rpow_const (x := r) (p := (3 : ℝ) / 2)
      (Or.inr (by norm_num))).const_mul (Real.sqrt (y 0))
    exact h.congr_deriv (by ring)
  have hCont : Continuous (fun r : ℝ ↦ (3 / 2 : ℝ) * Real.sqrt (y 0) * r ^ (((3 : ℝ) / 2) - 1)) :=
    continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hDer r)
    (hCont.intervalIntegrable 0 (y 0))]
  rw [Real.zero_rpow (by norm_num), mul_zero, sub_zero, Real.sqrt_eq_rpow,
    ← Real.rpow_add hy0, show (1 : ℝ) / 2 + 3 / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]

/-- `ceCase3Beta` violates `HasFragmentMultiplicity` ($\nu \ge 2$): at $y = 1$,
$\int_0^1 \beta = 1 < 2$. -/
theorem ceCase3Beta_not_hasFragmentMultiplicity :
    ¬ ∃ ν : Euc[1] → Euc[1] → ℝ, HasFragmentMultiplicity (posOrthant 1) ceCase3Beta ν := by
  rintro ⟨ν, hν⟩
  rw [hasFragmentMultiplicity_iff] at hν
  have h := hν diracCase2Point diracCase2Point_mem_posOrthant diracCase2Point
    diracCase2Point_mem_posOrthant
  rw [ceCase3Beta_integral_lowerBox diracCase2Point_mem_posOrthant, diracCase2Point_zero,
    one_pow] at h
  linarith [h.2.1, h.2.2]

/-- Exact hypervolume integral $\int_0^y x \beta(x, y, z)\, dx = \frac{3}{5} y^3$ for
`ceCase3Beta`. -/
theorem ceCase3Beta_hypervol_integral_lowerBox {y : Euc[1]} (hy : y ∈ posOrthant 1) (z : Euc[1]) :
    (∫ x in lowerBox y, hypervolWeight x * ceCase3Beta x y z) = (3 / 5 : ℝ) * (y 0) ^ 3 := by
  have hy0 : 0 < y 0 := mem_posOrthant_iff.mp hy 0
  have hEq : EqOn (fun x : Euc[1] ↦ hypervolWeight x * ceCase3Beta x y z)
      (fun x : Euc[1] ↦ (3 / 2 : ℝ) * Real.sqrt (y 0) * (x 0 * Real.sqrt (x 0)))
      (lowerBox y) := by
    intro x hx; have hx0 := mem_lowerBox_iff.mp hx 0
    simp only [hypervolWeight_apply, Fin.prod_univ_one, ceCase3Beta_apply, hx0, and_self,
      ↓reduceIte]
    ring
  rw [setIntegral_congr_fun (measurableSet_lowerBox y) hEq,
    setIntegral_lowerBox1C y (fun r ↦ (3 / 2 : ℝ) * Real.sqrt (y 0) * (r * Real.sqrt r))]
  have hCongr : (∫ r in Ioc 0 (y 0), (3 / 2 : ℝ) * Real.sqrt (y 0) * (r * Real.sqrt r)) =
      ∫ r in Ioc 0 (y 0), (3 / 2 : ℝ) * Real.sqrt (y 0) * r ^ (((5 : ℝ) / 2) - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    rw [show ((5 : ℝ) / 2) - 1 = 1 + 1 / 2 by norm_num, Real.rpow_add hr.1,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hCongr, ← intervalIntegral.integral_of_le hy0.le]
  have hDer : ∀ r : ℝ, HasDerivAt
      (fun s : ℝ ↦ (3 / 5 : ℝ) * Real.sqrt (y 0) * s ^ ((5 : ℝ) / 2))
      ((3 / 2 : ℝ) * Real.sqrt (y 0) * r ^ (((5 : ℝ) / 2) - 1)) r := fun r ↦ by
    have h := (Real.hasDerivAt_rpow_const (x := r) (p := (5 : ℝ) / 2)
      (Or.inr (by norm_num))).const_mul ((3 / 5 : ℝ) * Real.sqrt (y 0))
    refine h.congr_deriv ?_; ring
  have hCont : Continuous (fun r : ℝ ↦ (3 / 2 : ℝ) * Real.sqrt (y 0) * r ^ (((5 : ℝ) / 2) - 1)) :=
    continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hDer r)
    (hCont.intervalIntegrable 0 (y 0))]
  rw [Real.zero_rpow (by norm_num), mul_zero, sub_zero, Real.sqrt_eq_rpow,
    mul_assoc, ← Real.rpow_add hy0, show (1 : ℝ) / 2 + 5 / 2 = (3 : ℕ) by norm_num,
    Real.rpow_natCast]

/-- `ceCase3Beta` fails local hypervolume conservation: at $y = 1$, $\int_0^1 x \beta = 3/5 \ne 1$.
-/
theorem ceCase3Beta_not_conservesFragmentHypervolume :
    ¬ ConservesFragmentHypervolume (posOrthant 1) ceCase3Beta := by
  intro hCons
  rw [conservesFragmentHypervolume_iff] at hCons
  have h := (hCons diracCase2Point diracCase2Point_mem_posOrthant diracCase2Point
    diracCase2Point_mem_posOrthant).2
  rw [ceCase3Beta_hypervol_integral_lowerBox diracCase2Point_mem_posOrthant,
    hypervolWeight_apply, Fin.prod_univ_one, diracCase2Point_zero] at h
  norm_num at h

private lemma integrableOn_ceCase3_gainDomain (w : Euc[1] → ℝ) (hwCont : Continuous w)
    (hwBound : ∀ x ∈ posOrthant 1, |w x| ≤ 1 + x 0) :
    IntegrableOn (fun p : Euc[1] × Euc[1] × Euc[1] ↦
      w p.1 * (ceCase3Beta p.1 p.2.1 p.2.2 * productCollision1D p.2.1 p.2.2 *
        kostoglouInit1D p.2.1 * kostoglouInit1D p.2.2)) (contGainDomain 1) := by
  let f₁ : Euc[1] → ℝ :=
    fun x ↦ (3 / 2 : ℝ) * (1 + 2 * x 0 + (x 0) ^ 2) * Real.exp (-((1 / 2 : ℝ) * x 0))
  let f₂ : Euc[1] → ℝ := fun y ↦ (y 0 + (y 0) ^ 2) * Real.exp (-((1 / 2 : ℝ) * y 0))
  let f₃ : Euc[1] → ℝ := fun z ↦ z 0 * Real.exp (-1 * z 0)
  have hf₁ : IntegrableOn f₁ (posOrthant 1) := by
    have h0 : IntegrableOn (fun x : Euc[1] ↦ (x 0) ^ 0 * Real.exp (-(1 / 2 : ℝ) * x 0))
        (posOrthant 1) :=
      integrableOn_posOrthant1C (integrableOn_pow_mul_exp_neg_Ioi 0 (by norm_num))
    have h1 : IntegrableOn (fun x : Euc[1] ↦ (x 0) ^ 1 * Real.exp (-(1 / 2 : ℝ) * x 0))
        (posOrthant 1) :=
      integrableOn_posOrthant1C (integrableOn_pow_mul_exp_neg_Ioi 1 (by norm_num))
    have h2 : IntegrableOn (fun x : Euc[1] ↦ (x 0) ^ 2 * Real.exp (-(1 / 2 : ℝ) * x 0))
        (posOrthant 1) :=
      integrableOn_posOrthant1C (integrableOn_pow_mul_exp_neg_Ioi 2 (by norm_num))
    have hSum : IntegrableOn (fun x : Euc[1] ↦
        (3 / 2 : ℝ) * ((x 0) ^ 0 * Real.exp (-(1 / 2 : ℝ) * x 0)) +
          (3 : ℝ) * ((x 0) ^ 1 * Real.exp (-(1 / 2 : ℝ) * x 0)) +
          (3 / 2 : ℝ) * ((x 0) ^ 2 * Real.exp (-(1 / 2 : ℝ) * x 0))) (posOrthant 1) :=
      ((h0.const_mul (3 / 2 : ℝ)).add (h1.const_mul (3 : ℝ))).add (h2.const_mul (3 / 2 : ℝ))
    refine hSum.congr_fun (fun x _ ↦ ?_) (measurableSet_posOrthant 1)
    dsimp only [f₁]; simp only [pow_zero, pow_one]; ring
  have hf₂ : IntegrableOn f₂ (posOrthant 1) := by
    have h1 := integrableOn_posOrthant1C
      (integrableOn_pow_mul_exp_neg_Ioi 1 (by norm_num : (0 : ℝ) < 1 / 2))
    have h2 := integrableOn_posOrthant1C
      (integrableOn_pow_mul_exp_neg_Ioi 2 (by norm_num : (0 : ℝ) < 1 / 2))
    have hAdd : IntegrableOn (fun y : Euc[1] ↦
        (y 0) ^ 1 * Real.exp (-(1 / 2 : ℝ) * y 0) +
          (y 0) ^ 2 * Real.exp (-(1 / 2 : ℝ) * y 0)) (posOrthant 1) := h1.add h2
    refine hAdd.congr_fun (fun y _ ↦ ?_) (measurableSet_posOrthant 1)
    dsimp only [f₂]; simp only [pow_one]; ring
  have hf₃ : IntegrableOn f₃ (posOrthant 1) := by
    have h1 := integrableOn_posOrthant1C (integrableOn_pow_mul_exp_neg_Ioi 1 zero_lt_one)
    exact h1.congr_fun (fun z _ ↦ by dsimp only [f₃]; simp only [pow_one])
      (measurableSet_posOrthant 1)
  have hProd : IntegrableOn (fun p : Euc[1] × Euc[1] × Euc[1] ↦ f₁ p.1 * (f₂ p.2.1 * f₃ p.2.2))
      (posOrthant 1 ×ˢ (posOrthant 1 ×ˢ posOrthant 1)) := by
    have h23 : IntegrableOn (fun q : Euc[1] × Euc[1] ↦ f₂ q.1 * f₃ q.2)
        (posOrthant 1 ×ˢ posOrthant 1) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact hf₂.integrable.mul_prod hf₃.integrable
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hf₁.integrable.mul_prod h23.integrable
  have hSub : contGainDomain 1 ⊆ posOrthant 1 ×ˢ (posOrthant 1 ×ˢ posOrthant 1) := by
    intro p hp
    rw [mem_contGainDomain_iff] at hp
    exact ⟨hp.1, mem_posOrthant_iff.mpr fun i ↦
      (mem_posOrthant_iff.mp hp.1 i).trans_le (mem_upperRay_iff.mp hp.2.1 i), hp.2.2⟩
  have hDom := hProd.mono_set hSub
  have hwProdMeas : AEStronglyMeasurable (fun p : Euc[1] × Euc[1] × Euc[1] ↦ w p.1)
      (volume.restrict (contGainDomain 1)) :=
    (hwCont.comp continuous_fst).aestronglyMeasurable
  have hKerCont : Continuous (fun p : Euc[1] × Euc[1] × Euc[1] ↦
      ((3 / 2 : ℝ) * Real.sqrt (p.1 0) * Real.sqrt (p.2.1 0)) *
        productCollision1D p.2.1 p.2.2 * kostoglouInit1D p.2.1 * kostoglouInit1D p.2.2) := by
    simp only [productCollision1D_def, kostoglouInit1D_def]
    fun_prop
  have hKerEq : ∀ᵐ p ∂volume.restrict (contGainDomain 1),
      ((3 / 2 : ℝ) * Real.sqrt (p.1 0) * Real.sqrt (p.2.1 0)) *
        productCollision1D p.2.1 p.2.2 * kostoglouInit1D p.2.1 * kostoglouInit1D p.2.2 =
      ceCase3Beta p.1 p.2.1 p.2.2 * productCollision1D p.2.1 p.2.2 *
        kostoglouInit1D p.2.1 * kostoglouInit1D p.2.2 := by
    filter_upwards [ae_restrict_mem (measurableSet_contGainDomain 1)] with p hp
    rw [mem_contGainDomain_iff] at hp
    have hx0 : 0 < p.1 0 := mem_posOrthant_iff.mp hp.1 0
    have hxy : p.1 0 ≤ p.2.1 0 := mem_upperRay_iff.mp hp.2.1 0
    simp only [ceCase3Beta_apply, hx0, hxy, and_self, ↓reduceIte]
  have hKerMeas : AEStronglyMeasurable (fun p : Euc[1] × Euc[1] × Euc[1] ↦
      ceCase3Beta p.1 p.2.1 p.2.2 * productCollision1D p.2.1 p.2.2 *
        kostoglouInit1D p.2.1 * kostoglouInit1D p.2.2)
      (volume.restrict (contGainDomain 1)) :=
    hKerCont.aestronglyMeasurable.congr hKerEq
  refine hDom.mono' (hwProdMeas.mul hKerMeas) ?_
  filter_upwards [ae_restrict_mem (measurableSet_contGainDomain 1)] with p hp
  rw [mem_contGainDomain_iff] at hp
  rcases hp with ⟨hx, hxy, hz⟩
  have hx0 : 0 < p.1 0 := mem_posOrthant_iff.mp hx 0
  have hxy0 : p.1 0 ≤ p.2.1 0 := mem_upperRay_iff.mp hxy 0
  have hy0 : 0 < p.2.1 0 := hx0.trans_le hxy0
  have hz0 : 0 < p.2.2 0 := mem_posOrthant_iff.mp hz 0
  rw [Real.norm_eq_abs, abs_mul, ceCase3Beta_apply,
    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hx0, hxy0⟩ h),
    productCollision1D_apply, kostoglouInit1D_apply, kostoglouInit1D_apply]
  have hPos : 0 ≤ (3 / 2 : ℝ) * Real.sqrt (p.1 0) * Real.sqrt (p.2.1 0) *
      (p.2.1 0 * p.2.2 0) * Real.exp (-p.2.1 0) * Real.exp (-p.2.2 0) := by positivity
  rw [abs_of_nonneg hPos]
  have hSqrtX : Real.sqrt (p.1 0) ≤ 1 + p.1 0 := by
    nlinarith [Real.sq_sqrt hx0.le, Real.sqrt_nonneg (p.1 0)]
  have hSqrtY : Real.sqrt (p.2.1 0) ≤ 1 + p.2.1 0 := by
    nlinarith [Real.sq_sqrt hy0.le, Real.sqrt_nonneg (p.2.1 0)]
  have hExpSplit : Real.exp (-p.2.1 0) =
      Real.exp (-((1 / 2 : ℝ) * p.2.1 0)) * Real.exp (-((1 / 2 : ℝ) * p.2.1 0)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hExpMono : Real.exp (-((1 / 2 : ℝ) * p.2.1 0)) ≤ Real.exp (-((1 / 2 : ℝ) * p.1 0)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hwB : |w p.1| ≤ 1 + p.1 0 := hwBound p.1 hx
  have hProdBound : |w p.1| * Real.sqrt (p.1 0) ≤ 1 + 2 * p.1 0 + (p.1 0) ^ 2 := by
    have h1 := mul_le_mul hwB hSqrtX (Real.sqrt_nonneg _) (by positivity)
    linarith [h1]
  have hProdY : Real.sqrt (p.2.1 0) * p.2.1 0 ≤ p.2.1 0 + (p.2.1 0) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hSqrtY hy0.le
    linarith [h1]
  rw [hExpSplit]
  have hStep : |w p.1| * ((3 / 2 : ℝ) * Real.sqrt (p.1 0) * Real.sqrt (p.2.1 0) *
      (p.2.1 0 * p.2.2 0) * (Real.exp (-((1 / 2 : ℝ) * p.2.1 0)) *
        Real.exp (-((1 / 2 : ℝ) * p.2.1 0))) * Real.exp (-p.2.2 0)) ≤
      ((3 / 2 : ℝ) * (1 + 2 * p.1 0 + (p.1 0) ^ 2) * Real.exp (-((1 / 2 : ℝ) * p.1 0))) *
        (((p.2.1 0 + (p.2.1 0) ^ 2) * Real.exp (-((1 / 2 : ℝ) * p.2.1 0))) *
          (p.2.2 0 * Real.exp (-1 * p.2.2 0))) := by
    calc |w p.1| * ((3 / 2 : ℝ) * Real.sqrt (p.1 0) * Real.sqrt (p.2.1 0) *
          (p.2.1 0 * p.2.2 0) * (Real.exp (-((1 / 2 : ℝ) * p.2.1 0)) *
            Real.exp (-((1 / 2 : ℝ) * p.2.1 0))) * Real.exp (-p.2.2 0))
        = (3 / 2 : ℝ) * (|w p.1| * Real.sqrt (p.1 0)) *
            (Real.sqrt (p.2.1 0) * p.2.1 0) *
            Real.exp (-((1 / 2 : ℝ) * p.2.1 0)) * Real.exp (-((1 / 2 : ℝ) * p.2.1 0)) *
            (p.2.2 0 * Real.exp (-1 * p.2.2 0)) := by simp only [neg_one_mul]; ring
      _ ≤ (3 / 2 : ℝ) * (1 + 2 * p.1 0 + (p.1 0) ^ 2) *
            (p.2.1 0 + (p.2.1 0) ^ 2) *
            Real.exp (-((1 / 2 : ℝ) * p.1 0)) * Real.exp (-((1 / 2 : ℝ) * p.2.1 0)) *
            (p.2.2 0 * Real.exp (-1 * p.2.2 0)) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hz0.le (Real.exp_pos _).le)
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hProdBound (by norm_num))
            hProdY (mul_nonneg (Real.sqrt_nonneg _) hy0.le) (by positivity))
            hExpMono (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  simpa only [f₁, f₂, f₃] using hStep

private lemma contLoss_ce_kostoglouInit1D (x : Euc[1]) :
    contLoss productCollision1D kostoglouInit1D x = x 0 * Real.exp (-x 0) := by
  rw [contLoss_apply]
  have hCongr : ∀ y : Euc[1],
      productCollision1D x y * kostoglouInit1D x * kostoglouInit1D y =
        (x 0 * Real.exp (-x 0)) * ((y 0) ^ 1 * Real.exp (-1 * y 0)) := fun y ↦ by
    rw [productCollision1D_apply, kostoglouInit1D_apply, kostoglouInit1D_apply, pow_one,
      neg_one_mul]
    ring
  simp_rw [hCongr, integral_const_mul, setIntegral_posOrthant1C (fun r ↦ r ^ 1 * Real.exp (-1 * r)),
    integral_pow_mul_exp_neg_Ioi 1 zero_lt_one]
  norm_num

/-- Exact initial total-number rate $\mathcal{M}_0'(0) = 5 \ne 1$ for Section 5.1 Test Case 3,
contradicting the claimed $\mathcal{M}_0(t) = 1 + t$. -/
theorem ceCase3_rate_totalNumber_eq :
    (∫ x in posOrthant 1,
      (contGain ceCase3Beta productCollision1D kostoglouInit1D x -
        contLoss productCollision1D kostoglouInit1D x)) = 5 := by
  have hGain : IntegrableOn (fun p : Euc[1] × Euc[1] × Euc[1] ↦
      (1 : ℝ) * (ceCase3Beta p.1 p.2.1 p.2.2 * productCollision1D p.2.1 p.2.2 *
        kostoglouInit1D p.2.1 * kostoglouInit1D p.2.2)) (contGainDomain 1) :=
    integrableOn_ceCase3_gainDomain (fun _ ↦ 1) continuous_const
      (fun x hx ↦ by rw [abs_one]; linarith [mem_posOrthant_iff.mp hx 0])
  obtain ⟨hIntG1, _, hEqG⟩ := integral_weight_mul_contGain_ce ceCase3Beta productCollision1D
    (fun _ ↦ 1) kostoglouInit1D hGain
  simp only [one_mul] at hIntG1 hEqG
  have hLossFn : contLoss productCollision1D kostoglouInit1D =
      fun x : Euc[1] ↦ (x 0) ^ 1 * Real.exp (-1 * x 0) := by
    ext x; rw [contLoss_ce_kostoglouInit1D, pow_one, neg_one_mul]
  have hIntL : IntegrableOn (contLoss productCollision1D kostoglouInit1D) (posOrthant 1) := by
    rw [hLossFn]; exact integrableOn_posOrthant1C (integrableOn_pow_mul_exp_neg_Ioi 1 zero_lt_one)
  have hLossVal : (∫ x in posOrthant 1, contLoss productCollision1D kostoglouInit1D x) = 1 := by
    rw [hLossFn, setIntegral_posOrthant1C (fun r ↦ r ^ 1 * Real.exp (-1 * r)),
      integral_pow_mul_exp_neg_Ioi 1 zero_lt_one]
    norm_num
  have hGainVal : (∫ x in posOrthant 1,
      contGain ceCase3Beta productCollision1D kostoglouInit1D x) = 6 := by
    rw [hEqG]
    have hOuter : ∀ z ∈ posOrthant 1,
        (∫ y in posOrthant 1, (∫ x in lowerBox y, ceCase3Beta x y z) *
          (productCollision1D y z * kostoglouInit1D y * kostoglouInit1D z)) =
        6 * ((z 0) ^ 1 * Real.exp (-1 * z 0)) := fun z _ ↦ by
      have hInner : EqOn (fun y : Euc[1] ↦ (∫ x in lowerBox y, ceCase3Beta x y z) *
            (productCollision1D y z * kostoglouInit1D y * kostoglouInit1D z))
          (fun y : Euc[1] ↦ ((z 0) ^ 1 * Real.exp (-1 * z 0)) *
            ((y 0) ^ 3 * Real.exp (-1 * y 0)))
          (posOrthant 1) := fun y hy ↦ by
        dsimp only
        rw [ceCase3Beta_integral_lowerBox hy z, productCollision1D_apply, kostoglouInit1D_apply,
          kostoglouInit1D_apply, pow_one, neg_one_mul, neg_one_mul]
        ring
      rw [setIntegral_congr_fun (measurableSet_posOrthant 1) hInner, integral_const_mul,
        setIntegral_posOrthant1C (fun r ↦ r ^ 3 * Real.exp (-1 * r)),
        integral_pow_mul_exp_neg_Ioi 3 zero_lt_one]
      norm_num; ring
    rw [setIntegral_congr_fun (measurableSet_posOrthant 1) hOuter, integral_const_mul,
      setIntegral_posOrthant1C (fun r ↦ r ^ 1 * Real.exp (-1 * r)),
      integral_pow_mul_exp_neg_Ioi 1 zero_lt_one]
    norm_num
  rw [integral_sub hIntG1 hIntL, hGainVal, hLossVal]
  norm_num

/-- Exact initial total-hypervolume rate $\mathcal{M}_1'(0) = \frac{62}{5} \ne 0$ for Section 5.1
Test Case 3, contradicting $\mathcal{M}_1(t) = 1$. -/
theorem ceCase3_rate_totalHypervol_eq :
    (∫ x in posOrthant 1, hypervolWeight x *
      (contGain ceCase3Beta productCollision1D kostoglouInit1D x -
        contLoss productCollision1D kostoglouInit1D x)) = 62 / 5 := by
  have hwCont : Continuous (hypervolWeight : Euc[1] → ℝ) := by
    simp only [hypervolWeight_def, Fin.prod_univ_one]; fun_prop
  have hGain : IntegrableOn (fun p : Euc[1] × Euc[1] × Euc[1] ↦
      hypervolWeight p.1 * (ceCase3Beta p.1 p.2.1 p.2.2 * productCollision1D p.2.1 p.2.2 *
        kostoglouInit1D p.2.1 * kostoglouInit1D p.2.2)) (contGainDomain 1) :=
    integrableOn_ceCase3_gainDomain hypervolWeight hwCont fun x hx ↦ by
      rw [hypervolWeight_apply, Fin.prod_univ_one, abs_of_pos (mem_posOrthant_iff.mp hx 0)]
      linarith
  obtain ⟨hIntG1, _, hEqG⟩ := integral_weight_mul_contGain_ce ceCase3Beta productCollision1D
    hypervolWeight kostoglouInit1D hGain
  have hLossFn :
      (fun x : Euc[1] ↦ hypervolWeight x * contLoss productCollision1D kostoglouInit1D x) =
      fun x ↦ (x 0) ^ 2 * Real.exp (-1 * x 0) := by
    ext x; rw [hypervolWeight_apply, Fin.prod_univ_one, contLoss_ce_kostoglouInit1D, neg_one_mul]
    ring
  have hIntL : IntegrableOn
      (fun x ↦ hypervolWeight x * contLoss productCollision1D kostoglouInit1D x)
      (posOrthant 1) := by
    rw [hLossFn]; exact integrableOn_posOrthant1C (integrableOn_pow_mul_exp_neg_Ioi 2 zero_lt_one)
  have hLossVal : (∫ x in posOrthant 1,
      hypervolWeight x * contLoss productCollision1D kostoglouInit1D x) = 2 := by
    rw [hLossFn, setIntegral_posOrthant1C (fun r ↦ r ^ 2 * Real.exp (-1 * r)),
      integral_pow_mul_exp_neg_Ioi 2 zero_lt_one]
    norm_num
  have hGainVal : (∫ x in posOrthant 1,
      hypervolWeight x * contGain ceCase3Beta productCollision1D kostoglouInit1D x) = 72 / 5 := by
    rw [hEqG]
    have hOuter : ∀ z ∈ posOrthant 1,
        (∫ y in posOrthant 1, (∫ x in lowerBox y, hypervolWeight x * ceCase3Beta x y z) *
          (productCollision1D y z * kostoglouInit1D y * kostoglouInit1D z)) =
        (72 / 5 : ℝ) * ((z 0) ^ 1 * Real.exp (-1 * z 0)) := fun z _ ↦ by
      have hInner : EqOn (fun y : Euc[1] ↦
            (∫ x in lowerBox y, hypervolWeight x * ceCase3Beta x y z) *
              (productCollision1D y z * kostoglouInit1D y * kostoglouInit1D z))
          (fun y : Euc[1] ↦ ((3 / 5 : ℝ) * (z 0) ^ 1 * Real.exp (-1 * z 0)) *
            ((y 0) ^ 4 * Real.exp (-1 * y 0)))
          (posOrthant 1) := fun y hy ↦ by
        dsimp only
        rw [ceCase3Beta_hypervol_integral_lowerBox hy z, productCollision1D_apply,
          kostoglouInit1D_apply, kostoglouInit1D_apply, pow_one, neg_one_mul, neg_one_mul]
        ring
      rw [setIntegral_congr_fun (measurableSet_posOrthant 1) hInner, integral_const_mul,
        setIntegral_posOrthant1C (fun r ↦ r ^ 4 * Real.exp (-1 * r)),
        integral_pow_mul_exp_neg_Ioi 4 zero_lt_one]
      norm_num; ring
    rw [setIntegral_congr_fun (measurableSet_posOrthant 1) hOuter, integral_const_mul,
      setIntegral_posOrthant1C (fun r ↦ r ^ 1 * Real.exp (-1 * r)),
      integral_pow_mul_exp_neg_Ioi 1 zero_lt_one]
    norm_num
  have hSubFn : (fun x : Euc[1] ↦ hypervolWeight x *
      (contGain ceCase3Beta productCollision1D kostoglouInit1D x -
        contLoss productCollision1D kostoglouInit1D x)) =
      fun x ↦ hypervolWeight x * contGain ceCase3Beta productCollision1D kostoglouInit1D x -
        hypervolWeight x * contLoss productCollision1D kostoglouInit1D x := by
    ext x; ring
  rw [hSubFn, integral_sub hIntG1 hIntL, hGainVal, hLossVal]
  norm_num

end TestCase3Disproof

/-! ### 4. Section 5.1, Test Case 4 Disproof -/

section TestCase4Disproof

/-- Polymerization collision kernel $\Gamma(x, y) = x^{1/3} y^{1/3}$ ($c = 0$) from Section 5.1,
Test Case 4 (`NCFE.tex:1793`). -/
def ceCase4Gamma (x y : Euc[1]) : ℝ := (x 0) ^ ((1 : ℝ) / 3) * (y 0) ^ ((1 : ℝ) / 3)

theorem ceCase4Gamma_def :
    ceCase4Gamma = fun x y : Euc[1] ↦ (x 0) ^ ((1 : ℝ) / 3) * (y 0) ^ ((1 : ℝ) / 3) := by rfl
@[simp, grind =] theorem ceCase4Gamma_apply (x y : Euc[1]) :
    ceCase4Gamma x y = (x 0) ^ ((1 : ℝ) / 3) * (y 0) ^ ((1 : ℝ) / 3) := by rfl

theorem isSymmetricCollisionKernel_ceCase4Gamma :
    IsSymmetricCollisionKernel (posOrthant 1) ceCase4Gamma := by
  rw [isSymmetricCollisionKernel_iff]
  intro y hy z hz
  refine ⟨by simp only [ceCase4Gamma_apply]; ring, ?_⟩
  exact mul_nonneg (Real.rpow_nonneg (mem_posOrthant_iff.mp hy 0).le _)
    (Real.rpow_nonneg (mem_posOrthant_iff.mp hz 0).le _)

private lemma rpow_one_third_le_linear {r : ℝ} (hr : 0 ≤ r) :
    r ^ ((1 : ℝ) / 3) ≤ (r + 2) / 3 := by
  have hDiff : 0 ≤ ((r + 2) / 3) ^ 3 - r := by
    have hEq : ((r + 2) / 3) ^ 3 - r = (r - 1) ^ 2 * (r + 8) / 27 := by ring
    rw [hEq]; positivity
  have hPow : (r ^ ((1 : ℝ) / 3)) ^ 3 ≤ ((r + 2) / 3) ^ 3 := by
    rw [← Real.rpow_natCast (r ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hr]
    norm_num [Real.rpow_one]; linarith
  exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by linarith) hPow

private lemma integrableOn_rpow_one_third_mul_exp :
    IntegrableOn (fun r : ℝ ↦ r ^ ((1 : ℝ) / 3) * Real.exp (-r)) (Ioi 0) := by
  have hDom : IntegrableOn (fun r : ℝ ↦ ((r + 2) / 3) * Real.exp (-r)) (Ioi 0) := by
    have h1 := integrableOn_pow_mul_exp_neg_Ioi 1 zero_lt_one
    have h0 := integrableOn_pow_mul_exp_neg_Ioi 0 zero_lt_one
    have hAdd : IntegrableOn (fun r : ℝ ↦
        (1 / 3 : ℝ) * (r ^ 1 * Real.exp (-1 * r)) +
          (2 / 3 : ℝ) * (r ^ 0 * Real.exp (-1 * r))) (Ioi 0) :=
      (h1.const_mul (1 / 3 : ℝ)).add (h0.const_mul (2 / 3 : ℝ))
    exact hAdd.congr_fun
      (fun r _ ↦ by simp only [pow_zero, pow_one, neg_one_mul]; ring) measurableSet_Ioi
  have hCont : ContinuousOn (fun r : ℝ ↦ r ^ ((1 : ℝ) / 3) * Real.exp (-r)) (Ioi 0) :=
    ((continuousOn_id (s := Ioi (0 : ℝ))).rpow_const fun _ hr ↦ Or.inl hr.ne').mul
      (Real.continuous_exp.comp continuous_neg).continuousOn
  refine hDom.mono' (hCont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 ≤ r := hr.le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hr0 _) (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right (rpow_one_third_le_linear hr0) (Real.exp_pos _).le

private lemma integral_rpow_one_third_mul_exp_bounds :
    0 ≤ (∫ r in Ioi (0 : ℝ), r ^ ((1 : ℝ) / 3) * Real.exp (-r)) ∧
      (∫ r in Ioi (0 : ℝ), r ^ ((1 : ℝ) / 3) * Real.exp (-r)) ≤ 377 / 384 := by
  let g : ℝ → ℝ := fun r ↦ r ^ ((1 : ℝ) / 3) * Real.exp (-r)
  let h : ℝ → ℝ := fun r ↦ ((r + 2) / 3) * Real.exp (-r)
  have hNonneg : 0 ≤ ∫ r in Ioi (0 : ℝ), g r :=
    setIntegral_nonneg measurableSet_Ioi fun r hr ↦
      mul_nonneg (Real.rpow_nonneg hr.le _) (Real.exp_pos _).le
  have hhInt : IntegrableOn h (Ioi 0) := by
    have h1 := integrableOn_pow_mul_exp_neg_Ioi 1 zero_lt_one
    have h0 := integrableOn_pow_mul_exp_neg_Ioi 0 zero_lt_one
    have hAdd : IntegrableOn (fun r : ℝ ↦
        (1 / 3 : ℝ) * (r ^ 1 * Real.exp (-1 * r)) +
          (2 / 3 : ℝ) * (r ^ 0 * Real.exp (-1 * r))) (Ioi 0) :=
      (h1.const_mul (1 / 3 : ℝ)).add (h0.const_mul (2 / 3 : ℝ))
    exact hAdd.congr_fun
      (fun r _ ↦ by dsimp only [h]; simp only [pow_zero, pow_one, neg_one_mul]; ring)
      measurableSet_Ioi
  have hhVal : (∫ r in Ioi (0 : ℝ), h r) = 1 := by
    have hEq : (fun r : ℝ ↦ h r) =
        fun r ↦ (1 / 3 : ℝ) * (r ^ 1 * Real.exp (-1 * r)) +
          (2 / 3 : ℝ) * (r ^ 0 * Real.exp (-1 * r)) := by
      ext r; dsimp only [h]; simp only [pow_zero, pow_one, neg_one_mul]; ring
    rw [hEq, integral_add
      ((integrableOn_pow_mul_exp_neg_Ioi 1 zero_lt_one).const_mul _)
      ((integrableOn_pow_mul_exp_neg_Ioi 0 zero_lt_one).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_pow_mul_exp_neg_Ioi 1 zero_lt_one, integral_pow_mul_exp_neg_Ioi 0 zero_lt_one]
    norm_num
  have hDiffNonneg : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ h r - g r := fun r hr ↦ by
    dsimp only [h, g]
    have := sub_nonneg.mpr (rpow_one_third_le_linear hr.le)
    nlinarith [Real.exp_pos (-r)]
  have hLowerIoc : (7 / 384 : ℝ) ≤ ∫ r in Ioc (0 : ℝ) (1 / 8), (h r - g r) := by
    have hPt : ∀ r ∈ Ioc (0 : ℝ) (1 / 8), (7 / 48 : ℝ) ≤ h r - g r := fun r hr ↦ by
      have hrPow : r ^ ((1 : ℝ) / 3) ≤ 1 / 2 := by
        have h18 : (1 / 8 : ℝ) ^ ((1 : ℝ) / 3) = 1 / 2 := by
          rw [show (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℕ) by norm_num,
            ← Real.rpow_natCast (1 / 2 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
          norm_num
        exact (Real.rpow_le_rpow hr.1.le hr.2 (by norm_num)).trans_eq h18
      have hLin : 2 / 3 ≤ (r + 2) / 3 := by linarith [hr.1]
      have hExp : 7 / 8 ≤ Real.exp (-r) := by
        have h1 : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]
        exact h1.trans (Real.exp_le_exp.mpr (by linarith [hr.2]))
      dsimp only [h, g]
      have hGap : 1 / 6 ≤ (r + 2) / 3 - r ^ ((1 : ℝ) / 3) := by linarith
      calc (7 / 48 : ℝ) = (1 / 6) * (7 / 8) := by norm_num
        _ ≤ ((r + 2) / 3 - r ^ ((1 : ℝ) / 3)) * Real.exp (-r) :=
            mul_le_mul hGap hExp (by norm_num) (by linarith)
        _ = ((r + 2) / 3) * Real.exp (-r) - r ^ ((1 : ℝ) / 3) * Real.exp (-r) := by ring
    have hConstInt : IntegrableOn (fun _ : ℝ ↦ (7 / 48 : ℝ)) (Ioc 0 (1 / 8)) :=
      continuous_const.integrableOn_Ioc
    have hDiffInt : IntegrableOn (fun r ↦ h r - g r) (Ioc 0 (1 / 8)) :=
      (hhInt.sub integrableOn_rpow_one_third_mul_exp).mono_set Ioc_subset_Ioi_self
    have hMono := setIntegral_mono_on hConstInt hDiffInt measurableSet_Ioc hPt
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 8),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hMono
    linarith
  have hDiffMono : (∫ r in Ioc (0 : ℝ) (1 / 8), (h r - g r)) ≤
      ∫ r in Ioi (0 : ℝ), (h r - g r) :=
    setIntegral_mono_set (hhInt.sub integrableOn_rpow_one_third_mul_exp)
      (ae_restrict_of_forall_mem measurableSet_Ioi hDiffNonneg) Ioc_subset_Ioi_self.eventuallySubset
  have hSubInt : (∫ r in Ioi (0 : ℝ), (h r - g r)) =
      (∫ r in Ioi (0 : ℝ), h r) - ∫ r in Ioi (0 : ℝ), g r :=
    integral_sub hhInt integrableOn_rpow_one_third_mul_exp
  refine ⟨hNonneg, ?_⟩
  linarith [hLowerIoc, hDiffMono, hSubInt, hhVal]

/-- For the polymerization kernel $\Gamma(x, y) = x^{1/3} y^{1/3}$ (`ceCase4Gamma`), exponential
initial datum $u_0(x) = e^{-x}$ (`kostoglouInit1D`), and *any* binary breakage kernel $\beta$
(`HasFragmentMultiplicity (posOrthant 1) β (fun _ _ ↦ 2)`), the exact initial zeroth-moment rate
satisfies $0 \le \mathcal{M}_0'(0) \le (377/384)^2 < 49/50$, refuting the $\mathcal{M}_0(t) =
1 + \frac{49}{50} t$ law asserted in `NCFE.tex:1793`. -/
theorem ceCase4_rate_totalNumber_lt {β : Euc[1] → Euc[1] → Euc[1] → ℝ}
    (hMult : HasFragmentMultiplicity (posOrthant 1) β (fun _ _ ↦ 2))
    (hGain : IntegrableOn (fun p : Euc[1] × Euc[1] × Euc[1] ↦
      β p.1 p.2.1 p.2.2 * ceCase4Gamma p.2.1 p.2.2 * kostoglouInit1D p.2.1 *
        kostoglouInit1D p.2.2) (contGainDomain 1))
    (hLoss : IntegrableOn (fun q : Euc[1] × Euc[1] ↦
      ceCase4Gamma q.1 q.2 * kostoglouInit1D q.1 * kostoglouInit1D q.2)
      (posOrthant 1 ×ˢ posOrthant 1)) :
    0 ≤ (∫ x in posOrthant 1, (contGain β ceCase4Gamma kostoglouInit1D x -
        contLoss ceCase4Gamma kostoglouInit1D x)) ∧
      (∫ x in posOrthant 1, (contGain β ceCase4Gamma kostoglouInit1D x -
        contLoss ceCase4Gamma kostoglouInit1D x)) < 49 / 50 := by
  rw [contGain_sub_contLoss_totalNumber_eq hMult hGain hLoss]
  let I : ℝ := ∫ r in Ioi (0 : ℝ), r ^ ((1 : ℝ) / 3) * Real.exp (-r)
  have hRateEq : (∫ z in posOrthant 1, ∫ y in posOrthant 1,
      ((2 : ℝ) - 1) * ceCase4Gamma y z * kostoglouInit1D y * kostoglouInit1D z) = I ^ 2 := by
    have hInner : ∀ z ∈ posOrthant 1,
        (∫ y in posOrthant 1, ((2 : ℝ) - 1) * ceCase4Gamma y z *
          kostoglouInit1D y * kostoglouInit1D z) =
        ((z 0) ^ ((1 : ℝ) / 3) * Real.exp (-z 0)) * I := fun z _ ↦ by
      have hCongr : ∀ y : Euc[1], ((2 : ℝ) - 1) * ceCase4Gamma y z *
            kostoglouInit1D y * kostoglouInit1D z =
          ((z 0) ^ ((1 : ℝ) / 3) * Real.exp (-z 0)) *
            ((y 0) ^ ((1 : ℝ) / 3) * Real.exp (-y 0)) := fun y ↦ by
        rw [ceCase4Gamma_apply, kostoglouInit1D_apply, kostoglouInit1D_apply]; ring
      simp_rw [hCongr, integral_const_mul,
        setIntegral_posOrthant1C (fun r ↦ r ^ ((1 : ℝ) / 3) * Real.exp (-r))]
      dsimp only [I]
    rw [setIntegral_congr_fun (measurableSet_posOrthant 1) hInner, integral_mul_const,
      setIntegral_posOrthant1C (fun r ↦ r ^ ((1 : ℝ) / 3) * Real.exp (-r))]
    dsimp only [I]; ring
  rw [hRateEq]
  obtain ⟨hI0, hIup⟩ := integral_rpow_one_third_mul_exp_bounds
  refine ⟨sq_nonneg I, ?_⟩
  have hSq : I ^ 2 ≤ (377 / 384 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hI0 hIup 2
  linarith [hSq]

/-- Unconditional specialization of `ceCase4_rate_totalNumber_lt` to the canonical binary breakage
kernel `binaryBreakage1D`, discharging all Fubini integrability hypotheses automatically. -/
theorem ceCase4_uniform_binary_rate_lt :
    0 ≤ (∫ x in posOrthant 1, (contGain binaryBreakage1D ceCase4Gamma kostoglouInit1D x -
        contLoss ceCase4Gamma kostoglouInit1D x)) ∧
      (∫ x in posOrthant 1, (contGain binaryBreakage1D ceCase4Gamma kostoglouInit1D x -
        contLoss ceCase4Gamma kostoglouInit1D x)) < 49 / 50 := by
  have hLoss : IntegrableOn (fun q : Euc[1] × Euc[1] ↦
      ceCase4Gamma q.1 q.2 * kostoglouInit1D q.1 * kostoglouInit1D q.2)
      (posOrthant 1 ×ˢ posOrthant 1) := by
    have hFactor : IntegrableOn (fun x : Euc[1] ↦ (x 0) ^ ((1 : ℝ) / 3) * Real.exp (-x 0))
        (posOrthant 1) := integrableOn_posOrthant1C integrableOn_rpow_one_third_mul_exp
    have hProd : IntegrableOn (fun q : Euc[1] × Euc[1] ↦
        ((q.1 0) ^ ((1 : ℝ) / 3) * Real.exp (-q.1 0)) *
          ((q.2 0) ^ ((1 : ℝ) / 3) * Real.exp (-q.2 0)))
        (posOrthant 1 ×ˢ posOrthant 1) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact hFactor.integrable.mul_prod hFactor.integrable
    refine hProd.congr_fun (fun q _ ↦ ?_) ((measurableSet_posOrthant 1).prod
      (measurableSet_posOrthant 1))
    rw [ceCase4Gamma_apply, kostoglouInit1D_apply, kostoglouInit1D_apply]; ring
  have hGain : IntegrableOn (fun p : Euc[1] × Euc[1] × Euc[1] ↦
      binaryBreakage1D p.1 p.2.1 p.2.2 * ceCase4Gamma p.2.1 p.2.2 * kostoglouInit1D p.2.1 *
        kostoglouInit1D p.2.2) (contGainDomain 1) := by
    let g₁ : ℝ → ℝ := fun r ↦ 2 * r ^ (-(2 : ℝ) / 3) * Real.exp (-(1 / 2 : ℝ) * r)
    have hg₁Ioi : IntegrableOn g₁ (Ioi 0) := by
      have hIoc : IntegrableOn g₁ (Ioc 0 1) := by
        have hRpow : IntegrableOn (fun r : ℝ ↦ r ^ (-(2 : ℝ) / 3)) (Ioc 0 1) :=
          (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(2 : ℝ) / 3)).1
        refine (hRpow.const_mul 2).mono' ?_ ?_
        · have hCont : ContinuousOn g₁ (Ioo 0 1) :=
            ((continuousOn_const.mul
              ((continuousOn_id (s := Ioo (0 : ℝ) 1)).rpow_const fun _ hr ↦ Or.inl hr.1.ne')).mul
              (by fun_prop : Continuous fun r : ℝ ↦
                Real.exp (-(1 / 2 : ℝ) * r)).continuousOn)
          rw [← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
          exact hCont.aestronglyMeasurable measurableSet_Ioo
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          dsimp only [g₁]
          have hPos : 0 ≤ 2 * r ^ (-(2 : ℝ) / 3) * Real.exp (-(1 / 2 : ℝ) * r) :=
            mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hr.1.le _)) (Real.exp_pos _).le
          rw [Real.norm_eq_abs, abs_of_nonneg hPos]
          exact mul_le_of_le_one_right (mul_nonneg zero_le_two (Real.rpow_nonneg hr.1.le _))
            (Real.exp_le_one_iff.mpr (by linarith [hr.1]))
      have hIoi1 : IntegrableOn g₁ (Ioi 1) := by
        have hExp : IntegrableOn (fun r : ℝ ↦ 2 * (r ^ 0 * Real.exp (-(1 / 2 : ℝ) * r)))
            (Ioi 1) := by
          have hBase : IntegrableOn (fun r : ℝ ↦ 2 * (r ^ 0 * Real.exp (-(1 / 2 : ℝ) * r)))
              (Ioi 0) :=
            (integrableOn_pow_mul_exp_neg_Ioi 0 (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2
          exact hBase.mono_set (Ioi_subset_Ioi zero_le_one)
        have hCont : ContinuousOn g₁ (Ioi 1) :=
          ((continuousOn_const.mul
            ((continuousOn_id (s := Ioi (1 : ℝ))).rpow_const fun _ hr ↦
              Or.inl (zero_lt_one.trans hr).ne')).mul
            (by fun_prop : Continuous fun r : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * r)).continuousOn)
        refine hExp.mono' (hCont.aestronglyMeasurable measurableSet_Ioi) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        dsimp only [g₁]
        have hr1 : (1 : ℝ) ≤ r := hr.le
        have hPos : 0 ≤ 2 * r ^ (-(2 : ℝ) / 3) * Real.exp (-(1 / 2 : ℝ) * r) :=
          mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (zero_le_one.trans hr1) _))
            (Real.exp_pos _).le
        rw [Real.norm_eq_abs, abs_of_nonneg hPos, pow_zero, one_mul]
        have hRpowLe : r ^ (-(2 : ℝ) / 3) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hr1 (by norm_num)
        nlinarith [Real.exp_pos (-(1 / 2 : ℝ) * r)]
      rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
      exact hIoc.union hIoi1
    have hf₁ : IntegrableOn (fun x : Euc[1] ↦ g₁ (x 0)) (posOrthant 1) :=
      integrableOn_posOrthant1C hg₁Ioi
    have hf₂ : IntegrableOn (fun y : Euc[1] ↦ Real.exp (-(1 / 2 : ℝ) * y 0)) (posOrthant 1) := by
      have h0 := integrableOn_posOrthant1C
        (integrableOn_pow_mul_exp_neg_Ioi 0 (by norm_num : (0 : ℝ) < 1 / 2))
      refine h0.congr_fun (fun y _ ↦ by simp) (measurableSet_posOrthant 1)
    have hf₃ : IntegrableOn (fun z : Euc[1] ↦ (z 0) ^ ((1 : ℝ) / 3) * Real.exp (-z 0))
        (posOrthant 1) := integrableOn_posOrthant1C integrableOn_rpow_one_third_mul_exp
    have hProd : IntegrableOn (fun p : Euc[1] × Euc[1] × Euc[1] ↦
        g₁ (p.1 0) * (Real.exp (-(1 / 2 : ℝ) * p.2.1 0) *
          ((p.2.2 0) ^ ((1 : ℝ) / 3) * Real.exp (-p.2.2 0))))
        (posOrthant 1 ×ˢ (posOrthant 1 ×ˢ posOrthant 1)) := by
      have h23 : IntegrableOn (fun q : Euc[1] × Euc[1] ↦
          Real.exp (-(1 / 2 : ℝ) * q.1 0) * ((q.2 0) ^ ((1 : ℝ) / 3) * Real.exp (-q.2 0)))
          (posOrthant 1 ×ˢ posOrthant 1) := by
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact hf₂.integrable.mul_prod hf₃.integrable
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact hf₁.integrable.mul_prod h23.integrable
    have hSub : contGainDomain 1 ⊆ posOrthant 1 ×ˢ (posOrthant 1 ×ˢ posOrthant 1) := by
      intro p hp
      rw [mem_contGainDomain_iff] at hp
      exact ⟨hp.1, mem_posOrthant_iff.mpr fun i ↦
        (mem_posOrthant_iff.mp hp.1 i).trans_le (mem_upperRay_iff.mp hp.2.1 i), hp.2.2⟩
    have hDom := hProd.mono_set hSub
    have hKerCont : ContinuousOn (fun p : Euc[1] × Euc[1] × Euc[1] ↦
        (2 / p.2.1 0) * ((p.2.1 0) ^ ((1 : ℝ) / 3) * (p.2.2 0) ^ ((1 : ℝ) / 3)) *
          Real.exp (-p.2.1 0) * Real.exp (-p.2.2 0)) (contGainDomain 1) := by
      refine ((((continuousOn_const.div (EuclideanSpace.proj (0 : Fin 1) |>.continuous.comp
        (continuous_fst.comp continuous_snd)).continuousOn fun p hp ↦ ?_).mul
        (((EuclideanSpace.proj (0 : Fin 1) |>.continuous.comp
          (continuous_fst.comp continuous_snd)).continuousOn.rpow_const fun p hp ↦ ?_).mul
          ((EuclideanSpace.proj (0 : Fin 1) |>.continuous.comp
            (continuous_snd.comp continuous_snd)).continuousOn.rpow_const fun p hp ↦ ?_))).mul
        (by fun_prop : Continuous fun p : Euc[1] × Euc[1] × Euc[1] ↦
          Real.exp (-p.2.1 0)).continuousOn).mul
        (by fun_prop : Continuous fun p : Euc[1] × Euc[1] × Euc[1] ↦
          Real.exp (-p.2.2 0)).continuousOn)
      · rw [mem_contGainDomain_iff] at hp
        exact ((mem_posOrthant_iff.mp hp.1 0).trans_le (mem_upperRay_iff.mp hp.2.1 0)).ne'
      · rw [mem_contGainDomain_iff] at hp
        exact Or.inl ((mem_posOrthant_iff.mp hp.1 0).trans_le
          (mem_upperRay_iff.mp hp.2.1 0)).ne'
      · rw [mem_contGainDomain_iff] at hp
        exact Or.inl (mem_posOrthant_iff.mp hp.2.2 0).ne'
    have hKerEq : EqOn (fun p : Euc[1] × Euc[1] × Euc[1] ↦
        (2 / p.2.1 0) * ((p.2.1 0) ^ ((1 : ℝ) / 3) * (p.2.2 0) ^ ((1 : ℝ) / 3)) *
          Real.exp (-p.2.1 0) * Real.exp (-p.2.2 0))
        (fun p : Euc[1] × Euc[1] × Euc[1] ↦
          binaryBreakage1D p.1 p.2.1 p.2.2 * ceCase4Gamma p.2.1 p.2.2 * kostoglouInit1D p.2.1 *
            kostoglouInit1D p.2.2) (contGainDomain 1) := by
      intro p hp
      rw [mem_contGainDomain_iff] at hp
      have hx0 : 0 < p.1 0 := mem_posOrthant_iff.mp hp.1 0
      have hxy : p.1 0 ≤ p.2.1 0 := mem_upperRay_iff.mp hp.2.1 0
      simp only [binaryBreakage1D_apply, hx0, hxy, and_self, ↓reduceIte, ceCase4Gamma_apply,
        kostoglouInit1D_apply]
    have hMeas : AEStronglyMeasurable (fun p : Euc[1] × Euc[1] × Euc[1] ↦
        binaryBreakage1D p.1 p.2.1 p.2.2 * ceCase4Gamma p.2.1 p.2.2 *
          kostoglouInit1D p.2.1 * kostoglouInit1D p.2.2) (volume.restrict (contGainDomain 1)) :=
      (hKerCont.aestronglyMeasurable (measurableSet_contGainDomain 1)).congr
        ((ae_restrict_mem (measurableSet_contGainDomain 1)).mono fun p hp ↦ hKerEq hp)
    refine hDom.mono' hMeas ?_
    filter_upwards [ae_restrict_mem (measurableSet_contGainDomain 1)] with p hp
    rw [mem_contGainDomain_iff] at hp
    rcases hp with ⟨hx, hxy, hz⟩
    have hx0 : 0 < p.1 0 := mem_posOrthant_iff.mp hx 0
    have hxy0 : p.1 0 ≤ p.2.1 0 := mem_upperRay_iff.mp hxy 0
    have hy0 : 0 < p.2.1 0 := hx0.trans_le hxy0
    have hz0 : 0 < p.2.2 0 := mem_posOrthant_iff.mp hz 0
    rw [binaryBreakage1D_apply, ite_eq_left ⟨hx0, hxy0⟩, ceCase4Gamma_apply, kostoglouInit1D_apply,
      kostoglouInit1D_apply, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hDivRpow : (2 / p.2.1 0) * (p.2.1 0) ^ ((1 : ℝ) / 3) =
        2 * (p.2.1 0) ^ (-(2 : ℝ) / 3) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, mul_assoc, ← Real.rpow_add hy0]
      norm_num
    have hMonoY : (p.2.1 0) ^ (-(2 : ℝ) / 3) ≤ (p.1 0) ^ (-(2 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_nonpos hx0 hxy0 (by norm_num)
    have hExpSplit : Real.exp (-p.2.1 0) =
        Real.exp (-(1 / 2 : ℝ) * p.2.1 0) * Real.exp (-(1 / 2 : ℝ) * p.2.1 0) := by
      rw [← Real.exp_add]; congr 1; ring
    have hExpMono : Real.exp (-(1 / 2 : ℝ) * p.2.1 0) ≤ Real.exp (-(1 / 2 : ℝ) * p.1 0) :=
      Real.exp_le_exp.mpr (by linarith)
    calc (2 / p.2.1 0) * ((p.2.1 0) ^ ((1 : ℝ) / 3) * (p.2.2 0) ^ ((1 : ℝ) / 3)) *
          Real.exp (-p.2.1 0) * Real.exp (-p.2.2 0)
        = (2 * (p.2.1 0) ^ (-(2 : ℝ) / 3) * Real.exp (-(1 / 2 : ℝ) * p.2.1 0)) *
            (Real.exp (-(1 / 2 : ℝ) * p.2.1 0) *
              ((p.2.2 0) ^ ((1 : ℝ) / 3) * Real.exp (-p.2.2 0))) := by
          rw [← hDivRpow, hExpSplit]; ring
      _ ≤ g₁ (p.1 0) * (Real.exp (-(1 / 2 : ℝ) * p.2.1 0) *
            ((p.2.2 0) ^ ((1 : ℝ) / 3) * Real.exp (-p.2.2 0))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp only [g₁]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hMonoY (by norm_num)) hExpMono
            (Real.exp_pos _).le (by positivity)
  exact ceCase4_rate_totalNumber_lt hasFragmentMultiplicity_binaryBreakage1D hGain hLoss

end TestCase4Disproof

end

end Papers.arxiv_2604_10613
