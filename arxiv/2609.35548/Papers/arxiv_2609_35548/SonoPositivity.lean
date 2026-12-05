module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Genheng Zhao, "A note on large clusters of
   $E_2$-numbers", arXiv:2609.35548, https://arxiv.org/abs/2609.35548. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Sieve.SemiprimeSieve.Defs
public import PaperLib.NumberTheory.Sieve.SemiprimeSieve.Functionals
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Fiber $L^2$ Bounds, Exact Square Completion, and $\theta$-Continuity of $\mathcal{E}_{k,\eta}$

This module formalizes the core $L^2(\mathcal{R}_k)$ functional analysis and Lemma 3.2 from
Section 3 of Genheng Zhao, *A note on large clusters of $E_2$-numbers* (`arXiv:2609.35548`):

1. Simplex geometry, Fubini coordinate splitting, fiber $L^2$ bounds for $A_m$ and $B_{m,\xi}$
   ($J_k^{(m)}(F) \le I_k(F)$ and $\|B_{m,\xi}(F)\|_2^2 \le \frac{\theta}{\theta - 2\xi}
   I_k(F)$), and the tail fiber operator `tailFiber` with $L^2$ stability in the cutoff.
2. Lemma 3.2 (`lem:square`, `eq:square`): exact square completion for Sono's $E_2$-positivity
   functional $\mathcal{E}_{k,\eta}(F)$ on $L^2(\mathcal{R}_k)$ (both in `fiberB` form and in
   singularity-free `tailFiber` form) and nonnegativity for $0 < \theta \le 1$.
3. Continuity of $\theta' \mapsto \mathcal{E}_{k,\eta,\theta'}(F)$ at $0 < 2\eta < \theta < 2$
   for $F \in L^2(\mathcal{R}_k)$.

All theorems in this module depend only on standard Lean axioms.
-/

public section

open Filter Finset MeasureTheory Metric Set
open scoped ENNReal Topology

namespace Papers.arxiv_2609_35548

/-! ### Simplex geometry, Fubini coordinate splitting, and fiber $L^2$ bounds -/

/-- The standard $k$-simplex $\mathcal{R}_k$ is closed in $\mathbb{R}^k$. -/
theorem isClosed_simplexRk (k : ℕ) : IsClosed (SemiprimeSieve.simplexRk k) := by
  rw [SemiprimeSieve.simplexRk_def]
  have h1 : IsClosed {u : Fin k → ℝ | ∀ i, 0 ≤ u i} := by
    simpa only [Set.ofPred_forall] using isClosed_iInter fun i ↦
      isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {u : Fin k → ℝ | ∑ i, u i ≤ 1} := isClosed_le (by fun_prop) continuous_const
  exact h1.inter h2

/-- The standard $k$-simplex $\mathcal{R}_k$ is Borel measurable. -/
theorem measurableSet_simplexRk (k : ℕ) : MeasurableSet (SemiprimeSieve.simplexRk k) :=
  (isClosed_simplexRk k).measurableSet

/-- Every point of $\mathcal{R}_k$ lies in the closed unit ball of $\mathbb{R}^k$. -/
private theorem simplexRk_subset_closedBall (k : ℕ) :
    SemiprimeSieve.simplexRk k ⊆ closedBall (0 : Fin k → ℝ) 1 := by
  intro u hu; rw [SemiprimeSieve.mem_simplexRk_iff] at hu; rw [mem_closedBall_zero_iff]
  refine pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hu.1 i)]
  exact (Finset.single_le_sum (fun j _ ↦ hu.1 j) (Finset.mem_univ i)).trans hu.2

/-- The standard $k$-simplex $\mathcal{R}_k$ is compact. -/
theorem isCompact_simplexRk (k : ℕ) : IsCompact (SemiprimeSieve.simplexRk k) :=
  IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Fin k → ℝ) 1) (isClosed_simplexRk k)
    (simplexRk_subset_closedBall k)

/-- The deleted-coordinate unit cube $[0,1]^{k-1}$ is closed. -/
theorem isClosed_unitCubeHat {k : ℕ} (m : Fin k) : IsClosed (SemiprimeSieve.unitCubeHat m) := by
  rw [SemiprimeSieve.unitCubeHat_def]; exact isClosed_set_pi fun _ _ ↦ isClosed_Icc

/-- The deleted-coordinate unit cube $[0,1]^{k-1}$ is Borel measurable. -/
theorem measurableSet_unitCubeHat {k : ℕ} (m : Fin k) :
    MeasurableSet (SemiprimeSieve.unitCubeHat m) :=
  (isClosed_unitCubeHat m).measurableSet

/-- The deleted-coordinate unit cube $[0,1]^{k-1}$ is compact. -/
theorem isCompact_unitCubeHat {k : ℕ} (m : Fin k) : IsCompact (SemiprimeSieve.unitCubeHat m) := by
  rw [SemiprimeSieve.unitCubeHat_def]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Zero-extension outside $\mathcal{R}_k$ belongs to $L^2(\mathbb{R}^k)$ if and only if $F$ belongs
to $L^2(\mathcal{R}_k)$. -/
theorem memLp_extendSimplex_iff {k : ℕ} {F : (Fin k → ℝ) → ℝ} :
    MemLp (SemiprimeSieve.extendSimplex F) 2 volume ↔
      MemLp F 2 (volume.restrict (SemiprimeSieve.simplexRk k)) := by
  rw [SemiprimeSieve.extendSimplex_def]
  exact memLp_indicator_iff_restrict (measurableSet_simplexRk k).nullMeasurableSet

/-- Sono's $I$-functional equals the global $L^2$ square integral of `extendSimplex F`. -/
theorem sonoIntegralI_eq_integral_extendSimplex_sq (k : ℕ) (F : (Fin k → ℝ) → ℝ) :
    SemiprimeSieve.sonoIntegralI k F = ∫ u, (SemiprimeSieve.extendSimplex F u) ^ 2 := by
  rw [SemiprimeSieve.sonoIntegralI_def]
  have hsq : (fun u ↦ (SemiprimeSieve.extendSimplex F u) ^ 2) =
      (SemiprimeSieve.simplexRk k).indicator (fun u ↦ (F u) ^ 2) := by
    ext u; by_cases hu : u ∈ SemiprimeSieve.simplexRk k <;>
      simp [SemiprimeSieve.extendSimplex_def, hu]
  rw [hsq, integral_indicator (measurableSet_simplexRk k)]

private theorem volume_simplexRk_lt_top (k : ℕ) :
    volume (SemiprimeSieve.simplexRk k) < ∞ :=
  (measure_mono (simplexRk_subset_closedBall k)).trans_lt
    (isCompact_closedBall (0 : Fin k → ℝ) 1).measure_lt_top

private theorem integrable_extendSimplex_of_memLp {k : ℕ} {F : (Fin k → ℝ) → ℝ}
    (hF : MemLp (SemiprimeSieve.extendSimplex F) 2 volume) :
    Integrable (SemiprimeSieve.extendSimplex F) volume := by
  have : Fact (volume (SemiprimeSieve.simplexRk k) < ∞) := ⟨volume_simplexRk_lt_top k⟩
  have hint : IntegrableOn F (SemiprimeSieve.simplexRk k) volume :=
    (memLp_extendSimplex_iff.mp hF).integrable one_le_two
  rw [SemiprimeSieve.extendSimplex_def]; exact hint.integrable_indicator (measurableSet_simplexRk k)

private def insertCoordMeasurableEquiv {k : ℕ} (m : Fin k) :
    (({i : Fin k // i ≠ m} → ℝ) × ℝ) ≃ᵐ (Fin k → ℝ) :=
  MeasurableEquiv.prodComm.trans (Homeomorph.piSplitAt m (fun _ : Fin k ↦ ℝ)).toMeasurableEquiv.symm

private theorem insertCoordMeasurableEquiv_apply {k : ℕ} (m : Fin k)
    (p : ({i : Fin k // i ≠ m} → ℝ) × ℝ) :
    insertCoordMeasurableEquiv m p = SemiprimeSieve.insertCoord m p.1 p.2 := by
  ext i; by_cases hi : i = m
  · subst hi; simp [insertCoordMeasurableEquiv, Homeomorph.piSplitAt]; rfl
  · simp [insertCoordMeasurableEquiv, Homeomorph.piSplitAt, hi]; rfl

private theorem measurePreserving_insertCoordEquiv {k : ℕ} (m : Fin k) :
    MeasurePreserving (insertCoordMeasurableEquiv m) (volume.prod volume) volume :=
  ((TauCeti.measurePreserving_piSplitAt (fun _ : Fin k ↦ (volume : Measure ℝ)) m).symm
    (Homeomorph.piSplitAt m (fun _ : Fin k ↦ ℝ)).toMeasurableEquiv).comp
    Measure.measurePreserving_swap

private theorem integral_sub_mul_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u w : α → ℝ} (hu : Integrable (fun x ↦ (u x) ^ 2) μ)
    (hw : Integrable (fun x ↦ (w x) ^ 2) μ) (huw : Integrable (fun x ↦ u x * w x) μ)
    (c : ℝ) :
    ∫ x, (u x - c * w x) ^ 2 ∂μ =
      (∫ x, (u x) ^ 2 ∂μ) - 2 * c * (∫ x, u x * w x ∂μ) + c ^ 2 * (∫ x, (w x) ^ 2 ∂μ) := by
  have heq : (fun x ↦ (u x - c * w x) ^ 2) =
      fun x ↦ (u x) ^ 2 - 2 * c * (u x * w x) + c ^ 2 * (w x) ^ 2 := by ext x; ring
  have h1 : Integrable (fun x ↦ (u x) ^ 2 - 2 * c * (u x * w x)) μ :=
    hu.sub (huw.const_mul (2 * c))
  rw [heq, integral_add h1 (hw.const_mul (c ^ 2)), integral_sub hu (huw.const_mul (2 * c)),
    integral_const_mul, integral_const_mul]

private theorem intervalIntegral_sq_le_of_integrable {φ : ℝ → ℝ}
    (hφ1 : Integrable φ volume) (hφ2 : Integrable (fun v ↦ (φ v) ^ 2) volume)
    {a b : ℝ} (hab : a ≤ b) :
    (∫ v in a..b, φ v) ^ 2 ≤ (b - a) * ∫ v, (φ v) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hsub_pos : 0 < b - a := sub_pos.mpr hlt
  let I : ℝ := ∫ v in Ioc a b, φ v; let μ₀ : ℝ := I / (b - a)
  rw [intervalIntegral.integral_of_le hab]; change I ^ 2 ≤ (b - a) * ∫ v, (φ v) ^ 2
  have hw : Integrable (fun _ : ℝ ↦ (1 : ℝ) ^ 2) (volume.restrict (Ioc a b)) := by simp
  have huw : IntegrableOn (fun v ↦ φ v * 1) (Ioc a b) volume := by
    simpa only [mul_one] using hφ1.integrableOn
  have hnonneg : 0 ≤ ∫ v in Ioc a b, (φ v - μ₀ * 1) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
  rw [integral_sub_mul_sq hφ2.integrableOn hw huw μ₀,
    show ∫ _ in Ioc a b, (1 : ℝ) ^ 2 = b - a by simp [hab]] at hnonneg
  simp only [mul_one] at hnonneg
  have hmul := mul_nonneg hsub_pos.le hnonneg
  have hid : (b - a) * ((∫ v in Ioc a b, (φ v) ^ 2) - 2 * μ₀ * I + μ₀ ^ 2 * (b - a)) =
      (b - a) * (∫ v in Ioc a b, (φ v) ^ 2) - I ^ 2 := by
    dsimp [μ₀]; field_simp [hsub_pos.ne']; ring
  nlinarith [setIntegral_le_integral (s := Ioc a b) hφ2
    (Eventually.of_forall fun _ ↦ sq_nonneg _)]

private theorem integrable_insertCoord_extendSimplex {k : ℕ} (m : Fin k) {F : (Fin k → ℝ) → ℝ}
    (hF : MemLp (SemiprimeSieve.extendSimplex F) 2 volume) :
    Integrable (fun p : ({i : Fin k // i ≠ m} → ℝ) × ℝ ↦
        SemiprimeSieve.extendSimplex F (SemiprimeSieve.insertCoord m p.1 p.2))
      (volume.prod volume) ∧
    Integrable (fun p : ({i : Fin k // i ≠ m} → ℝ) × ℝ ↦
        (SemiprimeSieve.extendSimplex F (SemiprimeSieve.insertCoord m p.1 p.2)) ^ 2)
      (volume.prod volume) := by
  have hmp : MeasurePreserving
      (fun p : ({i : Fin k // i ≠ m} → ℝ) × ℝ ↦ SemiprimeSieve.insertCoord m p.1 p.2)
      (volume.prod volume) volume := by
    convert measurePreserving_insertCoordEquiv m with p
    exact (insertCoordMeasurableEquiv_apply m p).symm
  exact ⟨hmp.integrable_comp_of_integrable (integrable_extendSimplex_of_memLp hF),
    hmp.integrable_comp_of_integrable hF.integrable_sq⟩

private theorem memLp_and_integral_sq_intervalIntegral_le {k : ℕ} (m : Fin k) {a b : ℝ}
    (hab : a ≤ b) {F : (Fin k → ℝ) → ℝ}
    (hF : MemLp (SemiprimeSieve.extendSimplex F) 2 volume) :
    MemLp (fun uHat ↦ ∫ v in a..b,
        SemiprimeSieve.extendSimplex F (SemiprimeSieve.insertCoord m uHat v))
      2 (volume.restrict (SemiprimeSieve.unitCubeHat m)) ∧
    (∫ uHat in SemiprimeSieve.unitCubeHat m,
        (∫ v in a..b,
          SemiprimeSieve.extendSimplex F (SemiprimeSieve.insertCoord m uHat v)) ^ 2) ≤
      (b - a) * SemiprimeSieve.sonoIntegralI k F := by
  obtain ⟨hg1, hg2⟩ := integrable_insertCoord_extendSimplex m hF
  let g : ({i : Fin k // i ≠ m} → ℝ) → ℝ := fun uHat ↦
    ∫ v in a..b, SemiprimeSieve.extendSimplex F (SemiprimeSieve.insertCoord m uHat v)
  have hg_meas : AEStronglyMeasurable g volume := by
    rw [show g = fun uHat ↦ ∫ t, (Ioc a b).indicator
        (fun t ↦ SemiprimeSieve.extendSimplex F (SemiprimeSieve.insertCoord m uHat t)) t from
      funext fun uHat ↦ by
        dsimp only [g]
        rw [intervalIntegral.integral_of_le hab, integral_indicator measurableSet_Ioc]]
    have heq : (fun p : ({i : Fin k // i ≠ m} → ℝ) × ℝ ↦ (Ioc a b).indicator
        (fun t ↦ SemiprimeSieve.extendSimplex F (SemiprimeSieve.insertCoord m p.1 t)) p.2) =
        (Set.univ ×ˢ Ioc a b).indicator
          (fun p ↦ SemiprimeSieve.extendSimplex F (SemiprimeSieve.insertCoord m p.1 p.2)) := by
      ext ⟨_, t⟩; by_cases ht : t ∈ Ioc a b <;> simp [ht]
    exact ((heq ▸ hg1.aestronglyMeasurable.indicator
      (MeasurableSet.univ.prod measurableSet_Ioc))).integral_prod_right'
  have hmaj : Integrable (fun uHat ↦ (b - a) *
      ∫ v, (SemiprimeSieve.extendSimplex F (SemiprimeSieve.insertCoord m uHat v)) ^ 2) volume :=
    hg2.integral_prod_left.const_mul (b - a)
  have hbound : ∀ᵐ uHat ∂volume, (g uHat) ^ 2 ≤ (b - a) *
      ∫ v, (SemiprimeSieve.extendSimplex F (SemiprimeSieve.insertCoord m uHat v)) ^ 2 :=
    (hg1.prod_right_ae.and hg2.prod_right_ae).mono fun _ ⟨h1, h2⟩ ↦
      intervalIntegral_sq_le_of_integrable h1 h2 hab
  have hsq_int : Integrable (fun uHat ↦ (g uHat) ^ 2) volume :=
    hmaj.mono' (hg_meas.pow 2) (hbound.mono fun _ hu ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  refine ⟨(memLp_two_iff_integrable_sq hg_meas.restrict).mpr hsq_int.integrableOn, ?_⟩
  rw [sonoIntegralI_eq_integral_extendSimplex_sq]
  calc ∫ uHat in SemiprimeSieve.unitCubeHat m, (g uHat) ^ 2
      ≤ ∫ uHat in SemiprimeSieve.unitCubeHat m, (b - a) *
          ∫ v, (SemiprimeSieve.extendSimplex F (SemiprimeSieve.insertCoord m uHat v)) ^ 2 :=
        integral_mono_ae hsq_int.integrableOn hmaj.integrableOn (ae_restrict_of_ae hbound)
    _ ≤ ∫ uHat, (b - a) *
          ∫ v, (SemiprimeSieve.extendSimplex F (SemiprimeSieve.insertCoord m uHat v)) ^ 2 :=
        setIntegral_le_integral hmaj (Eventually.of_forall fun _ ↦
          mul_nonneg (sub_nonneg.mpr hab) (integral_nonneg fun _ ↦ sq_nonneg _))
    _ = (b - a) * ∫ u, (SemiprimeSieve.extendSimplex F u) ^ 2 := by
        rw [integral_const_mul, ← integral_prod _ hg2]
        have hcomp := (measurePreserving_insertCoordEquiv m).integral_comp
          (insertCoordMeasurableEquiv m).measurableEmbedding
          (fun u ↦ (SemiprimeSieve.extendSimplex F u) ^ 2)
        simp_rw [← insertCoordMeasurableEquiv_apply m]; rw [hcomp]

/-- Affine change of variables for Sono's transformed fiber integral $B_{m,\xi}(F)$: for
$0 < \theta$ and $\xi < \theta / 2$,
$B_{m,\xi}(F)(u_{\widehat m}) = \frac{\theta}{\theta - 2\xi}
\int_{2\xi/\theta}^1 \widetilde{F}(u_{\widehat m}, v)\,dv$. -/
theorem fiberB_eq_div_intervalIntegral {k : ℕ} (m : Fin k) {θ ξ : ℝ}
    (hθ : 0 < θ) (hξ : ξ < θ / 2) (F : (Fin k → ℝ) → ℝ)
    (uHat : {i : Fin k // i ≠ m} → ℝ) :
    SemiprimeSieve.fiberB m θ ξ F uHat =
      (θ / (θ - 2 * ξ)) *
        ∫ v in (2 * ξ / θ)..1,
          SemiprimeSieve.extendSimplex F (SemiprimeSieve.insertCoord m uHat v) := by
  rw [SemiprimeSieve.fiberB_eq_integral_insertCoord, intervalIntegral.integral_comp_add_mul
    (fun v ↦ SemiprimeSieve.extendSimplex F (SemiprimeSieve.insertCoord m uHat v))
    (div_ne_zero (by linarith) hθ.ne') (2 * ξ / θ),
    show (2 * ξ / θ + (θ - 2 * ξ) / θ * 0) = 2 * ξ / θ by ring,
    show (2 * ξ / θ + (θ - 2 * ξ) / θ * 1) = 1 by field_simp [hθ.ne']; ring,
    inv_div, smul_eq_mul]

/-! ### Tail fiber integral and $L^2$ fiber bounds -/

/-- Tail fiber integral $T_m(F; c)(u_{\widehat m}) = \int_c^1 \widetilde{F}(u_{\widehat m}, v)\,dv$.
-/
noncomputable def tailFiber {k : ℕ} (m : Fin k) (F : (Fin k → ℝ) → ℝ) (c : ℝ)
    (uHat : {i : Fin k // i ≠ m} → ℝ) : ℝ :=
  ∫ v in c..1, SemiprimeSieve.extendSimplex F (SemiprimeSieve.insertCoord m uHat v)

/-- Definitional formula for `tailFiber`. -/
theorem tailFiber_def {k : ℕ} (m : Fin k) (F : (Fin k → ℝ) → ℝ) (c : ℝ)
    (uHat : {i : Fin k // i ≠ m} → ℝ) :
    tailFiber m F c uHat =
      ∫ v in c..1, SemiprimeSieve.extendSimplex F (SemiprimeSieve.insertCoord m uHat v) := by
  rfl

/-- At $c = 0$, the tail fiber integral agrees with `SemiprimeSieve.fiberA`. -/
@[simp]
theorem tailFiber_zero {k : ℕ} (m : Fin k) (F : (Fin k → ℝ) → ℝ)
    (uHat : {i : Fin k // i ≠ m} → ℝ) :
    tailFiber m F 0 uHat = SemiprimeSieve.fiberA m F uHat := by
  rw [tailFiber_def, SemiprimeSieve.fiberA_def]

/-- At $c = 1$, the tail fiber integral vanishes identically. -/
@[simp]
theorem tailFiber_one {k : ℕ} (m : Fin k) (F : (Fin k → ℝ) → ℝ)
    (uHat : {i : Fin k // i ≠ m} → ℝ) :
    tailFiber m F 1 uHat = 0 := by
  rw [tailFiber_def, intervalIntegral.integral_same]

/-- Rescaling identity $(\frac{\theta}{2} - \xi) B_{m,\xi}(F) =
\frac{\theta}{2} T_m(F; 2\xi/\theta)$ for $0 < \theta$ and $\xi < \theta / 2$. -/
theorem mul_fiberB_eq_tailFiber {k : ℕ} (m : Fin k) {θ ξ : ℝ}
    (hθ : 0 < θ) (hξ : ξ < θ / 2) (F : (Fin k → ℝ) → ℝ)
    (uHat : {i : Fin k // i ≠ m} → ℝ) :
    (θ / 2 - ξ) * SemiprimeSieve.fiberB m θ ξ F uHat =
      (θ / 2) * tailFiber m F (2 * ξ / θ) uHat := by
  rw [fiberB_eq_div_intervalIntegral m hθ hξ F uHat, tailFiber_def]
  have hne : θ - 2 * ξ ≠ 0 := by linarith
  have hcoef : (θ / 2 - ξ) * (θ / (θ - 2 * ξ)) = θ / 2 := by field_simp
  rw [← mul_assoc, hcoef]

/-- If `extendSimplex F` belongs to $L^2(\mathbb{R}^k)$ and $c \in [0, 1]$, then `tailFiber m F c`
belongs to $L^2([0,1]^{k-1})$. -/
theorem memLp_tailFiber {k : ℕ} (m : Fin k) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    {F : (Fin k → ℝ) → ℝ} (hF : MemLp (SemiprimeSieve.extendSimplex F) 2 volume) :
    MemLp (tailFiber m F c) 2 (volume.restrict (SemiprimeSieve.unitCubeHat m)) :=
  (memLp_and_integral_sq_intervalIntegral_le m hc.2 hF).1

/-- Tail fiber $L^2$ contraction bound $\|T_m(F; c)\|_2^2 \le (1 - c) I_k(F)$ for $c \in [0, 1]$
and $F \in L^2(\mathcal{R}_k)$. -/
theorem integral_tailFiber_sq_le {k : ℕ} (m : Fin k) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    {F : (Fin k → ℝ) → ℝ} (hF : MemLp (SemiprimeSieve.extendSimplex F) 2 volume) :
    (∫ uHat in SemiprimeSieve.unitCubeHat m, (tailFiber m F c uHat) ^ 2) ≤
      (1 - c) * SemiprimeSieve.sonoIntegralI k F := by
  simpa only [← tailFiber_def] using (memLp_and_integral_sq_intervalIntegral_le m hc.2 hF).2

/-- Tail fiber $L^2$ difference bound $\|T_m(F; c_1) - T_m(F; c_2)\|_2^2 \le |c_1 - c_2| I_k(F)$
for $c_1, c_2 \in [0, 1]$ and $F \in L^2(\mathcal{R}_k)$. -/
theorem integral_tailFiber_sub_sq_le {k : ℕ} (m : Fin k) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Icc (0 : ℝ) 1) (hc₂ : c₂ ∈ Icc (0 : ℝ) 1)
    {F : (Fin k → ℝ) → ℝ} (hF : MemLp (SemiprimeSieve.extendSimplex F) 2 volume) :
    (∫ uHat in SemiprimeSieve.unitCubeHat m,
        (tailFiber m F c₁ uHat - tailFiber m F c₂ uHat) ^ 2) ≤
      |c₁ - c₂| * SemiprimeSieve.sonoIntegralI k F := by
  wlog hle : c₁ ≤ c₂ generalizing c₁ c₂
  · rw [show (fun uHat ↦ (tailFiber m F c₁ uHat - tailFiber m F c₂ uHat) ^ 2) =
        fun uHat ↦ (tailFiber m F c₂ uHat - tailFiber m F c₁ uHat) ^ 2 from
      funext fun _ ↦ by ring, abs_sub_comm]
    exact this hc₂ hc₁ (le_of_not_ge hle)
  obtain ⟨hg1, _⟩ := integrable_insertCoord_extendSimplex m hF
  have hae : ∀ᵐ uHat ∂volume, (tailFiber m F c₁ uHat - tailFiber m F c₂ uHat) ^ 2 =
      (∫ v in c₁..c₂,
        SemiprimeSieve.extendSimplex F (SemiprimeSieve.insertCoord m uHat v)) ^ 2 := by
    filter_upwards [hg1.prod_right_ae] with uHat h1
    rw [tailFiber_def, tailFiber_def, ← intervalIntegral.integral_add_adjacent_intervals
      (h1.intervalIntegrable (a := c₁) (b := c₂)) (h1.intervalIntegrable (a := c₂) (b := 1))]
    ring_nf
  rw [integral_congr_ae (ae_restrict_of_ae hae), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  exact (memLp_and_integral_sq_intervalIntegral_le m hle hF).2

/-- If `extendSimplex F` belongs to $L^2(\mathbb{R}^k)$, then $A_m(F)$ belongs to
$L^2([0,1]^{k-1})$. -/
theorem memLp_fiberA {k : ℕ} (m : Fin k) {F : (Fin k → ℝ) → ℝ}
    (hF : MemLp (SemiprimeSieve.extendSimplex F) 2 volume) :
    MemLp (SemiprimeSieve.fiberA m F) 2 (volume.restrict (SemiprimeSieve.unitCubeHat m)) := by
  rw [show SemiprimeSieve.fiberA m F = tailFiber m F 0 from
    funext fun uHat ↦ (tailFiber_zero m F uHat).symm]
  exact memLp_tailFiber m ⟨le_rfl, zero_le_one⟩ hF

/-- Square-integrability of $A_m(F)$ on $[0,1]^{k-1}$ for $F \in L^2(\mathcal{R}_k)$. -/
theorem integrableOn_fiberA_sq {k : ℕ} (m : Fin k) {F : (Fin k → ℝ) → ℝ}
    (hF : MemLp (SemiprimeSieve.extendSimplex F) 2 volume) :
    IntegrableOn (fun uHat ↦ (SemiprimeSieve.fiberA m F uHat) ^ 2)
      (SemiprimeSieve.unitCubeHat m) volume :=
  (memLp_fiberA m hF).integrable_sq

/-- Fiber contraction bound $J_k^{(m)}(F) \le I_k(F)$ for $F \in L^2(\mathcal{R}_k)$. -/
theorem sonoIntegralJ_le_sonoIntegralI {k : ℕ} (m : Fin k) {F : (Fin k → ℝ) → ℝ}
    (hF : MemLp (SemiprimeSieve.extendSimplex F) 2 volume) :
    SemiprimeSieve.sonoIntegralJ m F ≤ SemiprimeSieve.sonoIntegralI k F := by
  rw [SemiprimeSieve.sonoIntegralJ_def]
  simp_rw [← tailFiber_zero]
  simpa only [sub_zero, one_mul] using integral_tailFiber_sq_le m ⟨le_rfl, zero_le_one⟩ hF

/-- If `extendSimplex F` belongs to $L^2(\mathbb{R}^k)$ and $0 \le \xi < \theta / 2$, then
$B_{m,\xi}(F)$ belongs to $L^2([0,1]^{k-1})$. -/
theorem memLp_fiberB {k : ℕ} (m : Fin k) {θ ξ : ℝ}
    (hθ : 0 < θ) (hξ₀ : 0 ≤ ξ) (hξ₁ : ξ < θ / 2) {F : (Fin k → ℝ) → ℝ}
    (hF : MemLp (SemiprimeSieve.extendSimplex F) 2 volume) :
    MemLp (SemiprimeSieve.fiberB m θ ξ F) 2 (volume.restrict (SemiprimeSieve.unitCubeHat m)) := by
  have hc : 2 * ξ / θ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hθ.le, (div_lt_one hθ).mpr (by linarith) |>.le⟩
  rw [show SemiprimeSieve.fiberB m θ ξ F =
      fun uHat ↦ (θ / (θ - 2 * ξ)) * tailFiber m F (2 * ξ / θ) uHat from
    funext fun uHat ↦ fiberB_eq_div_intervalIntegral m hθ hξ₁ F uHat]
  exact (memLp_tailFiber m hc hF).const_mul (θ / (θ - 2 * ξ))

/-- Transformed fiber operator norm bound $\|B_{m,\xi}(F)\|_2^2 \le \frac{\theta}{\theta - 2\xi}
I_k(F)$ for $0 < \theta$, $0 \le \xi < \theta / 2$, and $F \in L^2(\mathcal{R}_k)$. -/
theorem integral_fiberB_sq_le {k : ℕ} (m : Fin k) {θ ξ : ℝ}
    (hθ : 0 < θ) (hξ₀ : 0 ≤ ξ) (hξ₁ : ξ < θ / 2) {F : (Fin k → ℝ) → ℝ}
    (hF : MemLp (SemiprimeSieve.extendSimplex F) 2 volume) :
    (∫ uHat in SemiprimeSieve.unitCubeHat m, (SemiprimeSieve.fiberB m θ ξ F uHat) ^ 2) ≤
      (θ / (θ - 2 * ξ)) * SemiprimeSieve.sonoIntegralI k F := by
  have hsub_pos : 0 < θ - 2 * ξ := by linarith
  have hc : 2 * ξ / θ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hθ.le, (div_lt_one hθ).mpr (by linarith) |>.le⟩
  simp_rw [fiberB_eq_div_intervalIntegral m hθ hξ₁ F, ← tailFiber_def, mul_pow]
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (integral_tailFiber_sq_le m hc hF) (sq_nonneg _)).trans_eq
    (by field_simp [hθ.ne', hsub_pos.ne'])

private theorem integrable_mul_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ f x * g x) μ := by
  refine (hf.integrable_sq.add hg.integrable_sq).mono'
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x)]

private theorem sq_integral_mul_le_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, (f x) ^ 2 ∂μ) * (∫ x, (g x) ^ 2 ∂μ) := by
  set A : ℝ := ∫ x, (f x) ^ 2 ∂μ
  set B : ℝ := ∫ x, (g x) ^ 2 ∂μ
  set C : ℝ := ∫ x, f x * g x ∂μ
  rcases eq_or_lt_of_le (integral_nonneg fun x ↦ sq_nonneg (f x)) with hA0 | hA_pos
  · have hfae := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hf.integrable_sq).mp hA0.symm
    have hC0 : C = 0 := integral_eq_zero_of_ae (hfae.mono fun _ hx ↦ by simp [sq_eq_zero_iff.mp hx])
    rw [hC0, show A = 0 from hA0.symm]; simp
  have hgf : Integrable (fun x ↦ g x * f x) μ := by
    simpa only [mul_comm] using integrable_mul_of_memLp hf hg
  have hnonneg : 0 ≤ ∫ x, (g x - (C / A) * f x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  rw [integral_sub_mul_sq hg.integrable_sq hf.integrable_sq hgf (C / A),
    show ∫ x, g x * f x ∂μ = C from integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)]
    at hnonneg
  have hA_ne : A ≠ 0 := hA_pos.ne'
  have hmul := mul_nonneg hA_pos.le hnonneg
  have hid : A * (B - 2 * (C / A) * C + (C / A) ^ 2 * A) = A * B - C ^ 2 := by
    field_simp [hA_ne]; ring
  linarith

private theorem continuousOn_integral_mul_tailFiber {k : ℕ} (m : Fin k)
    {F : (Fin k → ℝ) → ℝ} (hF : MemLp (SemiprimeSieve.extendSimplex F) 2 volume)
    {ψ : ℝ → ℝ → ({i : Fin k // i ≠ m} → ℝ) → ℝ}
    (hψ_mem : ∀ c ∈ Icc (0 : ℝ) 1, ∀ c₀ ∈ Icc (0 : ℝ) 1,
      MemLp (ψ c c₀) 2 (volume.restrict (SemiprimeSieve.unitCubeHat m)))
    (hψ_bd : ∀ c ∈ Icc (0 : ℝ) 1, ∀ c₀ ∈ Icc (0 : ℝ) 1,
      (∫ uHat in SemiprimeSieve.unitCubeHat m, (ψ c c₀ uHat) ^ 2) ≤
        4 * SemiprimeSieve.sonoIntegralI k F)
    {Φ : ℝ → ℝ}
    (hΦ_eq : ∀ c ∈ Icc (0 : ℝ) 1, ∀ c₀ ∈ Icc (0 : ℝ) 1,
      Φ c - Φ c₀ = ∫ uHat in SemiprimeSieve.unitCubeHat m,
        ψ c c₀ uHat * (tailFiber m F c uHat - tailFiber m F c₀ uHat)) :
    ContinuousOn Φ (Icc 0 1) := by
  intro c₀ hc₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  let M : ℝ := 2 * SemiprimeSieve.sonoIntegralI k F + 1
  have hI_nn := SemiprimeSieve.sonoIntegralI_nonneg k F
  have hM_pos : 0 < M := by dsimp [M]; linarith
  refine ⟨(ε / M) ^ 2, sq_pos_of_pos (div_pos hε hM_pos), fun c hc hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hcs := sq_integral_mul_le_of_memLp (hψ_mem c hc c₀ hc₀)
    ((memLp_tailFiber m hc hF).sub (memLp_tailFiber m hc₀ hF))
  have hprod := mul_le_mul (hψ_bd c hc c₀ hc₀) (integral_tailFiber_sub_sq_le m hc hc₀ hF)
    (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
  have hlt : (4 * SemiprimeSieve.sonoIntegralI k F) *
      (|c - c₀| * SemiprimeSieve.sonoIntegralI k F) < ε ^ 2 := by
    calc _ = |c - c₀| * (4 * (SemiprimeSieve.sonoIntegralI k F) ^ 2) := by ring
      _ ≤ |c - c₀| * M ^ 2 := mul_le_mul_of_nonneg_left (by dsimp [M]; nlinarith) (abs_nonneg _)
      _ < (ε / M) ^ 2 * M ^ 2 := mul_lt_mul_of_pos_right hdist (sq_pos_of_pos hM_pos)
      _ = ε ^ 2 := by field_simp [hM_pos.ne']
  rw [hΦ_eq c hc c₀ hc₀]
  exact abs_lt_of_sq_lt_sq ((hcs.trans hprod).trans_lt hlt) hε.le

/-- Continuity of the tail fiber $L^2$ norm squared $c \mapsto \|T_m(F; c)\|_2^2$ on $[0, 1]$ for
$F \in L^2(\mathcal{R}_k)$. -/
theorem continuousOn_integral_tailFiber_sq {k : ℕ} (m : Fin k) {F : (Fin k → ℝ) → ℝ}
    (hF : MemLp (SemiprimeSieve.extendSimplex F) 2 volume) :
    ContinuousOn
      (fun c ↦ ∫ uHat in SemiprimeSieve.unitCubeHat m, (tailFiber m F c uHat) ^ 2)
      (Icc 0 1) := by
  have hI_nn := SemiprimeSieve.sonoIntegralI_nonneg k F
  refine continuousOn_integral_mul_tailFiber m hF
    (ψ := fun c c₀ uHat ↦ tailFiber m F c uHat + tailFiber m F c₀ uHat)
    (fun c hc c₀ hc₀ ↦ (memLp_tailFiber m hc hF).add (memLp_tailFiber m hc₀ hF))
    (fun c hc c₀ hc₀ ↦ ?_) (fun c hc c₀ hc₀ ↦ ?_)
  · have hc_mem := memLp_tailFiber m hc hF; have hc₀_mem := memLp_tailFiber m hc₀ hF
    have hmono := integral_mono (hc_mem.add hc₀_mem).integrable_sq
      (show Integrable (fun uHat ↦ 2 * (tailFiber m F c uHat) ^ 2 +
          2 * (tailFiber m F c₀ uHat) ^ 2) _ from
        (hc_mem.integrable_sq.const_mul 2).add (hc₀_mem.integrable_sq.const_mul 2))
      fun uHat ↦ by
        dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (tailFiber m F c uHat - tailFiber m F c₀ uHat)]
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add (hc_mem.integrable_sq.const_mul 2) (hc₀_mem.integrable_sq.const_mul 2),
      integral_const_mul, integral_const_mul] at hmono
    linarith [(integral_tailFiber_sq_le m hc hF).trans
        (mul_le_of_le_one_left hI_nn (by linarith [hc.1])),
      (integral_tailFiber_sq_le m hc₀ hF).trans
        (mul_le_of_le_one_left hI_nn (by linarith [hc₀.1]))]
  · rw [← integral_sub (memLp_tailFiber m hc hF).integrable_sq
      (memLp_tailFiber m hc₀ hF).integrable_sq]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

/-- Continuity of the mixed inner product $c \mapsto \langle A_m(F), T_m(F; c) \rangle$ on
$[0, 1]$ for $F \in L^2(\mathcal{R}_k)$. -/
theorem continuousOn_integral_fiberA_mul_tailFiber {k : ℕ} (m : Fin k) {F : (Fin k → ℝ) → ℝ}
    (hF : MemLp (SemiprimeSieve.extendSimplex F) 2 volume) :
    ContinuousOn
      (fun c ↦ ∫ uHat in SemiprimeSieve.unitCubeHat m,
        SemiprimeSieve.fiberA m F uHat * tailFiber m F c uHat)
      (Icc 0 1) := by
  have hA := memLp_fiberA m hF
  refine continuousOn_integral_mul_tailFiber m hF
    (ψ := fun _ _ ↦ SemiprimeSieve.fiberA m F) (fun _ _ _ _ ↦ hA) (fun _ _ _ _ ↦ ?_)
    (fun c hc c₀ hc₀ ↦ ?_)
  · have hJ := sonoIntegralJ_le_sonoIntegralI m hF
    rw [SemiprimeSieve.sonoIntegralJ_def] at hJ
    linarith [SemiprimeSieve.sonoIntegralI_nonneg k F]
  · rw [← integral_sub (integrable_mul_of_memLp hA (memLp_tailFiber m hc hF))
      (integrable_mul_of_memLp hA (memLp_tailFiber m hc₀ hF))]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

private theorem extendSimplex_sub {k : ℕ} (F₁ F₂ : (Fin k → ℝ) → ℝ) (u : Fin k → ℝ) :
    SemiprimeSieve.extendSimplex (F₁ - F₂) u =
      SemiprimeSieve.extendSimplex F₁ u - SemiprimeSieve.extendSimplex F₂ u := by
  by_cases hu : u ∈ SemiprimeSieve.simplexRk k <;> simp [SemiprimeSieve.extendSimplex_def, hu]

/-- Almost-everywhere linearity of `tailFiber` under subtraction for $F_1, F_2 \in
L^2(\mathcal{R}_k)$. -/
theorem tailFiber_sub_ae {k : ℕ} (m : Fin k) (c : ℝ) {F₁ F₂ : (Fin k → ℝ) → ℝ}
    (hF₁ : MemLp (SemiprimeSieve.extendSimplex F₁) 2 volume)
    (hF₂ : MemLp (SemiprimeSieve.extendSimplex F₂) 2 volume) :
    ∀ᵐ uHat ∂volume,
      tailFiber m (F₁ - F₂) c uHat = tailFiber m F₁ c uHat - tailFiber m F₂ c uHat := by
  refine ((integrable_insertCoord_extendSimplex m hF₁).1.prod_right_ae.and
    (integrable_insertCoord_extendSimplex m hF₂).1.prod_right_ae).mono fun uHat ⟨h1, h2⟩ ↦ ?_
  rw [tailFiber_def, tailFiber_def, tailFiber_def,
    intervalIntegral.integral_congr (fun v _ ↦ extendSimplex_sub F₁ F₂ _),
    intervalIntegral.integral_sub
      (h1.intervalIntegrable (a := c) (b := 1)) (h2.intervalIntegrable (a := c) (b := 1))]

/-- Almost-everywhere linearity of `SemiprimeSieve.fiberA` under subtraction for $F_1, F_2 \in
L^2(\mathcal{R}_k)$. -/
theorem fiberA_sub_ae {k : ℕ} (m : Fin k) {F₁ F₂ : (Fin k → ℝ) → ℝ}
    (hF₁ : MemLp (SemiprimeSieve.extendSimplex F₁) 2 volume)
    (hF₂ : MemLp (SemiprimeSieve.extendSimplex F₂) 2 volume) :
    ∀ᵐ uHat ∂volume,
      SemiprimeSieve.fiberA m (F₁ - F₂) uHat =
        SemiprimeSieve.fiberA m F₁ uHat - SemiprimeSieve.fiberA m F₂ uHat :=
  (tailFiber_sub_ae m 0 hF₁ hF₂).mono fun _ hu ↦ by simpa only [tailFiber_zero] using hu

/-- Almost-everywhere linearity of `SemiprimeSieve.fiberB` under subtraction for $F_1, F_2 \in
L^2(\mathcal{R}_k)$. -/
theorem fiberB_sub_ae {k : ℕ} (m : Fin k) (θ ξ : ℝ) {F₁ F₂ : (Fin k → ℝ) → ℝ}
    (hF₁ : MemLp (SemiprimeSieve.extendSimplex F₁) 2 volume)
    (hF₂ : MemLp (SemiprimeSieve.extendSimplex F₂) 2 volume) :
    ∀ᵐ uHat ∂volume,
      SemiprimeSieve.fiberB m θ ξ (F₁ - F₂) uHat =
        SemiprimeSieve.fiberB m θ ξ F₁ uHat - SemiprimeSieve.fiberB m θ ξ F₂ uHat := by
  by_cases ha : (θ - 2 * ξ) / θ = 0
  · exact Eventually.of_forall fun uHat ↦ by
      simp only [SemiprimeSieve.fiberB_eq_integral_insertCoord, ha, zero_mul, add_zero,
        intervalIntegral.integral_const, sub_zero, one_smul, extendSimplex_sub]
  · obtain ⟨hg1, _⟩ := integrable_insertCoord_extendSimplex m hF₁
    obtain ⟨hg2, _⟩ := integrable_insertCoord_extendSimplex m hF₂
    let a : ℝ := (θ - 2 * ξ) / θ; let d : ℝ := 2 * ξ / θ
    filter_upwards [hg1.prod_right_ae, hg2.prod_right_ae] with uHat h1 h2
    have hrew : ∀ G : (Fin k → ℝ) → ℝ, SemiprimeSieve.fiberB m θ ξ G uHat =
        a⁻¹ * ∫ v in d..(d + a),
          SemiprimeSieve.extendSimplex G (SemiprimeSieve.insertCoord m uHat v) := fun G ↦ by
      rw [SemiprimeSieve.fiberB_eq_integral_insertCoord, intervalIntegral.integral_comp_add_mul
        (fun v ↦ SemiprimeSieve.extendSimplex G (SemiprimeSieve.insertCoord m uHat v)) ha d]
      simp [a, d, smul_eq_mul]
    rw [hrew (F₁ - F₂), hrew F₁, hrew F₂,
      intervalIntegral.integral_congr (fun v _ ↦ extendSimplex_sub F₁ F₂ _),
      intervalIntegral.integral_sub (h1.intervalIntegrable (a := d) (b := d + a))
        (h2.intervalIntegrable (a := d) (b := d + a)), mul_sub]

/-! ### Exact square completion (Lemma 3.2) and nonnegativity -/

private theorem div_mul_div_eq (a b c d : ℝ) : (a / b) * c / d = (1 / (d * b)) * (a * c) := by
  simp only [div_eq_mul_inv, mul_inv]; ring

private theorem one_div_mul_mul (a b c : ℝ) : (1 / a) * (b * c) = (b / a) * c := by
  simp only [div_eq_mul_inv]; ring

/-- Expression of $L_{k,0}^{(m)}(F)$ on $\eta..(\theta / 2)$ in terms of `tailFiber` for
$0 < \theta$ and $\eta \le \theta / 2$. -/
theorem sonoIntegralL_eq_tailFiber {k : ℕ} (m : Fin k) {θ η : ℝ}
    (hθ : 0 < θ) (hηθ : η ≤ θ / 2) (F : (Fin k → ℝ) → ℝ) :
    SemiprimeSieve.sonoIntegralL m θ η F =
      ∫ ξ in η..(θ / 2),
        ((θ / 2) / (ξ * (1 - ξ))) *
          ∫ uHat in SemiprimeSieve.unitCubeHat m,
            SemiprimeSieve.fiberA m F uHat * tailFiber m F (2 * ξ / θ) uHat := by
  rw [SemiprimeSieve.sonoIntegralL_def]
  refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
  rw [uIcc_of_le hηθ] at hξ
  rcases eq_or_lt_of_le hξ.2 with rfl | hξ_lt
  · simp [show 2 * (θ / 2) / θ = 1 by field_simp [hθ.ne']]
  · have hmul : (θ / 2 - ξ) * ∫ uHat in SemiprimeSieve.unitCubeHat m,
          SemiprimeSieve.fiberA m F uHat * SemiprimeSieve.fiberB m θ ξ F uHat =
        (θ / 2) * ∫ uHat in SemiprimeSieve.unitCubeHat m,
          SemiprimeSieve.fiberA m F uHat * tailFiber m F (2 * ξ / θ) uHat := by
      rw [← integral_const_mul, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun uHat ↦ by
        dsimp only; rw [← mul_left_comm, mul_fiberB_eq_tailFiber m hθ hξ_lt F uHat]; ring)
    rw [div_mul_div_eq, hmul, one_div_mul_mul]

/-- Expression of $M_{k,0}^{(m)}(F)$ on $\eta..(\theta / 2)$ in terms of `tailFiber` for
$0 < \theta$ and $\eta \le \theta / 2$. -/
theorem sonoIntegralM_eq_tailFiber {k : ℕ} (m : Fin k) {θ η : ℝ}
    (hθ : 0 < θ) (hηθ : η ≤ θ / 2) (F : (Fin k → ℝ) → ℝ) :
    SemiprimeSieve.sonoIntegralM m θ η F =
      ∫ ξ in η..(θ / 2),
        ((θ / 2) ^ 2 / (ξ * (1 - ξ))) *
          ∫ uHat in SemiprimeSieve.unitCubeHat m, (tailFiber m F (2 * ξ / θ) uHat) ^ 2 := by
  rw [SemiprimeSieve.sonoIntegralM_def]
  refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
  rw [uIcc_of_le hηθ] at hξ
  rcases eq_or_lt_of_le hξ.2 with rfl | hξ_lt
  · simp [show 2 * (θ / 2) / θ = 1 by field_simp [hθ.ne']]
  · have hmul : (θ / 2 - ξ) ^ 2 * ∫ uHat in SemiprimeSieve.unitCubeHat m,
          (SemiprimeSieve.fiberB m θ ξ F uHat) ^ 2 =
        (θ / 2) ^ 2 * ∫ uHat in SemiprimeSieve.unitCubeHat m,
          (tailFiber m F (2 * ξ / θ) uHat) ^ 2 := by
      rw [← integral_const_mul, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun uHat ↦ by
        dsimp only; rw [← mul_pow, mul_fiberB_eq_tailFiber m hθ hξ_lt F uHat, mul_pow])
    rw [div_mul_div_eq, hmul, one_div_mul_mul]

/-- Exact elementary integral $\int_\eta^{\theta/2} \frac{d\xi}{\xi(1 - \xi)} =
\log\frac{1 - \eta}{\eta} - \log\frac{2 - \theta}{\theta}$ for $0 < \eta \le \theta / 2 < 1$. -/
theorem intervalIntegral_one_div_mul_one_sub {η θ : ℝ}
    (hη : 0 < η) (hηθ : η ≤ θ / 2) (hθ : θ < 2) :
    ∫ ξ in η..(θ / 2), (1 / (ξ * (1 - ξ))) =
      Real.log ((1 - η) / η) - Real.log ((2 - θ) / θ) := by
  have hθ₀ : 0 < θ := by linarith
  have hcont : ContinuousOn (fun ξ : ℝ ↦ 1 / (ξ * (1 - ξ))) (uIcc η (θ / 2)) := by
    rw [uIcc_of_le hηθ]
    exact continuousOn_const.div (by fun_prop) fun ξ hξ ↦
      mul_ne_zero (hη.trans_le hξ.1).ne' (by linarith [hξ.2] : 1 - ξ ≠ 0)
  have hderiv : ∀ ξ ∈ uIcc η (θ / 2),
      HasDerivAt (fun x : ℝ ↦ Real.log x - Real.log (1 - x)) (1 / (ξ * (1 - ξ))) ξ := by
    intro ξ hξ; rw [uIcc_of_le hηθ] at hξ
    have hξ₀ : 0 < ξ := hη.trans_le hξ.1; have h1ξ : 0 < 1 - ξ := by linarith [hξ.2]
    rw [show 1 / (ξ * (1 - ξ)) = ξ⁻¹ - (-1) / (1 - ξ) by field_simp [hξ₀.ne', h1ξ.ne']; ring]
    exact (Real.hasDerivAt_log hξ₀.ne').sub (((hasDerivAt_id ξ).const_sub 1).log h1ξ.ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    Real.log_div (by linarith : 1 - η ≠ 0) hη.ne',
    show Real.log ((2 - θ) / θ) = Real.log (1 - θ / 2) - Real.log (θ / 2) by
      rw [show (2 - θ) / θ = (1 - θ / 2) / (θ / 2) by field_simp [hθ₀.ne'],
        Real.log_div (by linarith : 1 - θ / 2 ≠ 0) (by positivity)]]
  ring

/-- Singularity-free `tailFiber` form of Lemma 3.2 (`lem:square`, `eq:square`): exact square
completion for $\mathcal{E}_{k,\eta}(F)$ on $L^2(\mathcal{R}_k)$. -/
theorem sonoFunctionalE_eq_square_completion_tailFiber {k : ℕ} {θ η : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 2) (hη₀ : 0 < η) (hηθ : η < θ / 2)
    {F : (Fin k → ℝ) → ℝ} (hF : MemLp (SemiprimeSieve.extendSimplex F) 2 volume) :
    SemiprimeSieve.sonoFunctionalE k θ η F =
      (∑ m : Fin k, ∫ ξ in η..(θ / 2),
        ((θ / 2) ^ 2 / (ξ * (1 - ξ))) *
          ∫ uHat in SemiprimeSieve.unitCubeHat m,
            (tailFiber m F (2 * ξ / θ) uHat - SemiprimeSieve.fiberA m F uHat) ^ 2) +
        (θ ^ 2 / 4) * Real.log ((2 - θ) / θ) * ∑ m : Fin k, SemiprimeSieve.sonoIntegralJ m F := by
  have hc_sub : ∀ ξ ∈ uIcc η (θ / 2), 2 * ξ / θ ∈ Icc (0 : ℝ) 1 := fun ξ hξ ↦ by
    rw [uIcc_of_le hηθ.le] at hξ
    exact ⟨div_nonneg (by linarith [hξ.1]) hθ₀.le, (div_le_one hθ₀).mpr (by linarith [hξ.2])⟩
  have hden_ne : ∀ ξ ∈ uIcc η (θ / 2), ξ * (1 - ξ) ≠ 0 := fun ξ hξ ↦ by
    rw [uIcc_of_le hηθ.le] at hξ
    exact mul_ne_zero (hη₀.trans_le hξ.1).ne' (by linarith [hξ.2] : 1 - ξ ≠ 0)
  have hc_cont : ContinuousOn (fun ξ : ℝ ↦ 2 * ξ / θ) (uIcc η (θ / 2)) := by fun_prop
  have hsum_term : ∀ m : Fin k,
      ∫ ξ in η..(θ / 2), ((θ / 2) ^ 2 / (ξ * (1 - ξ))) *
          ∫ uHat in SemiprimeSieve.unitCubeHat m,
            (tailFiber m F (2 * ξ / θ) uHat - SemiprimeSieve.fiberA m F uHat) ^ 2 =
        SemiprimeSieve.sonoIntegralM m θ η F - θ * SemiprimeSieve.sonoIntegralL m θ η F +
          (θ ^ 2 / 4) * (Real.log ((1 - η) / η) - Real.log ((2 - θ) / θ)) *
            SemiprimeSieve.sonoIntegralJ m F := fun m ↦ by
    let gM : ℝ → ℝ := fun ξ ↦ ((θ / 2) ^ 2 / (ξ * (1 - ξ))) *
      ∫ uHat in SemiprimeSieve.unitCubeHat m, (tailFiber m F (2 * ξ / θ) uHat) ^ 2
    let gL : ℝ → ℝ := fun ξ ↦ ((θ / 2) / (ξ * (1 - ξ))) *
      ∫ uHat in SemiprimeSieve.unitCubeHat m,
        SemiprimeSieve.fiberA m F uHat * tailFiber m F (2 * ξ / θ) uHat
    let gJ : ℝ → ℝ := fun ξ ↦ ((θ / 2) ^ 2 / (ξ * (1 - ξ))) * SemiprimeSieve.sonoIntegralJ m F
    have hinv : ContinuousOn (fun ξ : ℝ ↦ (θ / 2) ^ 2 / (ξ * (1 - ξ))) (uIcc η (θ / 2)) :=
      continuousOn_const.div (by fun_prop) hden_ne
    have hgM : IntervalIntegrable gM volume η (θ / 2) :=
      (hinv.mul ((continuousOn_integral_tailFiber_sq m hF).comp hc_cont hc_sub)).intervalIntegrable
    have hgL : IntervalIntegrable (fun ξ ↦ θ * gL ξ) volume η (θ / 2) :=
      (continuousOn_const.mul ((continuousOn_const.div (by fun_prop) hden_ne).mul
        ((continuousOn_integral_fiberA_mul_tailFiber m hF).comp
          hc_cont hc_sub))).intervalIntegrable
    have hgJ : IntervalIntegrable gJ volume η (θ / 2) :=
      (hinv.mul continuousOn_const).intervalIntegrable
    have hcongr : ∫ ξ in η..(θ / 2), ((θ / 2) ^ 2 / (ξ * (1 - ξ))) *
          ∫ uHat in SemiprimeSieve.unitCubeHat m,
            (tailFiber m F (2 * ξ / θ) uHat - SemiprimeSieve.fiberA m F uHat) ^ 2 =
        ∫ ξ in η..(θ / 2), (gM ξ - θ * gL ξ + gJ ξ) := by
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      have hT := memLp_tailFiber m (hc_sub ξ hξ) hF; have hA := memLp_fiberA m hF
      have hexp := integral_sub_mul_sq hT.integrable_sq hA.integrable_sq
        (integrable_mul_of_memLp hT hA) 1
      simp only [one_mul, one_pow] at hexp
      rw [hexp, show ∫ uHat in SemiprimeSieve.unitCubeHat m,
          tailFiber m F (2 * ξ / θ) uHat * SemiprimeSieve.fiberA m F uHat =
          ∫ uHat in SemiprimeSieve.unitCubeHat m,
          SemiprimeSieve.fiberA m F uHat * tailFiber m F (2 * ξ / θ) uHat from
        integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _),
        ← SemiprimeSieve.sonoIntegralJ_def]
      have hfac := hden_ne ξ hξ; dsimp [gM, gL, gJ]; field_simp [hθ₀.ne', hfac]
    rw [hcongr, intervalIntegral.integral_add (hgM.sub hgL) hgJ,
      intervalIntegral.integral_sub hgM hgL, intervalIntegral.integral_const_mul,
      ← sonoIntegralM_eq_tailFiber m hθ₀ hηθ.le F, ← sonoIntegralL_eq_tailFiber m hθ₀ hηθ.le F,
      show gJ = fun ξ ↦ (1 / (ξ * (1 - ξ))) * ((θ / 2) ^ 2 * SemiprimeSieve.sonoIntegralJ m F)
        from funext fun ξ ↦ by dsimp [gJ]; ring,
      intervalIntegral.integral_mul_const, intervalIntegral_one_div_mul_one_sub hη₀ hηθ.le hθ₁]
    ring
  rw [Finset.sum_congr rfl fun m _ ↦ hsum_term m, SemiprimeSieve.sonoFunctionalE_def]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

/-- **Lemma 3.2** (`lem:square`, `eq:square`): exact square completion for Sono's
$E_2$-positivity functional $\mathcal{E}_{k,\eta}(F)$ on $L^2(\mathcal{R}_k)$. -/
theorem sonoFunctionalE_eq_square_completion {k : ℕ} {θ η : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 2) (hη₀ : 0 < η) (hηθ : η < θ / 2)
    {F : (Fin k → ℝ) → ℝ} (hF : MemLp (SemiprimeSieve.extendSimplex F) 2 volume) :
    SemiprimeSieve.sonoFunctionalE k θ η F =
      (∑ m : Fin k, ∫ ξ in η..(θ / 2),
        ((θ / 2 - ξ) ^ 2 / (ξ * (1 - ξ))) *
          ∫ uHat in SemiprimeSieve.unitCubeHat m,
            (SemiprimeSieve.fiberB m θ ξ F uHat -
              (θ / (θ - 2 * ξ)) * SemiprimeSieve.fiberA m F uHat) ^ 2) +
        (θ ^ 2 / 4) * Real.log ((2 - θ) / θ) * ∑ m : Fin k, SemiprimeSieve.sonoIntegralJ m F := by
  rw [sonoFunctionalE_eq_square_completion_tailFiber hθ₀ hθ₁ hη₀ hηθ hF]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ intervalIntegral.integral_congr_ae ?_
  filter_upwards [show ∀ᵐ ξ : ℝ ∂volume, ξ ≠ θ / 2 by rw [ae_iff]; simp] with ξ hξ_ne hξ_mem
  rw [uIoc_of_le hηθ.le] at hξ_mem
  have hξ_lt : ξ < θ / 2 := lt_of_le_of_ne hξ_mem.2 hξ_ne
  have hsub_ne : θ - 2 * ξ ≠ 0 := by linarith
  have hmul : (θ / 2 - ξ) ^ 2 * ∫ uHat in SemiprimeSieve.unitCubeHat m,
        (SemiprimeSieve.fiberB m θ ξ F uHat -
          (θ / (θ - 2 * ξ)) * SemiprimeSieve.fiberA m F uHat) ^ 2 =
      (θ / 2) ^ 2 * ∫ uHat in SemiprimeSieve.unitCubeHat m,
        (tailFiber m F (2 * ξ / θ) uHat - SemiprimeSieve.fiberA m F uHat) ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun uHat ↦ by
      dsimp only
      rw [← mul_pow, show (θ / 2 - ξ) * (SemiprimeSieve.fiberB m θ ξ F uHat -
            (θ / (θ - 2 * ξ)) * SemiprimeSieve.fiberA m F uHat) =
          (θ / 2) * (tailFiber m F (2 * ξ / θ) uHat - SemiprimeSieve.fiberA m F uHat) by
        rw [mul_sub, mul_fiberB_eq_tailFiber m hθ₀ hξ_lt F uHat, ← mul_assoc,
          show (θ / 2 - ξ) * (θ / (θ - 2 * ξ)) = θ / 2 by field_simp, mul_sub], mul_pow])
  rw [← one_div_mul_mul, ← hmul, one_div_mul_mul]

/-- Nonnegativity of Sono's $E_2$-positivity functional $\mathcal{E}_{k,\eta}(F) \ge 0$ for
$0 < \theta \le 1$, $0 < \eta < \theta / 2$, and $F \in L^2(\mathcal{R}_k)$. -/
theorem sonoFunctionalE_nonneg {k : ℕ} {θ η : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) (hη₀ : 0 < η) (hηθ : η < θ / 2)
    {F : (Fin k → ℝ) → ℝ} (hF : MemLp (SemiprimeSieve.extendSimplex F) 2 volume) :
    0 ≤ SemiprimeSieve.sonoFunctionalE k θ η F := by
  rw [sonoFunctionalE_eq_square_completion_tailFiber hθ₀ (by linarith) hη₀ hηθ hF]
  refine add_nonneg (Finset.sum_nonneg fun m _ ↦
    intervalIntegral.integral_nonneg hηθ.le fun ξ hξ ↦ mul_nonneg
      (div_nonneg (sq_nonneg _) (mul_nonneg (hη₀.trans_le hξ.1).le (by linarith [hξ.2])))
      (integral_nonneg fun _ ↦ sq_nonneg _))
    (mul_nonneg (mul_nonneg (by positivity)
      (Real.log_nonneg ((one_le_div hθ₀).mpr (by linarith))))
      (Finset.sum_nonneg fun m _ ↦ SemiprimeSieve.sonoIntegralJ_nonneg m F))

/-! ### Continuity of $\mathcal{E}_{k,\eta,\theta'}(F)$ in $\theta'$ -/

private theorem continuousAt_weighted_half {η θ : ℝ}
    (hη₀ : 0 < η) (hηθ : η < θ / 2) (hθ₁ : θ < 2)
    (p : ℕ) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    ContinuousAt
      (fun θ' ↦ ∫ ξ in η..(θ' / 2), ((θ' / 2) ^ p / (ξ * (1 - ξ))) * g (2 * ξ / θ')) θ := by
  let θ₁ : ℝ := (2 * η + θ) / 2
  let θ₂ : ℝ := (θ + 2) / 2
  have hθ₁_θ : θ₁ < θ := by dsimp [θ₁]; linarith
  have hθ_θ₂ : θ < θ₂ := by dsimp [θ₂]; linarith
  let S : Set (ℝ × ℝ) := (Icc θ₁ θ₂) ×ˢ (Icc (0 : ℝ) 1)
  let K : ℝ × ℝ → ℝ := fun q ↦
    ((q.1 / 2) ^ p / ((η + (q.1 / 2 - η) * q.2) * (1 - (η + (q.1 / 2 - η) * q.2)))) *
      g (2 * (η + (q.1 / 2 - η) * q.2) / q.1)
  have hξ_mem : ∀ q ∈ S, η ≤ η + (q.1 / 2 - η) * q.2 ∧ η + (q.1 / 2 - η) * q.2 ≤ q.1 / 2 := by
    rintro ⟨q₁, q₂⟩ ⟨⟨hq₁, _⟩, hq₂₀, hq₂₁⟩
    have hd : 0 ≤ q₁ / 2 - η := by dsimp only [θ₁] at hq₁; linarith
    exact ⟨by nlinarith, by nlinarith⟩
  have hden_ne : ∀ q ∈ S,
      (η + (q.1 / 2 - η) * q.2) * (1 - (η + (q.1 / 2 - η) * q.2)) ≠ 0 := fun q hq ↦ by
    have h1 := hξ_mem q hq; have hq₂ : q.1 ≤ θ₂ := hq.1.2; dsimp only [θ₂] at hq₂
    exact mul_ne_zero (by linarith [h1.1]) (by linarith [h1.2])
  have hc_sub : ∀ q ∈ S, 2 * (η + (q.1 / 2 - η) * q.2) / q.1 ∈ Icc (0 : ℝ) 1 := fun q hq ↦ by
    have h1 := hξ_mem q hq; have hq₁ : θ₁ ≤ q.1 := hq.1.1; dsimp only [θ₁] at hq₁
    have hqpos : 0 < q.1 := by linarith
    exact ⟨div_nonneg (by linarith [h1.1]) hqpos.le, (div_le_one hqpos).mpr (by linarith [h1.2])⟩
  have hc_cont : ContinuousOn (fun q : ℝ × ℝ ↦ 2 * (η + (q.1 / 2 - η) * q.2) / q.1) S :=
    (by fun_prop : ContinuousOn (fun q : ℝ × ℝ ↦ 2 * (η + (q.1 / 2 - η) * q.2)) S).div
      continuous_fst.continuousOn fun q hq ↦ by
        have hq₁ : θ₁ ≤ q.1 := hq.1.1; dsimp only [θ₁] at hq₁; linarith
  have hK_cont : ContinuousOn K S :=
    (((continuousOn_fst.div_const 2).pow p).div (by fun_prop) hden_ne).mul (hg.comp hc_cont hc_sub)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK_cont
  let hnb : ∀ᶠ θ' in 𝓝 θ, θ' ∈ Ioo θ₁ θ₂ := Ioo_mem_nhds hθ₁_θ hθ_θ₂
  have hI_cont : ContinuousAt (fun θ' ↦ ∫ t in (0 : ℝ)..1, K (θ', t)) θ := by
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ C)
      (hnb.mono fun θ' hθ' ↦ ?_) (hnb.mono fun θ' hθ' ↦ Eventually.of_forall fun t ht ↦ ?_)
      intervalIntegrable_const (Eventually.of_forall fun t ht ↦ ?_)
    · rw [uIoc_of_le zero_le_one]
      exact ((hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht ↦ ⟨Ioo_subset_Icc_self hθ', ht⟩).mono
        Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · rw [uIoc_of_le zero_le_one] at ht
      exact hC (θ', t) ⟨Ioo_subset_Icc_self hθ', Ioc_subset_Icc_self ht⟩
    · rw [uIoc_of_le zero_le_one] at ht
      exact (hK_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun θ' hθ' ↦ ⟨hθ', Ioc_subset_Icc_self ht⟩).continuousAt (Icc_mem_nhds hθ₁_θ hθ_θ₂)
  refine (ContinuousAt.fun_mul (by fun_prop : ContinuousAt (fun θ' : ℝ ↦ θ' / 2 - η) θ)
    hI_cont).congr (hnb.mono fun θ' _ ↦ ?_)
  simpa only [smul_eq_mul, mul_zero, add_zero, mul_one, add_sub_cancel] using
    (intervalIntegral.smul_integral_comp_add_mul
      (fun ξ ↦ ((θ' / 2) ^ p / (ξ * (1 - ξ))) * g (2 * ξ / θ'))
      (θ' / 2 - η) η (a := 0) (b := 1))

/-- Continuity of $\theta' \mapsto \mathcal{E}_{k,\eta,\theta'}(F)$ at any $\theta$ with
$0 < 2\eta < \theta < 2$ for $F \in L^2(\mathcal{R}_k)$. -/
theorem continuousAt_sonoFunctionalE_theta {k : ℕ} {θ η : ℝ}
    (hη₀ : 0 < η) (hηθ : η < θ / 2) (hθ₁ : θ < 2)
    {F : (Fin k → ℝ) → ℝ} (hF : MemLp (SemiprimeSieve.extendSimplex F) 2 volume) :
    ContinuousAt (fun θ' ↦ SemiprimeSieve.sonoFunctionalE k θ' η F) θ := by
  let θ₁ : ℝ := (2 * η + θ) / 2; let θ₂ : ℝ := (θ + 2) / 2
  have hnb : ∀ᶠ θ' in 𝓝 θ, θ' ∈ Ioo θ₁ θ₂ :=
    Ioo_mem_nhds (by dsimp [θ₁]; linarith) (by dsimp [θ₂]; linarith)
  have hL_sum : ContinuousAt
      (fun θ' ↦ ∑ m : Fin k, SemiprimeSieve.sonoIntegralL m θ' η F) θ :=
    tendsto_finsetSum Finset.univ fun m _ ↦
      (continuousAt_weighted_half hη₀ hηθ hθ₁ 1
        (continuousOn_integral_fiberA_mul_tailFiber m hF)).congr (hnb.mono fun θ' hθ' ↦ by
        simpa only [pow_one] using (sonoIntegralL_eq_tailFiber m
          (by dsimp [θ₁] at hθ'; linarith [hθ'.1])
          (by dsimp [θ₁] at hθ'; linarith [hθ'.1]) F).symm)
  have hM_sum : ContinuousAt
      (fun θ' ↦ ∑ m : Fin k, SemiprimeSieve.sonoIntegralM m θ' η F) θ :=
    tendsto_finsetSum Finset.univ fun m _ ↦
      (continuousAt_weighted_half hη₀ hηθ hθ₁ 2
        (continuousOn_integral_tailFiber_sq m hF)).congr (hnb.mono fun θ' hθ' ↦
        (sonoIntegralM_eq_tailFiber m
          (by dsimp [θ₁] at hθ'; linarith [hθ'.1])
          (by dsimp [θ₁] at hθ'; linarith [hθ'.1]) F).symm)
  rw [show (fun θ' ↦ SemiprimeSieve.sonoFunctionalE k θ' η F) =
      fun θ' ↦ -θ' * (∑ m : Fin k, SemiprimeSieve.sonoIntegralL m θ' η F) +
        (θ' ^ 2 / 4) * Real.log ((1 - η) / η) * (∑ m : Fin k, SemiprimeSieve.sonoIntegralJ m F) +
        ∑ m : Fin k, SemiprimeSieve.sonoIntegralM m θ' η F from
    funext fun θ' ↦ SemiprimeSieve.sonoFunctionalE_def k θ' η F]
  exact ((continuousAt_id.neg.mul hL_sum).add
    ((((continuousAt_id.pow 2).div_const 4).mul continuousAt_const).mul continuousAt_const)).add
    hM_sum

end Papers.arxiv_2609_35548
