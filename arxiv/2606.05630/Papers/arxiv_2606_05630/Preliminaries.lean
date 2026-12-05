module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianing He, Qiao-Li Dong, "Convergence rate
   of the Halpern iterations with possibly distinct anchor and initial guess", arXiv:2606.05630,
   https://arxiv.org/abs/2606.05630. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_05630/README.md.
-/

public import PaperLib.Analysis.FixedPoint.BaillonBruckReich
public import PaperLib.Optimization.QuasiFejer.QuasiFejer
public import Mathlib.Data.EReal.Basic

import PaperLib.Analysis.FormalizedPaper.XuRecurrence
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# General Halpern Iteration and Hilbert-Space Preliminaries

This module formalizes under standard Lean axioms the general Halpern iteration scheme with
possibly distinct anchor and initial guess (Section 1, Equation `(1)`) together with all
Hilbert-space and real-sequence preliminary lemmas from Section 2 of Jianing He and Qiao-Li Dong,
*"Convergence rate of the Halpern iterations with possibly distinct anchor and initial guess"*
(`arXiv:2606.05630`).

The classical Hilbert metric projection $P_C$ onto a nonempty closed convex subset $C$ is modeled
by `convexProjection C` from `PaperLib.Analysis.FixedPoint.BaillonBruckReich`, and the weak
sequential cluster point set $\omega_w(x^k)$ of Section 2(iii) is modeled by
`Optimization.weakSeqClusterSet` from `PaperLib.Optimization.QuasiFejer.QuasiFejer`.

## Main declarations

- **General Halpern iteration**: `generalHalpernIter`, `generalHalpernIter_def`,
  `generalHalpernIter_zero`, `generalHalpernIter_succ`, `generalHalpernIter_apply_of_pos`,
  `norm_generalHalpernIter_sub_fixedPoint_le`.
- **Metric projection variational inequality**: `eq_convexProjection_iff_inner_le_zero`.
- **Demiclosedness principle for nonexpansive mappings**: `demiclosedness_nonexpansiveOn`,
  `demiclosedness_subtype`, `demiclosedness_nonexpansive`,
  `weakSeqClusterSet_subset_fixedPointsOn`, `weakSeqClusterSet_subset_fixedPoints`.
- **Quadratic inner-product completion identity**: `quad_inner_completion_identity`.
- **Xu's contraction-perturbation recurrence**: `limsup_ereal_le_zero_iff`,
  `tendsto_zero_of_xu_limsup_or_summable`, `tendsto_zero_of_xu_not_summable`.

## Source correspondence

Anchored to `Halpern.tex` (`arXiv:2606.05630`):
- Section 1, Equation : `generalHalpernIter`, `generalHalpernIter_def`,
  `generalHalpernIter_zero`, `generalHalpernIter_succ`, `generalHalpernIter_apply_of_pos`,
  `norm_generalHalpernIter_sub_fixedPoint_le`.
- Section 2, Lemma 2.1: `eq_convexProjection_iff_inner_le_zero` (with $P_C$
  given by `convexProjection C`).
- Section 2(iii) and Lemma 2.2: `demiclosedness_nonexpansiveOn`,
  `demiclosedness_subtype`, `demiclosedness_nonexpansive`,
  `weakSeqClusterSet_subset_fixedPointsOn`, `weakSeqClusterSet_subset_fixedPoints` (with
  $\omega_w(x^k)$ given by `Optimization.weakSeqClusterSet`).
- Section 2, Lemma 2.3: `quad_inner_completion_identity`.
- Section 2, Lemma 2.4: `limsup_ereal_le_zero_iff`,
  `tendsto_zero_of_xu_limsup_or_summable`, `tendsto_zero_of_xu_not_summable`.

## Formalization Notes

None. Note that in Lemma 2.2, neither completeness of the ambient inner product
space nor nonemptiness of $\mathrm{Fix}(T)$ is needed for the demiclosedness implication; and in
Lemma 2.4, the condition $\limsup_{k \to \infty} \delta_k \le 0$ is stated in
`EReal` (`Filter.limsup (fun k ↦ (δ k : EReal)) Filter.atTop ≤ 0`) so that sequences unbounded
above have extended limsup `⊤` rather than Mathlib's conditionally complete lattice default `0` on
`ℝ`.
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2606_05630

/-! ### General Halpern Iteration -/

section GeneralHalpernModule

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The general Halpern iteration sequence starting from initial guess $x_0 \in E$ with anchor
$u \in E$ and 1-indexed anchoring parameters $\lambda : \mathbb{N} \to \mathbb{R}$, defined by
$x^0 = x_0$ and $x^k = \lambda_k u + (1 - \lambda_k) T(x^{k-1})$ for $k \ge 1$. -/
def generalHalpernIter (T : E → E) (lam : ℕ → ℝ) (u x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => lam (k + 1) • u + (1 - lam (k + 1)) • T (generalHalpernIter T lam u x₀ k)

/-- Definitional unfolding of `generalHalpernIter`. -/
theorem generalHalpernIter_def (T : E → E) (lam : ℕ → ℝ) (u x₀ : E) :
    ∀ k : ℕ, generalHalpernIter T lam u x₀ k =
      match k with
      | 0 => x₀
      | m + 1 => lam (m + 1) • u + (1 - lam (m + 1)) • T (generalHalpernIter T lam u x₀ m)
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial value of `generalHalpernIter` at $k = 0$. -/
@[simp, grind =]
theorem generalHalpernIter_zero (T : E → E) (lam : ℕ → ℝ) (u x₀ : E) :
    generalHalpernIter T lam u x₀ 0 = x₀ :=
  rfl

/-- One-step recursion of `generalHalpernIter` at $k + 1$. -/
@[simp, grind =]
theorem generalHalpernIter_succ (T : E → E) (lam : ℕ → ℝ) (u x₀ : E) (k : ℕ) :
    generalHalpernIter T lam u x₀ (k + 1) =
      lam (k + 1) • u + (1 - lam (k + 1)) • T (generalHalpernIter T lam u x₀ k) :=
  rfl

/-- Positive-index recursion formula $x^k = \lambda_k u + (1 - \lambda_k) T(x^{k-1})$ for all
$k \ge 1$. -/
theorem generalHalpernIter_apply_of_pos (T : E → E) (lam : ℕ → ℝ) (u x₀ : E) {k : ℕ}
    (hk : 1 ≤ k) :
    generalHalpernIter T lam u x₀ k =
      lam k • u + (1 - lam k) • T (generalHalpernIter T lam u x₀ (k - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

end GeneralHalpernModule

section GeneralHalpernNormed

variable {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]

/-- Fixed-point ball invariance bound for the general Halpern iteration: if $T : H \to H$ is
nonexpansive (`LipschitzWith 1 T`), $x^* \in \mathrm{Fix}(T)$, and $\lambda_k \in [0, 1]$ for all
$k \ge 1$, then $\|x^k - x^*\| \le \max(\|x_0 - x^*\|, \|u - x^*\|)$ for all $k \in \mathbb{N}$. -/
theorem norm_generalHalpernIter_sub_fixedPoint_le {T : H → H} (hT : LipschitzWith 1 T)
    {lam : ℕ → ℝ} (hlam : ∀ k, 1 ≤ k → lam k ∈ Set.Icc (0 : ℝ) 1) (u x₀ : H)
    {xStar : H} (hxStar : xStar ∈ Function.fixedPoints T) (k : ℕ) :
    ‖generalHalpernIter T lam u x₀ k - xStar‖ ≤ max ‖x₀ - xStar‖ ‖u - xStar‖ := by
  induction k with
  | zero =>
    rw [generalHalpernIter_zero]
    exact le_max_left _ _
  | succ m ih =>
    have hmem := hlam (m + 1) (Nat.le_add_left 1 m)
    have hlam0 : 0 ≤ lam (m + 1) := hmem.1
    have hlam1 : 0 ≤ 1 - lam (m + 1) := sub_nonneg.mpr hmem.2
    have hT_step : ‖T (generalHalpernIter T lam u x₀ m) - xStar‖ ≤
        ‖generalHalpernIter T lam u x₀ m - xStar‖ := by
      have hlip := hT.dist_le_mul (generalHalpernIter T lam u x₀ m) xStar
      simp only [hxStar.eq, dist_eq_norm, NNReal.coe_one, one_mul] at hlip
      exact hlip
    calc ‖generalHalpernIter T lam u x₀ (m + 1) - xStar‖
        = ‖lam (m + 1) • (u - xStar) +
            (1 - lam (m + 1)) • (T (generalHalpernIter T lam u x₀ m) - xStar)‖ := by
          rw [generalHalpernIter_succ]
          congr 1
          module
      _ ≤ ‖lam (m + 1) • (u - xStar)‖ +
            ‖(1 - lam (m + 1)) • (T (generalHalpernIter T lam u x₀ m) - xStar)‖ :=
          norm_add_le _ _
      _ = lam (m + 1) * ‖u - xStar‖ +
            (1 - lam (m + 1)) * ‖T (generalHalpernIter T lam u x₀ m) - xStar‖ := by
          rw [norm_smul, Real.norm_of_nonneg hlam0, norm_smul, Real.norm_of_nonneg hlam1]
      _ ≤ lam (m + 1) * max ‖x₀ - xStar‖ ‖u - xStar‖ +
            (1 - lam (m + 1)) * max ‖x₀ - xStar‖ ‖u - xStar‖ := by
          gcongr
          · exact le_max_right _ _
          · exact hT_step.trans ih
      _ = max ‖x₀ - xStar‖ ‖u - xStar‖ := by ring

end GeneralHalpernNormed

/-! ### Metric Projection Variational Inequality -/

section MetricProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Variational characterization of the Hilbert metric projection onto a closed convex subset: for
$x \in H$ and $z \in C$, $z = P_C(x)$ if and only if $\langle x - z, y - z \rangle \le 0$ for all
$y \in C$. -/
theorem eq_convexProjection_iff_inner_le_zero {C : Set H}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x : H) {z : H} (hz : z ∈ C) :
    z = convexProjection C x ↔ ∀ y ∈ C, ⟪x - z, y - z⟫_ℝ ≤ 0 := by
  rw [eq_comm, convexProjection_eq_iff_inner_le_zero ⟨z, hz⟩ hC_closed hC_conv x z]
  exact and_iff_right hz

end MetricProjection

/-! ### Demiclosedness Principle for Nonexpansive Mappings -/

section Demiclosedness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Demiclosedness principle for subset-nonexpansive mappings** on a real inner product space: if
$C \subseteq H$ is closed and convex, $T : H \to H$ is nonexpansive on $C$, $x_k \in C$ for all
$k$, $x_k \rightharpoonup z$ weakly in $H$, and $\|x_k - T(x_k)\| \to 0$, then
$z \in C \cap \mathrm{Fix}(T)$. -/
theorem demiclosedness_nonexpansiveOn {C : Set H} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {T : H → H} (hT : IsNonexpansiveOn C T) {x : ℕ → H} (hxC : ∀ k, x k ∈ C) {z : H}
    (hx_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)))
    (hdisp : Tendsto (fun k ↦ ‖x k - T (x k)‖) atTop (𝓝 0)) :
    z ∈ fixedPointsOn C T := by
  have hz : z ∈ C := hC_conv.mem_of_tendsto_weak hC_closed hxC hx_weak
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hx_weak.isBounded_range_of_toWeakSpace
  let B : ℝ := M + ‖z‖
  have hxz_le : ∀ k, ‖x k - z‖ ≤ B := fun k ↦
    (norm_sub_le (x k) z).trans (add_le_add_left (hM (x k) (Set.mem_range_self k)) ‖z‖)
  have hineq : ∀ k, ‖z - T z‖ ^ 2 + 2 * ⟪x k - z, z - T z⟫_ℝ ≤
      ‖x k - T (x k)‖ ^ 2 + 2 * ‖x k - T (x k)‖ * B := fun k ↦ by
    have hsplit1 : x k - T z = (x k - z) + (z - T z) := by abel
    have hsq1 : ‖x k - T z‖ ^ 2 =
        ‖x k - z‖ ^ 2 + 2 * ⟪x k - z, z - T z⟫_ℝ + ‖z - T z‖ ^ 2 := by
      rw [hsplit1, norm_add_sq_real]
    have hsplit2 : x k - T z = (x k - T (x k)) + (T (x k) - T z) := by abel
    have hT_le : ‖T (x k) - T z‖ ≤ ‖x k - z‖ :=
      isNonexpansiveOn_iff.mp hT (hxC k) hz
    have hnorm_le : ‖x k - T z‖ ≤ ‖x k - T (x k)‖ + ‖x k - z‖ := by
      calc ‖x k - T z‖
          ≤ ‖x k - T (x k)‖ + ‖T (x k) - T z‖ := by rw [hsplit2]; exact norm_add_le _ _
        _ ≤ ‖x k - T (x k)‖ + ‖x k - z‖ := add_le_add_right hT_le _
    have hsq2 : ‖x k - T z‖ ^ 2 ≤ (‖x k - T (x k)‖ + ‖x k - z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    have hmul_le : 2 * ‖x k - T (x k)‖ * ‖x k - z‖ ≤ 2 * ‖x k - T (x k)‖ * B :=
      mul_le_mul_of_nonneg_left (hxz_le k) (by positivity)
    linarith
  have hinner_zero : Tendsto (fun k ↦ ⟪x k - z, z - T z⟫_ℝ) atTop (𝓝 0) := by
    have heval :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx_weak) (innerSL ℝ (z - T z))
    have hsub := heval.sub_const (innerSL ℝ (z - T z) z)
    rw [sub_self] at hsub
    refine hsub.congr fun k ↦ ?_
    rw [innerSL_apply_apply, innerSL_apply_apply, ← inner_sub_right, real_inner_comm]
  have hlhs : Tendsto (fun k ↦ ‖z - T z‖ ^ 2 + 2 * ⟪x k - z, z - T z⟫_ℝ) atTop
      (𝓝 (‖z - T z‖ ^ 2)) := by
    simpa only [mul_zero, add_zero] using
      tendsto_const_nhds.add (hinner_zero.const_mul 2)
  have hrhs : Tendsto (fun k ↦ ‖x k - T (x k)‖ ^ 2 + 2 * ‖x k - T (x k)‖ * B) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ ‖x k - T (x k)‖ ^ 2) atTop (𝓝 0) := by
      simpa only [zero_pow (by norm_num : 2 ≠ 0)] using hdisp.pow 2
    have h2 : Tendsto (fun k ↦ 2 * ‖x k - T (x k)‖ * B) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using (hdisp.const_mul 2).mul_const B
    simpa only [add_zero] using h1.add h2
  have hsq_le : ‖z - T z‖ ^ 2 ≤ 0 := le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hineq)
  have hTz : T z = z :=
    (sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (z - T z)]))).symm
  exact mem_fixedPointsOn_iff.mpr ⟨hz, hTz⟩

/-- **Demiclosedness principle for nonexpansive self-maps** $T : C \to C$ of a closed convex subset
$C \subseteq H$: if $x_k \in C$ satisfies $x_k \rightharpoonup z$ weakly in $H$ and
$\|x_k - T(x_k)\| \to 0$, then $z \in C$ and $T(z) = z$. -/
theorem demiclosedness_subtype {C : Set H} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {T : C → C} (hT : LipschitzWith 1 T) {x : ℕ → C} {z : H}
    (hx_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (x k : H)) atTop (𝓝 (toWeakSpace ℝ H z)))
    (hdisp : Tendsto (fun k ↦ ‖(x k : H) - (T (x k) : H)‖) atTop (𝓝 0)) :
    ∃ hz : z ∈ C, (T ⟨z, hz⟩ : H) = z := by
  classical
  let T' : H → H := fun y ↦ if hy : y ∈ C then (T ⟨y, hy⟩ : H) else y
  have hT'_eq : ∀ {y : H} (hy : y ∈ C), T' y = (T ⟨y, hy⟩ : H) := fun hy ↦ dite_eq_left hy
  have hT'_nonexp : IsNonexpansiveOn C T' := isNonexpansiveOn_iff.mpr fun u hu v hv ↦ by
    rw [hT'_eq hu, hT'_eq hv]
    have hlip := hT.dist_le_mul ⟨u, hu⟩ ⟨v, hv⟩
    simpa only [Subtype.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] using hlip
  have hdisp' : Tendsto (fun k ↦ ‖(x k : H) - T' (x k : H)‖) atTop (𝓝 0) :=
    hdisp.congr fun k ↦ by rw [hT'_eq (x k).2]
  have hfix := demiclosedness_nonexpansiveOn hC_closed hC_conv hT'_nonexp
    (fun k ↦ (x k).2) hx_weak hdisp'
  obtain ⟨hz, hTz⟩ := mem_fixedPointsOn_iff.mp hfix
  refine ⟨hz, ?_⟩
  rw [← hT'_eq hz]
  exact hTz

/-- **Full-space demiclosedness principle** for nonexpansive mappings $T : H \to H$ on a real inner
product space: if $x_k \rightharpoonup z$ weakly in $H$ and $\|x_k - T(x_k)\| \to 0$, then
$z \in \mathrm{Fix}(T)$. -/
theorem demiclosedness_nonexpansive {T : H → H} (hT : LipschitzWith 1 T) {x : ℕ → H} {z : H}
    (hx_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)))
    (hdisp : Tendsto (fun k ↦ ‖x k - T (x k)‖) atTop (𝓝 0)) :
    z ∈ Function.fixedPoints T := by
  have hT_on : IsNonexpansiveOn Set.univ T := isNonexpansiveOn_iff.mpr fun u _ v _ ↦ by
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using hT.dist_le_mul u v
  rw [← fixedPointsOn_univ]
  exact demiclosedness_nonexpansiveOn isClosed_univ convex_univ hT_on
    (fun _ ↦ Set.mem_univ _) hx_weak hdisp

/-- Weak sequential cluster set formulation of demiclosedness on a closed convex subset $C$: if
$T : H \to H$ is nonexpansive on $C$, $x_k \in C$ for all $k$, and $\|x_k - T(x_k)\| \to 0$, then
$\omega_w(x^k) \subseteq C \cap \mathrm{Fix}(T)$. -/
theorem weakSeqClusterSet_subset_fixedPointsOn {C : Set H} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {T : H → H} (hT : IsNonexpansiveOn C T) {x : ℕ → H}
    (hxC : ∀ k, x k ∈ C) (hdisp : Tendsto (fun k ↦ ‖x k - T (x k)‖) atTop (𝓝 0)) :
    Optimization.weakSeqClusterSet x ⊆ fixedPointsOn C T := by
  intro z hz
  obtain ⟨φ, hφ, hlim⟩ := Optimization.mem_weakSeqClusterSet_iff.mp hz
  exact demiclosedness_nonexpansiveOn hC_closed hC_conv hT (fun k ↦ hxC (φ k)) hlim
    (hdisp.comp hφ.tendsto_atTop)

/-- Weak sequential cluster set formulation of full-space demiclosedness: if $T : H \to H$ is
nonexpansive and $\|x_k - T(x_k)\| \to 0$, then $\omega_w(x^k) \subseteq \mathrm{Fix}(T)$. -/
theorem weakSeqClusterSet_subset_fixedPoints {T : H → H} (hT : LipschitzWith 1 T) {x : ℕ → H}
    (hdisp : Tendsto (fun k ↦ ‖x k - T (x k)‖) atTop (𝓝 0)) :
    Optimization.weakSeqClusterSet x ⊆ Function.fixedPoints T := by
  intro z hz
  obtain ⟨φ, hφ, hlim⟩ := Optimization.mem_weakSeqClusterSet_iff.mp hz
  exact demiclosedness_nonexpansive hT hlim (hdisp.comp hφ.tendsto_atTop)

end Demiclosedness

/-! ### Quadratic Inner-Product Identity -/

section QuadraticIdentity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Quadratic inner-product completion-of-squares identity on a real inner product space: for all
$a, b, c \in H$ and $\varphi > -1$,
$$\varphi \|a\|^2 + 2 \langle a, b \rangle + \|c\|^2 - \|a + c\|^2
  = \frac{\varphi + 1}{2} \|a\|^2 - \frac{2}{\varphi + 1} \|a + c - b\|^2
    + \frac{2}{\varphi + 1} \left\|a + c - b - \frac{\varphi + 1}{2} a\right\|^2.$$ -/
theorem quad_inner_completion_identity (a b c : H) {φ : ℝ} (hφ : -1 < φ) :
    φ * ‖a‖ ^ 2 + 2 * ⟪a, b⟫_ℝ + ‖c‖ ^ 2 - ‖a + c‖ ^ 2 =
      ((φ + 1) / 2) * ‖a‖ ^ 2 - (2 / (φ + 1)) * ‖a + c - b‖ ^ 2 +
        (2 / (φ + 1)) * ‖a + c - b - ((φ + 1) / 2) • a‖ ^ 2 := by
  have hφ1 : φ + 1 ≠ 0 := by linarith
  have hexp1 : ‖a + c‖ ^ 2 = ‖a‖ ^ 2 + 2 * ⟪a, c⟫_ℝ + ‖c‖ ^ 2 := norm_add_sq_real a c
  have hexp2 : ‖a + c - b - ((φ + 1) / 2) • a‖ ^ 2 =
      ‖a + c - b‖ ^ 2 - (φ + 1) * (‖a‖ ^ 2 + ⟪a, c⟫_ℝ - ⟪a, b⟫_ℝ) +
        ((φ + 1) / 2) ^ 2 * ‖a‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, inner_sub_left, inner_add_left,
      real_inner_self_eq_norm_sq, real_inner_comm c a, real_inner_comm b a,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  rw [hexp1, hexp2]
  field_simp [hφ1]
  ring

end QuadraticIdentity

/-! ### Xu's Contraction-Perturbation Lemma -/

section XuLemma

/-- Extended-real characterization of $\limsup_{k \to \infty} \delta_k \le 0$: the `EReal` limsup of
a real sequence $\delta : \mathbb{N} \to \mathbb{R}$ is nonpositive if and only if $\delta$ is
eventually bounded above along `Filter.atTop` and its real `Filter.limsup` is nonpositive. -/
theorem limsup_ereal_le_zero_iff {δ : ℕ → ℝ} :
    Filter.limsup (fun k ↦ (δ k : EReal)) Filter.atTop ≤ 0 ↔
      IsBoundedUnder (· ≤ ·) Filter.atTop δ ∧ Filter.limsup δ Filter.atTop ≤ 0 := by
  constructor
  · intro hls
    have hlt : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop, δ k < ε := fun ε hε ↦ by
      have hev := (Filter.limsup_le_iff).mp hls (ε : EReal) (by exact_mod_cast hε)
      exact hev.mono fun k hk ↦ EReal.coe_lt_coe_iff.mp hk
    have hbdd : IsBoundedUnder (· ≤ ·) Filter.atTop δ :=
      isBoundedUnder_of_eventually_le ((hlt 1 zero_lt_one).mono fun _ h ↦ h.le)
    refine ⟨hbdd, ?_⟩
    by_cases hcobdd : IsCoboundedUnder (· ≤ ·) Filter.atTop δ
    · exact (Filter.limsup_le_iff hcobdd hbdd).mpr hlt
    · rw [Filter.limsup_eq]
      have hnbdd : ¬ BddBelow { a : ℝ | ∀ᶠ k in Filter.atTop, δ k ≤ a } :=
        fun ⟨b, hb⟩ ↦ hcobdd ⟨b, fun a ha ↦ hb ha⟩
      rw [Real.sInf_of_not_bddBelow hnbdd]
  · rintro ⟨hbdd, hls⟩
    refine (Filter.limsup_le_iff).mpr fun y hy ↦ ?_
    induction y with
    | bot => exact absurd hy (not_lt_of_ge bot_le)
    | coe ε =>
      have hε : 0 < ε := by exact_mod_cast hy
      exact (eventually_lt_of_limsup_lt (hls.trans_lt hε) hbdd).mono
        fun _ hk ↦ EReal.coe_lt_coe_iff.mpr hk
    | top => exact Eventually.of_forall fun k ↦ EReal.coe_lt_top (δ k)

/-- **Xu's contraction-perturbation convergence lemma**: if $a_k \ge 0$, $\gamma_k \in (0, 1)$, and
$a_{k+1} \le (1 - \gamma_k) a_k + \gamma_k \delta_k$ for all $k \in \mathbb{N}$ with
$\sum_{k=0}^\infty \gamma_k = \infty$, and either $\limsup_{k \to \infty} \delta_k \le 0$ (in
`EReal`) or $\sum_{k=0}^\infty |\gamma_k \delta_k| < \infty$, then $\lim_{k \to \infty} a_k = 0$. -/
theorem tendsto_zero_of_xu_limsup_or_summable {a γ δ : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hγ : ∀ k, γ k ∈ Set.Ioo (0 : ℝ) 1)
    (hrec : ∀ k, a (k + 1) ≤ (1 - γ k) * a k + γ k * δ k)
    (hdiv : Filter.Tendsto (fun n ↦ ∑ k ∈ Finset.range n, γ k) Filter.atTop Filter.atTop)
    (hδ : Filter.limsup (fun k ↦ (δ k : EReal)) Filter.atTop ≤ 0 ∨
      Summable (fun k ↦ |γ k * δ k|)) :
    Filter.Tendsto a Filter.atTop (𝓝 0) := by
  rcases hδ with hls | hsum
  · obtain ⟨hbdd, hls_real⟩ := limsup_ereal_le_zero_iff.mp hls
    exact xu_tendsto_zero_of_eventually_mul_limsup
      (Eventually.of_forall ha)
      (Eventually.of_forall fun k ↦ (hγ k).1.le)
      (Eventually.of_forall fun k ↦ (hγ k).2.le)
      (Eventually.of_forall hrec)
      hdiv hbdd hls_real
  · refine xu_tendsto_zero_of_summable_add
      (Eventually.of_forall ha)
      (Eventually.of_forall fun k ↦ (hγ k).1.le)
      (Eventually.of_forall fun k ↦ (hγ k).2.le)
      (Eventually.of_forall fun k ↦ ?_)
      hdiv
      (fun η hη ↦ Eventually.of_forall fun _ ↦ hη.le)
      (Eventually.of_forall fun k ↦ abs_nonneg (γ k * δ k))
      hsum
    have habs : γ k * δ k ≤ |γ k * δ k| := le_abs_self (γ k * δ k)
    linarith [hrec k]

/-- Non-summability form of Xu's contraction-perturbation lemma, replacing explicit divergence of
partial sums $\sum_{k=0}^{n-1} \gamma_k \to \infty$ with `¬ Summable γ`. -/
theorem tendsto_zero_of_xu_not_summable {a γ δ : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hγ : ∀ k, γ k ∈ Set.Ioo (0 : ℝ) 1)
    (hrec : ∀ k, a (k + 1) ≤ (1 - γ k) * a k + γ k * δ k)
    (hnsum : ¬ Summable γ)
    (hδ : Filter.limsup (fun k ↦ (δ k : EReal)) Filter.atTop ≤ 0 ∨
      Summable (fun k ↦ |γ k * δ k|)) :
    Filter.Tendsto a Filter.atTop (𝓝 0) :=
  tendsto_zero_of_xu_limsup_or_summable ha hγ hrec
    ((not_summable_iff_tendsto_nat_atTop_of_nonneg fun k ↦ (hγ k).1.le).mp hnsum) hδ

end XuLemma

end Papers.arxiv_2606_05630
