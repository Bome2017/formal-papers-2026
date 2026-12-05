module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ala' Alalabi, Lorena Bociu, Birgit Jacob
   and Kirsten Morris, "On Solvability of Irregular Infinite-Dimensional Differential-Algebraic
   Equations", arXiv:2611.12721 (v1), https://arxiv.org/abs/2611.12721v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12721.Defs
public import TauCeti.Analysis.Semigroups.GrowthBound

import Mathlib.Analysis.Normed.Module.WeakDual
import TauCeti.Analysis.Semigroups.Generation.HilleYosida.Generation
import TauCeti.Topology.Algebra.Module.LinearPMap.Restrict

/-!
# $E$-Radiality Theory and Weierstraß State-Space Decomposition

This module formalizes Section 3 of `arXiv:2611.12721v1`:
1. The invariant subspaces `X⁰`, `X¹`, `Z⁰`, `Z¹` (`\eqref{spaces}`) and their independence
   of the spectral parameter `s ∈ ρ(E, A)`.
2. Theorem 2 (`\label{radiality}`, `sviridyuk_radiality_decomposition`): for a closed, densely
   defined `E`-radial operator `A`, the spaces decompose as direct sums `X = X⁰ ⊕ X¹` and
   `Z = Z⁰ ⊕ Z¹` via bounded projections `P x = lim_{s → ∞} s R^E(s, A) x` and
   `Q z = lim_{s → ∞} s L^E(s, A) z`, inducing closed densely defined restrictions `A₁`, `A₀`
   with `A₀` boundedly invertible.
3. Theorem 3 (`\cite[Theorem 1]{jacob2022solvability}`, `jacob_semigroup_of_shifted_eRadial`):
   if `A - α E` is `E`-radial and `ran E` is closed, then `E₁⁻¹ A₁` generates a complex-linear
   `C₀`-semigroup `(T(t))_{t ≥ 0}` on `X¹` satisfying `‖T(t)‖ ≤ K e^{α t}`, while the `X⁰`
   component of any solution remains identically zero.

## Source correspondence

* `Manuscript.tex` (`arXiv:2611.12721v1`), Section 3,
  lines 590--670 (`\eqref{spaces}`, and
  `\cite[Theorem 1]{jacob2022solvability}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Topology
open scoped ComplexOrder InnerProductSpace NNReal

namespace Papers.arxiv_2611_12721

/-! ### Invariant subspaces and s-independence (`\eqref{spaces}`) -/

section Subspaces

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- The algebraic state subspace `X⁰ := ker((s E - A)⁻¹ E) = ker(R^E(s, A))` (`\eqref{spaces}`). -/
def xZeroSpace (E : X →L[ℂ] Z) (A : X →ₗ.[ℂ] Z) (s : ℂ) : Submodule ℂ X :=
  LinearMap.ker (rightEResolvent E A s : X →ₗ[ℂ] X)

theorem xZeroSpace_def (E : X →L[ℂ] Z) (A : X →ₗ.[ℂ] Z) (s : ℂ) :
    xZeroSpace E A s = LinearMap.ker (rightEResolvent E A s : X →ₗ[ℂ] X) := by
  rfl

@[simp]
theorem mem_xZeroSpace_iff (E : X →L[ℂ] Z) (A : X →ₗ.[ℂ] Z) (s : ℂ) (x : X) :
    x ∈ xZeroSpace E A s ↔ rightEResolvent E A s x = 0 :=
  Iff.rfl

/-- The dynamic state subspace `X¹ := cl(ran((s E - A)⁻¹ E))` (`\eqref{spaces}`). -/
def xOneSpace (E : X →L[ℂ] Z) (A : X →ₗ.[ℂ] Z) (s : ℂ) : Submodule ℂ X :=
  (LinearMap.range (rightEResolvent E A s : X →ₗ[ℂ] X)).topologicalClosure

theorem xOneSpace_def (E : X →L[ℂ] Z) (A : X →ₗ.[ℂ] Z) (s : ℂ) :
    xOneSpace E A s =
      (LinearMap.range (rightEResolvent E A s : X →ₗ[ℂ] X)).topologicalClosure := by
  rfl

/-- The algebraic codomain subspace `Z⁰ := ker(E (s E - A)⁻¹) = ker(L^E(s, A))`
(`\eqref{spaces}`). -/
def zZeroSpace (E : X →L[ℂ] Z) (A : X →ₗ.[ℂ] Z) (s : ℂ) : Submodule ℂ Z :=
  LinearMap.ker (leftEResolvent E A s : Z →ₗ[ℂ] Z)

theorem zZeroSpace_def (E : X →L[ℂ] Z) (A : X →ₗ.[ℂ] Z) (s : ℂ) :
    zZeroSpace E A s = LinearMap.ker (leftEResolvent E A s : Z →ₗ[ℂ] Z) := by
  rfl

@[simp]
theorem mem_zZeroSpace_iff (E : X →L[ℂ] Z) (A : X →ₗ.[ℂ] Z) (s : ℂ) (z : Z) :
    z ∈ zZeroSpace E A s ↔ leftEResolvent E A s z = 0 :=
  Iff.rfl

/-- The dynamic codomain subspace `Z¹ := cl(ran(E (s E - A)⁻¹))` (`\eqref{spaces}`). -/
def zOneSpace (E : X →L[ℂ] Z) (A : X →ₗ.[ℂ] Z) (s : ℂ) : Submodule ℂ Z :=
  (LinearMap.range (leftEResolvent E A s : Z →ₗ[ℂ] Z)).topologicalClosure

theorem zOneSpace_def (E : X →L[ℂ] Z) (A : X →ₗ.[ℂ] Z) (s : ℂ) :
    zOneSpace E A s = (LinearMap.range (leftEResolvent E A s : Z →ₗ[ℂ] Z)).topologicalClosure := by
  rfl

theorem isClosed_xZeroSpace (E : X →L[ℂ] Z) (A : X →ₗ.[ℂ] Z) (s : ℂ) :
    IsClosed (xZeroSpace E A s : Set X) :=
  isClosed_singleton.preimage (rightEResolvent E A s).continuous

theorem isClosed_xOneSpace (E : X →L[ℂ] Z) (A : X →ₗ.[ℂ] Z) (s : ℂ) :
    IsClosed (xOneSpace E A s : Set X) :=
  Submodule.isClosed_topologicalClosure _

theorem isClosed_zZeroSpace (E : X →L[ℂ] Z) (A : X →ₗ.[ℂ] Z) (s : ℂ) :
    IsClosed (zZeroSpace E A s : Set Z) :=
  isClosed_singleton.preimage (leftEResolvent E A s).continuous

theorem isClosed_zOneSpace (E : X →L[ℂ] Z) (A : X →ₗ.[ℂ] Z) (s : ℂ) :
    IsClosed (zOneSpace E A s : Set Z) :=
  Submodule.isClosed_topologicalClosure _

/-- For any `s ∈ ρ(E, A)`, `X⁰ = ker E`. -/
theorem xZeroSpace_eq_ker_E {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} {s : ℂ}
    (hs : s ∈ eResolventSet E A) :
    xZeroSpace E A s = LinearMap.ker (E : X →ₗ[ℂ] Z) := by
  ext x
  simp only [mem_xZeroSpace_iff, rightEResolvent_apply, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe]
  constructor
  · intro hx
    have hpen := smul_map_eResolvent_sub hs (E x)
    have hdom : (⟨eResolvent E A s (E x), eResolvent_mem_domain hs (E x)⟩ : A.domain) = 0 :=
      Subtype.ext hx
    have hA0 : A ⟨eResolvent E A s (E x), eResolvent_mem_domain hs (E x)⟩ = 0 := by
      rw [hdom, A.map_zero]
    rw [hA0, hx, map_zero, smul_zero, sub_zero] at hpen
    exact hpen.symm
  · intro hx
    rw [hx, map_zero]

/-- `X⁰` is independent of `s ∈ ρ(E, A)`. -/
theorem xZeroSpace_eq {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} {s t : ℂ}
    (hs : s ∈ eResolventSet E A) (ht : t ∈ eResolventSet E A) :
    xZeroSpace E A s = xZeroSpace E A t := by
  rw [xZeroSpace_eq_ker_E hs, xZeroSpace_eq_ker_E ht]

private theorem range_resolvent_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {R₁ R₂ : H →L[ℂ] H} {c : ℂ} (hid : R₁ - R₂ = c • R₁.comp R₂) :
    LinearMap.range (R₂ : H →ₗ[ℂ] H) ≤ LinearMap.range (R₁ : H →ₗ[ℂ] H) := by
  rintro _ ⟨x, rfl⟩
  have hx := congrArg (fun T : H →L[ℂ] H ↦ T x) hid
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply] at hx
  refine ⟨x - c • R₂ x, ?_⟩
  simp only [ContinuousLinearMap.coe_coe, map_sub, map_smul]
  rw [← hx]
  abel

/-- `X¹` is independent of `s ∈ ρ(E, A)`. -/
theorem xOneSpace_eq {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} {s t : ℂ}
    (hs : s ∈ eResolventSet E A) (ht : t ∈ eResolventSet E A) :
    xOneSpace E A s = xOneSpace E A t := by
  have hr : LinearMap.range (rightEResolvent E A s : X →ₗ[ℂ] X) =
      LinearMap.range (rightEResolvent E A t : X →ₗ[ℂ] X) :=
    le_antisymm
      (range_resolvent_le (rightEResolvent_sub_rightEResolvent ht hs))
      (range_resolvent_le (rightEResolvent_sub_rightEResolvent hs ht))
  rw [xOneSpace_def, xOneSpace_def, hr]

/-- `Z⁰` is independent of `s ∈ ρ(E, A)`. -/
theorem zZeroSpace_eq {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} {s t : ℂ}
    (hs : s ∈ eResolventSet E A) (ht : t ∈ eResolventSet E A) :
    zZeroSpace E A s = zZeroSpace E A t := by
  ext z
  simp only [mem_zZeroSpace_iff]
  constructor <;> intro hz
  · have hid := congrArg (fun T : Z →L[ℂ] Z ↦ T z) (leftEResolvent_sub_leftEResolvent ht hs)
    simpa only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      hz, map_zero, smul_zero, sub_zero] using hid
  · have hid := congrArg (fun T : Z →L[ℂ] Z ↦ T z) (leftEResolvent_sub_leftEResolvent hs ht)
    simpa only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      hz, map_zero, smul_zero, sub_zero] using hid

/-- `Z¹` is independent of `s ∈ ρ(E, A)`. -/
theorem zOneSpace_eq {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} {s t : ℂ}
    (hs : s ∈ eResolventSet E A) (ht : t ∈ eResolventSet E A) :
    zOneSpace E A s = zOneSpace E A t := by
  have hr : LinearMap.range (leftEResolvent E A s : Z →ₗ[ℂ] Z) =
      LinearMap.range (leftEResolvent E A t : Z →ₗ[ℂ] Z) :=
    le_antisymm
      (range_resolvent_le (leftEResolvent_sub_leftEResolvent ht hs))
      (range_resolvent_le (leftEResolvent_sub_leftEResolvent hs ht))
  rw [zOneSpace_def, zOneSpace_def, hr]

/-- Algebraic characterization of `Z⁰`: `Z⁰ = { A x : x ∈ D(A) ∩ ker E }` (`L630`). -/
theorem zZeroSpace_eq_image_alg {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} {s : ℂ}
    (hs : s ∈ eResolventSet E A) :
    (zZeroSpace E A s : Set Z) =
      { z : Z | ∃ x : A.domain, (x : X) ∈ LinearMap.ker (E : X →ₗ[ℂ] Z) ∧ A x = z } := by
  ext z
  simp only [SetLike.mem_coe, mem_zZeroSpace_iff, leftEResolvent_apply, Set.mem_ofPred_eq,
    LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · intro hz
    refine ⟨-⟨eResolvent E A s z, eResolvent_mem_domain hs z⟩, ?_, ?_⟩
    · simp only [Submodule.coe_neg, map_neg, hz, neg_zero]
    · have hpen := smul_map_eResolvent_sub hs z
      rw [hz, smul_zero, zero_sub] at hpen
      rw [A.map_neg, hpen]
  · rintro ⟨x, hxE, hAx⟩
    have hpen := eResolvent_smul_sub_apply hs x
    rw [hxE, smul_zero, zero_sub, hAx, map_neg] at hpen
    have hres : eResolvent E A s z = -(x : X) := neg_eq_iff_eq_neg.mp hpen
    rw [hres, map_neg, hxE, neg_zero]

end Subspaces

/-! ### Weak-compactness and E-radial resolvent convergence -/

section RadialLimitHelpers

private theorem exists_weak_clusterPt_of_bounded {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (u : ℕ → H) {C : ℝ} (hC : ∀ n : ℕ, ‖u n‖ ≤ C) :
    ∃ v : H, ∀ w : H, ClusterPt (⟪v, w⟫_ℂ) (Filter.map (fun n : ℕ ↦ ⟪u n, w⟫_ℂ) atTop) := by
  let toW : H → WeakDual ℂ H := fun x ↦ StrongDual.toWeakDual (InnerProductSpace.toDual ℂ H x)
  let S : Set (WeakDual ℂ H) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 C
  have hS : IsCompact S := WeakDual.isCompact_closedBall (0 : StrongDual ℂ H) C
  have hmem : ∀ n : ℕ, toW (u n) ∈ S := fun n ↦ by
    simp only [S, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, toW]
    change ‖InnerProductSpace.toDual ℂ H (u n)‖ ≤ C
    rw [LinearIsometryEquiv.norm_map]
    exact hC n
  have hle : Filter.map (fun n : ℕ ↦ toW (u n)) atTop ≤ 𝓟 S :=
    Filter.tendsto_principal.mpr (Eventually.of_forall hmem)
  obtain ⟨φ, _, hφ⟩ := hS hle
  let v : H := (InnerProductSpace.toDual ℂ H).symm (WeakDual.toStrongDual φ)
  refine ⟨v, fun w ↦ ?_⟩
  have hcont : Continuous (fun ψ : WeakDual ℂ H ↦ ψ w) := WeakBilin.eval_continuous _ w
  have hmap := hcont.continuousAt.mapClusterPt hφ
  have hφw : φ w = ⟪v, w⟫_ℂ := by
    change (WeakDual.toStrongDual φ) w = _
    have hv : InnerProductSpace.toDual ℂ H v = WeakDual.toStrongDual φ :=
      (InnerProductSpace.toDual ℂ H).apply_symm_apply _
    rw [← hv]
    rfl
  rw [hφw, MapClusterPt, Filter.map_map] at hmap
  simpa only [Function.comp_def, toW, StrongDual.toWeakDual_apply,
    InnerProductSpace.toDual_apply_apply] using hmap

private theorem clusterPt_eq_of_tendsto {α : Type*} [TopologicalSpace α] [T2Space α]
    {f : ℕ → α} {a b : α} (hc : ClusterPt a (Filter.map f atTop))
    (ht : Tendsto f atTop (𝓝 b)) : a = b :=
  eq_of_nhds_neBot (hc.mono ht)

private theorem norm_smul_resolvent_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {R : ℝ → H →L[ℂ] H} {K : ℝ} (hK : ∀ s : ℝ, 0 < s → ‖R s‖ ≤ K / s)
    {s : ℝ} (hs : 0 < s) :
    ‖(s : ℂ) • R s‖ ≤ K := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.le]
  calc s * ‖R s‖ ≤ s * (K / s) := mul_le_mul_of_nonneg_left (hK s hs) hs.le
    _ = K := mul_div_cancel₀ K hs.ne'

private theorem tendsto_complex_div_sub_atTop (t : ℝ) :
    Tendsto (fun s : ℝ ↦ (s : ℂ) / ((s : ℂ) - (t : ℂ))) atTop (𝓝 (1 : ℂ)) := by
  have hreal : Tendsto (fun s : ℝ ↦ s / (s - t)) atTop (𝓝 (1 : ℝ)) := by
    have hinv : Tendsto (fun s : ℝ ↦ (1 - t / s)⁻¹) atTop (𝓝 (1 - 0)⁻¹) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)).inv₀ (by norm_num)
    simp only [sub_zero, inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (max t 0)] with s hs
    have hs0 : s ≠ 0 := (lt_of_le_of_lt (le_max_right t 0) hs).ne'
    have hst : s - t ≠ 0 := sub_ne_zero.mpr (lt_of_le_of_lt (le_max_left t 0) hs).ne'
    field_simp [hs0, hst]
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_sub,
    Complex.ofReal_one] using hc

private theorem tendsto_resolvent_atTop_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {R : ℝ → H →L[ℂ] H} {K : ℝ} (hK : ∀ s : ℝ, 0 < s → ‖R s‖ ≤ K / s) (y : H) :
    Tendsto (fun s : ℝ ↦ R s y) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (g := fun s : ℝ ↦ (K / s) * ‖y‖)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact ((R s).le_opNorm y).trans (mul_le_mul_of_nonneg_right (hK s hs) (norm_nonneg y))
  · simpa only [zero_mul, id_eq] using (tendsto_const_nhds.div_atTop tendsto_id).mul_const ‖y‖

private theorem tendsto_resolvent_ratio_sub {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {R : ℝ → H →L[ℂ] H} {K : ℝ} (hK : ∀ s : ℝ, 0 < s → ‖R s‖ ≤ K / s)
    (t : ℝ) (y : H) :
    Tendsto (fun s : ℝ ↦ ((s : ℂ) / ((s : ℂ) - (t : ℂ))) • (R t y - R s y))
      atTop (𝓝 (R t y)) := by
  have hlim : Tendsto (fun s : ℝ ↦ ((s : ℂ) / ((s : ℂ) - (t : ℂ))) • (R t y - R s y))
      atTop (𝓝 ((1 : ℂ) • (R t y - 0))) :=
    (tendsto_complex_div_sub_atTop t).smul
      (tendsto_const_nhds.sub (tendsto_resolvent_atTop_zero hK y))
  simpa only [sub_zero, one_smul] using hlim

private theorem tendsto_smul_resolvent_range {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {R : ℝ → H →L[ℂ] H} {K : ℝ} (hK : ∀ s : ℝ, 0 < s → ‖R s‖ ≤ K / s)
    (hresId : ∀ s t : ℝ, 0 < s → 0 < t → R s - R t = ((t : ℂ) - (s : ℂ)) • (R s).comp (R t))
    {t : ℝ} (ht : 0 < t) (y : H) :
    Tendsto (fun s : ℝ ↦ (s : ℂ) • R s (R t y)) atTop (𝓝 (R t y)) := by
  refine (tendsto_resolvent_ratio_sub hK t y).congr' ?_
  filter_upwards [eventually_gt_atTop t] with s hs
  have hst : (s : ℂ) - (t : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (Complex.ofReal_injective.ne hs.ne')
  have hid := congrArg (fun T : H →L[ℂ] H ↦ T y) (hresId s t (ht.trans hs) ht)
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply] at hid
  have hid' : R t y - R s y = ((s : ℂ) - (t : ℂ)) • R s (R t y) := by
    calc R t y - R s y = -(R s y - R t y) := by abel
      _ = -(((t : ℂ) - (s : ℂ)) • R s (R t y)) := by rw [hid]
      _ = ((s : ℂ) - (t : ℂ)) • R s (R t y) := by rw [← neg_smul, neg_sub]
  rw [hid', smul_smul, div_mul_cancel₀ _ hst]

private theorem tendsto_resolvent_fixed_smul {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {R : ℝ → H →L[ℂ] H} {K : ℝ} (hK : ∀ s : ℝ, 0 < s → ‖R s‖ ≤ K / s)
    (hresId : ∀ s t : ℝ, 0 < s → 0 < t → R s - R t = ((t : ℂ) - (s : ℂ)) • (R s).comp (R t))
    {t : ℝ} (ht : 0 < t) (x : H) :
    Tendsto (fun s : ℝ ↦ R t ((s : ℂ) • R s x)) atTop (𝓝 (R t x)) := by
  refine (tendsto_resolvent_ratio_sub hK t x).congr' ?_
  filter_upwards [eventually_gt_atTop t] with s hs
  have hst : (s : ℂ) - (t : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (Complex.ofReal_injective.ne hs.ne')
  have hid := congrArg (fun T : H →L[ℂ] H ↦ T x) (hresId t s ht (ht.trans hs))
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply] at hid
  rw [hid, map_smul, smul_smul, div_mul_cancel₀ _ hst]

private theorem tendsto_smul_op_closure {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : ℝ → H →L[ℂ] H) {K : ℝ} (hK : 0 < K) (hbound : ∀ s : ℝ, 0 < s → ‖T s‖ ≤ K)
    {M : Submodule ℂ H} (htend : ∀ v ∈ M, Tendsto (fun s : ℝ ↦ T s v) atTop (𝓝 v))
    {u : H} (hu : u ∈ M.topologicalClosure) :
    Tendsto (fun s : ℝ ↦ T s u) atTop (𝓝 u) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hu' : u ∈ closure (M : Set H) := hu
  rw [Metric.mem_closure_iff] at hu'
  have hδ : 0 < ε / (2 * (K + 1)) := by positivity
  obtain ⟨v, hv, huv⟩ := hu' (ε / (2 * (K + 1))) hδ
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (htend v hv)) (ε / 2) (half_pos hε)
  refine ⟨max N 1, fun s hs ↦ ?_⟩
  have hspos : 0 < s := lt_of_lt_of_le zero_lt_one ((le_max_right N 1).trans hs)
  have h1 : ‖T s (u - v)‖ ≤ K * ‖u - v‖ :=
    ((T s).le_opNorm (u - v)).trans (mul_le_mul_of_nonneg_right (hbound s hspos) (norm_nonneg _))
  have h2 : ‖T s v - v‖ < ε / 2 := by simpa [dist_eq_norm] using hN s ((le_max_left N 1).trans hs)
  have h3 : (K + 1) * ‖u - v‖ < ε / 2 := by
    calc (K + 1) * ‖u - v‖ < (K + 1) * (ε / (2 * (K + 1))) :=
          mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using huv) (by positivity)
      _ = ε / 2 := by field_simp [(by positivity : K + 1 ≠ 0)]
  have htri : ‖T s u - u‖ ≤ ‖T s (u - v)‖ + ‖T s v - v‖ + ‖v - u‖ := by
    have heq : T s u - u = (T s (u - v) + (T s v - v)) + (v - u) := by rw [map_sub]; abel
    rw [heq]
    linarith [norm_add_le (T s (u - v) + (T s v - v)) (v - u),
      norm_add_le (T s (u - v)) (T s v - v)]
  rw [norm_sub_rev v u] at htri
  rw [dist_eq_norm]
  linarith

private theorem tendsto_smul_rightEResolvent_xOne {X Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} (hrad : IsERadial E A)
    {u : X} (hu : u ∈ xOneSpace E A 1) :
    Tendsto (fun s : ℝ ↦ (s : ℂ) • rightEResolvent E A (s : ℂ) u) atTop (𝓝 u) := by
  obtain ⟨hres, K, hKpos, hK⟩ := (isERadial_def E A).mp hrad
  have h1K : ∀ s : ℝ, 0 < s → ‖rightEResolvent E A (s : ℂ)‖ ≤ K / s := fun s hs ↦ by
    simpa only [pow_one] using (hK 1 s hs).1
  refine tendsto_smul_op_closure (fun s ↦ (s : ℂ) • rightEResolvent E A (s : ℂ)) hKpos
    (fun s hs ↦ norm_smul_resolvent_le h1K hs) ?_ hu
  rintro _ ⟨y, rfl⟩
  simpa only [Complex.ofReal_one, smul_apply, ContinuousLinearMap.coe_coe] using
    tendsto_smul_resolvent_range h1K
      (fun s t hs ht ↦ rightEResolvent_sub_rightEResolvent (hres s hs) (hres t ht)) one_pos y

private theorem tendsto_smul_leftEResolvent_zOne {X Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} (hrad : IsERadial E A)
    {u : Z} (hu : u ∈ zOneSpace E A 1) :
    Tendsto (fun s : ℝ ↦ (s : ℂ) • leftEResolvent E A (s : ℂ) u) atTop (𝓝 u) := by
  obtain ⟨hres, K, hKpos, hK⟩ := (isERadial_def E A).mp hrad
  have h1K : ∀ s : ℝ, 0 < s → ‖leftEResolvent E A (s : ℂ)‖ ≤ K / s := fun s hs ↦ by
    simpa only [pow_one] using (hK 1 s hs).2
  refine tendsto_smul_op_closure (fun s ↦ (s : ℂ) • leftEResolvent E A (s : ℂ)) hKpos
    (fun s hs ↦ norm_smul_resolvent_le h1K hs) ?_ hu
  rintro _ ⟨w, rfl⟩
  simpa only [Complex.ofReal_one, smul_apply, ContinuousLinearMap.coe_coe] using
    tendsto_smul_resolvent_range h1K
      (fun s t hs ht ↦ leftEResolvent_sub_leftEResolvent (hres s hs) (hres t ht)) one_pos w

end RadialLimitHelpers

/-! ### Theorem 2: Sviridyuk Radiality Decomposition -/

section RadialityDecomposition

variable {X Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]

private theorem exists_compl_decomp_of_resolvent {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : ℝ → H →L[ℂ] H) (K : ℝ) (hK : ∀ s : ℝ, 0 < s → ‖R s‖ ≤ K / s)
    (hresId : ∀ s t : ℝ, 0 < s → 0 < t → R s - R t = ((t : ℂ) - (s : ℂ)) • (R s).comp (R t))
    (M : Submodule ℂ H) (hM_cl : IsClosed (M : Set H))
    (hM_mem : ∀ s : ℝ, 0 < s → ∀ x : H, R s x ∈ M) (x : H) :
    ∃ u ∈ M, R 1 (x - u) = 0 := by
  let seq : ℕ → H := fun n ↦ ((n + 1 : ℝ) : ℂ) • R (n + 1 : ℝ) x
  have hbound : ∀ n : ℕ, ‖seq n‖ ≤ K * ‖x‖ := fun n ↦
    ((((n + 1 : ℝ) : ℂ) • R (n + 1 : ℝ)).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (norm_smul_resolvent_le hK (by positivity)) (norm_nonneg x))
  obtain ⟨u, hu⟩ := exists_weak_clusterPt_of_bounded seq hbound
  have hu1 : u ∈ M := by
    have _ : CompleteSpace M := hM_cl.completeSpace_coe
    rw [← Submodule.orthogonal_orthogonal M]
    intro v hv
    have hvn : ∀ n : ℕ, ⟪seq n, v⟫_ℂ = 0 := fun n ↦
      hv (seq n) (M.smul_mem _ (hM_mem (n + 1 : ℝ) (by positivity) x))
    exact inner_eq_zero_symm.mp (clusterPt_eq_of_tendsto (hu v) (by simp [hvn]))
  have hu0 : R 1 (x - u) = 0 := by
    rw [map_sub, sub_eq_zero]
    refine ext_inner_right ℂ fun w ↦ ?_
    have hcl : ClusterPt (⟪R 1 u, w⟫_ℂ) (Filter.map (fun n : ℕ ↦ ⟪R 1 (seq n), w⟫_ℂ) atTop) := by
      simpa only [ContinuousLinearMap.adjoint_inner_right] using hu ((R 1).adjoint w)
    have htendNat : Tendsto (fun n : ℕ ↦ R 1 (seq n)) atTop (𝓝 (R 1 x)) := by
      have ht := tendsto_resolvent_fixed_smul hK hresId one_pos x
      have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa only [seq, Function.comp_def] using ht.comp hnat
    have htendInner : Tendsto (fun n : ℕ ↦ ⟪R 1 (seq n), w⟫_ℂ) atTop (𝓝 ⟪R 1 x, w⟫_ℂ) :=
      ((continuous_id.inner continuous_const).continuousAt.tendsto).comp htendNat
    exact (clusterPt_eq_of_tendsto hcl htendInner).symm
  exact ⟨u, hu1, hu0⟩

private theorem exists_xOne_decomp [CompleteSpace X] {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z}
    (hrad : IsERadial E A) (x : X) :
    ∃ u ∈ xOneSpace E A 1, x - u ∈ xZeroSpace E A 1 := by
  obtain ⟨hres, K, _, hK⟩ := (isERadial_def E A).mp hrad
  refine exists_compl_decomp_of_resolvent (fun s ↦ rightEResolvent E A (s : ℂ)) K
    (fun s hs ↦ by simpa only [pow_one] using (hK 1 s hs).1)
    (fun s t hs ht ↦ rightEResolvent_sub_rightEResolvent (hres s hs) (hres t ht))
    (xOneSpace E A 1) (isClosed_xOneSpace E A 1) (fun s hs y ↦ ?_) x
  rw [xOneSpace_eq (by simpa using hres 1 one_pos) (hres s hs)]
  exact Submodule.le_topologicalClosure _ ⟨y, rfl⟩

private theorem exists_zOne_decomp [CompleteSpace Z] {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z}
    (hrad : IsERadial E A) (z : Z) :
    ∃ u ∈ zOneSpace E A 1, z - u ∈ zZeroSpace E A 1 := by
  obtain ⟨hres, K, _, hK⟩ := (isERadial_def E A).mp hrad
  refine exists_compl_decomp_of_resolvent (fun s ↦ leftEResolvent E A (s : ℂ)) K
    (fun s hs ↦ by simpa only [pow_one] using (hK 1 s hs).2)
    (fun s t hs ht ↦ leftEResolvent_sub_leftEResolvent (hres s hs) (hres t ht))
    (zOneSpace E A 1) (isClosed_zOneSpace E A 1) (fun s hs w ↦ ?_) z
  rw [zOneSpace_eq (by simpa using hres 1 one_pos) (hres s hs)]
  exact Submodule.le_topologicalClosure _ ⟨w, rfl⟩

theorem xZeroSpace_inf_xOneSpace_eq_bot {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z}
    (hrad : IsERadial E A) :
    xZeroSpace E A 1 ⊓ xOneSpace E A 1 = ⊥ := by
  have hres := ((isERadial_def E A).mp hrad).1
  rw [Submodule.eq_bot_iff]
  intro w ⟨hw0, hw1⟩
  refine tendsto_nhds_unique (tendsto_smul_rightEResolvent_xOne hrad hw1)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have hw_s : w ∈ xZeroSpace E A (s : ℂ) := by
    rwa [← xZeroSpace_eq (by simpa using hres 1 one_pos) (hres s hs)]
  rw [mem_xZeroSpace_iff] at hw_s
  rw [hw_s, smul_zero]

theorem zZeroSpace_inf_zOneSpace_eq_bot {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z}
    (hrad : IsERadial E A) :
    zZeroSpace E A 1 ⊓ zOneSpace E A 1 = ⊥ := by
  have hres := ((isERadial_def E A).mp hrad).1
  rw [Submodule.eq_bot_iff]
  intro w ⟨hw0, hw1⟩
  refine tendsto_nhds_unique (tendsto_smul_leftEResolvent_zOne hrad hw1)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have hw_s : w ∈ zZeroSpace E A (s : ℂ) := by
    rwa [← zZeroSpace_eq (by simpa using hres 1 one_pos) (hres s hs)]
  rw [mem_zZeroSpace_iff] at hw_s
  rw [hw_s, smul_zero]

theorem isCompl_xZeroSpace_xOneSpace [CompleteSpace X] {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z}
    (hrad : IsERadial E A) :
    IsCompl (xZeroSpace E A 1) (xOneSpace E A 1) := by
  refine ⟨disjoint_iff.mpr (xZeroSpace_inf_xOneSpace_eq_bot hrad), ?_⟩
  rw [codisjoint_iff, eq_top_iff]
  intro x _
  obtain ⟨u, hu1, hu0⟩ := exists_xOne_decomp hrad x
  rw [← sub_add_cancel x u]
  exact Submodule.add_mem_sup hu0 hu1

theorem isCompl_zZeroSpace_zOneSpace [CompleteSpace Z] {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z}
    (hrad : IsERadial E A) :
    IsCompl (zZeroSpace E A 1) (zOneSpace E A 1) := by
  refine ⟨disjoint_iff.mpr (zZeroSpace_inf_zOneSpace_eq_bot hrad), ?_⟩
  rw [codisjoint_iff, eq_top_iff]
  intro z _
  obtain ⟨u, hu1, hu0⟩ := exists_zOne_decomp hrad z
  rw [← sub_add_cancel z u]
  exact Submodule.add_mem_sup hu0 hu1

private theorem projection_apply_eq_zero_of_mem_right {H : Type*} [AddCommGroup H] [Module ℂ H]
    {p q : Submodule ℂ H} (h : IsCompl p q) {x : H} (hx : x ∈ q) :
    p.projection q h x = 0 :=
  LinearMap.mem_ker.mp (by rw [Submodule.ker_projection]; exact hx)

private theorem projection_apply_eq_self_of_mem_left {H : Type*} [AddCommGroup H] [Module ℂ H]
    {p q : Submodule ℂ H} (h : IsCompl p q) {x : H} (hx : x ∈ p) :
    p.projection q h x = x := by
  rw [Submodule.projection_apply]
  exact congrArg Subtype.val (Submodule.projectionOnto_apply_left h ⟨x, hx⟩)

private theorem tendsto_smul_of_compl {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (R : ℝ → H →L[ℂ] H) {M N : Submodule ℂ H} (hNM : IsCompl N M)
    (hlimM : ∀ u ∈ M, Tendsto (fun s : ℝ ↦ (s : ℂ) • R s u) atTop (𝓝 u))
    (hkerN : ∀ s : ℝ, 0 < s → ∀ v ∈ N, R s v = 0)
    {x u : H} (hu1 : u ∈ M) (hu0 : x - u ∈ N) :
    M.projection N hNM.symm x = u ∧
      Tendsto (fun s : ℝ ↦ (s : ℂ) • R s x) atTop (𝓝 (M.projection N hNM.symm x)) := by
  have hP : M.projection N hNM.symm x = u := by
    have hx : x = u + (x - u) := by abel
    conv_lhs => rw [hx]
    rw [map_add, projection_apply_eq_self_of_mem_left _ hu1,
      projection_apply_eq_zero_of_mem_right _ hu0, add_zero]
  refine ⟨hP, ?_⟩
  rw [hP]
  refine (hlimM u hu1).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have hxus : R s (x - u) = 0 := hkerN s hs (x - u) hu0
  have hdiff : R s x = R s u := by
    calc R s x = R s (u + (x - u)) := by congr 1; abel
      _ = R s u + R s (x - u) := map_add _ _ _
      _ = R s u := by rw [hxus, add_zero]
  rw [hdiff]

/-- The radiality projection `P : X →L[ℂ] X` onto `X¹` along `X⁰`. -/
def radialProjX [CompleteSpace X] {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} (hrad : IsERadial E A) :
    X →L[ℂ] X := by
  let P_lin : X →ₗ[ℂ] X :=
    (xOneSpace E A 1).projection (xZeroSpace E A 1) (isCompl_xZeroSpace_xOneSpace hrad).symm
  have hres := ((isERadial_def E A).mp hrad).1
  have hK_ex := ((isERadial_def E A).mp hrad).2
  let K : ℝ := Classical.choose hK_ex
  have hK := Classical.choose_spec hK_ex
  refine P_lin.mkContinuous K fun x ↦ ?_
  obtain ⟨u, hu1, hu0⟩ := exists_xOne_decomp hrad x
  have hlim := (tendsto_smul_of_compl (fun s ↦ rightEResolvent E A (s : ℂ))
    (isCompl_xZeroSpace_xOneSpace hrad) (fun v hv ↦ tendsto_smul_rightEResolvent_xOne hrad hv)
    (fun s hs v hv ↦ by
      rw [xZeroSpace_eq (by simpa using hres 1 one_pos) (hres s hs)] at hv
      exact hv)
    hu1 hu0).2
  refine le_of_tendsto hlim.norm ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have hbd := norm_smul_resolvent_le (fun r hr ↦ by simpa only [pow_one] using (hK.2 1 r hr).1) hs
  exact (((s : ℂ) • rightEResolvent E A (s : ℂ)).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hbd (norm_nonneg x))

/-- The radiality projection `Q : Z →L[ℂ] Z` onto `Z¹` along `Z⁰`. -/
def radialProjZ [CompleteSpace Z] {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} (hrad : IsERadial E A) :
    Z →L[ℂ] Z := by
  let Q_lin : Z →ₗ[ℂ] Z :=
    (zOneSpace E A 1).projection (zZeroSpace E A 1) (isCompl_zZeroSpace_zOneSpace hrad).symm
  have hres := ((isERadial_def E A).mp hrad).1
  have hK_ex := ((isERadial_def E A).mp hrad).2
  let K : ℝ := Classical.choose hK_ex
  have hK := Classical.choose_spec hK_ex
  refine Q_lin.mkContinuous K fun z ↦ ?_
  obtain ⟨u, hu1, hu0⟩ := exists_zOne_decomp hrad z
  have hlim := (tendsto_smul_of_compl (fun s ↦ leftEResolvent E A (s : ℂ))
    (isCompl_zZeroSpace_zOneSpace hrad) (fun v hv ↦ tendsto_smul_leftEResolvent_zOne hrad hv)
    (fun s hs v hv ↦ by
      rw [zZeroSpace_eq (by simpa using hres 1 one_pos) (hres s hs)] at hv
      exact hv)
    hu1 hu0).2
  refine le_of_tendsto hlim.norm ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have hbd := norm_smul_resolvent_le (fun r hr ↦ by simpa only [pow_one] using (hK.2 1 r hr).2) hs
  exact (((s : ℂ) • leftEResolvent E A (s : ℂ)).le_opNorm z).trans
    (mul_le_mul_of_nonneg_right hbd (norm_nonneg z))

private theorem radialProjX_toLinearMap [CompleteSpace X] {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z}
    (hrad : IsERadial E A) :
    (radialProjX hrad : X →ₗ[ℂ] X) =
      (xOneSpace E A 1).projection (xZeroSpace E A 1)
        (isCompl_xZeroSpace_xOneSpace hrad).symm := by
  unfold radialProjX
  rfl

private theorem radialProjZ_toLinearMap [CompleteSpace Z] {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z}
    (hrad : IsERadial E A) :
    (radialProjZ hrad : Z →ₗ[ℂ] Z) =
      (zOneSpace E A 1).projection (zZeroSpace E A 1)
        (isCompl_zZeroSpace_zOneSpace hrad).symm := by
  unfold radialProjZ
  rfl

theorem tendsto_radialProjX [CompleteSpace X] {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z}
    (hrad : IsERadial E A) (x : X) :
    Tendsto (fun s : ℝ ↦ (s : ℂ) • rightEResolvent E A (s : ℂ) x)
      atTop (𝓝 (radialProjX hrad x)) := by
  have hres := ((isERadial_def E A).mp hrad).1
  obtain ⟨u, hu1, hu0⟩ := exists_xOne_decomp hrad x
  change Tendsto (fun s : ℝ ↦ (s : ℂ) • rightEResolvent E A (s : ℂ) x)
    atTop (𝓝 ((radialProjX hrad : X →ₗ[ℂ] X) x))
  rw [radialProjX_toLinearMap]
  exact (tendsto_smul_of_compl (fun s ↦ rightEResolvent E A (s : ℂ))
    (isCompl_xZeroSpace_xOneSpace hrad) (fun v hv ↦ tendsto_smul_rightEResolvent_xOne hrad hv)
    (fun s hs v hv ↦ by
      rw [xZeroSpace_eq (by simpa using hres 1 one_pos) (hres s hs)] at hv
      exact hv)
    hu1 hu0).2

theorem tendsto_radialProjZ [CompleteSpace Z] {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z}
    (hrad : IsERadial E A) (z : Z) :
    Tendsto (fun s : ℝ ↦ (s : ℂ) • leftEResolvent E A (s : ℂ) z)
      atTop (𝓝 (radialProjZ hrad z)) := by
  have hres := ((isERadial_def E A).mp hrad).1
  obtain ⟨u, hu1, hu0⟩ := exists_zOne_decomp hrad z
  change Tendsto (fun s : ℝ ↦ (s : ℂ) • leftEResolvent E A (s : ℂ) z)
    atTop (𝓝 ((radialProjZ hrad : Z →ₗ[ℂ] Z) z))
  rw [radialProjZ_toLinearMap]
  exact (tendsto_smul_of_compl (fun s ↦ leftEResolvent E A (s : ℂ))
    (isCompl_zZeroSpace_zOneSpace hrad) (fun v hv ↦ tendsto_smul_leftEResolvent_zOne hrad hv)
    (fun s hs v hv ↦ by
      rw [zZeroSpace_eq (by simpa using hres 1 one_pos) (hres s hs)] at hv
      exact hv)
    hu1 hu0).2

theorem radialProjX_mem_xOneSpace [CompleteSpace X] {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z}
    (hrad : IsERadial E A) (x : X) :
    radialProjX hrad x ∈ xOneSpace E A 1 := by
  change (radialProjX hrad : X →ₗ[ℂ] X) x ∈ xOneSpace E A 1
  rw [radialProjX_toLinearMap]
  exact Submodule.projection_apply_mem _ _

theorem radialProjX_apply_of_mem_xOneSpace [CompleteSpace X] {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z}
    (hrad : IsERadial E A) {x : X} (hx : x ∈ xOneSpace E A 1) :
    radialProjX hrad x = x := by
  change (radialProjX hrad : X →ₗ[ℂ] X) x = x
  rw [radialProjX_toLinearMap]
  exact projection_apply_eq_self_of_mem_left _ hx

theorem radialProjX_apply_of_mem_xZeroSpace [CompleteSpace X] {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z}
    (hrad : IsERadial E A) {x : X} (hx : x ∈ xZeroSpace E A 1) :
    radialProjX hrad x = 0 := by
  change (radialProjX hrad : X →ₗ[ℂ] X) x = 0
  rw [radialProjX_toLinearMap]
  exact projection_apply_eq_zero_of_mem_right _ hx

theorem radialProjX_comp_self [CompleteSpace X] {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z}
    (hrad : IsERadial E A) :
    (radialProjX hrad).comp (radialProjX hrad) = radialProjX hrad := by
  ext x
  exact radialProjX_apply_of_mem_xOneSpace hrad (radialProjX_mem_xOneSpace hrad x)

theorem ker_radialProjX [CompleteSpace X] {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z}
    (hrad : IsERadial E A) :
    LinearMap.ker (radialProjX hrad : X →ₗ[ℂ] X) = xZeroSpace E A 1 := by
  rw [radialProjX_toLinearMap]
  exact Submodule.ker_projection _

theorem range_radialProjX [CompleteSpace X] {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z}
    (hrad : IsERadial E A) :
    LinearMap.range (radialProjX hrad : X →ₗ[ℂ] X) = xOneSpace E A 1 := by
  rw [radialProjX_toLinearMap]
  exact Submodule.range_projection _

theorem radialProjZ_mem_zOneSpace [CompleteSpace Z] {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z}
    (hrad : IsERadial E A) (z : Z) :
    radialProjZ hrad z ∈ zOneSpace E A 1 := by
  change (radialProjZ hrad : Z →ₗ[ℂ] Z) z ∈ zOneSpace E A 1
  rw [radialProjZ_toLinearMap]
  exact Submodule.projection_apply_mem _ _

theorem radialProjZ_apply_of_mem_zOneSpace [CompleteSpace Z] {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z}
    (hrad : IsERadial E A) {z : Z} (hz : z ∈ zOneSpace E A 1) :
    radialProjZ hrad z = z := by
  change (radialProjZ hrad : Z →ₗ[ℂ] Z) z = z
  rw [radialProjZ_toLinearMap]
  exact projection_apply_eq_self_of_mem_left _ hz

theorem radialProjZ_apply_of_mem_zZeroSpace [CompleteSpace Z] {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z}
    (hrad : IsERadial E A) {z : Z} (hz : z ∈ zZeroSpace E A 1) :
    radialProjZ hrad z = 0 := by
  change (radialProjZ hrad : Z →ₗ[ℂ] Z) z = 0
  rw [radialProjZ_toLinearMap]
  exact projection_apply_eq_zero_of_mem_right _ hz

theorem radialProjZ_comp_self [CompleteSpace Z] {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z}
    (hrad : IsERadial E A) :
    (radialProjZ hrad).comp (radialProjZ hrad) = radialProjZ hrad := by
  ext z
  exact radialProjZ_apply_of_mem_zOneSpace hrad (radialProjZ_mem_zOneSpace hrad z)

theorem ker_radialProjZ [CompleteSpace Z] {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z}
    (hrad : IsERadial E A) :
    LinearMap.ker (radialProjZ hrad : Z →ₗ[ℂ] Z) = zZeroSpace E A 1 := by
  rw [radialProjZ_toLinearMap]
  exact Submodule.ker_projection _

theorem range_radialProjZ [CompleteSpace Z] {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z}
    (hrad : IsERadial E A) :
    LinearMap.range (radialProjZ hrad : Z →ₗ[ℂ] Z) = zOneSpace E A 1 := by
  rw [radialProjZ_toLinearMap]
  exact Submodule.range_projection _

theorem radialProjZ_map_E [CompleteSpace X] [CompleteSpace Z]
    {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} (hrad : IsERadial E A) (x : X) :
    radialProjZ hrad (E x) = E (radialProjX hrad x) := by
  have h1 := tendsto_radialProjZ hrad (E x)
  have h2 : Tendsto (fun s : ℝ ↦ (s : ℂ) • leftEResolvent E A (s : ℂ) (E x))
      atTop (𝓝 (E (radialProjX hrad x))) :=
    ((E.continuous.continuousAt.tendsto).comp (tendsto_radialProjX hrad x)).congr fun s ↦ by
      simp only [Function.comp_apply, map_smul, leftEResolvent_apply, rightEResolvent_apply]
  exact tendsto_nhds_unique h1 h2

theorem map_xOneSpace_mem_zOneSpace [CompleteSpace X] [CompleteSpace Z]
    {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} (hrad : IsERadial E A)
    {x : X} (hx : x ∈ xOneSpace E A 1) :
    E x ∈ zOneSpace E A 1 := by
  rw [← radialProjX_apply_of_mem_xOneSpace hrad hx, ← radialProjZ_map_E hrad x]
  exact radialProjZ_mem_zOneSpace hrad (E x)

theorem map_xZeroSpace_eq_zero {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} (hrad : IsERadial E A)
    {x : X} (hx : x ∈ xZeroSpace E A 1) :
    E x = 0 := by
  have hres := ((isERadial_def E A).mp hrad).1
  rwa [xZeroSpace_eq_ker_E (by simpa using hres 1 one_pos)] at hx

theorem a_map_xZeroSpace_mem_zZeroSpace {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} (hrad : IsERadial E A)
    (x : A.domain) (hx : (x : X) ∈ xZeroSpace E A 1) :
    A x ∈ zZeroSpace E A 1 := by
  have hres := ((isERadial_def E A).mp hrad).1
  have h1 : (1 : ℂ) ∈ eResolventSet E A := by simpa using hres 1 one_pos
  rw [xZeroSpace_eq_ker_E h1] at hx
  have hmem : A x ∈ (zZeroSpace E A 1 : Set Z) := by
    rw [zZeroSpace_eq_image_alg h1]
    exact ⟨x, hx, rfl⟩
  exact hmem

theorem eResolvent_one_zOneSpace_mem_xOneSpace {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z}
    (_hrad : IsERadial E A) {z : Z} (hz : z ∈ zOneSpace E A 1) :
    eResolvent E A 1 z ∈ xOneSpace E A 1 := by
  have hcl : IsClosed ((eResolvent E A 1) ⁻¹' (xOneSpace E A 1 : Set X)) :=
    (isClosed_xOneSpace E A 1).preimage (eResolvent E A 1).continuous
  have hsub : (LinearMap.range (leftEResolvent E A 1 : Z →ₗ[ℂ] Z) : Set Z) ⊆
      (eResolvent E A 1) ⁻¹' (xOneSpace E A 1 : Set X) := by
    rintro _ ⟨w, rfl⟩
    simp only [Set.mem_preimage, SetLike.mem_coe, ContinuousLinearMap.coe_coe,
      leftEResolvent_apply]
    exact Submodule.le_topologicalClosure _ ⟨eResolvent E A 1 w, by simp [rightEResolvent_apply]⟩
  exact (closure_minimal hsub hcl) hz

theorem a_map_xOneSpace_mem_zOneSpace [CompleteSpace Z]
    {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} (hrad : IsERadial E A)
    (x : A.domain) (hx : (x : X) ∈ xOneSpace E A 1) :
    A x ∈ zOneSpace E A 1 := by
  have hres := ((isERadial_def E A).mp hrad).1
  have h1 : (1 : ℂ) ∈ eResolventSet E A := by simpa using hres 1 one_pos
  have hpen := eResolvent_smul_sub_apply h1 x
  rw [one_smul, map_sub] at hpen
  have hAx1 : eResolvent E A 1 (A x) ∈ xOneSpace E A 1 := by
    have hresAx : eResolvent E A 1 (A x) = rightEResolvent E A 1 (x : X) - (x : X) := by
      rw [rightEResolvent_apply]
      exact eq_sub_of_add_eq (sub_eq_iff_eq_add'.mp hpen).symm
    rw [hresAx]
    exact Submodule.sub_mem _ (Submodule.le_topologicalClosure _ ⟨(x : X), rfl⟩) hx
  let z0 : Z := A x - radialProjZ hrad (A x)
  let z1 : Z := radialProjZ hrad (A x)
  have hz1 : z1 ∈ zOneSpace E A 1 := radialProjZ_mem_zOneSpace hrad (A x)
  have hz0 : z0 ∈ zZeroSpace E A 1 := by
    rw [← ker_radialProjZ hrad, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub]
    have hcomp := congrArg (fun T : Z →L[ℂ] Z ↦ T (A x)) (radialProjZ_comp_self hrad)
    simp only [ContinuousLinearMap.comp_apply] at hcomp
    rw [hcomp, sub_self]
  have hres_z0 : eResolvent E A 1 z0 = 0 := by
    have h1mem : eResolvent E A 1 z0 ∈ xOneSpace E A 1 := by
      change eResolvent E A 1 (A x - z1) ∈ xOneSpace E A 1
      rw [map_sub]
      exact Submodule.sub_mem _ hAx1 (eResolvent_one_zOneSpace_mem_xOneSpace hrad hz1)
    have h0mem : eResolvent E A 1 z0 ∈ xZeroSpace E A 1 := by
      rw [xZeroSpace_eq_ker_E h1, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      simpa [mem_zZeroSpace_iff, leftEResolvent_apply] using hz0
    have hbot : eResolvent E A 1 z0 ∈ xZeroSpace E A 1 ⊓ xOneSpace E A 1 := ⟨h0mem, h1mem⟩
    rw [xZeroSpace_inf_xOneSpace_eq_bot hrad] at hbot
    exact (Submodule.mem_bot ℂ).mp hbot
  have hz0_eq : z0 = 0 := by
    have hp := smul_map_eResolvent_sub h1 z0
    have hdom : (⟨eResolvent E A 1 z0, eResolvent_mem_domain h1 z0⟩ : A.domain) = 0 :=
      Subtype.ext hres_z0
    have hA0 : A ⟨eResolvent E A 1 z0, eResolvent_mem_domain h1 z0⟩ = 0 := by
      rw [hdom, A.map_zero]
    rw [hA0, hres_z0, map_zero, smul_zero, sub_zero] at hp
    exact hp.symm
  rw [show A x = z1 from sub_eq_zero.mp hz0_eq]
  exact hz1

/-- The restricted operator `E₁ : X¹ →L[ℂ] Z¹`. -/
def eOneOp [CompleteSpace X] [CompleteSpace Z] {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z}
    (hrad : IsERadial E A) :
    xOneSpace E A 1 →L[ℂ] zOneSpace E A 1 :=
  (E.comp (xOneSpace E A 1).subtypeL).codRestrict (zOneSpace E A 1)
    fun x ↦ map_xOneSpace_mem_zOneSpace hrad x.2

@[simp]
theorem coe_eOneOp_apply [CompleteSpace X] [CompleteSpace Z] {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z}
    (hrad : IsERadial E A) (x : xOneSpace E A 1) :
    (eOneOp hrad x : Z) = E (x : X) := by
  unfold eOneOp
  rfl

/-- The restricted dynamic operator `A₁ : D(A) ∩ X¹ → Z¹`. -/
def aOneOp [CompleteSpace Z] {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z}
    (hrad : IsERadial E A) :
    xOneSpace E A 1 →ₗ.[ℂ] zOneSpace E A 1 :=
  A.restrict (a_map_xOneSpace_mem_zOneSpace hrad)

@[simp]
theorem mem_aOneOp_domain [CompleteSpace Z] {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z}
    (hrad : IsERadial E A) (x : xOneSpace E A 1) :
    x ∈ (aOneOp hrad).domain ↔ (x : X) ∈ A.domain :=
  LinearPMap.mem_restrict_domain _

@[simp]
theorem coe_aOneOp_apply [CompleteSpace Z] {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z}
    (hrad : IsERadial E A) (x : (aOneOp hrad).domain) :
    ((aOneOp hrad x : zOneSpace E A 1) : Z) =
      A ⟨(x : X), (mem_aOneOp_domain hrad x.1).mp x.2⟩ := by
  unfold aOneOp
  exact LinearPMap.coe_restrict_apply (a_map_xOneSpace_mem_zOneSpace hrad) x

/-- The restricted algebraic operator `A₀ : D(A) ∩ X⁰ → Z⁰`. -/
def aZeroOp {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} (hrad : IsERadial E A) :
    xZeroSpace E A 1 →ₗ.[ℂ] zZeroSpace E A 1 :=
  A.restrict (a_map_xZeroSpace_mem_zZeroSpace hrad)

@[simp]
theorem mem_aZeroOp_domain {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} (hrad : IsERadial E A)
    (x : xZeroSpace E A 1) :
    x ∈ (aZeroOp hrad).domain ↔ (x : X) ∈ A.domain :=
  LinearPMap.mem_restrict_domain _

@[simp]
theorem coe_aZeroOp_apply {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} (hrad : IsERadial E A)
    (x : (aZeroOp hrad).domain) :
    ((aZeroOp hrad x : zZeroSpace E A 1) : Z) =
      A ⟨(x : X), (mem_aZeroOp_domain hrad x.1).mp x.2⟩ := by
  unfold aZeroOp
  exact LinearPMap.coe_restrict_apply (a_map_xZeroSpace_mem_zZeroSpace hrad) x

theorem isClosed_aOneOp [CompleteSpace Z] {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z}
    (hcl : A.IsClosed) (hrad : IsERadial E A) :
    (aOneOp hrad).IsClosed :=
  hcl.restrict (a_map_xOneSpace_mem_zOneSpace hrad)

theorem isClosed_aZeroOp {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z}
    (hcl : A.IsClosed) (hrad : IsERadial E A) :
    (aZeroOp hrad).IsClosed :=
  hcl.restrict (a_map_xZeroSpace_mem_zZeroSpace hrad)

theorem dense_aOneOp_domain [CompleteSpace Z] {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z}
    (hrad : IsERadial E A) :
    Dense ((aOneOp hrad).domain : Set (xOneSpace E A 1)) := by
  have hres := ((isERadial_def E A).mp hrad).1
  rw [Metric.dense_iff]
  intro x ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (tendsto_smul_rightEResolvent_xOne hrad x.2)) ε hε
  let s : ℝ := max N 1
  have hspos : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_right N 1)
  have hmem1 : (s : ℂ) • rightEResolvent E A (s : ℂ) (x : X) ∈ xOneSpace E A 1 := by
    have hmem_s : (s : ℂ) • rightEResolvent E A (s : ℂ) (x : X) ∈ xOneSpace E A (s : ℂ) :=
      Submodule.le_topologicalClosure _ ⟨(s : ℂ) • (x : X), by simp⟩
    rwa [← xOneSpace_eq (by simpa using hres 1 one_pos) (hres s hspos)] at hmem_s
  let y : xOneSpace E A 1 := ⟨(s : ℂ) • rightEResolvent E A (s : ℂ) (x : X), hmem1⟩
  refine ⟨y, ?_, ?_⟩
  · change dist y x < ε
    simpa only [Subtype.dist_eq, y] using hN s (le_max_left N 1)
  · change y ∈ (aOneOp hrad).domain
    rw [mem_aOneOp_domain]
    change (s : ℂ) • rightEResolvent E A (s : ℂ) (x : X) ∈ A.domain
    rw [rightEResolvent_apply]
    exact A.domain.smul_mem _ (eResolvent_mem_domain (hres s hspos) (E (x : X)))

theorem radialProjX_mem_domain [CompleteSpace X] [CompleteSpace Z]
    {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z}
    (hcl : A.IsClosed) (hrad : IsERadial E A) (x : A.domain) :
    radialProjX hrad (x : X) ∈ A.domain := by
  have hres := ((isERadial_def E A).mp hrad).1
  let g : ℝ → X × Z := fun s ↦
    (eResolvent E A (s : ℂ) (A x), (s : ℂ) • leftEResolvent E A (s : ℂ) (A x) - A x)
  have hg_mem : ∀ s : ℝ, 0 < s → g s ∈ (A.graph : Set (X × Z)) := fun s hs ↦ by
    have hsm := hres s hs
    have hpen := smul_map_eResolvent_sub hsm (A x)
    have hAeq : A ⟨eResolvent E A (s : ℂ) (A x), eResolvent_mem_domain hsm (A x)⟩ =
        (s : ℂ) • leftEResolvent E A (s : ℂ) (A x) - A x := by
      rw [leftEResolvent_apply]
      exact eq_sub_of_add_eq (sub_eq_iff_eq_add'.mp hpen).symm
    exact A.mem_graph_iff.mpr ⟨_, rfl, hAeq⟩
  have hlim1 : Tendsto (fun s : ℝ ↦ eResolvent E A (s : ℂ) (A x))
      atTop (𝓝 (radialProjX hrad (x : X) - (x : X))) := by
    refine ((tendsto_radialProjX hrad (x : X)).sub (tendsto_const_nhds (x := (x : X)))).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hp := eResolvent_smul_sub_apply (hres s hs) x
    rw [map_sub, map_smul, ← rightEResolvent_apply] at hp
    exact (eq_sub_of_add_eq (sub_eq_iff_eq_add'.mp hp).symm).symm
  have hlimG : Tendsto g atTop
      (𝓝 (radialProjX hrad (x : X) - (x : X), radialProjZ hrad (A x) - A x)) :=
    hlim1.prodMk_nhds ((tendsto_radialProjZ hrad (A x)).sub (tendsto_const_nhds (x := A x)))
  have hgraph := hcl.mem_of_tendsto hlimG
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs; exact hg_mem s hs)
  obtain ⟨y, hy, _⟩ := A.mem_graph_iff.mp hgraph
  dsimp only at hy
  have hsubdom : radialProjX hrad (x : X) - (x : X) ∈ A.domain := hy ▸ y.2
  rw [← sub_add_cancel (radialProjX hrad (x : X)) (x : X)]
  exact A.domain.add_mem hsubdom x.2

theorem dense_aZeroOp_domain [CompleteSpace X] [CompleteSpace Z]
    {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z}
    (hcl : A.IsClosed) (hrad : IsERadial E A) (hdense : Dense (A.domain : Set X)) :
    Dense ((aZeroOp hrad).domain : Set (xZeroSpace E A 1)) := by
  rw [Metric.dense_iff]
  intro x ε hε
  let Q₀ : X →L[ℂ] X := ContinuousLinearMap.id ℂ X - radialProjX hrad
  let M : ℝ := ‖Q₀‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨y, hydist, hyA⟩ := Metric.dense_iff.mp hdense (x : X) (ε / M) (div_pos hε hM)
  have hy0_mem : Q₀ y ∈ xZeroSpace E A 1 := by
    rw [← ker_radialProjX hrad, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    simp only [Q₀, sub_apply, ContinuousLinearMap.id_apply, map_sub]
    have hcomp := congrArg (fun T : X →L[ℂ] X ↦ T y) (radialProjX_comp_self hrad)
    simp only [ContinuousLinearMap.comp_apply] at hcomp
    rw [hcomp, sub_self]
  have hy0_dom : Q₀ y ∈ A.domain := by
    simp only [Q₀, sub_apply, ContinuousLinearMap.id_apply]
    exact A.domain.sub_mem hyA (radialProjX_mem_domain hcl hrad ⟨y, hyA⟩)
  have hxQ : Q₀ (x : X) = (x : X) := by
    simp only [Q₀, sub_apply, ContinuousLinearMap.id_apply,
      radialProjX_apply_of_mem_xZeroSpace hrad x.2, sub_zero]
  let y0 : xZeroSpace E A 1 := ⟨Q₀ y, hy0_mem⟩
  refine ⟨y0, ?_, ?_⟩
  · change dist y0 x < ε
    rw [Subtype.dist_eq, dist_eq_norm]
    calc ‖Q₀ y - (x : X)‖ = ‖Q₀ (y - (x : X))‖ := by rw [map_sub, hxQ]
      _ ≤ ‖Q₀‖ * ‖y - (x : X)‖ := Q₀.le_opNorm _
      _ ≤ M * ‖y - (x : X)‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < M * (ε / M) := mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hydist) hM
      _ = ε := mul_div_cancel₀ ε hM.ne'
  · change y0 ∈ (aZeroOp hrad).domain
    rw [mem_aZeroOp_domain]
    exact hy0_dom

/-- The bounded inverse `A₀⁻¹ : Z⁰ →L[ℂ] X⁰` given by `-(1 E - A)⁻¹|_{Z⁰}`. -/
def aZeroInv {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} (hrad : IsERadial E A) :
    zZeroSpace E A 1 →L[ℂ] xZeroSpace E A 1 :=
  ((-eResolvent E A 1).comp (zZeroSpace E A 1).subtypeL).codRestrict (xZeroSpace E A 1)
    fun z ↦ by
      have hres := ((isERadial_def E A).mp hrad).1
      rw [xZeroSpace_eq_ker_E (by simpa using hres 1 one_pos), LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe]
      have hz := z.2
      rw [mem_zZeroSpace_iff, leftEResolvent_apply] at hz
      simp only [ContinuousLinearMap.comp_apply, neg_apply,
        Submodule.subtypeL_apply, map_neg, hz, neg_zero]

@[simp]
theorem coe_aZeroInv_apply {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} (hrad : IsERadial E A)
    (z : zZeroSpace E A 1) :
    (aZeroInv hrad z : X) = -eResolvent E A 1 (z : Z) := by
  unfold aZeroInv
  rfl

theorem aZeroInv_mem_domain {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} (hrad : IsERadial E A)
    (z : zZeroSpace E A 1) :
    aZeroInv hrad z ∈ (aZeroOp hrad).domain := by
  have hres := ((isERadial_def E A).mp hrad).1
  rw [mem_aZeroOp_domain, coe_aZeroInv_apply]
  exact A.domain.neg_mem (eResolvent_mem_domain (by simpa using hres 1 one_pos) (z : Z))

theorem aZeroOp_aZeroInv {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} (hrad : IsERadial E A)
    (z : zZeroSpace E A 1) :
    aZeroOp hrad ⟨aZeroInv hrad z, aZeroInv_mem_domain hrad z⟩ = z := by
  have hres := ((isERadial_def E A).mp hrad).1
  have h1 : (1 : ℂ) ∈ eResolventSet E A := by simpa using hres 1 one_pos
  apply Subtype.ext
  rw [coe_aZeroOp_apply]
  have hz := z.2
  rw [mem_zZeroSpace_iff, leftEResolvent_apply] at hz
  have hpen := smul_map_eResolvent_sub h1 (z : Z)
  rw [hz, smul_zero, zero_sub] at hpen
  have hdom : (⟨(aZeroInv hrad z : X),
      (mem_aZeroOp_domain hrad (aZeroInv hrad z)).mp (aZeroInv_mem_domain hrad z)⟩ : A.domain) =
      -⟨eResolvent E A 1 (z : Z), eResolvent_mem_domain h1 (z : Z)⟩ :=
    Subtype.ext (coe_aZeroInv_apply hrad z)
  rw [hdom, A.map_neg, hpen]

theorem aZeroInv_aZeroOp {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} (hrad : IsERadial E A)
    (x : (aZeroOp hrad).domain) :
    aZeroInv hrad (aZeroOp hrad x) = x.1 := by
  have hres := ((isERadial_def E A).mp hrad).1
  have h1 : (1 : ℂ) ∈ eResolventSet E A := by simpa using hres 1 one_pos
  apply Subtype.ext
  rw [coe_aZeroInv_apply, coe_aZeroOp_apply]
  have hE : E (x.1 : X) = 0 := map_xZeroSpace_eq_zero hrad x.1.2
  have hpen := eResolvent_smul_sub_apply h1 ⟨(x.1 : X), (mem_aZeroOp_domain hrad x.1).mp x.2⟩
  dsimp only at hpen
  rwa [hE, smul_zero, zero_sub, map_neg] at hpen

theorem aZeroOp_bijective {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} (hrad : IsERadial E A) :
    Function.Bijective (aZeroOp hrad) := by
  refine ⟨fun x₁ x₂ h ↦ Subtype.ext ?_, fun z ↦ ⟨⟨aZeroInv hrad z, aZeroInv_mem_domain hrad z⟩,
    aZeroOp_aZeroInv hrad z⟩⟩
  have h1 := congrArg (aZeroInv hrad) h
  rwa [aZeroInv_aZeroOp hrad x₁, aZeroInv_aZeroOp hrad x₂] at h1

/-- **Theorem 2 (`\label{radiality}`, Sviridyuk's radiality decomposition)**:
If `A : D(A) ⊂ X → Z` is closed, densely defined, and `E`-radial on Hilbert spaces `X, Z`,
then:
1. `X = X⁰ ⊕ X¹` and `Z = Z⁰ ⊕ Z¹` as topological direct sums;
2. The projections `P : X →L[ℂ] X` (`P x = lim_{s → ∞} s R^E(s, A) x`) and
   `Q : Z →L[ℂ] Z` (`Q z = lim_{s → ∞} s L^E(s, A) z`) are bounded idempotents onto `X¹`
   along `X⁰` and onto `Z¹` along `Z⁰`, respectively;
3. `E₁ : X¹ →L[ℂ] Z¹` is bounded, `A₁ : D(A₁) ⊂ X¹ → Z¹` is closed and densely defined, and
   `A₀ : D(A₀) ⊂ X⁰ → Z⁰` is closed, densely defined, and boundedly invertible. -/
theorem sviridyuk_radiality_decomposition [CompleteSpace X] [CompleteSpace Z]
    {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z}
    (hcl : A.IsClosed) (hdense : Dense (A.domain : Set X)) (hrad : IsERadial E A) :
    IsCompl (xZeroSpace E A 1) (xOneSpace E A 1) ∧
      IsCompl (zZeroSpace E A 1) (zOneSpace E A 1) ∧
      (∀ x : X, Tendsto (fun s : ℝ ↦ (s : ℂ) • rightEResolvent E A (s : ℂ) x)
        atTop (𝓝 (radialProjX hrad x))) ∧
      (∀ z : Z, Tendsto (fun s : ℝ ↦ (s : ℂ) • leftEResolvent E A (s : ℂ) z)
        atTop (𝓝 (radialProjZ hrad z))) ∧
      (radialProjX hrad).comp (radialProjX hrad) = radialProjX hrad ∧
      LinearMap.ker (radialProjX hrad : X →ₗ[ℂ] X) = xZeroSpace E A 1 ∧
      LinearMap.range (radialProjX hrad : X →ₗ[ℂ] X) = xOneSpace E A 1 ∧
      (radialProjZ hrad).comp (radialProjZ hrad) = radialProjZ hrad ∧
      LinearMap.ker (radialProjZ hrad : Z →ₗ[ℂ] Z) = zZeroSpace E A 1 ∧
      LinearMap.range (radialProjZ hrad : Z →ₗ[ℂ] Z) = zOneSpace E A 1 ∧
      (aOneOp hrad).IsClosed ∧
      Dense ((aOneOp hrad).domain : Set (xOneSpace E A 1)) ∧
      (aZeroOp hrad).IsClosed ∧
      Dense ((aZeroOp hrad).domain : Set (xZeroSpace E A 1)) ∧
      Function.Bijective (aZeroOp hrad) :=
  ⟨isCompl_xZeroSpace_xOneSpace hrad, isCompl_zZeroSpace_zOneSpace hrad,
    tendsto_radialProjX hrad, tendsto_radialProjZ hrad,
    radialProjX_comp_self hrad, ker_radialProjX hrad, range_radialProjX hrad,
    radialProjZ_comp_self hrad, ker_radialProjZ hrad, range_radialProjZ hrad,
    isClosed_aOneOp hcl hrad, dense_aOneOp_domain hrad,
    isClosed_aZeroOp hcl hrad, dense_aZeroOp_domain hcl hrad hdense, aZeroOp_bijective hrad⟩

end RadialityDecomposition

/-! ### Shifted Pencils and Theorem 3 (`\cite[Theorem 1]{jacob2022solvability}`) -/

section ShiftedRadiality

variable {X Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]

/-- The shifted operator `A - α E : D(A) ⊂ X → Z`. -/
def shiftPencil (E : X →L[ℂ] Z) (A : X →ₗ.[ℂ] Z) (α : ℂ) : X →ₗ.[ℂ] Z where
  domain := A.domain
  toFun := A.toFun - α • (E : X →ₗ[ℂ] Z).domRestrict A.domain

theorem shiftPencil_domain (E : X →L[ℂ] Z) (A : X →ₗ.[ℂ] Z) (α : ℂ) :
    (shiftPencil E A α).domain = A.domain := by
  unfold shiftPencil
  rfl

@[simp]
theorem mem_shiftPencil_domain (E : X →L[ℂ] Z) (A : X →ₗ.[ℂ] Z) (α : ℂ) (x : X) :
    x ∈ (shiftPencil E A α).domain ↔ x ∈ A.domain := by
  rw [shiftPencil_domain]

@[simp]
theorem shiftPencil_apply (E : X →L[ℂ] Z) (A : X →ₗ.[ℂ] Z) (α : ℂ)
    (x : (shiftPencil E A α).domain) :
    shiftPencil E A α x =
      A ⟨(x : X), (mem_shiftPencil_domain E A α x).mp x.2⟩ - α • E (x : X) := by
  unfold shiftPencil
  rfl

theorem isClosed_shiftPencil {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} (hcl : A.IsClosed) (α : ℂ) :
    (shiftPencil E A α).IsClosed := by
  let f : X × Z → X × Z := fun p ↦ (p.1, p.2 + α • E p.1)
  have hf : Continuous f :=
    continuous_fst.prodMk (continuous_snd.add ((E.continuous.comp continuous_fst).const_smul α))
  have hpre : ((shiftPencil E A α).graph : Set (X × Z)) = f ⁻¹' (A.graph : Set (X × Z)) := by
    ext ⟨x, z⟩
    simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, Set.mem_preimage, f]
    constructor
    · rintro ⟨u, hu, hAu⟩
      refine ⟨⟨(u : X), (mem_shiftPencil_domain E A α u).mp u.2⟩, hu, ?_⟩
      change A ⟨(u : X), (mem_shiftPencil_domain E A α u).mp u.2⟩ = z + α • E x
      have hAu' : shiftPencil E A α u = z := hAu
      rw [shiftPencil_apply] at hAu'
      rw [← hAu', congrArg E hu]
      abel
    · rintro ⟨u, hu, hAu⟩
      refine ⟨⟨(u : X), (mem_shiftPencil_domain E A α u).mpr u.2⟩, hu, ?_⟩
      change shiftPencil E A α ⟨(u : X), (mem_shiftPencil_domain E A α u).mpr u.2⟩ = z
      rw [shiftPencil_apply]
      have hAu' : A u = z + α • E x := hAu
      rw [hAu', congrArg E hu]
      abel
  change IsClosed ((shiftPencil E A α).graph : Set (X × Z))
  rw [hpre]
  exact hcl.preimage hf

theorem isEResolventAt_shiftPencil_iff (E : X →L[ℂ] Z) (A : X →ₗ.[ℂ] Z) (α μ : ℂ)
    (R : Z →L[ℂ] X) :
    IsEResolventAt E (shiftPencil E A α) μ R ↔ IsEResolventAt E A (μ + α) R := by
  constructor <;> intro h
  · refine ⟨fun z ↦ (mem_shiftPencil_domain E A α _).mp (h.mem_domain z), fun z ↦ ?_, fun x ↦ ?_⟩
    · have hp := h.pencil_apply z
      rw [shiftPencil_apply] at hp
      calc (μ + α) • E (R z) - A ⟨R z, (mem_shiftPencil_domain E A α _).mp (h.mem_domain z)⟩
          = μ • E (R z) -
              (A ⟨R z, (mem_shiftPencil_domain E A α _).mp (h.mem_domain z)⟩ - α • E (R z)) := by
            rw [add_smul]; abel
        _ = z := hp
    · have ha := h.apply_pencil ⟨(x : X), (mem_shiftPencil_domain E A α x).mpr x.2⟩
      rw [shiftPencil_apply] at ha
      rwa [show (μ + α) • E (x : X) - A x = μ • E (x : X) - (A x - α • E (x : X)) by
        rw [add_smul]; abel]
  · refine ⟨fun z ↦ (mem_shiftPencil_domain E A α _).mpr (h.mem_domain z), fun z ↦ ?_, fun x ↦ ?_⟩
    · have hp := h.pencil_apply z
      rw [shiftPencil_apply]
      calc μ • E (R z) - (A ⟨R z, h.mem_domain z⟩ - α • E (R z))
          = (μ + α) • E (R z) - A ⟨R z, h.mem_domain z⟩ := by rw [add_smul]; abel
        _ = z := hp
    · have ha := h.apply_pencil ⟨(x : X), (mem_shiftPencil_domain E A α x).mp x.2⟩
      rw [shiftPencil_apply]
      rwa [show μ • E (x : X) - (A ⟨(x : X), (mem_shiftPencil_domain E A α x).mp x.2⟩ -
        α • E (x : X)) =
          (μ + α) • E (x : X) - A ⟨(x : X), (mem_shiftPencil_domain E A α x).mp x.2⟩ by
        rw [add_smul]; abel]

theorem mem_eResolventSet_shiftPencil_iff (E : X →L[ℂ] Z) (A : X →ₗ.[ℂ] Z) (α μ : ℂ) :
    μ ∈ eResolventSet E (shiftPencil E A α) ↔ μ + α ∈ eResolventSet E A := by
  simp only [mem_eResolventSet_iff, isEResolventAt_shiftPencil_iff]

theorem eResolvent_shiftPencil (E : X →L[ℂ] Z) (A : X →ₗ.[ℂ] Z) (α μ : ℂ)
    (hμ : μ ∈ eResolventSet E (shiftPencil E A α)) :
    eResolvent E (shiftPencil E A α) μ = eResolvent E A (μ + α) :=
  (eResolvent_eq_of_isEResolventAt
    ((isEResolventAt_shiftPencil_iff E A α μ _).mp (isEResolventAt_eResolvent hμ))).symm

theorem eOneOp_bijective_of_isClosed_range [CompleteSpace X] [CompleteSpace Z]
    {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} (hrad : IsERadial E A)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z)) :
    Function.Bijective (eOneOp hrad) := by
  have hres := ((isERadial_def E A).mp hrad).1
  constructor
  · intro x₁ x₂ h
    apply Subtype.ext
    apply sub_eq_zero.mp
    have hker : ((x₁ - x₂ : xOneSpace E A 1) : X) ∈ xZeroSpace E A 1 := by
      rw [xZeroSpace_eq_ker_E (by simpa using hres 1 one_pos), LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe, Submodule.coe_sub, map_sub]
      have h' := congrArg Subtype.val h
      rw [coe_eOneOp_apply, coe_eOneOp_apply] at h'
      rw [h', sub_self]
    have hbot : ((x₁ - x₂ : xOneSpace E A 1) : X) ∈ xZeroSpace E A 1 ⊓ xOneSpace E A 1 :=
      ⟨hker, (x₁ - x₂).2⟩
    rw [xZeroSpace_inf_xOneSpace_eq_bot hrad] at hbot
    exact (Submodule.mem_bot ℂ).mp hbot
  · intro z
    have ht := tendsto_radialProjZ hrad (z : Z)
    rw [radialProjZ_apply_of_mem_zOneSpace hrad z.2] at ht
    have hz_ran : (z : Z) ∈ (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z) :=
      hEclosed.mem_of_tendsto ht (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with s _
        exact ⟨(s : ℂ) • eResolvent E A (s : ℂ) (z : Z), by
          simp only [ContinuousLinearMap.coe_coe, map_smul, leftEResolvent_apply]⟩)
    obtain ⟨x, hx⟩ := hz_ran
    refine ⟨⟨radialProjX hrad x, radialProjX_mem_xOneSpace hrad x⟩, Subtype.ext ?_⟩
    rw [coe_eOneOp_apply]
    change E (radialProjX hrad x) = (z : Z)
    have hx' : E x = (z : Z) := hx
    rw [← radialProjZ_map_E hrad x, hx', radialProjZ_apply_of_mem_zOneSpace hrad z.2]

/-- Continuous linear equivalence `E₁ : X¹ ≃L[ℂ] Z¹` when `ran E` is closed. -/
def eOneEquiv [CompleteSpace X] [CompleteSpace Z] {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z}
    (hrad : IsERadial E A)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z)) :
    xOneSpace E A 1 ≃L[ℂ] zOneSpace E A 1 :=
  have _ : CompleteSpace (xOneSpace E A 1) := (isClosed_xOneSpace E A 1).completeSpace_coe
  have _ : CompleteSpace (zOneSpace E A 1) := (isClosed_zOneSpace E A 1).completeSpace_coe
  let hbij := eOneOp_bijective_of_isClosed_range hrad hEclosed
  ContinuousLinearEquiv.ofBijective (eOneOp hrad)
    ((LinearMap.ker_eq_bot).mpr hbij.1)
    ((LinearMap.range_eq_top).mpr hbij.2)

@[simp]
theorem eOneEquiv_apply [CompleteSpace X] [CompleteSpace Z] {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z}
    (hrad : IsERadial E A)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (x : xOneSpace E A 1) :
    eOneEquiv hrad hEclosed x = eOneOp hrad x := by
  unfold eOneEquiv
  rfl

private theorem a_shifted_map_xOneSpace_mem_zOneSpace [CompleteSpace X] [CompleteSpace Z]
    {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} {α : ℂ} (hrad : IsERadial E (shiftPencil E A α))
    (x : A.domain) (hx : (x : X) ∈ xOneSpace E (shiftPencil E A α) 1) :
    A x ∈ zOneSpace E (shiftPencil E A α) 1 := by
  have h1 := a_map_xOneSpace_mem_zOneSpace hrad
    ⟨(x : X), (mem_shiftPencil_domain E A α x).mpr x.2⟩ hx
  have h2 := map_xOneSpace_mem_zOneSpace hrad hx
  rw [show A x = shiftPencil E A α ⟨(x : X), (mem_shiftPencil_domain E A α x).mpr x.2⟩ +
      α • E (x : X) by rw [shiftPencil_apply]; abel]
  exact Submodule.add_mem _ h1 (Submodule.smul_mem _ α h2)

/-- The restricted dynamic operator `A₁ : D(A) ∩ X¹ → Z¹` for a shifted `E`-radial pencil. -/
def aOneShiftedOp [CompleteSpace X] [CompleteSpace Z] {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} {α : ℂ}
    (hrad : IsERadial E (shiftPencil E A α)) :
    xOneSpace E (shiftPencil E A α) 1 →ₗ.[ℂ] zOneSpace E (shiftPencil E A α) 1 :=
  A.restrict (a_shifted_map_xOneSpace_mem_zOneSpace hrad)

@[simp]
theorem mem_aOneShiftedOp_domain [CompleteSpace X] [CompleteSpace Z]
    {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} {α : ℂ}
    (hrad : IsERadial E (shiftPencil E A α)) (x : xOneSpace E (shiftPencil E A α) 1) :
    x ∈ (aOneShiftedOp hrad).domain ↔ (x : X) ∈ A.domain :=
  LinearPMap.mem_restrict_domain _

@[simp]
theorem coe_aOneShiftedOp_apply [CompleteSpace X] [CompleteSpace Z]
    {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} {α : ℂ}
    (hrad : IsERadial E (shiftPencil E A α)) (x : (aOneShiftedOp hrad).domain) :
    ((aOneShiftedOp hrad x : zOneSpace E (shiftPencil E A α) 1) : Z) =
      A ⟨(x : X), (mem_aOneShiftedOp_domain hrad x.1).mp x.2⟩ := by
  unfold aOneShiftedOp
  exact LinearPMap.coe_restrict_apply (a_shifted_map_xOneSpace_mem_zOneSpace hrad) x

/-- The reduced operator `E₁⁻¹ A₁ : D(A₁) ⊂ X¹ → X¹` (`\cite[Theorem 1]{jacob2022solvability}`). -/
def reducedERadialOp [CompleteSpace X] [CompleteSpace Z] {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z}
    {α : ℂ} (hrad : IsERadial E (shiftPencil E A α))
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z)) :
    xOneSpace E (shiftPencil E A α) 1 →ₗ.[ℂ] xOneSpace E (shiftPencil E A α) 1 where
  domain := (aOneShiftedOp hrad).domain
  toFun := (eOneEquiv hrad hEclosed).symm.toLinearMap.comp (aOneShiftedOp hrad).toFun

@[simp]
theorem mem_reducedERadialOp_domain [CompleteSpace X] [CompleteSpace Z]
    {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} {α : ℂ}
    (hrad : IsERadial E (shiftPencil E A α))
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (x : xOneSpace E (shiftPencil E A α) 1) :
    x ∈ (reducedERadialOp hrad hEclosed).domain ↔ (x : X) ∈ A.domain := by
  unfold reducedERadialOp
  exact mem_aOneShiftedOp_domain hrad x

@[simp]
theorem reducedERadialOp_apply [CompleteSpace X] [CompleteSpace Z]
    {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} {α : ℂ}
    (hrad : IsERadial E (shiftPencil E A α))
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (x : (reducedERadialOp hrad hEclosed).domain) :
    reducedERadialOp hrad hEclosed x =
      (eOneEquiv hrad hEclosed).symm
        (aOneShiftedOp hrad ⟨x.1, by
          rw [mem_aOneShiftedOp_domain]
          exact (mem_reducedERadialOp_domain hrad hEclosed x.1).mp x.2⟩) := by
  unfold reducedERadialOp
  rfl

private def reducedResolventCLM {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} {α : ℝ}
    (hrad : IsERadial E (shiftPencil E A (α : ℂ))) {lam : ℝ} (hlam : α < lam) :
    xOneSpace E (shiftPencil E A (α : ℂ)) 1 →L[ℂ] xOneSpace E (shiftPencil E A (α : ℂ)) 1 :=
  let A' := shiftPencil E A (α : ℂ)
  have hres := ((isERadial_def E A').mp hrad).1
  ((rightEResolvent E A' ((lam - α : ℝ) : ℂ)).comp (xOneSpace E A' 1).subtypeL).codRestrict
    (xOneSpace E A' 1) fun x ↦ by
      have hmem : rightEResolvent E A' ((lam - α : ℝ) : ℂ) (x : X) ∈
          xOneSpace E A' ((lam - α : ℝ) : ℂ) :=
        Submodule.le_topologicalClosure _ ⟨(x : X), rfl⟩
      rwa [← xOneSpace_eq (by simpa using hres 1 one_pos) (hres (lam - α) (sub_pos.mpr hlam))]
        at hmem

private theorem coe_reducedResolventCLM_apply {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} {α : ℝ}
    (hrad : IsERadial E (shiftPencil E A (α : ℂ))) {lam : ℝ} (hlam : α < lam)
    (x : xOneSpace E (shiftPencil E A (α : ℂ)) 1) :
    (reducedResolventCLM hrad hlam x : X) =
      rightEResolvent E (shiftPencil E A (α : ℂ)) ((lam - α : ℝ) : ℂ) (x : X) := by
  unfold reducedResolventCLM
  rfl

private theorem isResolventAt_reducedERadialOp [CompleteSpace X] [CompleteSpace Z]
    {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} {α : ℝ}
    (hrad : IsERadial E (shiftPencil E A (α : ℂ)))
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    {lam : ℝ} (hlam : α < lam) :
    LinearPMap.IsResolventAt
      ((reducedERadialOp hrad hEclosed).restrictScalars ℝ)
      lam
      ((reducedResolventCLM hrad hlam).restrictScalars ℝ) := by
  let A' := shiftPencil E A (α : ℂ)
  let μ : ℝ := lam - α
  have hμres : (μ : ℂ) ∈ eResolventSet E A' :=
    ((isERadial_def E A').mp hrad).1 μ (sub_pos.mpr hlam)
  let G := reducedERadialOp hrad hEclosed
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [LinearPMap.mem_restrictScalars_domain ℝ, mem_reducedERadialOp_domain]
    change (reducedResolventCLM hrad hlam x : X) ∈ A.domain
    rw [coe_reducedResolventCLM_apply, rightEResolvent_apply]
    exact (mem_shiftPencil_domain E A (α : ℂ) _).mp (eResolvent_mem_domain hμres (E (x : X)))
  · let y := reducedResolventCLM hrad hlam x
    have hyG : y ∈ G.domain := by
      rw [mem_reducedERadialOp_domain, coe_reducedResolventCLM_apply, rightEResolvent_apply]
      exact (mem_shiftPencil_domain E A (α : ℂ) _).mp (eResolvent_mem_domain hμres (E (x : X)))
    have hE1 : eOneEquiv hrad hEclosed
        (lam • y - (G.restrictScalars ℝ)
          ⟨y, (LinearPMap.mem_restrictScalars_domain ℝ G).mpr hyG⟩) =
        eOneEquiv hrad hEclosed x := by
      apply Subtype.ext
      rw [LinearPMap.restrictScalars_apply, reducedERadialOp_apply,
        RCLike.real_smul_eq_coe_smul (K := ℂ), map_sub, map_smul,
        ContinuousLinearEquiv.apply_symm_apply, Submodule.coe_sub, Submodule.coe_smul,
        eOneEquiv_apply, coe_eOneOp_apply, coe_aOneShiftedOp_apply]
      have hdom : (y : X) = eResolvent E A' (μ : ℂ) (E (x : X)) := by
        rw [coe_reducedResolventCLM_apply, rightEResolvent_apply]
      have hsub_dom :
          (⟨(y : X), (mem_shiftPencil_domain E A (α : ℂ) _).mpr
            ((mem_aOneShiftedOp_domain hrad y).mp hyG)⟩ : A'.domain) =
          ⟨eResolvent E A' (μ : ℂ) (E (x : X)), eResolvent_mem_domain hμres (E (x : X))⟩ :=
        Subtype.ext hdom
      have hAeq : A ⟨(y : X), (mem_aOneShiftedOp_domain hrad y).mp hyG⟩ - (α : ℂ) • E (y : X) =
          A' ⟨eResolvent E A' (μ : ℂ) (E (x : X)), eResolvent_mem_domain hμres (E (x : X))⟩ := by
        rw [← hsub_dom, shiftPencil_apply]
      calc (lam : ℂ) • E (y : X) - A ⟨(y : X), (mem_aOneShiftedOp_domain hrad y).mp hyG⟩
          = (μ : ℂ) • E (eResolvent E A' (μ : ℂ) (E (x : X))) -
              (A ⟨(y : X), (mem_aOneShiftedOp_domain hrad y).mp hyG⟩ - (α : ℂ) • E (y : X)) := by
            rw [← hdom]; simp only [μ, Complex.ofReal_sub]; rw [sub_smul]; abel
        _ = (μ : ℂ) • E (eResolvent E A' (μ : ℂ) (E (x : X))) -
              A' ⟨eResolvent E A' (μ : ℂ) (E (x : X)),
                eResolvent_mem_domain hμres (E (x : X))⟩ := by rw [hAeq]
        _ = E (x : X) := smul_map_eResolvent_sub hμres (E (x : X))
        _ = (eOneEquiv hrad hEclosed x : Z) := by rw [eOneEquiv_apply, coe_eOneOp_apply]
    exact (eOneEquiv hrad hEclosed).injective hE1
  · apply Subtype.ext
    change (reducedResolventCLM hrad hlam (lam • (x : xOneSpace E A' 1) -
      (G.restrictScalars ℝ) x) : X) = ((x : xOneSpace E A' 1) : X)
    rw [coe_reducedResolventCLM_apply, rightEResolvent_apply,
      LinearPMap.restrictScalars_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
      Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul]
    have hxdom : ((x : xOneSpace E A' 1) : X) ∈ A.domain :=
      (mem_reducedERadialOp_domain hrad hEclosed _).mp
        ((LinearPMap.mem_restrictScalars_domain ℝ G).mp x.2)
    have hGx : E ((G ⟨x.1, (LinearPMap.mem_restrictScalars_domain ℝ G).mp x.2⟩ :
        xOneSpace E A' 1) : X) = A ⟨((x : xOneSpace E A' 1) : X), hxdom⟩ := by
      rw [reducedERadialOp_apply]
      have he := congrArg Subtype.val ((eOneEquiv hrad hEclosed).apply_symm_apply
        (aOneShiftedOp hrad ⟨x.1, by rw [mem_aOneShiftedOp_domain]; exact hxdom⟩))
      rwa [eOneEquiv_apply, coe_eOneOp_apply, coe_aOneShiftedOp_apply] at he
    rw [hGx]
    have hpen := eResolvent_smul_sub_apply hμres
      ⟨((x : xOneSpace E A' 1) : X), (mem_shiftPencil_domain E A (α : ℂ) _).mpr hxdom⟩
    have hdiff_eq : (lam : ℂ) • E ((x : xOneSpace E A' 1) : X) -
        A ⟨((x : xOneSpace E A' 1) : X), hxdom⟩ =
        (μ : ℂ) • E ((x : xOneSpace E A' 1) : X) -
          (A ⟨((x : xOneSpace E A' 1) : X), hxdom⟩ -
            (α : ℂ) • E ((x : xOneSpace E A' 1) : X)) := by
      simp only [μ, Complex.ofReal_sub]
      rw [sub_smul]
      abel
    calc (eResolvent E A' (μ : ℂ))
          ((lam : ℂ) • E ((x : xOneSpace E A' 1) : X) -
            A ⟨((x : xOneSpace E A' 1) : X), hxdom⟩)
        = (eResolvent E A' (μ : ℂ))
            ((μ : ℂ) • E ((x : xOneSpace E A' 1) : X) -
              (A ⟨((x : xOneSpace E A' 1) : X), hxdom⟩ -
                (α : ℂ) • E ((x : xOneSpace E A' 1) : X))) := by
          rw [hdiff_eq]
      _ = ((x : xOneSpace E A' 1) : X) := hpen

private theorem pow_reducedResolventCLM_coe {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z} {α : ℝ}
    (hrad : IsERadial E (shiftPencil E A (α : ℂ))) {lam : ℝ} (hlam : α < lam)
    (n : ℕ) (x : xOneSpace E (shiftPencil E A (α : ℂ)) 1) :
    (((reducedResolventCLM hrad hlam).restrictScalars ℝ ^ n) x : X) =
      (rightEResolvent E (shiftPencil E A (α : ℂ)) ((lam - α : ℝ) : ℂ) ^ n) (x : X) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp]
    change (((reducedResolventCLM hrad hlam).restrictScalars ℝ ^ n)
      (reducedResolventCLM hrad hlam x) : X) = _
    rw [ih (reducedResolventCLM hrad hlam x), coe_reducedResolventCLM_apply]

/-- **Theorem 3 (`\cite[Theorem 1]{jacob2022solvability}`)**:
Suppose `A : D(A) ⊂ X → Z` is closed, `A - α E` is `E`-radial, and `ran E` is closed. Then:
1. For any `E`-radiality bound constant `K > 0` of `A - α E`, the reduced operator `E₁⁻¹ A₁`
   (with domain `D(A₁) = D(A) ∩ X¹`) generates a complex-linear strongly continuous semigroup `S`
   on `X¹` satisfying `‖S(t)‖ ≤ K e^{α t}` for all `t ≥ 0` (and `S.HasGrowthBound α (max K 1)`).
2. The algebraic restriction `(A - α E)₀` (and hence `A₀`, since `E|_{X⁰} = 0`) is boundedly
   invertible, so any `x₀ ∈ D(A) ∩ X⁰` satisfying `A x₀ = 0` must be `x₀ = 0`. -/
theorem jacob_semigroup_of_shifted_eRadial [CompleteSpace X] [CompleteSpace Z]
    {E : X →L[ℂ] Z} {A : X →ₗ.[ℂ] Z}
    (hcl : A.IsClosed) {α : ℝ} (hrad : IsERadial E (shiftPencil E A (α : ℂ)))
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z)) :
    let G := reducedERadialOp hrad hEclosed
    (∀ {K : ℝ}, 0 < K →
      (∀ (n : ℕ) (s : ℝ), 0 < s →
        ‖rightEResolvent E (shiftPencil E A (α : ℂ)) (s : ℂ) ^ n‖ ≤ K / s ^ n ∧
          ‖leftEResolvent E (shiftPencil E A (α : ℂ)) (s : ℂ) ^ n‖ ≤ K / s ^ n) →
      ∃ (S : TauCeti.Semigroups.StronglyContinuousSemigroup
          (xOneSpace E (shiftPencil E A (α : ℂ)) 1))
        (_ : S.IsComplexLinear),
        S.generator = G.restrictScalars ℝ ∧
        S.HasGrowthBound α (max K 1) ∧
        (∀ t : ℝ, 0 ≤ t → ‖S.realOperator t‖ ≤ K * Real.exp (α * t))) ∧
    (∀ (x₀ : xZeroSpace E (shiftPencil E A (α : ℂ)) 1) (hx₀ : (x₀ : X) ∈ A.domain),
      A ⟨(x₀ : X), hx₀⟩ = 0 → x₀ = 0) := by
  intro G
  let A' := shiftPencil E A (α : ℂ)
  have _ : CompleteSpace (xOneSpace E A' 1) := (isClosed_xOneSpace E A' 1).completeSpace_coe
  have _ : (shiftPencil E A (α : ℂ)).IsClosed := isClosed_shiftPencil hcl (α : ℂ)
  constructor
  · intro K hKpos hbound
    have hM : (1 : ℝ) ≤ max K 1 := le_max_right K 1
    have hresG : ∀ lam : ℝ, α < lam → lam ∈ LinearPMap.resolventSet (G.restrictScalars ℝ) :=
      fun lam hlam ↦ (isResolventAt_reducedERadialOp hrad hEclosed hlam).mem_resolventSet
    have hpowG : ∀ (n : ℕ), 1 ≤ n → ∀ (lam : ℝ), α < lam →
        ‖LinearPMap.resolvent (G.restrictScalars ℝ) lam ^ n‖ ≤ (max K 1) / (lam - α) ^ n := by
      intro n _ lam hlam
      have hμ : 0 < lam - α := sub_pos.mpr hlam
      rw [LinearPMap.resolvent_eq_of_isResolventAt
        (isResolventAt_reducedERadialOp hrad hEclosed hlam)]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
      change ‖(((reducedResolventCLM hrad hlam).restrictScalars ℝ ^ n) x : X)‖ ≤ _
      rw [pow_reducedResolventCLM_coe hrad hlam n x]
      calc ‖(rightEResolvent E A' ((lam - α : ℝ) : ℂ) ^ n) (x : X)‖
          ≤ ‖rightEResolvent E A' ((lam - α : ℝ) : ℂ) ^ n‖ * ‖(x : X)‖ :=
            (rightEResolvent E A' ((lam - α : ℝ) : ℂ) ^ n).le_opNorm (x : X)
        _ ≤ (K / (lam - α) ^ n) * ‖(x : X)‖ :=
            mul_le_mul_of_nonneg_right (hbound n (lam - α) hμ).1 (norm_nonneg (x : X))
        _ ≤ (max K 1 / (lam - α) ^ n) * ‖x‖ := by
            change (K / (lam - α) ^ n) * ‖x‖ ≤ (max K 1 / (lam - α) ^ n) * ‖x‖
            gcongr
            exact le_max_left K 1
    have hdenseG : Dense ((G.restrictScalars ℝ).domain : Set (xOneSpace E A' 1)) := by
      have hdom_eq : ((G.restrictScalars ℝ).domain : Set (xOneSpace E A' 1)) =
          ((aOneOp hrad).domain : Set (xOneSpace E A' 1)) := by
        ext x
        rw [SetLike.mem_coe, SetLike.mem_coe, LinearPMap.mem_restrictScalars_domain,
          mem_aOneOp_domain, mem_shiftPencil_domain]
        exact mem_reducedERadialOp_domain hrad hEclosed x
      rw [hdom_eq]
      exact dense_aOneOp_domain hrad
    obtain ⟨S, hSgen, hSgb⟩ := TauCeti.Semigroups.hilleYosida_generation hM hresG hpowG hdenseG
    have hScplx : S.IsComplexLinear := S.isComplexLinear_of_generator_eq_restrictScalars hSgen
    have hboundK : ∀ t : ℝ, 0 ≤ t → ‖S.realOperator t‖ ≤ K * Real.exp (α * t) := fun t ht ↦ by
      by_cases hnt : Nontrivial (xOneSpace E A' 1)
      · have h1K : 1 ≤ K := by
          have h0 := (hbound 0 1 one_pos).1
          simp only [pow_zero, div_one] at h0
          have hntX : Nontrivial X := by
            obtain ⟨a, b, hab⟩ := hnt
            exact ⟨⟨(a : X), (b : X), fun h ↦ hab (Subtype.ext h)⟩⟩
          have hid : (1 : X →L[ℂ] X) = ContinuousLinearMap.id ℂ X := rfl
          rwa [hid, ContinuousLinearMap.norm_id] at h0
        rw [← max_eq_left h1K]
        exact hSgb.bound t ht
      · have _ : Subsingleton (xOneSpace E A' 1) := not_nontrivial_iff_subsingleton.mp hnt
        have hzero : S.realOperator t = 0 := Subsingleton.elim _ _
        rw [hzero, norm_zero]
        positivity
    exact ⟨S, hScplx, hSgen, hSgb, hboundK⟩
  · intro x₀ hx₀ hAx₀
    have hE0 : E (x₀ : X) = 0 := map_xZeroSpace_eq_zero hrad x₀.2
    have hx₀' : (x₀ : X) ∈ A'.domain := (mem_shiftPencil_domain E A (α : ℂ) _).mpr hx₀
    have hA'0 : aZeroOp hrad ⟨x₀, (mem_aZeroOp_domain hrad x₀).mpr hx₀'⟩ = 0 := by
      apply Subtype.ext
      rw [coe_aZeroOp_apply, Submodule.coe_zero, shiftPencil_apply, hAx₀, hE0, smul_zero,
        sub_zero]
    exact congrArg Subtype.val
      ((aZeroOp_bijective hrad).1 (hA'0.trans (aZeroOp hrad).map_zero.symm))

end ShiftedRadiality

end Papers.arxiv_2611_12721

end
