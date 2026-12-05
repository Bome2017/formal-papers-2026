module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Levchenko, Olesia Zavarzina, "On the
   plasticity of the unit spheres of $\ell_1$, $\ell_{\infty}$, $c$, and Hilbert spaces",
   arXiv:2605.06622, https://arxiv.org/abs/2605.06622. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.QuasiMetric.Plasticity
public import Mathlib.Analysis.Normed.Module.Bases
public import Papers.arxiv_2605_06622.L1ExtremePoints

import Papers.arxiv_2605_06622.L1FiniteComb
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Basis
import TauCeti.Analysis.Normed.Module.Bases.Map

/-!
# Plasticity of the Unit Sphere of $\ell_1$

This module completes the formalization of Section 3 of Maksym Levchenko and Olesia Zavarzina,
*On the plasticity of the unit spheres of $\ell_1$, $\ell_{\infty}$, $c$, and Hilbert spaces*
(`arXiv:2605.06622`), constructing the linear isometry $T_F$ and conjugate map
$I_F = F \circ \tilde{T}_F$, proving Lemma 3.5 ($I_F = \mathrm{id}$ on $S_{\ell_1}$), Corollary 3.1
($\{F^{-1}(e_k)\}_{k \in \mathbb{N}}$ is a Schauder basis of $\ell_1$), and Theorem 3.1
(plasticity of $S_{\ell_1}$), together with a witness that $S_{\ell_1}$ is not totally bounded.

## Main declarations

- `Papers.arxiv_2605_06622.l1BasisLinearIsometry`,
  `Papers.arxiv_2605_06622.l1BasisLinearIsometryEquiv`,
  `Papers.arxiv_2605_06622.symmL1BasisSchauderBasis`: the canonical linear isometric equivalence
  $T_F$ sending $e_k$ to $F^{-1}(e_k)$ and the resulting Schauder basis
  $\{F^{-1}(e_k)\}_{k \in \mathbb{N}}$ of $\ell_1$.
- `Papers.arxiv_2605_06622.l1BasisSphereIsometry`,
  `Papers.arxiv_2605_06622.l1SphereConjMap`, `Papers.arxiv_2605_06622.l1SphereConjMap_eq_self`:
  the sphere restriction $\tilde{T}_F$ and the identity $I_F = F \circ \tilde{T}_F = \mathrm{id}$
  on $S_{\ell_1}$.
- `Papers.arxiv_2605_06622.isometry_of_bijective_nonexpansive_l1Sphere`,
  `Papers.arxiv_2605_06622.isPlastic_l1Sphere`,
  `Papers.arxiv_2605_06622.not_totallyBounded_l1Sphere`: plasticity and non-total-boundedness of
  $S_{\ell_1}$.

## Source correspondence

- `SpheresPlasticity.tex`:
  - `\label{l1}`: Corollary 3.1 (`symmL1BasisSchauderBasis`), operators $T_F$, $\tilde{T}_F$, $I_F$
    (`l1BasisLinearIsometry`, `l1BasisSphereIsometry`, `l1SphereConjMap`), and
    non-total-boundedness of $S_{\ell_1}$ (`not_totallyBounded_l1Sphere`).
  - `\label{l1lem5}`: `l1SphereConjMap_eq_self`.
  - `\label{l1main}`: `isometry_of_bijective_nonexpansive_l1Sphere`, `isPlastic_l1Sphere`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_06622

open Filter Function Set Metric
open scoped ENNReal NNReal Topology

/-! ### Linear Isometry $T_F$, Schauder Basis, Identity $I_F = \mathrm{id}$, and Plasticity -/

private lemma summable_coord_smul_symm_l1BasisSphere
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1}
    (hbij : Function.Bijective F) (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    Summable (fun k : ℕ ↦
      x k • (((Equiv.ofBijective F hbij).symm (l1BasisSphere k) :
        Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) : lp (fun _ : ℕ ↦ ℝ) 1)) := by
  refine Summable.of_norm ?_
  have hnorm_eq :
      (fun k : ℕ ↦ ‖x k • (((Equiv.ofBijective F hbij).symm (l1BasisSphere k) :
        Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) : lp (fun _ : ℕ ↦ ℝ) 1)‖) =
        fun k : ℕ ↦ ‖x k‖ := by
    ext k
    rw [norm_smul, mem_sphere_zero_iff_norm.mp ((Equiv.ofBijective F hbij).symm _).2, mul_one]
  rw [hnorm_eq]
  exact (lp.hasSum_norm_one x).summable

/-- For a non-expansive bijection $F : S_{\ell_1} \to S_{\ell_1}$, the linear isometry
$T_F : \ell_1 \to \ell_1$ sending each standard basis vector $e_k$ to $F^{-1}(e_k)$. -/
noncomputable def l1BasisLinearIsometry
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) :
    lp (fun _ : ℕ ↦ ℝ) 1 →ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 where
  toFun x := ∑' k : ℕ, x k • (((Equiv.ofBijective F hbij).symm (l1BasisSphere k) :
    Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) : lp (fun _ : ℕ ↦ ℝ) 1)
  map_add' x y := by
    have hadd :
        (fun k : ℕ ↦ (x + y) k • (((Equiv.ofBijective F hbij).symm (l1BasisSphere k) :
          Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) : lp (fun _ : ℕ ↦ ℝ) 1)) =
        fun k : ℕ ↦
          x k • (((Equiv.ofBijective F hbij).symm (l1BasisSphere k) :
            Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) : lp (fun _ : ℕ ↦ ℝ) 1) +
          y k • (((Equiv.ofBijective F hbij).symm (l1BasisSphere k) :
            Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) : lp (fun _ : ℕ ↦ ℝ) 1) := by
      ext k
      simp [add_smul]
    rw [hadd]
    exact (summable_coord_smul_symm_l1BasisSphere hbij x).tsum_add
      (summable_coord_smul_symm_l1BasisSphere hbij y)
  map_smul' c x := by
    simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul]
    exact (summable_coord_smul_symm_l1BasisSphere hbij x).tsum_const_smul c
  norm_map' x := by
    have ht1 :
        Tendsto (fun s : Finset ℕ ↦
          ‖∑ k ∈ s, x k • (((Equiv.ofBijective F hbij).symm (l1BasisSphere k) :
            Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) : lp (fun _ : ℕ ↦ ℝ) 1)‖)
          atTop
          (𝓝 ‖∑' k : ℕ, x k • (((Equiv.ofBijective F hbij).symm (l1BasisSphere k) :
            Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) : lp (fun _ : ℕ ↦ ℝ) 1)‖) :=
      (summable_coord_smul_symm_l1BasisSphere hbij x).hasSum.norm
    have ht2 : Tendsto (fun s : Finset ℕ ↦ ∑ k ∈ s, |x k|) atTop (𝓝 ‖x‖) := by
      have hh : HasSum (fun k : ℕ ↦ |x k|) ‖x‖ := by
        simpa only [Real.norm_eq_abs] using lp.hasSum_norm_one x
      exact hh
    have hfun :
        (fun s : Finset ℕ ↦
          ‖∑ k ∈ s, x k • (((Equiv.ofBijective F hbij).symm (l1BasisSphere k) :
            Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) : lp (fun _ : ℕ ↦ ℝ) 1)‖) =
          fun s : Finset ℕ ↦ ∑ k ∈ s, |x k| := by
      ext s
      exact norm_sum_smul_symm_l1BasisSphere hbij hne s x
    rw [hfun] at ht1
    exact tendsto_nhds_unique ht1 ht2

lemma l1BasisLinearIsometry_apply
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    l1BasisLinearIsometry hbij hne x =
      ∑' k : ℕ, x k • (((Equiv.ofBijective F hbij).symm (l1BasisSphere k) :
        Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) : lp (fun _ : ℕ ↦ ℝ) 1) := (rfl)

@[simp, grind =]
lemma l1BasisLinearIsometry_single_one
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) (k : ℕ) :
    l1BasisLinearIsometry hbij hne (lp.single (E := fun _ : ℕ ↦ ℝ) 1 k 1) =
      (((Equiv.ofBijective F hbij).symm (l1BasisSphere k) :
        Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) : lp (fun _ : ℕ ↦ ℝ) 1) := by
  rw [l1BasisLinearIsometry_apply, tsum_eq_single k]
  · simp
  · intro j hjk
    simp [Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hjk]

/-- The restriction $\tilde{T}_F : S_{\ell_1} \to S_{\ell_1}$ of the linear isometry $T_F$ to the
unit sphere $S_{\ell_1}$. -/
noncomputable def l1BasisSphereIsometry
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    (x : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) :
    Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 :=
  ⟨l1BasisLinearIsometry hbij hne x, by
    rw [mem_sphere_zero_iff_norm, LinearIsometry.norm_map, mem_sphere_zero_iff_norm.mp x.2]⟩

lemma l1BasisSphereIsometry_def
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    (x : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) :
    l1BasisSphereIsometry hbij hne x =
      ⟨l1BasisLinearIsometry hbij hne x, by
        rw [mem_sphere_zero_iff_norm, LinearIsometry.norm_map,
          mem_sphere_zero_iff_norm.mp x.2]⟩ := (rfl)

@[simp, grind =]
lemma coe_l1BasisSphereIsometry
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    (x : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) :
    ((l1BasisSphereIsometry hbij hne x : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) :
      lp (fun _ : ℕ ↦ ℝ) 1) = l1BasisLinearIsometry hbij hne x := (rfl)

/-- The sphere restriction $\tilde{T}_F : S_{\ell_1} \to S_{\ell_1}$ is an isometry. -/
theorem isometry_l1BasisSphereIsometry
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) :
    Isometry (l1BasisSphereIsometry hbij hne) :=
  Isometry.of_dist_eq fun x y ↦ by
    rw [Subtype.dist_eq, Subtype.dist_eq, coe_l1BasisSphereIsometry, coe_l1BasisSphereIsometry]
    exact (l1BasisLinearIsometry hbij hne).isometry.dist_eq x y

@[simp]
lemma l1BasisSphereIsometry_l1BasisSphere
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) (k : ℕ) :
    l1BasisSphereIsometry hbij hne (l1BasisSphere k) =
      (Equiv.ofBijective F hbij).symm (l1BasisSphere k) := by
  apply Subtype.ext
  simp

@[simp]
lemma l1BasisSphereIsometry_neg
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    (x : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) :
    l1BasisSphereIsometry hbij hne (-x) = -l1BasisSphereIsometry hbij hne x := by
  apply Subtype.ext
  simp

/-- The composite self-map $I_F = F \circ \tilde{T}_F : S_{\ell_1} \to S_{\ell_1}$ associated with
a non-expansive bijection $F$. -/
noncomputable def l1SphereConjMap
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    (x : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) :
    Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 :=
  F (l1BasisSphereIsometry hbij hne x)

lemma l1SphereConjMap_def
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) :
    l1SphereConjMap hbij hne = fun x ↦ F (l1BasisSphereIsometry hbij hne x) := (rfl)

@[simp, grind =]
lemma l1SphereConjMap_apply
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    (x : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) :
    l1SphereConjMap hbij hne x = F (l1BasisSphereIsometry hbij hne x) := (rfl)

/-- The composite map $I_F = F \circ \tilde{T}_F$ is non-expansive on $S_{\ell_1}$. -/
theorem dist_l1SphereConjMap_le
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    (x y : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) :
    dist (l1SphereConjMap hbij hne x) (l1SphereConjMap hbij hne y) ≤ dist x y :=
  (hne _ _).trans_eq ((isometry_l1BasisSphereIsometry hbij hne).dist_eq x y)

/-- The composite map $I_F = F \circ \tilde{T}_F$ fixes every extreme point of $B_{\ell_1}$. -/
theorem l1SphereConjMap_eq_self_of_mem_extremePoints
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    {x : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1}
    (hx : (x : lp (fun _ : ℕ ↦ ℝ) 1) ∈
      (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1).extremePoints ℝ) :
    l1SphereConjMap hbij hne x = x := by
  rw [extremePoints_closedBall_l1] at hx
  rcases hx with ⟨k, hpos | hneg⟩
  · have hxk : x = l1BasisSphere k := Subtype.ext (hpos.trans (coe_l1BasisSphere k).symm)
    rw [hxk, l1SphereConjMap_apply, l1BasisSphereIsometry_l1BasisSphere]
    exact (Equiv.ofBijective F hbij).apply_symm_apply (l1BasisSphere k)
  · have hxk : x = -l1BasisSphere k :=
      Subtype.ext (hneg.trans (by simp only [coe_neg_sphere, coe_l1BasisSphere]))
    have hsym_neg := (symm_mem_extremePoints_and_neg_of_bijective_nonexpansive_l1Sphere
      hbij hne (l1BasisSphere_mem_extremePoints k)).2
    rw [hxk, l1SphereConjMap_apply, l1BasisSphereIsometry_neg,
      l1BasisSphereIsometry_l1BasisSphere, ← hsym_neg]
    exact (Equiv.ofBijective F hbij).apply_symm_apply (-l1BasisSphere k)

private lemma norm_sub_and_add_single_one_l1 {x : lp (fun _ : ℕ ↦ ℝ) 1} (hx : ‖x‖ = 1) (k : ℕ) :
    ‖x - lp.single (E := fun _ : ℕ ↦ ℝ) 1 k 1‖ = 2 - |x k| - x k ∧
      ‖x + lp.single (E := fun _ : ℕ ↦ ℝ) 1 k 1‖ = 2 - |x k| + x k := by
  have hxk : |x k| ≤ 1 := by
    have h1 := lp.norm_apply_le_norm one_ne_zero x k
    rwa [Real.norm_eq_abs, hx] at h1
  have hle1 : x k - 1 ≤ 0 := by linarith [le_abs_self (x k)]
  have hge1 : 0 ≤ x k - (-1) := by linarith [neg_le_abs (x k)]
  constructor
  · rw [norm_sub_single_l1, hx, abs_of_nonpos hle1]
    ring
  · have hadd :
        x + lp.single (E := fun _ : ℕ ↦ ℝ) 1 k 1 =
          x - lp.single (E := fun _ : ℕ ↦ ℝ) 1 k (-1) := by
      rw [lp.single_neg, sub_neg_eq_add]
    rw [hadd, norm_sub_single_l1, hx, abs_of_nonneg hge1]
    ring

/-- For every non-expansive bijection $F : S_{\ell_1} \to S_{\ell_1}$, the map
$I_F = F \circ \tilde{T}_F$ equals the identity on all of $S_{\ell_1}$. -/
theorem l1SphereConjMap_eq_self
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    (x : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) :
    l1SphereConjMap hbij hne x = x := by
  let y := l1SphereConjMap hbij hne x
  have hx_norm : ‖(x : lp (fun _ : ℕ ↦ ℝ) 1)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hy_norm : ‖(y : lp (fun _ : ℕ ↦ ℝ) 1)‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
  have hdist_pos : ∀ k : ℕ,
      ‖(y : lp (fun _ : ℕ ↦ ℝ) 1) - lp.single (E := fun _ : ℕ ↦ ℝ) 1 k 1‖ ≤
        ‖(x : lp (fun _ : ℕ ↦ ℝ) 1) - lp.single (E := fun _ : ℕ ↦ ℝ) 1 k 1‖ := fun k ↦ by
    have hfix : l1SphereConjMap hbij hne (l1BasisSphere k) = l1BasisSphere k :=
      l1SphereConjMap_eq_self_of_mem_extremePoints hbij hne (l1BasisSphere_mem_extremePoints k)
    have h1 := dist_l1SphereConjMap_le hbij hne x (l1BasisSphere k)
    rwa [hfix, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
      coe_l1BasisSphere] at h1
  have hdist_neg : ∀ k : ℕ,
      ‖(y : lp (fun _ : ℕ ↦ ℝ) 1) + lp.single (E := fun _ : ℕ ↦ ℝ) 1 k 1‖ ≤
        ‖(x : lp (fun _ : ℕ ↦ ℝ) 1) + lp.single (E := fun _ : ℕ ↦ ℝ) 1 k 1‖ := fun k ↦ by
    have hmem_neg : ((-l1BasisSphere k : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) :
        lp (fun _ : ℕ ↦ ℝ) 1) ∈
          (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1).extremePoints ℝ := by
      rw [extremePoints_closedBall_l1]
      exact ⟨k, Or.inr (by simp only [coe_neg_sphere, coe_l1BasisSphere])⟩
    have hfix : l1SphereConjMap hbij hne (-l1BasisSphere k) = -l1BasisSphere k :=
      l1SphereConjMap_eq_self_of_mem_extremePoints hbij hne hmem_neg
    have h1 := dist_l1SphereConjMap_le hbij hne x (-l1BasisSphere k)
    rwa [hfix, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
      coe_neg_sphere, coe_l1BasisSphere, sub_neg_eq_add, sub_neg_eq_add] at h1
  have habs_le : ∀ k : ℕ,
      |(x : lp (fun _ : ℕ ↦ ℝ) 1) k| ≤ |(y : lp (fun _ : ℕ ↦ ℝ) 1) k| := fun k ↦ by
    obtain ⟨hx1, hx2⟩ := norm_sub_and_add_single_one_l1 hx_norm k
    obtain ⟨hy1, hy2⟩ := norm_sub_and_add_single_one_l1 hy_norm k
    linarith [hdist_pos k, hdist_neg k]
  have hsum_x : HasSum (fun k : ℕ ↦ |(x : lp (fun _ : ℕ ↦ ℝ) 1) k|) 1 := by
    simpa only [Real.norm_eq_abs, hx_norm] using lp.hasSum_norm_one (x : lp (fun _ : ℕ ↦ ℝ) 1)
  have hsum_y : HasSum (fun k : ℕ ↦ |(y : lp (fun _ : ℕ ↦ ℝ) 1) k|) 1 := by
    simpa only [Real.norm_eq_abs, hy_norm] using lp.hasSum_norm_one (y : lp (fun _ : ℕ ↦ ℝ) 1)
  have hsum_diff :
      HasSum (fun k : ℕ ↦ |(y : lp (fun _ : ℕ ↦ ℝ) 1) k| - |(x : lp (fun _ : ℕ ↦ ℝ) 1) k|) 0 := by
    simpa only [sub_self] using hsum_y.sub hsum_x
  have habs_eq : ∀ k : ℕ,
      |(y : lp (fun _ : ℕ ↦ ℝ) 1) k| = |(x : lp (fun _ : ℕ ↦ ℝ) 1) k| := fun k ↦ by
    have hnonneg : ∀ j : ℕ,
        0 ≤ |(y : lp (fun _ : ℕ ↦ ℝ) 1) j| - |(x : lp (fun _ : ℕ ↦ ℝ) 1) j| :=
      fun j ↦ sub_nonneg.mpr (habs_le j)
    have hzero_fun := (hasSum_zero_iff_of_nonneg hnonneg).mp hsum_diff
    exact sub_eq_zero.mp (congrFun hzero_fun k)
  apply Subtype.ext
  ext k
  obtain ⟨hx1, hx2⟩ := norm_sub_and_add_single_one_l1 hx_norm k
  obtain ⟨hy1, hy2⟩ := norm_sub_and_add_single_one_l1 hy_norm k
  linarith [hdist_pos k, hdist_neg k, habs_eq k]

/-- For every non-expansive bijection $F : S_{\ell_1} \to S_{\ell_1}$, the composite map
$I_F = F \circ \tilde{T}_F$ is bijective on $S_{\ell_1}$. -/
theorem bijective_l1SphereConjMap
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) :
    Function.Bijective (l1SphereConjMap hbij hne) := by
  have heq : l1SphereConjMap hbij hne = id := funext (l1SphereConjMap_eq_self hbij hne)
  rw [heq]
  exact Function.bijective_id

private lemma l1BasisSphereIsometry_apply_F
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    (x : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) :
    l1BasisSphereIsometry hbij hne (F x) = x :=
  hbij.injective (l1SphereConjMap_eq_self hbij hne (F x))

private lemma surjective_l1BasisLinearIsometry
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) :
    Function.Surjective (l1BasisLinearIsometry hbij hne) := by
  intro y
  by_cases hy0 : y = 0
  · exact ⟨0, by rw [hy0, map_zero]⟩
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    let w : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 :=
      ⟨‖y‖⁻¹ • y, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hy_pos), inv_mul_cancel₀ hy_pos.ne']⟩
    refine ⟨‖y‖ • (F w : lp (fun _ : ℕ ↦ ℝ) 1), ?_⟩
    rw [map_smul]
    have hTF : l1BasisLinearIsometry hbij hne (F w) = w :=
      congrArg Subtype.val (l1BasisSphereIsometry_apply_F hbij hne w)
    rw [hTF]
    change ‖y‖ • (‖y‖⁻¹ • y) = y
    rw [smul_smul, mul_inv_cancel₀ hy_pos.ne', one_smul]

/-- For a non-expansive bijection $F : S_{\ell_1} \to S_{\ell_1}$, $T_F$ is a surjective linear
isometric equivalence $\ell_1 \simeq_{\mathrm{li}} \ell_1$ sending $e_k$ to $F^{-1}(e_k)$. -/
noncomputable def l1BasisLinearIsometryEquiv
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) :
    lp (fun _ : ℕ ↦ ℝ) 1 ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
  LinearIsometryEquiv.ofSurjective (l1BasisLinearIsometry hbij hne)
    (surjective_l1BasisLinearIsometry hbij hne)

@[simp, grind =]
lemma l1BasisLinearIsometryEquiv_apply
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    l1BasisLinearIsometryEquiv hbij hne x = l1BasisLinearIsometry hbij hne x := by
  rw [l1BasisLinearIsometryEquiv, LinearIsometryEquiv.coe_ofSurjective]

/-- If $F : S_{\ell_1} \to S_{\ell_1}$ is a non-expansive bijection, then $\{F^{-1}(e_k)\}_{k \in
\mathbb{N}}$ forms a Schauder basis of $\ell_1$. -/
noncomputable def symmL1BasisSchauderBasis
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) :
    SchauderBasis ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
  ((lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := 1) ENNReal.one_ne_top).toSchauderBasis).map
    (l1BasisLinearIsometryEquiv hbij hne).toContinuousLinearEquiv

@[simp, grind =]
lemma symmL1BasisSchauderBasis_apply
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) (k : ℕ) :
    symmL1BasisSchauderBasis hbij hne k =
      (((Equiv.ofBijective F hbij).symm (l1BasisSphere k) :
        Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) : lp (fun _ : ℕ ↦ ℝ) 1) := by
  rw [symmL1BasisSchauderBasis, GeneralSchauderBasis.map_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    UnconditionalSchauderBasis.coe_toSchauderBasis, lp.unconditionalBasis_apply,
    l1BasisLinearIsometryEquiv_apply, l1BasisLinearIsometry_single_one]

/-- Every non-expansive bijection $F : S_{\ell_1} \to S_{\ell_1}$ is an isometry. -/
theorem isometry_of_bijective_nonexpansive_l1Sphere
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) :
    Isometry F :=
  Isometry.of_dist_eq fun x y ↦ by
    calc dist (F x) (F y)
        = dist (l1BasisSphereIsometry hbij hne (F x))
            (l1BasisSphereIsometry hbij hne (F y)) :=
          ((isometry_l1BasisSphereIsometry hbij hne).dist_eq (F x) (F y)).symm
      _ = dist x y := by
          rw [l1BasisSphereIsometry_apply_F hbij hne x, l1BasisSphereIsometry_apply_F hbij hne y]

/-- The unit sphere $S_{\ell_1}$ of $\ell_1$ is expand-contract plastic. -/
theorem isPlastic_l1Sphere :
    PaperLib.Metric.IsPlastic (Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) := by
  rw [PaperLib.Metric.isPlastic_iff]
  intro F hbij hne x y
  exact (isometry_of_bijective_nonexpansive_l1Sphere hbij hne).dist_eq x y

/-- The unit sphere $S_{\ell_1}$ of $\ell_1$ is not totally bounded, since distinct standard
coordinate vectors lie at pairwise distance $2$. -/
theorem not_totallyBounded_l1Sphere :
    ¬ TotallyBounded (Set.univ : Set (Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1)) := by
  intro htb
  obtain ⟨t, htfin, htcov⟩ := Metric.totallyBounded_iff.mp htb 1 zero_lt_one
  have hmem : ∀ k : ℕ, ∃ z ∈ t, l1BasisSphere k ∈ Metric.ball z 1 := fun k ↦ by
    simpa only [Set.mem_iUnion, exists_prop] using htcov (Set.mem_univ (l1BasisSphere k))
  let center : ℕ → ↥t := fun k ↦
    ⟨Classical.choose (hmem k), (Classical.choose_spec (hmem k)).1⟩
  have hdist_lt : ∀ k : ℕ, dist (l1BasisSphere k) (center k).1 < 1 := fun k ↦
    (Classical.choose_spec (hmem k)).2
  have _ : Finite ↥t := htfin
  obtain ⟨j, k, hjk, hcenter⟩ := Finite.exists_ne_map_eq_of_infinite center
  have hlt2 : dist (l1BasisSphere j) (l1BasisSphere k) < 2 := by
    have h1 : dist (l1BasisSphere j) (center k).1 < 1 := by
      rw [← congrArg Subtype.val hcenter]
      exact hdist_lt j
    have h2 : dist (center k).1 (l1BasisSphere k) < 1 := by
      rw [dist_comm]
      exact hdist_lt k
    linarith [dist_triangle (l1BasisSphere j) (center k).1 (l1BasisSphere k)]
  have heq2 : dist (l1BasisSphere j) (l1BasisSphere k) = 2 := by
    rw [Subtype.dist_eq, dist_eq_norm, coe_l1BasisSphere, coe_l1BasisSphere,
      norm_sub_single_l1, lp.norm_single zero_lt_one, Real.norm_eq_abs, abs_one,
      lp.single_apply_ne 1 j 1 hjk.symm]
    norm_num
  linarith

end Papers.arxiv_2605_06622
