module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter V Dovbush, Steven G Krantz, "A
   Canonical Characterization of Normal Functions", arXiv:2601.20603,
   https://arxiv.org/abs/2601.20603. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CoronaCauchyBeltrami.MeasurableRiemann.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Lipschitz

import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import PaperLib.Analysis.SeveralComplexVariables.Marty
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Spherical Chordal Metric, Convex Lipschitz Criterion, and Normal Families

This module develops foundational metric and normal-family results for `arXiv:2601.20603`
(`separate-normality.tex`):

1. **Exact spherical chordal distance formulas**: explicit formulas for
   `Complex.sphericalChordalDist` between finite complex points and with `∞`, together with the
   global diameter bound `≤ 2` and the Euclidean upper bound `≤ 2 * ‖z₁ - z₂‖`.
2. **Convex-domain Lipschitz characterization**: global Lipschitz bounds on convex subsets of real
   normed spaces from local linear bounds and from bounded local quotient `Filter.limsup`.
3. **Montel and spherical normal families**: `TendstoLocallyUniformlyToInftyOn`,
   `IsMontelNormalOn`, `IsMontelNormalAt`, `IsSphericalNormalOn`, compact
   spherical convergence bridges, and the equivalence
   `isMontelNormalOn_iff_isSphericalNormalOn` for holomorphic families on connected open
   domains in finite-dimensional complex normed spaces.

## Main declarations

- `sphericalChordalDist_coe_coe`, `sphericalChordalDist_coe_infty`,
  `sphericalChordalDist_infty_coe`, `sphericalChordalDist_le_two`,
  `sphericalChordalDist_coe_le_two_mul_norm_sub`.
- `dist_le_of_convex_forall_locally_le`,
  `lipschitzOnWith_of_convex_forall_locally_le`,
  `lipschitzOnWith_iff_convex_limsup_le`.
- `TendstoLocallyUniformlyToInftyOn`, `IsMontelNormalOn`,
  `IsMontelNormalAt`, `IsSphericalNormalOn`.
- `tendstoLocallyUniformlyToInftyOn_iff_spherical`,
  `tendstoLocallyUniformlyOn_iff_spherical`,
  `isMontelNormalOn_iff_isSphericalNormalOn`.

## Source correspondence

Corresponds to `separate-normality.tex` (`arXiv:2601.20603v2`,
Section 1):

- `lines 84–86` (Montel normality in `Ω` and at `z₀`): `TendstoLocallyUniformlyToInftyOn`,
  `IsMontelNormalOn`, `IsMontelNormalAt`.
- Supporting spherical metric, convex Lipschitz characterization, and normality in `C(U, ℂ_∞)`
  underlying Theorems 1.1 and 1.3 (`lines 99–155`, Remark 1.2 `lines 108–111`):
  `sphericalChordalDist_coe_coe`, `sphericalChordalDist_coe_infty`,
  `sphericalChordalDist_infty_coe`, `sphericalChordalDist_le_two`,
  `sphericalChordalDist_coe_le_two_mul_norm_sub`, `dist_le_of_convex_forall_locally_le`,
  `lipschitzOnWith_of_convex_forall_locally_le`, `lipschitzOnWith_iff_convex_limsup_le`,
  `IsSphericalNormalOn`, `tendstoLocallyUniformlyToInftyOn_iff_spherical`,
  `tendstoLocallyUniformlyOn_iff_spherical`, `isMontelNormalOn_iff_isSphericalNormalOn`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_20603

open Complex

open Filter Metric OnePoint Set
open scoped Topology

section SphericalChordalMetric

/-- Exact spherical chordal distance formula between two finite complex numbers `z₁, z₂ : ℂ`. -/
theorem sphericalChordalDist_coe_coe (z₁ z₂ : ℂ) :
    sphericalChordalDist (z₁ : OnePoint ℂ) (z₂ : OnePoint ℂ) =
      2 * ‖z₁ - z₂‖ / Real.sqrt ((1 + ‖z₁‖ ^ 2) * (1 + ‖z₂‖ ^ 2)) := by
  rw [sphericalChordalDist_apply, Subtype.dist_eq, OnePoint.coe_homeomorphSphere,
    OnePoint.coe_homeomorphSphere, EuclideanSpace.dist_eq]
  have hs₁ : 0 < 1 + Complex.normSq z₁ := by linarith [Complex.normSq_nonneg z₁]
  have hs₂ : 0 < 1 + Complex.normSq z₂ := by linarith [Complex.normSq_nonneg z₂]
  have hsum :
      ∑ i : Fin 3,
          dist ((WithLp.toLp 2 (OnePoint.sphereCoords (z₁ : OnePoint ℂ))) i)
            ((WithLp.toLp 2 (OnePoint.sphereCoords (z₂ : OnePoint ℂ))) i) ^ 2 =
        4 * ‖z₁ - z₂‖ ^ 2 / ((1 + ‖z₁‖ ^ 2) * (1 + ‖z₂‖ ^ 2)) := by
    simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs, OnePoint.sphereCoords_coe,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hns₁ : Complex.normSq z₁ = z₁.re * z₁.re + z₁.im * z₁.im := rfl
    have hns₂ : Complex.normSq z₂ = z₂.re * z₂.re + z₂.im * z₂.im := rfl
    have hnw₁ : ‖z₁‖ ^ 2 = Complex.normSq z₁ := (Complex.normSq_eq_norm_sq z₁).symm
    have hnw₂ : ‖z₂‖ ^ 2 = Complex.normSq z₂ := (Complex.normSq_eq_norm_sq z₂).symm
    have hdiff : ‖z₁ - z₂‖ ^ 2 = (z₁.re - z₂.re) ^ 2 + (z₁.im - z₂.im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]
    rw [hdiff, hnw₁, hnw₂]
    rw [hns₁] at hs₁ ⊢
    rw [hns₂] at hs₂ ⊢
    field_simp [hs₁.ne', hs₂.ne']
    ring
  rw [hsum, Real.sqrt_div (by positivity),
    show (4 : ℝ) * ‖z₁ - z₂‖ ^ 2 = (2 * ‖z₁ - z₂‖) ^ 2 by ring, Real.sqrt_sq (by positivity)]

/-- Exact spherical chordal distance formula between a finite point `z : ℂ` and `∞`. -/
theorem sphericalChordalDist_coe_infty (z : ℂ) :
    sphericalChordalDist (z : OnePoint ℂ) ∞ = 2 / Real.sqrt (1 + ‖z‖ ^ 2) := by
  rw [sphericalChordalDist_apply, Subtype.dist_eq, OnePoint.coe_homeomorphSphere,
    OnePoint.coe_homeomorphSphere, EuclideanSpace.dist_eq]
  have hs : 0 < 1 + Complex.normSq z := by linarith [Complex.normSq_nonneg z]
  have hsum :
      ∑ i : Fin 3,
          dist ((WithLp.toLp 2 (OnePoint.sphereCoords (z : OnePoint ℂ))) i)
            ((WithLp.toLp 2 (OnePoint.sphereCoords (∞ : OnePoint ℂ))) i) ^ 2 =
        4 / (1 + ‖z‖ ^ 2) := by
    simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs, OnePoint.sphereCoords_coe,
      OnePoint.sphereCoords_infty, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have hns : Complex.normSq z = z.re * z.re + z.im * z.im := rfl
    have hnw : ‖z‖ ^ 2 = Complex.normSq z := (Complex.normSq_eq_norm_sq z).symm
    rw [hnw]
    rw [hns] at hs ⊢
    field_simp [hs.ne']
    ring
  rw [hsum, Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- Exact spherical chordal distance formula between `∞` and a finite point `z : ℂ`. -/
theorem sphericalChordalDist_infty_coe (z : ℂ) :
    sphericalChordalDist ∞ (z : OnePoint ℂ) = 2 / Real.sqrt (1 + ‖z‖ ^ 2) := by
  rw [sphericalChordalDist_comm, sphericalChordalDist_coe_infty]

/-- The spherical chordal distance between any two points of `OnePoint ℂ` is at most `2`. -/
theorem sphericalChordalDist_le_two (p q : OnePoint ℂ) : sphericalChordalDist p q ≤ 2 := by
  rw [sphericalChordalDist_apply, Subtype.dist_eq]
  have hp : dist (OnePoint.homeomorphSphere p : EuclideanSpace ℝ (Fin 3)) 0 = 1 := by
    rw [dist_zero_right]
    exact mem_sphere_zero_iff_norm.mp (OnePoint.homeomorphSphere p).2
  have hq : dist (0 : EuclideanSpace ℝ (Fin 3)) (OnePoint.homeomorphSphere q) = 1 := by
    rw [dist_zero_left]
    exact mem_sphere_zero_iff_norm.mp (OnePoint.homeomorphSphere q).2
  calc
    dist (OnePoint.homeomorphSphere p : EuclideanSpace ℝ (Fin 3))
        (OnePoint.homeomorphSphere q)
      ≤ dist (OnePoint.homeomorphSphere p : EuclideanSpace ℝ (Fin 3)) 0 +
          dist (0 : EuclideanSpace ℝ (Fin 3)) (OnePoint.homeomorphSphere q) :=
        dist_triangle _ 0 _
    _ = 2 := by rw [hp, hq]; norm_num

/-- The spherical chordal distance on finite points is bounded above by `2 * ‖z₁ - z₂‖`. -/
theorem sphericalChordalDist_coe_le_two_mul_norm_sub (z₁ z₂ : ℂ) :
    sphericalChordalDist (z₁ : OnePoint ℂ) (z₂ : OnePoint ℂ) ≤ 2 * ‖z₁ - z₂‖ := by
  rw [sphericalChordalDist_coe_coe]
  have h1 : 1 ≤ 1 + ‖z₁‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  have h2 : 1 ≤ 1 + ‖z₂‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  have hsqrt : 1 ≤ Real.sqrt ((1 + ‖z₁‖ ^ 2) * (1 + ‖z₂‖ ^ 2)) :=
    Real.le_sqrt_of_sq_le (by simpa using one_le_mul_of_one_le_of_one_le h1 h2)
  exact div_le_self (by positivity) hsqrt

end SphericalChordalMetric

section ConvexLipschitz

/-- Global Lipschitz bound on a convex subset `X` of a real normed space from local bounds
`dist (f x) (f z) ≤ μ * dist x z` for every `μ > M` and `x ∈ X`. -/
theorem dist_le_of_convex_forall_locally_le {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace Y]
    {X : Set E} (hX : Convex ℝ X) {f : E → Y} {M : ℝ}
    (hf : ∀ μ > M, ∀ x ∈ X, ∀ᶠ z in 𝓝[X] x, dist (f x) (f z) ≤ μ * dist x z)
    {a b : E} (ha : a ∈ X) (hb : b ∈ X) :
    dist (f a) (f b) ≤ M * dist a b := by
  have hcont : ∀ x ∈ X, ContinuousWithinAt f X x := by
    intro x hx
    have ht : Tendsto (fun z ↦ (M + 1) * dist x z) (𝓝[X] x) (𝓝 0) := by
      have h0 : (M + 1) * dist x x = 0 := by simp
      exact h0 ▸ ((continuous_const.dist continuous_id).continuousWithinAt.tendsto.const_mul
        (M + 1))
    have hdist0 : Tendsto (fun z ↦ dist (f z) (f x)) (𝓝[X] x) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
        (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
      filter_upwards [hf (M + 1) (lt_add_one M) x hx] with z hz
      rwa [dist_comm]
    exact tendsto_iff_dist_tendsto_zero.mpr hdist0
  have hmu : ∀ μ > M, dist (f a) (f b) ≤ μ * dist a b := by
    intro μ hμ
    let γ : ℝ → E := fun t ↦ a + t • (b - a)
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ X := by
      intro t ht
      have heq : γ t = (1 - t) • a + t • b := by simp only [γ]; module
      rw [heq]
      exact hX ha hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hγ_dist : ∀ s t : ℝ, dist (γ s) (γ t) = |s - t| * dist a b := by
      intro s t
      rw [dist_eq_norm, show γ s - γ t = (s - t) • (b - a) by simp only [γ]; module,
        norm_smul, Real.norm_eq_abs, dist_eq_norm, norm_sub_rev]
    let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | dist (f a) (f (γ t)) ≤ μ * t * dist a b}
    have h0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by simp [γ]⟩
    have hS_ne : S.Nonempty := ⟨0, h0⟩
    have hS_bdd : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩
    let τ : ℝ := sSup S
    have hτ_Icc : τ ∈ Icc (0 : ℝ) 1 :=
      ⟨le_csSup hS_bdd h0, csSup_le hS_ne (by intro t ht; exact ht.1.2)⟩
    have hτ_mem : τ ∈ S := by
      refine ⟨hτ_Icc, ?_⟩
      have hne_bot : (𝓝[S] τ).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (csSup_mem_closure hS_ne hS_bdd)
      have hmaps : MapsTo γ S X := fun t ht ↦ hγ_mem t ht.1
      have htend_γ : Tendsto γ (𝓝[S] τ) (𝓝[X] (γ τ)) :=
        hγ_cont.continuousWithinAt.tendsto_nhdsWithin hmaps
      have htend_f : Tendsto (fun t ↦ f (γ t)) (𝓝[S] τ) (𝓝 (f (γ τ))) :=
        (hcont (γ τ) (hγ_mem τ hτ_Icc)).tendsto.comp htend_γ
      have htend_lhs :
          Tendsto (fun t ↦ dist (f a) (f (γ t))) (𝓝[S] τ) (𝓝 (dist (f a) (f (γ τ)))) :=
        ((continuous_const.dist continuous_id).tendsto _).comp htend_f
      have htend_rhs : Tendsto (fun t ↦ μ * t * dist a b) (𝓝[S] τ) (𝓝 (μ * τ * dist a b)) :=
        (((continuous_const.mul continuous_id).mul continuous_const).continuousWithinAt.tendsto)
      exact le_of_tendsto_of_tendsto htend_lhs htend_rhs
        (eventually_nhdsWithin_of_forall (by intro t ht; exact ht.2))
    have hτ_eq_one : τ = 1 := by
      refine le_antisymm hτ_Icc.2 (not_lt.mp fun hτ_lt ↦ ?_)
      have hne_bot : (𝓝[Ioo τ 1] τ).NeBot := by
        refine mem_closure_iff_nhdsWithin_neBot.mp ?_
        rw [closure_Ioo hτ_lt.ne]
        exact left_mem_Icc.mpr hτ_lt.le
      have hIoo_sub : Ioo τ 1 ⊆ Icc (0 : ℝ) 1 :=
        fun t ht ↦ ⟨hτ_Icc.1.trans ht.1.le, ht.2.le⟩
      have htend_γ : Tendsto γ (𝓝[Ioo τ 1] τ) (𝓝[X] (γ τ)) :=
        hγ_cont.continuousWithinAt.tendsto_nhdsWithin fun t ht ↦ hγ_mem t (hIoo_sub ht)
      have hev_dist : ∀ᶠ t in 𝓝[Ioo τ 1] τ, dist (f (γ τ)) (f (γ t)) ≤ μ * dist (γ τ) (γ t) :=
        htend_γ.eventually (hf μ hμ (γ τ) (hγ_mem τ hτ_Icc))
      obtain ⟨t, ht_dist, ht_Ioo⟩ := (hev_dist.and self_mem_nhdsWithin).exists
      have hdist_eq : dist (γ τ) (γ t) = (t - τ) * dist a b := by
        rw [hγ_dist, abs_sub_comm, abs_of_pos (sub_pos.mpr ht_Ioo.1)]
      have ht_S : t ∈ S := by
        refine ⟨hIoo_sub ht_Ioo, ?_⟩
        calc
          dist (f a) (f (γ t))
            ≤ dist (f a) (f (γ τ)) + dist (f (γ τ)) (f (γ t)) := dist_triangle _ _ _
          _ ≤ μ * τ * dist a b + μ * ((t - τ) * dist a b) :=
              add_le_add hτ_mem.2 (ht_dist.trans_eq (by rw [hdist_eq]))
          _ = μ * t * dist a b := by ring
      exact ht_Ioo.1.not_ge (le_csSup hS_bdd ht_S)
    have h1_mem : (1 : ℝ) ∈ S := hτ_eq_one ▸ hτ_mem
    simpa [γ] using h1_mem.2
  have hlim :
      Tendsto (fun n : ℕ ↦ (M + 1 / ((n : ℝ) + 1)) * dist a b) atTop (𝓝 (M * dist a b)) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using ((tendsto_const_nhds.add h0).mul_const (dist a b))
  refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ hmu (M + 1 / ((n : ℝ) + 1)) ?_)
  linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]

/-- A map on a convex subset `X` of a real normed space is `M`-Lipschitz on `X` (`0 ≤ M`) if for
every `μ > M` and `x ∈ X`, `dist (f x) (f z) ≤ μ * dist x z` holds eventually in `𝓝[X] x`. -/
theorem lipschitzOnWith_of_convex_forall_locally_le {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace Y]
    {X : Set E} (hX : Convex ℝ X) {f : E → Y} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ μ > M, ∀ x ∈ X, ∀ᶠ z in 𝓝[X] x, dist (f x) (f z) ≤ μ * dist x z) :
    LipschitzOnWith M.toNNReal f X := by
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
  rw [Real.coe_toNNReal M hM]
  exact dist_le_of_convex_forall_locally_le hX hf ha hb

/-- On a convex subset `X` of a real normed space, `f` is `M`-Lipschitz on `X` (`0 ≤ M`) if and
only if at every `x ∈ X` the quotient `dist (f x) (f z) / dist x z` is eventually bounded above
along `𝓝[X \ {x}] x` and has `Filter.limsup` at most `M`. -/
theorem lipschitzOnWith_iff_convex_limsup_le {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace Y]
    {X : Set E} (hX : Convex ℝ X) {f : E → Y} {M : ℝ} (hM : 0 ≤ M) :
    LipschitzOnWith M.toNNReal f X ↔
      ∀ x ∈ X,
        IsBoundedUnder (· ≤ ·) (𝓝[X \ {x}] x) (fun z ↦ dist (f x) (f z) / dist x z) ∧
        limsup (fun z ↦ dist (f x) (f z) / dist x z) (𝓝[X \ {x}] x) ≤ M := by
  constructor
  · intro hf x hx
    have hev : ∀ᶠ z in 𝓝[X \ {x}] x, dist (f x) (f z) / dist x z ≤ M := by
      refine eventually_nhdsWithin_of_forall fun z hz ↦ ?_
      have hzx : z ≠ x := fun h ↦ hz.2 (mem_singleton_iff.mpr h)
      have hdist_pos : 0 < dist x z := dist_pos.mpr hzx.symm
      have hlip := hf.dist_le_mul x hx z hz.1
      rw [Real.coe_toNNReal M hM] at hlip
      exact (div_le_iff₀ hdist_pos).mpr hlip
    refine ⟨⟨M, hev⟩, ?_⟩
    rcases eq_or_neBot (𝓝[X \ {x}] x) with hbot | _
    · simpa [hbot, limsup, limsSup] using hM
    · have hcobdd :
          IsCoboundedUnder (· ≤ ·) (𝓝[X \ {x}] x) (fun z ↦ dist (f x) (f z) / dist x z) :=
        isCoboundedUnder_le_of_le (𝓝[X \ {x}] x) fun _ ↦ div_nonneg dist_nonneg dist_nonneg
      exact limsup_le_of_le hcobdd hev
  · intro h
    refine lipschitzOnWith_of_convex_forall_locally_le hX hM fun μ hμ x hx ↦ ?_
    obtain ⟨hbdd, hlim⟩ := h x hx
    have hlt : ∀ᶠ z in 𝓝[X \ {x}] x, dist (f x) (f z) / dist x z < μ :=
      eventually_lt_of_limsup_lt (hlim.trans_lt hμ) hbdd
    rw [eventually_nhdsWithin_iff] at hlt ⊢
    filter_upwards [hlt] with z hz hzX
    by_cases hzx : z = x
    · subst hzx; simp
    · have hdist_pos : 0 < dist x z := dist_pos.mpr (Ne.symm hzx)
      exact ((div_lt_iff₀ hdist_pos).mp (hz ⟨hzX, hzx⟩)).le

end ConvexLipschitz

section NormalFamilies

/-- A sequence `g : ℕ → E → ℂ` diverges locally uniformly to `∞` on `Ω` if on every compact
`K ⊆ Ω` and for every `M : ℝ`, eventually `M ≤ ‖g k z‖` for all `z ∈ K`. -/
def TendstoLocallyUniformlyToInftyOn {E : Type*} [TopologicalSpace E]
    (g : ℕ → E → ℂ) (Ω : Set E) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → ∀ M : ℝ, ∀ᶠ k in Filter.atTop, ∀ z ∈ K, M ≤ ‖g k z‖

/-- Definitional unfolding of `TendstoLocallyUniformlyToInftyOn`. -/
lemma tendstoLocallyUniformlyToInftyOn_def {E : Type*} [TopologicalSpace E]
    (g : ℕ → E → ℂ) (Ω : Set E) :
    TendstoLocallyUniformlyToInftyOn g Ω =
      ∀ K ⊆ Ω, IsCompact K → ∀ M : ℝ, ∀ᶠ k in Filter.atTop, ∀ z ∈ K, M ≤ ‖g k z‖ := rfl

/-- Characterization of `TendstoLocallyUniformlyToInftyOn`. -/
@[simp, grind =]
lemma tendstoLocallyUniformlyToInftyOn_iff {E : Type*} [TopologicalSpace E]
    {g : ℕ → E → ℂ} {Ω : Set E} :
    TendstoLocallyUniformlyToInftyOn g Ω ↔
      ∀ K ⊆ Ω, IsCompact K → ∀ M : ℝ, ∀ᶠ k in Filter.atTop, ∀ z ∈ K, M ≤ ‖g k z‖ := Iff.rfl

/-- Locally uniform divergence to `∞` restricts to subsets `V ⊆ Ω`. -/
theorem TendstoLocallyUniformlyToInftyOn.mono {E : Type*} [TopologicalSpace E]
    {g : ℕ → E → ℂ} {Ω V : Set E} (hg : TendstoLocallyUniformlyToInftyOn g Ω) (hVU : V ⊆ Ω) :
    TendstoLocallyUniformlyToInftyOn g V :=
  fun K hKV hK M ↦ hg K (hKV.trans hVU) hK M

/-- Locally uniform divergence to `∞` is preserved along strictly increasing subsequences. -/
theorem TendstoLocallyUniformlyToInftyOn.comp_strictMono {E : Type*} [TopologicalSpace E]
    {g : ℕ → E → ℂ} {Ω : Set E} (hg : TendstoLocallyUniformlyToInftyOn g Ω)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    TendstoLocallyUniformlyToInftyOn (fun k ↦ g (φ k)) Ω :=
  fun K hKΩ hK M ↦ hφ.tendsto_atTop.eventually (hg K hKΩ hK M)

/-- A family `ℱ` of maps `E → ℂ` is normal on `Ω` in the sense of Montel if every sequence in `ℱ`
has a subsequence converging locally uniformly on `Ω` to a complex-differentiable function on `Ω`,
or diverging locally uniformly to `∞` on `Ω`. -/
def IsMontelNormalOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ℱ : Set (E → ℂ)) (Ω : Set E) : Prop :=
  ∀ f : ℕ → E → ℂ, (∀ n, f n ∈ ℱ) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ g : E → ℂ, DifferentiableOn ℂ g Ω ∧
          TendstoLocallyUniformlyOn (fun k ↦ f (φ k)) g Filter.atTop Ω) ∨
        TendstoLocallyUniformlyToInftyOn (fun k ↦ f (φ k)) Ω)

/-- Definitional unfolding of `IsMontelNormalOn`. -/
lemma isMontelNormalOn_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ℱ : Set (E → ℂ)) (Ω : Set E) :
    IsMontelNormalOn ℱ Ω = ∀ f : ℕ → E → ℂ, (∀ n, f n ∈ ℱ) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ((∃ g : E → ℂ, DifferentiableOn ℂ g Ω ∧
            TendstoLocallyUniformlyOn (fun k ↦ f (φ k)) g Filter.atTop Ω) ∨
          TendstoLocallyUniformlyToInftyOn (fun k ↦ f (φ k)) Ω) := rfl

/-- Characterization of `IsMontelNormalOn`. -/
@[simp, grind =]
lemma isMontelNormalOn_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ℱ : Set (E → ℂ)} {Ω : Set E} :
    IsMontelNormalOn ℱ Ω ↔ ∀ f : ℕ → E → ℂ, (∀ n, f n ∈ ℱ) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ((∃ g : E → ℂ, DifferentiableOn ℂ g Ω ∧
            TendstoLocallyUniformlyOn (fun k ↦ f (φ k)) g Filter.atTop Ω) ∨
          TendstoLocallyUniformlyToInftyOn (fun k ↦ f (φ k)) Ω) := Iff.rfl

/-- Montel normality restricts to subsets `V ⊆ Ω`. -/
theorem IsMontelNormalOn.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ℱ : Set (E → ℂ)} {Ω V : Set E} (hℱ : IsMontelNormalOn ℱ Ω) (hVU : V ⊆ Ω) :
    IsMontelNormalOn ℱ V := by
  intro f hf
  obtain ⟨φ, hφ, ⟨g, hg_diff, hg_conv⟩ | hinf⟩ := hℱ f hf
  · exact ⟨φ, hφ, Or.inl ⟨g, hg_diff.mono hVU, hg_conv.mono hVU⟩⟩
  · exact ⟨φ, hφ, Or.inr (hinf.mono hVU)⟩

/-- Montel normality passes to subfamilies `𝒢 ⊆ ℱ`. -/
theorem IsMontelNormalOn.mono_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ℱ 𝒢 : Set (E → ℂ)} {Ω : Set E} (hℱ : IsMontelNormalOn ℱ Ω) (h𝒢ℱ : 𝒢 ⊆ ℱ) :
    IsMontelNormalOn 𝒢 Ω :=
  fun f hf ↦ hℱ f fun n ↦ h𝒢ℱ (hf n)

/-- A family `ℱ` of maps `E → ℂ` is normal at `z₀ : E` in the sense of Montel if it is Montel
normal on some open neighborhood of `z₀`. -/
def IsMontelNormalAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ℱ : Set (E → ℂ)) (z₀ : E) : Prop :=
  ∃ U : Set E, IsOpen U ∧ z₀ ∈ U ∧ IsMontelNormalOn ℱ U

/-- Definitional unfolding of `IsMontelNormalAt`. -/
lemma isMontelNormalAt_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ℱ : Set (E → ℂ)) (z₀ : E) :
    IsMontelNormalAt ℱ z₀ = ∃ U : Set E, IsOpen U ∧ z₀ ∈ U ∧ IsMontelNormalOn ℱ U := rfl

/-- Characterization of `IsMontelNormalAt`. -/
@[simp, grind =]
lemma isMontelNormalAt_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ℱ : Set (E → ℂ)} {z₀ : E} :
    IsMontelNormalAt ℱ z₀ ↔ ∃ U : Set E, IsOpen U ∧ z₀ ∈ U ∧ IsMontelNormalOn ℱ U := Iff.rfl

/-- Montel normality at a point passes to subfamilies `𝒢 ⊆ ℱ`. -/
theorem IsMontelNormalAt.mono_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ℱ 𝒢 : Set (E → ℂ)} {z₀ : E} (hℱ : IsMontelNormalAt ℱ z₀) (h𝒢ℱ : 𝒢 ⊆ ℱ) :
    IsMontelNormalAt 𝒢 z₀ :=
  let ⟨U, hUo, hz₀, hU⟩ := hℱ
  ⟨U, hUo, hz₀, hU.mono_family h𝒢ℱ⟩

/-- A family `ℱ` of maps `E → OnePoint ℂ` is spherically normal on `U` if every sequence in `ℱ`
has a subsequence converging uniformly on every compact `K ⊆ U` in `Complex.sphericalChordalDist`
to a map continuous on `U`. -/
def IsSphericalNormalOn {E : Type*} [TopologicalSpace E]
    (ℱ : Set (E → OnePoint ℂ)) (U : Set E) : Prop :=
  ∀ f : ℕ → E → OnePoint ℂ, (∀ n, f n ∈ ℱ) →
    ∃ (φ : ℕ → ℕ) (g : E → OnePoint ℂ), StrictMono φ ∧ ContinuousOn g U ∧
      ∀ K ⊆ U, IsCompact K → ∀ ε > 0,
        ∀ᶠ k in Filter.atTop, ∀ z ∈ K, sphericalChordalDist (f (φ k) z) (g z) < ε

/-- Definitional unfolding of `IsSphericalNormalOn`. -/
lemma isSphericalNormalOn_def {E : Type*} [TopologicalSpace E]
    (ℱ : Set (E → OnePoint ℂ)) (U : Set E) :
    IsSphericalNormalOn ℱ U = ∀ f : ℕ → E → OnePoint ℂ, (∀ n, f n ∈ ℱ) →
      ∃ (φ : ℕ → ℕ) (g : E → OnePoint ℂ), StrictMono φ ∧ ContinuousOn g U ∧
        ∀ K ⊆ U, IsCompact K → ∀ ε > 0,
          ∀ᶠ k in Filter.atTop, ∀ z ∈ K, sphericalChordalDist (f (φ k) z) (g z) < ε := rfl

/-- Characterization of `IsSphericalNormalOn`. -/
@[simp, grind =]
lemma isSphericalNormalOn_iff {E : Type*} [TopologicalSpace E]
    {ℱ : Set (E → OnePoint ℂ)} {U : Set E} :
    IsSphericalNormalOn ℱ U ↔ ∀ f : ℕ → E → OnePoint ℂ, (∀ n, f n ∈ ℱ) →
      ∃ (φ : ℕ → ℕ) (g : E → OnePoint ℂ), StrictMono φ ∧ ContinuousOn g U ∧
        ∀ K ⊆ U, IsCompact K → ∀ ε > 0,
          ∀ᶠ k in Filter.atTop, ∀ z ∈ K, sphericalChordalDist (f (φ k) z) (g z) < ε := Iff.rfl

/-- Spherical normality restricts to subsets `V ⊆ U`. -/
theorem IsSphericalNormalOn.mono {E : Type*} [TopologicalSpace E]
    {ℱ : Set (E → OnePoint ℂ)} {U V : Set E} (hℱ : IsSphericalNormalOn ℱ U) (hVU : V ⊆ U) :
    IsSphericalNormalOn ℱ V := by
  intro f hf
  obtain ⟨φ, g, hφ, hg, hconv⟩ := hℱ f hf
  exact ⟨φ, g, hφ, hg.mono hVU, fun K hKV hK ε hε ↦ hconv K (hKV.trans hVU) hK ε hε⟩

/-- Spherical normality passes to subfamilies `𝒢 ⊆ ℱ`. -/
theorem IsSphericalNormalOn.mono_family {E : Type*} [TopologicalSpace E]
    {ℱ 𝒢 : Set (E → OnePoint ℂ)} {U : Set E} (hℱ : IsSphericalNormalOn ℱ U) (h𝒢ℱ : 𝒢 ⊆ ℱ) :
    IsSphericalNormalOn 𝒢 U :=
  fun f hf ↦ hℱ f fun n ↦ h𝒢ℱ (hf n)

end NormalFamilies

section Bridges

/-- Locally uniform divergence to `∞` on `Ω` is equivalent to compact-uniform convergence to `∞`
in `Complex.sphericalChordalDist`. -/
theorem tendstoLocallyUniformlyToInftyOn_iff_spherical {E : Type*} [TopologicalSpace E]
    {g : ℕ → E → ℂ} {Ω : Set E} :
    TendstoLocallyUniformlyToInftyOn g Ω ↔
      ∀ K ⊆ Ω, IsCompact K → ∀ ε > 0,
        ∀ᶠ k in Filter.atTop, ∀ z ∈ K,
          sphericalChordalDist (g k z : OnePoint ℂ) ∞ < ε := by
  constructor
  · intro h K hKΩ hK ε hε
    filter_upwards [h K hKΩ hK (2 / ε)] with k hk z hz
    rw [sphericalChordalDist_coe_infty]
    have hM_pos : 0 < 2 / ε := div_pos two_pos hε
    have hsq : (2 / ε) ^ 2 < 1 + ‖g k z‖ ^ 2 := by
      have hpow : (2 / ε) ^ 2 ≤ ‖g k z‖ ^ 2 := pow_le_pow_left₀ hM_pos.le (hk z hz) 2
      linarith
    have hlt : 2 / ε < Real.sqrt (1 + ‖g k z‖ ^ 2) := Real.lt_sqrt_of_sq_lt hsq
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    calc
      (2 : ℝ) = ε * (2 / ε) := by field_simp
      _ < ε * Real.sqrt (1 + ‖g k z‖ ^ 2) := mul_lt_mul_of_pos_left hlt hε
  · intro h K hKΩ hK M
    rcases le_or_gt M 0 with hM0 | hMpos
    · exact Eventually.of_forall fun k z _ ↦ hM0.trans (norm_nonneg _)
    · have hε : 0 < 2 / Real.sqrt (1 + M ^ 2) := by positivity
      filter_upwards [h K hKΩ hK _ hε] with k hk z hz
      have hlt := hk z hz
      rw [sphericalChordalDist_coe_infty] at hlt
      have hsqrt_lt : Real.sqrt (1 + M ^ 2) < Real.sqrt (1 + ‖g k z‖ ^ 2) := by
        have h1 : 0 < Real.sqrt (1 + ‖g k z‖ ^ 2) := by positivity
        have h2 : 0 < Real.sqrt (1 + M ^ 2) := by positivity
        rw [div_lt_div_iff₀ h1 h2] at hlt
        linarith
      have hsq : 1 + M ^ 2 < 1 + ‖g k z‖ ^ 2 :=
        (Real.sqrt_lt_sqrt_iff (by positivity)).mp hsqrt_lt
      have hsq' : M ^ 2 < ‖g k z‖ ^ 2 := by linarith
      exact (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq').le

private lemma norm_sub_le_of_sphericalChordalDist_lt {w u : ℂ} {R : ℝ} (hu : ‖u‖ ≤ R)
    (hdist : sphericalChordalDist (w : OnePoint ℂ) (u : OnePoint ℂ) < 1 / Real.sqrt (1 + R ^ 2)) :
    ‖w - u‖ ≤ (1 + R ^ 2) * sphericalChordalDist (w : OnePoint ℂ) (u : OnePoint ℂ) := by
  have h1R_pos : 0 < 1 + R ^ 2 := by positivity
  have hsqrtR_pos : 0 < Real.sqrt (1 + R ^ 2) := Real.sqrt_pos.mpr h1R_pos
  have hu_sqrt_le : Real.sqrt (1 + ‖u‖ ^ 2) ≤ Real.sqrt (1 + R ^ 2) :=
    Real.sqrt_le_sqrt (by gcongr)
  have hu_infty : 2 / Real.sqrt (1 + R ^ 2) ≤ sphericalChordalDist (u : OnePoint ℂ) ∞ := by
    rw [sphericalChordalDist_coe_infty]
    exact div_le_div_of_nonneg_left zero_le_two (Real.sqrt_pos.mpr (by positivity)) hu_sqrt_le
  have htri : sphericalChordalDist (u : OnePoint ℂ) ∞ ≤
      sphericalChordalDist (w : OnePoint ℂ) (u : OnePoint ℂ) +
        sphericalChordalDist (w : OnePoint ℂ) ∞ := by
    rw [sphericalChordalDist_comm (w : OnePoint ℂ) (u : OnePoint ℂ)]
    exact sphericalChordalDist_triangle _ _ _
  have hw_infty : 1 / Real.sqrt (1 + R ^ 2) < sphericalChordalDist (w : OnePoint ℂ) ∞ := by
    rw [show (2 : ℝ) / Real.sqrt (1 + R ^ 2) = 2 * (1 / Real.sqrt (1 + R ^ 2)) by ring] at hu_infty
    linarith
  rw [sphericalChordalDist_coe_infty] at hw_infty
  have hw_sqrt_le : Real.sqrt (1 + ‖w‖ ^ 2) ≤ 2 * Real.sqrt (1 + R ^ 2) := by
    have hsqrtw_pos : 0 < Real.sqrt (1 + ‖w‖ ^ 2) := by positivity
    rw [div_lt_div_iff₀ hsqrtR_pos hsqrtw_pos] at hw_infty
    linarith
  rw [sphericalChordalDist_coe_coe, Real.sqrt_mul (by positivity)]
  have hden_pos : 0 < Real.sqrt (1 + ‖w‖ ^ 2) * Real.sqrt (1 + ‖u‖ ^ 2) := by positivity
  have hden_le : Real.sqrt (1 + ‖w‖ ^ 2) * Real.sqrt (1 + ‖u‖ ^ 2) ≤ 2 * (1 + R ^ 2) := by
    calc
      Real.sqrt (1 + ‖w‖ ^ 2) * Real.sqrt (1 + ‖u‖ ^ 2)
        ≤ (2 * Real.sqrt (1 + R ^ 2)) * Real.sqrt (1 + R ^ 2) :=
          mul_le_mul hw_sqrt_le hu_sqrt_le (by positivity) (by positivity)
      _ = 2 * (Real.sqrt (1 + R ^ 2) * Real.sqrt (1 + R ^ 2)) := by ring
      _ = 2 * (1 + R ^ 2) := by rw [Real.mul_self_sqrt h1R_pos.le]
  have hmul :
      2 * ‖w - u‖ ≤
        2 * (1 + R ^ 2) *
          (2 * ‖w - u‖ / (Real.sqrt (1 + ‖w‖ ^ 2) * Real.sqrt (1 + ‖u‖ ^ 2))) := by
    rw [mul_div_assoc', le_div_iff₀ hden_pos]
    calc
      2 * ‖w - u‖ * (Real.sqrt (1 + ‖w‖ ^ 2) * Real.sqrt (1 + ‖u‖ ^ 2))
        ≤ 2 * ‖w - u‖ * (2 * (1 + R ^ 2)) := mul_le_mul_of_nonneg_left hden_le (by positivity)
      _ = 2 * (1 + R ^ 2) * (2 * ‖w - u‖) := by ring
  linarith

private lemma tendstoLocallyUniformlyOn_of_forall_isCompact_atTop
    {E Y : Type*} [PseudoMetricSpace E] [PseudoMetricSpace Y]
    {f : ℕ → E → Y} {g : E → Y} {Ω : Set E}
    (hK : ∀ K ⊆ Ω, IsCompact K → TendstoUniformlyOn f g Filter.atTop K) :
    TendstoLocallyUniformlyOn f g Filter.atTop Ω := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  by_contra hnot
  push Not at hnot
  have hstep : ∀ m : ℕ, ∃ k ≥ m, ∃ y ∈ Ω ∩ ball x (1 / ((m : ℝ) + 1)),
      ε ≤ dist (g y) (f k y) := by
    intro m
    have hmem : Ω ∩ ball x (1 / ((m : ℝ) + 1)) ∈ 𝓝[Ω] x :=
      inter_mem_nhdsWithin Ω (ball_mem_nhds x (by positivity))
    obtain ⟨k, hk, y, hy, hdist⟩ := (Filter.frequently_atTop.mp (hnot _ hmem)) m
    exact ⟨k, hk, y, hy, hdist⟩
  choose k hk y hy hdist using hstep
  have hy_tendsto : Tendsto y atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun m hm ↦ ?_⟩
    have hball : dist (y m) x < 1 / ((m : ℝ) + 1) := by simpa [mem_ball] using (hy m).2
    have hle : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    exact hball.trans_le (hle.trans hN.le)
  have hK_sub : insert x (Set.range y) ⊆ Ω := by
    rintro z (rfl | ⟨m, rfl⟩)
    · exact hx
    · exact (hy m).1
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp (hK _ hK_sub hy_tendsto.isCompact_insert_range)) ε hε)
  exact (hdist N).not_gt (hN (k N) (hk N) (y N) (Or.inr ⟨N, rfl⟩))

/-- For a continuous limit `g` on `Ω`, locally uniform convergence `f k → g` on `Ω` is equivalent
to compact-uniform convergence in `Complex.sphericalChordalDist`. -/
theorem tendstoLocallyUniformlyOn_iff_spherical {E : Type*} [PseudoMetricSpace E]
    {f : ℕ → E → ℂ} {g : E → ℂ} {Ω : Set E} (hg : ContinuousOn g Ω) :
    TendstoLocallyUniformlyOn f g Filter.atTop Ω ↔
      ∀ K ⊆ Ω, IsCompact K → ∀ ε > 0,
        ∀ᶠ k in Filter.atTop, ∀ z ∈ K,
          sphericalChordalDist (f k z : OnePoint ℂ) (g z : OnePoint ℂ) < ε := by
  constructor
  · intro hconv K hKΩ hK ε hε
    have hunif : TendstoUniformlyOn f g Filter.atTop K :=
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp (hconv.mono hKΩ)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε)] with k hk z hz
    have hdist : ‖f k z - g z‖ < ε / 2 := by
      rw [← dist_eq_norm, dist_comm]
      exact hk z hz
    exact (sphericalChordalDist_coe_le_two_mul_norm_sub _ _).trans_lt (by linarith)
  · intro hsph
    refine tendstoLocallyUniformlyOn_of_forall_isCompact_atTop fun K hKΩ hK ↦ ?_
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact Eventually.of_forall fun _ _ hz ↦ False.elim hz
    · obtain ⟨z₀, _, hz₀⟩ :=
        hK.exists_isMaxOn hKne (continuous_norm.comp_continuousOn (hg.mono hKΩ))
      let R : ℝ := ‖g z₀‖
      have h1R_pos : 0 < 1 + R ^ 2 := by positivity
      let ε : ℝ := min (1 / Real.sqrt (1 + R ^ 2)) (δ / (1 + R ^ 2))
      have hε : 0 < ε := lt_min (by positivity) (div_pos hδ h1R_pos)
      filter_upwards [hsph K hKΩ hK ε hε] with k hk z hz
      have hlt1 : sphericalChordalDist (f k z : OnePoint ℂ) (g z : OnePoint ℂ) <
          1 / Real.sqrt (1 + R ^ 2) := (hk z hz).trans_le (min_le_left _ _)
      have hlt2 : sphericalChordalDist (f k z : OnePoint ℂ) (g z : OnePoint ℂ) <
          δ / (1 + R ^ 2) := (hk z hz).trans_le (min_le_right _ _)
      have hnorm_le := norm_sub_le_of_sphericalChordalDist_lt (hz₀ hz) hlt1
      rw [dist_comm, dist_eq_norm]
      calc
        ‖f k z - g z‖
          ≤ (1 + R ^ 2) * sphericalChordalDist (f k z : OnePoint ℂ) (g z : OnePoint ℂ) := hnorm_le
        _ < (1 + R ^ 2) * (δ / (1 + R ^ 2)) := mul_lt_mul_of_pos_left hlt2 h1R_pos
        _ = δ := mul_div_cancel₀ δ h1R_pos.ne'

private noncomputable def onePointRecInv (p : OnePoint ℂ) : ℂ := OnePoint.rec 0 Inv.inv p

private lemma onePointRecInv_coe (z : ℂ) : onePointRecInv (z : OnePoint ℂ) = z⁻¹ := rfl

private lemma onePointRecInv_infty : onePointRecInv ∞ = 0 := rfl

private lemma sphericalChordalDist_onePointRecInv_coe_infty {w : ℂ} (hw : w ≠ 0) :
    sphericalChordalDist ((w⁻¹ : ℂ) : OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ) =
      sphericalChordalDist (w : OnePoint ℂ) ∞ := by
  rw [sphericalChordalDist_coe_coe, sphericalChordalDist_coe_infty]
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hsq : Real.sqrt (1 + ‖w‖⁻¹ ^ 2) * ‖w‖ = Real.sqrt (1 + ‖w‖ ^ 2) := by
    calc
      Real.sqrt (1 + ‖w‖⁻¹ ^ 2) * ‖w‖
        = Real.sqrt (1 + ‖w‖⁻¹ ^ 2) * Real.sqrt (‖w‖ ^ 2) := by rw [Real.sqrt_sq hw_pos.le]
      _ = Real.sqrt ((1 + ‖w‖⁻¹ ^ 2) * ‖w‖ ^ 2) :=
          (Real.sqrt_mul (by positivity) (‖w‖ ^ 2)).symm
      _ = Real.sqrt (1 + ‖w‖ ^ 2) := by congr 1; field_simp [hw_pos.ne']; ring
  rw [sub_zero, norm_inv, norm_zero, zero_pow two_ne_zero, add_zero, mul_one]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  calc
    2 * ‖w‖⁻¹ * Real.sqrt (1 + ‖w‖ ^ 2)
      = 2 * ‖w‖⁻¹ * (Real.sqrt (1 + ‖w‖⁻¹ ^ 2) * ‖w‖) := by rw [hsq]
    _ = 2 * Real.sqrt (1 + ‖w‖⁻¹ ^ 2) * (‖w‖⁻¹ * ‖w‖) := by ring
    _ = 2 * Real.sqrt (1 + ‖w‖⁻¹ ^ 2) := by rw [inv_mul_cancel₀ hw_pos.ne', mul_one]

private lemma sphericalChordalDist_onePointRecInv_coe_coe {w₁ w₂ : ℂ} (h₁ : w₁ ≠ 0) (h₂ : w₂ ≠ 0) :
    sphericalChordalDist ((w₁⁻¹ : ℂ) : OnePoint ℂ) ((w₂⁻¹ : ℂ) : OnePoint ℂ) =
      sphericalChordalDist (w₁ : OnePoint ℂ) (w₂ : OnePoint ℂ) := by
  rw [sphericalChordalDist_coe_coe, sphericalChordalDist_coe_coe]
  have hw₁ : 0 < ‖w₁‖ := norm_pos_iff.mpr h₁
  have hw₂ : 0 < ‖w₂‖ := norm_pos_iff.mpr h₂
  have hsub : ‖w₁⁻¹ - w₂⁻¹‖ = ‖w₁ - w₂‖ / (‖w₁‖ * ‖w₂‖) := by
    have heq : w₁⁻¹ - w₂⁻¹ = (w₂ - w₁) / (w₁ * w₂) := by field_simp
    rw [heq, norm_div, norm_mul, norm_sub_rev]
  have hden : Real.sqrt ((1 + ‖w₁⁻¹‖ ^ 2) * (1 + ‖w₂⁻¹‖ ^ 2)) =
      Real.sqrt ((1 + ‖w₁‖ ^ 2) * (1 + ‖w₂‖ ^ 2)) / (‖w₁‖ * ‖w₂‖) := by
    calc
      Real.sqrt ((1 + ‖w₁⁻¹‖ ^ 2) * (1 + ‖w₂⁻¹‖ ^ 2))
        = Real.sqrt (((1 + ‖w₁‖ ^ 2) * (1 + ‖w₂‖ ^ 2)) / (‖w₁‖ * ‖w₂‖) ^ 2) := by
          congr 1; simp only [norm_inv]; field_simp [hw₁.ne', hw₂.ne']; ring
      _ = Real.sqrt ((1 + ‖w₁‖ ^ 2) * (1 + ‖w₂‖ ^ 2)) / Real.sqrt ((‖w₁‖ * ‖w₂‖) ^ 2) :=
          Real.sqrt_div (by positivity) _
      _ = Real.sqrt ((1 + ‖w₁‖ ^ 2) * (1 + ‖w₂‖ ^ 2)) / (‖w₁‖ * ‖w₂‖) := by
          rw [Real.sqrt_sq (mul_pos hw₁ hw₂).le]
  rw [hsub, hden]
  field_simp [hw₁.ne', hw₂.ne']

private lemma sphericalChordalDist_onePointRecInv {p q : OnePoint ℂ}
    (hp : p ≠ ((0 : ℂ) : OnePoint ℂ)) (hq : q ≠ ((0 : ℂ) : OnePoint ℂ)) :
    sphericalChordalDist (onePointRecInv p : OnePoint ℂ) (onePointRecInv q : OnePoint ℂ) =
      sphericalChordalDist p q := by
  induction p using OnePoint.rec with
  | infty =>
    induction q using OnePoint.rec with
    | infty => simp [onePointRecInv_infty]
    | coe w₂ =>
      have hw₂ : w₂ ≠ 0 := fun h ↦ hq (by rw [h])
      rw [onePointRecInv_infty, onePointRecInv_coe, sphericalChordalDist_comm,
        sphericalChordalDist_onePointRecInv_coe_infty hw₂, sphericalChordalDist_comm]
  | coe w₁ =>
    have hw₁ : w₁ ≠ 0 := fun h ↦ hp (by rw [h])
    induction q using OnePoint.rec with
    | infty =>
      rw [onePointRecInv_coe, onePointRecInv_infty,
        sphericalChordalDist_onePointRecInv_coe_infty hw₁]
    | coe w₂ =>
      have hw₂ : w₂ ≠ 0 := fun h ↦ hq (by rw [h])
      rw [onePointRecInv_coe, onePointRecInv_coe,
        sphericalChordalDist_onePointRecInv_coe_coe hw₁ hw₂]

private lemma ne_zero_of_sphericalChordalDist_coe_infty_lt_one {w : ℂ}
    (hw : sphericalChordalDist (w : OnePoint ℂ) ∞ < 1) : w ≠ 0 := by
  intro h0
  rw [h0, sphericalChordalDist_coe_infty] at hw
  norm_num at hw

private lemma ne_zero_of_sphericalChordalDist_infty_lt_one {p : OnePoint ℂ}
    (hp : sphericalChordalDist p ∞ < 1) : p ≠ ((0 : ℂ) : OnePoint ℂ) := by
  intro h0
  rw [h0, sphericalChordalDist_coe_infty] at hp
  norm_num at hp

private lemma continuousOn_onePointRecInv_of_ne_zero {E : Type*} [TopologicalSpace E]
    {G : E → OnePoint ℂ} {s : Set E} (hG : ContinuousOn G s)
    (hG0 : ∀ w ∈ s, G w ≠ ((0 : ℂ) : OnePoint ℂ)) :
    ContinuousOn (fun w ↦ onePointRecInv (G w)) s := by
  intro w₀ hw₀
  have hc : ContinuousWithinAt (fun w ↦ sphericalChordalDist (G w) (G w₀)) s w₀ := by
    simp_rw [sphericalChordalDist_apply]
    exact (OnePoint.homeomorphSphere.continuous.continuousWithinAt.comp
      (hG w₀ hw₀) (mapsTo_univ _ _)).dist continuousWithinAt_const
  have ht0 : Tendsto (fun w ↦ sphericalChordalDist (G w) (G w₀)) (𝓝[s] w₀) (𝓝 0) := by
    simpa [sphericalChordalDist_self] using hc.tendsto
  have ht1 : Tendsto
      (fun w ↦ sphericalChordalDist (onePointRecInv (G w) : OnePoint ℂ)
        (onePointRecInv (G w₀) : OnePoint ℂ)) (𝓝[s] w₀) (𝓝 0) := by
    refine ht0.congr' (eventually_nhdsWithin_of_forall fun w hw ↦ ?_)
    exact (sphericalChordalDist_onePointRecInv (hG0 w hw) (hG0 w₀ hw₀)).symm
  rw [ContinuousWithinAt, OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff]
  exact tendsto_sphericalChordalDist_iff.mp ht1

private lemma isOpen_setOf_eq_infty_of_spherical
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : ℕ → E → ℂ} {G : E → OnePoint ℂ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : ∀ k, DifferentiableOn ℂ (f k) Ω) (hG_cont : ContinuousOn G Ω)
    (hG_conv : ∀ K ⊆ Ω, IsCompact K → ∀ ε > 0,
      ∀ᶠ k in Filter.atTop, ∀ z ∈ K, sphericalChordalDist (f k z : OnePoint ℂ) (G z) < ε) :
    IsOpen {z ∈ Ω | G z = ∞} := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  rw [Metric.isOpen_iff]
  intro z ⟨hzΩ, hzG⟩
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hΩ z hzΩ
  have hcont_dist : ContinuousAt (fun w ↦ sphericalChordalDist (G w) ∞) z := by
    simp_rw [sphericalChordalDist_apply]
    exact (OnePoint.homeomorphSphere.continuous.continuousAt.comp
      (hG_cont.continuousAt (hΩ.mem_nhds hzΩ))).dist continuousAt_const
  have hlt0 : sphericalChordalDist (G z) ∞ < 1 / 2 := by
    rw [hzG, sphericalChordalDist_self]
    norm_num
  obtain ⟨r₁, hr₁, hball₁⟩ :=
    Metric.mem_nhds_iff.mp (hcont_dist.preimage_mem_nhds (Iio_mem_nhds hlt0))
  let r : ℝ := min (r₀ / 2) (r₁ / 2)
  have hr : 0 < r := lt_min (half_pos hr₀) (half_pos hr₁)
  let K : Set E := closedBall z r
  let B : Set E := ball z r
  have hK_Ω : K ⊆ Ω :=
    (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀))).trans hball₀
  have hK_ball₁ : K ⊆ ball z r₁ :=
    closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₁))
  have hK_dist : ∀ w ∈ K, sphericalChordalDist (G w) ∞ < 1 / 2 := fun w hw ↦ hball₁ (hK_ball₁ hw)
  have hK_ne0 : ∀ w ∈ K, G w ≠ ((0 : ℂ) : OnePoint ℂ) :=
    fun w hw ↦ ne_zero_of_sphericalChordalDist_infty_lt_one ((hK_dist w hw).trans (by norm_num))
  have hev_f : ∀ᶠ k in atTop, ∀ w ∈ K, f k w ≠ 0 := by
    filter_upwards [hG_conv K hK_Ω (isCompact_closedBall z r) (1 / 2) (by norm_num)]
      with k hk w hw
    have htri := (sphericalChordalDist_triangle (f k w : OnePoint ℂ) (G w) ∞).trans_lt
      (add_lt_add (hk w hw) (hK_dist w hw))
    rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at htri
    exact ne_zero_of_sphericalChordalDist_coe_infty_lt_one htri
  let h : ℕ → E → ℂ := fun k w ↦ (f k w)⁻¹
  let gInv : E → ℂ := fun w ↦ onePointRecInv (G w)
  have hgInv_cont : ContinuousOn gInv B :=
    continuousOn_onePointRecInv_of_ne_zero (hG_cont.mono (ball_subset_closedBall.trans hK_Ω))
      fun w hw ↦ hK_ne0 w (ball_subset_closedBall hw)
  have hh_conv : TendstoLocallyUniformlyOn h gInv atTop B := by
    refine (tendstoLocallyUniformlyOn_iff_spherical hgInv_cont).mpr fun K' hK'B hK' ε hε ↦ ?_
    filter_upwards [hG_conv K' (hK'B.trans (ball_subset_closedBall.trans hK_Ω)) hK' ε hε, hev_f]
      with k hk hkf w hw
    have hwK : w ∈ K := ball_subset_closedBall (hK'B hw)
    have hfk_ne : ((f k w : ℂ) : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ) := by
      simpa using hkf w hwK
    have h_eq : (h k w : OnePoint ℂ) = (onePointRecInv (f k w : OnePoint ℂ) : OnePoint ℂ) := by
      simp [h, onePointRecInv_coe]
    rw [h_eq, sphericalChordalDist_onePointRecInv hfk_ne (hK_ne0 w hwK)]
    exact hk w hw
  have hh_diff : ∀ᶠ k in atTop, DifferentiableOn ℂ (h k) B := by
    filter_upwards [hev_f] with k hkf
    exact ((hf k).mono (ball_subset_closedBall.trans hK_Ω)).inv
      fun w hw ↦ hkf w (ball_subset_closedBall hw)
  have hh_ne : ∃ᶠ k in atTop, ∀ w ∈ B, h k w ≠ 0 :=
    (hev_f.mono fun k hkf w hw ↦ inv_ne_zero (hkf w (ball_subset_closedBall hw))).frequently
  have hhur := hurwitz_forall_ne_or_forall_eq_zero isOpen_ball
    (convex_ball z r).isPreconnected hh_diff hh_conv hh_ne
  have hgInv_zero : ∀ w ∈ B, gInv w = 0 := by
    refine hhur.resolve_left fun havoid ↦ havoid z (mem_ball_self hr) ?_
    simp [gInv, hzG, onePointRecInv_infty]
  refine ⟨r, hr, fun w hw ↦ ⟨hK_Ω (ball_subset_closedBall hw), ?_⟩⟩
  by_contra hw_ne
  obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.mp hw_ne
  have hu0 : u ≠ 0 := fun h0 ↦ hK_ne0 w (ball_subset_closedBall hw) (by rw [← hu, h0])
  have hg0 : gInv w = 0 := hgInv_zero w hw
  have hgu : gInv w = u⁻¹ := by simp [gInv, ← hu, onePointRecInv_coe]
  exact inv_ne_zero hu0 (hgu.symm.trans hg0)

/-- On a connected open subset `Ω` of a finite-dimensional complex normed space, a family `ℱ` of
holomorphic functions is normal in the sense of Montel if and only if its embedding into
`E → OnePoint ℂ` is spherically normal on `Ω`. -/
theorem isMontelNormalOn_iff_isSphericalNormalOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {ℱ : Set (E → ℂ)} {Ω : Set E} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hℱ : ∀ f ∈ ℱ, DifferentiableOn ℂ f Ω) :
    IsMontelNormalOn ℱ Ω ↔
      IsSphericalNormalOn ((fun f z ↦ (f z : OnePoint ℂ)) '' ℱ) Ω := by
  classical
  constructor
  · intro hM F hF
    choose f hf_mem hf_eq using hF
    obtain ⟨φ, hφ, ⟨g, hg_diff, hg_conv⟩ | hinf⟩ := hM f hf_mem
    · refine ⟨φ, fun z ↦ (g z : OnePoint ℂ), hφ,
        OnePoint.continuous_coe.comp_continuousOn hg_diff.continuousOn, fun K hKΩ hK ε hε ↦ ?_⟩
      filter_upwards [(tendstoLocallyUniformlyOn_iff_spherical hg_diff.continuousOn).mp
        hg_conv K hKΩ hK ε hε] with k hk z hz
      simpa [← hf_eq (φ k)] using hk z hz
    · refine ⟨φ, fun _ ↦ ∞, hφ, continuousOn_const, fun K hKΩ hK ε hε ↦ ?_⟩
      filter_upwards [tendstoLocallyUniformlyToInftyOn_iff_spherical.mp hinf K hKΩ hK ε hε]
        with k hk z hz
      simpa [← hf_eq (φ k)] using hk z hz
  · intro hS f hf_mem
    let F : ℕ → E → OnePoint ℂ := fun n z ↦ (f n z : OnePoint ℂ)
    have hF : ∀ n, F n ∈ (fun f z ↦ (f z : OnePoint ℂ)) '' ℱ :=
      fun n ↦ ⟨f n, hf_mem n, rfl⟩
    obtain ⟨φ, G, hφ, hG_cont, hG_conv⟩ := hS F hF
    by_cases hinf : ∃ z₀ ∈ Ω, G z₀ = ∞
    · obtain ⟨z₀, hz₀_Ω, hz₀_G⟩ := hinf
      let V : Set E := {z ∈ Ω | G z = ∞}
      let U : Set E := {z ∈ Ω | G z ≠ ∞}
      have hU_open : IsOpen U := by
        have hEq : U = Ω ∩ G ⁻¹' {∞}ᶜ := by ext z; simp [U]
        rw [hEq]
        exact hG_cont.isOpen_inter_preimage hΩ OnePoint.isClosed_infty.isOpen_compl
      have hV_open : IsOpen V :=
        isOpen_setOf_eq_infty_of_spherical hΩ (fun k ↦ hℱ _ (hf_mem (φ k))) hG_cont hG_conv
      have hsub : Ω ⊆ V ∪ U := fun w hw ↦
        if hGw : G w = ∞ then Or.inl ⟨hw, hGw⟩ else Or.inr ⟨hw, hGw⟩
      have hΩ_V : ∀ w ∈ Ω, G w = ∞ := by
        intro w hw
        by_contra hwU
        obtain ⟨_, _, hyV, hyU⟩ := hconn V U hV_open hU_open hsub
          ⟨z₀, hz₀_Ω, hz₀_Ω, hz₀_G⟩ ⟨w, hw, hw, hwU⟩
        exact hyU.2 hyV.2
      refine ⟨φ, hφ, Or.inr (tendstoLocallyUniformlyToInftyOn_iff_spherical.mpr
        fun K hKΩ hK ε hε ↦ ?_)⟩
      filter_upwards [hG_conv K hKΩ hK ε hε] with k hk z hz
      simpa [hΩ_V z (hKΩ hz)] using hk z hz
    · push Not at hinf
      let g : E → ℂ := fun z ↦ OnePoint.rec 0 id (G z)
      have hg_coe : ∀ z ∈ Ω, (g z : OnePoint ℂ) = G z := by
        intro z hz
        obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp (hinf z hz)
        dsimp only [g]
        rw [← hw]
        rfl
      have hg_cont : ContinuousOn g Ω :=
        OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff.mpr
          (hG_cont.congr fun z hz ↦ hg_coe z hz)
      have hconv : TendstoLocallyUniformlyOn (fun k ↦ f (φ k)) g Filter.atTop Ω := by
        refine (tendstoLocallyUniformlyOn_iff_spherical hg_cont).mpr fun K hKΩ hK ε hε ↦ ?_
        filter_upwards [hG_conv K hKΩ hK ε hε] with k hk z hz
        simpa [hg_coe z (hKΩ hz)] using hk z hz
      have hg_diff : DifferentiableOn ℂ g Ω :=
        Complex.tendstoLocallyUniformlyOn_differentiableOn hconv
          (Eventually.of_forall fun k ↦ hℱ _ (hf_mem (φ k))) hΩ
      exact ⟨φ, hφ, Or.inl ⟨g, hg_diff, hconv⟩⟩

end Bridges

end Papers.arxiv_2601_20603
