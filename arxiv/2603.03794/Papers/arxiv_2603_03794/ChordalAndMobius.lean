module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandipan Dutta, Vanlalruatkimi, Jonathan
   Ramdikpuia, "Equi-Baire One Families of Möbius Transformations and One-Parameter Subgroups
   of $\mathrm{PSL}(2,\mathbb{C})$", arXiv:2603.03794v1, https://arxiv.org/abs/2603.03794.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CoronaCauchyBeltrami.RiemannUniformization
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Geometry.Manifold.Instances.OnePoint.RoundSphere
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Chordal Metric and Möbius Action of $\mathrm{SL}(2,\mathbb{C})$ on the Riemann Sphere

This module formalizes the foundational definitions and properties from Section 2 of
`arXiv:2603.03794` (*Equi-Baire One Families of Möbius Transformations and One-Parameter Subgroups
of $\mathrm{PSL}(2,\mathbb{C})$* by Sandipan Dutta, Vanlalruatkimi, and Jonathan Ramdikpuia):

1. **Chordal metric on $\widehat{\mathbb{C}} = \mathrm{OnePoint}\ \mathbb{C}$ (Definition 2.1)**:
   `chordalDist p q` defined by the classical stereographic chordal formula
   `‖z₁ - z₂‖ / √((1 + ‖z₁‖²)(1 + ‖z₂‖²))` on `ℂ × ℂ` and `(1 + ‖z‖²)^(-1/2)` to `∞`, together
   with its identity `chordalDist p q = (1 / 2) * dist (OnePoint.homeomorphSphere p) ...`, metric
   axioms, chordal balls `chordalBall`, and topological compatibility with `OnePoint ℂ`.
2. **Action of $\mathrm{SL}(2,\mathbb{C})$ and $\mathrm{PSL}(2,\mathbb{C})$ (§2.1, §2.5)**:
   `sl2Action A p` acting on `OnePoint ℂ` by fractional linear transformations, homomorphism and
   homeomorphism properties, and faithfulness of the induced $\mathrm{PSL}(2, \mathbb{C})$ action.
3. **Trace and dynamical classification of $\mathrm{SL}(2,\mathbb{C})$ (§2.2)**:
   `IsEllipticTrace`, `IsParabolicTrace`, `IsHyperbolicTrace`, `IsLoxodromicTrace`, and
   `IsDynamicallyLoxodromic` (eigenvalues not on the unit circle, i.e., `tr(A)^2 ∉ [0, 4]`).

## Main declarations

- `Papers.arxiv_2603_03794.chordalDist`, `chordalDist_coe_coe`, `chordalDist_coe_infty`,
  `chordalDist_eq_half_sphere_dist`, `chordalDist_nonneg`, `chordalDist_self`, `chordalDist_comm`,
  `chordalDist_triangle`, `chordalDist_eq_zero`, `chordalDist_le_one`, `chordalBall`,
  `isOpen_chordalBall`, `tendsto_chordalDist_iff`, `tendstoUniformlyOnChordal_iff_sphere`.
- `Papers.arxiv_2603_03794.sl2Action`, `sl2Action_coe`, `sl2Action_infty`,
  `sl2Action_eq_mobiusMap`, `sl2Action_one`, `sl2Action_mul`, `sl2Action_iterate`,
  `sl2Action_inv`, `continuous_sl2Action`, `homeomorph_sl2Action`, `psl2_faithful_on_onePoint`.
- `Papers.arxiv_2603_03794.IsEllipticTrace`, `IsParabolicTrace`, `IsHyperbolicTrace`,
  `IsLoxodromicTrace`, `IsDynamicallyLoxodromic`.

## Source correspondence

- `aruati3.tex` (`arXiv:2603.03794`, Section 2):
  - Section 2.1 (action of $\mathrm{SL}(2,\mathbb{C})$ and $\mathrm{PSL}(2,\mathbb{C})$ on
    $\widehat{\mathbb{C}}$)
  - Section 2.2 (trace classification into elliptic, parabolic, hyperbolic, loxodromic)
  - Definition 2.1 (chordal metric $d(z_1, z_2)$)
  - Section 2.5 (stereographic identification with $S^2$, faithfulness and 3-transitivity)
-/

namespace Papers.arxiv_2603_03794

@[expose] public section

open Filter Function Matrix Metric OnePoint Set Topology
open scoped LinearAlgebra.Projectivization MatrixGroups Topology

/-! ### Chordal metric on `OnePoint ℂ` (Definition 2.1) -/

/-- The spherical (chordal) metric on the Riemann sphere `OnePoint ℂ` (Definition 2.1):
`‖z₁ - z₂‖ / √((1 + ‖z₁‖²)(1 + ‖z₂‖²))` for finite points `z₁, z₂ : ℂ`,
`(1 + ‖z‖²)^(-1/2)` between `z : ℂ` and `∞`, and `0` at `(∞, ∞)`. -/
noncomputable def chordalDist (p q : OnePoint ℂ) : ℝ :=
  OnePoint.rec
    (OnePoint.rec 0 (fun z₂ : ℂ ↦ (1 + ‖z₂‖ ^ 2) ^ (-(1 / 2 : ℝ))) q)
    (fun z₁ : ℂ ↦ OnePoint.rec
      ((1 + ‖z₁‖ ^ 2) ^ (-(1 / 2 : ℝ)))
      (fun z₂ : ℂ ↦ ‖z₁ - z₂‖ / Real.sqrt ((1 + ‖z₁‖ ^ 2) * (1 + ‖z₂‖ ^ 2)))
      q)
    p

/-- Definitional unfolding of `chordalDist`. -/
theorem chordalDist_def (p q : OnePoint ℂ) :
    chordalDist p q =
      OnePoint.rec
        (OnePoint.rec 0 (fun z₂ : ℂ ↦ (1 + ‖z₂‖ ^ 2) ^ (-(1 / 2 : ℝ))) q)
        (fun z₁ : ℂ ↦ OnePoint.rec
          ((1 + ‖z₁‖ ^ 2) ^ (-(1 / 2 : ℝ)))
          (fun z₂ : ℂ ↦ ‖z₁ - z₂‖ / Real.sqrt ((1 + ‖z₁‖ ^ 2) * (1 + ‖z₂‖ ^ 2)))
          q)
        p := rfl

@[simp]
theorem chordalDist_infty_infty : chordalDist ∞ ∞ = 0 := rfl

@[simp]
theorem chordalDist_coe_infty (z : ℂ) :
    chordalDist (z : OnePoint ℂ) ∞ = (1 + ‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)) := rfl

@[simp]
theorem chordalDist_infty_coe (z : ℂ) :
    chordalDist ∞ (z : OnePoint ℂ) = (1 + ‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)) := rfl

@[simp]
theorem chordalDist_coe_coe (z₁ z₂ : ℂ) :
    chordalDist (z₁ : OnePoint ℂ) (z₂ : OnePoint ℂ) =
      ‖z₁ - z₂‖ / Real.sqrt ((1 + ‖z₁‖ ^ 2) * (1 + ‖z₂‖ ^ 2)) := rfl

theorem chordalDist_coe_infty_eq_inv_sqrt (z : ℂ) :
    chordalDist (z : OnePoint ℂ) ∞ = (Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ := by
  rw [chordalDist_coe_infty, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]

theorem chordalDist_infty_coe_eq_inv_sqrt (z : ℂ) :
    chordalDist ∞ (z : OnePoint ℂ) = (Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ := by
  rw [chordalDist_infty_coe, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]

private lemma sphere_dist_sq_coe_infty (z : ℂ) :
    dist (OnePoint.homeomorphSphere (z : OnePoint ℂ)) (OnePoint.homeomorphSphere ∞) ^ 2 =
      4 / (1 + ‖z‖ ^ 2) := by
  rw [Subtype.dist_eq, OnePoint.coe_homeomorphSphere, OnePoint.coe_homeomorphSphere,
    EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_three]
  simp only [OnePoint.sphereCoords_coe, OnePoint.sphereCoords_infty, Pi.smul_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, smul_eq_mul, Real.dist_eq,
    Complex.normSq_eq_norm_sq, sq_abs]
  have hpos : (1 + ‖z‖ ^ 2 : ℝ) ≠ 0 := by positivity
  have hreim : z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := by
    simpa [Complex.normSq_eq_norm_sq] using (Complex.normSq_apply z).symm
  field_simp
  linear_combination 4 * hreim

private lemma sphere_dist_sq_coe_coe (z₁ z₂ : ℂ) :
    dist (OnePoint.homeomorphSphere (z₁ : OnePoint ℂ))
        (OnePoint.homeomorphSphere (z₂ : OnePoint ℂ)) ^ 2 =
      4 * ‖z₁ - z₂‖ ^ 2 / ((1 + ‖z₁‖ ^ 2) * (1 + ‖z₂‖ ^ 2)) := by
  rw [Subtype.dist_eq, OnePoint.coe_homeomorphSphere, OnePoint.coe_homeomorphSphere,
    EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_three]
  simp only [OnePoint.sphereCoords_coe, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, smul_eq_mul, Real.dist_eq, Complex.normSq_eq_norm_sq, sq_abs]
  have h1 : (1 + ‖z₁‖ ^ 2 : ℝ) ≠ 0 := by positivity
  have h2 : (1 + ‖z₂‖ ^ 2 : ℝ) ≠ 0 := by positivity
  have hreim₁ : z₁.re * z₁.re + z₁.im * z₁.im = ‖z₁‖ ^ 2 := by
    simpa [Complex.normSq_eq_norm_sq] using (Complex.normSq_apply z₁).symm
  have hreim₂ : z₂.re * z₂.re + z₂.im * z₂.im = ‖z₂‖ ^ 2 := by
    simpa [Complex.normSq_eq_norm_sq] using (Complex.normSq_apply z₂).symm
  have hsub : (z₁.re - z₂.re) * (z₁.re - z₂.re) + (z₁.im - z₂.im) * (z₁.im - z₂.im) =
      ‖z₁ - z₂‖ ^ 2 := by
    simpa [Complex.normSq_eq_norm_sq] using (Complex.normSq_apply (z₁ - z₂)).symm
  have hdot : 2 * (z₁.re * z₂.re + z₁.im * z₂.im) = ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 - ‖z₁ - z₂‖ ^ 2 := by
    linear_combination hreim₁ + hreim₂ - hsub
  field_simp
  linear_combination
    4 * (1 + ‖z₂‖ ^ 2) ^ 2 * hreim₁ + 4 * (1 + ‖z₁‖ ^ 2) ^ 2 * hreim₂ -
      4 * (1 + ‖z₁‖ ^ 2) * (1 + ‖z₂‖ ^ 2) * hdot

/-- The chordal distance of Definition 2.1 equals half the Euclidean chord distance on the unit
round sphere `OnePoint.homeomorphSphere : OnePoint ℂ ≃ₜ Metric.sphere 0 1`. -/
theorem chordalDist_eq_half_sphere_dist (p q : OnePoint ℂ) :
    chordalDist p q =
      (1 / 2 : ℝ) * dist (OnePoint.homeomorphSphere p) (OnePoint.homeomorphSphere q) := by
  have hnonneg : ∀ a b : OnePoint ℂ, 0 ≤ chordalDist a b := by
    intro a b
    induction a using OnePoint.rec with
    | infty =>
      induction b using OnePoint.rec with
      | infty => simp
      | coe z => rw [chordalDist_infty_coe_eq_inv_sqrt]; positivity
    | coe z₁ =>
      induction b using OnePoint.rec with
      | infty => rw [chordalDist_coe_infty_eq_inv_sqrt]; positivity
      | coe z₂ => rw [chordalDist_coe_coe]; positivity
  refine (sq_eq_sq₀ (hnonneg p q) (by positivity)).mp ?_
  rw [mul_pow]
  induction p using OnePoint.rec with
  | infty =>
    induction q using OnePoint.rec with
    | infty => simp
    | coe z =>
      rw [dist_comm, sphere_dist_sq_coe_infty, chordalDist_infty_coe_eq_inv_sqrt, inv_pow,
        Real.sq_sqrt (by positivity)]
      ring
  | coe z₁ =>
    induction q using OnePoint.rec with
    | infty =>
      rw [sphere_dist_sq_coe_infty, chordalDist_coe_infty_eq_inv_sqrt, inv_pow,
        Real.sq_sqrt (by positivity)]
      ring
    | coe z₂ =>
      rw [sphere_dist_sq_coe_coe, chordalDist_coe_coe, div_pow, Real.sq_sqrt (by positivity)]
      ring

theorem chordalDist_nonneg (p q : OnePoint ℂ) : 0 ≤ chordalDist p q := by
  rw [chordalDist_eq_half_sphere_dist]
  positivity

@[simp]
theorem chordalDist_self (p : OnePoint ℂ) : chordalDist p p = 0 := by
  simp [chordalDist_eq_half_sphere_dist]

theorem chordalDist_comm (p q : OnePoint ℂ) : chordalDist p q = chordalDist q p := by
  simp [chordalDist_eq_half_sphere_dist, dist_comm]

theorem chordalDist_triangle (p q r : OnePoint ℂ) :
    chordalDist p r ≤ chordalDist p q + chordalDist q r := by
  simp only [chordalDist_eq_half_sphere_dist]
  linarith [dist_triangle (OnePoint.homeomorphSphere p) (OnePoint.homeomorphSphere q)
    (OnePoint.homeomorphSphere r)]

@[simp]
theorem chordalDist_eq_zero {p q : OnePoint ℂ} : chordalDist p q = 0 ↔ p = q := by
  simp [chordalDist_eq_half_sphere_dist]

theorem chordalDist_le_one (p q : OnePoint ℂ) : chordalDist p q ≤ 1 := by
  rw [chordalDist_eq_half_sphere_dist, Subtype.dist_eq]
  have hp : dist (OnePoint.homeomorphSphere p : EuclideanSpace ℝ (Fin 3)) 0 = 1 := by
    simpa [dist_zero_right] using mem_sphere_zero_iff_norm.mp (OnePoint.homeomorphSphere p).2
  have hq : dist (OnePoint.homeomorphSphere q : EuclideanSpace ℝ (Fin 3)) 0 = 1 := by
    simpa [dist_zero_right] using mem_sphere_zero_iff_norm.mp (OnePoint.homeomorphSphere q).2
  have htri := dist_triangle_right
    (OnePoint.homeomorphSphere p : EuclideanSpace ℝ (Fin 3))
    (OnePoint.homeomorphSphere q : EuclideanSpace ℝ (Fin 3)) 0
  linarith

/-- Continuity of `chordalDist` on `OnePoint ℂ × OnePoint ℂ`. -/
theorem continuous_chordalDist :
    Continuous (fun pq : OnePoint ℂ × OnePoint ℂ ↦ chordalDist pq.1 pq.2) := by
  have heq : (fun pq : OnePoint ℂ × OnePoint ℂ ↦ chordalDist pq.1 pq.2) =
      fun pq ↦ (1 / 2 : ℝ) *
        dist (OnePoint.homeomorphSphere pq.1) (OnePoint.homeomorphSphere pq.2) :=
    funext fun pq ↦ chordalDist_eq_half_sphere_dist pq.1 pq.2
  rw [heq]
  exact continuous_const.mul
    ((OnePoint.homeomorphSphere.continuous.comp continuous_fst).dist
      (OnePoint.homeomorphSphere.continuous.comp continuous_snd))

/-- Open chordal ball `B_r(x) = {y ∈ OnePoint ℂ | chordalDist y x < r}` (Lemma 3.4). -/
def chordalBall (x : OnePoint ℂ) (r : ℝ) : Set (OnePoint ℂ) :=
  {y : OnePoint ℂ | chordalDist y x < r}

theorem mem_chordalBall_iff {x y : OnePoint ℂ} {r : ℝ} :
    y ∈ chordalBall x r ↔ chordalDist y x < r := Iff.rfl

theorem isOpen_chordalBall (x : OnePoint ℂ) (r : ℝ) : IsOpen (chordalBall x r) :=
  isOpen_lt (continuous_chordalDist.comp (continuous_id.prodMk continuous_const)) continuous_const

theorem chordalBall_mem_nhds {x : OnePoint ℂ} {r : ℝ} (hr : 0 < r) :
    chordalBall x r ∈ 𝓝 x :=
  (isOpen_chordalBall x r).mem_nhds (by simpa [chordalBall] using hr)

theorem exists_chordalBall_subset_nhds {x : OnePoint ℂ} {U : Set (OnePoint ℂ)} (hU : U ∈ 𝓝 x) :
    ∃ r > 0, chordalBall x r ⊆ U := by
  have hU' : OnePoint.homeomorphSphere '' U ∈ 𝓝 (OnePoint.homeomorphSphere x) :=
    OnePoint.homeomorphSphere.isOpenMap.image_mem_nhds hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU'
  refine ⟨ε / 2, half_pos hε, fun y hy ↦ ?_⟩
  rw [mem_chordalBall_iff, chordalDist_eq_half_sphere_dist] at hy
  have hy' : OnePoint.homeomorphSphere y ∈ Metric.ball (OnePoint.homeomorphSphere x) ε := by
    rw [Metric.mem_ball]
    linarith
  obtain ⟨z, hzU, hz⟩ := hball hy'
  exact OnePoint.homeomorphSphere.injective hz ▸ hzU

theorem isOpen_iff_chordalDist (s : Set (OnePoint ℂ)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, chordalDist x y < ε → y ∈ s := by
  refine ⟨fun hs x hx ↦ ?_, fun h ↦ isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_⟩
  · obtain ⟨ε, hε, hsub⟩ := exists_chordalBall_subset_nhds (hs.mem_nhds hx)
    exact ⟨ε, hε, fun y hy ↦ hsub (by simpa [mem_chordalBall_iff, chordalDist_comm] using hy)⟩
  · obtain ⟨ε, hε, hsub⟩ := h x hx
    exact mem_of_superset (chordalBall_mem_nhds hε) fun y hy ↦
      hsub y (by simpa [mem_chordalBall_iff, chordalDist_comm] using hy)

/-- The `MetricSpace (OnePoint ℂ)` induced by `chordalDist`, whose underlying topology agrees
definitionally with the one-point compactification topology on `OnePoint ℂ`. -/
@[instance_reducible]
noncomputable def chordalMetricSpace : MetricSpace (OnePoint ℂ) :=
  MetricSpace.ofDistTopology chordalDist chordalDist_self chordalDist_comm chordalDist_triangle
    isOpen_iff_chordalDist (fun _ _ ↦ chordalDist_eq_zero.mp)

scoped[Papers.arxiv_2603_03794.Chordal] attribute [instance] chordalMetricSpace

@[simp]
theorem chordalMetricSpace_dist_eq (x y : OnePoint ℂ) :
    @dist (OnePoint ℂ) chordalMetricSpace.toDist x y = chordalDist x y :=
  rfl

/-- Convergence in `OnePoint ℂ` is equivalent to `chordalDist` tending to `0`. -/
theorem tendsto_chordalDist_iff {ι : Type*} {l : Filter ι} {u : ι → OnePoint ℂ} {p : OnePoint ℂ} :
    Tendsto u l (𝓝 p) ↔ Tendsto (fun i ↦ chordalDist (u i) p) l (𝓝 0) := by
  have h1 : Tendsto u l (𝓝 p) ↔
      Tendsto (fun i ↦ dist (OnePoint.homeomorphSphere (u i)) (OnePoint.homeomorphSphere p)) l
        (𝓝 0) := by
    rw [← tendsto_iff_dist_tendsto_zero]
    refine ⟨fun h ↦ (OnePoint.homeomorphSphere.continuous.tendsto p).comp h, fun h ↦ ?_⟩
    have hcomp :=
      (OnePoint.homeomorphSphere.symm.continuous.tendsto (OnePoint.homeomorphSphere p)).comp h
    simpa [Function.comp_def] using hcomp
  rw [h1]
  simp only [chordalDist_eq_half_sphere_dist]
  refine ⟨fun h ↦ by simpa using h.const_mul (1 / 2 : ℝ), fun h ↦ ?_⟩
  simpa using h.const_mul (2 : ℝ)

/-- Uniform convergence on `S : Set (OnePoint ℂ)` with respect to `chordalDist`. -/
def TendstoUniformlyOnChordal (φn : ℕ → OnePoint ℂ → OnePoint ℂ) (φ : OnePoint ℂ → OnePoint ℂ)
    (S : Set (OnePoint ℂ)) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S, chordalDist (φ x) (φn n x) < ε

theorem tendstoUniformlyOnChordal_iff_sphere (φn : ℕ → OnePoint ℂ → OnePoint ℂ)
    (φ : OnePoint ℂ → OnePoint ℂ) (S : Set (OnePoint ℂ)) :
    TendstoUniformlyOnChordal φn φ S ↔
      TendstoUniformlyOn (fun n x ↦ OnePoint.homeomorphSphere (φn n x))
        (fun x ↦ OnePoint.homeomorphSphere (φ x)) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · filter_upwards [h (ε / 2) (half_pos hε)] with n hn x hx
    have hnx := hn x hx
    rw [chordalDist_eq_half_sphere_dist] at hnx
    linarith
  · filter_upwards [h (2 * ε) (by positivity)] with n hn x hx
    rw [chordalDist_eq_half_sphere_dist]
    linarith [hn x hx]

/-! ### Möbius action of $\mathrm{SL}(2,\mathbb{C})$ and $\mathrm{PSL}(2,\mathbb{C})$ (§2.1, §2.5)
-/

/-- The Möbius action of `A ∈ SL(2, ℂ)` on the Riemann sphere `OnePoint ℂ`, induced via
`PSL(2, ℂ)` (and coinciding with `Complex.mobiusMap`). -/
noncomputable def sl2Action (A : SL(2, ℂ)) (p : OnePoint ℂ) : OnePoint ℂ :=
  (A : PSL(2, ℂ)) • p

theorem sl2Action_def (A : SL(2, ℂ)) (p : OnePoint ℂ) :
    sl2Action A p = (A : PSL(2, ℂ)) • p := rfl

theorem sl2Action_eq_gl_smul (A : SL(2, ℂ)) (p : OnePoint ℂ) :
    sl2Action A p = (A : GL (Fin 2) ℂ) • p := by
  classical
  simp [sl2Action]

theorem sl2Action_eq_mobiusMap (A : SL(2, ℂ)) (p : OnePoint ℂ) :
    sl2Action A p = Complex.mobiusMap (A 0 0) (A 0 1) (A 1 0) (A 1 1) p := by
  classical
  rw [sl2Action_eq_gl_smul]
  induction p using OnePoint.rec with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite, Complex.mobiusMap_infty]
    rfl
  | coe z =>
    rw [OnePoint.smul_some_eq_ite, Complex.mobiusMap_coe]
    rfl

@[simp]
theorem sl2Action_infty (A : SL(2, ℂ)) :
    sl2Action A ∞ = if A 1 0 = 0 then ∞ else ((A 0 0 / A 1 0 : ℂ) : OnePoint ℂ) := by
  rw [sl2Action_eq_mobiusMap, Complex.mobiusMap_infty]

@[simp]
theorem sl2Action_coe (A : SL(2, ℂ)) (z : ℂ) :
    sl2Action A (z : OnePoint ℂ) =
      if A 1 0 * z + A 1 1 = 0 then ∞
      else (((A 0 0 * z + A 0 1) / (A 1 0 * z + A 1 1) : ℂ) : OnePoint ℂ) := by
  rw [sl2Action_eq_mobiusMap, Complex.mobiusMap_coe]

@[simp]
theorem sl2Action_one (p : OnePoint ℂ) : sl2Action 1 p = p := by
  simp [sl2Action]

theorem sl2Action_mul (A B : SL(2, ℂ)) (p : OnePoint ℂ) :
    sl2Action (A * B) p = sl2Action A (sl2Action B p) := by
  simp [sl2Action, mul_smul]

theorem sl2Action_iterate (A : SL(2, ℂ)) (n : ℕ) (p : OnePoint ℂ) :
    (sl2Action A)^[n] p = sl2Action (A ^ n) p := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, pow_succ, sl2Action_mul, ih]

theorem sl2Action_inv (A : SL(2, ℂ)) (p : OnePoint ℂ) :
    sl2Action A⁻¹ (sl2Action A p) = p := by
  rw [← sl2Action_mul, inv_mul_cancel, sl2Action_one]

private lemma sl2_det_fin_two (A : SL(2, ℂ)) :
    A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0 := by
  have h := A.det_ne_zero
  rw [Matrix.det_fin_two] at h
  exact h

/-- Every element of `SL(2, ℂ)` acts as a homeomorphism on `OnePoint ℂ`. -/
noncomputable def homeomorph_sl2Action (A : SL(2, ℂ)) : OnePoint ℂ ≃ₜ OnePoint ℂ where
  toFun := sl2Action A
  invFun := sl2Action A⁻¹
  left_inv := sl2Action_inv A
  right_inv p := by rw [← sl2Action_mul, mul_inv_cancel, sl2Action_one]
  continuous_toFun := by
    have heq : sl2Action A =
        Complex.mobiusHomeomorph (a := A 0 0) (b := A 0 1) (c := A 1 0) (d := A 1 1)
          (sl2_det_fin_two A) :=
      funext (sl2Action_eq_mobiusMap A)
    rw [heq]
    exact (Complex.mobiusHomeomorph _).continuous
  continuous_invFun := by
    have heq : sl2Action A⁻¹ =
        Complex.mobiusHomeomorph (a := A⁻¹ 0 0) (b := A⁻¹ 0 1) (c := A⁻¹ 1 0) (d := A⁻¹ 1 1)
          (sl2_det_fin_two A⁻¹) :=
      funext (sl2Action_eq_mobiusMap A⁻¹)
    rw [heq]
    exact (Complex.mobiusHomeomorph _).continuous

theorem continuous_sl2Action (A : SL(2, ℂ)) : Continuous (sl2Action A) :=
  (homeomorph_sl2Action A).continuous

private lemma continuous_sl2_entry (i j : Fin 2) :
    Continuous (fun A : SL(2, ℂ) ↦ (A : Matrix (Fin 2) (Fin 2) ℂ) i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

private lemma continuousAt_sl2Action_uncurry_of_ne {A₀ : SL(2, ℂ)} {z₀ : ℂ}
    (hden : A₀ 1 0 * z₀ + A₀ 1 1 ≠ 0) :
    ContinuousAt (fun p : SL(2, ℂ) × OnePoint ℂ ↦ sl2Action p.1 p.2) (A₀, (z₀ : OnePoint ℂ)) := by
  let den : SL(2, ℂ) × ℂ → ℂ := fun q ↦ q.1 1 0 * q.2 + q.1 1 1
  let num : SL(2, ℂ) × ℂ → ℂ := fun q ↦ q.1 0 0 * q.2 + q.1 0 1
  have hden_cont : Continuous den :=
    (((continuous_sl2_entry 1 0).comp continuous_fst).mul continuous_snd).add
      ((continuous_sl2_entry 1 1).comp continuous_fst)
  have hnum_cont : Continuous num :=
    (((continuous_sl2_entry 0 0).comp continuous_fst).mul continuous_snd).add
      ((continuous_sl2_entry 0 1).comp continuous_fst)
  let U : Set (SL(2, ℂ) × ℂ) := {q | den q ≠ 0}
  have hU_open : IsOpen U := isOpen_ne.preimage hden_cont
  have hq₀ : (A₀, z₀) ∈ U := hden
  have hcont_U : ContinuousOn (fun q : SL(2, ℂ) × ℂ ↦ ((num q / den q : ℂ) : OnePoint ℂ)) U :=
    OnePoint.continuous_coe.comp_continuousOn
      (hnum_cont.continuousOn.div hden_cont.continuousOn fun _ hq ↦ hq)
  have hAt_U : ContinuousAt (fun q : SL(2, ℂ) × ℂ ↦ ((num q / den q : ℂ) : OnePoint ℂ))
      (A₀, z₀) :=
    hcont_U.continuousAt (hU_open.mem_nhds hq₀)
  have hmap : ContinuousAt (fun q : SL(2, ℂ) × ℂ ↦ sl2Action q.1 (q.2 : OnePoint ℂ))
      (A₀, z₀) := by
    refine hAt_U.congr ?_
    filter_upwards [hU_open.mem_nhds hq₀] with q (hq : den q ≠ 0)
    rw [sl2Action_coe]
    simp [den, num, hq]
  have hopen_emb : Topology.IsOpenEmbedding
      (fun q : SL(2, ℂ) × ℂ ↦ (q.1, (q.2 : OnePoint ℂ))) :=
    Topology.IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
  have hmap' : ContinuousAt
      ((fun p : SL(2, ℂ) × OnePoint ℂ ↦ sl2Action p.1 p.2) ∘
        fun q : SL(2, ℂ) × ℂ ↦ (q.1, (q.2 : OnePoint ℂ))) (A₀, z₀) := hmap
  exact hopen_emb.continuousAt_iff.mp hmap'

private noncomputable def weylSL2 : SL(2, ℂ) :=
  ⟨Matrix.of ![![0, -1], ![1, 0]], by simp [Matrix.det_fin_two]⟩

private lemma weylSL2_coe_apply (i j : Fin 2) :
    (weylSL2 : Matrix (Fin 2) (Fin 2) ℂ) i j = (![![0, -1], ![1, 0]] : Fin 2 → Fin 2 → ℂ) i j :=
  rfl

private lemma weylSL2_mul_entry_one_zero (A : SL(2, ℂ)) :
    (weylSL2 * A) 1 0 = A 0 0 := by
  change ((weylSL2 : Matrix (Fin 2) (Fin 2) ℂ) * (A : Matrix (Fin 2) (Fin 2) ℂ)) 1 0 = A 0 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, weylSL2_coe_apply, Matrix.cons_val_one,
    Matrix.cons_val_zero, one_mul, zero_mul, add_zero]

private lemma weylSL2_mul_entry_one_one (A : SL(2, ℂ)) :
    (weylSL2 * A) 1 1 = A 0 1 := by
  change ((weylSL2 : Matrix (Fin 2) (Fin 2) ℂ) * (A : Matrix (Fin 2) (Fin 2) ℂ)) 1 1 = A 0 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, weylSL2_coe_apply, Matrix.cons_val_one,
    Matrix.cons_val_zero, one_mul, zero_mul, add_zero]

private lemma weylSL2_action_infty : sl2Action weylSL2 ∞ = ((0 : ℂ) : OnePoint ℂ) := by
  rw [sl2Action_infty]
  have h10 : weylSL2 1 0 = (1 : ℂ) := weylSL2_coe_apply 1 0
  have h00 : weylSL2 0 0 = (0 : ℂ) := weylSL2_coe_apply 0 0
  simp [h10, h00]

private lemma continuous_sl2_leftMul (W : SL(2, ℂ)) :
    Continuous (fun A : SL(2, ℂ) ↦ W * A) :=
  continuous_induced_rng.mpr (continuous_const.mul continuous_subtype_val)

private lemma continuous_sl2_rightMul (W : SL(2, ℂ)) :
    Continuous (fun A : SL(2, ℂ) ↦ A * W) :=
  continuous_induced_rng.mpr (continuous_subtype_val.mul continuous_const)

/-- Joint continuity of the `SL(2, ℂ)` action on `SL(2, ℂ) × OnePoint ℂ`. -/
theorem continuous_sl2Action_uncurry :
    Continuous (fun p : SL(2, ℂ) × OnePoint ℂ ↦ sl2Action p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨A₀, x₀⟩
  have hcontAt_coe : ∀ (B₀ : SL(2, ℂ)) (w₀ : ℂ),
      ContinuousAt (fun p : SL(2, ℂ) × OnePoint ℂ ↦ sl2Action p.1 p.2)
        (B₀, (w₀ : OnePoint ℂ)) := by
    intro B₀ w₀
    by_cases hden : B₀ 1 0 * w₀ + B₀ 1 1 = 0
    · have hden' : (weylSL2 * B₀) 1 0 * w₀ + (weylSL2 * B₀) 1 1 ≠ 0 := by
        rw [weylSL2_mul_entry_one_zero, weylSL2_mul_entry_one_one]
        have hdet := sl2_det_fin_two B₀
        intro hnum
        have h0 : B₀ 1 1 = -(B₀ 1 0 * w₀) := eq_neg_of_add_eq_zero_right hden
        have h1 : B₀ 0 1 = -(B₀ 0 0 * w₀) := eq_neg_of_add_eq_zero_right hnum
        apply hdet
        rw [h0, h1]
        ring
      have h1 : Tendsto (fun p : SL(2, ℂ) × OnePoint ℂ ↦ (weylSL2 * p.1, p.2))
          (𝓝 (B₀, (w₀ : OnePoint ℂ))) (𝓝 (weylSL2 * B₀, (w₀ : OnePoint ℂ))) :=
        ((continuous_sl2_leftMul weylSL2).prodMap continuous_id).continuousAt
      have h2 : Tendsto (fun p : SL(2, ℂ) × OnePoint ℂ ↦ sl2Action p.1 p.2)
          (𝓝 (weylSL2 * B₀, (w₀ : OnePoint ℂ)))
          (𝓝 (sl2Action (weylSL2 * B₀) (w₀ : OnePoint ℂ))) :=
        continuousAt_sl2Action_uncurry_of_ne hden'
      have h3 : Tendsto (sl2Action weylSL2⁻¹)
          (𝓝 (sl2Action (weylSL2 * B₀) (w₀ : OnePoint ℂ)))
          (𝓝 (sl2Action weylSL2⁻¹ (sl2Action (weylSL2 * B₀) (w₀ : OnePoint ℂ)))) :=
        (continuous_sl2Action weylSL2⁻¹).continuousAt
      have hcomp := (h3.comp h2).comp h1
      rw [ContinuousAt]
      simpa only [Function.comp_def, ← sl2Action_mul, ← mul_assoc, inv_mul_cancel, one_mul]
        using hcomp
    · exact continuousAt_sl2Action_uncurry_of_ne hden
  induction x₀ using OnePoint.rec with
  | coe z₀ => exact hcontAt_coe A₀ z₀
  | infty =>
    have h1 : Tendsto (fun p : SL(2, ℂ) × OnePoint ℂ ↦
        (p.1 * weylSL2⁻¹, sl2Action weylSL2 p.2))
        (𝓝 (A₀, ∞)) (𝓝 (A₀ * weylSL2⁻¹, sl2Action weylSL2 ∞)) :=
      ((continuous_sl2_rightMul weylSL2⁻¹).prodMap (continuous_sl2Action weylSL2)).continuousAt
    have h2 : Tendsto (fun p : SL(2, ℂ) × OnePoint ℂ ↦ sl2Action p.1 p.2)
        (𝓝 (A₀ * weylSL2⁻¹, sl2Action weylSL2 ∞))
        (𝓝 (sl2Action (A₀ * weylSL2⁻¹) (sl2Action weylSL2 ∞))) := by
      rw [weylSL2_action_infty]
      exact hcontAt_coe (A₀ * weylSL2⁻¹) 0
    have hcomp := h2.comp h1
    rw [ContinuousAt]
    simpa only [Function.comp_def, ← sl2Action_mul, mul_assoc, inv_mul_cancel, mul_one]
      using hcomp

/-- Faithfulness of the `PSL(2, ℂ)` action on `OnePoint ℂ` (§2.5): if `g • x = x` for all
`x : OnePoint ℂ`, then `g = 1`. -/
theorem psl2_faithful_on_onePoint {g : PSL(2, ℂ)} (hg : ∀ x : OnePoint ℂ, g • x = x) :
    g = 1 := by
  classical
  induction g using QuotientGroup.induction_on with
  | H A =>
    have h0 : (A : GL (Fin 2) ℂ) • ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
      simpa [OnePoint.pslMk_smul] using hg ((0 : ℂ) : OnePoint ℂ)
    have h1 : (A : GL (Fin 2) ℂ) • ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
      simpa [OnePoint.pslMk_smul] using hg ((1 : ℂ) : OnePoint ℂ)
    have hinf : (A : GL (Fin 2) ℂ) • (∞ : OnePoint ℂ) = ∞ := by
      simpa [OnePoint.pslMk_smul] using hg ∞
    have hcent := TauCeti.mem_center_of_smul_zero_one_infty_eq_self h0 h1 hinf
    rw [Subgroup.mem_center_iff] at hcent
    have hAcent : A ∈ Subgroup.center (SL(2, ℂ)) := by
      rw [Subgroup.mem_center_iff]
      intro B
      ext i j
      have hB := congr_arg (fun M : GL (Fin 2) ℂ ↦ (M : Matrix (Fin 2) (Fin 2) ℂ) i j)
        (hcent (B : GL (Fin 2) ℂ))
      simpa using hB
    exact (QuotientGroup.eq_one_iff A).mpr hAcent

/-- Two-transitivity of `PSL(2, ℂ)` on `OnePoint ℂ`: any two distinct points `a ≠ b` are the images
of `0` and `∞` under some `h ∈ PSL(2, ℂ)`. -/
theorem exists_psl2_smul_zero_infty_eq {a b : OnePoint ℂ} (hab : a ≠ b) :
    ∃ h : PSL(2, ℂ), h • ((0 : ℂ) : OnePoint ℂ) = a ∧ h • ∞ = b := by
  classical
  obtain ⟨g, hdet, hg0, hginf⟩ := OnePoint.exists_smul_zero_infty_eq hab
  let A : SL(2, ℂ) := ⟨(g : Matrix (Fin 2) (Fin 2) ℂ), hdet⟩
  have hAg : (A : GL (Fin 2) ℂ) = g := by ext i j; rfl
  refine ⟨(A : PSL(2, ℂ)), ?_, ?_⟩
  · simpa [OnePoint.pslMk_smul, hAg] using hg0
  · simpa [OnePoint.pslMk_smul, hAg] using hginf

/-- Two-transitivity of `PSL(2, ℂ)` on `OnePoint ℂ`: any two distinct points `p ≠ q` are sent to
`0` and `∞` by some `h ∈ PSL(2, ℂ)`. -/
theorem exists_psl2_smul_eq_zero_infty {p q : OnePoint ℂ} (hpq : p ≠ q) :
    ∃ h : PSL(2, ℂ), h • p = ((0 : ℂ) : OnePoint ℂ) ∧ h • q = ∞ := by
  obtain ⟨g, hg0, hginf⟩ := exists_psl2_smul_zero_infty_eq hpq
  refine ⟨g⁻¹, ?_, ?_⟩
  · rw [← hg0, inv_smul_smul]
  · rw [← hginf, inv_smul_smul]

/-- Three-transitivity of `PSL(2, ℂ)` on `OnePoint ℂ` (§2.5): any three distinct points
`q₁, q₂, q₃` are the images of `0, 1, ∞` under some `h ∈ PSL(2, ℂ)`. -/
theorem exists_psl2_smul_zero_one_infty_eq {q₁ q₂ q₃ : OnePoint ℂ}
    (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃) :
    ∃ h : PSL(2, ℂ),
      h • ((0 : ℂ) : OnePoint ℂ) = q₁ ∧ h • ((1 : ℂ) : OnePoint ℂ) = q₂ ∧ h • ∞ = q₃ := by
  classical
  obtain ⟨a, b, c, d, hdet, h0, h1, hinf⟩ := Complex.exists_mobius_zero_one_infty_eq h12 h13 h23
  let Δ : ℂ := a * d - b * c
  have hΔ : Δ ≠ 0 := hdet
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq Δ⁻¹ zero_lt_two
  have hs_sq : s * s = Δ⁻¹ := by simpa [sq] using hs
  have hs_ne : s ≠ 0 := by
    intro hsz
    rw [hsz, zero_mul] at hs_sq
    exact inv_ne_zero hΔ hs_sq.symm
  let A : SL(2, ℂ) := ⟨Matrix.of ![![s * a, s * b], ![s * c, s * d]], by
    rw [Matrix.det_fin_two]
    calc (s * a) * (s * d) - (s * b) * (s * c)
        = (s * s) * Δ := by dsimp [Δ]; ring
      _ = Δ⁻¹ * Δ := by rw [hs_sq]
      _ = 1 := inv_mul_cancel₀ hΔ⟩
  have hact (p : OnePoint ℂ) : (A : PSL(2, ℂ)) • p = Complex.mobiusMap a b c d p := by
    change sl2Action A p = Complex.mobiusMap a b c d p
    rw [sl2Action_eq_mobiusMap]
    induction p using OnePoint.rec with
    | infty =>
      simp only [Complex.mobiusMap_infty, A, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_eq_zero, hs_ne, false_or]
      split_ifs with hc
      · rfl
      · congr 1; exact mul_div_mul_left a c hs_ne
    | coe z =>
      simp only [Complex.mobiusMap_coe, A, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have hfac : s * c * z + s * d = s * (c * z + d) := by ring
      have hfac' : s * a * z + s * b = s * (a * z + b) := by ring
      simp only [hfac, hfac', mul_eq_zero, hs_ne, false_or]
      split_ifs with hz
      · rfl
      · congr 1; exact mul_div_mul_left _ _ hs_ne
  exact ⟨(A : PSL(2, ℂ)), by simpa [hact] using h0, by simpa [hact] using h1,
    by simpa [hact] using hinf⟩

/-! ### Chordal Lipschitz and $\mathrm{SU}(2)$-isometry estimates -/

private lemma chordal_cauchy_schwarz_fin_two (A : SL(2, ℂ)) (u₁ u₂ : ℂ) :
    ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 ≤
      (‖A 0 0‖ ^ 2 + ‖A 0 1‖ ^ 2 + ‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2) *
        (‖A 0 0 * u₁ + A 0 1 * u₂‖ ^ 2 + ‖A 1 0 * u₁ + A 1 1 * u₂‖ ^ 2) := by
  let v₁ := A 0 0 * u₁ + A 0 1 * u₂
  let v₂ := A 1 0 * u₁ + A 1 1 * u₂
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    rw [← Matrix.det_fin_two (A : Matrix (Fin 2) (Fin 2) ℂ)]
    exact A.2
  have hu₁ : u₁ = A 1 1 * v₁ - A 0 1 * v₂ := by
    dsimp [v₁, v₂]; linear_combination -u₁ * hdet
  have hu₂ : u₂ = -A 1 0 * v₁ + A 0 0 * v₂ := by
    dsimp [v₁, v₂]; linear_combination -u₂ * hdet
  have hcs (x₁ x₂ y₁ y₂ : ℂ) : ‖x₁ * y₁ + x₂ * y₂‖ ^ 2 ≤ (‖x₁‖ ^ 2 + ‖x₂‖ ^ 2) *
      (‖y₁‖ ^ 2 + ‖y₂‖ ^ 2) := by
    have htri : ‖x₁ * y₁ + x₂ * y₂‖ ≤ ‖x₁‖ * ‖y₁‖ + ‖x₂‖ * ‖y₂‖ :=
      (norm_add_le _ _).trans (by simp)
    have h1 : ‖x₁ * y₁ + x₂ * y₂‖ ^ 2 ≤ (‖x₁‖ * ‖y₁‖ + ‖x₂‖ * ‖y₂‖) ^ 2 := by gcongr
    have h2 : (‖x₁‖ * ‖y₁‖ + ‖x₂‖ * ‖y₂‖) ^ 2 ≤ (‖x₁‖ ^ 2 + ‖x₂‖ ^ 2) *
        (‖y₁‖ ^ 2 + ‖y₂‖ ^ 2) := by
      nlinarith [sq_nonneg (‖x₁‖ * ‖y₂‖ - ‖x₂‖ * ‖y₁‖)]
    exact h1.trans h2
  have h1 : ‖u₁‖ ^ 2 ≤ (‖A 1 1‖ ^ 2 + ‖A 0 1‖ ^ 2) * (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2) := by
    rw [hu₁, sub_eq_add_neg, ← neg_mul]
    simpa [norm_neg] using hcs (A 1 1) (-A 0 1) v₁ v₂
  have h2 : ‖u₂‖ ^ 2 ≤ (‖A 1 0‖ ^ 2 + ‖A 0 0‖ ^ 2) * (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2) := by
    rw [hu₂]
    simpa [norm_neg] using hcs (-A 1 0) (A 0 0) v₁ v₂
  linarith

private noncomputable def homVec (p : OnePoint ℂ) : ℂ × ℂ :=
  OnePoint.rec (1, 0) (fun z : ℂ ↦ (z, 1)) p

private lemma homVec_infty : homVec ∞ = (1, 0) := rfl

private lemma homVec_coe (z : ℂ) : homVec (z : OnePoint ℂ) = (z, 1) := rfl

private noncomputable def homDist (u v : ℂ × ℂ) : ℝ :=
  ‖u.1 * v.2 - u.2 * v.1‖ / Real.sqrt ((‖u.1‖ ^ 2 + ‖u.2‖ ^ 2) * (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2))

private lemma homVec_norm_pos (p : OnePoint ℂ) :
    0 < ‖(homVec p).1‖ ^ 2 + ‖(homVec p).2‖ ^ 2 := by
  induction p using OnePoint.rec with
  | infty => simp [homVec_infty]
  | coe z =>
    rw [homVec_coe]
    change 0 < ‖z‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2
    simp only [norm_one, one_pow]
    positivity

private lemma chordalDist_eq_homDist (p q : OnePoint ℂ) :
    chordalDist p q = homDist (homVec p) (homVec q) := by
  induction p using OnePoint.rec with
  | infty =>
    induction q using OnePoint.rec with
    | infty => simp [homDist, homVec_infty]
    | coe z =>
      rw [chordalDist_infty_coe_eq_inv_sqrt]
      simp [homDist, homVec_infty, homVec_coe, add_comm]
  | coe z₁ =>
    induction q using OnePoint.rec with
    | infty =>
      rw [chordalDist_coe_infty_eq_inv_sqrt]
      simp [homDist, homVec_infty, homVec_coe, add_comm]
    | coe z₂ =>
      rw [chordalDist_coe_coe]
      simp [homDist, homVec_coe, add_comm]

private lemma homDist_smul_left {c : ℂ} (hc : c ≠ 0) (u v : ℂ × ℂ) :
    homDist (c * u.1, c * u.2) v = homDist u v := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hnum : ‖(c * u.1) * v.2 - (c * u.2) * v.1‖ = ‖c‖ * ‖u.1 * v.2 - u.2 * v.1‖ := by
    rw [← norm_mul]
    congr 1
    ring
  have hden : Real.sqrt ((‖c * u.1‖ ^ 2 + ‖c * u.2‖ ^ 2) * (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2)) =
      ‖c‖ * Real.sqrt ((‖u.1‖ ^ 2 + ‖u.2‖ ^ 2) * (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2)) := by
    have hfac : (‖c * u.1‖ ^ 2 + ‖c * u.2‖ ^ 2) * (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) =
        ‖c‖ ^ 2 * ((‖u.1‖ ^ 2 + ‖u.2‖ ^ 2) * (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2)) := by
      simp only [norm_mul, mul_pow]
      ring
    rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc_pos.le]
  dsimp [homDist]
  rw [hnum, hden]
  exact mul_div_mul_left _ _ hc_pos.ne'

private lemma homDist_smul_right {c : ℂ} (hc : c ≠ 0) (u v : ℂ × ℂ) :
    homDist u (c * v.1, c * v.2) = homDist u v := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hnum : ‖u.1 * (c * v.2) - u.2 * (c * v.1)‖ = ‖c‖ * ‖u.1 * v.2 - u.2 * v.1‖ := by
    rw [← norm_mul]
    congr 1
    ring
  have hden : Real.sqrt ((‖u.1‖ ^ 2 + ‖u.2‖ ^ 2) * (‖c * v.1‖ ^ 2 + ‖c * v.2‖ ^ 2)) =
      ‖c‖ * Real.sqrt ((‖u.1‖ ^ 2 + ‖u.2‖ ^ 2) * (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2)) := by
    have hfac : (‖u.1‖ ^ 2 + ‖u.2‖ ^ 2) * (‖c * v.1‖ ^ 2 + ‖c * v.2‖ ^ 2) =
        ‖c‖ ^ 2 * ((‖u.1‖ ^ 2 + ‖u.2‖ ^ 2) * (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2)) := by
      simp only [norm_mul, mul_pow]
      ring
    rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc_pos.le]
  dsimp [homDist]
  rw [hnum, hden]
  exact mul_div_mul_left _ _ hc_pos.ne'

private noncomputable def sl2HomMul (A : SL(2, ℂ)) (u : ℂ × ℂ) : ℂ × ℂ :=
  (A 0 0 * u.1 + A 0 1 * u.2, A 1 0 * u.1 + A 1 1 * u.2)

private lemma sl2HomMul_homVec (A : SL(2, ℂ)) (p : OnePoint ℂ) :
    ∃ c : ℂ, c ≠ 0 ∧ sl2HomMul A (homVec p) =
      (c * (homVec (sl2Action A p)).1, c * (homVec (sl2Action A p)).2) := by
  induction p using OnePoint.rec with
  | infty =>
    rw [sl2Action_infty]
    by_cases hc : A 1 0 = 0
    · have ha : A 0 0 ≠ 0 := by
        intro ha0
        have hdet := sl2_det_fin_two A
        simp [ha0, hc] at hdet
      refine ⟨A 0 0, ha, ?_⟩
      simp [sl2HomMul, homVec_infty, hc]
    · refine ⟨A 1 0, hc, ?_⟩
      simp [sl2HomMul, homVec_infty, homVec_coe, hc, mul_div_cancel₀ _ hc]
  | coe z =>
    rw [sl2Action_coe]
    by_cases hz : A 1 0 * z + A 1 1 = 0
    · have hnum : A 0 0 * z + A 0 1 ≠ 0 := by
        intro hnum0
        apply sl2_det_fin_two A
        linear_combination A 0 0 * hz - A 1 0 * hnum0
      refine ⟨A 0 0 * z + A 0 1, hnum, ?_⟩
      simp [sl2HomMul, homVec_infty, homVec_coe, hz]
    · refine ⟨A 1 0 * z + A 1 1, hz, ?_⟩
      simp [sl2HomMul, homVec_coe, hz, mul_div_cancel₀ _ hz]

/-- Every `A ∈ SL(2, ℂ)` acts globally Lipschitz on `(OnePoint ℂ, chordalDist)` with explicit
Frobenius bound `‖A‖_F² = ∑ i j, ‖A i j‖ ^ 2`. -/
theorem chordalDist_sl2Action_le (A : SL(2, ℂ)) (x y : OnePoint ℂ) :
    chordalDist (sl2Action A x) (sl2Action A y) ≤
      (‖A 0 0‖ ^ 2 + ‖A 0 1‖ ^ 2 + ‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2) * chordalDist x y := by
  set F : ℝ := ‖A 0 0‖ ^ 2 + ‖A 0 1‖ ^ 2 + ‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2
  have hF_nonneg : 0 ≤ F := by positivity
  obtain ⟨cx, hcx, hAx⟩ := sl2HomMul_homVec A x
  obtain ⟨cy, hcy, hAy⟩ := sl2HomMul_homVec A y
  rw [chordalDist_eq_homDist, chordalDist_eq_homDist]
  have hhom : homDist (homVec (sl2Action A x)) (homVec (sl2Action A y)) =
      homDist (sl2HomMul A (homVec x)) (sl2HomMul A (homVec y)) := by
    rw [hAx, hAy, homDist_smul_left hcx, homDist_smul_right hcy]
  rw [hhom]
  dsimp [homDist, sl2HomMul]
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    rw [← Matrix.det_fin_two (A : Matrix (Fin 2) (Fin 2) ℂ)]
    exact A.2
  have hnum_eq :
      (A 0 0 * (homVec x).1 + A 0 1 * (homVec x).2) *
          (A 1 0 * (homVec y).1 + A 1 1 * (homVec y).2) -
        (A 1 0 * (homVec x).1 + A 1 1 * (homVec x).2) *
          (A 0 0 * (homVec y).1 + A 0 1 * (homVec y).2) =
      (homVec x).1 * (homVec y).2 - (homVec x).2 * (homVec y).1 := by
    linear_combination ((homVec x).1 * (homVec y).2 - (homVec x).2 * (homVec y).1) * hdet
  rw [hnum_eq]
  have hx_pos := homVec_norm_pos x
  have hy_pos := homVec_norm_pos y
  have hcs_x := chordal_cauchy_schwarz_fin_two A (homVec x).1 (homVec x).2
  have hcs_y := chordal_cauchy_schwarz_fin_two A (homVec y).1 (homVec y).2
  have hAx_pos : 0 < ‖A 0 0 * (homVec x).1 + A 0 1 * (homVec x).2‖ ^ 2 +
      ‖A 1 0 * (homVec x).1 + A 1 1 * (homVec x).2‖ ^ 2 := by
    by_contra h0
    have hle := le_of_not_gt h0
    linarith [mul_nonpos_of_nonneg_of_nonpos hF_nonneg hle]
  have hAy_pos : 0 < ‖A 0 0 * (homVec y).1 + A 0 1 * (homVec y).2‖ ^ 2 +
      ‖A 1 0 * (homVec y).1 + A 1 1 * (homVec y).2‖ ^ 2 := by
    by_contra h0
    have hle := le_of_not_gt h0
    linarith [mul_nonpos_of_nonneg_of_nonpos hF_nonneg hle]
  have hden_le :
      Real.sqrt ((‖(homVec x).1‖ ^ 2 + ‖(homVec x).2‖ ^ 2) *
        (‖(homVec y).1‖ ^ 2 + ‖(homVec y).2‖ ^ 2)) ≤
      F * Real.sqrt ((‖A 0 0 * (homVec x).1 + A 0 1 * (homVec x).2‖ ^ 2 +
          ‖A 1 0 * (homVec x).1 + A 1 1 * (homVec x).2‖ ^ 2) *
        (‖A 0 0 * (homVec y).1 + A 0 1 * (homVec y).2‖ ^ 2 +
          ‖A 1 0 * (homVec y).1 + A 1 1 * (homVec y).2‖ ^ 2)) := by
    have hsq :
        (‖(homVec x).1‖ ^ 2 + ‖(homVec x).2‖ ^ 2) *
          (‖(homVec y).1‖ ^ 2 + ‖(homVec y).2‖ ^ 2) ≤
        F ^ 2 * ((‖A 0 0 * (homVec x).1 + A 0 1 * (homVec x).2‖ ^ 2 +
            ‖A 1 0 * (homVec x).1 + A 1 1 * (homVec x).2‖ ^ 2) *
          (‖A 0 0 * (homVec y).1 + A 0 1 * (homVec y).2‖ ^ 2 +
            ‖A 1 0 * (homVec y).1 + A 1 1 * (homVec y).2‖ ^ 2)) := by
      calc (‖(homVec x).1‖ ^ 2 + ‖(homVec x).2‖ ^ 2) *
            (‖(homVec y).1‖ ^ 2 + ‖(homVec y).2‖ ^ 2)
          ≤ (F * (‖A 0 0 * (homVec x).1 + A 0 1 * (homVec x).2‖ ^ 2 +
              ‖A 1 0 * (homVec x).1 + A 1 1 * (homVec x).2‖ ^ 2)) *
            (F * (‖A 0 0 * (homVec y).1 + A 0 1 * (homVec y).2‖ ^ 2 +
              ‖A 1 0 * (homVec y).1 + A 1 1 * (homVec y).2‖ ^ 2)) :=
            mul_le_mul hcs_x hcs_y (by positivity) (by positivity)
        _ = _ := by ring
    rw [← Real.sqrt_sq hF_nonneg, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt hsq
  have hden_pos :
      0 < Real.sqrt ((‖A 0 0 * (homVec x).1 + A 0 1 * (homVec x).2‖ ^ 2 +
          ‖A 1 0 * (homVec x).1 + A 1 1 * (homVec x).2‖ ^ 2) *
        (‖A 0 0 * (homVec y).1 + A 0 1 * (homVec y).2‖ ^ 2 +
          ‖A 1 0 * (homVec y).1 + A 1 1 * (homVec y).2‖ ^ 2)) :=
    Real.sqrt_pos.mpr (mul_pos hAx_pos hAy_pos)
  have hden_orig_pos :
      0 < Real.sqrt ((‖(homVec x).1‖ ^ 2 + ‖(homVec x).2‖ ^ 2) *
        (‖(homVec y).1‖ ^ 2 + ‖(homVec y).2‖ ^ 2)) :=
    Real.sqrt_pos.mpr (mul_pos hx_pos hy_pos)
  rw [div_le_iff₀ hden_pos, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hden_orig_pos,
    mul_comm F, mul_assoc]
  exact mul_le_mul_of_nonneg_left hden_le (norm_nonneg _)

/-- Every `h ∈ PSL(2, ℂ)` acts globally Lipschitz on `(OnePoint ℂ, chordalDist)`. -/
theorem exists_chordal_lipschitz_psl2 (h : PSL(2, ℂ)) :
    ∃ L > 0, ∀ x y : OnePoint ℂ, chordalDist (h • x) (h • y) ≤ L * chordalDist x y := by
  induction h using QuotientGroup.induction_on with | H A =>
  refine ⟨‖A 0 0‖ ^ 2 + ‖A 0 1‖ ^ 2 + ‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2 + 1, by positivity,
    fun x y ↦ ?_⟩
  have hle := chordalDist_sl2Action_le A x y
  have hnn : 0 ≤ chordalDist x y := chordalDist_nonneg x y
  change chordalDist (sl2Action A x) (sl2Action A y) ≤ _
  nlinarith

/-- Every element of `SU(2)` acts by a chordal isometry on `OnePoint ℂ` (since `SU(2)` acts on
the round sphere `S²` by orthogonal rotations `SU2.toSO3`). -/
theorem chordalDist_su2_smul (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) (x y : OnePoint ℂ) :
    chordalDist ((Matrix.specialUnitaryGroup.toPSL U : PSL(2, ℂ)) • x)
      ((Matrix.specialUnitaryGroup.toPSL U : PSL(2, ℂ)) • y) = chordalDist x y := by
  rw [chordalDist_eq_half_sphere_dist, chordalDist_eq_half_sphere_dist]
  congr 1
  rw [Subtype.dist_eq, Subtype.dist_eq, OnePoint.coe_homeomorphSphere,
    OnePoint.coe_homeomorphSphere, OnePoint.coe_homeomorphSphere, OnePoint.coe_homeomorphSphere]
  let R := TauCeti.SU2.toSO3 U
  have hR : (R : Matrix (Fin 3) (Fin 3) ℝ) ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).1
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  simp only [Matrix.specialUnitaryGroup.sphereCoords_toPSL_smul, Real.dist_eq, sq_abs]
  have hv : ∀ v : Fin 3 → ℝ,
      ∑ i : Fin 3, ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) i ^ 2 = ∑ i : Fin 3, v i ^ 2 := by
    intro v
    have hRR : (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (R : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
      simpa [Matrix.mem_orthogonalGroup_iff'] using hR
    have hdot : ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) ⬝ᵥ
        ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) = v ⬝ᵥ v := by
      have htr : (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v =
          v ᵥ* (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
        simpa using (Matrix.mulVec_transpose (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ v)
      calc ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) ⬝ᵥ ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v)
          = (v ᵥ* (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) ⬝ᵥ ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) := by
            rw [htr]
        _ = v ⬝ᵥ ((R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v)) :=
            (Matrix.dotProduct_mulVec v (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ _).symm
        _ = v ⬝ᵥ (((R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (R : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ v) := by
            rw [Matrix.mulVec_mulVec]
        _ = v ⬝ᵥ v := by rw [hRR, Matrix.one_mulVec]
    simpa [dotProduct, sq] using hdot
  have hsub : ∀ i : Fin 3,
      ((TauCeti.SU2.toSO3 U : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ OnePoint.sphereCoords x) i -
        ((TauCeti.SU2.toSO3 U : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ OnePoint.sphereCoords y) i =
      ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        (OnePoint.sphereCoords x - OnePoint.sphereCoords y)) i := by
    intro i; simp [R, Matrix.mulVec_sub]
  simp_rw [hsub]
  exact hv (OnePoint.sphereCoords x - OnePoint.sphereCoords y)

/-! ### Trace classification of elements of $\mathrm{SL}(2,\mathbb{C})$ (§2.2) -/

/-- An element `A ∈ SL(2, ℂ)` is elliptic in trace if `tr(A) ∈ ℝ` and `|tr(A)| < 2` (§2.2). -/
def IsEllipticTrace (A : SL(2, ℂ)) : Prop :=
  (Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℂ)).im = 0 ∧
    ‖Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℂ)‖ < 2

/-- An element `A ∈ SL(2, ℂ)` is parabolic in trace if `tr(A) ∈ ℝ` and `|tr(A)| = 2` (§2.2). -/
def IsParabolicTrace (A : SL(2, ℂ)) : Prop :=
  (Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℂ)).im = 0 ∧
    ‖Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℂ)‖ = 2

/-- An element `A ∈ SL(2, ℂ)` is hyperbolic in trace if `tr(A) ∈ ℝ` and `|tr(A)| > 2` (§2.2). -/
def IsHyperbolicTrace (A : SL(2, ℂ)) : Prop :=
  (Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℂ)).im = 0 ∧
    2 < ‖Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℂ)‖

/-- An element `A ∈ SL(2, ℂ)` is strictly loxodromic in trace if `tr(A) ∉ ℝ` (§2.2). -/
def IsLoxodromicTrace (A : SL(2, ℂ)) : Prop :=
  (Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℂ)).im ≠ 0

/-- An element `A ∈ SL(2, ℂ)` is dynamically loxodromic (Theorem 1.1 / Lemma 3.1: conjugate to
`z ↦ λ z` with `|λ| ≠ 1`), equivalently `tr(A)² ∉ [0, 4]` (covering both strictly loxodromic
and hyperbolic elements). -/
def IsDynamicallyLoxodromic (A : SL(2, ℂ)) : Prop :=
  let t := Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℂ)
  ¬ ((t ^ 2).im = 0 ∧ 0 ≤ (t ^ 2).re ∧ (t ^ 2).re ≤ 4)

theorem isDynamicallyLoxodromic_iff (A : SL(2, ℂ)) :
    IsDynamicallyLoxodromic A ↔
      let t := Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℂ)
      (t ^ 2).im ≠ 0 ∨ (t ^ 2).re < 0 ∨ 4 < (t ^ 2).re := by
  dsimp [IsDynamicallyLoxodromic]
  grind

theorem IsLoxodromicTrace.isDynamicallyLoxodromic {A : SL(2, ℂ)} (h : IsLoxodromicTrace A) :
    IsDynamicallyLoxodromic A := by
  intro ⟨him, hnonneg, _⟩
  set t := Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℂ)
  have him' : 2 * t.re * t.im = 0 := by
    have h0 : t.re * t.im + t.im * t.re = 0 := by simpa [sq, Complex.mul_im] using him
    linarith
  have hre0 : t.re = 0 := by
    rcases mul_eq_zero.mp him' with h2re | him0
    · linarith [mul_eq_zero.mp h2re]
    · exact False.elim (h him0)
  have hsq_re : (t ^ 2).re = -t.im ^ 2 := by
    simp [sq, Complex.mul_re, hre0]
  have him_sq_pos : 0 < t.im ^ 2 := sq_pos_of_ne_zero h
  linarith

theorem IsHyperbolicTrace.isDynamicallyLoxodromic {A : SL(2, ℂ)} (h : IsHyperbolicTrace A) :
    IsDynamicallyLoxodromic A := by
  intro ⟨_, _, hle4⟩
  set t := Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℂ)
  have hnorm : ‖t‖ = |t.re| := by
    rw [← Complex.re_add_im t, h.1]
    simp
  have hre_gt : 2 < |t.re| := hnorm ▸ h.2
  have hsq_re : (t ^ 2).re = t.re ^ 2 := by
    have him0 : t.im = 0 := h.1
    simp [sq, Complex.mul_re, him0]
  have hsq_gt : 4 < t.re ^ 2 := by
    have h4 : (2 : ℝ) ^ 2 < |t.re| ^ 2 := by gcongr
    rw [sq_abs] at h4
    linarith
  linarith

end

end Papers.arxiv_2603_03794
