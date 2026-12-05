module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawel Nurowski, "Continuous Families of
   Central Configurations for Even-Power Homogeneous Potentials", arXiv:2610.04136 (v1),
   https://arxiv.org/abs/2610.04136v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04136.PlatonicSolidCoordinates
public import Papers.arxiv_2610_04136.SingleBlockSymmetry

import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Shared 3D Symmetry Infrastructure for Platonic Solids

Shared orthogonal symmetry and $\mathbb{R}^3$ coordinate infrastructure extracted from
Section 1.6 (`\label{eq:symmetric-block-force-equivariance}`, lines 786--836) of
`arXiv:2610.04136v1` (*Continuous Families of Central Configurations for Even-Power Homogeneous
Potentials* by Paweł Nurowski):

1. **Vertex-symmetry subgroup and orbit-stabilizer criterion**
   (`PlatonicSymmetry.vertexSymmSubgroup`,
   `PlatonicSymmetry.isHomogeneousCentralConfig_unit_of_orbit_stabilizer`): the orthogonal
   symmetry subgroup permuting the vertices of a configuration and the unit-mass all-$\sigma$
   central configuration criterion via vertex transitivity and 1-dimensional stabilizer fixed lines.
2. **3D coordinate reflections, permutations, and barycenter vanishing**
   (`PlatonicSymmetry.vec3`, `PlatonicSymmetry.signFlip3`, `PlatonicSymmetry.coordPerm3`,
   `PlatonicSymmetry.cyc3`, `PlatonicSymmetry.swap01`, `PlatonicSymmetry.swap02`,
   `PlatonicSymmetry.fx3`, `PlatonicSymmetry.fy3`, `PlatonicSymmetry.fz3`,
   `PlatonicSymmetry.linearIsometry_barycenter_unit`,
   `PlatonicSymmetry.barycenter_unit_eq_zero_of_fx3_fy3_fz3`,
   `PlatonicSymmetry.barycenter_unit_eq_zero_of_fyz_fxz`).
3. **Golden-ratio identity and polyhedral coordinate blocks**
   (`PlatonicSymmetry.goldenRatio_inv_eq'`, `PlatonicSymmetry.cube8`,
   `PlatonicSymmetry.gold12`, `PlatonicSymmetry.cycPerm8`, `PlatonicSymmetry.cycPerm12`).

## Main declarations

* `Papers.arxiv_2610_04136.PlatonicSymmetry.vertexSymmSubgroup`,
  `Papers.arxiv_2610_04136.PlatonicSymmetry.isHomogeneousCentralConfig_unit_of_orbit_stabilizer`
* `Papers.arxiv_2610_04136.PlatonicSymmetry.vec3`,
  `Papers.arxiv_2610_04136.PlatonicSymmetry.signFlip3`,
  `Papers.arxiv_2610_04136.PlatonicSymmetry.coordPerm3`,
  `Papers.arxiv_2610_04136.PlatonicSymmetry.cyc3`,
  `Papers.arxiv_2610_04136.PlatonicSymmetry.swap01`,
  `Papers.arxiv_2610_04136.PlatonicSymmetry.swap02`,
  `Papers.arxiv_2610_04136.PlatonicSymmetry.fx3`,
  `Papers.arxiv_2610_04136.PlatonicSymmetry.fy3`,
  `Papers.arxiv_2610_04136.PlatonicSymmetry.fz3`.
* `Papers.arxiv_2610_04136.PlatonicSymmetry.linearIsometry_barycenter_unit`,
  `Papers.arxiv_2610_04136.PlatonicSymmetry.barycenter_unit_eq_zero_of_fx3_fy3_fz3`,
  `Papers.arxiv_2610_04136.PlatonicSymmetry.barycenter_unit_eq_zero_of_fyz_fxz`.
* `Papers.arxiv_2610_04136.PlatonicSymmetry.goldenRatio_inv_eq'`,
  `Papers.arxiv_2610_04136.PlatonicSymmetry.cube8`,
  `Papers.arxiv_2610_04136.PlatonicSymmetry.gold12`,
  `Papers.arxiv_2610_04136.PlatonicSymmetry.cycPerm8`,
  `Papers.arxiv_2610_04136.PlatonicSymmetry.cycPerm12`.

## Source correspondence

* `even_power_central_configurations_v024.tex`:
  `\label{eq:symmetric-block-force-equivariance}` and Section 1.6 (lines 786--836).

## References

* Paweł Nurowski, *Continuous Families of Central Configurations for Even-Power Homogeneous
  Potentials*, `arXiv:2610.04136v1` (2026), https://arxiv.org/abs/2610.04136v1.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_04136

namespace PlatonicSymmetry

open Finset Set
open _root_.Dynamics
open Papers.arxiv_2610_04136.Dynamics
open scoped RealInnerProductSpace

/-- Subgroup of linear isometries `V ≃ₗᵢ[ℝ] V` permuting the vertices of `q`. -/
@[expose] def vertexSymmSubgroup {N : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (q : Fin N → V) : Subgroup (V ≃ₗᵢ[ℝ] V) where
  carrier := {g | ∃ τ : Equiv.Perm (Fin N), ∀ k, g (q k) = q (τ k)}
  one_mem' := ⟨Equiv.refl (Fin N), fun _ ↦ rfl⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨τ₁, h₁⟩ ⟨τ₂, h₂⟩
    exact ⟨τ₂.trans τ₁, fun k ↦ by
      change g₁ (g₂ (q k)) = q (τ₁ (τ₂ k))
      rw [h₂ k, h₁ (τ₂ k)]⟩
  inv_mem' := by
    rintro g ⟨τ, h⟩
    refine ⟨τ.symm, fun k ↦ g.injective ?_⟩
    change g (g.symm (q k)) = g (q (τ.symm k))
    rw [g.apply_symm_apply, h (τ.symm k), τ.apply_symm_apply]

/-- Membership characterization for `vertexSymmSubgroup`. -/
theorem mem_vertexSymmSubgroup_iff {N : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {q : Fin N → V} {g : V ≃ₗᵢ[ℝ] V} :
    g ∈ vertexSymmSubgroup q ↔ ∃ τ : Equiv.Perm (Fin N), ∀ k, g (q k) = q (τ k) :=
  Iff.rfl

/-- Orbit-stabilizer criterion for unit-mass all-$\sigma$ central configurations: if `q` is
collision-free with unit-mass barycenter `0`, `vertexSymmSubgroup q` acts transitively from
`i₀`, and the stabilizer of `q i₀` fixes only the radial line `ℝ ∙ q i₀`, then `q` with unit
masses is a homogeneous central configuration for every exponent `σ : ℝ`. -/
theorem isHomogeneousCentralConfig_unit_of_orbit_stabilizer {N : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {q : Fin N → V} (hcol : IsCollisionFree q)
    (hbar : barycenter (fun _ : Fin N ↦ (1 : ℝ)) q = 0) (i₀ : Fin N)
    (horbit : ∀ j : Fin N, ∃ g ∈ vertexSymmSubgroup q, g (q i₀) = q j)
    (hstab : ∀ v : V, (∀ g ∈ vertexSymmSubgroup q, g (q i₀) = q i₀ → g v = v) → v ∈ ℝ ∙ q i₀)
    (σ : ℝ) : IsHomogeneousCentralConfig σ (fun _ : Fin N ↦ (1 : ℝ)) q := by
  let G := vertexSymmSubgroup q
  have hpres : ∀ g ∈ (G : Set (V ≃ₗᵢ[ℝ] V)),
      ∃ τ : Equiv.Perm (Fin N), (∀ k : Fin N, (1 : ℝ) = (1 : ℝ)) ∧ ∀ k, g (q k) = q (τ k) :=
    fun _ ⟨τ, hτ⟩ ↦ ⟨τ, fun _ ↦ rfl, hτ⟩
  have htrans : ∀ i j : Fin N, ∃ g ∈ (G : Set (V ≃ₗᵢ[ℝ] V)), g (q i) = q j := by
    intro i j
    obtain ⟨gᵢ, hgᵢ, hqi⟩ := horbit i
    obtain ⟨gⱼ, hgⱼ, hqj⟩ := horbit j
    refine ⟨gⱼ * gᵢ⁻¹, G.mul_mem hgⱼ (G.inv_mem hgᵢ), ?_⟩
    change gⱼ (gᵢ.symm (q i)) = q j
    rw [← hqi, gᵢ.symm_apply_apply, hqj]
  exact isHomogeneousCentralConfig_of_transitive_stabilizer_span hcol hbar (G : Set (V ≃ₗᵢ[ℝ] V))
    hpres htrans i₀ hstab σ

/-- Point `(x, y, z)` in `EuclideanSpace ℝ (Fin 3)`. -/
def vec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x, y, z]

/-- Definitional expansion of `vec3 x y z`. -/
theorem vec3_eq (x y z : ℝ) : vec3 x y z = WithLp.toLp 2 ![x, y, z] := by rfl

/-- Coordinatewise extensionality for `EuclideanSpace ℝ (Fin 3)`. -/
theorem vec3_ext {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext α
  fin_cases α <;> assumption

/-- Zeroth coordinate of `vec3 x y z`. -/
@[simp] theorem vec3_apply_zero (x y z : ℝ) : vec3 x y z 0 = x := by rfl

/-- First coordinate of `vec3 x y z`. -/
@[simp] theorem vec3_apply_one (x y z : ℝ) : vec3 x y z 1 = y := by rfl

/-- Second coordinate of `vec3 x y z`. -/
@[simp] theorem vec3_apply_two (x y z : ℝ) : vec3 x y z 2 = z := by rfl

/-- Inner product in `EuclideanSpace ℝ (Fin 3)` expressed in `vec3` coordinates. -/
theorem inner_vec3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪vec3 x₁ y₁ z₁, vec3 x₂ y₂ z₂⟫ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

/-- Permutation of `Fin n` constructed from an involution `f : Fin n → Fin n`. -/
def permOfInvol {n : ℕ} (f : Fin n → Fin n) (hf : ∀ i, f (f i) = i) : Equiv.Perm (Fin n) :=
  ⟨f, f, hf, hf⟩

/-- Evaluation of `permOfInvol f hf` at index `i`. -/
@[simp] theorem permOfInvol_apply {n : ℕ} (f : Fin n → Fin n) (hf : ∀ i, f (f i) = i)
    (i : Fin n) : permOfInvol f hf i = f i := by rfl

/-- Diagonal sign-flip linear isometry on $\mathbb{R}^3$ scaling coordinates by
$s_0, s_1, s_2 \in \{\pm 1\}$. -/
def signFlip3 (s₀ s₁ s₂ : ℝ) (h₀ : s₀ ^ 2 = 1) (h₁ : s₁ ^ 2 = 1) (h₂ : s₂ ^ 2 = 1) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun v := vec3 (s₀ * v 0) (s₁ * v 1) (s₂ * v 2)
  invFun v := vec3 (s₀ * v 0) (s₁ * v 1) (s₂ * v 2)
  map_add' u v := by
    apply vec3_ext
    · simp only [vec3_apply_zero, PiLp.add_apply, mul_add]
    · simp only [vec3_apply_one, PiLp.add_apply, mul_add]
    · simp only [vec3_apply_two, PiLp.add_apply, mul_add]
  map_smul' c v := by
    apply vec3_ext
    · simp only [vec3_apply_zero, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
    · simp only [vec3_apply_one, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
    · simp only [vec3_apply_two, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  left_inv v := by
    apply vec3_ext
    · change s₀ * (s₀ * v 0) = v 0; linear_combination v 0 * h₀
    · change s₁ * (s₁ * v 1) = v 1; linear_combination v 1 * h₁
    · change s₂ * (s₂ * v 2) = v 2; linear_combination v 2 * h₂
  right_inv v := by
    apply vec3_ext
    · change s₀ * (s₀ * v 0) = v 0; linear_combination v 0 * h₀
    · change s₁ * (s₁ * v 1) = v 1; linear_combination v 1 * h₁
    · change s₂ * (s₂ * v 2) = v 2; linear_combination v 2 * h₂
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    change (s₀ * v 0) ^ 2 + (s₁ * v 1) ^ 2 + (s₂ * v 2) ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
    linear_combination (v 0) ^ 2 * h₀ + (v 1) ^ 2 * h₁ + (v 2) ^ 2 * h₂

/-- Action of `signFlip3` on `vec3 x y z`. -/
theorem signFlip3_apply_vec3 (s₀ s₁ s₂ : ℝ) (h₀ : s₀ ^ 2 = 1) (h₁ : s₁ ^ 2 = 1)
    (h₂ : s₂ ^ 2 = 1) (x y z : ℝ) :
    signFlip3 s₀ s₁ s₂ h₀ h₁ h₂ (vec3 x y z) = vec3 (s₀ * x) (s₁ * y) (s₂ * z) := by
  apply vec3_ext <;> rfl

/-- Coordinate-permutation linear isometry on $\mathbb{R}^3$ induced by
`π : Equiv.Perm (Fin 3)`. -/
def coordPerm3 (π : Equiv.Perm (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun v := WithLp.toLp 2 (fun α ↦ v (π α))
  invFun v := WithLp.toLp 2 (fun α ↦ v (π.symm α))
  map_add' u v := by ext α; simp
  map_smul' c v := by ext α; simp
  left_inv v := by ext α; simp
  right_inv v := by ext α; simp
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    exact Equiv.sum_comp π (fun α ↦ ‖v α‖ ^ 2)

/-- Coordinate evaluation of `coordPerm3 π v` at index `α`. -/
theorem coordPerm3_apply (π : Equiv.Perm (Fin 3)) (v : EuclideanSpace ℝ (Fin 3)) (α : Fin 3) :
    coordPerm3 π v α = v (π α) := by rfl

/-- Cyclic $3$-cycle $(0\; 1\; 2)$ on `Fin 3`. -/
def cycPerm3 : Equiv.Perm (Fin 3) where
  toFun := ![1, 2, 0]
  invFun := ![2, 0, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Cyclic coordinate permutation $(x, y, z) \mapsto (y, z, x)$ on $\mathbb{R}^3$. -/
def cyc3 : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  coordPerm3 cycPerm3

/-- Transposition $(x, y, z) \mapsto (y, x, z)$ swapping the first two coordinates of
$\mathbb{R}^3$. -/
def swap01 : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  coordPerm3 (Equiv.swap 0 1)

/-- Transposition $(x, y, z) \mapsto (z, y, x)$ swapping the outer coordinates of
$\mathbb{R}^3$. -/
def swap02 : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  coordPerm3 (Equiv.swap 0 2)

/-- Action of `cyc3` on `vec3 x y z`. -/
theorem cyc3_apply_vec3 (x y z : ℝ) : cyc3 (vec3 x y z) = vec3 y z x := by
  apply vec3_ext <;> rfl

/-- Action of `swap01` on `vec3 x y z`. -/
theorem swap01_apply_vec3 (x y z : ℝ) : swap01 (vec3 x y z) = vec3 y x z := by
  apply vec3_ext <;> rfl

/-- Action of `swap02` on `vec3 x y z`. -/
theorem swap02_apply_vec3 (x y z : ℝ) : swap02 (vec3 x y z) = vec3 z y x := by
  apply vec3_ext <;> rfl

/-- Reflection across the $yz$-plane sending $(x, y, z)$ to $(-x, y, z)$. -/
def fx3 : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  signFlip3 (-1) 1 1 (by norm_num) (by norm_num) (by norm_num)

/-- Reflection across the $xz$-plane sending $(x, y, z)$ to $(x, -y, z)$. -/
def fy3 : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  signFlip3 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num)

/-- Reflection across the $xy$-plane sending $(x, y, z)$ to $(x, y, -z)$. -/
def fz3 : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  signFlip3 1 1 (-1) (by norm_num) (by norm_num) (by norm_num)

/-- Action of `fx3` on `vec3 x y z`. -/
theorem fx3_apply_vec3 (x y z : ℝ) : fx3 (vec3 x y z) = vec3 (-x) y z := by
  simp [fx3, signFlip3_apply_vec3]

/-- Action of `fy3` on `vec3 x y z`. -/
theorem fy3_apply_vec3 (x y z : ℝ) : fy3 (vec3 x y z) = vec3 x (-y) z := by
  simp [fy3, signFlip3_apply_vec3]

/-- Action of `fz3` on `vec3 x y z`. -/
theorem fz3_apply_vec3 (x y z : ℝ) : fz3 (vec3 x y z) = vec3 x y (-z) := by
  simp [fz3, signFlip3_apply_vec3]

/-- A vector in $\mathbb{R}^3$ with equal coordinates lies in the radial line spanned by
$(\sqrt{3})^{-1}(1, 1, 1)$. -/
theorem mem_span_sqrt3_diag {q0 v : EuclideanSpace ℝ (Fin 3)}
    (hq0 : q0 = ((Real.sqrt 3)⁻¹) • vec3 1 1 1) (h01 : v 1 = v 0) (h02 : v 2 = v 0) :
    v ∈ ℝ ∙ q0 := by
  refine Submodule.mem_span_singleton.mpr ⟨v 0 * Real.sqrt 3, ?_⟩
  have h3 : Real.sqrt 3 * (Real.sqrt 3)⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [hq0, smul_smul, mul_assoc, h3, mul_one]
  apply vec3_ext
  · simp only [PiLp.smul_apply, smul_eq_mul, vec3_apply_zero, mul_one]
  · simp only [PiLp.smul_apply, smul_eq_mul, vec3_apply_one, mul_one, h01]
  · simp only [PiLp.smul_apply, smul_eq_mul, vec3_apply_two, mul_one, h02]

/-- Fixed points of `swap01` satisfy `v 1 = v 0`. -/
theorem coord_eq_of_swap01 {v : EuclideanSpace ℝ (Fin 3)} (h : swap01 v = v) :
    v 1 = v 0 := by
  simpa [swap01, coordPerm3_apply] using congrFun (congrArg WithLp.ofLp h) 0

/-- Fixed points of `swap02` satisfy `v 2 = v 0`. -/
theorem coord_eq_of_swap02 {v : EuclideanSpace ℝ (Fin 3)} (h : swap02 v = v) :
    v 2 = v 0 := by
  simpa [swap02, coordPerm3_apply] using congrFun (congrArg WithLp.ofLp h) 0

/-- Fixed points of `cyc3` satisfy `v 1 = v 0` and `v 2 = v 0`. -/
theorem coord_eq_of_cyc3 {v : EuclideanSpace ℝ (Fin 3)} (h : cyc3 v = v) :
    v 1 = v 0 ∧ v 2 = v 0 := by
  have h01 : v 1 = v 0 := by
    simpa [cyc3, coordPerm3_apply, cycPerm3] using congrFun (congrArg WithLp.ofLp h) 0
  have h12 : v 2 = v 1 := by
    simpa [cyc3, coordPerm3_apply, cycPerm3] using congrFun (congrArg WithLp.ofLp h) 1
  exact ⟨h01, h12.trans h01⟩

/-- Fixed points of `fx3` have vanishing zeroth coordinate. -/
theorem coord_zero_of_fx3 {v : EuclideanSpace ℝ (Fin 3)} (h : fx3 v = v) : v 0 = 0 := by
  have h0 := congrFun (congrArg WithLp.ofLp h) 0
  change (-1 : ℝ) * v 0 = v 0 at h0
  linarith

/-- Fixed points of `fy3` have vanishing first coordinate. -/
theorem coord_one_of_fy3 {v : EuclideanSpace ℝ (Fin 3)} (h : fy3 v = v) : v 1 = 0 := by
  have h1 := congrFun (congrArg WithLp.ofLp h) 1
  change (-1 : ℝ) * v 1 = v 1 at h1
  linarith

/-- Fixed points of `fz3` have vanishing second coordinate. -/
theorem coord_two_of_fz3 {v : EuclideanSpace ℝ (Fin 3)} (h : fz3 v = v) : v 2 = 0 := by
  have h2 := congrFun (congrArg WithLp.ofLp h) 2
  change (-1 : ℝ) * v 2 = v 2 at h2
  linarith

/-- Every linear isometry in `vertexSymmSubgroup q` fixes the unit-mass barycenter of `q`. -/
theorem linearIsometry_barycenter_unit {N : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {q : Fin N → V} {g : V ≃ₗᵢ[ℝ] V}
    (hg : g ∈ vertexSymmSubgroup q) :
    g (barycenter (fun _ : Fin N ↦ (1 : ℝ)) q) = barycenter (fun _ : Fin N ↦ (1 : ℝ)) q := by
  obtain ⟨τ, hτ⟩ := hg
  have h1 : g.toLinearIsometry ∘ q = q ∘ τ := funext hτ
  change g.toLinearIsometry (barycenter (fun _ : Fin N ↦ (1 : ℝ)) q) = _
  rw [← barycenter_comp_linearIsometry g.toLinearIsometry _ q, h1]
  exact barycenter_comp_equiv τ (fun _ : Fin N ↦ (1 : ℝ)) q

private lemma eq_zero_of_fx3_fy3_fz3 {v : EuclideanSpace ℝ (Fin 3)}
    (hx : fx3 v = v) (hy : fy3 v = v) (hz : fz3 v = v) : v = 0 :=
  vec3_ext (coord_zero_of_fx3 hx) (coord_one_of_fy3 hy) (coord_two_of_fz3 hz)

/-- A configuration in $\mathbb{R}^3$ symmetric under all three coordinate reflections `fx3`,
`fy3`, and `fz3` has unit-mass barycenter `0`. -/
theorem barycenter_unit_eq_zero_of_fx3_fy3_fz3 {N : ℕ}
    {q : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hx : fx3 ∈ vertexSymmSubgroup q) (hy : fy3 ∈ vertexSymmSubgroup q)
    (hz : fz3 ∈ vertexSymmSubgroup q) :
    barycenter (fun _ : Fin N ↦ (1 : ℝ)) q = 0 :=
  eq_zero_of_fx3_fy3_fz3
    (linearIsometry_barycenter_unit hx)
    (linearIsometry_barycenter_unit hy)
    (linearIsometry_barycenter_unit hz)

/-- A configuration in $\mathbb{R}^3$ symmetric under the half-turns `fy3 * fz3` and
`fx3 * fz3` has unit-mass barycenter `0`. -/
theorem barycenter_unit_eq_zero_of_fyz_fxz {N : ℕ}
    {q : Fin N → EuclideanSpace ℝ (Fin 3)}
    (h1 : fy3 * fz3 ∈ vertexSymmSubgroup q) (h2 : fx3 * fz3 ∈ vertexSymmSubgroup q) :
    barycenter (fun _ : Fin N ↦ (1 : ℝ)) q = 0 := by
  have h_1 := linearIsometry_barycenter_unit h1
  have h_2 := linearIsometry_barycenter_unit h2
  set b := barycenter (fun _ : Fin N ↦ (1 : ℝ)) q
  have hv0 : b 0 = 0 := by
    have h := congrFun (congrArg WithLp.ofLp h_2) 0
    change (-1 : ℝ) * ((1 : ℝ) * b 0) = b 0 at h
    linarith
  have hv1 : b 1 = 0 := by
    have h := congrFun (congrArg WithLp.ofLp h_1) 1
    change (-1 : ℝ) * ((1 : ℝ) * b 1) = b 1 at h
    linarith
  have hv2 : b 2 = 0 := by
    have h := congrFun (congrArg WithLp.ofLp h_1) 2
    change (1 : ℝ) * ((-1 : ℝ) * b 2) = b 2 at h
    linarith
  exact vec3_ext hv0 hv1 hv2

/-- Reciprocal identity $\varphi^{-1} = \varphi - 1$ for `Real.goldenRatio`. -/
theorem goldenRatio_inv_eq' : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 :=
  inv_eq_of_mul_eq_one_right (by linear_combination Real.goldenRatio_sq)

/-- The $8$ vertices of the scaled cube $c \cdot (\pm 1, \pm 1, \pm 1)$ in $\mathbb{R}^3$. -/
def cube8 (c : ℝ) : Fin 8 → EuclideanSpace ℝ (Fin 3) :=
  fun i ↦ c • ![vec3 1 1 1, vec3 1 1 (-1), vec3 1 (-1) 1, vec3 1 (-1) (-1),
    vec3 (-1) 1 1, vec3 (-1) 1 (-1), vec3 (-1) (-1) 1, vec3 (-1) (-1) (-1)] i

/-- Explicit coordinate formula for `cube8 c i`. -/
theorem cube8_eq (c : ℝ) (i : Fin 8) :
    cube8 c i =
      c • ![vec3 1 1 1, vec3 1 1 (-1), vec3 1 (-1) 1, vec3 1 (-1) (-1),
        vec3 (-1) 1 1, vec3 (-1) 1 (-1), vec3 (-1) (-1) 1, vec3 (-1) (-1) (-1)] i := by rfl

/-- The $12$ cyclic golden-rectangle vertices $c \cdot (0, \pm a, \pm b)$ and cyclic
coordinate shifts in $\mathbb{R}^3$. -/
def gold12 (c a b : ℝ) : Fin 12 → EuclideanSpace ℝ (Fin 3) :=
  fun i ↦ c • ![vec3 0 a b, vec3 0 a (-b), vec3 0 (-a) b, vec3 0 (-a) (-b),
    vec3 b 0 a, vec3 b 0 (-a), vec3 (-b) 0 a, vec3 (-b) 0 (-a),
    vec3 a b 0, vec3 a (-b) 0, vec3 (-a) b 0, vec3 (-a) (-b) 0] i

/-- Explicit coordinate formula for `gold12 c a b i`. -/
theorem gold12_eq (c a b : ℝ) (i : Fin 12) :
    gold12 c a b i =
      c • ![vec3 0 a b, vec3 0 a (-b), vec3 0 (-a) b, vec3 0 (-a) (-b),
        vec3 b 0 a, vec3 b 0 (-a), vec3 (-b) 0 a, vec3 (-b) 0 (-a),
        vec3 a b 0, vec3 a (-b) 0, vec3 (-a) b 0, vec3 (-a) (-b) 0] i := by rfl

/-- Vertex permutation of `Fin 8` induced by `cyc3` on `cube8`. -/
def cycPerm8 : Equiv.Perm (Fin 8) where
  toFun := ![0, 2, 4, 6, 1, 3, 5, 7]
  invFun := ![0, 4, 1, 5, 2, 6, 3, 7]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Vertex permutation of `Fin 12` induced by `cyc3` on `gold12`. -/
def cycPerm12 : Equiv.Perm (Fin 12) where
  toFun := ![8, 9, 10, 11, 0, 2, 1, 3, 4, 6, 5, 7]
  invFun := ![4, 6, 5, 7, 8, 10, 9, 11, 0, 1, 2, 3]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Action of `fx3` on `cube8 c`. -/
theorem cube8_fx3 (c : ℝ) (i : Fin 8) :
    fx3 (cube8 c i) = cube8 c (permOfInvol ![4, 5, 6, 7, 0, 1, 2, 3] (by decide) i) := by
  fin_cases i <;> simp [cube8_eq, fx3_apply_vec3, map_smul]

/-- Action of `fy3` on `cube8 c`. -/
theorem cube8_fy3 (c : ℝ) (i : Fin 8) :
    fy3 (cube8 c i) = cube8 c (permOfInvol ![2, 3, 0, 1, 6, 7, 4, 5] (by decide) i) := by
  fin_cases i <;> simp [cube8_eq, fy3_apply_vec3, map_smul]

/-- Action of `fz3` on `cube8 c`. -/
theorem cube8_fz3 (c : ℝ) (i : Fin 8) :
    fz3 (cube8 c i) = cube8 c (permOfInvol ![1, 0, 3, 2, 5, 4, 7, 6] (by decide) i) := by
  fin_cases i <;> simp [cube8_eq, fz3_apply_vec3, map_smul]

/-- Action of `cyc3` on `cube8 c`. -/
theorem cube8_cyc3 (c : ℝ) (i : Fin 8) : cyc3 (cube8 c i) = cube8 c (cycPerm8 i) := by
  fin_cases i <;> simp [cube8_eq, cycPerm8, map_smul, cyc3_apply_vec3]

/-- Action of `fx3` on `gold12 c a b`. -/
theorem gold12_fx3 (c a b : ℝ) (i : Fin 12) :
    fx3 (gold12 c a b i) =
      gold12 c a b (permOfInvol ![0, 1, 2, 3, 6, 7, 4, 5, 10, 11, 8, 9] (by decide) i) := by
  fin_cases i <;> simp [gold12_eq, fx3_apply_vec3, map_smul]

/-- Action of `fy3` on `gold12 c a b`. -/
theorem gold12_fy3 (c a b : ℝ) (i : Fin 12) :
    fy3 (gold12 c a b i) =
      gold12 c a b (permOfInvol ![2, 3, 0, 1, 4, 5, 6, 7, 9, 8, 11, 10] (by decide) i) := by
  fin_cases i <;> simp [gold12_eq, fy3_apply_vec3, map_smul]

/-- Action of `fz3` on `gold12 c a b`. -/
theorem gold12_fz3 (c a b : ℝ) (i : Fin 12) :
    fz3 (gold12 c a b i) =
      gold12 c a b (permOfInvol ![1, 0, 3, 2, 5, 4, 7, 6, 8, 9, 10, 11] (by decide) i) := by
  fin_cases i <;> simp [gold12_eq, fz3_apply_vec3, map_smul]

/-- Action of `cyc3` on `gold12 c a b`. -/
theorem gold12_cyc3 (c a b : ℝ) (i : Fin 12) :
    cyc3 (gold12 c a b i) = gold12 c a b (cycPerm12 i) := by
  fin_cases i <;> simp [gold12_eq, cycPerm12, map_smul, cyc3_apply_vec3]

end PlatonicSymmetry

end Papers.arxiv_2610_04136
