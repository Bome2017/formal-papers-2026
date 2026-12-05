module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahram Khazaei, "Separating Abelian and
   Homomorphic Entropy Cones", arXiv:2608.09543 (v1), https://arxiv.org/abs/2608.09543v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

import PaperLib.GroupTheory.LatticeNormalReflection.DedekindPGroup

/-!
# Order-Dual Six-Cross Law and Subgroup Distance on Finite Abelian Groups

This module formalizes the lattice-theoretic and Pontryagin-dual foundations of the lifting
method from *Separating Abelian and Homomorphic Entropy Cones* (`arXiv:2608.09543v1`), verified
under standard Lean axioms:

1. **Order-dual Pálfy--Szabó six-cross identity**: lattice expressions `sixCrossQ`, `sixCrossC`,
   `sixCrossD`, `sixCrossA23`, and `sixCrossA234` in any `Lattice L`, together with the
   containment `palfy_szabo_six_cross` in the subgroup lattice of any abelian group and its
   additive counterpart `palfy_szabo_six_cross_add`.
2. **Logarithmic subgroup distance and Pontryagin duality**: the directed distance
   `subgroupRho U W = Real.log |U : U ⊓ W|` and its symmetrization `subgroupDelta`, finite
   Pontryagin duality via `dualSubgroup`, duality preservation (`subgroupRho_dual`,
   `subgroupDelta_dual`), the directed and symmetric triangle inequalities, and non-expansiveness
   under joins and meets (`subgroupDelta_sup_le`, `subgroupDelta_inf_le`).
-/

public section

namespace Papers.arxiv_2608_09543

/-! ### Order-Dual Six-Cross Lattice Identity -/

section SixCrossLattice

variable {L : Type*} [Lattice L]

/-- Pairwise cross-join expression `(x₁ ⊓ y₂) ⊔ (y₁ ⊓ x₂)` in a lattice. -/
def sixCrossQ (x₁ y₁ x₂ y₂ : L) : L :=
  (x₁ ⊓ y₂) ⊔ (y₁ ⊓ x₂)

/-- Definitional expansion of `sixCrossQ`. -/
theorem sixCrossQ_def (x₁ y₁ x₂ y₂ : L) :
    sixCrossQ x₁ y₁ x₂ y₂ = (x₁ ⊓ y₂) ⊔ (y₁ ⊓ x₂) := by rfl

/-- Symmetry of `sixCrossQ` under exchanging the two pairs `(x₁, y₁)` and `(x₂, y₂)`. -/
theorem sixCrossQ_comm (x₁ y₁ x₂ y₂ : L) :
    sixCrossQ x₁ y₁ x₂ y₂ = sixCrossQ x₂ y₂ x₁ y₁ := by
  simp only [sixCrossQ_def, sup_comm, inf_comm]

/-- Symmetry of `sixCrossQ` under swapping the `x` and `y` coordinates simultaneously. -/
theorem sixCrossQ_swap (x₁ y₁ x₂ y₂ : L) :
    sixCrossQ x₁ y₁ x₂ y₂ = sixCrossQ y₁ x₁ y₂ x₂ := by
  simp only [sixCrossQ_def, sup_comm]

/-- Intermediate join `(q₁₂ ⊓ q₃₄) ⊔ (q₁₃ ⊓ q₂₄)` in the order-dual six-cross expression. -/
def sixCrossC (x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : L) : L :=
  (sixCrossQ x₁ y₁ x₂ y₂ ⊓ sixCrossQ x₃ y₃ x₄ y₄) ⊔
    (sixCrossQ x₁ y₁ x₃ y₃ ⊓ sixCrossQ x₂ y₂ x₄ y₄)

/-- Definitional expansion of `sixCrossC`. -/
theorem sixCrossC_def (x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : L) :
    sixCrossC x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ =
      (sixCrossQ x₁ y₁ x₂ y₂ ⊓ sixCrossQ x₃ y₃ x₄ y₄) ⊔
        (sixCrossQ x₁ y₁ x₃ y₃ ⊓ sixCrossQ x₂ y₂ x₄ y₄) := by rfl

/-- Left-hand join `(c ⊓ q₂₃) ⊔ (x₄ ⊓ y₁)` in the order-dual six-cross expression. -/
def sixCrossD (x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : L) : L :=
  (sixCrossC x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ ⊓ sixCrossQ x₂ y₂ x₃ y₃) ⊔ (x₄ ⊓ y₁)

/-- Definitional expansion of `sixCrossD`. -/
theorem sixCrossD_def (x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : L) :
    sixCrossD x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ =
      (sixCrossC x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ ⊓ sixCrossQ x₂ y₂ x₃ y₃) ⊔ (x₄ ⊓ y₁) := by rfl

/-- Diagonal meet-join `(x₂ ⊓ y₂) ⊔ (x₃ ⊓ y₃)` in the order-dual six-cross expression. -/
def sixCrossA23 (x₂ x₃ y₂ y₃ : L) : L :=
  (x₂ ⊓ y₂) ⊔ (x₃ ⊓ y₃)

/-- Definitional expansion of `sixCrossA23`. -/
theorem sixCrossA23_def (x₂ x₃ y₂ y₃ : L) :
    sixCrossA23 x₂ x₃ y₂ y₃ = (x₂ ⊓ y₂) ⊔ (x₃ ⊓ y₃) := by rfl

/-- Symmetry of `sixCrossA23` under exchanging `(x₂, y₂)` and `(x₃, y₃)`. -/
theorem sixCrossA23_comm (x₂ x₃ y₂ y₃ : L) :
    sixCrossA23 x₂ x₃ y₂ y₃ = sixCrossA23 x₃ x₂ y₃ y₂ := by
  simp only [sixCrossA23_def, sup_comm]

/-- Combined diagonal meet-join `a₂₃ ⊔ (x₄ ⊓ y₄)` in the order-dual six-cross expression. -/
def sixCrossA234 (x₂ x₃ x₄ y₂ y₃ y₄ : L) : L :=
  sixCrossA23 x₂ x₃ y₂ y₃ ⊔ (x₄ ⊓ y₄)

/-- Definitional expansion of `sixCrossA234`. -/
theorem sixCrossA234_def (x₂ x₃ x₄ y₂ y₃ y₄ : L) :
    sixCrossA234 x₂ x₃ x₄ y₂ y₃ y₄ = sixCrossA23 x₂ x₃ y₂ y₃ ⊔ (x₄ ⊓ y₄) := by rfl

end SixCrossLattice

section SixCrossOrderIso

variable {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂] (e : L₁ ≃o L₂)

/-- An order isomorphism of lattices preserves `sixCrossQ`. -/
theorem map_sixCrossQ (x₁ y₁ x₂ y₂ : L₁) :
    e (sixCrossQ x₁ y₁ x₂ y₂) = sixCrossQ (e x₁) (e y₁) (e x₂) (e y₂) := by
  simp only [sixCrossQ_def, e.map_sup, e.map_inf]

/-- An order isomorphism of lattices preserves `sixCrossC`. -/
theorem map_sixCrossC (x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : L₁) :
    e (sixCrossC x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄) =
      sixCrossC (e x₁) (e x₂) (e x₃) (e x₄) (e y₁) (e y₂) (e y₃) (e y₄) := by
  simp only [sixCrossC_def, e.map_sup, e.map_inf, map_sixCrossQ]

/-- An order isomorphism of lattices preserves `sixCrossD`. -/
theorem map_sixCrossD (x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : L₁) :
    e (sixCrossD x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄) =
      sixCrossD (e x₁) (e x₂) (e x₃) (e x₄) (e y₁) (e y₂) (e y₃) (e y₄) := by
  simp only [sixCrossD_def, e.map_sup, e.map_inf, map_sixCrossC, map_sixCrossQ]

/-- An order isomorphism of lattices preserves `sixCrossA23`. -/
theorem map_sixCrossA23 (x₂ x₃ y₂ y₃ : L₁) :
    e (sixCrossA23 x₂ x₃ y₂ y₃) = sixCrossA23 (e x₂) (e x₃) (e y₂) (e y₃) := by
  simp only [sixCrossA23_def, e.map_sup, e.map_inf]

/-- An order isomorphism of lattices preserves `sixCrossA234`. -/
theorem map_sixCrossA234 (x₂ x₃ x₄ y₂ y₃ y₄ : L₁) :
    e (sixCrossA234 x₂ x₃ x₄ y₂ y₃ y₄) =
      sixCrossA234 (e x₂) (e x₃) (e x₄) (e y₂) (e y₃) (e y₄) := by
  simp only [sixCrossA234_def, e.map_sup, e.map_inf, map_sixCrossA23]

end SixCrossOrderIso

/-- **Order-dual Pálfy--Szabó six-cross identity** for subgroups of any abelian group:
`d ⊓ y₄ ≤ x₁ ⊔ (y₁ ⊓ a₂₃₄)`. -/
theorem palfy_szabo_six_cross {A : Type*} [CommGroup A]
    (x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : Subgroup A) :
    sixCrossD x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ ⊓ y₄ ≤
      x₁ ⊔ (y₁ ⊓ sixCrossA234 x₂ x₃ x₄ y₂ y₃ y₄) := by
  intro v hv
  obtain ⟨hv_d, hv_y4⟩ := Subgroup.mem_inf.mp hv
  rw [sixCrossD_def, Subgroup.mem_sup] at hv_d
  rcases hv_d with ⟨u, hu, w, hw, hvuw⟩
  obtain ⟨hu_c, hu_q23⟩ := Subgroup.mem_inf.mp hu
  rw [sixCrossC_def, Subgroup.mem_sup] at hu_c
  rcases hu_c with ⟨r, hr, s, hs, hurs⟩
  obtain ⟨hr_q12, hr_q34⟩ := Subgroup.mem_inf.mp hr
  obtain ⟨hs_q13, hs_q24⟩ := Subgroup.mem_inf.mp hs
  simp only [sixCrossQ_def, Subgroup.mem_sup, Subgroup.mem_inf] at hr_q12 hr_q34 hs_q13
  simp only [sixCrossQ_def, Subgroup.mem_sup, Subgroup.mem_inf] at hs_q24 hu_q23
  rcases hr_q12 with ⟨α₁₂, ⟨hα₁₂_x1, hα₁₂_y2⟩, β₁₂, ⟨hβ₁₂_y1, hβ₁₂_x2⟩, hr12⟩
  rcases hr_q34 with ⟨α₃₄, ⟨hα₃₄_x3, hα₃₄_y4⟩, β₃₄, ⟨hβ₃₄_y3, hβ₃₄_x4⟩, hr34⟩
  rcases hs_q13 with ⟨α₁₃, ⟨hα₁₃_x1, hα₁₃_y3⟩, β₁₃, ⟨hβ₁₃_y1, hβ₁₃_x3⟩, hs13⟩
  rcases hs_q24 with ⟨α₂₄, ⟨hα₂₄_x2, hα₂₄_y4⟩, β₂₄, ⟨hβ₂₄_y2, hβ₂₄_x4⟩, hs24⟩
  rcases hu_q23 with ⟨α₂₃, ⟨hα₂₃_x2, hα₂₃_y3⟩, β₂₃, ⟨hβ₂₃_y2, hβ₂₃_x3⟩, hu23⟩
  obtain ⟨hw_x4, hw_y1⟩ := Subgroup.mem_inf.mp hw
  let x := α₁₂ * α₁₃
  let y := β₁₂ * β₁₃ * w
  have hx : x ∈ x₁ := x₁.mul_mem hα₁₂_x1 hα₁₃_x1
  have hy₁ : y ∈ y₁ := y₁.mul_mem (y₁.mul_mem hβ₁₂_y1 hβ₁₃_y1) hw_y1
  have hvxy : x * y = v := by
    calc x * y
        = (α₁₂ * β₁₂) * (α₁₃ * β₁₃) * w := by dsimp [x, y]; ac_rfl
      _ = v := by rw [hr12, hs13, hurs, hvuw]
  have hu1224 : α₁₂ * β₁₂ * (α₂₄ * β₂₄) = α₂₃ * β₂₃ := by rw [hr12, hs24, hurs, hu23]
  have hu3413 : α₃₄ * β₃₄ * (α₁₃ * β₁₃) = α₂₃ * β₂₃ := by rw [hr34, hs13, hurs, hu23]
  have hv3424 : α₃₄ * β₃₄ * (α₂₄ * β₂₄) * w = v := by rw [hr34, hs24, hurs, hvuw]
  let t₂ := β₁₂ * α₂₄ * α₂₃⁻¹
  have ht₂_x2 : t₂ ∈ x₂ := x₂.mul_mem (x₂.mul_mem hβ₁₂_x2 hα₂₄_x2) (x₂.inv_mem hα₂₃_x2)
  have ht₂_eq : t₂ = β₂₃ * α₁₂⁻¹ * β₂₄⁻¹ := by
    apply mul_right_cancel (b := α₂₃ * α₁₂ * β₂₄)
    calc t₂ * (α₂₃ * α₁₂ * β₂₄)
        = (α₁₂ * β₁₂ * (α₂₄ * β₂₄)) * (α₂₃⁻¹ * α₂₃) := by dsimp [t₂]; ac_rfl
      _ = β₂₃ * (α₁₂⁻¹ * α₁₂) * (β₂₄⁻¹ * β₂₄) * α₂₃ := by
          rw [hu1224, inv_mul_cancel, mul_one, inv_mul_cancel, inv_mul_cancel, mul_one, mul_one,
            mul_comm]
      _ = β₂₃ * α₁₂⁻¹ * β₂₄⁻¹ * (α₂₃ * α₁₂ * β₂₄) := by ac_rfl
  have ht₂_y2 : t₂ ∈ y₂ := by
    rw [ht₂_eq]
    exact y₂.mul_mem (y₂.mul_mem hβ₂₃_y2 (y₂.inv_mem hα₁₂_y2)) (y₂.inv_mem hβ₂₄_y2)
  let t₃ := β₁₃ * α₃₄ * β₂₃⁻¹
  have ht₃_x3 : t₃ ∈ x₃ := x₃.mul_mem (x₃.mul_mem hβ₁₃_x3 hα₃₄_x3) (x₃.inv_mem hβ₂₃_x3)
  have ht₃_eq : t₃ = α₂₃ * α₁₃⁻¹ * β₃₄⁻¹ := by
    apply mul_right_cancel (b := β₂₃ * α₁₃ * β₃₄)
    calc t₃ * (β₂₃ * α₁₃ * β₃₄)
        = (α₃₄ * β₃₄ * (α₁₃ * β₁₃)) * (β₂₃⁻¹ * β₂₃) := by dsimp [t₃]; ac_rfl
      _ = α₂₃ * (α₁₃⁻¹ * α₁₃) * (β₃₄⁻¹ * β₃₄) * β₂₃ := by
          rw [hu3413, inv_mul_cancel, mul_one, inv_mul_cancel, inv_mul_cancel, mul_one, mul_one]
      _ = α₂₃ * α₁₃⁻¹ * β₃₄⁻¹ * (β₂₃ * α₁₃ * β₃₄) := by ac_rfl
  have ht₃_y3 : t₃ ∈ y₃ := by
    rw [ht₃_eq]
    exact y₃.mul_mem (y₃.mul_mem hα₂₃_y3 (y₃.inv_mem hα₁₃_y3)) (y₃.inv_mem hβ₃₄_y3)
  let t₄ := β₃₄ * β₂₄ * w
  have ht₄_x4 : t₄ ∈ x₄ := x₄.mul_mem (x₄.mul_mem hβ₃₄_x4 hβ₂₄_x4) hw_x4
  have ht₄_eq : t₄ = v * α₃₄⁻¹ * α₂₄⁻¹ := by
    apply mul_right_cancel (b := α₃₄ * α₂₄)
    calc t₄ * (α₃₄ * α₂₄)
        = α₃₄ * β₃₄ * (α₂₄ * β₂₄) * w := by dsimp [t₄]; ac_rfl
      _ = v * (α₃₄⁻¹ * α₃₄) * (α₂₄⁻¹ * α₂₄) := by
          rw [hv3424, inv_mul_cancel, inv_mul_cancel, mul_one, mul_one]
      _ = v * α₃₄⁻¹ * α₂₄⁻¹ * (α₃₄ * α₂₄) := by ac_rfl
  have ht₄_y4 : t₄ ∈ y₄ := by
    rw [ht₄_eq]
    exact y₄.mul_mem (y₄.mul_mem hv_y4 (y₄.inv_mem hα₃₄_y4)) (y₄.inv_mem hα₂₄_y4)
  have ht_prod : t₂ * t₃ * t₄ = y := by
    apply mul_right_cancel (b := α₂₃ * β₂₃)
    calc (t₂ * t₃ * t₄) * (α₂₃ * β₂₃)
        = (β₁₂ * β₁₃ * w) * (α₃₄ * β₃₄ * (α₂₄ * β₂₄)) *
            (α₂₃⁻¹ * α₂₃) * (β₂₃⁻¹ * β₂₃) := by dsimp [t₂, t₃, t₄]; ac_rfl
      _ = y * (α₂₃ * β₂₃) := by
          rw [hr34, hs24, inv_mul_cancel, inv_mul_cancel, mul_one, mul_one, hurs, hu23]
  have hy_a234 : y ∈ sixCrossA234 x₂ x₃ x₄ y₂ y₃ y₄ := by
    rw [← ht_prod, sixCrossA234_def, sixCrossA23_def]
    refine Subgroup.mem_sup.mpr ⟨t₂ * t₃, ?_, t₄, Subgroup.mem_inf.mpr ⟨ht₄_x4, ht₄_y4⟩, rfl⟩
    exact Subgroup.mem_sup.mpr
      ⟨t₂, Subgroup.mem_inf.mpr ⟨ht₂_x2, ht₂_y2⟩,
        t₃, Subgroup.mem_inf.mpr ⟨ht₃_x3, ht₃_y3⟩, rfl⟩
  exact Subgroup.mem_sup.mpr ⟨x, hx, y, Subgroup.mem_inf.mpr ⟨hy₁, hy_a234⟩, hvxy⟩

/-- Additive version of the order-dual Pálfy--Szabó six-cross identity for additive abelian
groups. -/
theorem palfy_szabo_six_cross_add {A : Type*} [AddCommGroup A]
    (x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : AddSubgroup A) :
    sixCrossD x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ ⊓ y₄ ≤
      x₁ ⊔ (y₁ ⊓ sixCrossA234 x₂ x₃ x₄ y₂ y₃ y₄) := by
  have h := palfy_szabo_six_cross x₁.toSubgroup x₂.toSubgroup x₃.toSubgroup x₄.toSubgroup
    y₁.toSubgroup y₂.toSubgroup y₃.toSubgroup y₄.toSubgroup
  rw [← Subgroup.toAddSubgroup'.le_iff_le] at h
  simpa only [OrderIso.map_inf, OrderIso.map_sup, map_sixCrossD, map_sixCrossA234,
    OrderIso.symm_apply_apply] using h

/-! ### Logarithmic Subgroup Distance and Pontryagin Duality -/

section SubgroupDistance

variable {G : Type*} [Group G]

/-- Directed logarithmic index distance `ρ(U, W) = log |U : U ⊓ W|` between subgroups. -/
noncomputable def subgroupRho (U W : Subgroup G) : ℝ :=
  Real.log ((W.relIndex U : ℕ) : ℝ)

/-- Symmetric logarithmic distance `δ(U, W) = ρ(U, W) + ρ(W, U)` between subgroups. -/
noncomputable def subgroupDelta (U W : Subgroup G) : ℝ :=
  subgroupRho U W + subgroupRho W U

/-- Definitional expansion of `subgroupRho`. -/
theorem subgroupRho_def (U W : Subgroup G) :
    subgroupRho U W = Real.log ((W.relIndex U : ℕ) : ℝ) := by rfl

/-- Definitional expansion of `subgroupDelta`. -/
theorem subgroupDelta_def (U W : Subgroup G) :
    subgroupDelta U W = subgroupRho U W + subgroupRho W U := by rfl

/-- Nonnegativity of `subgroupRho` for arbitrary subgroups. -/
theorem subgroupRho_nonneg (U W : Subgroup G) : 0 ≤ subgroupRho U W := by
  rw [subgroupRho_def]
  rcases Nat.eq_zero_or_pos (W.relIndex U) with h0 | hpos
  · simp [h0]
  · exact Real.log_nonneg (Nat.one_le_cast.mpr hpos)

/-- Nonnegativity of `subgroupDelta` for arbitrary subgroups. -/
theorem subgroupDelta_nonneg (U W : Subgroup G) : 0 ≤ subgroupDelta U W :=
  add_nonneg (subgroupRho_nonneg U W) (subgroupRho_nonneg W U)

/-- Self-distance vanishes for `subgroupRho`. -/
@[simp]
theorem subgroupRho_self (U : Subgroup G) : subgroupRho U U = 0 := by
  simp [subgroupRho_def, Subgroup.relIndex_self]

/-- Self-distance vanishes for `subgroupDelta`. -/
@[simp]
theorem subgroupDelta_self (U : Subgroup G) : subgroupDelta U U = 0 := by
  simp [subgroupDelta_def]

/-- Symmetry of `subgroupDelta`. -/
theorem subgroupDelta_comm (U W : Subgroup G) :
    subgroupDelta U W = subgroupDelta W U := by
  simp only [subgroupDelta_def, add_comm]

/-- `subgroupRho U W` is bounded above by `subgroupDelta U W`. -/
theorem subgroupRho_le_subgroupDelta (U W : Subgroup G) :
    subgroupRho U W ≤ subgroupDelta U W :=
  le_add_of_nonneg_right (subgroupRho_nonneg W U)

/-- `subgroupRho W U` is bounded above by `subgroupDelta U W`. -/
theorem subgroupRho_symm_le_subgroupDelta (U W : Subgroup G) :
    subgroupRho W U ≤ subgroupDelta U W :=
  le_add_of_nonneg_left (subgroupRho_nonneg U W)

/-- If `U ≤ W`, then `subgroupRho U W = 0`. -/
theorem subgroupRho_eq_zero_of_le {U W : Subgroup G} (h : U ≤ W) :
    subgroupRho U W = 0 := by
  rw [subgroupRho_def, Subgroup.relIndex_eq_one.mpr h]
  simp

private lemma relIndex_ne_zero_of_finite [Finite G] (H K : Subgroup G) : H.relIndex K ≠ 0 :=
  @Subgroup.relIndex_ne_zero G _ H K Subgroup.isFiniteRelIndex_of_finiteIndex

private lemma relIndex_pos_of_finite [Finite G] (H K : Subgroup G) : 0 < H.relIndex K :=
  Nat.pos_of_ne_zero (relIndex_ne_zero_of_finite H K)

/-- In a finite group, `subgroupRho U W = 0` holds if and only if `U ≤ W`. -/
@[simp]
theorem subgroupRho_eq_zero_iff [Finite G] (U W : Subgroup G) :
    subgroupRho U W = 0 ↔ U ≤ W := by
  have hpos : (0 : ℝ) < ((W.relIndex U : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (relIndex_pos_of_finite W U)
  rw [subgroupRho_def, ← Subgroup.relIndex_eq_one (H := W) (K := U)]
  constructor
  · intro h
    exact Nat.cast_eq_one.mp (Real.eq_one_of_pos_of_log_eq_zero hpos h)
  · intro h
    simp [h]

/-- In a finite group, `subgroupDelta U W = 0` holds if and only if `U = W`. -/
@[simp]
theorem subgroupDelta_eq_zero_iff [Finite G] (U W : Subgroup G) :
    subgroupDelta U W = 0 ↔ U = W := by
  rw [subgroupDelta_def, add_eq_zero_iff_of_nonneg (subgroupRho_nonneg U W)
    (subgroupRho_nonneg W U), subgroupRho_eq_zero_iff, subgroupRho_eq_zero_iff,
    le_antisymm_iff]

/-- In a finite group, `subgroupRho U W = log |U| - log |U ⊓ W|`. -/
theorem subgroupRho_eq_log_card_sub [Finite G] (U W : Subgroup G) :
    subgroupRho U W =
      Real.log (Nat.card U : ℝ) - Real.log (Nat.card (U ⊓ W : Subgroup G) : ℝ) := by
  have hmul : (W.relIndex U : ℝ) * (Nat.card (U ⊓ W : Subgroup G) : ℝ) =
      (Nat.card U : ℝ) := by
    have hnat : W.relIndex U * Nat.card (U ⊓ W : Subgroup G) = Nat.card U := by
      simpa only [inf_comm] using Subgroup.relIndex_mul_card W U
    exact_mod_cast hnat
  have hr_ne : ((W.relIndex U : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (relIndex_ne_zero_of_finite W U)
  have hc_ne : (Nat.card (U ⊓ W : Subgroup G) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [subgroupRho_def, ← hmul, Real.log_mul hr_ne hc_ne, add_sub_cancel_right]

/-- In a finite group, `subgroupRho` is monotone in its left argument. -/
theorem subgroupRho_mono_left [Finite G] {U U' : Subgroup G} (h : U ≤ U') (W : Subgroup G) :
    subgroupRho U W ≤ subgroupRho U' W := by
  have hpos : (0 : ℝ) < ((W.relIndex U : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (relIndex_pos_of_finite W U)
  have hle : W.relIndex U ≤ W.relIndex U' :=
    Subgroup.relIndex_le_of_le_right h (relIndex_ne_zero_of_finite W U')
  exact Real.log_le_log hpos (Nat.cast_le.mpr hle)

/-- In a finite group, `subgroupRho` is antitone in its right argument. -/
theorem subgroupRho_anti_right [Finite G] (U : Subgroup G) {W W' : Subgroup G} (h : W ≤ W') :
    subgroupRho U W' ≤ subgroupRho U W := by
  have hpos : (0 : ℝ) < ((W'.relIndex U : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (relIndex_pos_of_finite W' U)
  have hle : W'.relIndex U ≤ W.relIndex U :=
    Subgroup.relIndex_le_of_le_left h (relIndex_ne_zero_of_finite W U)
  exact Real.log_le_log hpos (Nat.cast_le.mpr hle)

end SubgroupDistance

section AbelianJoinFormula

variable {A : Type*} [CommGroup A]

/-- In an abelian group, `subgroupRho U W` equals `log |(U ⊔ W) : W|` via the second
isomorphism theorem `QuotientGroup.quotientInfEquivProdNormalQuotient`. -/
theorem subgroupRho_eq_sup_relIndex (U W : Subgroup A) :
    subgroupRho U W = Real.log (((W.subgroupOf (U ⊔ W)).index : ℕ) : ℝ) := by
  have hcard : W.relIndex U = (W.subgroupOf (U ⊔ W)).index :=
    Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalQuotient U W).toEquiv
  rw [subgroupRho_def, hcard]

/-- In a finite abelian group, `subgroupRho U W = log |U ⊔ W| - log |W|`. -/
theorem subgroupRho_eq_log_sup_card_sub [Finite A] (U W : Subgroup A) :
    subgroupRho U W =
      Real.log (Nat.card (U ⊔ W : Subgroup A) : ℝ) - Real.log (Nat.card W : ℝ) := by
  have hreal : (Nat.card (U ⊔ W : Subgroup A) : ℝ) *
      (Nat.card (U ⊓ W : Subgroup A) : ℝ) = (Nat.card U : ℝ) * (Nat.card W : ℝ) := by
    have hnat : Nat.card (U ⊔ W : Subgroup A) * Nat.card (U ⊓ W : Subgroup A) =
        Nat.card U * Nat.card W := by
      simpa only [sup_comm, inf_comm, mul_comm] using Group.card_sup_mul_card_inf_of_normal W U
    exact_mod_cast hnat
  have hlog : Real.log (Nat.card (U ⊔ W : Subgroup A) : ℝ) +
      Real.log (Nat.card (U ⊓ W : Subgroup A) : ℝ) =
      Real.log (Nat.card U : ℝ) + Real.log (Nat.card W : ℝ) := by
    rw [← Real.log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
        (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
      ← Real.log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
        (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), hreal]
  rw [subgroupRho_eq_log_card_sub]
  linarith

end AbelianJoinFormula

section PontryaginDuality

variable {A : Type*} [CommGroup A] [Finite A]

/-- Annihilator subgroup `U⊥` of a subgroup `U` in the algebraic-closure character group
`A →* (AlgebraicClosure ℚ)ˣ`. -/
noncomputable def dualSubgroup (U : Subgroup A) : Subgroup (A →* (AlgebraicClosure ℚ)ˣ) :=
  (CommGroup.subgroupOrderIsoSubgroupMonoidHom A (AlgebraicClosure ℚ) U).ofDual

/-- Definitional expansion of `dualSubgroup`. -/
theorem dualSubgroup_def (U : Subgroup A) :
    dualSubgroup U =
      (CommGroup.subgroupOrderIsoSubgroupMonoidHom A (AlgebraicClosure ℚ) U).ofDual := by rfl

/-- Membership characterization for the annihilator subgroup `dualSubgroup U`. -/
@[simp]
theorem mem_dualSubgroup_iff (U : Subgroup A) (φ : A →* (AlgebraicClosure ℚ)ˣ) :
    φ ∈ dualSubgroup U ↔ ∀ g ∈ U, φ g = 1 := by
  rw [dualSubgroup_def]
  exact CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff (AlgebraicClosure ℚ) U φ

/-- `dualSubgroup` reverses subgroup inclusion. -/
theorem dualSubgroup_anti {U W : Subgroup A} :
    dualSubgroup W ≤ dualSubgroup U ↔ U ≤ W := by
  let e := CommGroup.subgroupOrderIsoSubgroupMonoidHom A (AlgebraicClosure ℚ)
  rw [dualSubgroup_def, dualSubgroup_def]
  change e U ≤ e W ↔ U ≤ W
  exact e.le_iff_le (x := U) (y := W)

/-- Annihilator of the trivial subgroup is the full character group. -/
@[simp]
theorem dualSubgroup_bot : dualSubgroup (⊥ : Subgroup A) = ⊤ := by
  ext φ; simp

/-- Annihilator of the whole group is the trivial subgroup of characters. -/
@[simp]
theorem dualSubgroup_top : dualSubgroup (⊤ : Subgroup A) = ⊥ := by
  ext φ; simp [MonoidHom.ext_iff]

/-- Pontryagin duality exchanges subgroup intersections and joins: `(U ⊓ W)⊥ = U⊥ ⊔ W⊥`. -/
theorem dualSubgroup_inf (U W : Subgroup A) :
    dualSubgroup (U ⊓ W) = dualSubgroup U ⊔ dualSubgroup W := by
  let e := CommGroup.subgroupOrderIsoSubgroupMonoidHom A (AlgebraicClosure ℚ)
  exact congrArg OrderDual.ofDual (e.map_inf U W)

/-- Pontryagin duality exchanges subgroup joins and intersections: `(U ⊔ W)⊥ = U⊥ ⊓ W⊥`. -/
theorem dualSubgroup_sup (U W : Subgroup A) :
    dualSubgroup (U ⊔ W) = dualSubgroup U ⊓ dualSubgroup W := by
  let e := CommGroup.subgroupOrderIsoSubgroupMonoidHom A (AlgebraicClosure ℚ)
  exact congrArg OrderDual.ofDual (e.map_sup U W)

/-- Cardinality of the annihilator `dualSubgroup U` equals the index `U.index`. -/
theorem card_dualSubgroup (U : Subgroup A) :
    Nat.card (dualSubgroup U) = U.index := by
  rw [dualSubgroup_def, CommGroup.card_subgroupOrderIsoSubgroupMonoidHom, Subgroup.index_eq_card]

/-- Under Pontryagin duality, the relative index reverses direction:
`|W⊥ : W⊥ ⊓ U⊥| = |U : U ⊓ W|`. -/
theorem relIndex_dualSubgroup (U W : Subgroup A) :
    (dualSubgroup U).relIndex (dualSubgroup W) = W.relIndex U := by
  have h1 : (dualSubgroup U).relIndex (dualSubgroup W) * (U ⊔ W).index = W.index := by
    calc (dualSubgroup U).relIndex (dualSubgroup W) * (U ⊔ W).index
        = (dualSubgroup U).relIndex (dualSubgroup W) *
            Nat.card (dualSubgroup U ⊓ dualSubgroup W : Subgroup _) := by
            rw [← dualSubgroup_sup, card_dualSubgroup]
      _ = Nat.card (dualSubgroup W) :=
            Subgroup.relIndex_mul_card (dualSubgroup U) (dualSubgroup W)
      _ = W.index := card_dualSubgroup W
  have h2 : W.relIndex U * (U ⊔ W).index = W.index := by
    rw [← Subgroup.relIndex_sup_right (H := U) (K := W)]
    exact Subgroup.relIndex_mul_index le_sup_right
  have hpos : 0 < (U ⊔ W).index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  exact Nat.mul_right_cancel hpos (h1.trans h2.symm)

/-- Directed distance reverses under Pontryagin duality: `ρ(W⊥, U⊥) = ρ(U, W)`. -/
theorem subgroupRho_dual (U W : Subgroup A) :
    subgroupRho (dualSubgroup W) (dualSubgroup U) = subgroupRho U W := by
  rw [subgroupRho_def, subgroupRho_def, relIndex_dualSubgroup]

/-- Symmetric distance is invariant under Pontryagin duality: `δ(U⊥, W⊥) = δ(U, W)`. -/
theorem subgroupDelta_dual (U W : Subgroup A) :
    subgroupDelta (dualSubgroup U) (dualSubgroup W) = subgroupDelta U W := by
  rw [subgroupDelta_def, subgroupDelta_def, subgroupRho_dual, subgroupRho_dual, add_comm]

end PontryaginDuality

section DistanceLaws

variable {A : Type*} [CommGroup A] [Finite A]

/-- Multiplicative relative-index triangle inequality:
`|U : U ⊓ W| ≤ |U : U ⊓ V| * |V : V ⊓ W|`. -/
theorem relIndex_triangle (U V W : Subgroup A) :
    W.relIndex U ≤ V.relIndex U * W.relIndex V := by
  have hfin : W.relIndex (U ⊔ (V ⊔ W)) ≠ 0 := relIndex_ne_zero_of_finite W (U ⊔ (V ⊔ W))
  have hle : U ⊔ W ≤ U ⊔ (V ⊔ W) := sup_le le_sup_left (le_sup_right.trans le_sup_right)
  calc W.relIndex U
      = W.relIndex (U ⊔ W) := (Subgroup.relIndex_sup_right (H := U) (K := W)).symm
    _ ≤ W.relIndex (U ⊔ (V ⊔ W)) := Subgroup.relIndex_le_of_le_right hle hfin
    _ = W.relIndex (V ⊔ W) * (V ⊔ W).relIndex (U ⊔ (V ⊔ W)) :=
        (Subgroup.relIndex_mul_relIndex W (V ⊔ W) (U ⊔ (V ⊔ W)) le_sup_right le_sup_right).symm
    _ = W.relIndex V * (V ⊔ W).relIndex U := by
        rw [Subgroup.relIndex_sup_right (H := V) (K := W),
          Subgroup.relIndex_sup_right (H := U) (K := V ⊔ W)]
    _ ≤ W.relIndex V * V.relIndex U :=
        Nat.mul_le_mul_left _
          (Subgroup.relIndex_le_of_le_left le_sup_left (relIndex_ne_zero_of_finite V U))
    _ = V.relIndex U * W.relIndex V := Nat.mul_comm _ _

/-- Directed triangle inequality for `subgroupRho`:
`ρ(U, W) ≤ ρ(U, V) + ρ(V, W)`. -/
theorem subgroupRho_triangle (U V W : Subgroup A) :
    subgroupRho U W ≤ subgroupRho U V + subgroupRho V W := by
  have hpos : (0 : ℝ) < ((W.relIndex U : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (relIndex_pos_of_finite W U)
  have h1 : ((V.relIndex U : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (relIndex_ne_zero_of_finite V U)
  have h2 : ((W.relIndex V : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (relIndex_ne_zero_of_finite W V)
  have hle : ((W.relIndex U : ℕ) : ℝ) ≤
      ((V.relIndex U : ℕ) : ℝ) * ((W.relIndex V : ℕ) : ℝ) := by
    exact_mod_cast relIndex_triangle U V W
  rw [subgroupRho_def, subgroupRho_def, subgroupRho_def, ← Real.log_mul h1 h2]
  exact Real.log_le_log hpos hle

/-- Lifting distance bound from an exact inclusion `A₀ ≤ B₀`:
`ρ(U, W) ≤ δ(U, A₀) + δ(W, B₀)`. -/
theorem subgroupRho_le_add_of_le {U W A₀ B₀ : Subgroup A} (hAB : A₀ ≤ B₀) :
    subgroupRho U W ≤ subgroupDelta U A₀ + subgroupDelta W B₀ := by
  have h1 : subgroupRho U W ≤ subgroupRho U A₀ + subgroupRho A₀ W :=
    subgroupRho_triangle U A₀ W
  have h2 : subgroupRho A₀ W ≤ subgroupRho A₀ B₀ + subgroupRho B₀ W :=
    subgroupRho_triangle A₀ B₀ W
  have h0 : subgroupRho A₀ B₀ = 0 := subgroupRho_eq_zero_of_le hAB
  have hU : subgroupRho U A₀ ≤ subgroupDelta U A₀ := subgroupRho_le_subgroupDelta U A₀
  have hW : subgroupRho B₀ W ≤ subgroupDelta W B₀ := subgroupRho_symm_le_subgroupDelta W B₀
  linarith

/-- Non-expansiveness of the directed distance `subgroupRho` under subgroup joins:
`ρ(U ⊔ T, W ⊔ T) ≤ ρ(U, W)`. -/
theorem subgroupRho_sup_le (U W T : Subgroup A) :
    subgroupRho (U ⊔ T) (W ⊔ T) ≤ subgroupRho U W := by
  have hsup : (U ⊔ T) ⊔ (W ⊔ T) = U ⊔ (W ⊔ T) := by
    rw [sup_assoc, sup_left_comm T W T, sup_idem, ← sup_assoc]
  have hnat : (W ⊔ T).relIndex (U ⊔ T) ≤ W.relIndex U := by
    rw [← Subgroup.relIndex_sup_right (H := U ⊔ T) (K := W ⊔ T), hsup,
      Subgroup.relIndex_sup_right (H := U) (K := W ⊔ T)]
    exact Subgroup.relIndex_le_of_le_left le_sup_left (relIndex_ne_zero_of_finite W U)
  have hpos : (0 : ℝ) < (((W ⊔ T).relIndex (U ⊔ T) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (relIndex_pos_of_finite (W ⊔ T) (U ⊔ T))
  exact Real.log_le_log hpos (Nat.cast_le.mpr hnat)

/-- Non-expansiveness of the symmetric distance `subgroupDelta` under subgroup joins:
`δ(U ⊔ T, W ⊔ T) ≤ δ(U, W)`. -/
theorem subgroupDelta_sup_le (U W T : Subgroup A) :
    subgroupDelta (U ⊔ T) (W ⊔ T) ≤ subgroupDelta U W :=
  add_le_add (subgroupRho_sup_le U W T) (subgroupRho_sup_le W U T)

/-- Non-expansiveness of the directed distance `subgroupRho` under subgroup meets, derived from
join non-expansiveness via Pontryagin duality: `ρ(U ⊓ T, W ⊓ T) ≤ ρ(U, W)`. -/
theorem subgroupRho_inf_le (U W T : Subgroup A) :
    subgroupRho (U ⊓ T) (W ⊓ T) ≤ subgroupRho U W := by
  have hfin : Finite (A →* (AlgebraicClosure ℚ)ˣ) :=
    Finite.of_equiv A (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity A
      (AlgebraicClosure ℚ)).some.symm.toEquiv
  calc subgroupRho (U ⊓ T) (W ⊓ T)
      = subgroupRho (dualSubgroup (W ⊓ T)) (dualSubgroup (U ⊓ T)) :=
          (subgroupRho_dual (U ⊓ T) (W ⊓ T)).symm
    _ = subgroupRho (dualSubgroup W ⊔ dualSubgroup T) (dualSubgroup U ⊔ dualSubgroup T) := by
          rw [dualSubgroup_inf, dualSubgroup_inf]
    _ ≤ subgroupRho (dualSubgroup W) (dualSubgroup U) :=
          subgroupRho_sup_le (dualSubgroup W) (dualSubgroup U) (dualSubgroup T)
    _ = subgroupRho U W := subgroupRho_dual U W

/-- Non-expansiveness of the symmetric distance `subgroupDelta` under subgroup meets:
`δ(U ⊓ T, W ⊓ T) ≤ δ(U, W)`. -/
theorem subgroupDelta_inf_le (U W T : Subgroup A) :
    subgroupDelta (U ⊓ T) (W ⊓ T) ≤ subgroupDelta U W :=
  add_le_add (subgroupRho_inf_le U W T) (subgroupRho_inf_le W U T)

/-- Triangle inequality for the symmetric subgroup distance `subgroupDelta`:
`δ(U, W) ≤ δ(U, V) + δ(V, W)`. -/
theorem subgroupDelta_triangle (U V W : Subgroup A) :
    subgroupDelta U W ≤ subgroupDelta U V + subgroupDelta V W := by
  have h1 := subgroupRho_triangle U V W
  have h2 := subgroupRho_triangle W V U
  simp only [subgroupDelta_def]
  linarith

end DistanceLaws

end Papers.arxiv_2608_09543

end
