module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koichi Inoue, "An alternative construction
   of the $G_2(2)$-graph", arXiv:2601.12235, https://arxiv.org/abs/2601.12235. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_12235/README.md.
-/

public import Mathlib.Algebra.Algebra.RestrictScalars
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic

import PaperLib.LinearAlgebra.SesquilinearForm.EpsilonHermitian
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Three-dimensional $\mathbb{F}_4$-unitary space, alternating form, and unit-norm vectors

This module sets up the $3$-dimensional Hermitian geometry over $\mathbb{F}_4$ from Section 4 of
`arXiv:2601.12235`:

1. The finite field `F4 := GaloisField 2 2`, Frobenius involution `σF4`, and primitive element
   `ωF4`.
2. Standard Hermitian model `(Fin 3 → F4, stdHermForm)` and orthonormal-basis isometry for any
   $3$-dimensional nondegenerate `σF4`-Hermitian space `(V, h)`.
3. Trace alternating $\mathbb{F}_2$-form `altForm` / `altFormZ2` (showing `finrank = 6` and
   nondegeneracy) and the $36$-element vertex set `UnitaryVertex h` (`h x x = 1`).
-/

public section

namespace Papers.arxiv_2601_12235

open scoped LinearAlgebra.Projectivization

/-! ### Section 1: The finite field `F4` and its Frobenius involution -/

/-- The finite field of four elements `𝔽₄ := GaloisField 2 2`. -/
abbrev F4 := GaloisField 2 2

/-- The Frobenius automorphism `x ↦ x ^ 2` of `𝔽₄`. -/
noncomputable def σF4 : F4 →+* F4 :=
  frobenius F4 2

/-- Definitional unfolding of `σF4`. -/
theorem σF4_def : σF4 = frobenius F4 2 := by rfl

/-- Evaluation of `σF4` at `x : F4`. -/
theorem σF4_apply (x : F4) : σF4 x = x ^ 2 := by rfl

/-- `Nat.card F4 = 4`. -/
theorem natCard_F4 : Nat.card F4 = 4 := by
  rw [GaloisField.card 2 2 (by decide : 2 ≠ 0)]; norm_num

/-- `F4` has cardinality `4`. -/
theorem card_F4 {inst : Fintype F4} : @Fintype.card F4 inst = 4 := by
  rw [@Fintype.card_eq_nat_card F4 inst, natCard_F4]

/-- `(2 : F4) = 0`. -/
theorem two_eq_zero_F4 : (2 : F4) = 0 := CharP.cast_eq_zero F4 2

/-- Every element `x : F4` satisfies `x + x = 0`. -/
theorem add_self_F4 (x : F4) : x + x = 0 := by rw [← two_mul, two_eq_zero_F4, zero_mul]

/-- In `F4`, `-x = x`. -/
theorem neg_eq_self_F4 (x : F4) : -x = x := by rw [neg_eq_iff_add_eq_zero, add_self_F4]

/-- Subtraction equals addition in `F4`. -/
theorem sub_eq_add_F4 (x y : F4) : x - y = x + y := by rw [sub_eq_add_neg, neg_eq_self_F4]

/-- Every element `x : F4` satisfies `x ^ 4 = x`. -/
theorem pow_four_F4 (x : F4) : x ^ 4 = x := by
  let _ : Fintype F4 := Fintype.ofFinite F4
  have h := FiniteField.pow_card x; rwa [card_F4] at h

/-- `σF4` is an involution on `F4`. -/
theorem σF4_involutive : Function.Involutive σF4 := fun x ↦ by
  rw [σF4_apply, σF4_apply, ← pow_mul]; exact pow_four_F4 x

/-- Every nonzero element `x : F4` satisfies `x ^ 3 = 1`. -/
theorem pow_three_eq_one_F4 {x : F4} (hx : x ≠ 0) : x ^ 3 = 1 := by
  let _ : Fintype F4 := Fintype.ofFinite F4
  have h := FiniteField.pow_card_sub_one_eq_one x hx; rwa [card_F4] at h

/-- `Nat.card F4ˣ = 3`. -/
theorem natCard_F4_units : Nat.card F4ˣ = 3 := by rw [Nat.card_units, natCard_F4]

/-- `F4ˣ` has cardinality `3`. -/
theorem card_F4_units {inst : Fintype F4ˣ} : @Fintype.card F4ˣ inst = 3 := by
  rw [@Fintype.card_eq_nat_card F4ˣ inst, natCard_F4_units]

/-- For `x ≠ 0` in `F4`, `σF4 x * x = 1`. -/
theorem σF4_mul_self_eq_one {x : F4} (hx : x ≠ 0) : σF4 x * x = 1 := by
  rw [σF4_apply, show x ^ 2 * x = x ^ 3 by ring]; exact pow_three_eq_one_F4 hx

/-- `σF4 x = x` holds if and only if `x = 0` or `x = 1`. -/
theorem σF4_eq_self_iff {x : F4} : σF4 x = x ↔ x = 0 ∨ x = 1 := by
  rw [σF4_apply]
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> norm_num⟩
  have hm : x * (x - 1) = 0 := by rw [mul_sub, mul_one, ← sq, sub_eq_zero]; exact h
  rcases mul_eq_zero.mp hm with rfl | h1
  · exact Or.inl rfl
  · exact Or.inr (sub_eq_zero.mp h1)

/-- `x + σF4 x = 0` if and only if `x = 0` or `x = 1`. -/
theorem add_σF4_eq_zero_iff {x : F4} : x + σF4 x = 0 ↔ x = 0 ∨ x = 1 := by
  rw [← sub_eq_add_F4, sub_eq_zero, eq_comm, σF4_eq_self_iff]

/-- Every element `x : F4` satisfies `x ^ 3 = 0 ∨ x ^ 3 = 1`. -/
theorem cube_eq_zero_or_one (x : F4) : x ^ 3 = 0 ∨ x ^ 3 = 1 := by
  classical
  exact if hx : x = 0 then Or.inl (by simp [hx]) else Or.inr (pow_three_eq_one_F4 hx)

/-- `x ^ 3 = 1` if and only if `x ≠ 0`. -/
theorem cube_eq_one_iff {x : F4} : x ^ 3 = 1 ↔ x ≠ 0 :=
  ⟨by rintro h rfl; norm_num at h, pow_three_eq_one_F4⟩

private lemma exists_primitive_F4 : ∃ x : F4, x ≠ 0 ∧ x ≠ 1 ∧ x ^ 2 = x + 1 := by
  classical
  let _ : Fintype F4 := Fintype.ofFinite F4
  have hcard : ({0, 1} : Finset F4).card < (Finset.univ : Finset F4).card := by
    rw [Finset.card_univ, card_F4]; exact lt_of_le_of_lt Finset.card_le_two (by decide)
  obtain ⟨x, -, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hx0 : x ≠ 0 := fun h ↦ hnot (by simp [h])
  have hx1 : x ≠ 1 := fun h ↦ hnot (by simp [h])
  have hfac : (x - 1) * (x ^ 2 + x + 1) = 0 := by
    rw [show (x - 1) * (x ^ 2 + x + 1) = x ^ 3 - 1 by ring, pow_three_eq_one_F4 hx0, sub_self]
  have hquad := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hx1)
  refine ⟨x, hx0, hx1, ?_⟩
  rw [← sub_eq_zero, sub_eq_add_F4]; simpa [add_assoc] using hquad

/-- A chosen primitive element `ω` of `F4` satisfying `ω ^ 2 = ω + 1`. -/
noncomputable def ωF4 : F4 := Classical.choose exists_primitive_F4

/-- `ωF4 ≠ 0`. -/
theorem ωF4_ne_zero : ωF4 ≠ 0 := (Classical.choose_spec exists_primitive_F4).1

/-- `ωF4 ≠ 1`. -/
theorem ωF4_ne_one : ωF4 ≠ 1 := (Classical.choose_spec exists_primitive_F4).2.1

/-- `ωF4 ^ 2 = ωF4 + 1`. -/
theorem ωF4_sq : ωF4 ^ 2 = ωF4 + 1 := (Classical.choose_spec exists_primitive_F4).2.2

/-- `σF4 ωF4 = ωF4 + 1`. -/
theorem σF4_ωF4 : σF4 ωF4 = ωF4 + 1 := by rw [σF4_apply, ωF4_sq]

/-- `σF4 (ωF4 + 1) = ωF4`. -/
theorem σF4_ωF4_add_one : σF4 (ωF4 + 1) = ωF4 := by
  rw [map_add, map_one, σF4_ωF4, add_assoc, add_self_F4, add_zero]

/-- `σF4` is not the identity ring homomorphism on `F4`. -/
theorem σF4_ne_id : σF4 ≠ RingHom.id F4 := fun h ↦ one_ne_zero <| by
  have hω := congrArg (· + ωF4) (congr($h ωF4))
  rw [σF4_ωF4, add_comm ωF4 1, add_assoc, add_self_F4, add_zero, RingHom.id_apply,
    add_self_F4] at hω
  exact hω

/-- The four elements `0, 1, ωF4, ωF4 + 1` of `F4` are pairwise distinct. -/
theorem F4_four_distinct :
    (0 : F4) ≠ 1 ∧ (0 : F4) ≠ ωF4 ∧ (0 : F4) ≠ ωF4 + 1 ∧
      (1 : F4) ≠ ωF4 ∧ (1 : F4) ≠ ωF4 + 1 ∧ ωF4 ≠ ωF4 + 1 := by
  have h0w1 : (0 : F4) ≠ ωF4 + 1 := fun h ↦ ωF4_ne_one <| by
    have h' := congrArg (· + 1) h.symm
    rwa [add_assoc, add_self_F4, add_zero, zero_add] at h'
  have h1w1 : (1 : F4) ≠ ωF4 + 1 := fun h ↦ ωF4_ne_zero <| by
    have h' := congrArg (· + 1) h.symm
    rw [add_assoc, add_self_F4, add_zero] at h'
    exact h'
  have hww1 : ωF4 ≠ ωF4 + 1 := fun h ↦ one_ne_zero <| by
    have h' := congrArg (ωF4 + ·) h.symm
    rw [← add_assoc, add_self_F4, zero_add] at h'
    exact h'
  exact ⟨zero_ne_one, ωF4_ne_zero.symm, h0w1, ωF4_ne_one.symm, h1w1, hww1⟩

/-- Every element of `F4` equals `0`, `1`, `ωF4`, or `ωF4 + 1`. -/
theorem mem_F4_cases (x : F4) : x = 0 ∨ x = 1 ∨ x = ωF4 ∨ x = ωF4 + 1 := by
  classical
  let _ : Fintype F4 := Fintype.ofFinite F4
  obtain ⟨h01, h0w, h0w1, h1w, h1w1, hww1⟩ := F4_four_distinct
  let S : Finset F4 := {0, 1, ωF4, ωF4 + 1}
  have hS : S.card = 4 := by simp [S, h01, h0w, h0w1, h1w, h1w1, hww1]
  have hx : x ∈ S := (Finset.eq_univ_of_card S (by rw [hS, card_F4])).symm ▸ Finset.mem_univ x
  simpa [S, or_assoc] using hx

/-- `x + σF4 x = 1` if and only if `x = ωF4` or `x = ωF4 + 1`. -/
theorem add_σF4_eq_one_iff {x : F4} : x + σF4 x = 1 ↔ x = ωF4 ∨ x = ωF4 + 1 := by
  obtain ⟨_, h0w, h0w1, h1w, h1w1, _⟩ := F4_four_distinct
  rcases mem_F4_cases x with rfl | rfl | rfl | rfl
  · simp [σF4_apply, h0w, h0w1]
  · simp [σF4_apply, add_self_F4, h1w, h1w1]
  · rw [σF4_ωF4, ← add_assoc, add_self_F4, zero_add]; simp
  · rw [σF4_ωF4_add_one, add_comm ωF4 1, add_assoc, add_self_F4, add_zero]; simp

/-- For every `x : F4`, `x + σF4 x` lies in `{0, 1}`. -/
theorem add_σF4_mem_F2 (x : F4) : x + σF4 x = 0 ∨ x + σF4 x = 1 := by
  rcases mem_F4_cases x with rfl | rfl | rfl | rfl
  · exact Or.inl (by simp [σF4_apply])
  · exact Or.inl (by simp [σF4_apply, add_self_F4])
  · exact Or.inr (add_σF4_eq_one_iff.mpr (Or.inl rfl))
  · exact Or.inr (add_σF4_eq_one_iff.mpr (Or.inr rfl))

/-! ### Section 2: Standard model `(Fin 3 → F4, stdHermForm)` and 3D unitary spaces -/

/-- The standard `σF4`-Hermitian form on `Fin 3 → F4`. -/
noncomputable def stdHermForm : (Fin 3 → F4) →ₛₗ[σF4] (Fin 3 → F4) →ₗ[F4] F4 :=
  LinearMap.mk₂'ₛₗ σF4 (RingHom.id F4) (fun x y ↦ ∑ i : Fin 3, σF4 (x i) * y i)
    (fun x₁ x₂ y ↦ by simp [map_add, add_mul, Finset.sum_add_distrib])
    (fun c x y ↦ by simp [map_mul, mul_assoc, Finset.mul_sum])
    (fun x y₁ y₂ ↦ by simp [mul_add, Finset.sum_add_distrib])
    (fun c x y ↦ by
      simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring)

/-- Definitional unfolding of `stdHermForm`. -/
theorem stdHermForm_def :
    stdHermForm =
      LinearMap.mk₂'ₛₗ σF4 (RingHom.id F4) (fun x y ↦ ∑ i : Fin 3, σF4 (x i) * y i)
        (fun x₁ x₂ y ↦ by simp [map_add, add_mul, Finset.sum_add_distrib])
        (fun c x y ↦ by simp [map_mul, mul_assoc, Finset.mul_sum])
        (fun x y₁ y₂ ↦ by simp [mul_add, Finset.sum_add_distrib])
        (fun c x y ↦ by
          simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring) := by rfl

/-- Evaluation formula for `stdHermForm`. -/
@[simp]
theorem stdHermForm_apply (x y : Fin 3 → F4) :
    stdHermForm x y = ∑ i : Fin 3, σF4 (x i) * y i := by
  rw [stdHermForm_def, LinearMap.mk₂'ₛₗ_apply]

/-- Coordinate expansion of `stdHermForm` on 3-vectors. -/
theorem stdHermForm_fin3 (x₀ x₁ x₂ y₀ y₁ y₂ : F4) :
    stdHermForm ![x₀, x₁, x₂] ![y₀, y₁, y₂] = σF4 x₀ * y₀ + σF4 x₁ * y₁ + σF4 x₂ * y₂ := by
  simp [Fin.sum_univ_three, add_assoc]

/-- Diagonal formula `stdHermForm x x = (x 0)^3 + (x 1)^3 + (x 2)^3`. -/
theorem stdHermForm_diag (x : Fin 3 → F4) :
    stdHermForm x x = (x 0) ^ 3 + (x 1) ^ 3 + (x 2) ^ 3 := by
  rw [stdHermForm_apply, Fin.sum_univ_three]; simp only [σF4_apply]; ring

/-- Characterization of unit-norm vectors in `(Fin 3 → F4, stdHermForm)`. -/
theorem stdHermForm_self_eq_one_iff (x : Fin 3 → F4) :
    stdHermForm x x = 1 ↔
      (∃ i : Fin 3, ∃ c : F4ˣ, x = Pi.single i (c : F4)) ∨ (∀ i : Fin 3, x i ≠ 0) := by
  rw [stdHermForm_diag]
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases h0 : x 0 = 0 <;> by_cases h1 : x 1 = 0 <;> by_cases h2 : x 2 = 0
    · simp [h0, h1, h2] at h
    · exact Or.inl ⟨2, Units.mk0 (x 2) h2, by ext i; fin_cases i <;> simp [h0, h1]⟩
    · exact Or.inl ⟨1, Units.mk0 (x 1) h1, by ext i; fin_cases i <;> simp [h0, h2]⟩
    · exfalso; rw [h0, zero_pow (by decide), zero_add, pow_three_eq_one_F4 h1,
        pow_three_eq_one_F4 h2, add_self_F4] at h; exact zero_ne_one h
    · exact Or.inl ⟨0, Units.mk0 (x 0) h0, by ext i; fin_cases i <;> simp [h1, h2]⟩
    · exfalso; rw [h1, zero_pow (by decide), add_zero, pow_three_eq_one_F4 h0,
        pow_three_eq_one_F4 h2, add_self_F4] at h; exact zero_ne_one h
    · exfalso; rw [h2, zero_pow (by decide), add_zero, pow_three_eq_one_F4 h0,
        pow_three_eq_one_F4 h1, add_self_F4] at h; exact zero_ne_one h
    · exact Or.inr fun i ↦ by fin_cases i <;> assumption
  · rintro (⟨i, c, rfl⟩ | hall)
    · fin_cases i <;> simp [pow_three_eq_one_F4 c.ne_zero]
    · rw [pow_three_eq_one_F4 (hall 0), pow_three_eq_one_F4 (hall 1),
        pow_three_eq_one_F4 (hall 2), add_self_F4, zero_add]

/-- `stdHermForm` is `σF4`-symmetric. -/
theorem isSymm_stdHermForm : stdHermForm.IsSymm where
  eq x y := by
    simp only [stdHermForm_apply, map_sum, map_mul, σF4_involutive _]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- `stdHermForm` is nondegenerate. -/
theorem nondegenerate_stdHermForm : stdHermForm.Nondegenerate := by
  have hsep : stdHermForm.SeparatingLeft := fun x hx ↦ by
    ext i
    have hi := hx (Pi.single i 1)
    rw [stdHermForm_apply, Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hmem; exact (hmem (Finset.mem_univ i)).elim
  exact ⟨hsep, fun y hy ↦ hsep y fun x ↦ isSymm_stdHermForm.eq_iff.mp (hy x)⟩

section AbstractUnitary

variable {V : Type*} [AddCommGroup V] [Module F4 V]

/-- Coordinate representation of the `i`-th basis vector under `b.equivFun`. -/
theorem basis_equivFun_self (b : Module.Basis (Fin 3) F4 V) (i : Fin 3) :
    b.equivFun (b i) = Pi.single i 1 := funext fun j ↦ by
  simp [b.equivFun_self, Pi.single_apply, eq_comm]

/-- For a `σF4`-symmetric form `h`, `h x x` is always `0` or `1`. -/
theorem apply_self_eq_zero_or_one {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm) (x : V) :
    h x x = 0 ∨ h x x = 1 :=
  σF4_eq_self_iff.mp (hh.eq x x)

private lemma exists_orthonormal_finBasis_of_finrank
    {U : Type*} [AddCommGroup U] [Module F4 U] [FiniteDimensional F4 U]
    {hU : U →ₛₗ[σF4] U →ₗ[F4] F4} (hhU : hU.IsSymm) (hndU : hU.Nondegenerate)
    {n : ℕ} (hn : Module.finrank F4 U = n) :
    ∃ b : Module.Basis (Fin n) F4 U, hU.IsOrthoᵢ b ∧ ∀ i, hU (b i) (b i) = 1 := by
  obtain ⟨b₀, hb₀⟩ := hhU.exists_isOrthoᵢ_finBasis_of_ne_id σF4_ne_id
  let b := b₀.reindex (finCongr hn)
  have hb : hU.IsOrthoᵢ b := fun i j hij ↦ by
    change hU (b i) (b j) = 0
    simp only [b, Module.Basis.coe_reindex, Function.comp_apply]
    exact hb₀ fun h ↦ hij ((finCongr hn).symm.injective h)
  refine ⟨b, hb, fun i ↦ (apply_self_eq_zero_or_one hhU (b i)).resolve_left fun h0 ↦ ?_⟩
  refine b.ne_zero i (hndU.1 (b i) fun y ↦ ?_)
  rw [← b.sum_repr y, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; rw [h0, mul_zero]
  · rw [hb hij, mul_zero]

/-- An orthonormal basis `b` induces an isometric linear equivalence
`(V, h) ≃ (Fin 3 → F4, stdHermForm)`. -/
theorem hermitian_equiv_fin3_of_orthonormal_basis {h : V →ₛₗ[σF4] V →ₗ[F4] F4}
    {b : Module.Basis (Fin 3) F4 V} (hb_ortho : h.IsOrthoᵢ b)
    (hb_norm : ∀ i, h (b i) (b i) = 1) :
    ∀ x y : V, stdHermForm (b.equivFun x) (b.equivFun y) = h x y := by
  intro x y
  conv_rhs => rw [← b.sum_equivFun x, ← b.sum_equivFun y]
  rw [map_sum]
  simp only [LinearMap.coe_sum, Finset.sum_apply, map_smulₛₗ, LinearMap.smul_apply,
    smul_eq_mul, map_sum, RingHom.id_apply, stdHermForm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · rw [hb_norm i, mul_one, mul_comm]
  · intro j _ hji; rw [hb_ortho hji, mul_zero]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

variable [FiniteDimensional F4 V]

/-- Every 3-dimensional nondegenerate `σF4`-Hermitian space `(V, h)` admits an orthonormal
`F4`-basis `b : Module.Basis (Fin 3) F4 V`. -/
theorem exists_orthonormal_basis {h : V →ₛₗ[σF4] V →ₗ[F4] F4}
    (hh : h.IsSymm) (hnd : h.Nondegenerate) (hdim : Module.finrank F4 V = 3) :
    ∃ b : Module.Basis (Fin 3) F4 V, h.IsOrthoᵢ b ∧ ∀ i, h (b i) (b i) = 1 :=
  exists_orthonormal_finBasis_of_finrank hh hnd hdim

/-- Any unit-norm vector `u` (`h u u = 1`) extends to an orthonormal `F4`-basis of `(V, h)`
with `b 0 = u`. -/
theorem exists_orthonormal_basis_with_first {h : V →ₛₗ[σF4] V →ₗ[F4] F4}
    (hh : h.IsSymm) (hnd : h.Nondegenerate) (hdim : Module.finrank F4 V = 3)
    {u : V} (hu : h u u = 1) :
    ∃ b : Module.Basis (Fin 3) F4 V, b 0 = u ∧ h.IsOrthoᵢ b ∧ ∀ i, h (b i) (b i) = 1 := by
  have hu_ne : h u u ≠ 0 := by rw [hu]; exact one_ne_zero
  have hu0 : u ≠ 0 := fun h0 ↦ hu_ne (by simp [h0])
  let W := (F4 ∙ u).orthogonalBilin h
  have hc : IsCompl (F4 ∙ u) W := h.isCompl_span_singleton_orthogonalBilin hu_ne
  have hdim_sum := Submodule.finrank_add_eq_of_isCompl hc
  rw [finrank_span_singleton hu0, hdim] at hdim_sum
  let hW := h.domRestrict₁₂ W W
  have hhW : hW.IsSymm := hh.domRestrict W
  have hndW : hW.Nondegenerate := by
    have hsep : hW.SeparatingLeft := fun ⟨w, hw⟩ hwall ↦ Subtype.ext <|
      hnd.1 w fun v ↦ by
        obtain ⟨x, hx, z, hz, rfl⟩ := Submodule.mem_sup.mp
          (by rw [hc.codisjoint.eq_top]; trivial : v ∈ (F4 ∙ u) ⊔ W)
        have hz0 : h w z = 0 := hwall ⟨z, hz⟩
        rw [map_add, hh.eq_iff.mpr (hw x hx), hz0, zero_add]
    exact ⟨hsep, fun y hy ↦ hsep y fun x ↦ hhW.eq_iff.mp (hy x)⟩
  obtain ⟨w, hw_ortho, hw_norm⟩ :=
    exists_orthonormal_finBasis_of_finrank hhW hndW (by omega : Module.finrank F4 W = 2)
  have hli : ∀ c : F4, ∀ y ∈ W, c • u + y = 0 → c = 0 := fun c y hy hcy ↦ by
    have hcuW : c • u ∈ W := by rw [eq_neg_of_add_eq_zero_left hcy]; exact neg_mem hy
    exact (smul_eq_zero.mp (Submodule.disjoint_def.mp hc.disjoint (c • u)
      (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self u)) hcuW)).resolve_right hu0
  have hsp : ∀ z : V, ∃ c : F4, z + c • u ∈ W := fun z ↦ ⟨-(h u z), fun x hx ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, map_add, map_smul, smul_eq_mul, hu,
      mul_one, add_neg_cancel, mul_zero]⟩
  refine ⟨Module.Basis.mkFinCons u w hli hsp, ?_, ?_, ?_⟩
  · change Module.Basis.mkFinCons u w hli hsp 0 = u; rw [Module.Basis.coe_mkFinCons]; rfl
  · intro i j; rw [Module.Basis.coe_mkFinCons]
    refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j <;> intro hij
    · exact (hij rfl).elim
    · exact (w j).2 u (Submodule.mem_span_singleton_self u)
    · exact hh.isRefl.eq_zero ((w i).2 u (Submodule.mem_span_singleton_self u))
    · exact hw_ortho fun heq ↦ hij (congrArg Fin.succ heq)
  · intro i; rw [Module.Basis.coe_mkFinCons]; exact Fin.cases hu (fun j ↦ hw_norm j) i

/-- Every 3-dimensional nondegenerate `σF4`-Hermitian space `(V, h)` is isometrically isomorphic
to `(Fin 3 → F4, stdHermForm)`. -/
theorem exists_hermitian_equiv_fin3 {h : V →ₛₗ[σF4] V →ₗ[F4] F4}
    (hh : h.IsSymm) (hnd : h.Nondegenerate) (hdim : Module.finrank F4 V = 3) :
    ∃ e : V ≃ₗ[F4] (Fin 3 → F4), ∀ x y, stdHermForm (e x) (e y) = h x y := by
  obtain ⟨b, hb_ortho, hb_norm⟩ := exists_orthonormal_basis hh hnd hdim
  exact ⟨b.equivFun, hermitian_equiv_fin3_of_orthonormal_basis hb_ortho hb_norm⟩

end AbstractUnitary

/-! ### Section 3: The alternating form `altForm` and the 36 unit-norm vertices `UnitaryVertex` -/

section AltAndVertex

variable {V : Type*} [AddCommGroup V] [Module F4 V]

/-- The trace/alternating `F2`-valued form `s(x, y) := h(x, y) + h(y, x)`. -/
noncomputable def altForm (h : V →ₛₗ[σF4] V →ₗ[F4] F4) (x y : V) : F4 := h x y + h y x

/-- Definitional unfolding of `altForm`. -/
theorem altForm_def (h : V →ₛₗ[σF4] V →ₗ[F4] F4) :
    altForm h = fun x y ↦ h x y + h y x := by rfl

/-- Pointwise formula for `altForm`. -/
theorem altForm_apply (h : V →ₛₗ[σF4] V →ₗ[F4] F4) (x y : V) :
    altForm h x y = h x y + h y x := by rfl

/-- `altForm h x x = 0` for every `x : V`. -/
@[simp]
theorem altForm_self (h : V →ₛₗ[σF4] V →ₗ[F4] F4) (x : V) : altForm h x x = 0 := by
  rw [altForm_apply, add_self_F4]

/-- `altForm h` is symmetric (`altForm h x y = altForm h y x`). -/
theorem altForm_comm (h : V →ₛₗ[σF4] V →ₗ[F4] F4) (x y : V) :
    altForm h x y = altForm h y x := by rw [altForm_apply, altForm_apply, add_comm]

/-- For symmetric `h`, `altForm h x y = 0` iff `h x y = 0` or `h x y = 1`. -/
theorem altForm_eq_zero_iff {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm) (x y : V) :
    altForm h x y = 0 ↔ h x y = 0 ∨ h x y = 1 := by
  rw [altForm_apply, ← hh.eq x y, add_σF4_eq_zero_iff]

private lemma altForm_mem_F2 {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm) (x y : V) :
    altForm h x y = 0 ∨ altForm h x y = 1 := by
  rw [altForm_apply, ← hh.eq x y]; exact add_σF4_mem_F2 (h x y)

/-- `altForm` viewed as a `ZMod 2`-bilinear form on `RestrictScalars (ZMod 2) F4 V`. -/
noncomputable def altFormZ2 (h : V →ₛₗ[σF4] V →ₗ[F4] F4) (hh : h.IsSymm) :
    RestrictScalars (ZMod 2) F4 V →ₗ[ZMod 2]
      RestrictScalars (ZMod 2) F4 V →ₗ[ZMod 2] ZMod 2 := by
  classical
  let toZ2 : F4 → ZMod 2 := fun c ↦ if c = 0 then 0 else 1
  have hcast : ∀ {c : F4}, (c = 0 ∨ c = 1) → algebraMap (ZMod 2) F4 (toZ2 c) = c := by
    rintro c (rfl | rfl) <;> simp [toZ2]
  have hinj : Function.Injective (algebraMap (ZMod 2) F4) := RingHom.injective _
  have hσ_z2 : ∀ r : ZMod 2, σF4 (algebraMap (ZMod 2) F4 r) = algebraMap (ZMod 2) F4 r :=
    fun r ↦ by
      have hr : r = 0 ∨ r = 1 := by
        fin_cases r
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hr with rfl | rfl <;> simp
  let ev := RestrictScalars.addEquiv (ZMod 2) F4 V
  refine LinearMap.mk₂' (ZMod 2) (ZMod 2) (fun x y ↦ toZ2 (altForm h (ev x) (ev y)))
    (fun x₁ x₂ y ↦ hinj ?_) (fun r x y ↦ hinj ?_) (fun x y₁ y₂ ↦ hinj ?_) (fun r x y ↦ hinj ?_)
  · simp only [map_add]
    rw [hcast (altForm_mem_F2 hh _ _), hcast (altForm_mem_F2 hh _ _),
      hcast (altForm_mem_F2 hh _ _)]
    simp only [altForm_apply, map_add, LinearMap.add_apply]; ring
  · rw [smul_eq_mul, map_mul, hcast (altForm_mem_F2 hh _ _), hcast (altForm_mem_F2 hh _ _)]
    simp only [ev, RestrictScalars.addEquiv_map_smul, altForm_apply, map_smulₛₗ,
      LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, hσ_z2]; ring
  · simp only [map_add]
    rw [hcast (altForm_mem_F2 hh _ _), hcast (altForm_mem_F2 hh _ _),
      hcast (altForm_mem_F2 hh _ _)]
    simp only [altForm_apply, map_add, LinearMap.add_apply]; ring
  · rw [smul_eq_mul, map_mul, hcast (altForm_mem_F2 hh _ _), hcast (altForm_mem_F2 hh _ _)]
    simp only [ev, RestrictScalars.addEquiv_map_smul, altForm_apply, map_smulₛₗ,
      LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, hσ_z2]; ring

/-- `algebraMap (ZMod 2) F4 (altFormZ2 h hh x y) = altForm h x y`. -/
theorem algebraMap_altFormZ2 {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm)
    (x y : RestrictScalars (ZMod 2) F4 V) :
    algebraMap (ZMod 2) F4 (altFormZ2 h hh x y) =
      altForm h (RestrictScalars.addEquiv (ZMod 2) F4 V x)
        (RestrictScalars.addEquiv (ZMod 2) F4 V y) := by
  classical
  have hmem := altForm_mem_F2 hh (RestrictScalars.addEquiv (ZMod 2) F4 V x)
    (RestrictScalars.addEquiv (ZMod 2) F4 V y)
  have hval : altFormZ2 h hh x y =
      if altForm h (RestrictScalars.addEquiv (ZMod 2) F4 V x)
        (RestrictScalars.addEquiv (ZMod 2) F4 V y) = 0 then 0 else 1 := rfl
  rw [hval]; rcases hmem with heq | heq <;> rw [heq] <;> simp

/-- `altFormZ2 h hh x y = 0` iff `altForm h x y = 0`. -/
theorem altFormZ2_eq_zero_iff {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm)
    (x y : RestrictScalars (ZMod 2) F4 V) :
    altFormZ2 h hh x y = 0 ↔
      altForm h (RestrictScalars.addEquiv (ZMod 2) F4 V x)
        (RestrictScalars.addEquiv (ZMod 2) F4 V y) = 0 := by
  rw [← (RingHom.injective (algebraMap (ZMod 2) F4)).eq_iff, map_zero, algebraMap_altFormZ2]

/-- `altFormZ2 h hh` is alternating. -/
theorem altFormZ2_isAlt {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm) :
    (altFormZ2 h hh).IsAlt := fun x ↦ by
  rw [altFormZ2_eq_zero_iff, altForm_self]

/-- `altFormZ2 h hh` is a nondegenerate alternating `F2`-bilinear form whenever `h` is
nondegenerate. -/
theorem altFormZ2_nondegenerate {h : V →ₛₗ[σF4] V →ₗ[F4] F4}
    (hh : h.IsSymm) (hnd : h.Nondegenerate) :
    (altFormZ2 h hh).Nondegenerate := by
  have hrefl := (altFormZ2_isAlt hh).isRefl
  have hsep : (altFormZ2 h hh).SeparatingLeft := fun x hx ↦ by
    let x₀ := RestrictScalars.addEquiv (ZMod 2) F4 V x
    have h0 : ∀ y : V, altForm h x₀ y = 0 := fun y ↦ by
      simpa [x₀, altFormZ2_eq_zero_iff] using hx ((RestrictScalars.addEquiv (ZMod 2) F4 V).symm y)
    have hx0 : x₀ = 0 := hnd.1 x₀ fun y ↦ by
      have hsum : h x₀ (ωF4 • y) + h (ωF4 • y) x₀ = 0 := by simpa [altForm_apply] using h0 (ωF4 • y)
      rw [map_smul, smul_eq_mul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, σF4_ωF4] at hsum
      have heq : h x₀ y = h y x₀ := by
        rw [← sub_eq_zero, sub_eq_add_F4]; simpa [altForm_apply] using h0 y
      rw [← heq] at hsum
      have hsimp : (ωF4 + (ωF4 + 1)) * h x₀ y = 0 := by linear_combination hsum
      rwa [← add_assoc, add_self_F4, zero_add, one_mul] at hsimp
    exact (RestrictScalars.addEquiv (ZMod 2) F4 V).map_eq_zero_iff.mp hx0
  exact ⟨hsep, fun y hy ↦ hsep y fun x ↦ hrefl.eq_iff.mp (hy x)⟩

/-- Viewed over `ZMod 2`, a 3-dimensional `F4`-space has dimension `6`. -/
theorem finrank_ZMod2_restrictScalars [FiniteDimensional F4 V]
    (hdim : Module.finrank F4 V = 3) :
    Module.finrank (ZMod 2) (RestrictScalars (ZMod 2) F4 V) = 6 := by
  let eV := LinearEquiv.ofFinrankEq V (Fin 3 → F4) (by rw [hdim, Module.finrank_fin_fun])
  let eF := LinearEquiv.ofFinrankEq F4 (Fin 2 → ZMod 2)
    (by rw [GaloisField.finrank 2 (by decide : 2 ≠ 0), Module.finrank_fin_fun])
  let ev := RestrictScalars.addEquiv (ZMod 2) F4 V
  let E : RestrictScalars (ZMod 2) F4 V ≃ₗ[ZMod 2] (Fin 3 → Fin 2 → ZMod 2) :=
    { toFun := fun x i ↦ eF (eV (ev x) i)
      invFun := fun y ↦ ev.symm (eV.symm fun i ↦ eF.symm (y i))
      left_inv := fun x ↦ by simp only [LinearEquiv.symm_apply_apply]; exact ev.symm_apply_apply x
      right_inv := fun y ↦ by ext i j; simp
      map_add' := fun x₁ x₂ ↦ by ext i j; simp
      map_smul' := fun r x ↦ by
        ext i j
        simp only [RingHom.id_apply, ev, RestrictScalars.addEquiv_map_smul, map_smul, Pi.smul_apply]
        rw [smul_eq_mul, ← Algebra.smul_def, map_smul, Pi.smul_apply] }
  rw [E.finrank_eq, Module.finrank_pi_fintype, Module.finrank_fin_fun]; norm_num

/-- The vertex set `V₁ := {x ∈ V | h x x = 1}` of unit-norm vectors. -/
@[ext]
structure UnitaryVertex (h : V →ₛₗ[σF4] V →ₗ[F4] F4) where
  /-- The underlying vector in `V`. -/
  val : V
  /-- Unit-norm condition `h val val = 1`. -/
  norm_eq_one : h val val = 1

/-- Coercion from `UnitaryVertex h` to `V`. -/
instance instCoeOutUnitaryVertex (h : V →ₛₗ[σF4] V →ₗ[F4] F4) :
    CoeOut (UnitaryVertex h) V := ⟨UnitaryVertex.val⟩

/-- Every `UnitaryVertex h` has nonzero underlying vector. -/
theorem UnitaryVertex.ne_zero {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (x : UnitaryVertex h) :
    x.val ≠ 0 := fun h0 ↦ by
  have h1 := x.norm_eq_one; rw [h0, map_zero] at h1; exact zero_ne_one h1

/-- Classical `DecidableEq` on `UnitaryVertex h`. -/
noncomputable instance instDecidableEqUnitaryVertex (h : V →ₛₗ[σF4] V →ₗ[F4] F4) :
    DecidableEq (UnitaryVertex h) := Classical.decEq _

/-- `Finite` instance on `UnitaryVertex h` when `V` is finite-dimensional over `F4`. -/
instance instFiniteUnitaryVertex [FiniteDimensional F4 V] (h : V →ₛₗ[σF4] V →ₗ[F4] F4) :
    Finite (UnitaryVertex h) := by
  have : Finite V := Module.finite_of_finite F4
  exact Finite.of_injective UnitaryVertex.val fun _ _ hxy ↦ UnitaryVertex.ext hxy

/-- `Fintype` instance on `UnitaryVertex h` when `V` is finite-dimensional over `F4`. -/
noncomputable instance instFintypeUnitaryVertex [FiniteDimensional F4 V]
    (h : V →ₛₗ[σF4] V →ₗ[F4] F4) : Fintype (UnitaryVertex h) := Fintype.ofFinite _

/-- The projective point `[x]` associated to a unit-norm vector `x : UnitaryVertex h`. -/
noncomputable def UnitaryVertex.projPoint {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (x : UnitaryVertex h) :
    ℙ F4 V := Projectivization.mk F4 x.val x.ne_zero

/-- Definitional unfolding of `UnitaryVertex.projPoint`. -/
theorem UnitaryVertex.projPoint_def {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (x : UnitaryVertex h) :
    x.projPoint = Projectivization.mk F4 x.val x.ne_zero := by rfl

/-- Equivalence between `UnitaryVertex h` and `{x : V // h x x = 1}`. -/
def UnitaryVertex.equivSubtype (h : V →ₛₗ[σF4] V →ₗ[F4] F4) :
    UnitaryVertex h ≃ {x : V // h x x = 1} where
  toFun x := ⟨x.val, x.norm_eq_one⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

end AltAndVertex

private lemma card_unitaryVertex_stdHermForm : Fintype.card (UnitaryVertex stdHermForm) = 36 := by
  classical
  let _ : Fintype F4 := Fintype.ofFinite F4
  let _ : Fintype F4ˣ := Fintype.ofFinite F4ˣ
  let φ : (Fin 3 × F4ˣ) ⊕ (Fin 3 → F4ˣ) → UnitaryVertex stdHermForm :=
    Sum.elim
      (fun p ↦ ⟨Pi.single p.1 (p.2 : F4),
        (stdHermForm_self_eq_one_iff _).mpr (Or.inl ⟨p.1, p.2, rfl⟩)⟩)
      (fun f ↦ ⟨fun i ↦ (f i : F4),
        (stdHermForm_self_eq_one_iff _).mpr (Or.inr fun i ↦ (f i).ne_zero)⟩)
  have hbij : Function.Bijective φ := by
    refine ⟨?_, fun x ↦ ?_⟩
    · rintro (⟨i₁, c₁⟩ | f₁) (⟨i₂, c₂⟩ | f₂) heq
      · have hv := congrArg UnitaryVertex.val heq; dsimp [φ] at hv
        by_cases hi : i₁ = i₂
        · subst hi
          exact congrArg Sum.inl (Prod.ext rfl (Units.ext (by simpa using congrFun hv i₁)))
        · exfalso; have h0 := congrFun hv i₁; simp [hi, c₁.ne_zero] at h0
      · exfalso; have h0 := congrFun (congrArg UnitaryVertex.val heq) (i₁ + 1)
        have hne : (i₁ + 1 : Fin 3) ≠ i₁ := by fin_cases i₁ <;> decide
        dsimp [φ] at h0; rw [Pi.single_eq_of_ne hne] at h0; exact (f₂ _).ne_zero h0.symm
      · exfalso; have h0 := congrFun (congrArg UnitaryVertex.val heq) (i₂ + 1)
        have hne : (i₂ + 1 : Fin 3) ≠ i₂ := by fin_cases i₂ <;> decide
        dsimp [φ] at h0; rw [Pi.single_eq_of_ne hne] at h0; exact (f₁ _).ne_zero h0
      · exact congrArg Sum.inr
          (funext fun i ↦ Units.ext (congrFun (congrArg UnitaryVertex.val heq) i))
    · rcases (stdHermForm_self_eq_one_iff x.val).mp x.norm_eq_one with ⟨i, c, h⟩ | hall
      · exact ⟨Sum.inl (i, c), UnitaryVertex.ext h.symm⟩
      · exact ⟨Sum.inr fun i ↦ Units.mk0 (x.val i) (hall i), UnitaryVertex.ext rfl⟩
  rw [← Fintype.card_of_bijective hbij, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_pi, Fintype.card_fin, card_F4_units]; norm_num

/-- A 3-dimensional nondegenerate Hermitian space `(V, h)` has `36` unit-norm vectors. -/
theorem card_unitaryVertex {V : Type*} [AddCommGroup V] [Module F4 V] [FiniteDimensional F4 V]
    {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm) (hnd : h.Nondegenerate)
    (hdim : Module.finrank F4 V = 3) : Fintype.card (UnitaryVertex h) = 36 := by
  obtain ⟨e, he⟩ := exists_hermitian_equiv_fin3 hh hnd hdim
  let eqv : UnitaryVertex h ≃ UnitaryVertex stdHermForm :=
    { toFun := fun x ↦ ⟨e x.val, by rw [he, x.norm_eq_one]⟩
      invFun := fun y ↦ ⟨e.symm y.val, by
        simpa [← he (e.symm y.val) (e.symm y.val)] using y.norm_eq_one⟩
      left_inv := fun x ↦ UnitaryVertex.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ UnitaryVertex.ext (e.apply_symm_apply y.val) }
  rw [Fintype.card_congr eqv, card_unitaryVertex_stdHermForm]

end Papers.arxiv_2601_12235
