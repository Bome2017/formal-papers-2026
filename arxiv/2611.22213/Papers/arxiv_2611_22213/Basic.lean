module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jürgen Leiterer, "On continuous unitriangular matrices on R^2", arXiv:2611.22213 (v1),
https://arxiv.org/abs/2611.22213v1. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Homotopy.Contractible

import Mathlib.Analysis.Complex.Tietze
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Continuous Unitriangular Matrices: Basic Definitions, Folklore, and Lower Bound

This file formalizes Sections 1–4 of Jürgen Leiterer,
"On continuous unitriangular matrices on $\mathbb{R}^2$" (`arXiv:2611.22213v1`).

## Main declarations

* `Matrix.SpecialLinearGroup.sl2Upper`, `Matrix.SpecialLinearGroup.sl2Lower`:
  upper and lower unitriangular matrices in `SL(2, ℂ)`.
* `Matrix.SpecialLinearGroup.sl2UpperMap`, `Matrix.SpecialLinearGroup.sl2LowerMap`:
  continuous unitriangular matrix-valued maps `C(M, SL(2, ℂ))`.
* `Matrix.SpecialLinearGroup.nullhomotopic_sl2UpperMap`,
  `Matrix.SpecialLinearGroup.nullhomotopic_sl2LowerMap`,
  `Matrix.SpecialLinearGroup.nullhomotopic_mul_sl2`:
  nullhomotopy of unitriangular maps and closure of nullhomotopic maps under multiplication.
* `Matrix.SpecialLinearGroup.sl2MkCont`: constructor for `C(M, SL(2, ℂ))` from four
  continuous complex-valued functions with determinant identically `1`.
* `Matrix.SpecialLinearGroup.IsUnitriangularMap`, `Matrix.SpecialLinearGroup.vMin`:
  unitriangular maps and the minimal factorization length invariant $V_{\min}(M)$.
* `Matrix.SpecialLinearGroup.exists_three_alternating_of_length_le_three`,
  `Matrix.SpecialLinearGroup.exists_four_alternating_of_length_le_four`,
  `Matrix.SpecialLinearGroup.four_le_vMin`: alternating normal forms for short products and
  the universal lower bound $4 \le V_{\min}(M)$ for nonempty $M$.
* `Matrix.SpecialLinearGroup.sl2_factor_three_lower_of_b_ne_zero`,
  `Matrix.SpecialLinearGroup.sl2_factor_three_upper_of_c_ne_zero`,
  `Matrix.SpecialLinearGroup.sl2_factor_four_of_a_ne_zero`:
  3-factor and 4-factor unitriangular factorizations under nonvanishing entry conditions.
* `Matrix.SpecialLinearGroup.mat2OpNorm`,
  `Matrix.SpecialLinearGroup.norm_apply_zero_zero_le_mat2OpNorm`,
  `Matrix.SpecialLinearGroup.continuous_mat2OpNorm`,
  `Matrix.SpecialLinearGroup.sl2_factor_four_of_opNorm_sub_one_lt_one`,
  `Matrix.SpecialLinearGroup.sl2_factor_finite_of_compact_contractible`:
  operator-norm estimate, 4-factor decomposition near the identity, and finite factorization on
  compact contractible metric spaces.
* `Matrix.SpecialLinearGroup.counterexampleMatrix`,
  `Matrix.SpecialLinearGroup.no_four_unitriangular_counterexampleMatrix`,
  `Matrix.SpecialLinearGroup.five_le_vMin_of_isClosed_homeomorph`:
  the obstruction on the closed unit disk and the lower bound $5 \le V_{\min}(M)$ for normal
  spaces containing a closed copy of the closed unit disk.

## Source correspondence

* Section 1 Definition: `Matrix.SpecialLinearGroup.IsUnitriangularMap`,
  `Matrix.SpecialLinearGroup.vMin`.
* Proposition `\label{15.10.2622}`: `Matrix.SpecialLinearGroup.sl2_factor_three_lower_of_b_ne_zero`.
* Proposition `\label{28.10.26}`: `Matrix.SpecialLinearGroup.sl2_factor_three_upper_of_c_ne_zero`.
* Proposition `\label{15.10.2622neu}`: `Matrix.SpecialLinearGroup.sl2_factor_four_of_a_ne_zero`.
* Remark `\label{24.10.26'}`: `Matrix.SpecialLinearGroup.norm_apply_zero_zero_le_mat2OpNorm`.
* Proposition `\label{24.10.26''}`:
  `Matrix.SpecialLinearGroup.sl2_factor_four_of_opNorm_sub_one_lt_one`.
* Proposition `\label{24.10.26+}`:
  `Matrix.SpecialLinearGroup.sl2_factor_finite_of_compact_contractible`.
* Equation `\eqref{26.10.2611}`: `Matrix.SpecialLinearGroup.counterexampleMatrix`.
* Proposition `\label{11.10.26''}`:
  `Matrix.SpecialLinearGroup.no_four_unitriangular_counterexampleMatrix`.
* Theorem `\label{25.10.26}`: `Matrix.SpecialLinearGroup.five_le_vMin_of_isClosed_homeomorph`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped MatrixGroups Topology

namespace Matrix.SpecialLinearGroup

section Unitriangular

/-- The upper unitriangular matrix `[[1, z], [0, 1]]` in `SL(2, ℂ)`. -/
def sl2Upper (z : ℂ) : SL(2, ℂ) :=
  ⟨1 + Matrix.single 0 1 z, by simp [Matrix.det_fin_two]⟩

/-- The lower unitriangular matrix `[[1, 0], [z, 1]]` in `SL(2, ℂ)`. -/
def sl2Lower (z : ℂ) : SL(2, ℂ) :=
  ⟨1 + Matrix.single 1 0 z, by simp [Matrix.det_fin_two]⟩

lemma sl2Upper_def (z : ℂ) :
    (sl2Upper z : Matrix (Fin 2) (Fin 2) ℂ) = 1 + Matrix.single 0 1 z := rfl

lemma sl2Lower_def (z : ℂ) :
    (sl2Lower z : Matrix (Fin 2) (Fin 2) ℂ) = 1 + Matrix.single 1 0 z := rfl

@[simp, grind =]
lemma sl2Upper_apply_zero_zero (z : ℂ) :
    (sl2Upper z : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 := by
  simp [sl2Upper_def]

@[simp, grind =]
lemma sl2Upper_apply_zero_one (z : ℂ) :
    (sl2Upper z : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = z := by
  simp [sl2Upper_def]

@[simp, grind =]
lemma sl2Upper_apply_one_zero (z : ℂ) :
    (sl2Upper z : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
  simp [sl2Upper_def]

@[simp, grind =]
lemma sl2Upper_apply_one_one (z : ℂ) :
    (sl2Upper z : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 := by
  simp [sl2Upper_def]

@[simp, grind =]
lemma sl2Lower_apply_zero_zero (z : ℂ) :
    (sl2Lower z : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 := by
  simp [sl2Lower_def]

@[simp, grind =]
lemma sl2Lower_apply_zero_one (z : ℂ) :
    (sl2Lower z : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
  simp [sl2Lower_def]

@[simp, grind =]
lemma sl2Lower_apply_one_zero (z : ℂ) :
    (sl2Lower z : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = z := by
  simp [sl2Lower_def]

@[simp, grind =]
lemma sl2Lower_apply_one_one (z : ℂ) :
    (sl2Lower z : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 := by
  simp [sl2Lower_def]

@[simp, grind =]
lemma sl2Upper_zero : sl2Upper 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp, grind =]
lemma sl2Lower_zero : sl2Lower 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma sl2Upper_add (z w : ℂ) : sl2Upper (z + w) = sl2Upper z * sl2Upper w := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

lemma sl2Lower_add (z w : ℂ) : sl2Lower (z + w) = sl2Lower z * sl2Lower w := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

@[simp, grind =]
lemma sl2Upper_inv (z : ℂ) : (sl2Upper z)⁻¹ = sl2Upper (-z) := by
  apply inv_eq_of_mul_eq_one_left
  rw [← sl2Upper_add, neg_add_cancel, sl2Upper_zero]

@[simp, grind =]
lemma sl2Lower_inv (z : ℂ) : (sl2Lower z)⁻¹ = sl2Lower (-z) := by
  apply inv_eq_of_mul_eq_one_left
  rw [← sl2Lower_add, neg_add_cancel, sl2Lower_zero]

@[simp, grind =]
lemma sl2Upper_transpose (z : ℂ) : (sl2Upper z)ᵀ = sl2Lower z := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp, grind =]
lemma sl2Lower_transpose (z : ℂ) : (sl2Lower z)ᵀ = sl2Upper z := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[continuity, fun_prop]
lemma continuous_sl2Upper : Continuous sl2Upper := by
  refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
  fin_cases i <;> fin_cases j
  · simpa using continuous_const
  · simpa using continuous_id'
  · simpa using continuous_const
  · simpa using continuous_const

@[continuity, fun_prop]
lemma continuous_sl2Lower : Continuous sl2Lower := by
  refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
  fin_cases i <;> fin_cases j
  · simpa using continuous_const
  · simpa using continuous_const
  · simpa using continuous_id'
  · simpa using continuous_const

section ContinuousMaps

variable {M : Type*} [TopologicalSpace M]

/-- The continuous upper unitriangular matrix-valued map `z ↦ sl2Upper (f z)`. -/
def sl2UpperMap (f : C(M, ℂ)) : C(M, SL(2, ℂ)) where
  toFun z := sl2Upper (f z)
  continuous_toFun := continuous_sl2Upper.comp f.continuous

/-- The continuous lower unitriangular matrix-valued map `z ↦ sl2Lower (f z)`. -/
def sl2LowerMap (f : C(M, ℂ)) : C(M, SL(2, ℂ)) where
  toFun z := sl2Lower (f z)
  continuous_toFun := continuous_sl2Lower.comp f.continuous

lemma sl2UpperMap_def (f : C(M, ℂ)) : (sl2UpperMap f : M → SL(2, ℂ)) = fun z ↦ sl2Upper (f z) :=
  rfl

lemma sl2LowerMap_def (f : C(M, ℂ)) : (sl2LowerMap f : M → SL(2, ℂ)) = fun z ↦ sl2Lower (f z) :=
  rfl

@[simp, grind =]
lemma sl2UpperMap_apply (f : C(M, ℂ)) (z : M) : sl2UpperMap f z = sl2Upper (f z) := rfl

@[simp, grind =]
lemma sl2LowerMap_apply (f : C(M, ℂ)) (z : M) : sl2LowerMap f z = sl2Lower (f z) := rfl

@[simp, grind =]
lemma sl2UpperMap_zero : sl2UpperMap (0 : C(M, ℂ)) = 1 := by
  ext z : 1
  simp

@[simp, grind =]
lemma sl2LowerMap_zero : sl2LowerMap (0 : C(M, ℂ)) = 1 := by
  ext z : 1
  simp

lemma sl2UpperMap_add (f g : C(M, ℂ)) : sl2UpperMap (f + g) = sl2UpperMap f * sl2UpperMap g := by
  ext z : 1
  simp [sl2Upper_add]

lemma sl2LowerMap_add (f g : C(M, ℂ)) : sl2LowerMap (f + g) = sl2LowerMap f * sl2LowerMap g := by
  ext z : 1
  simp [sl2Lower_add]

@[simp, grind =]
lemma sl2UpperMap_inv (f : C(M, ℂ)) : (sl2UpperMap f)⁻¹ = sl2UpperMap (-f) := by
  ext z : 1
  simp

@[simp, grind =]
lemma sl2LowerMap_inv (f : C(M, ℂ)) : (sl2LowerMap f)⁻¹ = sl2LowerMap (-f) := by
  ext z : 1
  simp

lemma sl2UpperMap_comp {N : Type*} [TopologicalSpace N] (f : C(M, ℂ)) (g : C(N, M)) :
    (sl2UpperMap f).comp g = sl2UpperMap (f.comp g) := rfl

lemma sl2LowerMap_comp {N : Type*} [TopologicalSpace N] (f : C(M, ℂ)) (g : C(N, M)) :
    (sl2LowerMap f).comp g = sl2LowerMap (f.comp g) := rfl

/-- Any continuous upper unitriangular map is nullhomotopic. -/
theorem nullhomotopic_sl2UpperMap (f : C(M, ℂ)) : (sl2UpperMap f).Nullhomotopic := by
  refine ⟨1, ⟨⟨fun (t, z) ↦ sl2Upper ((1 - (t : ℝ)) * f z), ?_⟩, ?_, ?_⟩⟩
  · fun_prop
  · intro z; simp
  · intro z; simp

/-- Any continuous lower unitriangular map is nullhomotopic. -/
theorem nullhomotopic_sl2LowerMap (f : C(M, ℂ)) : (sl2LowerMap f).Nullhomotopic := by
  refine ⟨1, ⟨⟨fun (t, z) ↦ sl2Lower ((1 - (t : ℝ)) * f z), ?_⟩, ?_, ?_⟩⟩
  · fun_prop
  · intro z; simp
  · intro z; simp

/-- The pointwise product of two nullhomotopic maps in `C(M, SL(2, ℂ))` is nullhomotopic. -/
theorem nullhomotopic_mul_sl2 {A B : C(M, SL(2, ℂ))}
    (hA : A.Nullhomotopic) (hB : B.Nullhomotopic) : (A * B).Nullhomotopic := by
  obtain ⟨yA, ⟨HA⟩⟩ := hA
  obtain ⟨yB, ⟨HB⟩⟩ := hB
  refine ⟨yA * yB, ⟨⟨fun p ↦ HA p * HB p, ?_⟩, ?_, ?_⟩⟩
  · exact (HA.continuous.comp continuous_id).mul (HB.continuous.comp continuous_id)
  · intro z; simp [HA.apply_zero, HB.apply_zero]
  · intro z; simp [HA.apply_one, HB.apply_one]

/-- Construct a continuous map `M → SL(2, ℂ)` from four continuous entry functions whose
determinant is identically `1`. -/
def sl2MkCont (a b c d : M → ℂ) (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) (hdet : ∀ z, a z * d z - b z * c z = 1) :
    C(M, SL(2, ℂ)) where
  toFun z := ⟨Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then a z else b z) else (if j = 0 then c z else d z),
    by simp [Matrix.det_fin_two, hdet z]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
    fin_cases i <;> fin_cases j <;> simpa

@[simp, grind =]
lemma sl2MkCont_apply_zero_zero (a b c d : M → ℂ) (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) (hdet : ∀ z, a z * d z - b z * c z = 1) (z : M) :
    (sl2MkCont a b c d ha hb hc hd hdet z : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = a z := rfl

@[simp, grind =]
lemma sl2MkCont_apply_zero_one (a b c d : M → ℂ) (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) (hdet : ∀ z, a z * d z - b z * c z = 1) (z : M) :
    (sl2MkCont a b c d ha hb hc hd hdet z : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = b z := rfl

@[simp, grind =]
lemma sl2MkCont_apply_one_zero (a b c d : M → ℂ) (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) (hdet : ∀ z, a z * d z - b z * c z = 1) (z : M) :
    (sl2MkCont a b c d ha hb hc hd hdet z : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = c z := rfl

@[simp, grind =]
lemma sl2MkCont_apply_one_one (a b c d : M → ℂ) (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) (hdet : ∀ z, a z * d z - b z * c z = 1) (z : M) :
    (sl2MkCont a b c d ha hb hc hd hdet z : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = d z := rfl

end ContinuousMaps

end Unitriangular

section VMin

section

variable {M : Type*} [TopologicalSpace M]

/-- A continuous map `M → SL(2, ℂ)` is unitriangular if it takes values exclusively in upper or
exclusively in lower unitriangular matrices. -/
def IsUnitriangularMap (A : C(M, SL(2, ℂ))) : Prop :=
  (∃ f : C(M, ℂ), A = sl2UpperMap f) ∨ (∃ f : C(M, ℂ), A = sl2LowerMap f)

lemma isUnitriangularMap_def (A : C(M, SL(2, ℂ))) :
    IsUnitriangularMap A ↔
      (∃ f : C(M, ℂ), A = sl2UpperMap f) ∨ (∃ f : C(M, ℂ), A = sl2LowerMap f) := Iff.rfl

@[simp]
lemma isUnitriangularMap_sl2UpperMap (f : C(M, ℂ)) : IsUnitriangularMap (sl2UpperMap f) :=
  Or.inl ⟨f, rfl⟩

@[simp]
lemma isUnitriangularMap_sl2LowerMap (f : C(M, ℂ)) : IsUnitriangularMap (sl2LowerMap f) :=
  Or.inr ⟨f, rfl⟩

lemma isUnitriangularMap_inv {A : C(M, SL(2, ℂ))} (hA : IsUnitriangularMap A) :
    IsUnitriangularMap A⁻¹ := by
  rcases hA with ⟨f, rfl⟩ | ⟨f, rfl⟩
  · exact Or.inl ⟨-f, sl2UpperMap_inv f⟩
  · exact Or.inr ⟨-f, sl2LowerMap_inv f⟩

lemma isUnitriangularMap_comp {N : Type*} [TopologicalSpace N] {A : C(M, SL(2, ℂ))}
    (hA : IsUnitriangularMap A) (g : C(N, M)) : IsUnitriangularMap (A.comp g) := by
  rcases hA with ⟨f, rfl⟩ | ⟨f, rfl⟩
  · exact Or.inl ⟨f.comp g, rfl⟩
  · exact Or.inr ⟨f.comp g, rfl⟩

lemma nullhomotopic_of_isUnitriangularMap {A : C(M, SL(2, ℂ))} (hA : IsUnitriangularMap A) :
    A.Nullhomotopic := by
  rcases hA with ⟨f, rfl⟩ | ⟨f, rfl⟩
  · exact nullhomotopic_sl2UpperMap f
  · exact nullhomotopic_sl2LowerMap f

end

/-- The invariant $V_{\min}(M) \in \mathbb{N} \cup \{\infty\}$: the minimal natural number `n`
such that every nullhomotopic continuous map `M → SL(2, ℂ)` is a product of at most `n`
continuous unitriangular maps, or `⊤` if no such `n` exists. -/
noncomputable def vMin (M : Type*) [TopologicalSpace M] : ℕ∞ :=
  sInf {ℓ : ℕ∞ | ∃ n : ℕ, ℓ = n ∧ ∀ A : C(M, SL(2, ℂ)), A.Nullhomotopic →
    ∃ l : List C(M, SL(2, ℂ)), l.length ≤ n ∧ (∀ B ∈ l, IsUnitriangularMap B) ∧ l.prod = A}

lemma vMin_def (M : Type*) [TopologicalSpace M] :
    vMin M = sInf {ℓ : ℕ∞ | ∃ n : ℕ, ℓ = n ∧ ∀ A : C(M, SL(2, ℂ)), A.Nullhomotopic →
      ∃ l : List C(M, SL(2, ℂ)), l.length ≤ n ∧ (∀ B ∈ l, IsUnitriangularMap B) ∧ l.prod = A} :=
  rfl

variable {M : Type*} [TopologicalSpace M]

private lemma exists_three_alternating_of_length_le_two {l : List C(M, SL(2, ℂ))}
    (hl : l.length ≤ 2) (hunit : ∀ B ∈ l, IsUnitriangularMap B) :
    (∃ f₁ f₂ f₃ : C(M, ℂ), l.prod = sl2LowerMap f₁ * sl2UpperMap f₂ * sl2LowerMap f₃) ∧
      (∃ g₁ g₂ g₃ : C(M, ℂ), l.prod = sl2UpperMap g₁ * sl2LowerMap g₂ * sl2UpperMap g₃) := by
  match l with
  | [] =>
    exact ⟨⟨0, 0, 0, by simp⟩, ⟨0, 0, 0, by simp⟩⟩
  | [B₁] =>
    rcases hunit B₁ (by simp) with ⟨f, rfl⟩ | ⟨f, rfl⟩
    · exact ⟨⟨0, f, 0, by simp⟩, ⟨f, 0, 0, by simp⟩⟩
    · exact ⟨⟨f, 0, 0, by simp⟩, ⟨0, f, 0, by simp⟩⟩
  | [B₁, B₂] =>
    rcases hunit B₁ (by simp) with ⟨f, rfl⟩ | ⟨f, rfl⟩ <;>
      rcases hunit B₂ (by simp) with ⟨g, rfl⟩ | ⟨g, rfl⟩
    · exact ⟨⟨0, f + g, 0, by simp [sl2UpperMap_add]⟩, ⟨f + g, 0, 0, by simp [sl2UpperMap_add]⟩⟩
    · exact ⟨⟨0, f, g, by simp⟩, ⟨f, g, 0, by simp⟩⟩
    · exact ⟨⟨f, g, 0, by simp⟩, ⟨0, f, g, by simp⟩⟩
    · exact ⟨⟨f + g, 0, 0, by simp [sl2LowerMap_add]⟩, ⟨0, f + g, 0, by simp [sl2LowerMap_add]⟩⟩
  | _ :: _ :: _ :: _ =>
    simp only [List.length_cons] at hl
    omega

/-- A product of at most `3` continuous unitriangular maps is either a 3-factor alternating product
`L(f₁) U(f₂) L(f₃)` or `U(g₁) L(g₂) U(g₃)`. -/
lemma exists_three_alternating_of_length_le_three {l : List C(M, SL(2, ℂ))}
    (hl : l.length ≤ 3) (hunit : ∀ B ∈ l, IsUnitriangularMap B) :
    (∃ f₁ f₂ f₃ : C(M, ℂ), l.prod = sl2LowerMap f₁ * sl2UpperMap f₂ * sl2LowerMap f₃) ∨
      (∃ g₁ g₂ g₃ : C(M, ℂ), l.prod = sl2UpperMap g₁ * sl2LowerMap g₂ * sl2UpperMap g₃) := by
  match l with
  | [] | [_] | [_, _] =>
    exact Or.inl (exists_three_alternating_of_length_le_two (by simp) hunit).1
  | [B₁, B₂, B₃] =>
    rcases hunit B₁ (by simp) with ⟨f₁, rfl⟩ | ⟨f₁, rfl⟩ <;>
      rcases hunit B₂ (by simp) with ⟨f₂, rfl⟩ | ⟨f₂, rfl⟩ <;>
        rcases hunit B₃ (by simp) with ⟨f₃, rfl⟩ | ⟨f₃, rfl⟩
    · refine Or.inr ⟨f₁ + f₂ + f₃, 0, 0, ?_⟩
      simp [sl2UpperMap_add, mul_assoc]
    · refine Or.inr ⟨f₁ + f₂, f₃, 0, ?_⟩
      simp [sl2UpperMap_add, mul_assoc]
    · refine Or.inr ⟨f₁, f₂, f₃, ?_⟩
      simp [mul_assoc]
    · refine Or.inl ⟨0, f₁, f₂ + f₃, ?_⟩
      simp [sl2LowerMap_add]
    · refine Or.inr ⟨0, f₁, f₂ + f₃, ?_⟩
      simp [sl2UpperMap_add]
    · refine Or.inl ⟨f₁, f₂, f₃, ?_⟩
      simp [mul_assoc]
    · refine Or.inl ⟨f₁ + f₂, f₃, 0, ?_⟩
      simp [sl2LowerMap_add, mul_assoc]
    · refine Or.inl ⟨f₁ + f₂ + f₃, 0, 0, ?_⟩
      simp [sl2LowerMap_add, mul_assoc]
  | _ :: _ :: _ :: _ :: _ =>
    simp only [List.length_cons] at hl
    omega

/-- A product of at most `4` continuous unitriangular maps is either a 4-factor alternating product
`L(f₁) U(f₂) L(f₃) U(f₄)` or `U(g₁) L(g₂) U(g₃) L(g₄)`. -/
lemma exists_four_alternating_of_length_le_four {l : List C(M, SL(2, ℂ))}
    (hl : l.length ≤ 4) (hunit : ∀ B ∈ l, IsUnitriangularMap B) :
    (∃ f₁ f₂ f₃ f₄ : C(M, ℂ),
      l.prod = sl2LowerMap f₁ * sl2UpperMap f₂ * sl2LowerMap f₃ * sl2UpperMap f₄) ∨
    (∃ g₁ g₂ g₃ g₄ : C(M, ℂ),
      l.prod = sl2UpperMap g₁ * sl2LowerMap g₂ * sl2UpperMap g₃ * sl2LowerMap g₄) := by
  have of_le_three : ∀ {l' : List C(M, SL(2, ℂ))}, l'.length ≤ 3 →
      (∀ B ∈ l', IsUnitriangularMap B) →
      (∃ f₁ f₂ f₃ f₄ : C(M, ℂ),
        l'.prod = sl2LowerMap f₁ * sl2UpperMap f₂ * sl2LowerMap f₃ * sl2UpperMap f₄) ∨
      (∃ g₁ g₂ g₃ g₄ : C(M, ℂ),
        l'.prod = sl2UpperMap g₁ * sl2LowerMap g₂ * sl2UpperMap g₃ * sl2LowerMap g₄) := by
    intro l' hl' hu'
    rcases exists_three_alternating_of_length_le_three hl' hu' with
      ⟨a, b, c, h⟩ | ⟨a, b, c, h⟩
    · exact Or.inl ⟨a, b, c, 0, by simp [h]⟩
    · exact Or.inr ⟨a, b, c, 0, by simp [h]⟩
  match l with
  | [] | [_] | [_, _] | [_, _, _] =>
    exact of_le_three (by simp) hunit
  | [B₁, B₂, B₃, B₄] =>
    have merge12 (X : C(M, SL(2, ℂ))) (hX : IsUnitriangularMap X)
        (h12 : B₁ * B₂ = X) :
        (∃ f₁ f₂ f₃ f₄ : C(M, ℂ),
          [B₁, B₂, B₃, B₄].prod =
            sl2LowerMap f₁ * sl2UpperMap f₂ * sl2LowerMap f₃ * sl2UpperMap f₄) ∨
        (∃ g₁ g₂ g₃ g₄ : C(M, ℂ),
          [B₁, B₂, B₃, B₄].prod =
            sl2UpperMap g₁ * sl2LowerMap g₂ * sl2UpperMap g₃ * sl2LowerMap g₄) := by
      have hprod : [B₁, B₂, B₃, B₄].prod = [X, B₃, B₄].prod := by
        simp [List.prod_cons, ← mul_assoc, h12]
      rw [hprod]
      refine of_le_three (by simp) ?_
      intro B hB
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with hB | hB | hB
      · exact hB ▸ hX
      · exact hunit B (by simp [hB])
      · exact hunit B (by simp [hB])
    have merge23 (X : C(M, SL(2, ℂ))) (hX : IsUnitriangularMap X)
        (h23 : B₂ * B₃ = X) :
        (∃ f₁ f₂ f₃ f₄ : C(M, ℂ),
          [B₁, B₂, B₃, B₄].prod =
            sl2LowerMap f₁ * sl2UpperMap f₂ * sl2LowerMap f₃ * sl2UpperMap f₄) ∨
        (∃ g₁ g₂ g₃ g₄ : C(M, ℂ),
          [B₁, B₂, B₃, B₄].prod =
            sl2UpperMap g₁ * sl2LowerMap g₂ * sl2UpperMap g₃ * sl2LowerMap g₄) := by
      have hprod : [B₁, B₂, B₃, B₄].prod = [B₁, X, B₄].prod := by
        simp [List.prod_cons, ← mul_assoc, h23]
      rw [hprod]
      refine of_le_three (by simp) ?_
      intro B hB
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with hB | hB | hB
      · exact hunit B (by simp [hB])
      · exact hB ▸ hX
      · exact hunit B (by simp [hB])
    have merge34 (X : C(M, SL(2, ℂ))) (hX : IsUnitriangularMap X)
        (h34 : B₃ * B₄ = X) :
        (∃ f₁ f₂ f₃ f₄ : C(M, ℂ),
          [B₁, B₂, B₃, B₄].prod =
            sl2LowerMap f₁ * sl2UpperMap f₂ * sl2LowerMap f₃ * sl2UpperMap f₄) ∨
        (∃ g₁ g₂ g₃ g₄ : C(M, ℂ),
          [B₁, B₂, B₃, B₄].prod =
            sl2UpperMap g₁ * sl2LowerMap g₂ * sl2UpperMap g₃ * sl2LowerMap g₄) := by
      have hprod : [B₁, B₂, B₃, B₄].prod = [B₁, B₂, X].prod := by
        simp [List.prod_cons, ← h34]
      rw [hprod]
      refine of_le_three (by simp) ?_
      intro B hB
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with hB | hB | hB
      · exact hunit B (by simp [hB])
      · exact hunit B (by simp [hB])
      · exact hB ▸ hX
    rcases hunit B₁ (by simp) with ⟨f₁, rfl⟩ | ⟨f₁, rfl⟩ <;>
      rcases hunit B₂ (by simp) with ⟨f₂, rfl⟩ | ⟨f₂, rfl⟩
    · exact merge12 (sl2UpperMap (f₁ + f₂)) (by simp) (sl2UpperMap_add f₁ f₂).symm
    · rcases hunit B₃ (by simp) with ⟨f₃, rfl⟩ | ⟨f₃, rfl⟩
      · rcases hunit B₄ (by simp) with ⟨f₄, rfl⟩ | ⟨f₄, rfl⟩
        · exact merge34 (sl2UpperMap (f₃ + f₄)) (by simp) (sl2UpperMap_add f₃ f₄).symm
        · exact Or.inr ⟨f₁, f₂, f₃, f₄, by simp [mul_assoc]⟩
      · exact merge23 (sl2LowerMap (f₂ + f₃)) (by simp) (sl2LowerMap_add f₂ f₃).symm
    · rcases hunit B₃ (by simp) with ⟨f₃, rfl⟩ | ⟨f₃, rfl⟩
      · exact merge23 (sl2UpperMap (f₂ + f₃)) (by simp) (sl2UpperMap_add f₂ f₃).symm
      · rcases hunit B₄ (by simp) with ⟨f₄, rfl⟩ | ⟨f₄, rfl⟩
        · exact Or.inl ⟨f₁, f₂, f₃, f₄, by simp [mul_assoc]⟩
        · exact merge34 (sl2LowerMap (f₃ + f₄)) (by simp) (sl2LowerMap_add f₃ f₄).symm
    · exact merge12 (sl2LowerMap (f₁ + f₂)) (by simp) (sl2LowerMap_add f₁ f₂).symm
  | _ :: _ :: _ :: _ :: _ :: _ =>
    simp only [List.length_cons] at hl
    omega

/-- For every nonempty topological space `M`, $V_{\min}(M) \ge 4$. -/
theorem four_le_vMin [Nonempty M] : 4 ≤ vMin M := by
  rw [vMin_def]
  refine le_sInf fun ℓ hℓ ↦ ?_
  rcases hℓ with ⟨n, rfl, hn⟩
  norm_cast
  by_contra! hlt
  have hn3 : n ≤ 3 := by omega
  let Aneg : C(M, SL(2, ℂ)) :=
    sl2MkCont (fun _ ↦ -1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ -1)
      continuous_const continuous_const continuous_const continuous_const
      (fun _ ↦ by norm_num)
  have hnull : Aneg.Nullhomotopic := by
    let ePos : unitInterval → ℂ := fun t ↦ Complex.exp ((1 - (t : ℝ)) * Real.pi * Complex.I)
    let eNeg : unitInterval → ℂ := fun t ↦ Complex.exp (-((1 - (t : ℝ)) * Real.pi * Complex.I))
    have hePos : Continuous ePos := by fun_prop
    have heNeg : Continuous eNeg := by fun_prop
    refine ⟨1, ⟨⟨fun p ↦
      ⟨Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then ePos p.1 else 0) else (if j = 0 then 0 else eNeg p.1), by
        simp only [Matrix.det_fin_two, Matrix.of_apply, mul_zero, sub_zero, ePos, eNeg,
          ↓reduceIte, Fin.isValue, one_ne_zero]
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]⟩, ?_⟩, ?_, ?_⟩⟩
    · refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
      fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply]
      · exact hePos.comp continuous_fst
      · exact continuous_const
      · exact continuous_const
      · exact heNeg.comp continuous_fst
    · intro z
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Aneg, ePos, eNeg, Complex.exp_pi_mul_I]
    · intro z
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ePos, eNeg]
  obtain ⟨l, hl_len, hunit, hprod⟩ := hn Aneg hnull
  obtain ⟨f₁, f₂, f₃, hf⟩ | ⟨g₁, g₂, g₃, hg⟩ :=
    exists_three_alternating_of_length_le_three (hl_len.trans hn3) hunit
  · obtain ⟨z₀⟩ := ‹Nonempty M›
    have h1 := congrArg (fun X ↦ (X z₀ : Matrix (Fin 2) (Fin 2) ℂ) 0 1) (hprod.symm.trans hf)
    have h0 := congrArg (fun X ↦ (X z₀ : Matrix (Fin 2) (Fin 2) ℂ) 0 0) (hprod.symm.trans hf)
    simp only [Aneg, sl2MkCont_apply_zero_one, sl2MkCont_apply_zero_zero,
      ContinuousMap.coe_mul, Pi.mul_apply, coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      sl2LowerMap_apply, sl2UpperMap_apply, sl2Lower_apply_zero_zero, sl2Lower_apply_zero_one,
      sl2Upper_apply_zero_zero, sl2Upper_apply_zero_one,
      sl2Lower_apply_one_zero, sl2Lower_apply_one_one,
      one_mul, mul_zero, zero_mul, add_zero, zero_add, mul_one] at h1 h0
    rw [← h1] at h0
    norm_num at h0
  · obtain ⟨z₀⟩ := ‹Nonempty M›
    have h1 := congrArg (fun X ↦ (X z₀ : Matrix (Fin 2) (Fin 2) ℂ) 1 0) (hprod.symm.trans hg)
    have h0 := congrArg (fun X ↦ (X z₀ : Matrix (Fin 2) (Fin 2) ℂ) 0 0) (hprod.symm.trans hg)
    simp only [Aneg, sl2MkCont_apply_one_zero, sl2MkCont_apply_zero_zero,
      ContinuousMap.coe_mul, Pi.mul_apply, coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      sl2LowerMap_apply, sl2UpperMap_apply, sl2Lower_apply_zero_zero, sl2Lower_apply_zero_one,
      sl2Upper_apply_zero_zero, sl2Upper_apply_zero_one, sl2Upper_apply_one_zero,
      sl2Upper_apply_one_one, sl2Lower_apply_one_zero, sl2Lower_apply_one_one,
      one_mul, mul_zero, add_zero, zero_add, mul_one] at h1 h0
    rw [← h1] at h0
    norm_num at h0

end VMin

section Folklore

/-- Continuous factorization into three alternating unitriangular factors starting with a lower
unitriangular matrix whenever the `(0, 1)` entry is everywhere nonzero. -/
theorem sl2_factor_three_lower_of_b_ne_zero {M : Type*} [TopologicalSpace M]
    (A : C(M, SL(2, ℂ))) (hb : ∀ z, (A z : Matrix (Fin 2) (Fin 2) ℂ) 0 1 ≠ 0) :
    ∃ f₁ f₂ f₃ : C(M, ℂ), A = sl2LowerMap f₁ * sl2UpperMap f₂ * sl2LowerMap f₃ := by
  have ha : Continuous fun z ↦ (A z : Matrix (Fin 2) (Fin 2) ℂ) 0 0 :=
    (_root_.continuous_apply 0).comp (continuous_apply (fun z ↦ A z) A.continuous 0)
  have hbC : Continuous fun z ↦ (A z : Matrix (Fin 2) (Fin 2) ℂ) 0 1 :=
    (_root_.continuous_apply 1).comp (continuous_apply (fun z ↦ A z) A.continuous 0)
  have hc : Continuous fun z ↦ (A z : Matrix (Fin 2) (Fin 2) ℂ) 1 0 :=
    (_root_.continuous_apply 0).comp (continuous_apply (fun z ↦ A z) A.continuous 1)
  have hd : Continuous fun z ↦ (A z : Matrix (Fin 2) (Fin 2) ℂ) 1 1 :=
    (_root_.continuous_apply 1).comp (continuous_apply (fun z ↦ A z) A.continuous 1)
  let f₃ : C(M, ℂ) := ⟨fun z ↦ ((A z : Matrix (Fin 2) (Fin 2) ℂ) 0 0 - 1) /
      (A z : Matrix (Fin 2) (Fin 2) ℂ) 0 1,
    (ha.sub continuous_const).div hbC hb⟩
  let f₂ : C(M, ℂ) := ⟨fun z ↦ (A z : Matrix (Fin 2) (Fin 2) ℂ) 0 1, hbC⟩
  let f₁ : C(M, ℂ) := ⟨fun z ↦ (A z : Matrix (Fin 2) (Fin 2) ℂ) 1 0 -
      f₃ z * (A z : Matrix (Fin 2) (Fin 2) ℂ) 1 1,
    hc.sub (f₃.continuous.mul hd)⟩
  refine ⟨f₁, f₂, f₃, ?_⟩
  ext z : 1
  apply Subtype.ext
  ext i j
  have hdet : (A z : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (A z : Matrix (Fin 2) (Fin 2) ℂ) 1 1 -
      (A z : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (A z : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact (A z).det_coe
  have hbz := hb z
  have h11 : (sl2Lower (f₁ z) * sl2Upper (f₂ z) * sl2Lower (f₃ z) : Matrix (Fin 2) (Fin 2) ℂ) 1 1 =
      (A z : Matrix (Fin 2) (Fin 2) ℂ) 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, f₁, f₂, f₃]
    field_simp
    linear_combination -hdet
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, f₁, f₂, f₃]
    field_simp
    ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, f₁, f₂, f₃]
  · simp only [ContinuousMap.coe_mul, Pi.mul_apply, coe_mul, sl2LowerMap_apply, sl2UpperMap_apply]
    have h10 : (sl2Lower (f₁ z) * sl2Upper (f₂ z) * sl2Lower (f₃ z) :
        Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
        f₁ z + (sl2Lower (f₁ z) * sl2Upper (f₂ z) * sl2Lower (f₃ z) :
          Matrix (Fin 2) (Fin 2) ℂ) 1 1 * f₃ z := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [h10, h11]
    simp [f₁]
    ring
  · exact h11.symm

/-- Continuous factorization into three alternating unitriangular factors starting with an upper
unitriangular matrix whenever the `(1, 0)` entry is everywhere nonzero. -/
theorem sl2_factor_three_upper_of_c_ne_zero {M : Type*} [TopologicalSpace M]
    (A : C(M, SL(2, ℂ))) (hc : ∀ z, (A z : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0) :
    ∃ f₁ f₂ f₃ : C(M, ℂ), A = sl2UpperMap f₁ * sl2LowerMap f₂ * sl2UpperMap f₃ := by
  let AT : C(M, SL(2, ℂ)) :=
    ⟨fun z ↦ (A z)ᵀ,
      Continuous.subtype_mk (continuous_induced_dom.comp A.continuous).matrix_transpose _⟩
  have hAT : ∀ z, (AT z : Matrix (Fin 2) (Fin 2) ℂ) 0 1 ≠ 0 := fun z ↦ hc z
  obtain ⟨g₁, g₂, g₃, hfact⟩ := sl2_factor_three_lower_of_b_ne_zero AT hAT
  refine ⟨g₃, g₂, g₁, ?_⟩
  ext z : 1
  have hz : AT z = sl2Lower (g₁ z) * sl2Upper (g₂ z) * sl2Lower (g₃ z) := by
    simpa using congrArg (fun X : C(M, SL(2, ℂ)) ↦ X z) hfact
  apply Subtype.ext
  ext i j
  have hji := congrArg (fun M : SL(2, ℂ) ↦ (M : Matrix (Fin 2) (Fin 2) ℂ) j i) hz
  change (A z : Matrix (Fin 2) (Fin 2) ℂ) i j =
    (sl2Upper (g₃ z) * sl2Lower (g₂ z) * sl2Upper (g₁ z) : Matrix (Fin 2) (Fin 2) ℂ) i j
  have hATji : (AT z : Matrix (Fin 2) (Fin 2) ℂ) j i = (A z : Matrix (Fin 2) (Fin 2) ℂ) i j := rfl
  rw [hATji] at hji
  rw [hji]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Continuous factorization into four alternating unitriangular factors whenever the `(0, 0)`
entry is everywhere nonzero. -/
theorem sl2_factor_four_of_a_ne_zero {M : Type*} [TopologicalSpace M]
    (A : C(M, SL(2, ℂ))) (ha : ∀ z, (A z : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ≠ 0) :
    ∃ f₁ f₂ f₃ f₄ : C(M, ℂ),
      A = sl2LowerMap f₁ * sl2UpperMap f₂ * sl2LowerMap f₃ * sl2UpperMap f₄ := by
  have haC : Continuous fun z ↦ (A z : Matrix (Fin 2) (Fin 2) ℂ) 0 0 :=
    (_root_.continuous_apply 0).comp (continuous_apply (fun z ↦ A z) A.continuous 0)
  have hbC : Continuous fun z ↦ (A z : Matrix (Fin 2) (Fin 2) ℂ) 0 1 :=
    (_root_.continuous_apply 1).comp (continuous_apply (fun z ↦ A z) A.continuous 0)
  let f₄ : C(M, ℂ) := ⟨fun z ↦ ((A z : Matrix (Fin 2) (Fin 2) ℂ) 0 1 - 1) /
      (A z : Matrix (Fin 2) (Fin 2) ℂ) 0 0,
    (hbC.sub continuous_const).div haC ha⟩
  let B : C(M, SL(2, ℂ)) := A * sl2UpperMap (-f₄)
  have hB : ∀ z, (B z : Matrix (Fin 2) (Fin 2) ℂ) 0 1 ≠ 0 := by
    intro z
    have haz := ha z
    simp only [B, ContinuousMap.coe_mul, Pi.mul_apply, coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, sl2UpperMap_apply, ContinuousMap.coe_neg, Pi.neg_apply,
      sl2Upper_apply_zero_one, sl2Upper_apply_one_one, mul_one, f₄, ContinuousMap.coe_mk]
    have hval : (A z : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
        -(((A z : Matrix (Fin 2) (Fin 2) ℂ) 0 1 - 1) / (A z : Matrix (Fin 2) (Fin 2) ℂ) 0 0) +
        (A z : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 1 := by
      field_simp
      ring
    rw [hval]
    exact one_ne_zero
  obtain ⟨f₁, f₂, f₃, hfact⟩ := sl2_factor_three_lower_of_b_ne_zero B hB
  refine ⟨f₁, f₂, f₃, f₄, ?_⟩
  have hmul := congrArg (· * sl2UpperMap f₄) hfact
  simpa [B, mul_assoc, ← sl2UpperMap_add] using hmul

/-- The operator norm of a complex `2 × 2` matrix viewed as a continuous linear endomorphism of
`EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def mat2OpNorm (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ‖A.toEuclideanLin.toContinuousLinearMap‖

lemma mat2OpNorm_def (A : Matrix (Fin 2) (Fin 2) ℂ) :
    mat2OpNorm A = ‖A.toEuclideanLin.toContinuousLinearMap‖ := rfl

/-- The `(0, 0)` entry of a `2 × 2` complex matrix is bounded in norm by its operator norm. -/
theorem norm_apply_zero_zero_le_mat2OpNorm (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖A 0 0‖ ≤ mat2OpNorm A := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℂ 0
  have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.norm_eq_one 0
  have hcoord : (A.toEuclideanLin.toContinuousLinearMap e₀) 0 = A 0 0 := by
    simp [e₀, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply]
  calc ‖A 0 0‖
      = ‖(A.toEuclideanLin.toContinuousLinearMap e₀) 0‖ := by rw [hcoord]
    _ ≤ ‖A.toEuclideanLin.toContinuousLinearMap e₀‖ := PiLp.norm_apply_le _ 0
    _ ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖e₀‖ :=
      (A.toEuclideanLin.toContinuousLinearMap).le_opNorm e₀
    _ = mat2OpNorm A := by rw [he₀, mul_one, mat2OpNorm_def]

/-- The operator norm `mat2OpNorm` is continuous on `Matrix (Fin 2) (Fin 2) ℂ`. -/
@[continuity, fun_prop]
theorem continuous_mat2OpNorm : Continuous mat2OpNorm := by
  let L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ]
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toEuclideanLin.toLinearMap
  have hL : Continuous L := L.continuous_of_finiteDimensional
  exact hL.norm

/-- Any continuous `A : M → SL(2, ℂ)` with `‖A(z) - I‖ < 1` everywhere factors into four
alternating continuous unitriangular maps. -/
theorem sl2_factor_four_of_opNorm_sub_one_lt_one {M : Type*} [TopologicalSpace M]
    (A : C(M, SL(2, ℂ)))
    (hA : ∀ z, mat2OpNorm ((A z : Matrix (Fin 2) (Fin 2) ℂ) - 1) < 1) :
    ∃ f₁ f₂ f₃ f₄ : C(M, ℂ),
      A = sl2LowerMap f₁ * sl2UpperMap f₂ * sl2LowerMap f₃ * sl2UpperMap f₄ := by
  refine sl2_factor_four_of_a_ne_zero A fun z hz ↦ ?_
  have hle := norm_apply_zero_zero_le_mat2OpNorm ((A z : Matrix (Fin 2) (Fin 2) ℂ) - 1)
  have hlt := hle.trans_lt (hA z)
  simp [hz] at hlt

private theorem sl2_factor_finite_of_homotopy {M : Type*} [TopologicalSpace M]
    [CompactSpace M] (H : C(unitInterval × M, SL(2, ℂ)))
    (hconst : ∃ y : SL(2, ℂ), ∀ z : M, H (1, z) = y) :
    ∃ l : List C(M, SL(2, ℂ)), (∀ B ∈ l, IsUnitriangularMap B) ∧
      l.prod = ⟨fun z ↦ H (0, z), H.continuous.comp (continuous_const.prodMk continuous_id)⟩ := by
  let slice (t : unitInterval) : C(M, SL(2, ℂ)) :=
    ⟨fun z ↦ H (t, z), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let Δ : Set unitInterval :=
    {t : unitInterval |
      ∃ l : List C(M, SL(2, ℂ)), (∀ B ∈ l, IsUnitriangularMap B) ∧ l.prod = slice t}
  have h1 : (1 : unitInterval) ∈ Δ := by
    obtain ⟨y, hy⟩ := hconst
    have hslice1 : slice 1 = ContinuousMap.const M y := by
      ext z : 1
      exact hy z
    have hdet : (y : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (y : Matrix (Fin 2) (Fin 2) ℂ) 1 1 -
        (y : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (y : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 1 := by
      rw [← Matrix.det_fin_two]
      exact y.det_coe
    by_cases ha0 : (y : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ≠ 0
    · obtain ⟨f₁, f₂, f₃, f₄, hf⟩ :=
        sl2_factor_four_of_a_ne_zero (ContinuousMap.const M y) (fun _ ↦ ha0)
      refine ⟨[sl2LowerMap f₁, sl2UpperMap f₂, sl2LowerMap f₃, sl2UpperMap f₄], ?_, ?_⟩
      · intro B hB
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl | rfl | rfl <;> simp
      · rw [List.prod_cons, List.prod_cons, List.prod_cons, List.prod_cons,
          List.prod_nil, mul_one, ← mul_assoc, ← mul_assoc, ← hf, hslice1]
    · have hb0 : (y : Matrix (Fin 2) (Fin 2) ℂ) 0 1 ≠ 0 := by
        intro hb
        rw [not_ne_iff.mp ha0, hb] at hdet
        norm_num at hdet
      obtain ⟨f₁, f₂, f₃, hf⟩ :=
        sl2_factor_three_lower_of_b_ne_zero (ContinuousMap.const M y) (fun _ ↦ hb0)
      refine ⟨[sl2LowerMap f₁, sl2UpperMap f₂, sl2LowerMap f₃], ?_, ?_⟩
      · intro B hB
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl | rfl <;> simp
      · rw [List.prod_cons, List.prod_cons, List.prod_cons, List.prod_nil,
          mul_one, ← mul_assoc, ← hf, hslice1]
  have hlocal : ∀ t₀ : unitInterval, ∃ U ∈ 𝓝 t₀, ∀ t ∈ U,
      ∃ l : List C(M, SL(2, ℂ)),
        (∀ B ∈ l, IsUnitriangularMap B) ∧ l.prod = (slice t₀)⁻¹ * slice t := by
    intro t₀
    let F : unitInterval × M → ℝ := fun p ↦
      mat2OpNorm ((((slice t₀ p.2)⁻¹ * H p : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1)
    have hF_cont : Continuous F := by
      refine continuous_mat2OpNorm.comp (Continuous.sub ?_ continuous_const)
      refine continuous_subtype_val.comp ?_
      exact (((slice t₀).continuous.comp continuous_snd).inv).mul H.continuous
    let V : Set (unitInterval × M) := {p | F p < 1}
    have hV_open : IsOpen V := isOpen_lt hF_cont continuous_const
    have ht₀V : ({t₀} : Set unitInterval) ×ˢ (Set.univ : Set M) ⊆ V := by
      rintro ⟨t, z⟩ ⟨ht, -⟩
      rw [Set.mem_singleton_iff] at ht
      subst ht
      have hid : ((slice t z)⁻¹ * H (t, z) : SL(2, ℂ)) = 1 := by
        change (H (t, z))⁻¹ * H (t, z) = 1
        exact inv_mul_cancel _
      simp only [V, F, Set.mem_ofPred_eq, hid, coe_one, sub_self, mat2OpNorm_def,
        map_zero, norm_zero, zero_lt_one]
    obtain ⟨U, V', hU_open, _, ht₀U, hsub', hprod⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ hV_open ht₀V
    refine ⟨U, hU_open.mem_nhds (ht₀U rfl), fun t htU ↦ ?_⟩
    have hlt : ∀ z : M, mat2OpNorm (((((slice t₀)⁻¹ * slice t) z : SL(2, ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ) - 1) < 1 := by
      intro z
      have hp : F (t, z) < 1 := hprod ⟨htU, hsub' (Set.mem_univ z)⟩
      simpa [F, slice] using hp
    obtain ⟨f₁, f₂, f₃, f₄, hf⟩ :=
      sl2_factor_four_of_opNorm_sub_one_lt_one ((slice t₀)⁻¹ * slice t) hlt
    refine ⟨[sl2LowerMap f₁, sl2UpperMap f₂, sl2LowerMap f₃, sl2UpperMap f₄], ?_, ?_⟩
    · intro B hB
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl | rfl | rfl <;> simp
    · rw [List.prod_cons, List.prod_cons, List.prod_cons, List.prod_cons, List.prod_nil,
        mul_one, ← mul_assoc, ← mul_assoc, ← hf]
  have hΔ_open : IsOpen Δ := by
    rw [isOpen_iff_mem_nhds]
    intro t₀ ht₀
    obtain ⟨U, hU, hfac⟩ := hlocal t₀
    refine Filter.mem_of_superset hU fun t htU ↦ ?_
    obtain ⟨l₀, hl₀_unit, hl₀_prod⟩ := ht₀
    obtain ⟨l', hl'_unit, hl'_prod⟩ := hfac t htU
    refine ⟨l₀ ++ l', ?_, ?_⟩
    · intro B hB
      rcases List.mem_append.mp hB with hB | hB
      · exact hl₀_unit B hB
      · exact hl'_unit B hB
    · rw [List.prod_append, hl₀_prod, hl'_prod, mul_inv_cancel_left]
  have hΔ_closed : IsClosed Δ := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro t₀ ht₀
    obtain ⟨U, hU, hfac⟩ := hlocal t₀
    refine Filter.mem_of_superset hU fun t htU htΔ ↦ ht₀ ?_
    obtain ⟨l, hl_unit, hl_prod⟩ := htΔ
    obtain ⟨l', hl'_unit, hl'_prod⟩ := hfac t htU
    refine ⟨l ++ (l'.reverse.map (·⁻¹)), ?_, ?_⟩
    · intro B hB
      rcases List.mem_append.mp hB with hB | hB
      · exact hl_unit B hB
      · rw [List.mem_map] at hB
        obtain ⟨C, hC, rfl⟩ := hB
        exact isUnitriangularMap_inv (hl'_unit C (List.mem_reverse.mp hC))
    have hrev : (l'.reverse.map (·⁻¹)).prod = l'.prod⁻¹ := by
      clear hl'_unit hl'_prod
      induction l' with
      | nil => simp
      | cons C cs ih =>
        simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
          List.prod_append, List.prod_cons, List.prod_nil, mul_one, ih]
        exact (_root_.mul_inv_rev C cs.prod).symm
    rw [List.prod_append, hrev, hl_prod, hl'_prod,
      _root_.mul_inv_rev, inv_inv, mul_inv_cancel_left]
  have hΔ_univ : Δ = Set.univ :=
    isClopen_iff.mp ⟨hΔ_closed, hΔ_open⟩ |>.resolve_left (Set.Nonempty.ne_empty ⟨1, h1⟩)
  have h0 : (0 : unitInterval) ∈ Δ := hΔ_univ ▸ Set.mem_univ 0
  exact h0

/-- Every continuous map from a compact contractible metric space into `SL(2, ℂ)` is a finite
product of continuous unitriangular maps. -/
theorem sl2_factor_finite_of_compact_contractible {M : Type*}
    [MetricSpace M] [CompactSpace M] [ContractibleSpace M] (A : C(M, SL(2, ℂ))) :
    ∃ l : List C(M, SL(2, ℂ)), (∀ B ∈ l, IsUnitriangularMap B) ∧ l.prod = A := by
  obtain ⟨x₀, ⟨Hid⟩⟩ := id_nullhomotopic M
  let H : C(unitInterval × M, SL(2, ℂ)) :=
    A.comp ⟨fun p ↦ Hid p, Hid.continuous⟩
  obtain ⟨l, hl_unit, hl_prod⟩ :=
    sl2_factor_finite_of_homotopy H ⟨A x₀, fun z ↦ by simp [H, Hid.apply_one]⟩
  refine ⟨l, hl_unit, ?_⟩
  rw [hl_prod]
  ext z : 1
  simp [H, Hid.apply_zero]

end Folklore

section LowerBoundFive

/-- The counterexample matrix-valued map on `ℂ` from Equation `\eqref{26.10.2611}` with
`(0, 0)` entry $i|z| - i$, `(0, 1)` entry $z$, `(1, 0)` entry $-\overline{z}/((|z|-1)^2 + |z|^2)$,
and `(1, 1)` entry $(i - i|z|)/((|z|-1)^2 + |z|^2)$. -/
noncomputable def counterexampleMatrix : C(ℂ, SL(2, ℂ)) :=
  have hden : ∀ z : ℂ, (((‖z‖ - 1) ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    intro z
    have hpos : 0 < (‖z‖ - 1) ^ 2 + ‖z‖ ^ 2 := by
      have h : 0 < (2 * ‖z‖ - 1) ^ 2 + 1 := by positivity
      linarith
    exact_mod_cast hpos.ne'
  sl2MkCont
    (fun z ↦ Complex.I * (‖z‖ : ℂ) - Complex.I)
    (fun z ↦ z)
    (fun z ↦ -(starRingEnd ℂ z) / (((‖z‖ - 1) ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ))
    (fun z ↦ (Complex.I - Complex.I * (‖z‖ : ℂ)) / (((‖z‖ - 1) ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ))
    (by fun_prop)
    continuous_id
    ((Complex.continuous_conj.neg).div (by fun_prop) hden)
    ((continuous_const.sub
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_norm))).div
      (by fun_prop) hden)
    (fun z ↦ by
      have hd : (((‖z‖ - 1) ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := hden z
      have hnorm : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      field_simp
      push_cast
      rw [← Complex.ofReal_pow, ← hnorm]
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination (-(‖z‖ - 1 : ℂ) ^ 2) * hI)

@[simp, grind =]
lemma counterexampleMatrix_apply_zero_zero (z : ℂ) :
    (counterexampleMatrix z : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = Complex.I * (‖z‖ : ℂ) - Complex.I :=
  rfl

@[simp, grind =]
lemma counterexampleMatrix_apply_zero_one (z : ℂ) :
    (counterexampleMatrix z : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = z := rfl

@[simp, grind =]
lemma counterexampleMatrix_apply_one_zero (z : ℂ) :
    (counterexampleMatrix z : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
      -(starRingEnd ℂ z) / (((‖z‖ - 1) ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) := rfl

@[simp, grind =]
lemma counterexampleMatrix_apply_one_one (z : ℂ) :
    (counterexampleMatrix z : Matrix (Fin 2) (Fin 2) ℂ) 1 1 =
      (Complex.I - Complex.I * (‖z‖ : ℂ)) / (((‖z‖ - 1) ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) := rfl

private lemma exists_zero_of_eq_on_sphere (g : C(Metric.closedBall (0 : ℂ) 1, ℂ))
    (hg : ∀ z : Metric.sphere (0 : ℂ) 1,
      g ⟨z.1, Metric.sphere_subset_closedBall z.2⟩ = z.1) :
    ∃ z : Metric.closedBall (0 : ℂ) 1, g z = 0 := by
  by_contra! hne
  let r0 : C(Metric.closedBall (0 : ℂ) 1, ℂ) :=
    ⟨fun z ↦ g z / (‖g z‖ : ℂ),
      g.continuous.div (Complex.continuous_ofReal.comp g.continuous.norm)
        fun z ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne z))⟩
  have hr0 : ∀ z, r0 z ∈ Metric.sphere (0 : ℂ) 1 := fun z ↦ by
    rw [Metric.mem_sphere, dist_zero_right]
    simp only [r0, ContinuousMap.coe_mk, norm_div, Complex.norm_real, norm_norm]
    exact div_self (norm_ne_zero_iff.mpr (hne z))
  let r : C(Metric.closedBall (0 : ℂ) 1, Metric.sphere (0 : ℂ) 1) :=
    ⟨fun z ↦ ⟨r0 z, hr0 z⟩, r0.continuous.subtype_mk hr0⟩
  let eL : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let eD : TopCat.disk.{0} 2 ≃ₜ Metric.closedBall (0 : ℂ) 1 :=
    Homeomorph.ulift.trans
      (eL.toHomeomorph.subtype fun x ↦ by
        simp only [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.coe_toHomeomorph,
          eL.norm_map])
  let eS : TopCat.diskBoundary.{0} 2 ≃ₜ Metric.sphere (0 : ℂ) 1 :=
    Homeomorph.ulift.trans
      (eL.toHomeomorph.subtype fun x ↦ by
        simp only [Metric.mem_sphere, dist_zero_right, LinearIsometryEquiv.coe_toHomeomorph,
          eL.norm_map])
  let rTop : C(TopCat.disk.{0} 2, TopCat.diskBoundary.{0} 2) :=
    (eS.symm : C(Metric.sphere (0 : ℂ) 1, TopCat.diskBoundary.{0} 2)).comp
      (r.comp (eD : C(TopCat.disk.{0} 2, Metric.closedBall (0 : ℂ) 1)))
  refine (TauCeti.noRetraction_diskBoundary.{0} 2).false
    ⟨TopCat.diskBoundaryInclusion.{0} 2, TopCat.ofHom rTop, ?_⟩
  ext s
  change eS.symm (r (eD (TopCat.diskBoundaryInclusion.{0} 2 s))) = s
  rw [eS.symm_apply_eq]
  apply Subtype.ext
  have hs : (eD (TopCat.diskBoundaryInclusion.{0} 2 s) : ℂ) = (eS s : ℂ) := rfl
  have hsub : eD (TopCat.diskBoundaryInclusion.{0} 2 s) =
      ⟨(eS s : ℂ), Metric.sphere_subset_closedBall (eS s).2⟩ := Subtype.ext hs
  change (r (eD (TopCat.diskBoundaryInclusion.{0} 2 s)) : ℂ) = (eS s : ℂ)
  rw [hsub]
  have hnorm : ‖(eS s : ℂ)‖ = 1 := by simp
  simp [r, r0, hg (eS s), hnorm]

/-- The restriction of `counterexampleMatrix` to the closed unit disk cannot be written as a
4-factor alternating product of continuous unitriangular maps. -/
theorem no_four_unitriangular_counterexampleMatrix :
    (¬ ∃ f₁ f₂ f₃ f₄ : C(Metric.closedBall (0 : ℂ) 1, ℂ),
      counterexampleMatrix.comp ⟨Subtype.val, continuous_subtype_val⟩ =
        sl2LowerMap f₁ * sl2UpperMap f₂ * sl2LowerMap f₃ * sl2UpperMap f₄) ∧
    (¬ ∃ g₁ g₂ g₃ g₄ : C(Metric.closedBall (0 : ℂ) 1, ℂ),
      counterexampleMatrix.comp ⟨Subtype.val, continuous_subtype_val⟩ =
        sl2UpperMap g₁ * sl2LowerMap g₂ * sl2UpperMap g₃ * sl2LowerMap g₄) := by
  let A_D : C(Metric.closedBall (0 : ℂ) 1, SL(2, ℂ)) :=
    counterexampleMatrix.comp ⟨Subtype.val, continuous_subtype_val⟩
  change (¬ ∃ f₁ f₂ f₃ f₄ : C(Metric.closedBall (0 : ℂ) 1, ℂ),
      A_D = sl2LowerMap f₁ * sl2UpperMap f₂ * sl2LowerMap f₃ * sl2UpperMap f₄) ∧
    (¬ ∃ g₁ g₂ g₃ g₄ : C(Metric.closedBall (0 : ℂ) 1, ℂ),
      A_D = sl2UpperMap g₁ * sl2LowerMap g₂ * sl2UpperMap g₃ * sl2LowerMap g₄)
  constructor
  · rintro ⟨f₁, f₂, f₃, f₄, hfact⟩
    have hmul : A_D * sl2UpperMap (-f₄) * sl2LowerMap (-f₃) =
        sl2LowerMap f₁ * sl2UpperMap f₂ := by
      calc A_D * sl2UpperMap (-f₄) * sl2LowerMap (-f₃)
          = (sl2LowerMap f₁ * sl2UpperMap f₂ * sl2LowerMap f₃ * sl2UpperMap f₄) *
              sl2UpperMap (-f₄) * sl2LowerMap (-f₃) := by rw [hfact]
        _ = sl2LowerMap f₁ * sl2UpperMap f₂ := by
            simp [mul_assoc, ← sl2UpperMap_add, ← sl2LowerMap_add]
    let g : C(Metric.closedBall (0 : ℂ) 1, ℂ) :=
      ⟨fun z ↦ -(Complex.I * (‖z.1‖ : ℂ) - Complex.I) * f₄ z + z.1, by fun_prop⟩
    have hg_sphere : ∀ z : Metric.sphere (0 : ℂ) 1,
        g ⟨z.1, Metric.sphere_subset_closedBall z.2⟩ = z.1 := by
      intro z
      have hz : ‖z.1‖ = 1 := by simp
      simp [g, hz]
    obtain ⟨z₀, hz₀⟩ := exists_zero_of_eq_on_sphere g hg_sphere
    have h00 := congrArg (fun M ↦ (M z₀ : Matrix (Fin 2) (Fin 2) ℂ) 0 0) hmul
    simp only [A_D, ContinuousMap.coe_mul, Pi.mul_apply, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      sl2UpperMap_apply, sl2LowerMap_apply, ContinuousMap.coe_neg, Pi.neg_apply,
      counterexampleMatrix_apply_zero_zero, counterexampleMatrix_apply_zero_one,
      sl2Upper_apply_zero_zero, sl2Upper_apply_zero_one, sl2Upper_apply_one_zero,
      sl2Upper_apply_one_one, sl2Lower_apply_zero_zero, sl2Lower_apply_zero_one,
      sl2Lower_apply_one_zero, mul_one, mul_zero, add_zero] at h00
    have hz₀' : -(Complex.I * (‖z₀.1‖ : ℂ) - Complex.I) * f₄ z₀ + z₀.1 = 0 := hz₀
    have hre : (Complex.I * (‖z₀.1‖ : ℂ) - Complex.I) = 1 := by
      linear_combination h00 + f₃ z₀ * hz₀'
    have hre0 := congrArg Complex.re hre
    simp at hre0
  · rintro ⟨g₁, g₂, g₃, g₄, hfact⟩
    have hmul : A_D * sl2LowerMap (-g₄) * sl2UpperMap (-g₃) =
        sl2UpperMap g₁ * sl2LowerMap g₂ := by
      calc A_D * sl2LowerMap (-g₄) * sl2UpperMap (-g₃)
          = (sl2UpperMap g₁ * sl2LowerMap g₂ * sl2UpperMap g₃ * sl2LowerMap g₄) *
              sl2LowerMap (-g₄) * sl2UpperMap (-g₃) := by rw [hfact]
        _ = sl2UpperMap g₁ * sl2LowerMap g₂ := by
            simp [mul_assoc, ← sl2LowerMap_add, ← sl2UpperMap_add]
    let dFun : Metric.closedBall (0 : ℂ) 1 → ℂ :=
      fun z ↦ (Complex.I - Complex.I * (‖z.1‖ : ℂ)) / (((‖z.1‖ - 1) ^ 2 + ‖z.1‖ ^ 2 : ℝ) : ℂ)
    let cFun : Metric.closedBall (0 : ℂ) 1 → ℂ :=
      fun z ↦ -(starRingEnd ℂ z.1) / (((‖z.1‖ - 1) ^ 2 + ‖z.1‖ ^ 2 : ℝ) : ℂ)
    have hden : ∀ z : Metric.closedBall (0 : ℂ) 1,
        (((‖z.1‖ - 1) ^ 2 + ‖z.1‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      intro z
      have hpos : 0 < (‖z.1‖ - 1) ^ 2 + ‖z.1‖ ^ 2 := by
        have h : 0 < (2 * ‖z.1‖ - 1) ^ 2 + 1 := by positivity
        linarith
      exact_mod_cast hpos.ne'
    let g : C(Metric.closedBall (0 : ℂ) 1, ℂ) :=
      ⟨fun z ↦ starRingEnd ℂ (dFun z * g₄ z - cFun z), by
        refine Complex.continuous_conj.comp (Continuous.sub (Continuous.mul ?_ g₄.continuous) ?_)
        · exact (continuous_const.sub (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtype_val)))).div
            (by fun_prop) hden
        · exact (Complex.continuous_conj.comp continuous_subtype_val).neg.div
            (by fun_prop) hden⟩
    have hg_sphere : ∀ z : Metric.sphere (0 : ℂ) 1,
        g ⟨z.1, Metric.sphere_subset_closedBall z.2⟩ = z.1 := by
      intro z
      have hz : ‖z.1‖ = 1 := by simp
      simp [g, dFun, cFun, hz]
    obtain ⟨z₀, hz₀⟩ := exists_zero_of_eq_on_sphere g hg_sphere
    have hz₀' : dFun z₀ * g₄ z₀ - cFun z₀ = 0 := by
      have := congrArg (starRingEnd ℂ) hz₀
      simpa [g] using this
    have h11 := congrArg (fun M ↦ (M z₀ : Matrix (Fin 2) (Fin 2) ℂ) 1 1) hmul
    simp only [A_D, ContinuousMap.coe_mul, Pi.mul_apply, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      sl2UpperMap_apply, sl2LowerMap_apply, ContinuousMap.coe_neg, Pi.neg_apply,
      counterexampleMatrix_apply_one_zero, counterexampleMatrix_apply_one_one,
      sl2Upper_apply_zero_one, sl2Upper_apply_one_zero,
      sl2Upper_apply_one_one, sl2Lower_apply_zero_zero, sl2Lower_apply_zero_one,
      sl2Lower_apply_one_zero, sl2Lower_apply_one_one,
      mul_one, mul_zero, zero_add] at h11
    have hd1 : dFun z₀ = 1 := by
      dsimp only [dFun, cFun] at hz₀' ⊢
      linear_combination h11 - g₃ z₀ * hz₀'
    have hre0 := congrArg Complex.re hd1
    have hre_zero : (dFun z₀).re = 0 := by
      simp only [dFun]
      rw [Complex.div_ofReal_re]
      simp
    rw [hre_zero] at hre0
    norm_num at hre0

/-- For every normal topological space `M` containing a closed subset homeomorphic to the closed
unit disk $\overline{\mathbb{D}}(1)$, $V_{\min}(M) \ge 5$. -/
theorem five_le_vMin_of_isClosed_homeomorph {M : Type*} [TopologicalSpace M] [NormalSpace M]
    {K : Set M} (hK : IsClosed K) (γ : Metric.closedBall (0 : ℂ) 1 ≃ₜ K) : 5 ≤ vMin M := by
  let A_D : C(Metric.closedBall (0 : ℂ) 1, SL(2, ℂ)) :=
    counterexampleMatrix.comp ⟨Subtype.val, continuous_subtype_val⟩
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    Metric.contractibleSpace_closedBall (x := (0 : ℂ)) (r := 1) (by norm_num)
  obtain ⟨lD, hlD_unit, hlD_prod⟩ := sl2_factor_finite_of_compact_contractible A_D
  have extend_unit : ∀ B : C(Metric.closedBall (0 : ℂ) 1, SL(2, ℂ)), IsUnitriangularMap B →
      ∃ Btilde : C(M, SL(2, ℂ)), IsUnitriangularMap Btilde ∧
        (Btilde.comp ⟨Subtype.val ∘ γ, continuous_subtype_val.comp γ.continuous⟩) = B := by
    intro B hB
    rcases hB with ⟨f, rfl⟩ | ⟨f, rfl⟩
    · obtain ⟨ftilde, hftilde⟩ :=
        (f.comp (γ.symm : C(K, Metric.closedBall (0 : ℂ) 1))).exists_restrict_eq hK
      refine ⟨sl2UpperMap ftilde, by simp, ?_⟩
      ext z : 1
      have hz := congrArg (fun h : C(K, ℂ) ↦ h (γ z)) hftilde
      simpa using congrArg sl2Upper hz
    · obtain ⟨ftilde, hftilde⟩ :=
        (f.comp (γ.symm : C(K, Metric.closedBall (0 : ℂ) 1))).exists_restrict_eq hK
      refine ⟨sl2LowerMap ftilde, by simp, ?_⟩
      ext z : 1
      have hz := congrArg (fun h : C(K, ℂ) ↦ h (γ z)) hftilde
      simpa using congrArg sl2Lower hz
  have extend_list : ∀ l : List C(Metric.closedBall (0 : ℂ) 1, SL(2, ℂ)),
      (∀ B ∈ l, IsUnitriangularMap B) →
      ∃ ltilde : List C(M, SL(2, ℂ)), (∀ B ∈ ltilde, IsUnitriangularMap B) ∧
        (ltilde.prod.comp ⟨Subtype.val ∘ γ, continuous_subtype_val.comp γ.continuous⟩) =
          l.prod := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨[], by simp, by ext z : 1; simp⟩
    | cons B bs ih =>
      intro hB
      obtain ⟨Btilde, hBtilde_unit, hBtilde_eq⟩ := extend_unit B (hB B (by simp))
      obtain ⟨ltilde, hltilde_unit, hltilde_eq⟩ := ih (fun C hC ↦ hB C (by simp [hC]))
      refine ⟨Btilde :: ltilde, ?_, ?_⟩
      · intro C hC
        simp only [List.mem_cons] at hC
        rcases hC with rfl | hC
        · exact hBtilde_unit
        · exact hltilde_unit C hC
      · ext z : 1
        have h1 := congrArg (fun X : C(Metric.closedBall (0 : ℂ) 1, SL(2, ℂ)) ↦ X z) hBtilde_eq
        have h2 := congrArg (fun X : C(Metric.closedBall (0 : ℂ) 1, SL(2, ℂ)) ↦ X z) hltilde_eq
        simp only [List.prod_cons, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
          ContinuousMap.coe_mul, Pi.mul_apply] at h1 h2 ⊢
        rw [h1, h2]
  obtain ⟨ltilde, hltilde_unit, hltilde_prod⟩ := extend_list lD hlD_unit
  let Atilde : C(M, SL(2, ℂ)) := ltilde.prod
  have hAtilde_null : Atilde.Nullhomotopic := by
    dsimp only [Atilde]
    clear hltilde_prod
    induction ltilde with
    | nil => exact ContinuousMap.nullhomotopic_of_constant 1
    | cons B bs ih =>
      rw [List.prod_cons]
      exact nullhomotopic_mul_sl2
        (nullhomotopic_of_isUnitriangularMap (hltilde_unit B (by simp)))
        (ih (fun C hC ↦ hltilde_unit C (by simp [hC])))
  rw [vMin_def]
  refine le_sInf fun ℓ hℓ ↦ ?_
  rcases hℓ with ⟨n, rfl, hn⟩
  norm_cast
  by_contra! hlt
  have hn4 : n ≤ 4 := by omega
  obtain ⟨l, hl_len, hl_unit, hl_prod⟩ := hn Atilde hAtilde_null
  have hno := no_four_unitriangular_counterexampleMatrix
  let γMap : C(Metric.closedBall (0 : ℂ) 1, M) :=
    ⟨Subtype.val ∘ γ, continuous_subtype_val.comp γ.continuous⟩
  have hAD_eq : A_D = l.prod.comp γMap := by
    rw [← hlD_prod, ← hltilde_prod]
    change Atilde.comp γMap = l.prod.comp γMap
    rw [hl_prod]
  rcases exists_four_alternating_of_length_le_four (hl_len.trans hn4) hl_unit with
    ⟨f₁, f₂, f₃, f₄, hf⟩ | ⟨g₁, g₂, g₃, g₄, hg⟩
  · apply hno.1
    refine ⟨f₁.comp γMap, f₂.comp γMap, f₃.comp γMap, f₄.comp γMap, ?_⟩
    change A_D = _
    rw [hAD_eq, hf]
    ext z : 1
    simp
  · apply hno.2
    refine ⟨g₁.comp γMap, g₂.comp γMap, g₃.comp γMap, g₄.comp γMap, ?_⟩
    change A_D = _
    rw [hAD_eq, hg]
    ext z : 1
    simp

end LowerBoundFive

end Matrix.SpecialLinearGroup
