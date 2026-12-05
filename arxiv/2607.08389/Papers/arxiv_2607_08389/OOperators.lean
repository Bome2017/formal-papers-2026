module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengyang Lu, Yanyong Hong, "On $q$-pre-Lie
   algebras", arXiv:2607.08389v3, https://arxiv.org/abs/2607.08389. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_08389/README.md.
-/

public import Papers.arxiv_2607_08389.Defs

import Papers.arxiv_2607_08389.Constructions

/-!
# $q$-Pre-Lie Algebras and $q$-$\mathcal{O}$-Operators on Lie Algebras (Section 2.2)

This module formalizes Section 2.2 of Chengyang Lu and Yanyong Hong, "On $q$-pre-Lie algebras"
(`arXiv:2607.08389v3`): $q$-$\mathcal{O}$-operators, strong $q$-$\mathcal{O}$-operators, the
induced bilinear multiplication `oOperatorMul`, Proposition `\ref{pro-constr-Lie}`, Lemma
`\ref{lem-strong}`, and Proposition `\ref{pro:comp-q-pre}` characterizing compatible
$q$-pre-Lie algebra structures on a Lie algebra in terms of invertible
$q$-$\mathcal{O}$-operators.

## Main declarations

* `IsQOOperator`, `IsStrongQOOperator`: $q$-$\mathcal{O}$-operators (`q ≠ 0`) and strong
  $q$-$\mathcal{O}$-operators on a Lie algebra `(g, [·, ·])` associated to a representation `V`.
* `isQOOperator_one_iff`, `isQOOperator_neg_one_iff`, `isStrongQOOperator_one_iff`:
  specializations to usual $\mathcal{O}$-operators (`q = 1`, automatically strong) and
  anti-$\mathcal{O}$-operators (`q = -1`).
* `oOperatorMul`, `oOperatorMul_eq_one_of_isQOOperator`,
  `isQPreLie_oOperatorMul_iff_isStrongQOOperator`, `lieHomOfIsStrongQOOperator`:
  Proposition `\ref{pro-constr-Lie}` constructing the $q$-pre-Lie structure and Lie algebra
  homomorphism from a strong $q$-$\mathcal{O}$-operator.
* `IsQOOperator.isStrong_of_bijective`: Lemma `\ref{lem-strong}` showing every bijective
  $q$-$\mathcal{O}$-operator is strong.
* `compatibleLeftMulScaledHom`, `isQOOperator_id_of_isCompatibleQPreLie`,
  `oOperatorPushforwardMul`, `isCompatibleQPreLie_oOperatorPushforwardMul`,
  `exists_isCompatibleQPreLie_iff_exists_bijective_isQOOperator`:
  Proposition `\ref{pro:comp-q-pre}` equivalence between compatible $q$-pre-Lie structures
  and bijective $q$-$\mathcal{O}$-operators.

## Source correspondence

* `q-pre-Lie_algebras-11-13-Final-1.tex` (`arXiv:2607.08389v3`):
  Section 2.2 (lines 697–776), labels `\label{pro-constr-Lie}`, `\label{pro:comp-q-pre}`.
-/

public section

namespace Papers.arxiv_2607_08389

open LieAlgebra LieModule LinearMap

section QOOperatorDefs

variable {k g V : Type*} [Field k] [LieRing g] [LieAlgebra k g]
  [AddCommGroup V] [Module k V] [LieRingModule g V]

/-- For `q ≠ 0`, a linear map `T : V →ₗ[k] g` is a $q$-$\mathcal{O}$-operator on `g` associated
to the representation `V` if `⁅T u, T v⁆ = q⁻¹ • T (⁅T u, v⁆ - ⁅T v, u⁆)` for all `u, v : V`. -/
def IsQOOperator (q : k) (T : V →ₗ[k] g) : Prop :=
  q ≠ 0 ∧ ∀ u v : V, ⁅T u, T v⁆ = q⁻¹ • T (⁅T u, v⁆ - ⁅T v, u⁆)

/-- Definitional unfolding of `IsQOOperator`. -/
theorem isQOOperator_def (q : k) (T : V →ₗ[k] g) :
    IsQOOperator q T ↔
      q ≠ 0 ∧ ∀ u v : V, ⁅T u, T v⁆ = q⁻¹ • T (⁅T u, v⁆ - ⁅T v, u⁆) :=
  Iff.rfl

/-- Evaluation form of `IsQOOperator`. -/
@[simp] theorem isQOOperator_iff (q : k) (T : V →ₗ[k] g) :
    IsQOOperator q T ↔
      q ≠ 0 ∧ ∀ u v : V, ⁅T u, T v⁆ = q⁻¹ • T (⁅T u, v⁆ - ⁅T v, u⁆) :=
  Iff.rfl

/-- A $q$-$\mathcal{O}$-operator requires `q ≠ 0`. -/
theorem IsQOOperator.ne_zero {q : k} {T : V →ₗ[k] g} (h : IsQOOperator q T) : q ≠ 0 :=
  h.1

/-- Bracket identity of a $q$-$\mathcal{O}$-operator. -/
theorem IsQOOperator.map_bracket {q : k} {T : V →ₗ[k] g} (h : IsQOOperator q T) (u v : V) :
    ⁅T u, T v⁆ = q⁻¹ • T (⁅T u, v⁆ - ⁅T v, u⁆) :=
  h.2 u v

/-- Scaled form `q • ⁅T u, T v⁆ = T (⁅T u, v⁆ - ⁅T v, u⁆)` of a $q$-$\mathcal{O}$-operator. -/
theorem IsQOOperator.smul_bracket {q : k} {T : V →ₗ[k] g} (h : IsQOOperator q T) (u v : V) :
    q • ⁅T u, T v⁆ = T (⁅T u, v⁆ - ⁅T v, u⁆) := by
  rw [h.map_bracket, smul_smul, mul_inv_cancel₀ h.ne_zero, one_smul]

/-- A `1`-$\mathcal{O}$-operator is precisely a usual $\mathcal{O}$-operator
(`⁅T u, T v⁆ = T (⁅T u, v⁆ - ⁅T v, u⁆)`). -/
theorem isQOOperator_one_iff (T : V →ₗ[k] g) :
    IsQOOperator (1 : k) T ↔ ∀ u v : V, ⁅T u, T v⁆ = T (⁅T u, v⁆ - ⁅T v, u⁆) := by
  simp [one_ne_zero]

/-- A `(-1)`-$\mathcal{O}$-operator is precisely an anti-$\mathcal{O}$-operator
(`⁅T u, T v⁆ = -T (⁅T u, v⁆ - ⁅T v, u⁆)`). -/
theorem isQOOperator_neg_one_iff (T : V →ₗ[k] g) :
    IsQOOperator (-1 : k) T ↔ ∀ u v : V, ⁅T u, T v⁆ = -T (⁅T u, v⁆ - ⁅T v, u⁆) := by
  simp [neg_ne_zero.mpr one_ne_zero]

/-- A $q$-$\mathcal{O}$-operator `T : V →ₗ[k] g` is strong if
`(q - 1) • (⁅⁅T u, T v⁆, w⁆ + ⁅⁅T v, T w⁆, u⁆ + ⁅⁅T w, T u⁆, v⁆) = 0` for all `u, v, w : V`. -/
def IsStrongQOOperator (q : k) (T : V →ₗ[k] g) : Prop :=
  IsQOOperator q T ∧
    ∀ u v w : V, (q - 1) • (⁅⁅T u, T v⁆, w⁆ + ⁅⁅T v, T w⁆, u⁆ + ⁅⁅T w, T u⁆, v⁆) = 0

/-- Definitional unfolding of `IsStrongQOOperator`. -/
theorem isStrongQOOperator_def (q : k) (T : V →ₗ[k] g) :
    IsStrongQOOperator q T ↔
      IsQOOperator q T ∧
        ∀ u v w : V, (q - 1) • (⁅⁅T u, T v⁆, w⁆ + ⁅⁅T v, T w⁆, u⁆ + ⁅⁅T w, T u⁆, v⁆) = 0 :=
  Iff.rfl

/-- Evaluation form of `IsStrongQOOperator`. -/
@[simp] theorem isStrongQOOperator_iff (q : k) (T : V →ₗ[k] g) :
    IsStrongQOOperator q T ↔
      IsQOOperator q T ∧
        ∀ u v w : V, (q - 1) • (⁅⁅T u, T v⁆, w⁆ + ⁅⁅T v, T w⁆, u⁆ + ⁅⁅T w, T u⁆, v⁆) = 0 :=
  Iff.rfl

/-- Underlying $q$-$\mathcal{O}$-operator condition of `IsStrongQOOperator`. -/
theorem IsStrongQOOperator.isQOOperator {q : k} {T : V →ₗ[k] g}
    (h : IsStrongQOOperator q T) : IsQOOperator q T :=
  h.1

/-- Strong cyclic identity extracted from `IsStrongQOOperator`. -/
theorem IsStrongQOOperator.strong_eq {q : k} {T : V →ₗ[k] g}
    (h : IsStrongQOOperator q T) (u v w : V) :
    (q - 1) • (⁅⁅T u, T v⁆, w⁆ + ⁅⁅T v, T w⁆, u⁆ + ⁅⁅T w, T u⁆, v⁆) = 0 :=
  h.2 u v w

/-- Every `1`-$\mathcal{O}$-operator is automatically strong. -/
theorem isStrongQOOperator_one_iff (T : V →ₗ[k] g) :
    IsStrongQOOperator (1 : k) T ↔ IsQOOperator (1 : k) T := by
  simp

/-- For `q ≠ 1`, the strong $q$-$\mathcal{O}$-operator condition drops the `q - 1` scalar. -/
theorem isStrongQOOperator_ne_one_iff {q : k} (hq : q ≠ 1) (T : V →ₗ[k] g) :
    IsStrongQOOperator q T ↔
      IsQOOperator q T ∧
        ∀ u v w : V, ⁅⁅T u, T v⁆, w⁆ + ⁅⁅T v, T w⁆, u⁆ + ⁅⁅T w, T u⁆, v⁆ = 0 := by
  rw [isStrongQOOperator_iff]
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  exact and_congr_right fun _ ↦ forall₃_congr fun _ _ _ ↦ smul_eq_zero_iff_right hq1

variable [LieModule k g V]

/-- The bilinear multiplication `u ∘ v := q⁻¹ • ⁅T u, v⁆` on `V` induced by a linear map
`T : V →ₗ[k] g`. -/
def oOperatorMul (q : k) (T : V →ₗ[k] g) : V →ₗ[k] V →ₗ[k] V where
  toFun u :=
    { toFun := fun v ↦ q⁻¹ • ⁅T u, v⁆
      map_add' := fun v₁ v₂ ↦ by rw [lie_add, smul_add]
      map_smul' := fun r v ↦ by rw [RingHom.id_apply, lie_smul, smul_comm] }
  map_add' u₁ u₂ := by
    ext v
    change q⁻¹ • ⁅T (u₁ + u₂), v⁆ = q⁻¹ • ⁅T u₁, v⁆ + q⁻¹ • ⁅T u₂, v⁆
    rw [map_add, add_lie, smul_add]
  map_smul' r u := by
    ext v
    change q⁻¹ • ⁅T (r • u), v⁆ = r • (q⁻¹ • ⁅T u, v⁆)
    rw [map_smul, smul_lie, smul_comm]

/-- Evaluation formula for `oOperatorMul`. -/
@[simp] theorem oOperatorMul_apply (q : k) (T : V →ₗ[k] g) (u v : V) :
    oOperatorMul q T u v = q⁻¹ • ⁅T u, v⁆ := by
  unfold oOperatorMul
  rfl

/-- Commutator bracket of `oOperatorMul q T`. -/
theorem commBracket_oOperatorMul_apply (q : k) (T : V →ₗ[k] g) (u v : V) :
    commBracket (oOperatorMul q T) u v = q⁻¹ • (⁅T u, v⁆ - ⁅T v, u⁆) := by
  simp only [commBracket_apply, oOperatorMul_apply, smul_sub]

/-- For a $q$-$\mathcal{O}$-operator `T`, `T` sends the commutator bracket of `oOperatorMul q T`
to the Lie bracket of `g`. -/
theorem IsQOOperator.map_commBracket_oOperatorMul {q : k} {T : V →ₗ[k] g}
    (hT : IsQOOperator q T) (u v : V) :
    T (commBracket (oOperatorMul q T) u v) = ⁅T u, T v⁆ := by
  rw [commBracket_oOperatorMul_apply, map_smul, hT.map_bracket]

end QOOperatorDefs

section OOperatorToQPreLie

variable {k g V : Type*} [Field k] [LieRing g] [LieAlgebra k g]
  [AddCommGroup V] [Module k V] [LieRingModule g V] [LieModule k g V]

/-- First part of Proposition `\ref{pro-constr-Lie}`: for any $q$-$\mathcal{O}$-operator `T`,
the induced product `oOperatorMul q T` satisfies Eq. (`\ref{q-pre-Lie-1}`). -/
theorem oOperatorMul_eq_one_of_isQOOperator {q : k} {T : V →ₗ[k] g}
    (hT : IsQOOperator q T) (u v w : V) :
    q • (oOperatorMul q T u (oOperatorMul q T v w) -
      oOperatorMul q T v (oOperatorMul q T u w)) =
      oOperatorMul q T (commBracket (oOperatorMul q T) u v) w := by
  simp only [oOperatorMul_apply, hT.map_commBracket_oOperatorMul]
  rw [lie_smul, lie_smul, ← smul_sub, smul_smul, mul_inv_cancel₀ hT.ne_zero, one_smul,
    ← smul_sub, ← lie_lie]

/-- Proposition `\ref{pro-constr-Lie}` (without redundant `IsLieAdmissible`): for a
$q$-$\mathcal{O}$-operator `T`, `oOperatorMul q T` is a $q$-pre-Lie algebra iff `T` is strong. -/
theorem isQPreLie_oOperatorMul_iff_isStrongQOOperator' {q : k} {T : V →ₗ[k] g}
    (hT : IsQOOperator q T) :
    IsQPreLie q (oOperatorMul q T) ↔ IsStrongQOOperator q T := by
  rw [isQPreLie_iff, isStrongQOOperator_iff]
  have h1 : ∀ u v w : V,
      q • (oOperatorMul q T u (oOperatorMul q T v w) -
        oOperatorMul q T v (oOperatorMul q T u w)) =
        oOperatorMul q T (commBracket (oOperatorMul q T) u v) w :=
    oOperatorMul_eq_one_of_isQOOperator hT
  have hinv : q⁻¹ ≠ 0 := inv_ne_zero hT.ne_zero
  constructor
  · intro ⟨_, _, h2⟩
    refine ⟨hT, fun u v w ↦ ?_⟩
    have h2' := h2 u v w
    simp only [oOperatorMul_apply, hT.map_commBracket_oOperatorMul, ← smul_add,
      smul_comm (q - 1) q⁻¹] at h2'
    exact (smul_eq_zero_iff_right hinv).mp h2'
  · intro ⟨_, hs⟩
    refine ⟨hT.ne_zero, h1, fun u v w ↦ ?_⟩
    simp only [oOperatorMul_apply, hT.map_commBracket_oOperatorMul, ← smul_add,
      smul_comm (q - 1) q⁻¹, hs u v w, smul_zero]

/-- Proposition `\ref{pro-constr-Lie}`: for a $q$-$\mathcal{O}$-operator `T`,
`(V, oOperatorMul q T)` is Lie-admissible and a $q$-pre-Lie algebra iff `T` is strong. -/
theorem isQPreLie_oOperatorMul_iff_isStrongQOOperator {q : k} {T : V →ₗ[k] g}
    (hT : IsQOOperator q T) :
    (IsLieAdmissible (oOperatorMul q T) ∧ IsQPreLie q (oOperatorMul q T)) ↔
      IsStrongQOOperator q T := by
  constructor
  · intro h
    exact (isQPreLie_oOperatorMul_iff_isStrongQOOperator' hT).mp h.2
  · intro hs
    have hq := (isQPreLie_oOperatorMul_iff_isStrongQOOperator' hT).mpr hs
    exact ⟨hq.isLieAdmissible, hq⟩

/-- Given a $q$-$\mathcal{O}$-operator `T`, Lie-admissibility of `oOperatorMul q T` is
equivalent to `T` being strong. -/
theorem isLieAdmissible_oOperatorMul_iff_isStrongQOOperator {q : k} {T : V →ₗ[k] g}
    (hT : IsQOOperator q T) :
    IsLieAdmissible (oOperatorMul q T) ↔ IsStrongQOOperator q T := by
  constructor
  · intro hlie
    have hqpre : IsQPreLie q (oOperatorMul q T) := by
      refine (isQPreLie_iff_lieModule hT.ne_zero (oOperatorMul q T)).mpr ⟨hlie, fun a b c ↦ ?_⟩
      have h1 := oOperatorMul_eq_one_of_isQOOperator hT a b c
      calc
        q • oOperatorMul q T (commBracket (oOperatorMul q T) a b) c =
            q • (q • (oOperatorMul q T a (oOperatorMul q T b c) -
              oOperatorMul q T b (oOperatorMul q T a c))) := by rw [h1]
        _ = q • oOperatorMul q T a (q • oOperatorMul q T b c) -
              q • oOperatorMul q T b (q • oOperatorMul q T a c) := by
            simp only [map_smul, smul_sub]
    exact (isQPreLie_oOperatorMul_iff_isStrongQOOperator' hT).mp hqpre
  · intro hs
    exact ((isQPreLie_oOperatorMul_iff_isStrongQOOperator hT).mpr hs).1

/-- Proposition `\ref{pro-constr-Lie}`: when `T : V →ₗ[k] g` is a strong
$q$-$\mathcal{O}$-operator, `T` induces a Lie algebra homomorphism from the commutator Lie
algebra `BilinLie (commBracket (oOperatorMul q T))` to `g`. -/
def lieHomOfIsStrongQOOperator {q : k} {T : V →ₗ[k] g}
    (hT : IsStrongQOOperator q T) :
    let hlie : IsLieAdmissible (oOperatorMul q T) :=
      ((isQPreLie_oOperatorMul_iff_isStrongQOOperator hT.isQOOperator).mpr hT).1
    let := BilinLie.lieRing (commBracket_self (oOperatorMul q T)) hlie
    let := BilinLie.lieAlgebra (commBracket_self (oOperatorMul q T)) hlie
    BilinLie (commBracket (oOperatorMul q T)) →ₗ⁅k⁆ g :=
  let hlie : IsLieAdmissible (oOperatorMul q T) :=
    ((isQPreLie_oOperatorMul_iff_isStrongQOOperator hT.isQOOperator).mpr hT).1
  let := BilinLie.lieRing (commBracket_self (oOperatorMul q T)) hlie
  let := BilinLie.lieAlgebra (commBracket_self (oOperatorMul q T)) hlie
  { toFun := fun x ↦ T (ofBilinLie (commBracket (oOperatorMul q T)) x)
    map_add' := fun x y ↦ by rw [map_add, map_add]
    map_smul' := fun r x ↦ by rw [RingHom.id_apply, map_smul, map_smul]
    map_lie' := fun {x y} ↦ by
      rw [ofBilinLie_lie]
      exact hT.isQOOperator.map_commBracket_oOperatorMul _ _ }

/-- Evaluation formula for `lieHomOfIsStrongQOOperator`. -/
@[simp] theorem lieHomOfIsStrongQOOperator_apply {q : k} {T : V →ₗ[k] g}
    (hT : IsStrongQOOperator q T) (x : BilinLie (commBracket (oOperatorMul q T))) :
    lieHomOfIsStrongQOOperator hT x = T (ofBilinLie (commBracket (oOperatorMul q T)) x) := by
  unfold lieHomOfIsStrongQOOperator
  rfl

/-- Evaluation of `lieHomOfIsStrongQOOperator` on `toBilinLie _ v`. -/
theorem lieHomOfIsStrongQOOperator_toBilinLie {q : k} {T : V →ₗ[k] g}
    (hT : IsStrongQOOperator q T) (v : V) :
    lieHomOfIsStrongQOOperator hT (toBilinLie (commBracket (oOperatorMul q T)) v) = T v := by
  rw [lieHomOfIsStrongQOOperator_apply, ofBilinLie_toBilinLie]

/-- Lemma `\ref{lem-strong}`: every bijective $q$-$\mathcal{O}$-operator is strong. -/
theorem IsQOOperator.isStrong_of_bijective {q : k} {T : V →ₗ[k] g}
    (hT : IsQOOperator q T) (hbij : Function.Bijective T) : IsStrongQOOperator q T := by
  let e : V ≃ₗ[k] g := LinearEquiv.ofBijective T hbij
  have he : ∀ v : V, e v = T v := fun _ ↦ rfl
  have hbr : ∀ u v : V, commBracket (oOperatorMul q T) u v = e.symm ⁅T u, T v⁆ := fun u v ↦ by
    apply e.injective
    rw [he, e.apply_symm_apply]
    exact hT.map_commBracket_oOperatorMul u v
  have hlie : IsLieAdmissible (oOperatorMul q T) := by
    intro u v w
    simp only [cyclicSum_apply, hbr]
    have heT : ∀ y : g, T (e.symm y) = y := fun y ↦ by
      rw [← he, e.apply_symm_apply]
    rw [heT, heT, heT, ← map_add, ← map_add, lie_jacobi, map_zero]
  exact (isLieAdmissible_oOperatorMul_iff_isStrongQOOperator hT).mp hlie

end OOperatorToQPreLie

section CompatibleQPreLieCharacterization

universe u v

/-- Every compatible $q$-pre-Lie structure on a Lie algebra `g` is Lie-admissible. -/
theorem IsCompatibleQPreLie.isLieAdmissible {k g : Type*} [CommRing k] [LieRing g]
    [LieAlgebra k g] {q : k} {mul : g →ₗ[k] g →ₗ[k] g} (h : IsCompatibleQPreLie q mul) :
    IsLieAdmissible mul := by
  have hcomm := ((isCompatibleQPreLie_def q mul).mp h).2
  intro a b c
  simp only [cyclicSum_apply, hcomm]
  exact lie_jacobi a b c

/-- Canonical Lie algebra isomorphism from `g` to `BilinLie (commBracket mul)` for a compatible
$q$-pre-Lie structure `mul` on `g`. -/
def compatibleToBilinLieHom {k g : Type*} [CommRing k] [LieRing g] [LieAlgebra k g]
    {q : k} {mul : g →ₗ[k] g →ₗ[k] g} (h : IsCompatibleQPreLie q mul) :
    let := BilinLie.lieRing (commBracket_self mul) h.isLieAdmissible
    let := BilinLie.lieAlgebra (commBracket_self mul) h.isLieAdmissible
    g →ₗ⁅k⁆ BilinLie (commBracket mul) :=
  let := BilinLie.lieRing (commBracket_self mul) h.isLieAdmissible
  let := BilinLie.lieAlgebra (commBracket_self mul) h.isLieAdmissible
  { toFun := toBilinLie (commBracket mul)
    map_add' := fun x y ↦ map_add _ x y
    map_smul' := fun r x ↦ map_smul _ r x
    map_lie' := fun {x y} ↦ by
      have hcomm := ((isCompatibleQPreLie_def q mul).mp h).2
      ext
      simp [hcomm] }

/-- Evaluation formula for `compatibleToBilinLieHom`. -/
@[simp] theorem compatibleToBilinLieHom_apply {k g : Type*} [CommRing k] [LieRing g]
    [LieAlgebra k g] {q : k} {mul : g →ₗ[k] g →ₗ[k] g} (h : IsCompatibleQPreLie q mul)
    (x : g) :
    compatibleToBilinLieHom h x = toBilinLie (commBracket mul) x := by
  unfold compatibleToBilinLieHom
  rfl

section ScaledLeftRep

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Lie algebra homomorphism `g →ₗ⁅k⁆ Module.End k g` given by `a ↦ q • L_∘(a)` for a
compatible $q$-pre-Lie algebra structure `mul` on `g`. -/
def compatibleLeftMulScaledHom {k g : Type*} [Field k] [LieRing g] [LieAlgebra k g]
    {q : k} {mul : g →ₗ[k] g →ₗ[k] g} (h : IsCompatibleQPreLie q mul) :
    g →ₗ⁅k⁆ Module.End k g :=
  let hlie := h.isLieAdmissible
  let := BilinLie.lieRing (commBracket_self mul) hlie
  let := BilinLie.lieAlgebra (commBracket_self mul) hlie
  (leftMulScaledHom h.isQPreLie).comp (compatibleToBilinLieHom h)

/-- Evaluation formula for `compatibleLeftMulScaledHom`. -/
@[simp] theorem compatibleLeftMulScaledHom_apply {k g : Type*} [Field k] [LieRing g]
    [LieAlgebra k g] {q : k} {mul : g →ₗ[k] g →ₗ[k] g} (h : IsCompatibleQPreLie q mul)
    (a b : g) :
    compatibleLeftMulScaledHom h a b = q • mul a b := by
  change leftMulScaledHom h.isQPreLie (compatibleToBilinLieHom h a) b = q • mul a b
  rw [compatibleToBilinLieHom_apply, leftMulScaledHom_apply, ofBilinLie_toBilinLie]

/-- Forward direction of Proposition `\ref{pro:comp-q-pre}`: if `mul` is a compatible
$q$-pre-Lie algebra structure on `g`, then `LinearMap.id : g →ₗ[k] g` is a
$q$-$\mathcal{O}$-operator on `g` associated to `(g, q • L_∘)`. -/
theorem isQOOperator_id_of_isCompatibleQPreLie {k g : Type*} [Field k] [LieRing g]
    [LieAlgebra k g] {q : k} {mul : g →ₗ[k] g →ₗ[k] g}
    (h : IsCompatibleQPreLie q mul) :
    @IsQOOperator k g g _ _ _ _ _
      (LieRingModule.compLieHom g (compatibleLeftMulScaledHom h)) q LinearMap.id := by
  refine ⟨h.ne_zero, fun u v ↦ ?_⟩
  have hcomm := ((isCompatibleQPreLie_def q mul).mp h).2
  simp only [LinearMap.id_apply]
  change ⁅u, v⁆ =
    q⁻¹ • (⁅compatibleLeftMulScaledHom h u, v⁆ - ⁅compatibleLeftMulScaledHom h v, u⁆)
  simp only [Module.End.lie_apply, compatibleLeftMulScaledHom_apply]
  rw [← smul_sub, smul_smul, inv_mul_cancel₀ h.ne_zero, one_smul, ← hcomm u v, commBracket_apply]

end ScaledLeftRep

/-- Pushforward bilinear multiplication `a ∘_g b := T (oOperatorMul q T (e⁻¹ a) (e⁻¹ b))` on `g`
along a bijective linear map `T : V →ₗ[k] g`. -/
noncomputable def oOperatorPushforwardMul {k : Type*} {g : Type u} {V : Type v} [Field k]
    [LieRing g] [LieAlgebra k g] [AddCommGroup V] [Module k V] [LieRingModule g V]
    [LieModule k g V] (q : k) {T : V →ₗ[k] g} (hbij : Function.Bijective T) :
    g →ₗ[k] g →ₗ[k] g :=
  let e : V ≃ₗ[k] g := LinearEquiv.ofBijective T hbij
  { toFun := fun a ↦
      e.toLinearMap.comp ((oOperatorMul q T (e.symm a)).comp e.symm.toLinearMap)
    map_add' := fun a₁ a₂ ↦ by
      ext b
      change e (oOperatorMul q T (e.symm (a₁ + a₂)) (e.symm b)) =
        e (oOperatorMul q T (e.symm a₁) (e.symm b)) +
          e (oOperatorMul q T (e.symm a₂) (e.symm b))
      rw [map_add, map_add, LinearMap.add_apply, map_add]
    map_smul' := fun r a ↦ by
      ext b
      change e (oOperatorMul q T (e.symm (r • a)) (e.symm b)) =
        r • e (oOperatorMul q T (e.symm a) (e.symm b))
      rw [map_smul, map_smul, LinearMap.smul_apply, map_smul] }

/-- Evaluation formula for `oOperatorPushforwardMul`. -/
@[simp] theorem oOperatorPushforwardMul_apply {k : Type*} {g : Type u} {V : Type v} [Field k]
    [LieRing g] [LieAlgebra k g] [AddCommGroup V] [Module k V] [LieRingModule g V]
    [LieModule k g V] (q : k) {T : V →ₗ[k] g} (hbij : Function.Bijective T) (a b : g) :
    oOperatorPushforwardMul q hbij a b =
      q⁻¹ • T ⁅a, (LinearEquiv.ofBijective T hbij).symm b⁆ := by
  unfold oOperatorPushforwardMul
  let e : V ≃ₗ[k] g := LinearEquiv.ofBijective T hbij
  change e (oOperatorMul q T (e.symm a) (e.symm b)) = q⁻¹ • T ⁅a, e.symm b⁆
  rw [oOperatorMul_apply, map_smul]
  have ha : T (e.symm a) = a := e.apply_symm_apply a
  rw [ha]
  rfl

/-- Backward direction of Proposition `\ref{pro:comp-q-pre}`: pushing `oOperatorMul q T` forward
along a bijective $q$-$\mathcal{O}$-operator `T : V →ₗ[k] g` yields a compatible $q$-pre-Lie
algebra structure on `g`. -/
theorem isCompatibleQPreLie_oOperatorPushforwardMul {k : Type*} {g : Type u} {V : Type v}
    [Field k] [LieRing g] [LieAlgebra k g] [AddCommGroup V] [Module k V] [LieRingModule g V]
    [LieModule k g V] {q : k} {T : V →ₗ[k] g} (hT : IsQOOperator q T)
    (hbij : Function.Bijective T) :
    IsCompatibleQPreLie q (oOperatorPushforwardMul q hbij) := by
  let e : V ≃ₗ[k] g := LinearEquiv.ofBijective T hbij
  have he : ∀ v : V, e v = T v := fun _ ↦ rfl
  have hmul : ∀ a b : g,
      oOperatorPushforwardMul q hbij a b = e (oOperatorMul q T (e.symm a) (e.symm b)) :=
    fun a b ↦ by
      rw [oOperatorPushforwardMul_apply, he, oOperatorMul_apply, map_smul]
      have ha : T (e.symm a) = a := e.apply_symm_apply a
      rw [ha]
  have hcomm : ∀ a b : g,
      commBracket (oOperatorPushforwardMul q hbij) a b =
        e (commBracket (oOperatorMul q T) (e.symm a) (e.symm b)) := fun a b ↦ by
    simp only [commBracket_apply, hmul, map_sub]
  have hcompat : ∀ a b : g, commBracket (oOperatorPushforwardMul q hbij) a b = ⁅a, b⁆ := by
    intro a b
    rw [hcomm, he, hT.map_commBracket_oOperatorMul, ← he, ← he, e.apply_symm_apply,
      e.apply_symm_apply]
  have hstrong : IsStrongQOOperator q T := hT.isStrong_of_bijective hbij
  have hqpre : IsQPreLie q (oOperatorMul q T) :=
    (isQPreLie_oOperatorMul_iff_isStrongQOOperator' hT).mpr hstrong
  rw [isCompatibleQPreLie_def]
  refine ⟨?_, hcompat⟩
  rw [isQPreLie_iff]
  refine ⟨hT.ne_zero, ?_, ?_⟩
  · intro a b c
    have h1e := congrArg e (hqpre.eq_one (e.symm a) (e.symm b) (e.symm c))
    simp only [map_smul, map_sub] at h1e
    simp only [hmul, hcomm, e.symm_apply_apply]
    exact h1e
  · intro a b c
    have h2e := congrArg e (hqpre.eq_two (e.symm a) (e.symm b) (e.symm c))
    simp only [map_smul, map_add, map_zero] at h2e
    simp only [hmul, hcomm, e.symm_apply_apply]
    exact h2e

section EquivalenceTheorem

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Proposition `\ref{pro:comp-q-pre}`: for a Lie algebra `g` over `k` and `q : k`, `g` admits a
compatible $q$-pre-Lie algebra structure if and only if there exists a bijective
$q$-$\mathcal{O}$-operator on `g`. -/
theorem exists_isCompatibleQPreLie_iff_exists_bijective_isQOOperator {k : Type*} {g : Type u}
    [Field k] [LieRing g] [LieAlgebra k g] {q : k} :
    (∃ mul : g →ₗ[k] g →ₗ[k] g, IsCompatibleQPreLie q mul) ↔
      ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module k V)
        (_ : LieRingModule g V) (_ : LieModule k g V)
        (T : V →ₗ[k] g), Function.Bijective T ∧ IsQOOperator q T := by
  constructor
  · rintro ⟨mul, hmul⟩
    refine ⟨g, inferInstance, inferInstance,
      LieRingModule.compLieHom g (compatibleLeftMulScaledHom hmul),
      LieModule.compLieHom g (compatibleLeftMulScaledHom hmul),
      LinearMap.id, Function.bijective_id, ?_⟩
    exact isQOOperator_id_of_isCompatibleQPreLie hmul
  · rintro ⟨V, _, _, _, _, T, hbij, hT⟩
    exact ⟨oOperatorPushforwardMul q hbij, isCompatibleQPreLie_oOperatorPushforwardMul hT hbij⟩

end EquivalenceTheorem

/-- Linear-equivalence variant of Proposition `\ref{pro:comp-q-pre}`. -/
theorem exists_isCompatibleQPreLie_iff_exists_equiv_isQOOperator {k : Type*} {g : Type u}
    [Field k] [LieRing g] [LieAlgebra k g] {q : k} :
    (∃ mul : g →ₗ[k] g →ₗ[k] g, IsCompatibleQPreLie q mul) ↔
      ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module k V)
        (_ : LieRingModule g V) (_ : LieModule k g V)
        (e : V ≃ₗ[k] g), IsQOOperator q e.toLinearMap := by
  rw [exists_isCompatibleQPreLie_iff_exists_bijective_isQOOperator]
  constructor
  · rintro ⟨V, _, _, _, _, T, hbij, hT⟩
    exact ⟨V, inferInstance, inferInstance, inferInstance, inferInstance,
      LinearEquiv.ofBijective T hbij, hT⟩
  · rintro ⟨V, _, _, _, _, e, hT⟩
    exact ⟨V, inferInstance, inferInstance, inferInstance, inferInstance,
      e.toLinearMap, e.bijective, hT⟩

end CompatibleQPreLieCharacterization

section SanityExamples

/-- On any Lie algebra `g` over a field `k` with `(2 : k) ≠ 0`, `LinearMap.id : g →ₗ[k] g` is
a $2$-$\mathcal{O}$-operator associated to the adjoint representation `(g, ad)` (dual to the
half-bracket compatible $2$-pre-Lie structure). -/
theorem isQOOperator_two_id_self {k g : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    [LieRing g] [LieAlgebra k g] :
    IsQOOperator (2 : k) (LinearMap.id : g →ₗ[k] g) := by
  rw [isQOOperator_iff]
  refine ⟨h2, fun u v ↦ ?_⟩
  simp only [LinearMap.id_apply]
  rw [← lie_skew v u, sub_neg_eq_add, ← two_smul k, smul_smul, inv_mul_cancel₀ h2, one_smul]

/-- Every Lie algebra `g` over a field `k` with `(2 : k) ≠ 0` admits a strong bijective
$2$-$\mathcal{O}$-operator given by `LinearMap.id` with the adjoint representation. -/
theorem isStrongQOOperator_two_id_self {k g : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    [LieRing g] [LieAlgebra k g] :
    IsStrongQOOperator (2 : k) (LinearMap.id : g →ₗ[k] g) :=
  (isQOOperator_two_id_self h2).isStrong_of_bijective Function.bijective_id

section MatrixNonVacuity

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Non-vacuity check on the non-abelian Lie algebra `Matrix (Fin 2) (Fin 2) ℚ`: it admits both
compatible $1$-pre-Lie and $2$-pre-Lie structures (and hence bijective $1$- and
$2$-$\mathcal{O}$-operators). -/
theorem nonvacuity_matrix2_isCompatibleQPreLie :
    (∃ mul : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ]
        Matrix (Fin 2) (Fin 2) ℚ, IsCompatibleQPreLie (1 : ℚ) mul) ∧
      (∃ mul : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ]
        Matrix (Fin 2) (Fin 2) ℚ, IsCompatibleQPreLie (2 : ℚ) mul) ∧
      (∃ a b : Matrix (Fin 2) (Fin 2) ℚ, ⁅a, b⁆ ≠ 0) := by
  refine ⟨⟨LinearMap.mul ℚ (Matrix (Fin 2) (Fin 2) ℚ), ?_⟩,
    ⟨halfBracketMul, isCompatibleQPreLie_two_halfBracketMul (by norm_num)⟩, ?_⟩
  · rw [isCompatibleQPreLie_def]
    refine ⟨(isQPreLie_one_iff_isLeftSymmetric _).mpr ?_, fun x y ↦ rfl⟩
    exact isLeftSymmetric_of_isAssociative Associative.isAssociative_mul
  · let a : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]
    let b : Matrix (Fin 2) (Fin 2) ℚ := !![0, 0; 1, 0]
    refine ⟨a, b, fun h ↦ ?_⟩
    have h00 := congrFun (congrFun h 0) 0
    simp [a, b, LieRing.of_associative_ring_bracket] at h00

end MatrixNonVacuity

end SanityExamples

end Papers.arxiv_2607_08389
