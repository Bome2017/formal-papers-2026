module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarkko Kari, Sébastien Labbé, Pieter
   Mostert, "An aperiodic set of Wang tiles for every quadratic irrational", arXiv:2606.24693,
   https://arxiv.org/abs/2606.24693. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.LinearCombination

/-!
# Planar Determinants, Plücker Coordinates, and Bilinear Quadrilateral Equations

This module develops the planar linear-algebraic and arithmetic foundations for quadrilaterals
$ABDC$ in $R \times R$ and $\mathbb{R}^2$, including $2 \times 2$ determinants (Plücker
coordinates), parallelism and collinearity criteria, the bilinear quadrilateral equation, the
determinant-condition reduction to a single-variable quadratic equation, and irrationality of real
roots when the integer discriminant is positive and not a square.

## Main declarations

* `det2`, `plucker_identity`, `intPoint`, `castPoint`:
  planar $2 \times 2$ determinant $u_1 v_2 - u_2 v_1$, three-term Plücker identity, additive
  embedding $\mathbb{Z}^2 \to \mathbb{R}^2$, and coordinatewise ring-homomorphism pushforward.
* `AreParallel`, `det2_ne_zero_iff_linearIndependent`,
  `areParallel_iff_finrank_span_le_one`, `HasNonParallelOppositeSides`:
  parallelism via vanishing determinant, equivalence with span dimension $\le 1$ over a field, and
  non-parallelism of opposite quadrilateral sides.
* `AreCollinearSet`, `AreCollinearFour`, `areCollinearSet_four_iff`,
  `areCollinearSet_origin_four_iff`, `areCollinearSet_origin_A_D_of_det2_eq_zero`:
  parametric collinearity of planar point sets and determinant characterizations for four points and
  for four points together with the origin.
* `quadEvalRing`, `quadEval`, `quadEvalRing_eq_beta_outer`,
  `quadEvalRing_eq_bilinear`, `quadEvalRing_eq_zero_iff_pqrs`:
  bilinear quadrilateral map $(1 - \alpha)((1 - \beta)A + \beta B) + \alpha((1 - \beta)C + \beta D)$
  and its outer-linear, bilinear, and four-point $(P, Q, R, S)$ reformulations.
* `eq_and_quad_of_det_conditions`,
  `det_conditions_implies_alpha_eq_beta_complex`, `quad_discriminant_eq`,
  `quad_lead_ne_zero_of_not_isSquare`, `not_exists_rat_quad_eq_zero`,
  `irrational_of_int_quad_eq_zero`, `quadSignedArea`,
  `quadSignedArea_origin_of_det2_eq_neg`:
  equality $\alpha = \beta$ and quadratic equations under the determinant conditions
  $\det(A, D) = 0$ and $\det(B, D) = -\det(C, D) \ne 0$, discriminant simplification, irrationality
  of real roots, and the signed area identity for $OBDC$.

## Source correspondence

* `main.tex`:
  -  (Equation `(1.1)`): `quadEvalRing`, `quadEval`.
  -  (Equation `(1.2)`):
    `quadEvalRing_eq_zero_iff_pqrs`, `quadEval_eq_zero_iff_pqrs`.
  - ,
    , :
    `eq_and_quad_of_det_conditions`,
    `det_conditions_implies_alpha_eq_beta_complex`, `quad_discriminant_eq`.
  -  (arithmetic root-irrationality step in proof) and geometric remark
    following :
    `quad_lead_ne_zero_of_not_isSquare`, `not_exists_rat_quad_eq_zero`,
    `irrational_of_int_quad_eq_zero`, `areCollinearSet_origin_pair_iff`,
    `areCollinearSet_origin_A_D_of_det2_eq_zero`, `quadSignedArea`,
    `quadSignedArea_origin_of_det2_eq_neg`.
  - , , ,
    , and Plücker coordinates / parallel vectors in
    :
    `det2`, `plucker_identity`, `AreParallel`,
    `areParallel_iff_finrank_span_le_one`, `HasNonParallelOppositeSides`,
    `AreCollinearSet`, `areCollinearSet_four_iff`,
    `areCollinearSet_origin_four_iff`, `quadEvalRing_swap`,
    `quadEvalRing_one_sub_left`, `quadEvalRing_eq_alpha_outer`,
    `quadEvalRing_eq_beta_outer`, `quadEvalRing_eq_bilinear`.

## Formalization Notes

* In the proof of  (Section 6.2, `main.tex` line 3061), the
  inline Plücker relation is printed as $p_{AD} p_{BC} = p_{AB} p_{CD} + p_{AC} p_{BD}$; with
  $p_{XY} = \det_2(X, Y)$ as defined on lines 2878–2884, the three-term Grassmann–Plücker identity
  is $\det_2(A, C)\det_2(B, D) = \det_2(A, B)\det_2(C, D) + \det_2(A, D)\det_2(B, C)$
  (equivalently $\det_2(A, D)\det_2(B, C) = \det_2(A, C)\det_2(B, D) - \det_2(A, B)\det_2(C, D)$,
  formalized as `plucker_identity`), which is the exact relation yielding the stated
  equality $\Delta_1 = \Delta_2$ (`plucker_discriminant_eq`). The printed sign fails on
  the generic-position Ammann quadrilateral $A = (1, 0), B = (0, 1), C = (1, -1), D = (-1, 0)$
  (`not_plucker_printed_sign_ammann`).
-/

@[expose] public section

namespace Papers.arxiv_2606_24693

/-! ### Planar determinants, Plücker identity, and ring-cast maps -/

section Det2

variable {R : Type*} [CommRing R]

/-- The $2 \times 2$ determinant $u_1 v_2 - u_2 v_1$ of two planar vectors $u, v \in R \times R$. -/
def det2 (u v : R × R) : R :=
  u.1 * v.2 - u.2 * v.1

theorem det2_def (u v : R × R) : det2 u v = u.1 * v.2 - u.2 * v.1 := rfl

@[simp, grind =] theorem det2_apply (u₁ u₂ v₁ v₂ : R) :
    det2 (u₁, u₂) (v₁, v₂) = u₁ * v₂ - u₂ * v₁ := rfl

@[simp, grind =] theorem det2_self (u : R × R) : det2 u u = 0 := by
  rw [det2_def]
  ring

/-- Antisymmetry of the planar determinant: $\det_2(v, u) = -\det_2(u, v)$. -/
theorem det2_swap (u v : R × R) : det2 v u = -det2 u v := by
  simp only [det2_def]
  ring

@[simp, grind =] theorem det2_zero_left (v : R × R) : det2 0 v = 0 := by
  simp [det2_def]

@[simp, grind =] theorem det2_zero_right (u : R × R) : det2 u 0 = 0 := by
  simp [det2_def]

/-- Additivity of `det2` in its first argument. -/
theorem det2_add_left (u₁ u₂ v : R × R) : det2 (u₁ + u₂) v = det2 u₁ v + det2 u₂ v := by
  simp only [det2_def, Prod.fst_add, Prod.snd_add]
  ring

/-- Additivity of `det2` in its second argument. -/
theorem det2_add_right (u v₁ v₂ : R × R) : det2 u (v₁ + v₂) = det2 u v₁ + det2 u v₂ := by
  simp only [det2_def, Prod.fst_add, Prod.snd_add]
  ring

/-- Subtraction in the first argument of `det2`. -/
theorem det2_sub_left (u₁ u₂ v : R × R) : det2 (u₁ - u₂) v = det2 u₁ v - det2 u₂ v := by
  simp only [det2_def, Prod.fst_sub, Prod.snd_sub]
  ring

/-- Subtraction in the second argument of `det2`. -/
theorem det2_sub_right (u v₁ v₂ : R × R) : det2 u (v₁ - v₂) = det2 u v₁ - det2 u v₂ := by
  simp only [det2_def, Prod.fst_sub, Prod.snd_sub]
  ring

@[simp, grind =] theorem det2_neg_left (u v : R × R) : det2 (-u) v = -det2 u v := by
  simp only [det2_def, Prod.fst_neg, Prod.snd_neg]
  ring

@[simp, grind =] theorem det2_neg_right (u v : R × R) : det2 u (-v) = -det2 u v := by
  simp only [det2_def, Prod.fst_neg, Prod.snd_neg]
  ring

@[simp, grind =] theorem det2_smul_left (c : R) (u v : R × R) : det2 (c • u) v = c * det2 u v := by
  simp only [det2_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

@[simp, grind =] theorem det2_smul_right (c : R) (u v : R × R) : det2 u (c • v) = c * det2 u v := by
  simp only [det2_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The three-term Grassmann–Plücker identity
$\det_2(A, C) \det_2(B, D) = \det_2(A, B) \det_2(C, D) + \det_2(A, D) \det_2(B, C)$. -/
theorem plucker_identity (A B C D : R × R) :
    det2 A C * det2 B D = det2 A B * det2 C D + det2 A D * det2 B C := by
  simp only [det2_def]
  ring

/-- Consequence of `plucker_identity`: the two generic-position discriminants
$\Delta_1 = (\det_2(A, D) + \det_2(C, B))^2 - 4 \det_2(A, B) \det_2(C, D)$ and
$\Delta_2 = (\det_2(A, D) + \det_2(B, C))^2 - 4 \det_2(A, C) \det_2(B, D)$ coincide. -/
theorem plucker_discriminant_eq (A B C D : R × R) :
    (det2 A D + det2 C B) ^ 2 - 4 * det2 A B * det2 C D =
      (det2 A D + det2 B C) ^ 2 - 4 * det2 A C * det2 B D := by
  simp only [det2_def]
  ring

end Det2

section CastPoint

/-- Coordinatewise pushforward of a planar point along a ring homomorphism `f : R →+* S`. -/
def castPoint {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (p : R × R) : S × S :=
  (f p.1, f p.2)

theorem castPoint_def {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (p : R × R) :
    castPoint f p = (f p.1, f p.2) := rfl

@[simp, grind =] theorem castPoint_fst {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (p : R × R) :
    (castPoint f p).1 = f p.1 := rfl

@[simp, grind =] theorem castPoint_snd {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (p : R × R) :
    (castPoint f p).2 = f p.2 := rfl

@[simp] theorem castPoint_zero {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    castPoint f 0 = 0 :=
  Prod.ext (map_zero f) (map_zero f)

@[simp] theorem castPoint_add {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (p q : R × R) :
    castPoint f (p + q) = castPoint f p + castPoint f q :=
  Prod.ext (map_add f p.1 q.1) (map_add f p.2 q.2)

@[simp] theorem castPoint_sub {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (p q : R × R) :
    castPoint f (p - q) = castPoint f p - castPoint f q :=
  Prod.ext (map_sub f p.1 q.1) (map_sub f p.2 q.2)

@[simp] theorem castPoint_neg {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (p : R × R) :
    castPoint f (-p) = -castPoint f p :=
  Prod.ext (map_neg f p.1) (map_neg f p.2)

@[simp] theorem castPoint_id {R : Type*} [Ring R] (p : R × R) :
    castPoint (RingHom.id R) p = p := rfl

@[simp] theorem castPoint_comp {R S T : Type*} [Ring R] [Ring S] [Ring T]
    (g : S →+* T) (f : R →+* S) (p : R × R) :
    castPoint (g.comp f) p = castPoint g (castPoint f p) := rfl

/-- Injectivity of `castPoint f` when `f` is injective. -/
theorem castPoint_injective {R S : Type*} [Ring R] [Ring S] {f : R →+* S}
    (hf : Function.Injective f) : Function.Injective (castPoint f) := by
  intro p q hpq
  have h1 : f p.1 = f q.1 := congrArg Prod.fst hpq
  have h2 : f p.2 = f q.2 := congrArg Prod.snd hpq
  exact Prod.ext (hf h1) (hf h2)

@[simp, grind =] theorem det2_castPoint {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (u v : R × R) :
    det2 (castPoint f u) (castPoint f v) = f (det2 u v) := by
  simp [det2_def]

/-- Additive homomorphism embedding integer lattice points `ℤ × ℤ` into `ℝ × ℝ`. -/
def intPoint : ℤ × ℤ →+ ℝ × ℝ where
  toFun p := ((p.1 : ℝ), (p.2 : ℝ))
  map_zero' := by ext <;> simp
  map_add' p q := by ext <;> simp

theorem intPoint_def (p : ℤ × ℤ) : intPoint p = ((p.1 : ℝ), (p.2 : ℝ)) := rfl

@[simp, grind =] theorem intPoint_fst (p : ℤ × ℤ) : (intPoint p).1 = (p.1 : ℝ) := rfl

@[simp, grind =] theorem intPoint_snd (p : ℤ × ℤ) : (intPoint p).2 = (p.2 : ℝ) := rfl

/-- `intPoint` agrees with `castPoint (Int.castRingHom ℝ)`. -/
theorem castPoint_intCast (p : ℤ × ℤ) : castPoint (Int.castRingHom ℝ) p = intPoint p := rfl

/-- `intPoint` is injective. -/
theorem intPoint_injective : Function.Injective intPoint := by
  intro p q hpq
  have h1 : (p.1 : ℝ) = (q.1 : ℝ) := congrArg Prod.fst hpq
  have h2 : (p.2 : ℝ) = (q.2 : ℝ) := congrArg Prod.snd hpq
  exact Prod.ext (Int.cast_injective h1) (Int.cast_injective h2)

@[simp] theorem intPoint_inj {p q : ℤ × ℤ} : intPoint p = intPoint q ↔ p = q :=
  intPoint_injective.eq_iff

@[simp, grind =] theorem det2_intPoint (u v : ℤ × ℤ) :
    det2 (intPoint u) (intPoint v) = ((det2 u v : ℤ) : ℝ) := by
  simp [det2_def]

end CastPoint

/-! ### Parallelism and collinearity -/

section ParallelCommRing

variable {R : Type*} [CommRing R]

/-- Two planar vectors `u, v : R × R` are **parallel** if `det2 u v = 0`. -/
def AreParallel (u v : R × R) : Prop :=
  det2 u v = 0

theorem areParallel_def (u v : R × R) : AreParallel u v = (det2 u v = 0) := rfl

@[simp, grind =] theorem areParallel_iff {u v : R × R} : AreParallel u v ↔ det2 u v = 0 := Iff.rfl

/-- Symmetry of `AreParallel`. -/
theorem AreParallel.symm {u v : R × R} (h : AreParallel u v) : AreParallel v u := by
  rw [areParallel_iff, det2_swap, areParallel_iff.mp h, neg_zero]

/-- Commutativity equivalence for `AreParallel`. -/
theorem areParallel_comm {u v : R × R} : AreParallel u v ↔ AreParallel v u :=
  ⟨AreParallel.symm, AreParallel.symm⟩

/-- Every planar vector is parallel to itself. -/
theorem areParallel_self (u : R × R) : AreParallel u u :=
  det2_self u

/-- The zero vector is parallel on the left to every vector. -/
theorem areParallel_zero_left (v : R × R) : AreParallel 0 v :=
  det2_zero_left v

/-- Every vector is parallel on the right to the zero vector. -/
theorem areParallel_zero_right (u : R × R) : AreParallel u 0 :=
  det2_zero_right u

/-- The quadrilateral $ABDC$ has **non-parallel opposite sides** if neither the pair of sides
$AB, CD$ nor the pair of sides $AC, BD$ is parallel. -/
def HasNonParallelOppositeSides (A B C D : R × R) : Prop :=
  ¬ AreParallel (A - B) (C - D) ∧ ¬ AreParallel (A - C) (B - D)

theorem hasNonParallelOppositeSides_def (A B C D : R × R) :
    HasNonParallelOppositeSides A B C D =
      (¬ AreParallel (A - B) (C - D) ∧ ¬ AreParallel (A - C) (B - D)) := rfl

@[simp, grind =] theorem hasNonParallelOppositeSides_iff {A B C D : R × R} :
    HasNonParallelOppositeSides A B C D ↔
      det2 (A - B) (C - D) ≠ 0 ∧ det2 (A - C) (B - D) ≠ 0 := Iff.rfl

/-- Four points `A, B, C, D : R × R` satisfy the **four-point collinearity determinant condition**
if all three $2 \times 2$ minors of `{B - A, C - A, D - A}` vanish. -/
def AreCollinearFour (A B C D : R × R) : Prop :=
  det2 (B - A) (C - A) = 0 ∧ det2 (B - A) (D - A) = 0 ∧ det2 (C - A) (D - A) = 0

theorem areCollinearFour_def (A B C D : R × R) :
    AreCollinearFour A B C D =
      (det2 (B - A) (C - A) = 0 ∧ det2 (B - A) (D - A) = 0 ∧ det2 (C - A) (D - A) = 0) := rfl

@[simp, grind =] theorem areCollinearFour_iff {A B C D : R × R} :
    AreCollinearFour A B C D ↔
      det2 (B - A) (C - A) = 0 ∧ det2 (B - A) (D - A) = 0 ∧ det2 (C - A) (D - A) = 0 := Iff.rfl

end ParallelCommRing

/-- Non-parallelism of opposite sides is preserved by `intPoint`. -/
theorem hasNonParallelOppositeSides_intPoint_iff {A B C D : ℤ × ℤ} :
    HasNonParallelOppositeSides (intPoint A) (intPoint B) (intPoint C) (intPoint D) ↔
      HasNonParallelOppositeSides A B C D := by
  simp [← map_sub]

/-- Four-point collinearity is preserved by `intPoint`. -/
theorem areCollinearFour_intPoint_iff {A B C D : ℤ × ℤ} :
    AreCollinearFour (intPoint A) (intPoint B) (intPoint C) (intPoint D) ↔
      AreCollinearFour A B C D := by
  simp [← map_sub]

section ParallelField

variable {K : Type*} [Field K]

private lemma exists_smul_of_det2_eq_zero {u v : K × K} (hu : u ≠ 0) (hd : det2 u v = 0) :
    ∃ t : K, v = t • u := by
  rw [det2_def] at hd
  by_cases hu1 : u.1 ≠ 0
  · refine ⟨v.1 / u.1, Prod.ext ?_ ?_⟩
    · simp [div_mul_cancel₀ v.1 hu1]
    · simp only [Prod.smul_snd, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff hu1]
      linear_combination hd
  · push Not at hu1
    have hu2 : u.2 ≠ 0 := fun hu2 ↦ hu (Prod.ext hu1 hu2)
    refine ⟨v.2 / u.2, Prod.ext ?_ ?_⟩
    · simp only [Prod.smul_fst, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff hu2]
      linear_combination -hd
    · simp [div_mul_cancel₀ v.2 hu2]

/-- Over a field `K`, two vectors `u, v : K × K` are parallel if and only if `u = 0` or `v` is a
scalar multiple of `u`. -/
theorem areParallel_iff_eq_zero_or_exists_smul {u v : K × K} :
    AreParallel u v ↔ u = 0 ∨ ∃ t : K, v = t • u := by
  constructor
  · intro hp
    by_cases hu : u = 0
    · exact Or.inl hu
    · exact Or.inr (exists_smul_of_det2_eq_zero hu hp)
  · rintro (rfl | ⟨t, rfl⟩)
    · exact areParallel_zero_left v
    · simp

/-- Over a field `K`, `det2 u v ≠ 0` if and only if `![u, v]` is `K`-linearly independent. -/
theorem det2_ne_zero_iff_linearIndependent {u v : K × K} :
    det2 u v ≠ 0 ↔ LinearIndependent K ![u, v] := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hd g hg
    rw [Fin.sum_univ_two] at hg
    have h1 : g 0 * u.1 + g 1 * v.1 = 0 := by
      simpa [Prod.fst_add, Prod.smul_fst] using congrArg Prod.fst hg
    have h2 : g 0 * u.2 + g 1 * v.2 = 0 := by
      simpa [Prod.snd_add, Prod.smul_snd] using congrArg Prod.snd hg
    have hg0_mul : g 0 * det2 u v = 0 := by
      rw [det2_def]
      linear_combination v.2 * h1 - v.1 * h2
    have hg1_mul : g 1 * det2 u v = 0 := by
      rw [det2_def]
      linear_combination u.1 * h2 - u.2 * h1
    exact Fin.forall_fin_two.mpr
      ⟨(mul_eq_zero.mp hg0_mul).resolve_right hd, (mul_eq_zero.mp hg1_mul).resolve_right hd⟩
  · intro hli hd
    by_cases hu : u = 0
    · subst hu
      have h10 : (1 : K) = 0 := hli ![1, 0] (by simp [Fin.sum_univ_two]) 0
      exact one_ne_zero h10
    · rcases exists_smul_of_det2_eq_zero hu hd with ⟨t, rfl⟩
      have h10 : (-1 : K) = 0 := by
        refine hli ![t, -1] ?_ 1
        rw [Fin.sum_univ_two]
        ext <;> simp
      exact neg_ne_zero.mpr one_ne_zero h10

/-- Over a field `K`, `u` and `v` are parallel iff the subspace spanned by `{u, v}` has dimension
at most `1`. -/
theorem areParallel_iff_finrank_span_le_one {u v : K × K} :
    AreParallel u v ↔ Module.finrank K (Submodule.span K ({u, v} : Set (K × K))) ≤ 1 := by
  constructor
  · intro hp
    rcases areParallel_iff_eq_zero_or_exists_smul.mp hp with hu | ⟨t, rfl⟩
    · subst hu
      rw [Submodule.span_insert_zero]
      simpa using finrank_span_le_card (R := K) ({v} : Set (K × K))
    · have hle :
          Submodule.span K ({u, t • u} : Set (K × K)) ≤
            Submodule.span K ({u} : Set (K × K)) := by
        rw [Submodule.span_le]
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with hx | hx
        · rw [hx]
          exact Submodule.subset_span (Set.mem_singleton u)
        · rw [hx]
          exact Submodule.smul_mem _ t (Submodule.subset_span (Set.mem_singleton u))
      have h1 : Module.finrank K (Submodule.span K ({u} : Set (K × K))) ≤ 1 := by
        simpa using finrank_span_le_card (R := K) ({u} : Set (K × K))
      exact (Submodule.finrank_mono hle).trans h1
  · intro hle
    by_contra hnp
    rw [areParallel_iff] at hnp
    have hli : LinearIndependent K ![u, v] := det2_ne_zero_iff_linearIndependent.mp hnp
    have hrange : Set.range ![u, v] = ({u, v} : Set (K × K)) := by
      ext x
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      tauto
    have hfr : Module.finrank K (Submodule.span K ({u, v} : Set (K × K))) = 2 := by
      rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
    omega

/-- A subset `S ⊆ K × K` over a field `K` is **collinear** if all points of `S` lie on a common
affine line `{P + t • V | t : K}`. -/
def AreCollinearSet (S : Set (K × K)) : Prop :=
  ∃ P V : K × K, ∀ Q ∈ S, ∃ t : K, Q = P + t • V

theorem areCollinearSet_def (S : Set (K × K)) :
    AreCollinearSet S = ∃ P V : K × K, ∀ Q ∈ S, ∃ t : K, Q = P + t • V := rfl

theorem areCollinearSet_iff {S : Set (K × K)} :
    AreCollinearSet S ↔ ∃ P V : K × K, ∀ Q ∈ S, ∃ t : K, Q = P + t • V := Iff.rfl

/-- Over a field `K`, four points `A, B, C, D : K × K` lie on a common line if and only if
`AreCollinearFour A B C D` holds. -/
theorem areCollinearSet_four_iff (A B C D : K × K) :
    AreCollinearSet ({A, B, C, D} : Set (K × K)) ↔ AreCollinearFour A B C D := by
  constructor
  · rintro ⟨P, V, hS⟩
    obtain ⟨tA, rfl⟩ := hS A (by simp)
    obtain ⟨tB, rfl⟩ := hS B (by simp)
    obtain ⟨tC, rfl⟩ := hS C (by simp)
    obtain ⟨tD, rfl⟩ := hS D (by simp)
    have hBA : P + tB • V - (P + tA • V) = (tB - tA) • V := by ext <;> simp <;> ring
    have hCA : P + tC • V - (P + tA • V) = (tC - tA) • V := by ext <;> simp <;> ring
    have hDA : P + tD • V - (P + tA • V) = (tD - tA) • V := by ext <;> simp <;> ring
    simp [AreCollinearFour, hBA, hCA, hDA]
  · rintro ⟨hBC, hBD, hCD⟩
    by_cases hBA : B - A ≠ 0
    · obtain ⟨tC, htC⟩ := exists_smul_of_det2_eq_zero hBA hBC
      obtain ⟨tD, htD⟩ := exists_smul_of_det2_eq_zero hBA hBD
      refine ⟨A, B - A, ?_⟩
      rintro Q (rfl | rfl | rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨tC, eq_add_of_sub_eq' htC⟩
      · exact ⟨tD, eq_add_of_sub_eq' htD⟩
    · push Not at hBA
      have hBeq : B = A := sub_eq_zero.mp hBA
      by_cases hCA : C - A ≠ 0
      · obtain ⟨tD, htD⟩ := exists_smul_of_det2_eq_zero hCA hCD
        refine ⟨A, C - A, ?_⟩
        rintro Q (rfl | rfl | rfl | rfl)
        · exact ⟨0, by simp⟩
        · exact ⟨0, by simp [hBeq]⟩
        · exact ⟨1, by simp⟩
        · exact ⟨tD, eq_add_of_sub_eq' htD⟩
      · push Not at hCA
        have hCeq : C = A := sub_eq_zero.mp hCA
        refine ⟨A, D - A, ?_⟩
        rintro Q (rfl | rfl | rfl | rfl)
        · exact ⟨0, by simp⟩
        · exact ⟨0, by simp [hBeq]⟩
        · exact ⟨0, by simp [hCeq]⟩
        · exact ⟨1, by simp⟩

/-- Over a field `K`, `{0, A, B, C, D}` is collinear if and only if `det2 X Y = 0` for all
`X, Y ∈ {A, B, C, D}`. -/
theorem areCollinearSet_origin_four_iff (A B C D : K × K) :
    AreCollinearSet ({0, A, B, C, D} : Set (K × K)) ↔
      ∀ X ∈ ({A, B, C, D} : Set (K × K)), ∀ Y ∈ ({A, B, C, D} : Set (K × K)), det2 X Y = 0 := by
  constructor
  · rintro ⟨P, V, hS⟩ X hX Y hY
    obtain ⟨t₀, ht₀⟩ := hS 0 (by simp)
    obtain ⟨tX, rfl⟩ := hS X (Set.mem_insert_of_mem 0 hX)
    obtain ⟨tY, rfl⟩ := hS Y (Set.mem_insert_of_mem 0 hY)
    have hP : P = -(t₀ • V) := eq_neg_of_add_eq_zero_left ht₀.symm
    have hXV : -(t₀ • V) + tX • V = (tX - t₀) • V := by ext <;> simp <;> ring
    have hYV : -(t₀ • V) + tY • V = (tY - t₀) • V := by ext <;> simp <;> ring
    rw [hP, hXV, hYV, det2_smul_left, det2_smul_right, det2_self, mul_zero, mul_zero]
  · intro hdet
    by_cases hex : ∃ V ∈ ({A, B, C, D} : Set (K × K)), V ≠ 0
    · rcases hex with ⟨V, hVmem, hVne⟩
      refine ⟨0, V, fun Q hQ ↦ ?_⟩
      rcases Set.mem_insert_iff.mp hQ with rfl | hQ'
      · exact ⟨0, by simp⟩
      · obtain ⟨t, rfl⟩ := exists_smul_of_det2_eq_zero hVne (hdet V hVmem Q hQ')
        exact ⟨t, by simp⟩
    · push Not at hex
      refine ⟨0, 0, fun Q hQ ↦ ⟨0, ?_⟩⟩
      rcases Set.mem_insert_iff.mp hQ with rfl | hQ'
      · simp
      · simp [hex Q hQ']

/-- Over a field `K`, `{0, A, D}` is collinear if and only if `det2 A D = 0`. -/
theorem areCollinearSet_origin_pair_iff (A D : K × K) :
    AreCollinearSet ({0, A, D} : Set (K × K)) ↔ det2 A D = 0 := by
  have heq : ({0, A, D} : Set (K × K)) = {0, A, D, D, D} := by
    ext x
    simp
  rw [heq, areCollinearSet_origin_four_iff]
  constructor
  · intro h
    exact h A (by simp) D (by simp)
  · intro hAD X hX Y hY
    have hDA : det2 D A = 0 := by rw [det2_swap, hAD, neg_zero]
    rcases hX with rfl | rfl | rfl | rfl <;>
      rcases hY with rfl | rfl | rfl | rfl <;>
      simp [hAD, hDA]

/-- If `det2 A D = 0` over a field `K`, then the origin `0`, `A`, and `D` are collinear. -/
theorem areCollinearSet_origin_A_D_of_det2_eq_zero {A D : K × K} (hAD : det2 A D = 0) :
    AreCollinearSet ({0, A, D} : Set (K × K)) :=
  (areCollinearSet_origin_pair_iff A D).mpr hAD

end ParallelField

/-! ### Bilinear quadrilateral map and equivalent algebraic forms -/

section QuadEval

variable {R : Type*} [CommRing R]

/-- Bilinear quadrilateral map
$E(\alpha, \beta) = (1 - \alpha)((1 - \beta)A + \beta B) + \alpha((1 - \beta)C + \beta D)$
over an arbitrary commutative ring `R`. -/
def quadEvalRing (A B C D : R × R) (α β : R) : R × R :=
  ((1 - α) * ((1 - β) * A.1 + β * B.1) + α * ((1 - β) * C.1 + β * D.1),
    (1 - α) * ((1 - β) * A.2 + β * B.2) + α * ((1 - β) * C.2 + β * D.2))

theorem quadEvalRing_def (A B C D : R × R) (α β : R) :
    quadEvalRing A B C D α β =
      ((1 - α) * ((1 - β) * A.1 + β * B.1) + α * ((1 - β) * C.1 + β * D.1),
        (1 - α) * ((1 - β) * A.2 + β * B.2) + α * ((1 - β) * C.2 + β * D.2)) := rfl

@[simp, grind =] theorem quadEvalRing_fst (A B C D : R × R) (α β : R) :
    (quadEvalRing A B C D α β).1 =
      (1 - α) * ((1 - β) * A.1 + β * B.1) + α * ((1 - β) * C.1 + β * D.1) := rfl

@[simp, grind =] theorem quadEvalRing_snd (A B C D : R × R) (α β : R) :
    (quadEvalRing A B C D α β).2 =
      (1 - α) * ((1 - β) * A.2 + β * B.2) + α * ((1 - β) * C.2 + β * D.2) := rfl

@[simp, grind =] theorem quadEvalRing_castPoint {S : Type*} [CommRing S] (f : R →+* S)
    (A B C D : R × R) (α β : R) :
    quadEvalRing (castPoint f A) (castPoint f B) (castPoint f C) (castPoint f D) (f α) (f β) =
      castPoint f (quadEvalRing A B C D α β) := by
  ext <;> simp

/-- Module-action formulation of `quadEvalRing` with $\alpha$ outside $\beta$. -/
theorem quadEvalRing_eq_alpha_outer (A B C D : R × R) (α β : R) :
    quadEvalRing A B C D α β =
      (1 - α) • ((1 - β) • A + β • B) + α • ((1 - β) • C + β • D) := by
  ext <;> simp <;> ring

/-- Outer-$\beta$ formulation
$E(\alpha, \beta) = (1 - \beta)((1 - \alpha)A + \alpha C) + \beta((1 - \alpha)B + \alpha D)$. -/
theorem quadEvalRing_eq_beta_outer (A B C D : R × R) (α β : R) :
    quadEvalRing A B C D α β =
      (1 - β) • ((1 - α) • A + α • C) + β • ((1 - α) • B + α • D) := by
  ext <;> simp <;> ring

/-- Expanded bilinear polynomial form
$E(\alpha, \beta) = A + \alpha(C - A) + \beta(B - A) + \alpha\beta(A - B - C + D)$. -/
theorem quadEvalRing_eq_bilinear (A B C D : R × R) (α β : R) :
    quadEvalRing A B C D α β =
      A + α • (C - A) + β • (B - A) + (α * β) • (A - B - C + D) := by
  ext <;> simp <;> ring

/-- Four-point $(P, Q, R, S)$ characterization of solutions to $E(\alpha, \beta) = (0, 0)$, where
$P = (1 - \alpha)A + \alpha C$, $Q = (1 - \alpha)B + \alpha D$,
$R = (1 - \beta)A + \beta B$, and $S = (1 - \beta)C + \beta D$. -/
theorem quadEvalRing_eq_zero_iff_pqrs (A B C D : R × R) (α β : R) :
    quadEvalRing A B C D α β = (0, 0) ↔
      (1 - β) • ((1 - α) • A + α • C) + β • ((1 - α) • B + α • D) = (0, 0) ∧
        (1 - α) • ((1 - β) • A + β • B) + α • ((1 - β) • C + β • D) = (0, 0) := by
  rw [← quadEvalRing_eq_beta_outer, ← quadEvalRing_eq_alpha_outer, and_self]

/-- Swapping $(\alpha, \beta) \leftrightarrow (\beta, \alpha)$ and $B \leftrightarrow C$ leaves
`quadEvalRing` invariant. -/
theorem quadEvalRing_swap (A B C D : R × R) (α β : R) :
    quadEvalRing A C B D β α = quadEvalRing A B C D α β := by
  ext <;> simp <;> ring

/-- Replacing $\alpha \mapsto 1 - \alpha$ while swapping $(A, B) \leftrightarrow (C, D)$ leaves
`quadEvalRing` invariant. -/
theorem quadEvalRing_one_sub_left (A B C D : R × R) (α β : R) :
    quadEvalRing C D A B (1 - α) β = quadEvalRing A B C D α β := by
  ext <;> simp <;> ring

/-- When all four vertices coincide with `A`, `quadEvalRing A A A A α β = A` for all `α, β`. -/
@[simp] theorem quadEvalRing_const (A : R × R) (α β : R) :
    quadEvalRing A A A A α β = A := by
  ext <;> simp <;> ring

end QuadEval

/-- Real bilinear quadrilateral map
$E(\alpha, \beta) = (1 - \alpha)((1 - \beta)A + \beta B) + \alpha((1 - \beta)C + \beta D)$
in $\mathbb{R} \times \mathbb{R}$. -/
def quadEval (A B C D : ℝ × ℝ) (α β : ℝ) : ℝ × ℝ :=
  (1 - α) • ((1 - β) • A + β • B) + α • ((1 - β) • C + β • D)

theorem quadEval_def (A B C D : ℝ × ℝ) (α β : ℝ) :
    quadEval A B C D α β =
      (1 - α) • ((1 - β) • A + β • B) + α • ((1 - β) • C + β • D) := rfl

/-- `quadEval` agrees with `quadEvalRing` over `ℝ`. -/
@[grind =] theorem quadEval_eq_quadEvalRing (A B C D : ℝ × ℝ) (α β : ℝ) :
    quadEval A B C D α β = quadEvalRing A B C D α β :=
  (quadEvalRing_eq_alpha_outer A B C D α β).symm

@[simp, grind =] theorem quadEval_fst (A B C D : ℝ × ℝ) (α β : ℝ) :
    (quadEval A B C D α β).1 =
      (1 - α) * ((1 - β) * A.1 + β * B.1) + α * ((1 - β) * C.1 + β * D.1) := rfl

@[simp, grind =] theorem quadEval_snd (A B C D : ℝ × ℝ) (α β : ℝ) :
    (quadEval A B C D α β).2 =
      (1 - α) * ((1 - β) * A.2 + β * B.2) + α * ((1 - β) * C.2 + β * D.2) := rfl

/-- Outer-$\beta$ formulation of `quadEval` in $\mathbb{R} \times \mathbb{R}$. -/
theorem quadEval_eq_beta_outer (A B C D : ℝ × ℝ) (α β : ℝ) :
    quadEval A B C D α β =
      (1 - β) • ((1 - α) • A + α • C) + β • ((1 - α) • B + α • D) := by
  rw [quadEval_eq_quadEvalRing, quadEvalRing_eq_beta_outer]

/-- Expanded bilinear polynomial form of `quadEval` in $\mathbb{R} \times \mathbb{R}$. -/
theorem quadEval_eq_bilinear (A B C D : ℝ × ℝ) (α β : ℝ) :
    quadEval A B C D α β =
      A + α • (C - A) + β • (B - A) + (α * β) • (A - B - C + D) := by
  rw [quadEval_eq_quadEvalRing, quadEvalRing_eq_bilinear]

/-- Four-point $(P, Q, R, S)$ characterization of `quadEval A B C D α β = (0, 0)`. -/
theorem quadEval_eq_zero_iff_pqrs (A B C D : ℝ × ℝ) (α β : ℝ) :
    quadEval A B C D α β = (0, 0) ↔
      (1 - β) • ((1 - α) • A + α • C) + β • ((1 - α) • B + α • D) = (0, 0) ∧
        (1 - α) • ((1 - β) • A + β • B) + α • ((1 - β) • C + β • D) = (0, 0) := by
  rw [quadEval_eq_quadEvalRing, quadEvalRing_eq_zero_iff_pqrs]

/-! ### Determinant conditions, quadratic equations, irrationality, and signed area -/

/-- Over any commutative ring without zero divisors, if `quadEvalRing A B C D α β = (0, 0)`,
`det2 A D = 0`, and `det2 B D = -det2 C D ≠ 0`, then `α = β` and `α` satisfies the coordinatewise
quadratic equations $(A_i - B_i - C_i + D_i)\alpha^2 + (B_i + C_i - 2 A_i)\alpha + A_i = 0$ for
both coordinates. -/
theorem eq_and_quad_of_det_conditions {R : Type*} [CommRing R] [NoZeroDivisors R]
    {A B C D : R × R} {α β : R}
    (hsol : quadEvalRing A B C D α β = (0, 0))
    (hAD : det2 A D = 0) (hBC : det2 B D = -det2 C D) (hBD : det2 B D ≠ 0) :
    α = β ∧
      (A.1 - B.1 - C.1 + D.1) * α ^ 2 + (B.1 + C.1 - 2 * A.1) * α + A.1 = 0 ∧
      (A.2 - B.2 - C.2 + D.2) * α ^ 2 + (B.2 + C.2 - 2 * A.2) * α + A.2 = 0 := by
  have hsol1 : (1 - α) * ((1 - β) * A.1 + β * B.1) + α * ((1 - β) * C.1 + β * D.1) = 0 :=
    congrArg Prod.fst hsol
  have hsol2 : (1 - α) * ((1 - β) * A.2 + β * B.2) + α * ((1 - β) * C.2 + β * D.2) = 0 :=
    congrArg Prod.snd hsol
  simp only [det2_def] at hAD hBC
  have hmul : (β - α) * det2 B D = 0 := by
    rw [det2_def]
    linear_combination D.2 * hsol1 - D.1 * hsol2 - (1 - α) * (1 - β) * hAD - α * (1 - β) * hBC
  have hab : α = β := (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hBD)).symm
  subst hab
  refine ⟨rfl, ?_, ?_⟩
  · linear_combination hsol1
  · linear_combination hsol2

/-- Complex specialization: if `α, β : ℂ` solve the bilinear quadrilateral equation for real points
`A, B, C, D : ℝ × ℝ` satisfying `det2 A D = 0` and `det2 B D = -det2 C D ≠ 0`, then `α = β` and
`α` satisfies both coordinatewise quadratic equations. -/
theorem det_conditions_implies_alpha_eq_beta_complex {A B C D : ℝ × ℝ} {α β : ℂ}
    (hsol : quadEvalRing (castPoint Complex.ofRealHom A) (castPoint Complex.ofRealHom B)
      (castPoint Complex.ofRealHom C) (castPoint Complex.ofRealHom D) α β = (0, 0))
    (hAD : det2 A D = 0) (hBC : det2 B D = -det2 C D) (hBD : det2 B D ≠ 0) :
    α = β ∧
      ((A.1 - B.1 - C.1 + D.1 : ℝ) : ℂ) * α ^ 2 +
        ((B.1 + C.1 - 2 * A.1 : ℝ) : ℂ) * α + (A.1 : ℂ) = 0 ∧
      ((A.2 - B.2 - C.2 + D.2 : ℝ) : ℂ) * α ^ 2 +
        ((B.2 + C.2 - 2 * A.2 : ℝ) : ℂ) * α + (A.2 : ℂ) = 0 := by
  have hAD' : det2 (castPoint Complex.ofRealHom A) (castPoint Complex.ofRealHom D) = 0 := by
    simp [hAD]
  have hBC' : det2 (castPoint Complex.ofRealHom B) (castPoint Complex.ofRealHom D) =
      -det2 (castPoint Complex.ofRealHom C) (castPoint Complex.ofRealHom D) := by
    simp [hBC]
  have hBD' : det2 (castPoint Complex.ofRealHom B) (castPoint Complex.ofRealHom D) ≠ 0 := by
    simpa using hBD
  rcases eq_and_quad_of_det_conditions hsol hAD' hBC' hBD' with ⟨hab, hq1, hq2⟩
  exact ⟨hab, by simpa using hq1, by simpa using hq2⟩

/-- Discriminant simplification identity
$(b + c - 2a)^2 - 4(a - b - c + d)a = (b + c)^2 - 4ad$ over any commutative ring. -/
theorem quad_discriminant_eq {R : Type*} [CommRing R] (a b c d : R) :
    (b + c - 2 * a) ^ 2 - 4 * (a - b - c + d) * a = (b + c) ^ 2 - 4 * a * d := by
  ring

/-- If $(b + c)^2 - 4ad$ is not a square in $\mathbb{Z}$, then the leading quadratic coefficient
$a - b - c + d$ is nonzero. -/
theorem quad_lead_ne_zero_of_not_isSquare {a b c d : ℤ}
    (hnsq : ¬ IsSquare ((b + c) ^ 2 - 4 * a * d)) : a - b - c + d ≠ 0 := by
  intro hlead
  have hbc : b + c = a + d := by omega
  refine hnsq ⟨a - d, ?_⟩
  rw [hbc]
  ring

/-- Over $\mathbb{Q}$, the quadratic equation
$(a - b - c + d) q^2 + (b + c - 2a) q + a = 0$ with integer parameters $a, b, c, d \in \mathbb{Z}$
has no rational root whenever $(b + c)^2 - 4ad$ is not a square in $\mathbb{Z}$. -/
theorem not_exists_rat_quad_eq_zero {a b c d : ℤ}
    (hnsq : ¬ IsSquare ((b + c) ^ 2 - 4 * a * d)) :
    ¬ ∃ q : ℚ,
      ((a - b - c + d : ℤ) : ℚ) * q ^ 2 + ((b + c - 2 * a : ℤ) : ℚ) * q + (a : ℚ) = 0 := by
  rintro ⟨q, hq⟩
  have hsq_rat : IsSquare ((((b + c) ^ 2 - 4 * a * d : ℤ) : ℚ)) := by
    refine ⟨2 * ((a - b - c + d : ℤ) : ℚ) * q + ((b + c - 2 * a : ℤ) : ℚ), ?_⟩
    push_cast at hq ⊢
    linear_combination -4 * (a - b - c + d : ℚ) * hq
  exact hnsq (Rat.isSquare_intCast_iff.mp hsq_rat)

/-- Any real root $\alpha \in \mathbb{R}$ of
$(a - b - c + d)\alpha^2 + (b + c - 2a)\alpha + a = 0$ with integer parameters $a, b, c, d$ whose
discriminant $\Delta = (b + c)^2 - 4ad > 0$ is not a square in $\mathbb{Z}$ is irrational. -/
theorem irrational_of_int_quad_eq_zero {a b c d : ℤ} {α : ℝ}
    (hpos : 0 < (b + c) ^ 2 - 4 * a * d)
    (hnsq : ¬ IsSquare ((b + c) ^ 2 - 4 * a * d))
    (hroot : ((a - b - c + d : ℤ) : ℝ) * α ^ 2 + ((b + c - 2 * a : ℤ) : ℝ) * α + (a : ℝ) = 0) :
    Irrational α := by
  let Δ : ℤ := (b + c) ^ 2 - 4 * a * d
  have hΔ_nn : (0 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hpos.le
  have hΔ_irr : Irrational (√(Δ : ℝ)) :=
    (irrational_sqrt_intCast_iff_of_nonneg hpos.le).mpr hnsq
  have hsq : (2 * ((a - b - c + d : ℝ)) * α + ((b + c - 2 * a : ℝ))) ^ 2 = (√(Δ : ℝ)) ^ 2 := by
    rw [Real.sq_sqrt hΔ_nn]
    dsimp [Δ]
    push_cast at hroot ⊢
    linear_combination 4 * (a - b - c + d : ℝ) * hroot
  rintro ⟨q, rfl⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hlin | hlin
  · exact hΔ_irr ⟨2 * (a - b - c + d : ℚ) * q + (b + c - 2 * a : ℚ), by
      push_cast
      linarith⟩
  · exact hΔ_irr ⟨-(2 * (a - b - c + d : ℚ) * q + (b + c - 2 * a : ℚ)), by
      push_cast
      linarith⟩

/-- Signed shoelace area of the planar quadrilateral with consecutive vertices `P, Q, R, S`. -/
noncomputable def quadSignedArea (P Q R S : ℝ × ℝ) : ℝ :=
  (det2 P Q + det2 Q R + det2 R S + det2 S P) / 2

theorem quadSignedArea_def (P Q R S : ℝ × ℝ) :
    quadSignedArea P Q R S = (det2 P Q + det2 Q R + det2 R S + det2 S P) / 2 := rfl

/-- Diagonal cross-product formula for the signed area of a planar quadrilateral. -/
theorem quadSignedArea_eq_half_det2_diagonals (P Q R S : ℝ × ℝ) :
    quadSignedArea P Q R S = det2 (R - P) (S - Q) / 2 := by
  simp only [quadSignedArea_def, det2_def, Prod.fst_sub, Prod.snd_sub]
  ring

/-- When `det2 B D = -det2 C D`, the quadrilateral `OBDC` with `O = (0, 0)` has signed area equal
to `det2 B D` (and `-det2 C D`). -/
theorem quadSignedArea_origin_of_det2_eq_neg {B C D : ℝ × ℝ} (hBC : det2 B D = -det2 C D) :
    quadSignedArea 0 B D C = det2 B D := by
  rw [quadSignedArea_def, det2_zero_left, det2_zero_right, det2_swap C D]
  linarith

/-- On the generic-position Ammann quadrilateral
`A = (1, 0), B = (0, 1), C = (1, -1), D = (-1, 0)`, opposite sides are non-parallel, the
Grassmann–Plücker identity `det2 A C * det2 B D = det2 A B * det2 C D + det2 A D * det2 B C` holds,
and `det2 A D * det2 B C ≠ det2 A B * det2 C D + det2 A C * det2 B D`. -/
theorem not_plucker_printed_sign_ammann :
    let A : ℝ × ℝ := (1, 0)
    let B : ℝ × ℝ := (0, 1)
    let C : ℝ × ℝ := (1, -1)
    let D : ℝ × ℝ := (-1, 0)
    HasNonParallelOppositeSides A B C D ∧
      det2 A C * det2 B D = det2 A B * det2 C D + det2 A D * det2 B C ∧
      det2 A D * det2 B C ≠ det2 A B * det2 C D + det2 A C * det2 B D := by
  norm_num [HasNonParallelOppositeSides, AreParallel, Prod.sub_def]

end Papers.arxiv_2606_24693
