module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuntal Banerjee, Anubrato Bhattacharyya,
   Krishnendu Gongopadhyay, Subhamoy Mondal, "Reversibility and symmetry of affine toral
   automorphisms", arXiv:2601.15827 (v2), https://arxiv.org/abs/2601.15827. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2601_15827.Preliminaries

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Papers.arxiv_2601_15827.ToralCovering

/-!
# Conjugacy Classes in a Linear Conjugacy Fiber of `AffTorus`

This module formalizes the `GL (Fin 2) ℤ`-conjugacy fiber dichotomy from Section 5 of
*Reversibility and symmetry of affine toral automorphisms* (`arXiv:2601.15827v2`) in Lean with
standard Lean axioms:

- For `A : GL (Fin 2) ℤ`, `linearConjFiber A` is the set of affine maps `(B, b) : AffTorus`
  with `B` conjugate to `A` in `GL (Fin 2) ℤ`, and `linearConjFiberClasses A` is its image in
  `ConjClasses AffTorus`.
- When `(A.val - 1).det ≠ 0` (`1` is not an eigenvalue of `A`), `linearConjFiberClasses A` is
  the singleton `{ConjClasses.mk (mkAff A 0)}` (and hence finite).
- When `(A.val - 1).det = 0` (`1` is an eigenvalue of `A`), `linearConjFiberClasses A` is
  uncountable.

## Main definitions

* `Papers.arxiv_2601_15827.linearConjFiber`: Elements of `AffTorus` whose linear part is
  conjugate to `A` in `GL (Fin 2) ℤ`.
* `Papers.arxiv_2601_15827.linearConjFiberClasses`: Conjugacy classes in `AffTorus` lying in
  `linearConjFiber A`.

## Main results

* `Papers.arxiv_2601_15827.linearConjFiberClasses_eq_singleton_of_det_sub_one_ne_zero`,
  `Papers.arxiv_2601_15827.linearConjFiberClasses_finite_of_det_sub_one_ne_zero`,
  `Papers.arxiv_2601_15827.linearConjFiberClasses_uncountable_of_det_sub_one_eq_zero`,
  `Papers.arxiv_2601_15827.linearConjFiberClasses_finite_iff_det_sub_one_ne_zero`,
  `Papers.arxiv_2601_15827.linearConjFiberClasses_countable_iff_det_sub_one_ne_zero`,
  `Papers.arxiv_2601_15827.linearConjFiberClasses_dichotomy`

## Source correspondence

Citing `main.tex` (`arXiv:2601.15827v2`, Section 5):
- `\label{sim}`, `\label{orbit counting}`: `linearConjFiber`, `linearConjFiberClasses`,
  `linearConjFiberClasses_eq_singleton_of_det_sub_one_ne_zero`,
  `linearConjFiberClasses_uncountable_of_det_sub_one_eq_zero`, `linearConjFiberClasses_dichotomy`.

## Formalization Notes

- In `Definition \ref{sim}` (`main.tex:698-706`), similarity is stated via conjugation by
  $(C, \overline{c})$ with $C \in \mathrm{GL}(2, \mathbb{R})$ on $\mathbb{T}^2$, which does not
  preserve $\mathbb{Z}^2$; the proof of `Theorem \ref{orbit counting}` (`main.tex:735-743`)
  defines lift-similarity in $\mathrm{GL}(2, \mathbb{R}) \ltimes \mathbb{R}^2$ (formalized in
  `LiftSimilarity.lean`), while `linearConjFiberClasses` here formalizes the
  $\mathrm{GL}(2, \mathbb{Z})$-conjugacy fiber dichotomy.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2601_15827

/-! ### Section 5: Conjugacy Classes in a Linear Conjugacy Fiber -/

private lemma real_not_countable : ¬ Countable ℝ := by
  intro hR
  have : Countable ℝ := hR
  obtain ⟨f, hf⟩ := exists_surjective_nat ℝ
  let step : ℝ → ℝ × ℝ → ℝ × ℝ := fun x p ↦
    if x ≤ (p.1 + p.2) / 2 then ((p.1 + 2 * p.2) / 3, p.2) else (p.1, (2 * p.1 + p.2) / 3)
  let ab : ℕ → ℝ × ℝ := Nat.rec (0, 1) (fun n p ↦ step (f n) p)
  have hlt : ∀ n, (ab n).1 < (ab n).2 := by
    intro n
    induction n with
    | zero => simp [ab]
    | succ n ih =>
        change (step (f n) (ab n)).1 < (step (f n) (ab n)).2
        dsimp only [step]
        split_ifs <;> linarith
  have hfst : ∀ n, (ab n).1 ≤ (ab (n + 1)).1 := by
    intro n
    change (ab n).1 ≤ (step (f n) (ab n)).1
    dsimp only [step]
    split_ifs <;> linarith [hlt n]
  have hsnd : ∀ n, (ab (n + 1)).2 ≤ (ab n).2 := by
    intro n
    change (step (f n) (ab n)).2 ≤ (ab n).2
    dsimp only [step]
    split_ifs <;> linarith [hlt n]
  have hmono : Monotone (fun n ↦ (ab n).1) := monotone_nat_of_le_succ hfst
  have hanti : Antitone (fun n ↦ (ab n).2) := antitone_nat_of_succ_le hsnd
  have hcross : ∀ m n, (ab m).1 ≤ (ab n).2 := fun m n ↦
    (hmono (le_max_left m n)).trans ((hlt (max m n)).le.trans (hanti (le_max_right m n)))
  let S : Set ℝ := Set.range (fun n ↦ (ab n).1)
  have hNE : S.Nonempty := ⟨(ab 0).1, 0, rfl⟩
  have hBdd : BddAbove S := ⟨(ab 0).2, by rintro _ ⟨m, rfl⟩; exact hcross m 0⟩
  let x : ℝ := sSup S
  have hx_ge : ∀ n, (ab n).1 ≤ x := fun n ↦ le_csSup hBdd ⟨n, rfl⟩
  have hx_le : ∀ n, x ≤ (ab n).2 := fun n ↦
    csSup_le hNE (by rintro _ ⟨m, rfl⟩; exact hcross m n)
  obtain ⟨n, hn⟩ := hf x
  have hx1 := hx_ge (n + 1)
  have hx2 := hx_le (n + 1)
  change (step (f n) (ab n)).1 ≤ x at hx1
  change x ≤ (step (f n) (ab n)).2 at hx2
  dsimp only [step] at hx1 hx2
  split_ifs at hx1 hx2 with h
  · linarith [hlt n]
  · linarith [hlt n]

private lemma unitAddCircle_not_countable : ¬ Countable UnitAddCircle := by
  intro hcount
  let f : Set.Ico (0 : ℝ) 1 → UnitAddCircle := fun x ↦ (x.1 : UnitAddCircle)
  have hf_inj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    have hx : x.1 ∈ Set.Ico (0 : ℝ) (0 + 1) := by rw [zero_add]; exact x.2
    have hy : y.1 ∈ Set.Ico (0 : ℝ) (0 + 1) := by rw [zero_add]; exact y.2
    exact AddCircle.injOn_coe_Ico (p := 1) 0 hx hy hxy
  have hIco_count : Countable (Set.Ico (0 : ℝ) 1) := hf_inj.countable
  let g : Set.Ico (0 : ℝ) 1 × ℤ → ℝ := fun p ↦ p.1.1 + (p.2 : ℝ)
  have hg_surj : Function.Surjective g := fun x ↦
    ⟨(⟨Int.fract x, Int.fract_nonneg x, Int.fract_lt_one x⟩, ⌊x⌋), Int.fract_add_floor x⟩
  have hR_count : Countable ℝ := hg_surj.countable
  exact real_not_countable hR_count

/-- The subset of `AffTorus` consisting of affine toral automorphisms whose linear part is
conjugate in `GL (Fin 2) ℤ` to `A`. -/
@[expose] def linearConjFiber (A : GL (Fin 2) ℤ) : Set AffTorus :=
  { g : AffTorus | IsConj A g.right }

/-- Definitional unfolding of `linearConjFiber`. -/
theorem linearConjFiber_def (A : GL (Fin 2) ℤ) :
    linearConjFiber A = { g : AffTorus | IsConj A g.right } :=
  rfl

/-- Membership criterion for `linearConjFiber A`. -/
@[simp, grind =]
theorem mem_linearConjFiber_iff (A : GL (Fin 2) ℤ) (g : AffTorus) :
    g ∈ linearConjFiber A ↔ IsConj A g.right :=
  Iff.rfl

/-- The set of conjugacy classes in `AffTorus` lying in the linear conjugacy fiber of `A`. -/
@[expose] def linearConjFiberClasses (A : GL (Fin 2) ℤ) : Set (ConjClasses AffTorus) :=
  { c | ∃ g ∈ linearConjFiber A, c = ConjClasses.mk g }

/-- Definitional unfolding of `linearConjFiberClasses`. -/
theorem linearConjFiberClasses_def (A : GL (Fin 2) ℤ) :
    linearConjFiberClasses A = { c | ∃ g ∈ linearConjFiber A, c = ConjClasses.mk g } :=
  rfl

/-- Membership criterion for `linearConjFiberClasses A`. -/
@[simp, grind =]
theorem mem_linearConjFiberClasses_iff (A : GL (Fin 2) ℤ) (c : ConjClasses AffTorus) :
    c ∈ linearConjFiberClasses A ↔ ∃ g ∈ linearConjFiber A, c = ConjClasses.mk g :=
  Iff.rfl

/-- When `1` is not an eigenvalue of `A : GL (Fin 2) ℤ` (`(A.val - 1).det ≠ 0`), every element of
`linearConjFiber A` is conjugate in `AffTorus` to `mkAff A 0`, so `linearConjFiberClasses A` is a
singleton. -/
theorem linearConjFiberClasses_eq_singleton_of_det_sub_one_ne_zero {A : GL (Fin 2) ℤ}
    (hdet : (A.val - 1).det ≠ 0) :
    linearConjFiberClasses A = {ConjClasses.mk (mkAff A 0)} := by
  ext c
  rw [mem_linearConjFiberClasses_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    rw [mem_linearConjFiber_iff] at hg
    obtain ⟨C, hC⟩ := isConj_iff.mp hg
    have hCg : C⁻¹ * g.right * C = A := by
      rw [← hC]
      group
    let g₁ : AffTorus := (mkAff C 0)⁻¹ * g * mkAff C 0
    have hg₁_eq : g₁ = mkAff A (matAct C⁻¹.val (affTrans g)) := by
      have hg_mk : g = mkAff g.right (affTrans g) := (mkAff_affLinear_affTrans g).symm
      dsimp only [g₁]
      nth_rw 1 [hg_mk]
      rw [inv_conj_mkAff, hCg, matAct_map_zero, zero_add, matAct_map_zero, sub_zero]
    let a' : Torus2 := matAct C⁻¹.val (affTrans g)
    obtain ⟨r, hr⟩ := matAct_surjective hdet (-a')
    have hr_sub : -(matAct A.val r) + r = a' := by
      rw [matAct_sub_matrix, matAct_one] at hr
      calc -(matAct A.val r) + r = -(matAct A.val r - r) := by abel
        _ = -(-a') := by rw [hr]
        _ = a' := neg_neg a'
    have hconj1 : mkAff 1 r * mkAff A 0 * (mkAff 1 r)⁻¹ = mkAff A a' := by
      rw [conj_mkAff, one_mul, inv_one, mul_one, matAct_map_zero, add_zero, hr_sub]
    have hconj_g₁ : IsConj g g₁ := isConj_iff.mpr ⟨(mkAff C 0)⁻¹, by simp [g₁, mul_assoc]⟩
    have hconj_a' : IsConj (mkAff A 0) g₁ :=
      isConj_iff.mpr ⟨mkAff 1 r, by rw [hg₁_eq]; exact hconj1⟩
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr (hconj_g₁.trans hconj_a'.symm)
  · rintro rfl
    exact ⟨mkAff A 0, IsConj.refl A, rfl⟩

/-- When `(A.val - 1).det ≠ 0`, `linearConjFiberClasses A` is finite. -/
theorem linearConjFiberClasses_finite_of_det_sub_one_ne_zero {A : GL (Fin 2) ℤ}
    (hdet : (A.val - 1).det ≠ 0) :
    (linearConjFiberClasses A).Finite := by
  rw [linearConjFiberClasses_eq_singleton_of_det_sub_one_ne_zero hdet]
  exact Set.finite_singleton _

/-- When `1` is an eigenvalue of `A : GL (Fin 2) ℤ` (`(A.val - 1).det = 0`),
`linearConjFiberClasses A` is uncountable. -/
theorem linearConjFiberClasses_uncountable_of_det_sub_one_eq_zero {A : GL (Fin 2) ℤ}
    (hdet : (A.val - 1).det = 0) :
    ¬ (linearConjFiberClasses A).Countable := by
  intro hcount
  have hMdet : ((1 - A.val)ᵀ).det = 0 := by
    rw [Matrix.det_transpose, show (1 - A.val : Matrix (Fin 2) (Fin 2) ℤ) = -(A.val - 1) by abel,
      Matrix.det_neg, Fintype.card_fin, hdet, mul_zero]
  obtain ⟨u, hu_ne, hu_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMdet
  let φ : Torus2 →+ UnitAddCircle :=
    { toFun := fun x ↦ u 0 • x 0 + u 1 • x 1
      map_zero' := by simp
      map_add' := fun x y ↦ by
        simp only [Pi.add_apply, smul_add]
        abel }
  have hφ_surj : Function.Surjective φ := by
    intro y
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
    have hu01 : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hu_ne
      ext i
      fin_cases i <;> [exact h.1; exact h.2]
    rcases hu01 with hu0 | hu1
    · have hu0r : (u 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hu0
      refine ⟨![((t / (u 0 : ℝ) : ℝ) : UnitAddCircle), 0], ?_⟩
      change u 0 • ((t / (u 0 : ℝ) : ℝ) : UnitAddCircle) + u 1 • (0 : UnitAddCircle) = _
      rw [smul_zero, add_zero, ← AddCircle.coe_zsmul, zsmul_eq_mul, mul_div_cancel₀ t hu0r]
    · have hu1r : (u 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hu1
      refine ⟨![0, ((t / (u 1 : ℝ) : ℝ) : UnitAddCircle)], ?_⟩
      change u 0 • (0 : UnitAddCircle) + u 1 • ((t / (u 1 : ℝ) : ℝ) : UnitAddCircle) = _
      rw [smul_zero, zero_add, ← AddCircle.coe_zsmul, zsmul_eq_mul, mul_div_cancel₀ t hu1r]
  have hφ_vanish : ∀ b : Torus2, φ (matAct (1 - A.val) b) = 0 := by
    intro b
    have h0 : (1 - A.val) 0 0 * u 0 + (1 - A.val) 1 0 * u 1 = 0 := by
      have hm := congrFun hu_mul 0
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using hm
    have h1 : (1 - A.val) 0 1 * u 0 + (1 - A.val) 1 1 * u 1 = 0 := by
      have hm := congrFun hu_mul 1
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using hm
    have hcalc : φ (matAct (1 - A.val) b) =
        ((1 - A.val) 0 0 * u 0 + (1 - A.val) 1 0 * u 1) • b 0 +
          ((1 - A.val) 0 1 * u 0 + (1 - A.val) 1 1 * u 1) • b 1 := by
      simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, matAct_apply, Fin.sum_univ_two,
        smul_add, add_zsmul, ← mul_zsmul]
      rw [mul_comm (u 0), mul_comm (u 1), mul_comm (u 0), mul_comm (u 1)]
      abel
    rw [hcalc, h0, h1, zero_zsmul, zero_zsmul, add_zero]
  have hconj_φ : ∀ {a₁ a₂ : Torus2},
      ConjClasses.mk (mkAff A a₁) = ConjClasses.mk (mkAff A a₂) →
        ∃ B : GL (Fin 2) ℤ, φ a₂ = φ (matAct B.val a₁) := by
    intro a₁ a₂ hmk
    obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hmk)
    let B := affLinear g
    let r := affTrans g
    have hconj : mkAff B r * mkAff A a₁ * (mkAff B r)⁻¹ = mkAff A a₂ := by
      rwa [mkAff_affLinear_affTrans]
    rw [conj_mkAff] at hconj
    have hBAB : B * A * B⁻¹ = A := congrArg affLinear hconj
    have ha₂ : -(matAct (B * A * B⁻¹).val r) + matAct B.val a₁ + r = a₂ :=
      congrArg affTrans hconj
    rw [hBAB] at ha₂
    have ha₂' : a₂ = matAct (1 - A.val) r + matAct B.val a₁ := by
      rw [← ha₂, matAct_sub_matrix, matAct_one]
      abel
    refine ⟨B, ?_⟩
    rw [ha₂', map_add, hφ_vanish r, zero_add]
  let C₀ : Set (ConjClasses AffTorus) := { c | ∃ a : Torus2, c = ConjClasses.mk (mkAff A a) }
  have hC₀_sub : C₀ ⊆ linearConjFiberClasses A := by
    rintro c ⟨a, rfl⟩
    exact ⟨mkAff A a, IsConj.refl A, rfl⟩
  have hC₀_count : C₀.Countable := hcount.mono hC₀_sub
  have hC₀_inst : Countable C₀ := hC₀_count
  have hGL_count : Countable (GL (Fin 2) ℤ) :=
    Function.Injective.countable (f := fun B : GL (Fin 2) ℤ ↦ fun i j : Fin 2 ↦ B.val i j)
      (fun _ _ h ↦ Units.ext h)
  let fUnion : Set UnitAddCircle :=
    ⋃ c : C₀, Set.range (fun B : GL (Fin 2) ℤ ↦ φ (matAct B.val c.2.choose))
  have hfUnion_count : fUnion.Countable :=
    Set.countable_iUnion fun _ ↦ Set.countable_range _
  have huniv_sub : Set.univ ⊆ fUnion := by
    intro y _
    obtain ⟨a, rfl⟩ := hφ_surj y
    let c : ConjClasses AffTorus := ConjClasses.mk (mkAff A a)
    have hc : c ∈ C₀ := ⟨a, rfl⟩
    have hmk : ConjClasses.mk (mkAff A hc.choose) = ConjClasses.mk (mkAff A a) :=
      hc.choose_spec.symm
    obtain ⟨B, hB⟩ := hconj_φ hmk
    exact Set.mem_iUnion.mpr ⟨⟨c, hc⟩, B, hB.symm⟩
  have huniv_count : (Set.univ : Set UnitAddCircle).Countable := hfUnion_count.mono huniv_sub
  exact unitAddCircle_not_countable (Set.countable_univ_iff.mp huniv_count)

/-- `linearConjFiberClasses A` is finite if and only if `(A.val - 1).det ≠ 0`. -/
theorem linearConjFiberClasses_finite_iff_det_sub_one_ne_zero (A : GL (Fin 2) ℤ) :
    (linearConjFiberClasses A).Finite ↔ (A.val - 1).det ≠ 0 := by
  constructor
  · intro hfin hdet
    exact linearConjFiberClasses_uncountable_of_det_sub_one_eq_zero hdet hfin.countable
  · exact linearConjFiberClasses_finite_of_det_sub_one_ne_zero

/-- `linearConjFiberClasses A` is countable if and only if `(A.val - 1).det ≠ 0`. -/
theorem linearConjFiberClasses_countable_iff_det_sub_one_ne_zero (A : GL (Fin 2) ℤ) :
    (linearConjFiberClasses A).Countable ↔ (A.val - 1).det ≠ 0 := by
  constructor
  · intro hcount hdet
    exact linearConjFiberClasses_uncountable_of_det_sub_one_eq_zero hdet hcount
  · intro hdet
    exact (linearConjFiberClasses_finite_of_det_sub_one_ne_zero hdet).countable

/-- Dichotomy for conjugacy classes in a linear conjugacy fiber: either `(A.val - 1).det ≠ 0` and
`linearConjFiberClasses A` is the finite singleton `{ConjClasses.mk (mkAff A 0)}`, or
`(A.val - 1).det = 0` and `linearConjFiberClasses A` is uncountable. -/
theorem linearConjFiberClasses_dichotomy (A : GL (Fin 2) ℤ) :
    ((A.val - 1).det ≠ 0 ∧ linearConjFiberClasses A = {ConjClasses.mk (mkAff A 0)} ∧
        (linearConjFiberClasses A).Finite) ∨
      ((A.val - 1).det = 0 ∧ ¬ (linearConjFiberClasses A).Countable) := by
  by_cases hdet : (A.val - 1).det = 0
  · exact Or.inr ⟨hdet, linearConjFiberClasses_uncountable_of_det_sub_one_eq_zero hdet⟩
  · exact Or.inl ⟨hdet, linearConjFiberClasses_eq_singleton_of_det_sub_one_ne_zero hdet,
      linearConjFiberClasses_finite_of_det_sub_one_ne_zero hdet⟩

end Papers.arxiv_2601_15827
