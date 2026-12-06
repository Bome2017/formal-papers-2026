module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eszter Gselmann, Tomasz Małolepszy, Janusz
   Matkowski, "Perturbations of Cauchy differences", arXiv:2603.19242 (v1),
   https://arxiv.org/abs/2603.19242. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2603_19242.Defs

import PaperLib.Analysis.FunctionalEquation.AdditiveMonomialIndependence

/-!
# Linear Independence of Additive Monomials and Exponential Polynomial Bounds

Formalization of Lemma 1 (`Cauchy_differences.tex:211-221`, reproducing Lemma 2.7 of Székelyhidi
1991) from Section 1 and Lemma 2 (`Cauchy_differences.tex:666-672`) from Section 2.1 of Eszter
Gselmann, Tomasz Małolepszy, and Janusz Matkowski, *Perturbations of Cauchy differences*
(`arXiv:2603.19242v1`).

## Main declarations

- `Papers.arxiv_2603_19242.mvPolynomial_eval_eq_zero_of_linearIndependent_mulAdditive`: a
  multivariate complex polynomial evaluated on `ℂ`-linearly independent additive functions
  `a : Fin n → G → ℂ` vanishes identically on a commutative group `G` only if the polynomial is
  zero.
- `Papers.arxiv_2603_19242.linearIndependent_mulAdditive_monomials` (**Lemma 1**,
  `Cauchy_differences.tex:211-221`): distinct multi-index monomials `x ↦ ∏ i, a i x ^ α i` built
  from `ℂ`-linearly independent additive functions `a : Fin n → G → ℂ` on a commutative group `G`
  are `ℂ`-linearly independent.
- `Papers.arxiv_2603_19242.isMulExpPolyDegLe_three_of_cauchyDiff_eq_mul_self` (**Lemma 2**,
  `Cauchy_differences.tex:666-672`): if `f, α : G → ℂ` satisfy `f (x * y) - f x - f y = α x * α y`
  on a group `G`, then `f` (and also `α`, in particular when `{f, 1, α}` is linearly independent)
  is an exponential polynomial of degree at most `3`.

## Source correspondence

- `Cauchy_differences.tex` (`arXiv:2603.19242v1`):
  - Section 1, Lemma 1 (`Cauchy_differences.tex:211-221`):
    `linearIndependent_mulAdditive_monomials` and
    `mvPolynomial_eval_eq_zero_of_linearIndependent_mulAdditive`.
  - Section 2.1, Lemma 2 (`Cauchy_differences.tex:666-672`):
    `isMulExpPolyDegLe_three_of_cauchyDiff_eq_mul_self`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_19242

/-! ### Section 1, Lemma 1 (`Cauchy_differences.tex:211-221`): Additive Monomials -/

section AdditiveMonomials

/-- If `a : Fin n → G → ℂ` are `ℂ`-linearly independent additive functions on a commutative group
`G` and `P : MvPolynomial (Fin n) ℂ` satisfies `MvPolynomial.eval (fun i ↦ a i x) P = 0` for all
`x : G`, then `P = 0`. -/
theorem mvPolynomial_eval_eq_zero_of_linearIndependent_mulAdditive {G : Type*} [CommGroup G]
    {n : ℕ} {a : Fin n → G → ℂ} (ha : ∀ i, IsMulAdditive (a i))
    (hlin : LinearIndependent ℂ a) {P : MvPolynomial (Fin n) ℂ}
    (hP : ∀ x : G, MvPolynomial.eval (fun i ↦ a i x) P = 0) : P = 0 :=
  hlin.mvPolynomial_eval_eq_zero_of_mul_add ha hP

/-- **Lemma 1 (`Cauchy_differences.tex:211-221`, Lemma 2.7 of Székelyhidi 1991)**: Let `G` be a
commutative group and `a : Fin n → G → ℂ` be `ℂ`-linearly independent additive functions. Then the
monomials `x ↦ ∏ i : Fin n, a i x ^ α i` indexed by multi-indices `α : Fin n →₀ ℕ` are
`ℂ`-linearly independent over `ℂ`. -/
theorem linearIndependent_mulAdditive_monomials {G : Type*} [CommGroup G] {n : ℕ}
    {a : Fin n → G → ℂ} (ha : ∀ i, IsMulAdditive (a i)) (hlin : LinearIndependent ℂ a) :
    LinearIndependent ℂ (fun (α : Fin n →₀ ℕ) (x : G) ↦ ∏ i : Fin n, a i x ^ α i) :=
  hlin.mul_add_monomials ha

end AdditiveMonomials

/-! ### Section 2.1, Lemma 2 (`Cauchy_differences.tex:666-672`): Degree Bound -/

section ExponentialPolynomialBound

private lemma isMulExpPolyDegLe_three_of_isMulAdditive {G : Type*} [Mul G] {a : G → ℂ}
    (ha : IsMulAdditive a) (c : ℂ) : IsMulExpPolyDegLe 3 (fun x ↦ a x + c) := by
  refine ⟨1, fun _ ↦ 1, fun _ x ↦ a x + c, fun _ _ ↦ 1, by decide, fun _ ↦ ?_,
    fun _ ↦ IsMulExponential.one, fun x ↦ by simp⟩
  refine ⟨1, MvPolynomial.X 0 + MvPolynomial.C c, fun _ ↦ a, ?_, fun _ ↦ ha, fun x ↦ by simp⟩
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le ((MvPolynomial.totalDegree_X (0 : Fin 1)).le.trans (by simp))
      ((MvPolynomial.totalDegree_C c).le.trans (by simp)))

private lemma isMulExpPolyDegLe_three_of_half_sq_add {G : Type*} [Mul G] {a₁ a₂ : G → ℂ}
    (ha₁ : IsMulAdditive a₁) (ha₂ : IsMulAdditive a₂) :
    IsMulExpPolyDegLe 3 (fun x ↦ (1 / 2 : ℂ) * a₁ x ^ 2 + a₂ x) := by
  let P : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1
  have hdeg : P.totalDegree ≤ 2 := by
    dsimp [P]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      have hx0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ).totalDegree = 1 :=
        MvPolynomial.totalDegree_X 0
      rw [hx0]
    · exact (MvPolynomial.totalDegree_X (1 : Fin 2)).le.trans (by decide)
  refine ⟨1, fun _ ↦ 2, fun _ x ↦ (1 / 2 : ℂ) * a₁ x ^ 2 + a₂ x, fun _ _ ↦ 1, by decide,
    fun _ ↦ ⟨2, P, ![a₁, a₂], hdeg, ?_, fun x ↦ by simp [P]⟩,
    fun _ ↦ IsMulExponential.one, fun x ↦ by simp⟩
  intro j
  fin_cases j <;> assumption

private lemma isMulExpPolyDegLe_three_of_add_const_add_exp {G : Type*} [Mul G] {a m : G → ℂ}
    (ha : IsMulAdditive a) (hm : IsMulExponential m) (c₁ c₂ : ℂ) :
    IsMulExpPolyDegLe 3 (fun x ↦ a x + c₁ + c₂ * m x) := by
  refine ⟨2, ![1, 0], ![fun x ↦ a x + c₁, fun _ ↦ c₂], ![fun _ ↦ 1, m], by decide,
    fun i ↦ ?_, fun i ↦ ?_, fun x ↦ by simp [Fin.sum_univ_two]⟩
  · fin_cases i
    · refine ⟨1, MvPolynomial.X 0 + MvPolynomial.C c₁, fun _ ↦ a, ?_, fun _ ↦ ha, fun x ↦ by simp⟩
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le ((MvPolynomial.totalDegree_X (0 : Fin 1)).le.trans (by decide))
          ((MvPolynomial.totalDegree_C c₁).le.trans (by decide)))
    · refine ⟨0, MvPolynomial.C c₂, Fin.elim0, ?_, fun j ↦ Fin.elim0 j, fun x ↦ by simp⟩
      rw [MvPolynomial.totalDegree_C]
      exact zero_le
  · fin_cases i
    · exact IsMulExponential.one
    · exact hm

/-- **Lemma 2 (`Cauchy_differences.tex:666-672`)**: Let `(G, ·)` be a group and `f, α : G → ℂ`
satisfy `f (x * y) - f x - f y = α x * α y` for all `x, y : G`. Then `f` (and also `α`, in
particular when `{f, 1, α}` is linearly independent) is an exponential polynomial of degree at most
`3`. -/
theorem isMulExpPolyDegLe_three_of_cauchyDiff_eq_mul_self {G : Type*} [Group G] {f α : G → ℂ}
    (h : ∀ x y : G, f (x * y) - f x - f y = α x * α y) :
    IsMulExpPolyDegLe 3 f ∧
      (LinearIndependent ℂ ![f, (1 : G → ℂ), α] → IsMulExpPolyDegLe 3 α) := by
  have hcoc : ∀ x y z : G, α x * α y + α (x * y) * α z = α x * α (y * z) + α y * α z := by
    intro x y z
    have h1 := h x y
    have h2 := h (x * y) z
    have h3 := h x (y * z)
    have h4 := h y z
    rw [mul_assoc] at h2
    linear_combination -h1 - h2 + h3 + h4
  have h1_const : ∀ x z : G, α 1 * (α x - α z) = 0 := by
    intro x z
    have hc := hcoc x 1 z
    rw [mul_one, one_mul] at hc
    linear_combination hc
  by_cases hα1 : α 1 ≠ 0
  · have hα_eq : ∀ x : G, α x = α 1 :=
      fun x ↦ sub_eq_zero.mp ((mul_eq_zero.mp (h1_const x 1)).resolve_left hα1)
    let a : G → ℂ := fun x ↦ f x + α 1 ^ 2
    have ha : IsMulAdditive a := fun x y ↦ by
      dsimp [a]
      have hxy := h x y
      rw [hα_eq x, hα_eq y] at hxy
      linear_combination hxy
    have hf_eq : f = fun x ↦ a x + -(α 1 ^ 2) := funext fun x ↦ by dsimp [a]; ring
    have hα_form : α = fun x ↦ (0 : G → ℂ) x + α 1 := funext fun x ↦ by simp [hα_eq x]
    exact ⟨hf_eq ▸ isMulExpPolyDegLe_three_of_isMulAdditive ha (-(α 1 ^ 2)),
      fun _ ↦ hα_form ▸ isMulExpPolyDegLe_three_of_isMulAdditive IsMulAdditive.zero (α 1)⟩
  · push Not at hα1
    by_cases hα0 : ∀ x : G, α x = 0
    · have ha : IsMulAdditive f := fun x y ↦ by
        have hxy := h x y
        rw [hα0 x, hα0 y, mul_zero] at hxy
        linear_combination hxy
      have hf_eq : f = fun x ↦ f x + 0 := funext fun x ↦ by ring
      have hα_form : α = fun x ↦ (0 : G → ℂ) x + 0 := funext fun x ↦ by simp [hα0 x]
      exact ⟨hf_eq ▸ isMulExpPolyDegLe_three_of_isMulAdditive ha 0,
        fun _ ↦ hα_form ▸ isMulExpPolyDegLe_three_of_isMulAdditive IsMulAdditive.zero 0⟩
    · push Not at hα0
      obtain ⟨z₀, hz₀⟩ := hα0
      let c : G → ℂ := fun y ↦ (α (y * z₀) - α y) / α z₀
      have hα_mul : ∀ x y : G, α (x * y) = α x * c y + α y := by
        intro x y
        have hc := hcoc x y z₀
        have hdiv : α (x * y) = (α x * (α (y * z₀) - α y) + α y * α z₀) / α z₀ := by
          rw [eq_div_iff hz₀]
          linear_combination hc
        rw [hdiv]
        dsimp [c]
        field_simp [hz₀]
      have hc_exp : IsMulExponential c := by
        intro y w
        have hassoc := hα_mul (z₀ * y) w
        rw [mul_assoc, hα_mul z₀ (y * w), hα_mul z₀ y, hα_mul y w] at hassoc
        have hfac : α z₀ * (c (y * w) - c y * c w) = 0 := by
          generalize c (y * w) = u₁, c y = u₂, c w = u₃ at hassoc ⊢
          linear_combination hassoc
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hz₀)
      have hrel : ∀ y z : G, α y * (c z - 1) = α z * (c y - 1) := by
        intro y z
        have hc := hcoc z₀ y z
        rw [hα_mul z₀ y, hα_mul y z] at hc
        have hfac : α z₀ * (α y * (c z - 1) - α z * (c y - 1)) = 0 := by linear_combination -hc
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hz₀)
      by_cases hcz₀ : c z₀ = 1
      · have ha₁ : IsMulAdditive α := by
          intro x y
          have hcy : c y = 1 := by
            have hr := hrel y z₀
            rw [hcz₀, sub_self, mul_zero] at hr
            exact sub_eq_zero.mp ((mul_eq_zero.mp hr.symm).resolve_left hz₀)
          rw [hα_mul x y, hcy, mul_one]
        let a₂ : G → ℂ := fun x ↦ f x - (1 / 2 : ℂ) * α x ^ 2
        have ha₂ : IsMulAdditive a₂ := by
          intro x y
          dsimp [a₂]
          rw [ha₁ x y]
          have hxy := h x y
          linear_combination hxy
        have hf_eq : f = fun x ↦ (1 / 2 : ℂ) * α x ^ 2 + a₂ x :=
          funext fun x ↦ by dsimp [a₂]; ring
        have hα_form : α = fun x ↦ α x + 0 := funext fun x ↦ by ring
        exact ⟨hf_eq ▸ isMulExpPolyDegLe_three_of_half_sq_add ha₁ ha₂,
          fun _ ↦ hα_form ▸ isMulExpPolyDegLe_three_of_isMulAdditive ha₁ 0⟩
      · have hcz₀_sub : c z₀ - 1 ≠ 0 := sub_ne_zero.mpr hcz₀
        let α₀ : ℂ := α z₀ / (c z₀ - 1)
        have hα_form : ∀ x : G, α x = α₀ * (c x - 1) := by
          intro x
          have hr := hrel x z₀
          dsimp [α₀]
          rw [div_mul_eq_mul_div, eq_div_iff hcz₀_sub]
          exact hr
        let a₂ : G → ℂ := fun x ↦ f x - α₀ ^ 2 * (c x - 1)
        have ha₂ : IsMulAdditive a₂ := by
          intro x y
          dsimp [a₂]
          rw [hc_exp x y]
          have hxy := h x y
          rw [hα_form x, hα_form y] at hxy
          linear_combination hxy
        have hf_eq : f = fun x ↦ a₂ x + -(α₀ ^ 2) + α₀ ^ 2 * c x :=
          funext fun x ↦ by dsimp [a₂]; ring
        have hα_eq : α = fun x ↦ (0 : G → ℂ) x + (-α₀) + α₀ * c x :=
          funext fun x ↦ by simp [hα_form x]; ring
        exact ⟨hf_eq ▸ isMulExpPolyDegLe_three_of_add_const_add_exp ha₂ hc_exp (-(α₀ ^ 2)) (α₀ ^ 2),
          fun _ ↦ hα_eq ▸
            isMulExpPolyDegLe_three_of_add_const_add_exp IsMulAdditive.zero hc_exp (-α₀) α₀⟩

end ExponentialPolynomialBound

end Papers.arxiv_2603_19242
