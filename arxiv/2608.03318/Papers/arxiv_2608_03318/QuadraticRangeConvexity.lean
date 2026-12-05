module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liding Xu, Sebastian Pokutta, "Joint-Range
   Inequalities for Nonconvex QCQPs", arXiv:2608.03318, https://arxiv.org/abs/2608.03318.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2608_03318.Defs
public import Papers.arxiv_2608_03318.ParabolicHull

import all Papers.arxiv_2608_03318.Defs

/-!
# Convexity of Quadratic Joint Ranges and Canonical Nonconvex Shapes

Formalization of Appendix A.1 (`thm:fbop-dines-homogeneous`, `thm:fbop-global-convexity`)
and the canonical nonconvex shape witnesses of Section A.4 (`thm:classification` Cases 1a, 1b,
2a, 2b) of Liding Xu and Sebastian Pokutta, *Joint-Range Inequalities for Nonconvex QCQPs*
(`arXiv:2608.03318`).

## Main declarations

- `dines_homog_jointRange_convexCone`, `dines_homog_jointRange_convex`: Dines' homogeneous
  range theorem showing that $F_H(\mathbb{R}^n)$ is a convex cone in $\mathbb{R}^2$
  (`thm:fbop-dines-homogeneous`).
- `CondC1`, `CondC2`, `CondC3`, `CondC4`, `not_condC1_iff_condB1`, `not_condC2_iff_condB2`,
  `not_condC3_iff_condB3`, `not_condC4_iff_condB4`: global convexity conditions `(C1)`–`(C4)`
  and their negation equivalences with `(b1)`–`(b4)` (`thm:fbop-global-convexity`,
  `char.nonconvexity`).
- `quadMap_convex_comb`, `convex_jointRange_of_linearIndependent`, `ray_convex_of_C1_C4`,
  `jointRange_convex_of_forall_C1_C4`, `exists_condB_of_not_convex_jointRange`: golden quadratic
  midpoint identity, convexity under linear independence (`cor:LD-necessary`), sufficiency of
  `(C1)`–`(C4)` (`thm:fbop-fixed-direction`, `thm:fbop-global-convexity`), and nonconvexity
  necessity (`char.nonconvexity`).
- `canonNonconvexShape`, `not_convex_canonNonconvexShape`,
  `not_convex_canonNonconvexShape_add_ray`, `not_convex_canonTransform_image`,
  `not_convex_canonTransform_image_add_ray`: piecewise canonical nonconvex shapes (Cases 1a,
  1b, 2a, 2b) and explicit nonconvexity witnesses before and after ray addition and orthogonal
  transformation $T(\tilde{y}) = D(\tilde{y} + c)$ (`thm:classification`).

## Source correspondence

- `main.tex`, Appendix A.1 (`thm:fbop-dines-homogeneous`,
  `thm:fbop-fixed-direction`, `thm:fbop-global-convexity`, `char.nonconvexity`,
  `cor:LD-necessary`) and Appendix A.3–A.4 (`thm:classification`, Cases 1a, 1b, 2a, 2b).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_03318

open scoped InnerProductSpace RealInnerProductSpace Matrix Pointwise

noncomputable section

public section

private lemma condB1_def {n : ℕ} [DecidableEq (Fin n)]
    (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)) (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) :
    CondB1 Θ₁ Θ₂ θ₁ θ₂ ↔ ∀ x ∈ commonKernel Θ₁ Θ₂, inner ℝ θ₁ x = 0 ∧ inner ℝ θ₂ x = 0 :=
  Iff.rfl

private lemma condB2_def {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)) (d : ℝ × ℝ) :
    CondB2 Θ₁ Θ₂ d ↔ d.2 • Θ₁ = d.1 • Θ₂ := Iff.rfl

private lemma condB4_def {n : ℕ}
    (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)) (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (d : ℝ × ℝ) :
    CondB4 Θ₁ Θ₂ θ₁ θ₂ d ↔ ∀ u : EuclideanSpace ℝ (Fin n),
      quadHomog Θ₁ Θ₂ u = (-d.1, -d.2) → d.1 * inner ℝ θ₂ u ≠ d.2 * inner ℝ θ₁ u := Iff.rfl

private lemma commonKernel_def {n : ℕ} [DecidableEq (Fin n)]
    (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)) :
    commonKernel Θ₁ Θ₂ = LinearMap.ker (Matrix.toEuclideanLin Θ₁.toMatrix) ⊓
      LinearMap.ker (Matrix.toEuclideanLin Θ₂.toMatrix) := rfl

/-! ### Quadratic Form Algebra Helpers -/

private def quadBilin {n : ℕ} (Θ : Matrix.SymmFrobenius (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ := inner ℝ x (WithLp.toLp 2 (Θ.toMatrix *ᵥ y.ofLp))

private lemma quadBilin_symm {n : ℕ} (Θ : Matrix.SymmFrobenius (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) : quadBilin Θ x y = quadBilin Θ y x := by
  simp only [quadBilin, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
    rw [Θ.toMatrix_apply_comm i j]; ring

private lemma quadBilin_self {n : ℕ} (Θ : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : quadBilin Θ x x = quadHomogEval Θ x := rfl

private lemma quadBilin_add_left {n : ℕ} (Θ : Matrix.SymmFrobenius (Fin n))
    (x y z : EuclideanSpace ℝ (Fin n)) :
    quadBilin Θ (x + y) z = quadBilin Θ x z + quadBilin Θ y z := by
  simp only [quadBilin, inner_add_left]

private lemma quadBilin_add_right {n : ℕ} (Θ : Matrix.SymmFrobenius (Fin n))
    (x y z : EuclideanSpace ℝ (Fin n)) :
    quadBilin Θ x (y + z) = quadBilin Θ x y + quadBilin Θ x z := by
  rw [quadBilin_symm, quadBilin_add_left, quadBilin_symm Θ y x, quadBilin_symm Θ z x]

private lemma quadBilin_smul_left {n : ℕ} (Θ : Matrix.SymmFrobenius (Fin n)) (c : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : quadBilin Θ (c • x) y = c * quadBilin Θ x y := by
  simp only [quadBilin, inner_smul_left, RCLike.conj_to_real]

private lemma quadBilin_smul_right {n : ℕ} (Θ : Matrix.SymmFrobenius (Fin n)) (c : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : quadBilin Θ x (c • y) = c * quadBilin Θ x y := by
  rw [quadBilin_symm, quadBilin_smul_left, quadBilin_symm]

private lemma quadBilin_smul_mat {n : ℕ} (c : ℝ) (Θ : Matrix.SymmFrobenius (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) : quadBilin (c • Θ) x y = c * quadBilin Θ x y := by
  change inner ℝ x (WithLp.toLp 2 ((c • Θ.toMatrix) *ᵥ y.ofLp)) =
    c * inner ℝ x (WithLp.toLp 2 (Θ.toMatrix *ᵥ y.ofLp))
  rw [Matrix.smul_mulVec]
  exact inner_smul_right x (WithLp.toLp 2 (Θ.toMatrix *ᵥ y.ofLp)) c

private lemma quadHomogEval_smul_mat {n : ℕ} (c : ℝ) (Θ : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : quadHomogEval (c • Θ) x = c * quadHomogEval Θ x :=
  quadBilin_smul_mat c Θ x x

private lemma quadHomogEval_zero {n : ℕ} (Θ : Matrix.SymmFrobenius (Fin n)) :
    quadHomogEval Θ 0 = 0 := by simp [quadHomogEval_def]

private lemma quadHomogEval_smul {n : ℕ} (Θ : Matrix.SymmFrobenius (Fin n)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : quadHomogEval Θ (c • x) = c ^ 2 * quadHomogEval Θ x := by
  rw [← quadBilin_self, quadBilin_smul_left, quadBilin_smul_right, quadBilin_self]; ring

private lemma quadHomogEval_linear_comb {n : ℕ} (Θ : Matrix.SymmFrobenius (Fin n)) (a b : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    quadHomogEval Θ (a • x + b • y) =
      a ^ 2 * quadHomogEval Θ x + 2 * a * b * quadBilin Θ x y + b ^ 2 * quadHomogEval Θ y := by
  rw [← quadBilin_self, quadBilin_add_left, quadBilin_add_right, quadBilin_add_right,
    quadBilin_smul_left, quadBilin_smul_left, quadBilin_smul_right, quadBilin_smul_right,
    quadBilin_smul_left, quadBilin_smul_left, quadBilin_smul_right, quadBilin_smul_right,
    quadBilin_symm Θ y x, quadBilin_self, quadBilin_self]; ring

private lemma quadHomogEval_rot {n : ℕ} (Θ : Matrix.SymmFrobenius (Fin n))
    (θ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    quadHomogEval Θ (Real.cos θ • x + Real.sin θ • y) +
      quadHomogEval Θ ((-Real.sin θ) • x + Real.cos θ • y) =
    quadHomogEval Θ x + quadHomogEval Θ y := by
  rw [quadHomogEval_linear_comb, quadHomogEval_linear_comb]
  rw [show Real.cos θ ^ 2 * quadHomogEval Θ x + 2 * Real.cos θ * Real.sin θ * quadBilin Θ x y +
      Real.sin θ ^ 2 * quadHomogEval Θ y + ((-Real.sin θ) ^ 2 * quadHomogEval Θ x +
      2 * -Real.sin θ * Real.cos θ * quadBilin Θ x y + Real.cos θ ^ 2 * quadHomogEval Θ y) =
      (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (quadHomogEval Θ x + quadHomogEval Θ y) by ring,
    Real.cos_sq_add_sin_sq, one_mul]

private lemma quadHomogEval_convex_comb {n : ℕ} (Θ : Matrix.SymmFrobenius (Fin n)) (s : ℝ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    (1 - s) * quadHomogEval Θ x₁ + s * quadHomogEval Θ x₂ =
      quadHomogEval Θ ((1 - s) • x₁ + s • x₂) + (s * (1 - s)) * quadHomogEval Θ (x₁ - x₂) := by
  have hsub : x₁ - x₂ = (1 : ℝ) • x₁ + (-1 : ℝ) • x₂ := by
    rw [one_smul, neg_one_smul, sub_eq_add_neg]
  rw [hsub, quadHomogEval_linear_comb, quadHomogEval_linear_comb]; ring

/-- Golden quadratic midpoint identity for `quadMap`:
$(1 - s) F(x_1) + s F(x_2) = F((1 - s) x_1 + s x_2) + s(1 - s) F_H(x_1 - x_2)$. -/
theorem quadMap_convex_comb {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    (1 - s) • quadMap Θ₁ Θ₂ θ₁ θ₂ x₁ + s • quadMap Θ₁ Θ₂ θ₁ θ₂ x₂ =
      quadMap Θ₁ Θ₂ θ₁ θ₂ ((1 - s) • x₁ + s • x₂) +
        (s * (1 - s)) • quadHomog Θ₁ Θ₂ (x₁ - x₂) := by
  have h1 := quadHomogEval_convex_comb Θ₁ s x₁ x₂
  have h2 := quadHomogEval_convex_comb Θ₂ s x₁ x₂
  simp only [quadHomogEval_def] at h1 h2
  ext <;> simp only [quadMap_apply, quadHomog_apply, quadEval_def, quadHomogEval_def,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    inner_add_right, inner_smul_right]
  · linear_combination h1
  · linear_combination h2

private lemma exists_root_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b))
    (hsign : (f a ≤ 0 ∧ 0 ≤ f b) ∨ (f b ≤ 0 ∧ 0 ≤ f a)) : ∃ t ∈ Set.Icc a b, f t = 0 := by
  rcases hsign with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact intermediate_value_Icc hab hf ⟨ha, hb⟩
  · exact intermediate_value_Icc' hab hf ⟨hb, ha⟩

private lemma convex_of_open_comb {S : Set (ℝ × ℝ)}
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ b : ℝ, 0 < b → b < 1 → (1 - b) • x + b • y ∈ S) :
    Convex ℝ S := by
  rintro x hx y hy a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha0
  · rw [show b = 1 by linarith, zero_smul, one_smul, zero_add]; exact hy
  · rcases eq_or_lt_of_le hb with rfl | hb0
    · rw [show a = 1 by linarith, zero_smul, one_smul, add_zero]; exact hx
    · rw [show a = 1 - b by linarith]; exact h x hx y hy b hb0 (by linarith)

private lemma exists_quad_eq (L : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : ∃ r : ℝ, r ^ 2 + L * r = δ := by
  let K := |L| + δ + 1
  have hK : 1 ≤ K := by dsimp [K]; linarith [abs_nonneg L]
  have hhi : 0 ≤ K ^ 2 + L * K - δ := by nlinarith [abs_nonneg L, neg_abs_le L]
  rcases exists_root_Icc (by linarith : (0 : ℝ) ≤ K)
    (by fun_prop : Continuous fun r ↦ r ^ 2 + L * r - δ).continuousOn
    (Or.inl ⟨by linarith, hhi⟩) with ⟨r, _, hr⟩
  exact ⟨r, by linarith⟩

private def linMap2 (a b c d : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun y := (a * y.1 + b * y.2, c * y.1 + d * y.2)
  map_add' x y := by ext <;> dsimp <;> ring
  map_smul' r x := by ext <;> dsimp <;> ring

private lemma mem_add_ray_iff {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (d y : ℝ × ℝ) :
    y ∈ jointRange Θ₁ Θ₂ θ₁ θ₂ + {t • d | t ∈ Set.Ici (0 : ℝ)} ↔
      ∃ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 ≤ t ∧ quadMap Θ₁ Θ₂ θ₁ θ₂ x + t • d = y := by
  simp only [Set.mem_add, mem_jointRange_iff, Set.mem_ofPred_eq, Set.mem_Ici]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨x, t, ht, rfl⟩
  · rintro ⟨x, t, ht, rfl⟩; exact ⟨_, ⟨x, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩

/-! ### Section A.1: Dines' Homogeneous Range Theorem -/

/-- Dines' homogeneous range theorem (`thm:fbop-dines-homogeneous`): $F_H(\mathbb{R}^n)$ contains
$0$ and is closed under nonnegative scalar multiplication and vector addition. -/
theorem dines_homog_jointRange_convexCone {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)) :
    (0, 0) ∈ homogJointRange Θ₁ Θ₂ ∧
      (∀ {r : ℝ} {u : ℝ × ℝ}, 0 ≤ r → u ∈ homogJointRange Θ₁ Θ₂ →
        r • u ∈ homogJointRange Θ₁ Θ₂) ∧
      (∀ {u v : ℝ × ℝ}, u ∈ homogJointRange Θ₁ Θ₂ → v ∈ homogJointRange Θ₁ Θ₂ →
        u + v ∈ homogJointRange Θ₁ Θ₂) := by
  refine ⟨⟨0, by ext <;> simp [quadHomog_apply, quadHomogEval_zero]⟩, ?_, ?_⟩
  · rintro r u hr ⟨x, rfl⟩
    refine ⟨Real.sqrt r • x, by ext <;> simp [quadHomog_apply, quadHomogEval_smul, Real.sq_sqrt hr]⟩
  · rintro u v ⟨x, rfl⟩ ⟨y, rfl⟩
    set p : ℝ × ℝ := quadHomog Θ₁ Θ₂ x + quadHomog Θ₁ Θ₂ y
    by_cases hp : p = 0
    · rw [hp]; exact ⟨0, by ext <;> simp [quadHomog_apply, quadHomogEval_zero]⟩
    · let uVec : ℝ → EuclideanSpace ℝ (Fin n) := fun θ ↦ Real.cos θ • x + Real.sin θ • y
      let vVec : ℝ → EuclideanSpace ℝ (Fin n) := fun θ ↦ (-Real.sin θ) • x + Real.cos θ • y
      have hrot : ∀ θ : ℝ, quadHomog Θ₁ Θ₂ (uVec θ) + quadHomog Θ₁ Θ₂ (vVec θ) = p := fun θ ↦ by
        ext <;> simp only [quadHomog_apply, Prod.fst_add, Prod.snd_add, p]
        · exact quadHomogEval_rot Θ₁ θ x y
        · exact quadHomogEval_rot Θ₂ θ x y
      let φ : ℝ → ℝ := fun θ ↦
        -p.2 * (quadHomog Θ₁ Θ₂ (uVec θ)).1 + p.1 * (quadHomog Θ₁ Θ₂ (uVec θ)).2
      have hcont : Continuous φ := by
        have h1 : Continuous fun θ : ℝ ↦ quadHomogEval Θ₁ (uVec θ) := by
          dsimp [uVec]; simp only [quadHomogEval_linear_comb]; fun_prop
        have h2 : Continuous fun θ : ℝ ↦ quadHomogEval Θ₂ (uVec θ) := by
          dsimp [uVec]; simp only [quadHomogEval_linear_comb]; fun_prop
        change Continuous fun θ ↦ -p.2 * quadHomogEval Θ₁ (uVec θ) + p.1 * quadHomogEval Θ₂ (uVec θ)
        fun_prop
      have hφ_sum : φ 0 + φ (Real.pi / 2) = 0 := by
        have hu0 : uVec 0 = x := by simp [uVec]
        have hupi2 : uVec (Real.pi / 2) = y := by
          simp [uVec, Real.cos_pi_div_two, Real.sin_pi_div_two]
        dsimp [φ]; rw [hu0, hupi2]; simp only [p, Prod.fst_add, Prod.snd_add]; ring
      rcases exists_root_Icc Real.pi_div_two_pos.le hcont.continuousOn (by
          rcases le_total (φ 0) 0 with h | h
          exacts [Or.inl ⟨h, by linarith⟩, Or.inr ⟨by linarith, h⟩]) with ⟨θ₀, _, hφ0⟩
      set q := quadHomog Θ₁ Θ₂ (uVec θ₀)
      have hcross : p.1 * q.2 = p.2 * q.1 := by dsimp [φ] at hφ0; linarith
      have hex_c : ∃ c : ℝ, q = c • p := by
        by_cases hp1 : p.1 ≠ 0
        · refine ⟨q.1 / p.1, ?_⟩
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          · rw [div_mul_cancel₀ _ hp1]
          · rw [div_mul_eq_mul_div, mul_comm q.1 p.2, ← hcross, mul_div_cancel_left₀ _ hp1]
        · push Not at hp1
          have hp2 : p.2 ≠ 0 := fun h2 ↦ hp (Prod.ext hp1 h2)
          refine ⟨q.2 / p.2, ?_⟩
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          · rw [div_mul_eq_mul_div, mul_comm q.2 p.1, hcross, mul_div_cancel_left₀ _ hp2]
          · rw [div_mul_cancel₀ _ hp2]
      rcases hex_c with ⟨c, hqc⟩
      have hvc : quadHomog Θ₁ Θ₂ (vVec θ₀) = (1 - c) • p := by
        have hsum := hrot θ₀; change q + quadHomog Θ₁ Θ₂ (vVec θ₀) = p at hsum; rw [hqc] at hsum
        ext
        · have h1 := congrArg Prod.fst hsum; simp at h1 ⊢; linarith
        · have h2 := congrArg Prod.snd hsum; simp at h2 ⊢; linarith
      have hscale (t : ℝ) (w : EuclideanSpace ℝ (Fin n)) (ht : 0 < t)
          (hw : quadHomog Θ₁ Θ₂ w = t • p) : p ∈ homogJointRange Θ₁ Θ₂ := by
        have hw1 : quadHomogEval Θ₁ w = t * p.1 := congrArg Prod.fst hw
        have hw2 : quadHomogEval Θ₂ w = t * p.2 := congrArg Prod.snd hw
        refine ⟨(1 / Real.sqrt t) • w, ?_⟩
        ext <;> simp only [quadHomog_apply, quadHomogEval_smul, hw1, hw2, one_div, inv_pow,
          Real.sq_sqrt ht.le] <;> field_simp [ht.ne']
      exact (lt_or_ge 0 c).elim (fun hc0 ↦ hscale c _ hc0 hqc) fun hc0 ↦
        hscale (1 - c) _ (by linarith) hvc

/-- Dines' homogeneous range theorem (`thm:fbop-dines-homogeneous`): $F_H(\mathbb{R}^n)$ is
convex in $\mathbb{R}^2$. -/
theorem dines_homog_jointRange_convex {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)) :
    Convex ℝ (homogJointRange Θ₁ Θ₂) := by
  rcases dines_homog_jointRange_convexCone Θ₁ Θ₂ with ⟨_, hsmul, hadd⟩
  exact fun u hu v hv a b ha hb _ ↦ hadd (hsmul ha hu) (hsmul hb hv)

/-! ### Section A.1: Global Convexity Conditions `(C1)`–`(C4)` -/

/-- Condition `(C1)` (`thm:fbop-global-convexity`):
$\{\theta_1, \theta_2\} \not\subseteq (\ker \Theta_1 \cap \ker \Theta_2)^\perp$. -/
def CondC1 {n : ℕ} [DecidableEq (Fin n)]
    (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)) (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) : Prop :=
  ¬ CondB1 Θ₁ Θ₂ θ₁ θ₂

/-- Condition `(C2)` (`thm:fbop-global-convexity`): $d_1 \Theta_2 \ne d_2 \Theta_1$. -/
def CondC2 {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)) (d : ℝ × ℝ) : Prop :=
  d.1 • Θ₂ ≠ d.2 • Θ₁

/-- Condition `(C3)` (`thm:fbop-global-convexity`): $-d \notin F_H(\mathbb{R}^n)$. -/
def CondC3 {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)) (d : ℝ × ℝ) : Prop :=
  (-d.1, -d.2) ∉ homogJointRange Θ₁ Θ₂

/-- Condition `(C4)` (`thm:fbop-global-convexity`): there exists $u \in F_H^{-1}(-d)$ such that
$d_1 \theta_2^\top u = d_2 \theta_1^\top u$. -/
def CondC4 {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (d : ℝ × ℝ) : Prop :=
  ∃ u : EuclideanSpace ℝ (Fin n),
    quadHomog Θ₁ Θ₂ u = (-d.1, -d.2) ∧ d.1 * inner ℝ θ₂ u = d.2 * inner ℝ θ₁ u

/-- Negation of `(C1)` is equivalent to `(b1)`. -/
theorem not_condC1_iff_condB1 {n : ℕ} [DecidableEq (Fin n)]
    (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)) (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) :
    ¬ CondC1 Θ₁ Θ₂ θ₁ θ₂ ↔ CondB1 Θ₁ Θ₂ θ₁ θ₂ := not_not

/-- Negation of `(C2)` is equivalent to `(b2)`. -/
theorem not_condC2_iff_condB2 {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)) (d : ℝ × ℝ) :
    ¬ CondC2 Θ₁ Θ₂ d ↔ CondB2 Θ₁ Θ₂ d := by
  dsimp [CondC2]; rw [condB2_def, not_ne_iff, eq_comm]

/-- Negation of `(C3)` is equivalent to `(b3)`. -/
theorem not_condC3_iff_condB3 {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)) (d : ℝ × ℝ) :
    ¬ CondC3 Θ₁ Θ₂ d ↔ CondB3 Θ₁ Θ₂ d := not_not

/-- Negation of `(C4)` is equivalent to `(b4)`. -/
theorem not_condC4_iff_condB4 {n : ℕ}
    (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)) (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (d : ℝ × ℝ) :
    ¬ CondC4 Θ₁ Θ₂ θ₁ θ₂ d ↔ CondB4 Θ₁ Θ₂ θ₁ θ₂ d := by
  dsimp [CondC4]; rw [condB4_def]; push Not; rfl

/-! ### Section A.1: Sufficiency of `(C1)`–`(C4)` -/

private lemma convex_range_of_linear_equiv {f g : ℝ × ℝ → ℝ × ℝ}
    (M₁₁ M₁₂ M₂₁ M₂₂ : ℝ) (hdet : M₁₁ * M₂₂ - M₁₂ * M₂₁ ≠ 0)
    (heq : ∀ p, g p = (M₁₁ * (f p).1 + M₁₂ * (f p).2, M₂₁ * (f p).1 + M₂₂ * (f p).2))
    (hg : Convex ℝ (Set.range g)) : Convex ℝ (Set.range f) := by
  let L := linMap2 M₁₁ M₁₂ M₂₁ M₂₂; let D := M₁₁ * M₂₂ - M₁₂ * M₂₁
  let LinvFn : (ℝ × ℝ) → (ℝ × ℝ) := fun z ↦
    ((M₂₂ * z.1 - M₁₂ * z.2) / D, (-M₂₁ * z.1 + M₁₁ * z.2) / D)
  have hlinv : ∀ y, LinvFn (L y) = y := fun y ↦ by
    ext <;> dsimp [L, linMap2, LinvFn] <;> field_simp [show D ≠ 0 from hdet] <;> dsimp [D] <;> ring
  have hpre : Set.range f = L ⁻¹' (Set.range g) := by
    ext y; simp only [Set.mem_preimage, Set.mem_range]
    exact ⟨fun ⟨p, hp⟩ ↦ ⟨p, hp ▸ heq p⟩,
      fun ⟨p, hp⟩ ↦ ⟨p, (hlinv (f p)).symm.trans ((congrArg LinvFn ((heq p).symm.trans hp)).trans
        (hlinv y))⟩⟩
  rw [hpre]; exact hg.linear_preimage L

private lemma convex_range_of_surj_precomp {f : ℝ × ℝ → ℝ × ℝ} (g : ℝ × ℝ → ℝ × ℝ)
    {φ : ℝ × ℝ → ℝ × ℝ} (hsurj : Function.Surjective φ) (heq : ∀ q, g q = f (φ q))
    (hg : Convex ℝ (Set.range g)) : Convex ℝ (Set.range f) := by
  have hran : Set.range f = Set.range g := by
    ext y; simp only [Set.mem_range]
    exact ⟨fun ⟨p, hp⟩ ↦ let ⟨q, hq⟩ := hsurj p; ⟨q, (heq q).trans (hq ▸ hp)⟩,
      fun ⟨q, hq⟩ ↦ ⟨φ q, (heq q).symm.trans hq⟩⟩
  rwa [hran]

private lemma convex_range_shift2 (f : ℝ × ℝ → ℝ × ℝ) (c₁ c₂ : ℝ) (hf : Convex ℝ (Set.range f)) :
    Convex ℝ (Set.range fun q : ℝ × ℝ ↦ ((f q).1 + c₁, (f q).2 + c₂)) := by
  let T : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
    { toFun := fun y ↦ (y.1 + c₁, y.2 + c₂)
      linear := LinearMap.id
      map_vadd' := fun p v ↦ by ext <;> simp <;> ring }
  have hshift : Set.range (fun q : ℝ × ℝ ↦ ((f q).1 + c₁, (f q).2 + c₂)) = T '' Set.range f := by
    ext z; simp only [Set.mem_range, Set.mem_image, T, AffineMap.coe_mk]
    exact ⟨fun ⟨q, h⟩ ↦ ⟨f q, ⟨q, rfl⟩, h⟩, fun ⟨_, ⟨q, rfl⟩, h⟩ ↦ ⟨q, h⟩⟩
  rw [hshift]; exact hf.affine_image T

private lemma surj_affine2 (A₁₁ A₁₂ s₀ A₂₁ A₂₂ t₀ : ℝ) (hdet : A₁₁ * A₂₂ - A₁₂ * A₂₁ ≠ 0) :
    Function.Surjective fun q : ℝ × ℝ ↦
      (A₁₁ * q.1 + A₁₂ * q.2 + s₀, A₂₁ * q.1 + A₂₂ * q.2 + t₀) := by
  intro p; let u := p.1 - s₀; let v := p.2 - t₀; let D := A₁₁ * A₂₂ - A₁₂ * A₂₁
  refine ⟨((A₂₂ * u - A₁₂ * v) / D, (-A₂₁ * u + A₁₁ * v) / D), ?_⟩
  ext <;> dsimp [u, v] <;> field_simp [show D ≠ 0 from hdet] <;> dsimp [D] <;> ring

private lemma range_quad2_nf1_univ (α β : ℝ) :
    Set.range (fun p : ℝ × ℝ ↦ (p.1 ^ 2 - p.2 ^ 2 + α * p.2, 2 * p.1 * p.2 + β * p.2)) =
      Set.univ := by
  ext ⟨y₁, y₂⟩; simp only [Set.mem_range, Set.mem_univ, iff_true]
  by_cases hy2 : y₂ = 0
  · subst hy2
    rcases le_total 0 y₁ with hy1 | hy1
    · exact ⟨(Real.sqrt y₁, 0), by ext <;> simp [Real.sq_sqrt hy1]⟩
    · let B := |β / 2| + |α| + |y₁| + 2
      let φ : ℝ → ℝ := fun v ↦ (-β / 2) ^ 2 - v ^ 2 + α * v - y₁
      have hB : 2 ≤ B := by dsimp [B]; linarith [abs_nonneg (β / 2), abs_nonneg α, abs_nonneg y₁]
      have hφB : φ B ≤ 0 := by
        have h1 : (-β / 2) ^ 2 ≤ |β / 2| * B := by
          have : |β / 2| ≤ B := by dsimp [B]; linarith [abs_nonneg α, abs_nonneg y₁]
          rw [← sq_abs (-β / 2), neg_div, abs_neg, sq]
          exact mul_le_mul_of_nonneg_left this (abs_nonneg (β / 2))
        have h2 : α * B ≤ |α| * B := mul_le_mul_of_nonneg_right (le_abs_self α) (by linarith)
        have h3 : -y₁ ≤ |y₁| * B := by
          have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ B) (abs_nonneg y₁)
          linarith [neg_abs_le y₁]
        have h4 : (|β / 2| + |α| + |y₁|) * B ≤ B ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (by linarith)
        dsimp [φ]; nlinarith
      have hφc : Continuous φ := by dsimp [φ]; fun_prop
      rcases exists_root_Icc (by linarith : (0 : ℝ) ≤ B) hφc.continuousOn
        (Or.inr ⟨hφB, by dsimp [φ]; nlinarith [sq_nonneg (β / 2)]⟩) with ⟨v, _, hv⟩
      exact ⟨(-β / 2, v), by ext <;> dsimp [φ] at hv ⊢ <;> linarith⟩
  · let K := (1 + |β / 2|) ^ 2 + |α| + |y₁| + 1
    let ε := min (1 : ℝ) (|y₂| / (2 * K))
    let B := |β / 2| + |y₂| + |α| + |y₁| + 2
    have hK_pos : 0 < K := by dsimp [K]; positivity
    have hy2_pos : 0 < |y₂| := abs_pos.mpr hy2
    have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hy2_pos (by positivity))
    have hε_le1 : ε ≤ 1 := min_le_left _ _
    have hε_le2 : ε ≤ |y₂| / (2 * K) := min_le_right _ _
    have hB_ge : 2 ≤ B := by
      dsimp [B]; linarith [abs_nonneg (β / 2), abs_nonneg y₂, abs_nonneg α, abs_nonneg y₁]
    let φ : ℝ → ℝ := fun t ↦ (t - β / 2) ^ 2 - y₂ ^ 2 / (4 * t ^ 2) + α * y₂ / (2 * t) - y₁
    have hφ_cont : ContinuousOn φ (Set.Icc ε B) := by
      dsimp [φ]
      fun_prop (disch := intro t ht; have : 0 < t := lt_of_lt_of_le hε_pos ht.1; positivity)
    have hφ_lo : φ ε ≤ 0 := by
      have h1 : (ε - β / 2) ^ 2 ≤ (1 + |β / 2|) ^ 2 := by
        nlinarith [abs_nonneg (β / 2), neg_abs_le (β / 2), le_abs_self (β / 2)]
      have hα_bd : α * y₂ / (2 * ε) ≤ |α| * (|y₂| / (2 * ε)) := by
        rw [← mul_div_assoc]; apply div_le_div_of_nonneg_right _ (by positivity)
        rw [← abs_mul]; exact le_abs_self _
      have hq_ge : K ≤ |y₂| / (2 * ε) := by
        rw [le_div_iff₀ (by positivity)]; linarith [(le_div_iff₀ (by positivity)).mp hε_le2]
      have hdom : K * (|y₂| / (2 * ε)) ≤ y₂ ^ 2 / (4 * ε ^ 2) := by
        have hsq : y₂ ^ 2 / (4 * ε ^ 2) = (|y₂| / (2 * ε)) ^ 2 := by rw [div_pow, sq_abs]; ring
        rw [hsq, sq]; exact mul_le_mul_of_nonneg_right hq_ge (by positivity)
      have hK_ge1 : 1 ≤ K := by
        dsimp [K]; nlinarith [abs_nonneg (β / 2), abs_nonneg α, abs_nonneg y₁]
      have hK_diff : (1 + |β / 2|) ^ 2 + |y₁| + 1 ≤ (K - |α|) * (|y₂| / (2 * ε)) := by
        rw [show K - |α| = (1 + |β / 2|) ^ 2 + |y₁| + 1 by dsimp [K]; ring]
        nlinarith [sq_nonneg (1 + |β / 2|), abs_nonneg y₁]
      dsimp [φ]; linarith [neg_abs_le y₁]
    have hφ_hi : 0 ≤ φ B := by
      have hyB : |y₂| ≤ B := by
        dsimp [B]; linarith [abs_nonneg (β / 2), abs_nonneg α, abs_nonneg y₁]
      have h1 : B - β / 2 ≥ |y₂| + |α| + |y₁| + 2 := by dsimp [B]; linarith [le_abs_self (β / 2)]
      have h2_le : (2 : ℝ) ≤ B - β / 2 := by linarith [abs_nonneg y₂, abs_nonneg α, abs_nonneg y₁]
      have h1_expand : 2 * |y₂| + 2 * |α| + 2 * |y₁| + 4 ≤ (B - β / 2) ^ 2 := by nlinarith
      have h2 : y₂ ^ 2 / (4 * B ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity), ← sq_abs y₂]; nlinarith [abs_nonneg y₂]
      have h3 : -(α * y₂ / (2 * B)) ≤ |α| := by
        rw [← neg_div, div_le_iff₀ (by positivity)]
        calc -(α * y₂) ≤ |-(α * y₂)| := le_abs_self _
          _ = |α| * |y₂| := by rw [abs_neg, abs_mul]
          _ ≤ |α| * (2 * B) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg α)
      dsimp [φ]; linarith [le_abs_self y₁, abs_nonneg y₂, abs_nonneg α, abs_nonneg y₁]
    rcases exists_root_Icc (by linarith : ε ≤ B) hφ_cont (Or.inl ⟨hφ_lo, hφ_hi⟩) with
      ⟨t, ⟨ht_lo, _⟩, ht⟩
    have ht_pos : 0 < t := lt_of_lt_of_le hε_pos ht_lo
    refine ⟨(t - β / 2, y₂ / (2 * t)), ?_⟩
    ext
    · dsimp [φ] at ht ⊢; linear_combination ht
    · field_simp [ht_pos.ne']; ring

private lemma convex_range_quad2_nf2 (α β : ℝ) :
    Convex ℝ (Set.range (fun p : ℝ × ℝ ↦ (p.1 ^ 2 + α * p.2, p.2 ^ 2 + β * p.1))) := by
  refine convex_of_open_comb ?_
  rintro _ ⟨⟨u₁, v₁⟩, rfl⟩ _ ⟨⟨u₂, v₂⟩, rfl⟩ b hb_pos hb_lt1
  have hb1_pos : 0 < 1 - b := by linarith
  set u₀ := (1 - b) * u₁ + b * u₂; set v₀ := (1 - b) * v₁ + b * v₂
  set δ₁ := b * (1 - b) * (u₁ - u₂) ^ 2; set δ₂ := b * (1 - b) * (v₁ - v₂) ^ 2
  have hδ₁ : 0 ≤ δ₁ := by dsimp [δ₁]; positivity
  have hδ₂ : 0 ≤ δ₂ := by dsimp [δ₂]; positivity
  have hy1_id : (1 - b) * (u₁ ^ 2 + α * v₁) + b * (u₂ ^ 2 + α * v₂) = u₀ ^ 2 + α * v₀ + δ₁ := by
    dsimp [u₀, v₀, δ₁]; ring
  have hy2_id : (1 - b) * (v₁ ^ 2 + β * u₁) + b * (v₂ ^ 2 + β * u₂) = v₀ ^ 2 + β * u₀ + δ₂ := by
    dsimp [u₀, v₀, δ₂]; ring
  set r := Real.sqrt (u₀ ^ 2 + δ₁)
  have hr_sq : r ^ 2 = u₀ ^ 2 + δ₁ := Real.sq_sqrt (by positivity)
  have hu0_abs : |u₀| ≤ r := by
    nlinarith [Real.sqrt_nonneg (u₀ ^ 2 + δ₁), sq_abs u₀, abs_nonneg u₀]
  let uStar := if 0 ≤ β then -r else r
  have huStar_sq : uStar ^ 2 = u₀ ^ 2 + δ₁ := by dsimp [uStar]; split_ifs <;> simp [hr_sq]
  have hβ_le : β * uStar ≤ β * u₀ := by
    have hbnds := abs_le.mp hu0_abs
    dsimp [uStar]; split_ifs with hβ
    · exact mul_le_mul_of_nonneg_left hbnds.1 hβ
    · exact mul_le_mul_of_nonpos_left hbnds.2 (not_le.mp hβ).le
  by_cases hα : α = 0
  · subst hα
    have hrad_nonneg : 0 ≤ v₀ ^ 2 + δ₂ + β * (u₀ - uStar) := by
      have : β * (u₀ - uStar) = β * u₀ - β * uStar := by ring
      linarith [sq_nonneg v₀]
    refine ⟨(uStar, Real.sqrt (v₀ ^ 2 + δ₂ + β * (u₀ - uStar))), ?_⟩
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    · rw [hy1_id, huStar_sq]; ring
    · rw [hy2_id, Real.sq_sqrt hrad_nonneg]; ring
  · let s₀ := uStar - u₀
    let vFn : ℝ → ℝ := fun s ↦ v₀ + (δ₁ - s ^ 2 - 2 * u₀ * s) / α
    let ψ : ℝ → ℝ := fun s ↦ (vFn s) ^ 2 + β * (u₀ + s) - (v₀ ^ 2 + β * u₀ + δ₂)
    have hψ0 : ψ s₀ ≤ 0 := by
      have hs0_quad : δ₁ - s₀ ^ 2 - 2 * u₀ * s₀ = 0 := by
        have h1 : (u₀ + s₀) ^ 2 = u₀ ^ 2 + δ₁ := by
          rw [show u₀ + s₀ = uStar by dsimp [s₀]; ring, huStar_sq]
        linarith [show (u₀ + s₀) ^ 2 = u₀ ^ 2 + s₀ ^ 2 + 2 * u₀ * s₀ by ring]
      have hv0 : vFn s₀ = v₀ := by dsimp [vFn]; rw [hs0_quad, zero_div, add_zero]
      dsimp [ψ]; rw [hv0, show u₀ + s₀ = uStar by dsimp [s₀]; ring]; linarith
    let C := |v₀ ^ 2 + β * u₀ + δ₂|
    let K := |α| * (|v₀| + 2 * |β| + C + 2)
    let M := |s₀| + 2 * |u₀| + |δ₁| + K + |α| + 2
    have hK_nonneg : 0 ≤ K := by dsimp [K, C]; positivity
    have hM_gt : s₀ < M := by
      dsimp [M]; linarith [le_abs_self s₀, abs_nonneg u₀, abs_nonneg δ₁, hK_nonneg, abs_nonneg α]
    have hM_ge2 : 2 ≤ M := by
      dsimp [M]; linarith [abs_nonneg s₀, abs_nonneg u₀, abs_nonneg δ₁, hK_nonneg, abs_nonneg α]
    have hψM : 0 ≤ ψ M := by
      have hC : 0 ≤ C := abs_nonneg _
      have hKM : K ≤ K * M := by nlinarith only [hK_nonneg, hM_ge2]
      have hδM : |δ₁| ≤ |δ₁| * M := by nlinarith only [abs_nonneg δ₁, hM_ge2]
      have hM_sq : (K + |α| + 2 * |u₀| + |δ₁|) * M ≤ M ^ 2 := by
        have hle : K + |α| + 2 * |u₀| + |δ₁| ≤ M := by
          dsimp [M]; linarith only [abs_nonneg s₀]
        rw [sq]; exact mul_le_mul_of_nonneg_right hle (by linarith only [hM_ge2])
      have hu_neg : -(2 * |u₀| * M) ≤ 2 * u₀ * M := by
        have := mul_le_mul_of_nonneg_right (neg_abs_le u₀) (by linarith only [hM_ge2] : 0 ≤ M)
        rw [neg_mul] at this; linarith only [this]
      have hnum : |α| * (|v₀| + 2 * |β| + C + 2 + M) ≤ M ^ 2 + 2 * u₀ * M - δ₁ := by
        have hk : |α| * (|v₀| + 2 * |β| + C + 2 + M) = K + |α| * M := by dsimp [K]; ring
        have hsplit : (K + |α| + 2 * |u₀| + |δ₁|) * M =
            K * M + |α| * M + 2 * |u₀| * M + |δ₁| * M := by ring
        linarith only [hk, hsplit, hKM, hδM, hM_sq, hu_neg, le_abs_self δ₁]
      have hdiv_abs : |v₀| + 2 * |β| + C + 2 + M ≤ |(δ₁ - M ^ 2 - 2 * u₀ * M) / α| := by
        rw [abs_div, le_div_iff₀ (abs_pos.mpr hα), show |δ₁ - M ^ 2 - 2 * u₀ * M| =
          |M ^ 2 + 2 * u₀ * M - δ₁| by rw [← abs_neg]; congr 1; ring]
        linarith only [hnum, le_abs_self (M ^ 2 + 2 * u₀ * M - δ₁)]
      have hvM_both : 2 * |β| + C + 2 + M ≤ |vFn M| := by
        have htri := abs_sub_abs_le_abs_sub ((δ₁ - M ^ 2 - 2 * u₀ * M) / α) (-v₀)
        rw [sub_neg_eq_add, add_comm, abs_neg] at htri; dsimp [vFn]
        linarith only [htri, hdiv_abs]
      have hvM_sq : (2 * |β| + C + 2) * M ≤ (vFn M) ^ 2 := by
        have h1 : 2 * |β| + C + 2 ≤ |vFn M| := by linarith only [hvM_both, hM_ge2]
        have h2 : M ≤ |vFn M| := by linarith only [hvM_both, abs_nonneg β, hC]
        simpa [sq, sq_abs] using mul_le_mul h1 h2 (by linarith only [hM_ge2]) (abs_nonneg (vFn M))
      have huM : |u₀ + M| ≤ 2 * M := by
        have hu_le : |u₀| ≤ M := by
          dsimp [M]; linarith only [abs_nonneg s₀, abs_nonneg δ₁, hK_nonneg, abs_nonneg α,
            abs_nonneg u₀]
        linarith only [abs_add_le u₀ M, abs_of_pos (by linarith only [hM_ge2] : 0 < M), hu_le]
      have hlin_bd : -(β * (u₀ + M)) ≤ 2 * |β| * M := by
        have := mul_le_mul_of_nonneg_left huM (abs_nonneg β)
        linarith only [neg_le_abs (β * (u₀ + M)), abs_mul β (u₀ + M), this]
      have hCM : C ≤ (C + 2) * M := by nlinarith only [hC, hM_ge2]
      have hconst : -C ≤ -(v₀ ^ 2 + β * u₀ + δ₂) :=
        by linarith only [le_abs_self (v₀ ^ 2 + β * u₀ + δ₂)]
      dsimp [ψ]
      linarith only [hvM_sq, hlin_bd, hCM, hconst,
        show (2 * |β| + C + 2) * M = 2 * |β| * M + (C + 2) * M by ring]
    have hcont : Continuous ψ := by dsimp [ψ, vFn]; fun_prop
    rcases exists_root_Icc hM_gt.le hcont.continuousOn (Or.inl ⟨hψ0, hψM⟩) with ⟨s, _, hs⟩
    refine ⟨(u₀ + s, vFn s), ?_⟩
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    · rw [hy1_id]; dsimp [vFn]; field_simp [hα]; ring
    · rw [hy2_id]; dsimp [ψ] at hs; linarith

private lemma convex_range_quad2_nf3 (l₁ m₁ k₁ l₂ m₂ k₂ : ℝ) :
    Convex ℝ (Set.range (fun p : ℝ × ℝ ↦
      (p.1 * p.2 + l₁ * p.1 + m₁ * p.2 + k₁, p.2 ^ 2 + l₂ * p.1 + m₂ * p.2 + k₂))) := by
  by_cases hl2 : l₂ = 0
  · subst hl2; refine convex_of_open_comb ?_
    rintro _ ⟨⟨s₁, t₁⟩, rfl⟩ _ ⟨⟨s₂, t₂⟩, rfl⟩ b hb_pos hb_lt1
    have hb1_pos : 0 < 1 - b := by linarith
    set u₁ := t₁ + m₂ / 2; set u₂ := t₂ + m₂ / 2; set D := (1 - b) * u₁ ^ 2 + b * u₂ ^ 2
    have hD_nonneg : 0 ≤ D := by dsimp [D]; positivity
    have hy2_eq : (1 - b) * (t₁ ^ 2 + 0 * s₁ + m₂ * t₁ + k₂) +
        b * (t₂ ^ 2 + 0 * s₂ + m₂ * t₂ + k₂) = D + (k₂ - m₂ ^ 2 / 4) := by
      dsimp [D, u₁, u₂]; ring
    rcases eq_or_lt_of_le hD_nonneg with hD0 | hD_pos
    · have hu1_0 : u₁ = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by
        nlinarith [sq_nonneg u₁, sq_nonneg u₂] : (1 - b) * u₁ ^ 2 = 0)).resolve_left hb1_pos.ne')
      have hu2_0 : u₂ = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by
        nlinarith [sq_nonneg u₁, sq_nonneg u₂] : b * u₂ ^ 2 = 0)).resolve_left hb_pos.ne')
      have ht1 : t₁ = -m₂ / 2 := by dsimp [u₁] at hu1_0; linarith
      have ht2 : t₂ = -m₂ / 2 := by dsimp [u₂] at hu2_0; linarith
      refine ⟨((1 - b) * s₁ + b * s₂, -m₂ / 2), ?_⟩
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul, ht1, ht2] <;> ring
    · set r := Real.sqrt D
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hD_pos
      have hr_sq : r ^ 2 = D := Real.sq_sqrt hD_pos.le
      let tStar := if r - m₂ / 2 + l₁ = 0 then -r - m₂ / 2 else r - m₂ / 2
      have htStar_ne : tStar + l₁ ≠ 0 := by
        dsimp [tStar]; split_ifs with h0
        · linarith
        · exact h0
      have htStar_sq : tStar ^ 2 + 0 * (0 : ℝ) + m₂ * tStar + k₂ = D + (k₂ - m₂ ^ 2 / 4) := by
        dsimp [tStar]; split_ifs <;> linear_combination hr_sq
      set y₁ := (1 - b) * (s₁ * t₁ + l₁ * s₁ + m₁ * t₁ + k₁) +
        b * (s₂ * t₂ + l₁ * s₂ + m₁ * t₂ + k₁)
      refine ⟨((y₁ - m₁ * tStar - k₁) / (tStar + l₁), tStar), ?_⟩
      ext
      · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
        have hlin : ((y₁ - m₁ * tStar - k₁) / (tStar + l₁)) * tStar +
            l₁ * ((y₁ - m₁ * tStar - k₁) / (tStar + l₁)) =
            ((y₁ - m₁ * tStar - k₁) / (tStar + l₁)) * (tStar + l₁) := by ring
        rw [hlin, div_mul_cancel₀ _ htStar_ne]; dsimp [y₁]; ring
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]; linear_combination htStar_sq - hy2_eq
  · have hsurj : Set.range (fun p : ℝ × ℝ ↦
        (p.1 * p.2 + l₁ * p.1 + m₁ * p.2 + k₁, p.2 ^ 2 + l₂ * p.1 + m₂ * p.2 + k₂)) =
        Set.univ := by
      ext ⟨y₁, y₂⟩; simp only [Set.mem_range, Set.mem_univ, iff_true]
      let c₂ := -(m₂ + l₁); let c₁ := y₂ - k₂ - m₂ * l₁ + m₁ * l₂
      let c₀ := (y₂ - k₂) * l₁ + (k₁ - y₁) * l₂
      let ψ : ℝ → ℝ := fun t ↦ -t ^ 3 + c₂ * t ^ 2 + c₁ * t + c₀
      let M := |c₂| + |c₁| + |c₀| + 2
      have hM_ge2 : 2 ≤ M := by dsimp [M]; linarith [abs_nonneg c₂, abs_nonneg c₁, abs_nonneg c₀]
      have hbd : ∀ s : ℝ, |s| = M → |c₂ * s ^ 2 + c₁ * s + c₀| ≤ M ^ 3 := fun s hs ↦ by
        have hM_sq : M ≤ M ^ 2 := by nlinarith
        have h1_sq : 1 ≤ M ^ 2 := by nlinarith
        have h2 : |c₂ * s ^ 2| ≤ |c₂| * M ^ 2 := by rw [abs_mul, abs_pow, hs]
        have h1 : |c₁ * s| ≤ |c₁| * M ^ 2 := by
          rw [abs_mul, hs]; exact mul_le_mul_of_nonneg_left hM_sq (abs_nonneg c₁)
        have h0 : |c₀| ≤ |c₀| * M ^ 2 := by
          simpa using mul_le_mul_of_nonneg_left h1_sq (abs_nonneg c₀)
        have htri : |c₂ * s ^ 2 + c₁ * s + c₀| ≤ |c₂ * s ^ 2| + |c₁ * s| + |c₀| := by
          linarith [abs_add_le (c₂ * s ^ 2 + c₁ * s) c₀, abs_add_le (c₂ * s ^ 2) (c₁ * s)]
        have hsum : (|c₂| + |c₁| + |c₀|) * M ^ 2 ≤ M * M ^ 2 :=
          mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (sq_nonneg M)
        linarith [show (|c₂| + |c₁| + |c₀|) * M ^ 2 = |c₂| * M ^ 2 + |c₁| * M ^ 2 + |c₀| * M ^ 2
          by ring, show M ^ 3 = M * M ^ 2 by ring]
      have hpos := (abs_le.mp (hbd M (abs_of_pos (by linarith : 0 < M)))).2
      have hneg := (abs_le.mp (hbd (-M) (by rw [abs_neg, abs_of_pos (by linarith : 0 < M)]))).1
      have hψc : Continuous ψ := by dsimp [ψ]; fun_prop
      rcases exists_root_Icc (by linarith : -M ≤ M) hψc.continuousOn
        (Or.inr ⟨by dsimp [ψ]; linarith, by dsimp [ψ]; linarith [show -(-M) ^ 3 = M ^ 3 by ring]⟩)
        with ⟨t, _, ht⟩
      refine ⟨((y₂ - t ^ 2 - m₂ * t - k₂) / l₂, t), ?_⟩
      ext
      · dsimp [ψ, c₂, c₁, c₀] at ht ⊢; field_simp [hl2] at ht ⊢; linarith
      · field_simp [hl2]; ring
    rw [hsurj]; exact convex_univ

private lemma convex_range_quad2_nf1 (l₁ m₁ k₁ l₂ m₂ k₂ : ℝ) :
    Convex ℝ (Set.range (fun p : ℝ × ℝ ↦
      (p.1 ^ 2 - p.2 ^ 2 + l₁ * p.1 + m₁ * p.2 + k₁,
       2 * p.1 * p.2 + l₂ * p.1 + m₂ * p.2 + k₂))) := by
  let s₀ := -l₁ / 2; let t₀ := -l₂ / 2
  let α := m₁ - 2 * t₀; let β := m₂ + 2 * s₀
  let c₁ := s₀ ^ 2 - t₀ ^ 2 + l₁ * s₀ + m₁ * t₀ + k₁
  let c₂ := 2 * s₀ * t₀ + l₂ * s₀ + m₂ * t₀ + k₂
  refine convex_range_of_surj_precomp
    (fun q : ℝ × ℝ ↦ (q.1 ^ 2 - q.2 ^ 2 + α * q.2 + c₁, 2 * q.1 * q.2 + β * q.2 + c₂))
    (surj_affine2 1 0 s₀ 0 1 t₀ (by norm_num)) (fun q ↦ by
      dsimp [α, β, c₁, c₂, s₀, t₀]; ext <;> simp <;> ring) ?_
  refine convex_range_shift2
    (fun q : ℝ × ℝ ↦ (q.1 ^ 2 - q.2 ^ 2 + α * q.2, 2 * q.1 * q.2 + β * q.2)) c₁ c₂ ?_
  rw [range_quad2_nf1_univ]; exact convex_univ

private lemma convex_range_quad2_nf2_general (l₁ m₁ k₁ l₂ m₂ k₂ : ℝ) :
    Convex ℝ (Set.range (fun p : ℝ × ℝ ↦
      (p.1 ^ 2 + l₁ * p.1 + m₁ * p.2 + k₁, p.2 ^ 2 + l₂ * p.1 + m₂ * p.2 + k₂))) := by
  let s₀ := -l₁ / 2; let t₀ := -m₂ / 2
  let c₁ := s₀ ^ 2 + l₁ * s₀ + m₁ * t₀ + k₁; let c₂ := t₀ ^ 2 + l₂ * s₀ + m₂ * t₀ + k₂
  refine convex_range_of_surj_precomp
    (fun q : ℝ × ℝ ↦ (q.1 ^ 2 + m₁ * q.2 + c₁, q.2 ^ 2 + l₂ * q.1 + c₂))
    (surj_affine2 1 0 s₀ 0 1 t₀ (by norm_num))
    (fun q ↦ by dsimp [c₁, c₂, s₀, t₀]; ext <;> simp <;> ring)
    (convex_range_shift2 _ c₁ c₂ (convex_range_quad2_nf2 m₁ l₂))

private lemma convex_range_quad2_std (δ l₁ m₁ k₁ l₂ m₂ k₂ : ℝ) :
    Convex ℝ (Set.range (fun p : ℝ × ℝ ↦
      (p.1 ^ 2 + δ * p.2 ^ 2 + l₁ * p.1 + m₁ * p.2 + k₁,
       p.1 * p.2 + l₂ * p.1 + m₂ * p.2 + k₂))) := by
  rcases lt_trichotomy δ 0 with hneg | rfl | hpos
  · set r := Real.sqrt (-δ)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
    have hr_sq : r ^ 2 = -δ := Real.sq_sqrt (by linarith)
    refine convex_range_of_surj_precomp
      (fun q : ℝ × ℝ ↦ (q.1 ^ 2 - q.2 ^ 2 + l₁ * q.1 + (m₁ / r) * q.2 + k₁,
        (1 / r) * q.1 * q.2 + l₂ * q.1 + (m₂ / r) * q.2 + k₂))
      (surj_affine2 1 0 0 0 (1 / r) 0 (by simp [hr_pos.ne'])) (fun q ↦ by
        ext
        · simp; field_simp [hr_pos.ne']; rw [show δ = -r ^ 2 by linarith]; ring
        · simp; ring) ?_
    refine convex_range_of_linear_equiv 1 0 0 (2 * r) (by nlinarith)
      (g := fun p : ℝ × ℝ ↦ (p.1 ^ 2 - p.2 ^ 2 + l₁ * p.1 + (m₁ / r) * p.2 + k₁,
        2 * p.1 * p.2 + (2 * r * l₂) * p.1 + (2 * m₂) * p.2 + (2 * r * k₂)))
      (fun p ↦ by ext <;> simp; field_simp [hr_pos.ne']) (convex_range_quad2_nf1 _ _ _ _ _ _)
  · refine convex_range_of_linear_equiv 0 1 1 0 (by norm_num)
      (g := fun p : ℝ × ℝ ↦ (p.1 * p.2 + l₂ * p.1 + m₂ * p.2 + k₂,
        p.1 ^ 2 + l₁ * p.1 + m₁ * p.2 + k₁)) (fun p ↦ by ext <;> simp) ?_
    refine convex_range_of_surj_precomp _ (surj_affine2 0 1 0 1 0 0 (by norm_num))
      (fun q ↦ by ext <;> simp <;> ring) (convex_range_quad2_nf3 m₂ l₂ k₂ m₁ l₁ k₁)
  · set r := Real.sqrt δ
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_sq : r ^ 2 = δ := Real.sq_sqrt hpos.le
    refine convex_range_of_surj_precomp
      (fun q : ℝ × ℝ ↦ (q.1 ^ 2 + q.2 ^ 2 + l₁ * q.1 + (m₁ / r) * q.2 + k₁,
        (1 / r) * q.1 * q.2 + l₂ * q.1 + (m₂ / r) * q.2 + k₂))
      (surj_affine2 1 0 0 0 (1 / r) 0 (by simp [hr_pos.ne'])) (fun q ↦ by
        ext
        · simp; field_simp [hr_pos.ne']; rw [show δ = r ^ 2 by linarith]; ring
        · simp; ring) ?_
    refine convex_range_of_linear_equiv 1 (2 * r) 1 (-2 * r) (by linarith)
      (g := fun p : ℝ × ℝ ↦ ((p.1 + p.2) ^ 2 + (l₁ + 2 * r * l₂) * p.1 +
          (m₁ / r + 2 * m₂) * p.2 + (k₁ + 2 * r * k₂),
        (p.1 - p.2) ^ 2 + (l₁ - 2 * r * l₂) * p.1 +
          (m₁ / r - 2 * m₂) * p.2 + (k₁ - 2 * r * k₂)))
      (fun p ↦ by ext <;> simp <;> field_simp [hr_pos.ne'] <;> ring) ?_
    let a₁ := (l₁ + 2 * r * l₂) / 2; let b₁ := (m₁ / r + 2 * m₂) / 2
    let a₂ := (l₁ - 2 * r * l₂) / 2; let b₂ := (m₁ / r - 2 * m₂) / 2
    refine convex_range_of_surj_precomp
      (fun q : ℝ × ℝ ↦ (q.1 ^ 2 + (a₁ + b₁) * q.1 + (a₁ - b₁) * q.2 + (k₁ + 2 * r * k₂),
        q.2 ^ 2 + (a₂ + b₂) * q.1 + (a₂ - b₂) * q.2 + (k₁ - 2 * r * k₂)))
      (surj_affine2 (1 / 2) (1 / 2) 0 (1 / 2) (-1 / 2) 0 (by norm_num))
      (fun q ↦ by dsimp [a₁, b₁, a₂, b₂]; ext <;> simp <;> ring)
      (convex_range_quad2_nf2_general _ _ _ _ _ _)

private lemma convex_range_quad2_special (a₁ b₁ c₁ l₁ m₁ k₁ b₂ c₂ l₂ m₂ k₂ : ℝ)
    (ha1 : a₁ ≠ 0) (hc2 : c₂ ≠ 0) :
    Convex ℝ (Set.range (fun p : ℝ × ℝ ↦
      (a₁ * p.1 ^ 2 + b₁ * p.1 * p.2 + c₁ * p.2 ^ 2 + l₁ * p.1 + m₁ * p.2 + k₁,
       b₂ * p.1 * p.2 + c₂ * p.2 ^ 2 + l₂ * p.1 + m₂ * p.2 + k₂))) := by
  let β := b₁ / (2 * a₁)
  refine convex_range_of_surj_precomp
    (fun q : ℝ × ℝ ↦
      (a₁ * q.1 ^ 2 + (c₁ - a₁ * β ^ 2) * q.2 ^ 2 + l₁ * q.1 + (m₁ - l₁ * β) * q.2 + k₁,
       b₂ * q.1 * q.2 + (c₂ - b₂ * β) * q.2 ^ 2 + l₂ * q.1 + (m₂ - l₂ * β) * q.2 + k₂))
    (surj_affine2 1 (-β) 0 0 1 0 (by norm_num))
    (fun q ↦ by dsimp [β]; ext <;> simp <;> field_simp [ha1] <;> ring) ?_
  set c₁' := c₁ - a₁ * β ^ 2; set c₂' := c₂ - b₂ * β
  by_cases hb2 : b₂ = 0
  · subst hb2
    have hc2' : c₂' ≠ 0 := by dsimp [c₂'] at *; simpa using hc2
    refine convex_range_of_linear_equiv (1 / a₁) (-c₁' / (a₁ * c₂')) 0 (1 / c₂')
      (by simp [ha1, hc2'])
      (g := fun p : ℝ × ℝ ↦
        (p.1 ^ 2 + (l₁ / a₁ - c₁' * l₂ / (a₁ * c₂')) * p.1 +
          ((m₁ - l₁ * β) / a₁ - c₁' * (m₂ - l₂ * β) / (a₁ * c₂')) * p.2 +
          (k₁ / a₁ - c₁' * k₂ / (a₁ * c₂')),
         p.2 ^ 2 + (l₂ / c₂') * p.1 + ((m₂ - l₂ * β) / c₂') * p.2 + k₂ / c₂'))
      (fun p ↦ by ext <;> [(simp; field_simp [ha1, hc2']; ring); (simp; field_simp [hc2'])])
      (convex_range_quad2_nf2_general _ _ _ _ _ _)
  · let γ := c₂' / b₂; let M₁ := m₁ - l₁ * β - l₁ * γ; let M₂ := m₂ - l₂ * β - l₂ * γ
    refine convex_range_of_surj_precomp
      (fun q : ℝ × ℝ ↦ (a₁ * q.1 ^ 2 - 2 * a₁ * γ * q.1 * q.2 + (c₁' + a₁ * γ ^ 2) * q.2 ^ 2 +
          l₁ * q.1 + M₁ * q.2 + k₁, b₂ * q.1 * q.2 + l₂ * q.1 + M₂ * q.2 + k₂))
      (surj_affine2 1 (-γ) 0 0 1 0 (by norm_num))
      (fun q ↦ by dsimp [γ, M₁, M₂]; ext <;> simp <;> field_simp [hb2] <;> ring) ?_
    set δ := c₁' + a₁ * γ ^ 2
    refine convex_range_of_linear_equiv (1 / a₁) (2 * γ / b₂) 0 (1 / b₂) (by simp [ha1, hb2])
      (g := fun p : ℝ × ℝ ↦ (p.1 ^ 2 + (δ / a₁) * p.2 ^ 2 + (l₁ / a₁ + 2 * γ * l₂ / b₂) * p.1 +
          (M₁ / a₁ + 2 * γ * M₂ / b₂) * p.2 + (k₁ / a₁ + 2 * γ * k₂ / b₂),
         p.1 * p.2 + (l₂ / b₂) * p.1 + (M₂ / b₂) * p.2 + k₂ / b₂))
      (fun p ↦ by ext <;> [(simp; field_simp [ha1, hb2]; ring); (simp; field_simp [hb2])])
      (convex_range_quad2_std _ _ _ _ _ _ _)

private lemma quadBilin_add_mat {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    quadBilin (Θ₁ + Θ₂) x y = quadBilin Θ₁ x y + quadBilin Θ₂ x y := by
  change inner ℝ x (WithLp.toLp 2 ((Θ₁.toMatrix + Θ₂.toMatrix) *ᵥ y.ofLp)) =
    inner ℝ x (WithLp.toLp 2 (Θ₁.toMatrix *ᵥ y.ofLp)) +
      inner ℝ x (WithLp.toLp 2 (Θ₂.toMatrix *ᵥ y.ofLp))
  rw [Matrix.add_mulVec]
  exact inner_add_right x (WithLp.toLp 2 (Θ₁.toMatrix *ᵥ y.ofLp))
    (WithLp.toLp 2 (Θ₂.toMatrix *ᵥ y.ofLp))

private lemma quadHomogEval_add3 {n : ℕ} (Θ : Matrix.SymmFrobenius (Fin n))
    (x v₁ v₂ : EuclideanSpace ℝ (Fin n)) (q₁ q₂ : ℝ) :
    quadHomogEval Θ (x + q₁ • v₁ + q₂ • v₂) =
      quadHomogEval Θ v₁ * q₁ ^ 2 + (2 * quadBilin Θ v₁ v₂) * q₁ * q₂ +
        quadHomogEval Θ v₂ * q₂ ^ 2 + (2 * quadBilin Θ x v₁) * q₁ +
        (2 * quadBilin Θ x v₂) * q₂ + quadHomogEval Θ x := by
  have h1 : x + q₁ • v₁ + q₂ • v₂ = (1 : ℝ) • (x + q₁ • v₁) + q₂ • v₂ := by rw [one_smul]
  have h2 : x + q₁ • v₁ = (1 : ℝ) • x + q₁ • v₁ := by rw [one_smul]
  rw [h1, quadHomogEval_linear_comb, h2, quadHomogEval_linear_comb,
    quadBilin_add_left, quadBilin_smul_left, quadBilin_smul_left]; ring

/-- Convexity of the joint range when $\Theta_1$ and $\Theta_2$ are linearly independent
(`cor:LD-necessary`). -/
theorem convex_jointRange_of_linearIndependent {n : ℕ}
    {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)} {θ₁ θ₂ : EuclideanSpace ℝ (Fin n)}
    (hli : ∀ c : ℝ × ℝ, c ≠ 0 → c.1 • Θ₁ + c.2 • Θ₂ ≠ 0) :
    Convex ℝ (jointRange Θ₁ Θ₂ θ₁ θ₂) := by
  refine convex_of_open_comb ?_
  rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ b hb_pos hb_lt1
  set xMid := (1 - b) • x₁ + b • x₂; set v₁ := x₁ - x₂; set p := quadHomog Θ₁ Θ₂ v₁
  by_cases hp : p = 0
  · refine ⟨xMid, ?_⟩
    have hcomb := quadMap_convex_comb Θ₁ Θ₂ θ₁ θ₂ x₁ x₂ b
    change (1 - b) • quadMap Θ₁ Θ₂ θ₁ θ₂ x₁ + b • quadMap Θ₁ Θ₂ θ₁ θ₂ x₂ =
      quadMap Θ₁ Θ₂ θ₁ θ₂ xMid + (b * (1 - b)) • p at hcomb
    rw [hp, smul_zero, add_zero] at hcomb; exact hcomb.symm
  · set c₀ : ℝ × ℝ := (-p.2, p.1)
    have hc₀_ne : c₀ ≠ 0 := fun h ↦
      hp (Prod.ext (congrArg Prod.snd h) (neg_eq_zero.mp (congrArg Prod.fst h)))
    set Q₀ := c₀.1 • Θ₁ + c₀.2 • Θ₂
    have hex_v₂ : ∃ v₂ : EuclideanSpace ℝ (Fin n), quadHomogEval Q₀ v₂ ≠ 0 := by
      by_contra hall; push Not at hall; apply hli c₀ hc₀_ne; ext i j
      let ei : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single i 1)
      let ej : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single j 1)
      have hlin := quadHomogEval_linear_comb Q₀ 1 1 ei ej
      rw [hall _, hall _, hall _] at hlin
      have hbil : quadBilin Q₀ ei ej = 0 := by linarith
      simp only [quadBilin, ei, ej, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hbil
      exact hbil
    rcases hex_v₂ with ⟨v₂, hv₂⟩
    let Φ : ℝ × ℝ → ℝ × ℝ := fun q ↦ quadMap Θ₁ Θ₂ θ₁ θ₂ (xMid + q.1 • v₁ + q.2 • v₂)
    let M := linMap2 p.1 p.2 c₀.1 c₀.2
    have hdet : p.1 * c₀.2 - p.2 * c₀.1 ≠ 0 := by
      dsimp [c₀]; rw [show p.1 * p.1 - p.2 * -p.2 = p.1 ^ 2 + p.2 ^ 2 by ring]
      exact fun h ↦ hp (Prod.ext (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg p.1, sq_nonneg p.2]))
        (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])))
    have hconv_MΦ : Convex ℝ (Set.range (fun q ↦ M (Φ q))) := by
      have heq_f : (fun q : ℝ × ℝ ↦ M (Φ q)) = fun q ↦
          ((p.1 * quadHomogEval Θ₁ v₁ + p.2 * quadHomogEval Θ₂ v₁) * q.1 ^ 2 +
            (2 * (p.1 * quadBilin Θ₁ v₁ v₂ + p.2 * quadBilin Θ₂ v₁ v₂)) * q.1 * q.2 +
            (p.1 * quadHomogEval Θ₁ v₂ + p.2 * quadHomogEval Θ₂ v₂) * q.2 ^ 2 +
            (p.1 * (2 * quadBilin Θ₁ xMid v₁ + inner ℝ θ₁ v₁) +
              p.2 * (2 * quadBilin Θ₂ xMid v₁ + inner ℝ θ₂ v₁)) * q.1 +
            (p.1 * (2 * quadBilin Θ₁ xMid v₂ + inner ℝ θ₁ v₂) +
              p.2 * (2 * quadBilin Θ₂ xMid v₂ + inner ℝ θ₂ v₂)) * q.2 +
            (p.1 * quadEval Θ₁ θ₁ xMid + p.2 * quadEval Θ₂ θ₂ xMid),
           (2 * quadBilin Q₀ v₁ v₂) * q.1 * q.2 + (quadHomogEval Q₀ v₂) * q.2 ^ 2 +
            (2 * quadBilin Q₀ xMid v₁ + inner ℝ (c₀.1 • θ₁ + c₀.2 • θ₂) v₁) * q.1 +
            (2 * quadBilin Q₀ xMid v₂ + inner ℝ (c₀.1 • θ₁ + c₀.2 • θ₂) v₂) * q.2 +
            (quadEval Q₀ (c₀.1 • θ₁ + c₀.2 • θ₂) xMid)) := by
        ext q
        · dsimp [M, linMap2, Φ]; simp only [quadMap_apply, quadEval_def, ← quadHomogEval_def,
            quadHomogEval_add3, inner_add_right, inner_smul_right]; ring
        · dsimp [M, linMap2, Φ]
          have hQ0_v1 : c₀.1 * quadHomogEval Θ₁ v₁ + c₀.2 * quadHomogEval Θ₂ v₁ = 0 := by
            dsimp [c₀, p]; simp only [quadHomog_apply]; ring
          have hQ0_mat (a b : EuclideanSpace ℝ (Fin n)) :
              quadBilin Q₀ a b = c₀.1 * quadBilin Θ₁ a b + c₀.2 * quadBilin Θ₂ a b := by
            dsimp [Q₀]; rw [quadBilin_add_mat, quadBilin_smul_mat, quadBilin_smul_mat]
          have hQ0_self (a : EuclideanSpace ℝ (Fin n)) :
              quadHomogEval Q₀ a = c₀.1 * quadHomogEval Θ₁ a + c₀.2 * quadHomogEval Θ₂ a := by
            rw [← quadBilin_self, hQ0_mat, quadBilin_self, quadBilin_self]
          simp only [quadMap_apply, quadEval_def, ← quadHomogEval_def]
          rw [quadHomogEval_add3 Θ₁, quadHomogEval_add3 Θ₂]
          simp only [hQ0_mat, hQ0_self, inner_add_right, inner_smul_right,
            inner_add_left, inner_smul_left, RCLike.conj_to_real]
          linear_combination q.1 ^ 2 * hQ0_v1
      rw [heq_f]; refine convex_range_quad2_special _ _ _ _ _ _ _ _ _ _ _ ?_ hv₂
      have : p.1 * quadHomogEval Θ₁ v₁ + p.2 * quadHomogEval Θ₂ v₁ = p.1 * c₀.2 - p.2 * c₀.1 := by
        dsimp [c₀, p]; simp only [quadHomog_apply]; ring
      rwa [this]
    have hconv_Φ : Convex ℝ (Set.range Φ) :=
      convex_range_of_linear_equiv p.1 p.2 c₀.1 c₀.2 hdet (fun _ ↦ rfl) hconv_MΦ
    have hx1_eq : Φ (b, 0) = quadMap Θ₁ Θ₂ θ₁ θ₂ x₁ := by
      dsimp [Φ, xMid, v₁]; congr 1; ext i
      simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]; ring
    have hx2_eq : Φ (-(1 - b), 0) = quadMap Θ₁ Θ₂ θ₁ θ₂ x₂ := by
      dsimp [Φ, xMid, v₁]; congr 1; ext i
      simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]; ring
    rw [← hx1_eq, ← hx2_eq]
    rcases hconv_Φ ⟨(b, 0), rfl⟩ ⟨(-(1 - b), 0), rfl⟩ (by linarith : (0 : ℝ) ≤ 1 - b) hb_pos.le
        (by ring : (1 - b) + b = 1) with ⟨q, hq⟩
    exact ⟨xMid + q.1 • v₁ + q.2 • v₂, hq⟩

private def extTheta {n : ℕ} (Θ : Matrix.SymmFrobenius (Fin n)) (c : ℝ) :
    Matrix.SymmFrobenius (Fin (n + 1)) :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.of fun i j ↦ Fin.cases (Fin.cases c (fun _ ↦ 0) j)
      (fun i' ↦ Fin.cases 0 (fun j' ↦ Θ.toMatrix i' j') j) i)
    (by ext i j; refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
      simp [Θ.toMatrix_apply_comm])

private def extVec {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.cases 0 θ.ofLp)

private lemma jointRange_ext_eq_add_ray {n : ℕ}
    (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)) (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (d : ℝ × ℝ) :
    jointRange (extTheta Θ₁ d.1) (extTheta Θ₂ d.2) (extVec θ₁) (extVec θ₂) =
      jointRange Θ₁ Θ₂ θ₁ θ₂ + {t • d | t ∈ Set.Ici (0 : ℝ)} := by
  have heval : ∀ (Θ : Matrix.SymmFrobenius (Fin n)) (θ : EuclideanSpace ℝ (Fin n)) (c : ℝ)
      (z : EuclideanSpace ℝ (Fin (n + 1))),
      quadEval (extTheta Θ c) (extVec θ) z =
        quadEval Θ θ (WithLp.toLp 2 (fun i ↦ z.ofLp i.succ)) + z.ofLp 0 ^ 2 * c := by
    intro Θ θ c z
    have h00 : (extTheta Θ c).toMatrix 0 0 = c := rfl
    have h0s : ∀ j : Fin n, (extTheta Θ c).toMatrix 0 j.succ = 0 := fun _ ↦ rfl
    have hs0 : ∀ i : Fin n, (extTheta Θ c).toMatrix i.succ 0 = 0 := fun _ ↦ rfl
    have hss : ∀ i j : Fin n, (extTheta Θ c).toMatrix i.succ j.succ = Θ.toMatrix i j :=
      fun _ _ ↦ rfl
    simp only [quadEval_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ, h00, h0s, hs0, hss, extVec, Fin.cases_zero, Fin.cases_succ,
      mul_zero, Finset.sum_const_zero, zero_mul, zero_add, add_zero]; ring
  ext y; rw [mem_jointRange_iff, mem_add_ray_iff]; constructor
  · rintro ⟨z, rfl⟩
    refine ⟨WithLp.toLp 2 (fun i ↦ z.ofLp i.succ), z.ofLp 0 ^ 2, sq_nonneg _, ?_⟩
    ext <;> simp [quadMap_apply, heval]
  · rintro ⟨x, t, ht, rfl⟩
    refine ⟨WithLp.toLp 2 (Fin.cases (Real.sqrt t) x.ofLp), ?_⟩
    ext <;> simp [quadMap_apply, heval, Real.sq_sqrt ht]

private lemma quadHomog_eq_smul_of_condB2 {n : ℕ}
    {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)} {d : ℝ × ℝ} (hd : d ≠ 0)
    (hB2 : CondB2 Θ₁ Θ₂ d) (x : EuclideanSpace ℝ (Fin n)) :
    quadHomog Θ₁ Θ₂ x =
      ((d.1 * quadHomogEval Θ₁ x + d.2 * quadHomogEval Θ₂ x) / (d.1 ^ 2 + d.2 ^ 2)) • d := by
  have hdn2 : d.1 ^ 2 + d.2 ^ 2 ≠ 0 := fun h ↦ hd (Prod.ext
    (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg d.1, sq_nonneg d.2]))
    (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg d.1, sq_nonneg d.2])))
  have hb2_1 : d.2 * quadHomogEval Θ₁ x = d.1 * quadHomogEval Θ₂ x := by
    have := congrArg (fun M ↦ quadHomogEval M x) hB2
    rwa [quadHomogEval_smul_mat, quadHomogEval_smul_mat] at this
  ext <;> simp only [quadHomog_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · rw [div_mul_eq_mul_div, eq_div_iff hdn2]; linear_combination d.2 * hb2_1
  · rw [div_mul_eq_mul_div, eq_div_iff hdn2]; linear_combination (-d.1) * hb2_1

private lemma ray_convex_of_condC2 {n : ℕ}
    {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)} {θ₁ θ₂ : EuclideanSpace ℝ (Fin n)}
    {d : ℝ × ℝ} (hC2 : CondC2 Θ₁ Θ₂ d) :
    Convex ℝ (jointRange Θ₁ Θ₂ θ₁ θ₂ + {t • d | t ∈ Set.Ici (0 : ℝ)}) := by
  rw [← jointRange_ext_eq_add_ray]
  refine convex_jointRange_of_linearIndependent fun c hc hzero ↦ ?_
  have hc0 : c.1 * d.1 + c.2 * d.2 = 0 :=
    congrArg (fun M : Matrix.SymmFrobenius (Fin (n + 1)) ↦ M.toMatrix 0 0) hzero
  have hc_sub : c.1 • Θ₁ + c.2 • Θ₂ = 0 := by
    ext i j
    exact congrArg (fun M : Matrix.SymmFrobenius (Fin (n + 1)) ↦ M.toMatrix i.succ j.succ) hzero
  have hc₂ : c.2 = 0 := by
    by_contra h2; apply hC2; apply sub_eq_zero.mp
    refine (smul_eq_zero.mp ?_).resolve_left h2; ext i j
    have hij : c.1 * Θ₁.toMatrix i j + c.2 * Θ₂.toMatrix i j = 0 :=
      congrArg (fun M : Matrix.SymmFrobenius (Fin n) ↦ M.toMatrix i j) hc_sub
    change c.2 * (d.1 * Θ₂.toMatrix i j - d.2 * Θ₁.toMatrix i j) = 0
    linear_combination d.1 * hij - Θ₁.toMatrix i j * hc0
  have hc₁ : c.1 = 0 := by
    by_contra h1; apply hC2; refine (sub_eq_zero.mp ?_).symm
    refine (smul_eq_zero.mp ?_).resolve_left h1; ext i j
    have hij : c.1 * Θ₁.toMatrix i j + c.2 * Θ₂.toMatrix i j = 0 :=
      congrArg (fun M : Matrix.SymmFrobenius (Fin n) ↦ M.toMatrix i j) hc_sub
    change c.1 * (d.2 * Θ₁.toMatrix i j - d.1 * Θ₂.toMatrix i j) = 0
    linear_combination d.2 * hij - Θ₂.toMatrix i j * hc0
  exact hc (Prod.ext hc₁ hc₂)

private lemma inner_zero_toLp {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x (WithLp.toLp 2 (0 : Fin n → ℝ)) = 0 := inner_zero_right x

private lemma quadHomogEval_zeroMat {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    quadHomogEval (0 : Matrix.SymmFrobenius (Fin n)) x = 0 := by
  rw [quadHomogEval_def]
  change inner ℝ x (WithLp.toLp 2 ((0 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp)) = 0
  rw [Matrix.zero_mulVec, inner_zero_toLp]

private lemma quadEval_zeroMat {n : ℕ} (θ x : EuclideanSpace ℝ (Fin n)) :
    quadEval (0 : Matrix.SymmFrobenius (Fin n)) θ x = inner ℝ θ x := by
  rw [quadEval_def, ← quadHomogEval_def, quadHomogEval_zeroMat, zero_add]

private lemma quadEval_add_smul {n : ℕ} (Θ : Matrix.SymmFrobenius (Fin n))
    (θ x u : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    quadEval Θ θ (x + r • u) =
      quadEval Θ θ x + r * (2 * quadBilin Θ x u + inner ℝ θ u) + r ^ 2 * quadHomogEval Θ u := by
  rw [quadEval_def, quadEval_def, ← quadHomogEval_def, ← quadHomogEval_def,
    show x + r • u = (1 : ℝ) • x + r • u by rw [one_smul],
    quadHomogEval_linear_comb, one_pow, one_mul, inner_add_right, inner_smul_right,
    inner_smul_right]; ring

private lemma quadMap_add_kernel {n : ℕ}
    {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)} (θ₁ θ₂ : EuclideanSpace ℝ (Fin n))
    {w : EuclideanSpace ℝ (Fin n)} (hw1 : Θ₁.toMatrix *ᵥ w.ofLp = 0)
    (hw2 : Θ₂.toMatrix *ᵥ w.ofLp = 0) (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    quadMap Θ₁ Θ₂ θ₁ θ₂ (x + r • w) = quadMap Θ₁ Θ₂ θ₁ θ₂ x + r • quadLin θ₁ θ₂ w := by
  have hb (Θ : Matrix.SymmFrobenius (Fin n)) (hw : Θ.toMatrix *ᵥ w.ofLp = 0)
      (z : EuclideanSpace ℝ (Fin n)) : quadBilin Θ z w = 0 := by
    change inner ℝ z (WithLp.toLp 2 (Θ.toMatrix *ᵥ w.ofLp)) = 0; rw [hw, inner_zero_toLp]
  have hq1 : quadHomogEval Θ₁ w = 0 := hb Θ₁ hw1 w
  have hq2 : quadHomogEval Θ₂ w = 0 := hb Θ₂ hw2 w
  ext <;> simp only [quadMap_apply, quadEval_add_smul, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, quadLin_apply, hb Θ₁ hw1 x, hb Θ₂ hw2 x, hq1, hq2] <;> ring

/-- Fixed-direction convexity sufficiency (`thm:fbop-fixed-direction`, `thm:fbop-global-convexity`):
if $d \ne 0$ and at least one of `(C1)`–`(C4)` holds, then $F(\mathbb{R}^n) + \mathbb{R}_+ d$
is convex. -/
theorem ray_convex_of_C1_C4 {n : ℕ} [DecidableEq (Fin n)]
    {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)} {θ₁ θ₂ : EuclideanSpace ℝ (Fin n)}
    {d : ℝ × ℝ} (hd : d ≠ 0)
    (hC : CondC1 Θ₁ Θ₂ θ₁ θ₂ ∨ CondC2 Θ₁ Θ₂ d ∨ CondC3 Θ₁ Θ₂ d ∨ CondC4 Θ₁ Θ₂ θ₁ θ₂ d) :
    Convex ℝ (jointRange Θ₁ Θ₂ θ₁ θ₂ + {t • d | t ∈ Set.Ici (0 : ℝ)}) := by
  have hdn2 : 0 < d.1 ^ 2 + d.2 ^ 2 := lt_of_le_of_ne (by positivity) fun h ↦ hd (Prod.ext
    (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg d.1, sq_nonneg d.2]))
    (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg d.1, sq_nonneg d.2])))
  rcases hC with hC1 | hC2 | hC3 | hC4
  · dsimp [CondC1] at hC1; rw [condB1_def] at hC1; push Not at hC1
    rcases hC1 with ⟨w, hw, hvw⟩
    have hw_inf := Submodule.mem_inf.mp (commonKernel_def Θ₁ Θ₂ ▸ hw)
    have hw1 : Θ₁.toMatrix *ᵥ w.ofLp = 0 := by
      simpa [LinearMap.mem_ker, Matrix.toEuclideanLin] using congrArg WithLp.ofLp hw_inf.1
    have hw2 : Θ₂.toMatrix *ᵥ w.ofLp = 0 := by
      simpa [LinearMap.mem_ker, Matrix.toEuclideanLin] using congrArg WithLp.ofLp hw_inf.2
    let v : ℝ × ℝ := quadLin θ₁ θ₂ w
    have hv_ne : v ≠ 0 := fun h0 ↦ hvw (congrArg Prod.fst h0) (congrArg Prod.snd h0)
    have hmap_w := quadMap_add_kernel θ₁ θ₂ hw1 hw2
    refine convex_of_open_comb ?_
    intro y₁ hy₁ y₂ hy₂ b hb0 hb_lt1; have ha : 0 ≤ 1 - b := by linarith
    rcases (mem_add_ray_iff Θ₁ Θ₂ θ₁ θ₂ d y₁).mp hy₁ with ⟨x₁, t₁, ht₁, rfl⟩
    rcases (mem_add_ray_iff Θ₁ Θ₂ θ₁ θ₂ d y₂).mp hy₂ with ⟨x₂, t₂, ht₂, rfl⟩
    set yT := (1 - b) • quadMap Θ₁ Θ₂ θ₁ θ₂ x₁ + b • quadMap Θ₁ Θ₂ θ₁ θ₂ x₂
    have hy_decomp : (1 - b) • (quadMap Θ₁ Θ₂ θ₁ θ₂ x₁ + t₁ • d) +
        b • (quadMap Θ₁ Θ₂ θ₁ θ₂ x₂ + t₂ • d) = yT + ((1 - b) * t₁ + b * t₂) • d := by
      ext <;> simp [yT] <;> ring
    rw [hy_decomp, mem_add_ray_iff]
    suffices hgoal : ∃ (x : EuclideanSpace ℝ (Fin n)) (τ : ℝ),
        0 ≤ τ ∧ quadMap Θ₁ Θ₂ θ₁ θ₂ x + τ • d = yT by
      rcases hgoal with ⟨x, τ, hτ, hx⟩
      exact ⟨x, τ + ((1 - b) * t₁ + b * t₂), by positivity, by rw [add_smul, ← add_assoc, hx]⟩
    let detDV := d.1 * v.2 - d.2 * v.1
    by_cases hdet : detDV = 0
    · let φ : ℝ → ℝ := fun s ↦ -d.2 * (quadMap Θ₁ Θ₂ θ₁ θ₂ ((1 - s) • x₁ + s • x₂)).1 +
        d.1 * (quadMap Θ₁ Θ₂ θ₁ θ₂ ((1 - s) • x₁ + s • x₂)).2 - (-d.2 * yT.1 + d.1 * yT.2)
      have hφ_cont : Continuous φ := by
        dsimp [φ]
        simp only [quadMap_apply, quadEval_def, ← quadHomogEval_def, quadHomogEval_linear_comb,
          inner_add_right, inner_smul_right]
        fun_prop
      have hφ_comb : (1 - b) * φ 0 + b * φ 1 = 0 := by dsimp [φ, yT]; simp; ring
      have hsign : (φ 0 ≤ 0 ∧ 0 ≤ φ 1) ∨ (φ 1 ≤ 0 ∧ 0 ≤ φ 0) := by
        rcases le_total (φ 0) 0 with h0 | h0
        · have := mul_nonpos_of_nonneg_of_nonpos ha h0; exact Or.inl ⟨h0, by nlinarith⟩
        · have := mul_nonneg ha h0; exact Or.inr ⟨by nlinarith, h0⟩
      rcases exists_root_Icc zero_le_one hφ_cont.continuousOn hsign with ⟨s, _, hs⟩
      set xs := (1 - s) • x₁ + s • x₂
      set τ₀ := (d.1 * (yT.1 - (quadMap Θ₁ Θ₂ θ₁ θ₂ xs).1) +
        d.2 * (yT.2 - (quadMap Θ₁ Θ₂ θ₁ θ₂ xs).2)) / (d.1 ^ 2 + d.2 ^ 2)
      have horth : -d.2 * (quadMap Θ₁ Θ₂ θ₁ θ₂ xs).1 + d.1 * (quadMap Θ₁ Θ₂ θ₁ θ₂ xs).2 =
          -d.2 * yT.1 + d.1 * yT.2 := by dsimp [φ] at hs; linarith
      have hdiff1 : yT.1 - (quadMap Θ₁ Θ₂ θ₁ θ₂ xs).1 = τ₀ * d.1 := by
        dsimp [τ₀]; rw [div_mul_eq_mul_div, eq_div_iff hdn2.ne']; linear_combination d.2 * horth
      have hdiff2 : yT.2 - (quadMap Θ₁ Θ₂ θ₁ θ₂ xs).2 = τ₀ * d.2 := by
        dsimp [τ₀]; rw [div_mul_eq_mul_div, eq_div_iff hdn2.ne']; linear_combination (-d.1) * horth
      let α := (d.1 * v.1 + d.2 * v.2) / (d.1 ^ 2 + d.2 ^ 2)
      have hv_eq : v = α • d := by
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, α] <;>
          rw [div_mul_eq_mul_div, eq_div_iff hdn2.ne'] <;> dsimp [detDV] at hdet
        · linear_combination (-d.2) * hdet
        · linear_combination d.1 * hdet
      have hα_ne : α ≠ 0 := fun h0 ↦ hv_ne (by rw [hv_eq, h0, zero_smul])
      refine ⟨xs + (τ₀ / α) • w, 0, le_rfl, ?_⟩
      rw [hmap_w]; change quadMap Θ₁ Θ₂ θ₁ θ₂ xs + (τ₀ / α) • v + 0 • d = yT
      rw [hv_eq, zero_smul, add_zero, smul_smul, div_mul_cancel₀ _ hα_ne]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> linarith [hdiff1, hdiff2]
    · let rFn (x : EuclideanSpace ℝ (Fin n)) := (-d.2 * (yT.1 - (quadMap Θ₁ Θ₂ θ₁ θ₂ x).1) +
        d.1 * (yT.2 - (quadMap Θ₁ Θ₂ θ₁ θ₂ x).2)) / detDV
      let τFn (x : EuclideanSpace ℝ (Fin n)) := (v.2 * (yT.1 - (quadMap Θ₁ Θ₂ θ₁ θ₂ x).1) -
        v.1 * (yT.2 - (quadMap Θ₁ Θ₂ θ₁ θ₂ x).2)) / detDV
      have hsum_τ : (1 - b) * τFn x₁ + b * τFn x₂ = 0 := by
        dsimp [τFn, yT]; field_simp [hdet]; ring
      have hpt (x : EuclideanSpace ℝ (Fin n)) (hτ : 0 ≤ τFn x) :
          ∃ (x' : EuclideanSpace ℝ (Fin n)) (τ : ℝ),
            0 ≤ τ ∧ quadMap Θ₁ Θ₂ θ₁ θ₂ x' + τ • d = yT := by
        refine ⟨x + rFn x • w, τFn x, hτ, ?_⟩; rw [hmap_w]
        change quadMap Θ₁ Θ₂ θ₁ θ₂ x + rFn x • v + τFn x • d = yT
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] <;> dsimp [rFn, τFn] <;> field_simp [show detDV ≠ 0 from hdet] <;>
          dsimp [detDV] <;> ring
      exact (le_total 0 (τFn x₁)).elim (hpt x₁) fun hτ0 ↦ hpt x₂ (by nlinarith)
  · exact ray_convex_of_condC2 hC2
  · by_cases hC2' : CondC2 Θ₁ Θ₂ d
    · exact ray_convex_of_condC2 hC2'
    · rw [not_condC2_iff_condB2] at hC2'; refine convex_of_open_comb ?_
      intro y₁ hy₁ y₂ hy₂ b hb0 hb_lt1; have ha : 0 ≤ 1 - b := by linarith
      rcases (mem_add_ray_iff Θ₁ Θ₂ θ₁ θ₂ d y₁).mp hy₁ with ⟨x₁, t₁, ht₁, rfl⟩
      rcases (mem_add_ray_iff Θ₁ Θ₂ θ₁ θ₂ d y₂).mp hy₂ with ⟨x₂, t₂, ht₂, rfl⟩
      have hqd := quadHomog_eq_smul_of_condB2 hd hC2' (x₁ - x₂)
      set qval := (d.1 * quadHomogEval Θ₁ (x₁ - x₂) +
        d.2 * quadHomogEval Θ₂ (x₁ - x₂)) / (d.1 ^ 2 + d.2 ^ 2)
      have hqd_nonneg : 0 ≤ qval := by
        by_contra hneg; push Not at hneg; apply hC3
        set r := Real.sqrt (-qval)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
        have hr_sq : r ^ 2 = -qval := Real.sq_sqrt (by linarith)
        have hq_ne : qval ≠ 0 := by linarith
        refine ⟨(1 / r) • (x₁ - x₂), ?_⟩
        rw [quadHomog_apply, quadHomogEval_smul, quadHomogEval_smul]
        have h1 := congrArg Prod.fst hqd; have h2 := congrArg Prod.snd hqd
        simp only [quadHomog_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
        ext <;> dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        · rw [h1, one_div, inv_pow, hr_sq]; field_simp [hr_pos.ne', hq_ne]
        · rw [h2, one_div, inv_pow, hr_sq]; field_simp [hr_pos.ne', hq_ne]
      rw [mem_add_ray_iff]
      refine ⟨(1 - b) • x₁ + b • x₂, b * (1 - b) * qval + ((1 - b) * t₁ + b * t₂),
        by positivity, ?_⟩
      have hcomb := quadMap_convex_comb Θ₁ Θ₂ θ₁ θ₂ x₁ x₂ b; rw [hqd, ← mul_smul] at hcomb
      rw [add_smul, ← add_assoc, ← hcomb]; ext <;> simp <;> ring
  · by_cases hC2' : CondC2 Θ₁ Θ₂ d
    · exact ray_convex_of_condC2 hC2'
    · rw [not_condC2_iff_condB2] at hC2'
      rcases hC4 with ⟨u, hu_hom, hu_lin⟩
      refine convex_of_open_comb ?_
      intro y₁ hy₁ y₂ hy₂ b hb0 hb_lt1; have ha : 0 ≤ 1 - b := by linarith
      rcases (mem_add_ray_iff Θ₁ Θ₂ θ₁ θ₂ d y₁).mp hy₁ with ⟨x₁, t₁, ht₁, rfl⟩
      rcases (mem_add_ray_iff Θ₁ Θ₂ θ₁ θ₂ d y₂).mp hy₂ with ⟨x₂, t₂, ht₂, rfl⟩
      have hqd := quadHomog_eq_smul_of_condB2 hd hC2' (x₁ - x₂)
      set qval := (d.1 * quadHomogEval Θ₁ (x₁ - x₂) +
        d.2 * quadHomogEval Θ₂ (x₁ - x₂)) / (d.1 ^ 2 + d.2 ^ 2)
      set xMid := (1 - b) • x₁ + b • x₂
      let L₁ := 2 * quadBilin Θ₁ xMid u + inner ℝ θ₁ u
      let L₂ := 2 * quadBilin Θ₂ xMid u + inner ℝ θ₂ u
      have hL_orth : d.1 * L₂ = d.2 * L₁ := by
        have hbil : d.1 * quadBilin Θ₂ xMid u = d.2 * quadBilin Θ₁ xMid u := by
          have := (congrArg (fun M ↦ quadBilin M xMid u) hC2').symm
          rwa [quadBilin_smul_mat, quadBilin_smul_mat] at this
        dsimp [L₁, L₂]; linarith [hu_lin]
      have hu1 : quadHomogEval Θ₁ u = -d.1 := congrArg Prod.fst hu_hom
      have hu2 : quadHomogEval Θ₂ u = -d.2 := congrArg Prod.snd hu_hom
      have hshift_u : ∀ r : ℝ, quadMap Θ₁ Θ₂ θ₁ θ₂ (xMid + r • u) =
          quadMap Θ₁ Θ₂ θ₁ θ₂ xMid +
            ((r * (d.1 * L₁ + d.2 * L₂)) / (d.1 ^ 2 + d.2 ^ 2) - r ^ 2) • d := by
        intro r
        have hnum1 : r * (d.1 * L₁ + d.2 * L₂) * d.1 = r * L₁ * (d.1 ^ 2 + d.2 ^ 2) := by
          linear_combination (d.2 * r) * hL_orth
        have hnum2 : r * (d.1 * L₁ + d.2 * L₂) * d.2 = r * L₂ * (d.1 ^ 2 + d.2 ^ 2) := by
          linear_combination (-d.1 * r) * hL_orth
        ext <;> simp only [quadMap_apply, quadEval_add_smul, hu1, hu2, Prod.fst_add,
          Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        · rw [sub_mul, div_mul_eq_mul_div, hnum1, mul_div_cancel_right₀ _ hdn2.ne']
          dsimp [L₁]; ring
        · rw [sub_mul, div_mul_eq_mul_div, hnum2, mul_div_cancel_right₀ _ hdn2.ne']
          dsimp [L₂]; ring
      let C₀ := b * (1 - b) * qval; let L := -(d.1 * L₁ + d.2 * L₂) / (d.1 ^ 2 + d.2 ^ 2)
      rcases exists_quad_eq L (le_max_left 0 (-C₀)) with ⟨K, hK⟩
      rw [mem_add_ray_iff]
      refine ⟨xMid + K • u, (C₀ + K ^ 2 + L * K) + ((1 - b) * t₁ + b * t₂), by
        linarith [le_max_right (0 : ℝ) (-C₀), show (0 : ℝ) ≤ (1 - b) * t₁ + b * t₂ by positivity],
        ?_⟩
      have hcomb := quadMap_convex_comb Θ₁ Θ₂ θ₁ θ₂ x₁ x₂ b; rw [hqd, ← mul_smul] at hcomb
      have hLK : ((K * (d.1 * L₁ + d.2 * L₂)) / (d.1 ^ 2 + d.2 ^ 2) - K ^ 2) +
          (C₀ + K ^ 2 + L * K) = C₀ := by dsimp [L]; field_simp [hdn2.ne']; ring
      rw [hshift_u K]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · have h1 := congrArg Prod.fst hcomb
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h1
        linear_combination -h1 + d.1 * hLK
      · have h2 := congrArg Prod.snd hcomb
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h2
        linear_combination -h2 + d.2 * hLK

private lemma convex_jointRange_of_quad_zero {n : ℕ} [DecidableEq (Fin n)]
    {Θ₂ : Matrix.SymmFrobenius (Fin n)} {θ₁ θ₂ : EuclideanSpace ℝ (Fin n)}
    (h : ∀ d : ℝ × ℝ, d ≠ 0 →
      CondC1 (0 : Matrix.SymmFrobenius (Fin n)) Θ₂ θ₁ θ₂ ∨
        CondC2 (0 : Matrix.SymmFrobenius (Fin n)) Θ₂ d ∨
        CondC3 (0 : Matrix.SymmFrobenius (Fin n)) Θ₂ d ∨
        CondC4 (0 : Matrix.SymmFrobenius (Fin n)) Θ₂ θ₁ θ₂ d) :
    Convex ℝ (jointRange (0 : Matrix.SymmFrobenius (Fin n)) Θ₂ θ₁ θ₂) := by
  by_cases hC1 : CondC1 (0 : Matrix.SymmFrobenius (Fin n)) Θ₂ θ₁ θ₂
  · dsimp [CondC1] at hC1; rw [condB1_def] at hC1; push Not at hC1
    rcases hC1 with ⟨w, hw, hvw⟩
    have hw_inf := Submodule.mem_inf.mp (commonKernel_def _ Θ₂ ▸ hw)
    have hw1 : (0 : Matrix.SymmFrobenius (Fin n)).toMatrix *ᵥ w.ofLp = 0 := by
      change (0 : Matrix (Fin n) (Fin n) ℝ) *ᵥ w.ofLp = 0; simp
    have hw2 : Θ₂.toMatrix *ᵥ w.ofLp = 0 := by
      simpa [LinearMap.mem_ker, Matrix.toEuclideanLin] using congrArg WithLp.ofLp hw_inf.2
    let v := quadLin θ₁ θ₂ w
    have hv_ne : v ≠ 0 := fun h0 ↦ hvw (congrArg Prod.fst h0) (congrArg Prod.snd h0)
    have heq : jointRange (0 : Matrix.SymmFrobenius (Fin n)) Θ₂ θ₁ θ₂ =
        jointRange (0 : Matrix.SymmFrobenius (Fin n)) Θ₂ θ₁ θ₂ + {t • v | t ∈ Set.Ici (0 : ℝ)} := by
      ext y; rw [mem_jointRange_iff, mem_add_ray_iff]; constructor
      · rintro ⟨x, rfl⟩; exact ⟨x, 0, le_rfl, by simp⟩
      · rintro ⟨x, t, _, rfl⟩; exact ⟨x + t • w, quadMap_add_kernel θ₁ θ₂ hw1 hw2 x t⟩
    rw [heq]; exact ray_convex_of_C1_C4 hv_ne (Or.inl fun hb1 ↦ hvw (hb1 w hw).1 (hb1 w hw).2)
  · refine convex_of_open_comb ?_
    rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ b hb0 hb_lt1; have ha : 0 < 1 - b := by linarith
    set xMid := (1 - b) • x₁ + b • x₂; set q := quadHomogEval Θ₂ (x₁ - x₂)
    set δ := b * (1 - b) * q
    have hcomb : (1 - b) • quadMap (0 : Matrix.SymmFrobenius (Fin n)) Θ₂ θ₁ θ₂ x₁ +
        b • quadMap (0 : Matrix.SymmFrobenius (Fin n)) Θ₂ θ₁ θ₂ x₂ =
        (inner ℝ θ₁ xMid, quadEval Θ₂ θ₂ xMid + δ) := by
      have hc := quadMap_convex_comb (0 : Matrix.SymmFrobenius (Fin n)) Θ₂ θ₁ θ₂ x₁ x₂ b
      ext
      · have h1 := congrArg Prod.fst hc
        simp only [quadMap_apply, quadEval_zeroMat, quadHomog_apply, quadHomogEval_zeroMat,
          Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, add_zero] at h1 ⊢
        rw [inner_add_right, inner_smul_right, inner_smul_right]
      · have h2 := congrArg Prod.snd hc
        simp only [quadMap_apply, quadHomog_apply, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          at h2 ⊢
        exact h2
    rw [hcomb]
    have hsolve : ∀ (s : ℝ), (s = 1 ∨ s = -1) → 0 < s * δ →
        ∃ x, quadMap (0 : Matrix.SymmFrobenius (Fin n)) Θ₂ θ₁ θ₂ x =
          (inner ℝ θ₁ xMid, quadEval Θ₂ θ₂ xMid + δ) := by
      intro s hs hpos
      have hsq : 0 < s * q := by nlinarith [mul_pos hb0 ha]
      have hq_ne : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hsq; exact lt_irrefl 0 hsq
      rcases h (0, -s) (by rcases hs with rfl | rfl <;> simp) with
          h1 | h2 | h3 | ⟨u, hu_hom, hu_lin⟩
      · exact absurd h1 hC1
      · dsimp [CondC2] at h2; simp at h2
      · exfalso; apply h3
        set r := Real.sqrt (s * q); have hr_sq : r ^ 2 = s * q := Real.sq_sqrt hsq.le
        have hq_eq : quadHomogEval Θ₂ (x₁ - x₂) = q := rfl
        refine ⟨(1 / r) • (x₁ - x₂), ?_⟩
        ext <;> simp only [quadHomog_apply, quadHomogEval_zeroMat, quadHomogEval_smul,
          one_div, inv_pow, hr_sq, hq_eq]
        · simp
        · rcases hs with rfl | rfl
          · simp only [one_mul, neg_neg, inv_mul_cancel₀ hq_ne]
          · simp only [neg_one_mul]; field_simp [hq_ne]
      · have hu1 : inner ℝ θ₁ u = 0 := by rcases hs with rfl | rfl <;> simp at hu_lin <;> linarith
        have hu2 : quadHomogEval Θ₂ u = s := by
          have := congrArg Prod.snd hu_hom; simp only [quadHomog_apply, neg_neg] at this; exact this
        rcases exists_quad_eq (s * (2 * quadBilin Θ₂ xMid u + inner ℝ θ₂ u)) hpos.le with ⟨r, hr⟩
        refine ⟨xMid + r • u, ?_⟩
        ext
        · simp only [quadMap_apply, quadEval_zeroMat, inner_add_right, inner_smul_right, hu1]; ring
        · simp only [quadMap_apply, quadEval_add_smul, hu2]; rcases hs with rfl | rfl <;> linarith
    rcases lt_trichotomy δ 0 with hδ_neg | hδ0 | hδ_pos
    · exact hsolve (-1) (Or.inr rfl) (by linarith)
    · exact ⟨xMid, by ext <;> simp [quadMap_apply, quadEval_zeroMat, hδ0]⟩
    · exact hsolve 1 (Or.inl rfl) (by linarith)

/-- Global convexity sufficiency (`thm:fbop-global-convexity`): if for every $d \ne 0$ at least
one of `(C1)`–`(C4)` holds, then $F(\mathbb{R}^n)$ is convex. -/
theorem jointRange_convex_of_forall_C1_C4 {n : ℕ} [DecidableEq (Fin n)]
    {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)} {θ₁ θ₂ : EuclideanSpace ℝ (Fin n)}
    (h : ∀ d : ℝ × ℝ, d ≠ 0 →
      CondC1 Θ₁ Θ₂ θ₁ θ₂ ∨ CondC2 Θ₁ Θ₂ d ∨ CondC3 Θ₁ Θ₂ d ∨ CondC4 Θ₁ Θ₂ θ₁ θ₂ d) :
    Convex ℝ (jointRange Θ₁ Θ₂ θ₁ θ₂) := by
  by_cases hli : ∀ c : ℝ × ℝ, c ≠ 0 → c.1 • Θ₁ + c.2 • Θ₂ ≠ 0
  · exact convex_jointRange_of_linearIndependent hli
  · push Not at hli; rcases hli with ⟨c, hc, hczero⟩
    by_cases hc1 : c.1 ≠ 0
    · let α := -c.2 / c.1
      have hΘ₁' : Θ₁ = α • Θ₂ := by
        have hmul := congrArg (fun M ↦ (1 / c.1) • M) hczero
        simp only [smul_add, smul_smul, smul_zero, one_div_mul_cancel hc1, one_smul] at hmul
        exact (eq_neg_of_add_eq_zero_left hmul).trans
          (by rw [← neg_smul]; congr 1; dsimp [α]; ring)
      let L := linMap2 1 (-α) 0 1
      have hpre : jointRange Θ₁ Θ₂ θ₁ θ₂ =
          L ⁻¹' jointRange (0 : Matrix.SymmFrobenius (Fin n)) Θ₂ (θ₁ - α • θ₂) θ₂ := by
        ext y; simp only [Set.mem_preimage, mem_jointRange_iff]; constructor
        · rintro ⟨x, rfl⟩; refine ⟨x, ?_⟩
          ext <;> simp only [L, linMap2, LinearMap.coe_mk, AddHom.coe_mk, quadMap_apply,
            quadEval_def, ← quadHomogEval_def, hΘ₁', quadHomogEval_smul_mat, inner_sub_left,
            inner_smul_left, RCLike.conj_to_real]
          · simp [quadHomogEval_zeroMat]; ring
          · simp
        · rintro ⟨x, hx⟩; refine ⟨x, ?_⟩
          have h1 := congrArg Prod.fst hx; have h2 := congrArg Prod.snd hx
          simp only [L, linMap2, LinearMap.coe_mk, AddHom.coe_mk, quadMap_apply, quadEval_zeroMat,
            inner_sub_left, inner_smul_left, RCLike.conj_to_real, one_mul, zero_mul,
            zero_add] at h1 h2
          ext <;> simp only [quadMap_apply, quadEval_def, ← quadHomogEval_def, hΘ₁',
            quadHomogEval_smul_mat]
          · change quadEval Θ₂ θ₂ x = y.2 at h2; rw [quadEval_def, ← quadHomogEval_def] at h2
            linear_combination h1 + α * h2
          · exact h2
      rw [hpre]; refine (convex_jointRange_of_quad_zero fun d hd ↦ ?_).linear_preimage L
      let d' : ℝ × ℝ := (d.1 + α * d.2, d.2)
      have hd' : d' ≠ 0 := fun h0 ↦ hd (by
        have h2 : d.2 = 0 := congrArg Prod.snd h0
        have h1 := congrArg Prod.fst h0
        dsimp [d'] at h1; rw [h2, mul_zero, add_zero] at h1; exact Prod.ext h1 h2)
      have hker_eq : commonKernel (0 : Matrix.SymmFrobenius (Fin n)) Θ₂ = commonKernel Θ₁ Θ₂ := by
        ext x; simp only [commonKernel_def, Submodule.mem_inf, LinearMap.mem_ker,
          Matrix.toEuclideanLin]
        refine ⟨fun ⟨_, h2⟩ ↦ ⟨?_, h2⟩, fun ⟨_, h2⟩ ↦ ⟨by ext i; simp, h2⟩⟩
        have h2' : Θ₂.toMatrix *ᵥ x.ofLp = 0 := congrArg WithLp.ofLp h2
        ext i; exact congrFun (hΘ₁' ▸ show (α • Θ₂.toMatrix) *ᵥ x.ofLp = 0 by
          rw [Matrix.smul_mulVec, h2', smul_zero]) i
      rcases h d' hd' with h1 | h2 | h3 | h4
      · left; intro hb1; apply h1; rw [condB1_def] at hb1 ⊢; intro x hx
        have h12 := hb1 x (hker_eq ▸ hx)
        simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real] at h12
        exact ⟨by have hx0 := h12.1; rw [h12.2, mul_zero, sub_zero] at hx0; exact hx0, h12.2⟩
      · right; left; intro h0; apply h2; dsimp [CondC2, d']
        have hd1Θ2 : d.1 • Θ₂ = 0 := by simpa using h0
        rw [hΘ₁', add_smul, smul_smul, mul_comm α d.2, ← smul_smul, hd1Θ2, zero_add]
      · right; right; left; intro hmem; apply h3; rw [mem_homogJointRange_iff] at hmem ⊢
        rcases hmem with ⟨u, hu⟩; rw [quadHomog_apply] at hu
        have hu1 := congrArg Prod.fst hu; have hu2 := congrArg Prod.snd hu; dsimp only at hu1 hu2
        have hd1 : d.1 = 0 := by rw [quadHomogEval_zeroMat] at hu1; linarith
        refine ⟨u, ?_⟩; ext <;> rw [quadHomog_apply] <;> dsimp only [d']
        · rw [hΘ₁', quadHomogEval_smul_mat, hu2, hd1]; ring
        · exact hu2
      · right; right; right; rcases h4 with ⟨u, hu_hom, hu_lin⟩
        have hu1 := congrArg Prod.fst hu_hom; have hu2 := congrArg Prod.snd hu_hom
        have hd1 : d.1 = 0 := by
          have hrel := congrArg (fun M ↦ quadHomogEval M u) hΘ₁'
          rw [quadHomogEval_smul_mat] at hrel
          simp only [quadHomog_apply] at hu1 hu2; dsimp [d'] at hu1 hu2; rw [hu1, hu2] at hrel
          linarith
        refine ⟨u, ?_, ?_⟩
        · ext <;> simp only [quadHomog_apply, quadHomogEval_zeroMat] at hu2 ⊢ <;> linarith
        · simp only [d', hd1, zero_mul, zero_add, inner_sub_left, inner_smul_left,
            RCLike.conj_to_real] at hu_lin ⊢; linarith
    · push Not at hc1
      have hΘ2_0 : Θ₂ = 0 := by
        simp only [hc1, zero_smul, zero_add] at hczero
        exact (smul_eq_zero.mp hczero).resolve_left (fun h2 ↦ hc (Prod.ext hc1 h2))
      let L := linMap2 0 1 1 0
      have hpre : jointRange Θ₁ Θ₂ θ₁ θ₂ =
          L ⁻¹' jointRange (0 : Matrix.SymmFrobenius (Fin n)) Θ₁ θ₂ θ₁ := by
        ext y; simp only [Set.mem_preimage, mem_jointRange_iff]; constructor
        · rintro ⟨x, rfl⟩; refine ⟨x, ?_⟩
          ext <;> simp [L, linMap2, quadMap_apply, quadEval_def, ← quadHomogEval_def, hΘ2_0]
        · rintro ⟨x, hx⟩; refine ⟨x, ?_⟩
          have h1 := congrArg Prod.fst hx; have h2 := congrArg Prod.snd hx
          simp only [L, linMap2, LinearMap.coe_mk, AddHom.coe_mk, quadMap_apply, quadEval_zeroMat,
            zero_mul, one_mul, zero_add, add_zero] at h1 h2
          ext <;> simp only [quadMap_apply, quadEval_def, ← quadHomogEval_def, hΘ2_0,
            quadHomogEval_zeroMat, zero_add]
          exacts [h2, h1]
      rw [hpre]; refine (convex_jointRange_of_quad_zero fun d hd ↦ ?_).linear_preimage L
      have hker_eq : commonKernel (0 : Matrix.SymmFrobenius (Fin n)) Θ₁ = commonKernel Θ₁ Θ₂ := by
        ext x; simp only [commonKernel_def, Submodule.mem_inf, LinearMap.mem_ker,
          Matrix.toEuclideanLin]
        exact ⟨fun ⟨_, h1⟩ ↦ ⟨h1, by ext i; simp [hΘ2_0]⟩, fun ⟨h1, _⟩ ↦ ⟨by ext i; simp, h1⟩⟩
      rcases h (d.2, d.1) (fun h0 ↦ hd (Prod.ext (congrArg Prod.snd h0) (congrArg Prod.fst h0)))
        with h1 | h2 | h3 | h4
      · left; intro hb1; apply h1; rw [condB1_def] at hb1 ⊢
        exact fun x hx ↦ (hb1 x (hker_eq ▸ hx)).symm
      · right; left; intro h0; apply h2
        dsimp [CondC2] at h0 ⊢; rw [hΘ2_0, smul_zero]; rw [smul_zero] at h0; exact h0.symm
      · right; right; left; intro hmem; apply h3; rw [mem_homogJointRange_iff] at hmem ⊢
        rcases hmem with ⟨u, hu⟩; refine ⟨u, ?_⟩
        ext <;> simp only [quadHomog_apply] at hu ⊢
        · exact congrArg Prod.snd hu
        · rw [hΘ2_0, quadHomogEval_zeroMat]
          simpa [quadHomogEval_zeroMat] using congrArg Prod.fst hu
      · right; right; right; rcases h4 with ⟨u, hu_hom, hu_lin⟩
        refine ⟨u, ?_, by linarith⟩
        ext <;> simp only [quadHomog_apply] at hu_hom ⊢
        · rw [quadHomogEval_zeroMat]
          simpa [hΘ2_0, quadHomogEval_zeroMat] using congrArg Prod.snd hu_hom
        · exact congrArg Prod.fst hu_hom

/-- Nonconvexity necessity (`thm:fbop-global-convexity`, `char.nonconvexity`): if
$F(\mathbb{R}^n)$ is nonconvex, then some $d \ne 0$ satisfies `(b1)`–`(b4)`. -/
theorem exists_condB_of_not_convex_jointRange {n : ℕ} [DecidableEq (Fin n)]
    {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)} {θ₁ θ₂ : EuclideanSpace ℝ (Fin n)}
    (hnc : ¬ Convex ℝ (jointRange Θ₁ Θ₂ θ₁ θ₂)) :
    ∃ d : ℝ × ℝ, d ≠ 0 ∧ CondB1 Θ₁ Θ₂ θ₁ θ₂ ∧ CondB2 Θ₁ Θ₂ d ∧
      CondB3 Θ₁ Θ₂ d ∧ CondB4 Θ₁ Θ₂ θ₁ θ₂ d := by
  by_contra hnone; push Not at hnone
  apply hnc; refine jointRange_convex_of_forall_C1_C4 fun d hd ↦ ?_
  by_contra hnot; push Not at hnot
  rw [not_condC1_iff_condB1, not_condC2_iff_condB2, not_condC3_iff_condB3,
    not_condC4_iff_condB4] at hnot
  exact hnone d hd hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2

/-! ### Section A.4: Canonical Nonconvex Shapes -/

/-- Piecewise canonical nonconvex shape $\tilde{S}_{\mathrm{JR}}$ in centered canonical
coordinates (`thm:classification`, Cases 1a, 1b, 2a, 2b). -/
def canonNonconvexShape (Δ : ℝ) (mPlus : ℕ) : Set (ℝ × ℝ) :=
  if Δ < 0 then
    if mPlus = 0 then parabolicBoundary Δ else parabolicExterior Δ
  else if Δ = 0 then
    if mPlus = 1 then {y : ℝ × ℝ | ¬ (y.2 = 0 ∧ y.1 ≠ 0)}
    else {y : ℝ × ℝ | ¬ (y.2 = 0 ∧ y.1 < 0)}
  else Set.univ

/-- Case 1a canonical shape ($\Delta < 0$, $m_+ = 0$) is the parabolic boundary. -/
theorem canonNonconvexShape_of_neg_zero {Δ : ℝ} (hΔ : Δ < 0) :
    canonNonconvexShape Δ 0 = parabolicBoundary Δ := by simp [canonNonconvexShape, hΔ]

/-- Case 1b canonical shape ($\Delta < 0$, $m_+ \ge 1$) is the parabolic exterior. -/
theorem canonNonconvexShape_of_neg_pos {Δ : ℝ} (hΔ : Δ < 0) {mPlus : ℕ} (hm : 1 ≤ mPlus) :
    canonNonconvexShape Δ mPlus = parabolicExterior Δ := by
  have hm0 : mPlus ≠ 0 := by omega
  simp [canonNonconvexShape, hΔ, hm0]

/-- Case 2a canonical shape ($\Delta = 0$, $m_+ = 1$) is the plane minus the punctured axis. -/
theorem canonNonconvexShape_of_zero_one :
    canonNonconvexShape 0 1 = {y : ℝ × ℝ | ¬ (y.2 = 0 ∧ y.1 ≠ 0)} := by simp [canonNonconvexShape]

/-- Case 2b canonical shape ($\Delta = 0$, $m_+ \ge 2$) is the plane minus the negative ray. -/
theorem canonNonconvexShape_of_zero_ge_two {mPlus : ℕ} (hm : 2 ≤ mPlus) :
    canonNonconvexShape 0 mPlus = {y : ℝ × ℝ | ¬ (y.2 = 0 ∧ y.1 < 0)} := by
  have hm1 : mPlus ≠ 1 := by omega
  simp [canonNonconvexShape, hm1]

private lemma mem_canonNonconvexShape_endpoints {Δ : ℝ} {mPlus : ℕ}
    (hcase : (Δ < 0) ∨ (Δ = 0 ∧ 1 ≤ mPlus)) :
    ∃ p₁ p₂ : ℝ × ℝ, p₁ ∈ canonNonconvexShape Δ mPlus ∧ p₂ ∈ canonNonconvexShape Δ mPlus ∧
      (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂ = (if Δ < 0 then 1 / Δ else -1, (0 : ℝ)) := by
  rcases hcase with hΔ | ⟨rfl, _⟩
  · refine ⟨(1 / Δ, 1), (1 / Δ, -1), ?_, ?_, by simp only [hΔ, ↓reduceIte]; ext <;> simp; ring⟩ <;>
      · unfold canonNonconvexShape; simp only [hΔ, ↓reduceIte]; split_ifs <;> simp [bowlFn_def]
  · refine ⟨(-1, 1), (-1, -1), ?_, ?_, by
        simp only [lt_self_iff_false, ↓reduceIte]; ext <;> simp; ring⟩ <;>
      · unfold canonNonconvexShape; simp only [lt_self_iff_false, ↓reduceIte]; split_ifs <;> simp

private lemma not_mem_canonNonconvexShape_axis {Δ : ℝ} {mPlus : ℕ}
    (hcase : (Δ < 0) ∨ (Δ = 0 ∧ 1 ≤ mPlus)) {x : ℝ} (hx : x < 0) :
    (x, (0 : ℝ)) ∉ canonNonconvexShape Δ mPlus := by
  rcases hcase with hΔ | ⟨rfl, hm⟩
  · unfold canonNonconvexShape; simp only [hΔ, ↓reduceIte]
    split_ifs <;> simp [bowlFn_def] <;> linarith
  · unfold canonNonconvexShape; simp only [lt_self_iff_false, ↓reduceIte]
    by_cases hm1 : mPlus = 1
    · simp [hm1, hx.ne]
    · have hm2 : 2 ≤ mPlus := by omega
      simp [hm1, hx]

/-- Explicit midpoint nonconvexity witness for `canonNonconvexShape Δ mPlus` in Cases 1a, 1b,
2a, and 2b. -/
theorem not_convex_canonNonconvexShape {Δ : ℝ} {mPlus : ℕ}
    (hcase : (Δ < 0) ∨ (Δ = 0 ∧ 1 ≤ mPlus)) : ¬ Convex ℝ (canonNonconvexShape Δ mPlus) := by
  intro hconv
  rcases mem_canonNonconvexShape_endpoints hcase with ⟨p₁, p₂, hp1, hp2, hmid_eq⟩
  have hmid := hconv hp1 hp2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [hmid_eq] at hmid
  exact not_mem_canonNonconvexShape_axis hcase
    (by split_ifs with hΔ <;> [exact one_div_neg.mpr hΔ; norm_num]) hmid

/-- Explicit midpoint nonconvexity witness for `canonNonconvexShape Δ mPlus + ℝ_+ (1, 0)` in
Cases 1a, 1b, 2a, and 2b. -/
theorem not_convex_canonNonconvexShape_add_ray {Δ : ℝ} {mPlus : ℕ}
    (hcase : (Δ < 0) ∨ (Δ = 0 ∧ 1 ≤ mPlus)) :
    ¬ Convex ℝ (canonNonconvexShape Δ mPlus + {t • ((1 : ℝ), (0 : ℝ)) | t ∈ Set.Ici (0 : ℝ)}) := by
  intro hconv
  have hsub : ∀ p ∈ canonNonconvexShape Δ mPlus,
      p ∈ canonNonconvexShape Δ mPlus + {t • ((1 : ℝ), (0 : ℝ)) | t ∈ Set.Ici (0 : ℝ)} :=
    fun p hp ↦ ⟨p, hp, 0, ⟨0, le_rfl, zero_smul ℝ _⟩, add_zero p⟩
  rcases mem_canonNonconvexShape_endpoints hcase with ⟨p₁, p₂, hp1, hp2, hmid_eq⟩
  have hmid := hconv (hsub _ hp1) (hsub _ hp2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [hmid_eq] at hmid; rcases hmid with ⟨z, hz, _, ⟨t, ht, rfl⟩, hzt⟩
  have hz_eq : z = ((if Δ < 0 then 1 / Δ else -1) - t, (0 : ℝ)) := by
    ext
    · have := congrArg Prod.fst hzt; dsimp at this; linarith
    · have := congrArg Prod.snd hzt; simpa using this
  rw [hz_eq] at hz
  exact not_mem_canonNonconvexShape_axis hcase (by
    have : (0 : ℝ) ≤ t := ht; split_ifs with hΔ <;> [linarith [one_div_neg.mpr hΔ]; linarith]) hz

private lemma canonTransform_image_add_ray (S : Set (ℝ × ℝ)) (d c : ℝ × ℝ) :
    (canonTransform d c '' S) + {t • d | t ∈ Set.Ici (0 : ℝ)} =
      canonTransform d c '' (S + {t • ((1 : ℝ), (0 : ℝ)) | t ∈ Set.Ici (0 : ℝ)}) := by
  ext y; constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨p + t • ((1 : ℝ), (0 : ℝ)), ⟨p, hp, t • ((1 : ℝ), (0 : ℝ)), ⟨t, ht, rfl⟩, rfl⟩, ?_⟩
    ext <;> simp [canonTransform_apply, orthFrame2_apply] <;> ring
  · rintro ⟨_, ⟨p, hp, _, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩
    refine ⟨canonTransform d c p, ⟨p, hp, rfl⟩, t • d, ⟨t, ht, rfl⟩, ?_⟩
    ext <;> simp [canonTransform_apply, orthFrame2_apply] <;> ring

private lemma not_convex_image_canonTransform {d c : ℝ × ℝ} (hd : d.1 ^ 2 + d.2 ^ 2 = 1)
    {S : Set (ℝ × ℝ)} (hS : ¬ Convex ℝ S) : ¬ Convex ℝ (canonTransform d c '' S) := by
  intro hconv; apply hS
  let Tinv : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
    { toFun := canonTransformInv d c
      linear := linMap2 d.1 d.2 (-d.2) d.1
      map_vadd' := fun p v ↦ by
        ext <;> simp [canonTransformInv_apply, orthFrame2Transpose_apply, linMap2] <;> ring }
  have himg : S = Tinv '' (canonTransform d c '' S) := by
    ext p; simp only [Set.mem_image, Tinv, AffineMap.coe_mk]
    exact ⟨fun hp ↦ ⟨canonTransform d c p, ⟨p, hp, rfl⟩,
        canonTransformInv_canonTransform hd c p⟩,
      fun ⟨_, ⟨q, hq, rfl⟩, h⟩ ↦ by rw [canonTransformInv_canonTransform hd] at h; exact h ▸ hq⟩
  rw [himg]; exact hconv.affine_image Tinv

/-- Nonconvexity of the transformed canonical shape $T(\tilde{S}_{\mathrm{JR}})$ in Cases 1a,
1b, 2a, and 2b (`thm:classification`). -/
theorem not_convex_canonTransform_image {Δ : ℝ} {mPlus : ℕ}
    (hcase : (Δ < 0) ∨ (Δ = 0 ∧ 1 ≤ mPlus)) {d c : ℝ × ℝ} (hd : d.1 ^ 2 + d.2 ^ 2 = 1) :
    ¬ Convex ℝ (canonTransform d c '' canonNonconvexShape Δ mPlus) :=
  not_convex_image_canonTransform hd (not_convex_canonNonconvexShape hcase)

/-- Nonconvexity of $T(\tilde{S}_{\mathrm{JR}}) + \mathbb{R}_+ d$ in Cases 1a, 1b, 2a, and 2b
(`thm:classification`). -/
theorem not_convex_canonTransform_image_add_ray {Δ : ℝ} {mPlus : ℕ}
    (hcase : (Δ < 0) ∨ (Δ = 0 ∧ 1 ≤ mPlus)) {d c : ℝ × ℝ} (hd : d.1 ^ 2 + d.2 ^ 2 = 1) :
    ¬ Convex ℝ ((canonTransform d c '' canonNonconvexShape Δ mPlus) +
      {t • d | t ∈ Set.Ici (0 : ℝ)}) := by
  rw [canonTransform_image_add_ray]
  exact not_convex_image_canonTransform hd (not_convex_canonNonconvexShape_add_ray hcase)

end

end

end Papers.arxiv_2608_03318
