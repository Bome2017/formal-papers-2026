module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Abel Castellanos-Joo, Deepak Kapur,
   "Computing Certificates in Archimedean Univariate Saturated Quadratic Modules",
   arXiv:2605.18980 (v1), https://arxiv.org/abs/2605.18980. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_18980.Defs
public import PaperLib.Algebra.Order.QuadraticModule.Basic

import Papers.arxiv_2605_18980.Compactification
import PaperLib.FieldTheory.IsRealClosed.Basic
import PaperLib.FieldTheory.IsRealClosed.Polynomial
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# End-to-End Pipeline and Method Comparison Examples (`arXiv:2605.18980v1`, Section 4.6)

Concrete Lean 4 verification theorems over `ℚ[X]` and `ℝ[X]` for Section 4.6 of
`main.tex` (`main.tex:1800-2119`):

1. Section 4.6.1 certificate pipeline (`example_sec461_simple`, `main.tex:1800-1912`).
2. Section 4.6.2 linear-target comparison (`example_sec462_linear`, `main.tex:1921-1970`).
3. Section 4.6.2 quadratic-target comparison (`example_sec462_quadratic`, `main.tex:2028-2119`).
-/

public section

namespace Papers.arxiv_2605_18980

open Polynomial Set

/-! ### Private Algebraic and Verification Helpers -/

section ComparisonHelpers

private lemma isSumSq_C_rat {q : ℚ} (hq : 0 ≤ q) : IsSumSq (C q : ℚ[X]) := by
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hnum : (q.num : ℚ) = (q.num.toNat : ℚ) := by
    exact_mod_cast (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)).symm
  have hq_eq : q = ((q.num.toNat * q.den : ℕ) : ℚ) * ((q.den : ℚ)⁻¹) ^ 2 := by
    rw [Nat.cast_mul, ← hnum, ← Rat.mul_den_eq_num]; field_simp
  have hsq : IsSumSq q := by
    rw [hq_eq]
    exact (IsSumSq.natCast (q.num.toNat * q.den)).mul (IsSquare.sq ((q.den : ℚ)⁻¹)).isSumSq
  exact hsq.map (C : ℚ →+* ℚ[X])

private lemma isSumSq_C_rat_mul_sq {q : ℚ} (hq : 0 ≤ q) (p : ℚ[X]) :
    IsSumSq (C q * p ^ 2) :=
  (isSumSq_C_rat hq).mul (IsSquare.sq p).isSumSq

private lemma eq_of_natDegree_le_of_forall_eval_eq {d : ℕ} {p q : ℚ[X]}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (heval : ∀ i : ℕ, i ≤ d → p.eval (i : ℚ) = q.eval (i : ℚ)) : p = q := by
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (p - q).natDegree ≤ d := (natDegree_sub_le p q).trans (max_le hp hq)
  have hcard : (Finset.image (fun i : ℕ ↦ (i : ℚ)) (Finset.range (d + 1))).card = d + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hsub_roots : Finset.image (fun i : ℕ ↦ (i : ℚ)) (Finset.range (d + 1)) ⊆
      (p - q).roots.toFinset := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, mem_roots hsub, IsRoot.def, eval_sub, sub_eq_zero]
    exact heval i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have hle := (Finset.card_le_card hsub_roots).trans
    ((Multiset.toFinset_card_le _).trans (card_roots' (p - q)))
  omega

private lemma quartic_four_roots_nonneg_iff {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {a b c d : K} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (x : K) :
    0 ≤ -(x - a) * (x - b) * (x - c) * (x - d) ↔ x ∈ Set.Icc a b ∪ Set.Icc c d := by
  rw [show -(x - a) * (x - b) * (x - c) * (x - d) =
    (-(x - a) * (x - d)) * ((x - b) * (x - c)) by ring]
  simp only [Set.mem_union, Set.mem_Icc]
  refine ⟨fun hp ↦ ?_, ?_⟩
  · rcases lt_or_ge x a with hxa | hax
    · have : (-(x - a) * (x - d)) * ((x - b) * (x - c)) < 0 := mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (by linarith) (by linarith))
        (mul_pos_of_neg_of_neg (by linarith) (by linarith))
      linarith
    · rcases lt_or_ge d x with hdx | hxd
      · have : (-(x - a) * (x - d)) * ((x - b) * (x - c)) < 0 := mul_neg_of_neg_of_pos
          (mul_neg_of_neg_of_pos (by linarith) (by linarith))
          (mul_pos (by linarith) (by linarith))
        linarith
      · rcases le_or_gt x b with hxb | hbx; · exact Or.inl ⟨hax, hxb⟩
        rcases le_or_gt c x with hcx | hxc; · exact Or.inr ⟨hcx, hxd⟩
        have : (-(x - a) * (x - d)) * ((x - b) * (x - c)) < 0 := mul_neg_of_pos_of_neg
          (mul_pos_of_neg_of_neg (by linarith) (by linarith))
          (mul_neg_of_pos_of_neg (by linarith) (by linarith))
        linarith
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
        (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
    · exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
        (mul_nonneg (by linarith) (by linarith))

private lemma cubic_pos_roots_nonneg_iff {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {a b c : K} (hab : a ≤ b) (hbc : b ≤ c) (x : K) :
    0 ≤ (x - a) * (x - b) * (x - c) ↔ x ∈ Set.Icc a b ∪ Set.Ici c := by
  simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]
  refine ⟨fun hp ↦ ?_, ?_⟩
  · rcases le_or_gt c x with hcx | hxc; · exact Or.inr hcx
    rcases lt_or_ge x a with hxa | hax
    · have : (x - a) * (x - b) * (x - c) < 0 := mul_neg_of_pos_of_neg
        (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)
      linarith
    · rcases le_or_gt x b with hxb | hbx; · exact Or.inl ⟨hax, hxb⟩
      have : (x - a) * (x - b) * (x - c) < 0 := mul_neg_of_pos_of_neg
        (mul_pos (by linarith) (by linarith)) (by linarith)
      linarith
  · rintro (⟨h1, h2⟩ | h1)
    · rw [mul_assoc]
      exact mul_nonneg (by linarith) (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
    · exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)

private lemma cubic_neg_roots_nonneg_iff {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {a b c : K} (hab : a ≤ b) (hbc : b ≤ c) (x : K) :
    0 ≤ -(x - a) * (x - b) * (x - c) ↔ x ∈ Set.Iic a ∪ Set.Icc b c := by
  simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc]
  rw [show -(x - a) * (x - b) * (x - c) = -(x - a) * ((x - b) * (x - c)) by ring]
  refine ⟨fun hp ↦ ?_, ?_⟩
  · rcases le_or_gt x a with hxa | hax; · exact Or.inl hxa
    rcases le_or_gt b x with hbx | hxb
    · rcases le_or_gt x c with hxc | hcx; · exact Or.inr ⟨hbx, hxc⟩
      have : -(x - a) * ((x - b) * (x - c)) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) (mul_pos (by linarith) (by linarith))
      linarith
    · have : -(x - a) * ((x - b) * (x - c)) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) (mul_pos_of_neg_of_neg (by linarith) (by linarith))
      linarith
  · rintro (h1 | ⟨h1, h2⟩)
    · exact mul_nonneg (by linarith) (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))

end ComparisonHelpers

/-! ### Section 4.6: End-to-End Pipeline & Method Comparisons -/

section ComparisonExamples

private lemma sec461_loc_G :
    let g₁ : ℝ[X] := (X + 3) * (X + 2) * (X - 1)
    let g₂ : ℝ[X] := -(X + 1) * (X - 2) * (X - 3)
    uniBasicClosedSet ({g₁, g₂} : Set ℝ[X]) = Set.Icc (-3 : ℝ) (-2) ∪ Set.Icc 2 3 := by
  intro g₁ g₂; ext x
  simp only [mem_uniBasicClosedSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, g₁, g₂, eval_mul, eval_add, eval_sub, eval_neg, eval_X,
    eval_one, eval_ofNat]
  rw [show (x + 3) * (x + 2) * (x - 1) = (x - -3) * (x - -2) * (x - 1) by ring,
    show -(x + 1) * (x - 2) * (x - 3) = -(x - -1) * (x - 2) * (x - 3) by ring,
    cubic_pos_roots_nonneg_iff (by norm_num) (by norm_num),
    cubic_neg_roots_nonneg_iff (by norm_num) (by norm_num)]
  simp only [Set.mem_union, Set.mem_Icc, Set.mem_Iic, Set.mem_Ici]
  refine ⟨?_, ?_⟩
  · rintro ⟨(⟨h1, h2⟩ | h1), (h3 | ⟨h3, h4⟩)⟩
    · exact Or.inl ⟨h1, h2⟩
    · linarith
    · linarith
    · exact Or.inr ⟨h3, h4⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨Or.inl ⟨h1, h2⟩, Or.inl (by linarith)⟩
    · exact ⟨Or.inr (by linarith), Or.inr ⟨h1, h2⟩⟩

private lemma sec461_x3_of_mul_qm
    (hm : ((X + 3) * (X + 2) * (X - 1) * -(X - 13) : ℝ[X]) ∈
      AddSubmonoid.quadraticModuleClosure
        ({(X + 3) * (X + 2) * (X - 1), -(X + 1) * (X - 2) * (X - 3)} : Set ℝ[X])) :
    (X + 3 : ℝ[X]) ∈ AddSubmonoid.quadraticModuleClosure
      ({(X + 3) * (X + 2) * (X - 1), -(X + 1) * (X - 2) * (X - 3)} : Set ℝ[X]) := by
  let Q : ℝ[X] := -X ^ 3 + 12 * X ^ 2 + 15 * X - 26
  let S : Set ℝ[X] := {((X + 3) * (X + 2) * (X - 1) * -(X - 13))}
  have hloc : uniBasicClosedSet S = Set.Icc (-3 : ℝ) (-2) ∪ Set.Icc 1 13 := by
    ext x; simp only [S, mem_uniBasicClosedSet_iff, Set.mem_singleton_iff, forall_eq, eval_mul,
      eval_add, eval_sub, eval_neg, eval_X, eval_one, eval_ofNat]
    rw [show (x + 3) * (x + 2) * (x - 1) * -(x - 13) =
      -(x - -3) * (x - -2) * (x - 1) * (x - 13) by ring]
    exact quartic_four_roots_nonneg_iff (by norm_num) (by norm_num) (by norm_num) x
  have hcop : IsCoprime (X + 3 : ℝ[X]) Q := by
    rw [show (X + 3 : ℝ[X]) = X - C (-3) by rw [C_neg, C_ofNat]; ring,
      isCoprime_X_sub_C_left_iff]
    dsimp [Q]; simp only [eval_sub, eval_add, eval_neg, eval_mul, eval_pow, eval_X, eval_ofNat]
    norm_num
  have hbd : ∃ B : ℝ, ∀ x ∈ uniBasicClosedSet S, |x| ≤ B := by
    refine ⟨13, fun x hx ↦ ?_⟩; rw [hloc] at hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hx3 : X + 3 ∈ posSet (uniBasicClosedSet S) := by
    rw [mem_posSet_iff, hloc]
    rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp only [eval_add, eval_X, eval_ofNat] <;> linarith
  have hQ : Q ∈ posSet (uniBasicClosedSet S) := by
    rw [mem_posSet_iff, hloc]
    rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      (have hev : Q.eval x = (x + 2) * (x - 1) * -(x - 13) := by
        dsimp [Q]; simp only [eval_sub, eval_add, eval_neg, eval_mul, eval_pow, eval_X,
          eval_ofNat]; ring
       rw [hev])
    · exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)) (by linarith)
    · exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  exact factor_mem_quadraticModuleClosure_of_bounded (by dsimp [Q]; ring) hm hcop hbd hx3 hQ

/-- **Example Section 4.6.1 (`main.tex:1800-1912`)**:
for `g₁ = (X + 3)(X + 2)(X - 1)` and `g₂ = -(X + 1)(X - 2)(X - 3)`, verifies compactification
`1 = σ₁ g₁ + τ₁ h₁` (`h₁ = -(X - 13)`), `h₁ = s₀ + s₁ g₁ + s₂ g₂` with explicit `IsSumSq s₀`,
the geometric lift `σ₂, τ₂` from `1 = P (X + 3) + T Q` (`Q = -X^3 + 12 X^2 + 15 X - 26`) via
`σ₂ = σ₂_sos * σ₂_rest` without expanding degree-27/116 powers (note `s₆` in `main.tex:1886` has
elided `\dots`), `uniBasicClosedSet {g₁, g₂} = [-3, -2] ∪ [2, 3]`, and `X + 3 ∈ QM({g₁, g₂})`
over `ℝ[X]` via `factor_mem_quadraticModuleClosure_of_bounded`. -/
theorem example_sec461_simple :
    let g₁ : ℚ[X] := (X + 3) * (X + 2) * (X - 1)
    let g₂ : ℚ[X] := -(X + 1) * (X - 2) * (X - 3)
    let σ₁ : ℚ[X] := C (1 / 2880 : ℚ)
    let τ₁ : ℚ[X] := C (1 / 2880 : ℚ) * ((X + C (17 / 2 : ℚ)) ^ 2 + C (599 / 4 : ℚ))
    let h₁ : ℚ[X] := -(X - 13)
    let s₁ : ℚ[X] := C ((589 : ℚ) / 526513) * X ^ 2
    let s₂ : ℚ[X] := C ((589 : ℚ) / 526513) * (X + 5) ^ 2
    let s₀ : ℚ[X] :=
      C ((1178 : ℚ) / 526513) *
        ((X ^ 2 - C (15 / 4 : ℚ) * X - 53) ^ 2 +
          C (847 / 16 : ℚ) * (X - C ((3778812 : ℚ) / 498883)) ^ 2 +
          C ((23032956593 : ℚ) / 587684174))
    let Q : ℚ[X] := -X ^ 3 + 12 * X ^ 2 + 15 * X - 26
    let P : ℚ[X] :=
      -C ((27573 : ℚ) / 19524464) * X ^ 3 + C ((2543783 : ℚ) / 78097856) * X ^ 2 -
        C ((16649805 : ℚ) / 78097856) * X + C ((16870389 : ℚ) / 39048928)
    let T : ℚ[X] := -C ((27573 : ℚ) / 19524464) * X + C ((889403 : ℚ) / 78097856)
    let u : ℚ[X] := 1 - C ((232 : ℚ) / 1102409) * ((X + 3) * Q)
    let polyU : ℚ[X] := ∑ i ∈ Finset.range 6, u ^ i
    let σ₂ : ℚ[X] := P - C ((232 : ℚ) / 1102409) * P * (X + 3) * polyU * Q
    let τ₂ : ℚ[X] := T + C ((232 : ℚ) / 1102409) * P * (X + 3) ^ 2 * polyU
    let σ₂_sos : ℚ[X] := (232 * X ^ 4 - 2088 * X ^ 3 - 11832 * X ^ 2 - 4408 * X + 1120505) ^ 6
    let σ₂_rest : ℚ[X] :=
      -C ((3939 : ℚ) / 5006538738653003018117160074353414225724432) * X ^ 3 +
      C ((21023 : ℚ) / 1158537889936232103365954397371038002646976) * X ^ 2 -
      C ((16649805 : ℚ) / 140183084682284084507280482081895598320284096) * X +
      C ((16870389 : ℚ) / 70091542341142042253640241040947799160142048)
    let g₁ℝ : ℝ[X] := (X + 3) * (X + 2) * (X - 1)
    let g₂ℝ : ℝ[X] := -(X + 1) * (X - 2) * (X - 3)
    IsSumSq σ₁ ∧ IsSumSq τ₁ ∧ 1 = σ₁ * g₁ + τ₁ * h₁ ∧
      IsSumSq s₀ ∧ IsSumSq s₁ ∧ IsSumSq s₂ ∧ h₁ = s₀ + s₁ * g₁ + s₂ * g₂ ∧
      g₁ * h₁ ∈ AddSubmonoid.quadraticModuleClosure ({g₁, g₂} : Set ℚ[X]) ∧
      1 = P * (X + 3) + T * Q ∧ 1 = σ₂ * (X + 3) + τ₂ * Q ∧
      X + 3 = (X + 3) ^ 2 * σ₂ + τ₂ * (g₁ * h₁) ∧
      IsSumSq σ₂_sos ∧ σ₂ = σ₂_sos * σ₂_rest ∧
      uniBasicClosedSet ({g₁ℝ, g₂ℝ} : Set ℝ[X]) = Set.Icc (-3 : ℝ) (-2) ∪ Set.Icc 2 3 ∧
      X + 3 ∈ AddSubmonoid.quadraticModuleClosure ({g₁ℝ, g₂ℝ} : Set ℝ[X]) := by
  intro g₁ g₂ σ₁ τ₁ h₁ s₁ s₂ s₀ Q P T u polyU σ₂ τ₂ σ₂_sos σ₂_rest g₁ℝ g₂ℝ
  have hσ₁_ss : IsSumSq σ₁ := isSumSq_C_rat (by norm_num)
  have hτ₁_ss : IsSumSq τ₁ :=
    (isSumSq_C_rat (by norm_num)).mul ((IsSquare.sq _).isSumSq.add (isSumSq_C_rat (by norm_num)))
  have hbez1 : 1 = σ₁ * g₁ + τ₁ * h₁ := by
    symm; refine eq_of_natDegree_le_of_forall_eval_eq (d := 3)
        (by dsimp only [σ₁, τ₁, g₁, h₁]; compute_degree!) (by compute_degree!) fun i _ ↦ ?_
    simp only [σ₁, τ₁, g₁, h₁, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X,
      eval_neg, eval_one, eval_ofNat]
    interval_cases i <;> norm_num
  have hs₀_ss : IsSumSq s₀ := (isSumSq_C_rat (by norm_num)).mul
    (((IsSquare.sq _).isSumSq.add (isSumSq_C_rat_mul_sq (by norm_num) _)).add
      (isSumSq_C_rat (by norm_num)))
  have hs₁_ss : IsSumSq s₁ := isSumSq_C_rat_mul_sq (by norm_num) X
  have hs₂_ss : IsSumSq s₂ := isSumSq_C_rat_mul_sq (by norm_num) (X + 5)
  have hh₁_eq : h₁ = s₀ + s₁ * g₁ + s₂ * g₂ := by
    refine eq_of_natDegree_le_of_forall_eval_eq (d := 5) (by dsimp only [h₁]; compute_degree!)
        (by dsimp only [s₀, s₁, s₂, g₁, g₂]; compute_degree!) fun i _ ↦ ?_
    simp only [h₁, s₀, s₁, s₂, g₁, g₂, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X,
      eval_neg, eval_one, eval_ofNat]
    interval_cases i <;> norm_num
  have hg1h1_id : g₁ * h₁ =
      σ₁ * g₁ ^ 2 * s₀ + (σ₁ * g₁ ^ 2 * s₁ + τ₁ * h₁ ^ 2) * g₁ + σ₁ * g₁ ^ 2 * s₂ * g₂ := by
    calc g₁ * h₁ = (σ₁ * g₁ + τ₁ * h₁) * (g₁ * h₁) := by rw [← hbez1, one_mul]
      _ = σ₁ * g₁ ^ 2 * (s₀ + s₁ * g₁ + s₂ * g₂) + τ₁ * h₁ ^ 2 * g₁ := by rw [← hh₁_eq]; ring
      _ = _ := by ring
  have hg1h1_qm : g₁ * h₁ ∈ AddSubmonoid.quadraticModuleClosure ({g₁, g₂} : Set ℚ[X]) := by
    rw [hg1h1_id]
    have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure ({g₁, g₂} : Set ℚ[X])
    exact (AddSubmonoid.quadraticModuleClosure _).add_mem
      ((AddSubmonoid.quadraticModuleClosure _).add_mem
        (hqm.mem_of_isSumSq ((hσ₁_ss.mul (IsSquare.sq g₁).isSumSq).mul hs₀_ss))
        (hqm.isSumSq_mul_mem
          (((hσ₁_ss.mul (IsSquare.sq g₁).isSumSq).mul hs₁_ss).add
            (hτ₁_ss.mul (IsSquare.sq h₁).isSumSq))
          (AddSubmonoid.subset_quadraticModuleClosure _ (by simp))))
      (hqm.isSumSq_mul_mem ((hσ₁_ss.mul (IsSquare.sq g₁).isSumSq).mul hs₂_ss)
        (AddSubmonoid.subset_quadraticModuleClosure _ (by simp)))
  have hPT : 1 = P * (X + 3) + T * Q := by
    symm; refine eq_of_natDegree_le_of_forall_eval_eq (d := 4)
        (by dsimp only [P, T, Q]; compute_degree!) (by compute_degree!) fun i _ ↦ ?_
    simp only [P, T, Q, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X,
      eval_neg, eval_one, eval_ofNat]
    interval_cases i <;> norm_num
  have hbez2 : 1 = σ₂ * (X + 3) + τ₂ * Q := by
    calc (1 : ℚ[X]) = P * (X + 3) + T * Q := hPT
      _ = σ₂ * (X + 3) + τ₂ * Q := by dsimp [σ₂, τ₂]; ring
  have hid_x3 : X + 3 = (X + 3) ^ 2 * σ₂ + τ₂ * (g₁ * h₁) := by
    have hQ : (X + 3) * Q = g₁ * h₁ := by dsimp [Q, g₁, h₁]; ring
    calc X + 3 = (X + 3) * (σ₂ * (X + 3) + τ₂ * Q) := by rw [← hbez2, mul_one]
      _ = (X + 3) ^ 2 * σ₂ + τ₂ * ((X + 3) * Q) := by ring
      _ = (X + 3) ^ 2 * σ₂ + τ₂ * (g₁ * h₁) := by rw [hQ]
  have hσ₂_sos_ss : IsSumSq σ₂_sos := by
    dsimp only [σ₂_sos]; rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul]; exact (IsSquare.sq _).isSumSq
  have hσ₂_fac : σ₂ = σ₂_sos * σ₂_rest := by
    have h1u : C ((232 : ℚ) / 1102409) * (X + 3) * Q = 1 - u := by dsimp [u]; ring
    have hgeom : 1 - (1 - u) * polyU = u ^ 6 := by
      dsimp [polyU]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; ring
    have hBu : C (1102409 : ℚ) * u =
        232 * X ^ 4 - 2088 * X ^ 3 - 11832 * X ^ 2 - 4408 * X + 1120505 := by
      refine eq_of_natDegree_le_of_forall_eval_eq (d := 4)
          (by dsimp only [u, Q]; compute_degree!) (by compute_degree!) fun i _ ↦ ?_
      simp only [u, Q, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X,
        eval_neg, eval_one, eval_ofNat]
      interval_cases i <;> norm_num
    have hPrest : P = C (1102409 : ℚ) ^ 6 * σ₂_rest := by
      refine eq_of_natDegree_le_of_forall_eval_eq (d := 3) (by dsimp only [P]; compute_degree!)
          (by dsimp only [σ₂_rest]; compute_degree!) fun i _ ↦ ?_
      simp only [P, σ₂_rest, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_neg]
      interval_cases i <;> norm_num
    calc σ₂ = P * (1 - (C ((232 : ℚ) / 1102409) * (X + 3) * Q) * polyU) := by dsimp [σ₂]; ring
      _ = P * (1 - (1 - u) * polyU) := by rw [h1u]
      _ = P * u ^ 6 := by rw [hgeom]
      _ = (C (1102409 : ℚ) * u) ^ 6 * σ₂_rest := by rw [hPrest]; ring
      _ = σ₂_sos * σ₂_rest := by rw [hBu]
  have hx3_qm : X + 3 ∈ AddSubmonoid.quadraticModuleClosure ({g₁ℝ, g₂ℝ} : Set ℝ[X]) := by
    let f : ℚ[X] →+* ℝ[X] := Polynomial.mapRingHom (algebraMap ℚ ℝ)
    have hf1 : f g₁ = g₁ℝ := by simp [f, g₁, g₁ℝ]
    have hf2 : f g₂ = g₂ℝ := by simp [f, g₂, g₂ℝ]
    have hfh1 : f h₁ = -(X - 13) := by simp [f, h₁]
    have hfm : g₁ℝ * -(X - 13) =
        f σ₁ * g₁ℝ ^ 2 * f s₀ + (f σ₁ * g₁ℝ ^ 2 * f s₁ + f τ₁ * (-(X - 13)) ^ 2) * g₁ℝ +
          f σ₁ * g₁ℝ ^ 2 * f s₂ * g₂ℝ := by
      simpa [hf1, hf2, hfh1] using congrArg f hg1h1_id
    have hqmℝ := AddSubmonoid.isQuadraticModule_quadraticModuleClosure ({g₁ℝ, g₂ℝ} : Set ℝ[X])
    refine sec461_x3_of_mul_qm ?_
    rw [show ((X + 3) * (X + 2) * (X - 1) * -(X - 13) : ℝ[X]) = g₁ℝ * -(X - 13) by rfl, hfm]
    exact (AddSubmonoid.quadraticModuleClosure _).add_mem
      ((AddSubmonoid.quadraticModuleClosure _).add_mem
        (hqmℝ.mem_of_isSumSq (((hσ₁_ss.map f).mul (IsSquare.sq g₁ℝ).isSumSq).mul (hs₀_ss.map f)))
        (hqmℝ.isSumSq_mul_mem
          ((((hσ₁_ss.map f).mul (IsSquare.sq g₁ℝ).isSumSq).mul (hs₁_ss.map f)).add
            ((hτ₁_ss.map f).mul (IsSquare.sq _).isSumSq))
          (AddSubmonoid.subset_quadraticModuleClosure _ (by simp))))
      (hqmℝ.isSumSq_mul_mem
        (((hσ₁_ss.map f).mul (IsSquare.sq g₁ℝ).isSumSq).mul (hs₂_ss.map f))
        (AddSubmonoid.subset_quadraticModuleClosure _ (by simp)))
  exact ⟨hσ₁_ss, hτ₁_ss, hbez1, hs₀_ss, hs₁_ss, hs₂_ss, hh₁_eq, hg1h1_qm,
    hPT, hbez2, hid_x3, hσ₂_sos_ss, hσ₂_fac, sec461_loc_G, hx3_qm⟩

/-- **Example `sec:comparison-with-an-1` (`main.tex:1921-1970`)**:
for `g₁ = -(X + 2)(X + 1)(X - 1)(X - 3)`, verifies both the `algSaturatedCert` certificate
`X + 2 = s₀ + 1/15 g₁` (degree `(4, 0)`) and the `\wgm` certificate `X + 2 = s₂ + s₃ g₁`
(degree `(10, 6)`). -/
theorem example_sec462_linear :
    let g₁ : ℚ[X] := -(X + 2) * (X + 1) * (X - 1) * (X - 3)
    let σ : ℚ[X] := C (3 / 5 : ℚ) * (-C (5 / 18 : ℚ) * X + 1) ^ 2 + C (11 / 540 : ℚ) * X ^ 2
    let τ : ℚ[X] := C (1 / 15 : ℚ)
    let s₀ : ℚ[X] :=
      C (3 / 5 : ℚ) * ((X + 2) * (-C (5 / 18 : ℚ) * X + 1)) ^ 2 +
        C (11 / 540 : ℚ) * ((X + 2) * X) ^ 2
    let s₂ : ℚ[X] :=
      C (63 / 125 : ℚ) * ((X + 2) * (C ((521 : ℚ) / 559872) * X ^ 4 +
        C ((13513 : ℚ) / 435456) * X ^ 3 - C ((61819 : ℚ) / 483840) * X ^ 2 -
        C (16 / 63 : ℚ) * X + 1)) ^ 2 +
      C ((2153239 : ℚ) / 10080000) * ((X + 2) * (C ((39646495 : ℚ) / 2092948308) * X ^ 4 -
        C ((3092335 : ℚ) / 38758302) * X ^ 3 - C ((558449 : ℚ) / 2153239) * X ^ 2 + X)) ^ 2 +
      C ((21390631747541989 : ℚ) / 428635813478400000) * ((X + 2) *
        (C ((21685151003276690 : ℚ) / 577547057183633703) * X ^ 4 -
          C ((25691071038847010 : ℚ) / 64171895242625967) * X ^ 3 + X ^ 2)) ^ 2 +
      C ((202747529142388112939383 : ℚ) / 89820118333198713490560000) * ((X + 2) *
        (-C ((923471009955226677313145 : ℚ) / 3649455524562986032908894) * X ^ 4 + X ^ 3)) ^ 2 +
      C ((59573723983908118887294869491 : ℚ) / 13791788753274864784463186035584000) *
        ((X + 2) * X ^ 4) ^ 2
    let s₃ : ℚ[X] :=
      C (1 / 15 : ℚ) * C (1 / 9 : ℚ) * C (1 / 25 : ℚ) * ((X + 1) * (X - 1) * (X - 3)) ^ 2
    IsSumSq σ ∧ IsSumSq τ ∧ IsSumSq s₀ ∧
      1 = σ * (X + 2) + τ * (-(X + 1) * (X - 1) * (X - 3)) ∧
      X + 2 = s₀ + τ * g₁ ∧
      X + 2 ∈ AddSubmonoid.quadraticModuleClosure ({g₁} : Set ℚ[X]) ∧
      IsSumSq s₂ ∧ IsSumSq s₃ ∧ X + 2 = s₂ + s₃ * g₁ := by
  intro g₁ σ τ s₀ s₂ s₃
  have hσ : IsSumSq σ :=
    (isSumSq_C_rat_mul_sq (by norm_num) _).add (isSumSq_C_rat_mul_sq (by norm_num) X)
  have hτ : IsSumSq τ := isSumSq_C_rat (by norm_num)
  have hs₀ : IsSumSq s₀ :=
    (isSumSq_C_rat_mul_sq (by norm_num) _).add (isSumSq_C_rat_mul_sq (by norm_num) _)
  have hbez : 1 = σ * (X + 2) + τ * (-(X + 1) * (X - 1) * (X - 3)) := by
    symm; refine eq_of_natDegree_le_of_forall_eval_eq (d := 3)
        (by dsimp only [σ, τ]; compute_degree!) (by compute_degree!) fun i _ ↦ ?_
    simp only [σ, τ, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X,
      eval_neg, eval_one, eval_ofNat]
    interval_cases i <;> norm_num
  have hsat : X + 2 = s₀ + τ * g₁ := by
    calc X + 2 = (X + 2) * (σ * (X + 2) + τ * (-(X + 1) * (X - 1) * (X - 3))) := by
          rw [← hbez, mul_one]
      _ = s₀ + τ * g₁ := by dsimp [s₀, σ, τ, g₁]; ring
  have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure ({g₁} : Set ℚ[X])
  have hmem : X + 2 ∈ AddSubmonoid.quadraticModuleClosure ({g₁} : Set ℚ[X]) := by
    rw [hsat]
    exact (AddSubmonoid.quadraticModuleClosure _).add_mem (hqm.mem_of_isSumSq hs₀)
      (hqm.isSumSq_mul_mem hτ (AddSubmonoid.subset_quadraticModuleClosure _ (by simp)))
  have hq := fun {q : ℚ} (hq : 0 ≤ q) (p : ℚ[X]) ↦ isSumSq_C_rat_mul_sq hq p
  have hs₂ : IsSumSq s₂ :=
    ((((hq (by norm_num) _).add (hq (by norm_num) _)).add (hq (by norm_num) _)).add
      (hq (by norm_num) _)).add (hq (by norm_num) _)
  have hs₃ : IsSumSq s₃ :=
    (((isSumSq_C_rat (by norm_num)).mul (isSumSq_C_rat (by norm_num))).mul
      (isSumSq_C_rat (by norm_num))).mul (IsSquare.sq _).isSumSq
  have hwgm : X + 2 = s₂ + s₃ * g₁ := by
    symm; refine eq_of_natDegree_le_of_forall_eval_eq (d := 10)
        (by dsimp only [g₁, s₂, s₃]; compute_degree!) (by compute_degree!) fun i _ ↦ ?_
    simp only [g₁, s₂, s₃, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X,
      eval_neg, eval_one, eval_ofNat]
    interval_cases i <;> norm_num
  exact ⟨hσ, hτ, hs₀, hbez, hsat, hmem, hs₂, hs₃, hwgm⟩

/-- **Example (`main.tex:2028-2119`)**:
for `g₁ = -(X + 2)(X + 1)(X - 1)(X - 3)`, verifies both the `algSaturatedCert` certificate
`(X + 1)(X - 1) = s₀ + s₁ g₁` (degree `(8, 4)`) and the `\wgm` certificate
`(X + 1)(X - 1) = s₂ + s₃ g₁` (degree `(14, 10)`). -/
theorem example_sec462_quadratic :
    let g₁ : ℚ[X] := -(X + 2) * (X + 1) * (X - 1) * (X - 3)
    let σ : ℚ[X] :=
      C ((1224263 : ℚ) / 3896156) * (-C ((1518593 : ℚ) / 9794104) * X ^ 2 -
        C ((723815 : ℚ) / 14691156) * X + 1) ^ 2 +
      C ((14940634371083 : ℚ) / 686868427156032) *
        (-C ((10649700814773 : ℚ) / 29881268742166) * X ^ 2 + X) ^ 2 +
      C ((360146266268039063 : ℚ) / 931376675979220111168) * (X ^ 2) ^ 2 +
      C ((1323 : ℚ) / 170573) * ((X + 2) * (X - 3)) ^ 2
    let τ : ℚ[X] :=
      C ((1043377 : ℚ) / 4093752) * (-C ((280155 : ℚ) / 2086754) * X ^ 2 -
        C ((138821 : ℚ) / 2086754) * X + 1) ^ 2 +
      C ((222337281587 : ℚ) / 17085306722016) *
        (-C ((105150010263 : ℚ) / 222337281587) * X ^ 2 + X) ^ 2 +
      C ((76390416521127 : ℚ) / 303397897057114808) * (X ^ 2) ^ 2 +
      C ((10426 : ℚ) / 974039) * ((X + 1) * (X - 1)) ^ 2
    let s₀ : ℚ[X] := (X + 1) ^ 2 * (X - 1) ^ 2 * σ
    let t₁ : ℚ[X] := 1 - (X + 1) ^ 2 * C (1 / 8 : ℚ)
    let s₂ : ℚ[X] :=
      C ((2267 : ℚ) / 4608) * ((X + 1) * (X - 1) * (-C ((3445 : ℚ) / 1305792) * X ^ 5 +
        C ((47369 : ℚ) / 3917376) * X ^ 4 + C ((12215 : ℚ) / 217632) * X ^ 3 -
        C ((359423 : ℚ) / 1450880) * X ^ 2 - C ((5875 : ℚ) / 27204) * X + 1)) ^ 2 +
      C ((13078917289 : ℚ) / 30085447680) * ((X + 1) * (X - 1) *
        (C ((277035625 : ℚ) / 52315669156) * X ^ 5 + C ((828545605 : ℚ) / 470841022404) * X ^ 4 -
          C ((7343687830 : ℚ) / 39236751867) * X ^ 3 +
          C ((3249138825 : ℚ) / 104631338312) * X ^ 2 + X)) ^ 2 +
      C ((9964899093437107939 : ℚ) / 666512004476200550400) * ((X + 1) * (X - 1) *
        (C ((256724554600819050 : ℚ) / 9964899093437107939) * X ^ 5 -
          C ((176869388065834730 : ℚ) / 1423557013348158277) * X ^ 4 -
          C ((2239275551240532900 : ℚ) / 9964899093437107939) * X ^ 3 + X ^ 2)) ^ 2 +
      C ((175161724132613869398983 : ℚ) / 952160936147766697988063232) * ((X + 1) * (X - 1) *
        (C ((8243659133685020005983 : ℚ) / 875808620663069346994915) * X ^ 5 -
          C ((124440064307804420379113 : ℚ) / 525485172397841608196949) * X ^ 4 + X ^ 3)) ^ 2 +
      C ((7501703071687520501626007353 : ℚ) / 188290838042063601193243027537920) *
        ((X + 1) * (X - 1) *
          (-C ((1488811505704947470507385048 : ℚ) / 7501703071687520501626007353) * X ^ 5 +
            X ^ 4)) ^ 2 +
      C ((2330206160538201965573873681 : ℚ) / 746665511493659640584241064664678400) *
        ((X + 1) * (X - 1) * X ^ 5) ^ 2
    let s₃ : ℚ[X] :=
      C (1 / 6 : ℚ) * C (1 / 9 : ℚ) * C (1 / 4 : ℚ) * C (1 / 16 : ℚ) *
          ((X - 2) * (X + 2) * (X + 1) * (X - 5)) ^ 2 +
        C (1 / 4 : ℚ) * C (1 / 4 : ℚ) * C (1 / 36 : ℚ) * (t₁ * (X + 2) * (X - 1) * (X - 5)) ^ 2
    IsSumSq σ ∧ IsSumSq τ ∧ IsSumSq s₀ ∧
      1 = σ * ((X + 1) * (X - 1)) + τ * (-(X + 2) * (X - 3)) ∧
      (X + 1) * (X - 1) = s₀ + τ * g₁ ∧
      (X + 1) * (X - 1) ∈ AddSubmonoid.quadraticModuleClosure ({g₁} : Set ℚ[X]) ∧
      IsSumSq s₂ ∧ IsSumSq s₃ ∧ (X + 1) * (X - 1) = s₂ + s₃ * g₁ := by
  intro g₁ σ τ s₀ t₁ s₂ s₃
  have hq := fun {q : ℚ} (hq : 0 ≤ q) (p : ℚ[X]) ↦ isSumSq_C_rat_mul_sq hq p
  have hσ : IsSumSq σ :=
    (((hq (by norm_num) _).add (hq (by norm_num) _)).add (hq (by norm_num) _)).add
      (hq (by norm_num) _)
  have hτ : IsSumSq τ :=
    (((hq (by norm_num) _).add (hq (by norm_num) _)).add (hq (by norm_num) _)).add
      (hq (by norm_num) _)
  have hs₀ : IsSumSq s₀ := ((IsSquare.sq _).isSumSq.mul (IsSquare.sq _).isSumSq).mul hσ
  have hbez : 1 = σ * ((X + 1) * (X - 1)) + τ * (-(X + 2) * (X - 3)) := by
    symm; refine eq_of_natDegree_le_of_forall_eval_eq (d := 6)
        (by dsimp only [σ, τ]; compute_degree!) (by compute_degree!) fun i _ ↦ ?_
    simp only [σ, τ, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X,
      eval_neg, eval_one, eval_ofNat]
    interval_cases i <;> norm_num
  have hsat : (X + 1) * (X - 1) = s₀ + τ * g₁ := by
    calc (X + 1) * (X - 1)
        = (X + 1) * (X - 1) * (σ * ((X + 1) * (X - 1)) + τ * (-(X + 2) * (X - 3))) := by
            rw [← hbez, mul_one]
      _ = s₀ + τ * g₁ := by dsimp [s₀, g₁]; ring
  have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure ({g₁} : Set ℚ[X])
  have hmem : (X + 1) * (X - 1) ∈ AddSubmonoid.quadraticModuleClosure ({g₁} : Set ℚ[X]) := by
    rw [hsat]
    exact (AddSubmonoid.quadraticModuleClosure _).add_mem (hqm.mem_of_isSumSq hs₀)
      (hqm.isSumSq_mul_mem hτ (AddSubmonoid.subset_quadraticModuleClosure _ (by simp)))
  have hs₂ : IsSumSq s₂ :=
    (((((hq (by norm_num) _).add (hq (by norm_num) _)).add (hq (by norm_num) _)).add
      (hq (by norm_num) _)).add (hq (by norm_num) _)).add (hq (by norm_num) _)
  have hs₃ : IsSumSq s₃ :=
    ((((((isSumSq_C_rat (by norm_num)).mul (isSumSq_C_rat (by norm_num))).mul
      (isSumSq_C_rat (by norm_num))).mul (isSumSq_C_rat (by norm_num))).mul
      (IsSquare.sq _).isSumSq)).add
      ((((isSumSq_C_rat (by norm_num)).mul (isSumSq_C_rat (by norm_num))).mul
        (isSumSq_C_rat (by norm_num))).mul (IsSquare.sq _).isSumSq)
  have hwgm : (X + 1) * (X - 1) = s₂ + s₃ * g₁ := by
    symm; refine eq_of_natDegree_le_of_forall_eval_eq (d := 14)
        (by dsimp only [g₁, t₁, s₂, s₃]; compute_degree!) (by compute_degree!) fun i _ ↦ ?_
    simp only [g₁, t₁, s₂, s₃, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X,
      eval_neg, eval_one, eval_ofNat]
    interval_cases i <;> norm_num
  exact ⟨hσ, hτ, hs₀, hbez, hsat, hmem, hs₂, hs₃, hwgm⟩

end ComparisonExamples

end Papers.arxiv_2605_18980
