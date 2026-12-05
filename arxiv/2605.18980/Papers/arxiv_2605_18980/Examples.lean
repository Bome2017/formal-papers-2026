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
public import Papers.arxiv_2605_18980.RedundantIntervals
public import PaperLib.Algebra.Order.QuadraticModule.Basic
public import PaperLib.FieldTheory.IsRealClosed.Basic

import Papers.arxiv_2605_18980.Compactification
import PaperLib.FieldTheory.IsRealClosed.Polynomial
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Worked Examples (`arXiv:2605.18980v1`, Sections 2–4.5)

Concrete Lean 4 verification theorems over `ℚ[X]` and `ℝ[X]` for the worked examples in
Sections 2–4.5 of `main.tex` (Section 4.6 pipeline and comparison
examples live in `Papers/arxiv_2605_18980/ComparisonExamples.lean`):

1. Preordering vs. quadratic module membership on `S₁ = [-1, 1] ∪ {2} ∪ [3, 4]`
   (`sec:background-2`, `main.tex:663-691`).
2. Products of natural generators (`sec:cert-prod-natur-1`, `main.tex:824-877`).
3. Right-unbounded compactification (`sec:addit-constr-from-2` & `sec:comp-algor-1`,
   `main.tex:1007-1025, 1110-1123`).
4. Empty-locus compactification (`sec:comp-algor-3`, `main.tex:1125-1155`, repaired `h`).
5. Removing disjoint intervals (`sec:remov-disj-interv-1`, `sec:remov-disj-interv-2`,
   repaired `sec:remov-disj-interv-3`, `main.tex:1286-1352`).
6. Removing left redundant interval (`sec:remov-redund-strictl-11`, `main.tex:1574-1588`,
   corrected `[-1, ∞)`).
7. Certificates of `-1` on empty basic closed sets (`sec:certificates--1`,
   `main.tex:1736-1770, 1772-1795`).
-/

public section

namespace Papers.arxiv_2605_18980

open Polynomial Set

/-! ### Private Algebraic and Verification Helpers -/

section ExampleHelpers

private lemma isSumSq_C_rat {q : ℚ} (hq : 0 ≤ q) : IsSumSq (C q : ℚ[X]) := by
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hnum : (q.num : ℚ) = (q.num.toNat : ℚ) := by
    exact_mod_cast (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)).symm
  have hq_eq : q = ((q.num.toNat * q.den : ℕ) : ℚ) * ((q.den : ℚ)⁻¹) ^ 2 := by
    rw [Nat.cast_mul, ← hnum, ← Rat.mul_den_eq_num]
    field_simp
  have hsq : IsSumSq q := by
    rw [hq_eq]
    exact (IsSumSq.natCast (q.num.toNat * q.den)).mul (IsSquare.sq ((q.den : ℚ)⁻¹)).isSumSq
  exact hsq.map (C : ℚ →+* ℚ[X])

private lemma isSumSq_C_rat_mul_sq {q : ℚ} (hq : 0 ≤ q) (p : ℚ[X]) :
    IsSumSq (C q * p ^ 2) :=
  (isSumSq_C_rat hq).mul (IsSquare.sq p).isSumSq

private lemma isSumSq_C_rat_mul_X_pow_even {q : ℚ} (hq : 0 ≤ q) (k : ℕ) :
    IsSumSq (C q * (X : ℚ[X]) ^ (2 * k)) := by
  rw [mul_comm 2 k, pow_mul]
  exact isSumSq_C_rat_mul_sq hq (X ^ k)

private lemma isSumSq_C_nat_div {K : Type*} [Field K] [CharZero K] (a b : ℕ) (hb : b ≠ 0) :
    IsSumSq (C ((a : K) / (b : K)) : K[X]) := by
  have hbK : (b : K) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have heq : (a : K) / (b : K) = ((a * b : ℕ) : K) * ((b : K)⁻¹) ^ 2 := by
    rw [Nat.cast_mul]
    field_simp
  have hsq : IsSumSq ((a : K) / (b : K)) := by
    rw [heq]
    exact (IsSumSq.natCast (a * b)).mul (IsSquare.sq ((b : K)⁻¹)).isSumSq
  exact hsq.map (C : K →+* K[X])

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

end ExampleHelpers

/-! ### Section 2.2: Preordering vs. Quadratic Module Example (`sec:background-2`) -/

section BackgroundExample

/-- **Example `sec:background-2` (`main.tex:663-691`, set & natural generators)**:
`S₁ := [-1, 1] ∪ {2} ∪ [3, 4]` is cut out by the ordered family `(![-1, 2, 3], ![1, 2, 4])`
with `naturalGenerators S₁ = {X + 1, (X - 1) * (X - 2), (X - 2) * (X - 3), -(X - 4)}`. -/
theorem example_background_set {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    let a : Fin 3 → K := ![-1, 2, 3]
    let b : Fin 3 → K := ![1, 2, 4]
    let S₁ : Set K := unionIcc a b
    IsOrderedIntervalFamily a b ∧
      S₁ = Set.Icc (-1 : K) 1 ∪ {2} ∪ Set.Icc 3 4 ∧
      naturalGenerators S₁ =
        {X + 1, (X - 1) * (X - 2), (X - 2) * (X - 3), -(X - 4)} := by
  intro a b S₁
  have ho : IsOrderedIntervalFamily a b :=
    isOrderedIntervalFamily_iff_succ.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [a, b],
      fun i hi ↦ by rcases i with _ | _ | _ <;> [norm_num [a, b]; norm_num [a, b]; omega]⟩
  have hS : S₁ = Set.Icc (-1 : K) 1 ∪ {2} ∪ Set.Icc 3 4 := by
    ext x; simp only [S₁, mem_unionIcc_iff, Set.mem_union, Set.mem_Icc, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, h1, h2⟩; fin_cases i
      · exact Or.inl (Or.inl ⟨h1, h2⟩)
      · exact Or.inl (Or.inr (le_antisymm h2 h1))
      · exact Or.inr ⟨h1, h2⟩
    · rintro ((⟨h1, h2⟩ | rfl) | ⟨h1, h2⟩)
      · exact ⟨0, by simpa [a] using h1, by simpa [b] using h2⟩
      · exact ⟨1, by norm_num [a, b]⟩
      · exact ⟨2, by simpa [a] using h1, by simpa [b] using h2⟩
  refine ⟨ho, hS, ?_⟩
  ext g; rw [mem_naturalGenerators_unionIcc_iff ho]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, a, b]
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl | ⟨i, hi, rfl⟩)
    · left; simp [C_neg, C_1]
    · right; right; right; simp [C_ofNat]
    · rcases i with _ | _ | _
      · right; left; simp [C_1, C_ofNat]
      · right; right; left; simp [C_ofNat]
      · omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inl (by simp [C_neg, C_1])
    · exact Or.inr (Or.inr ⟨0, by omega, by simp [C_1, C_ofNat]⟩)
    · exact Or.inr (Or.inr ⟨1, by omega, by simp [C_ofNat]⟩)
    · exact Or.inr (Or.inl (by simp [C_ofNat]))

/-- **Example `sec:background-2` (`main.tex:669-691`, preordering certificate)**:
for `S₁ = [-1, 1] ∪ {2} ∪ [3, 4]`, `X + 2` and `(X - 3/2) * (X - 4/3)` belong to `QM(Nat(S₁))`,
their product `(X + 2) * (X - 3/2) * (X - 4/3)` lies in `PO(Nat(S₁))`, and
`(X + 1) * (X - 1) * (X - 2) ∉ Nat(S₁)`. -/
theorem example_background_preordering_cert {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] :
    let S₁ : Set K := Set.Icc (-1 : K) 1 ∪ {2} ∪ Set.Icc 3 4
    let g₁ : K[X] := X + 1
    let g₂ : K[X] := (X - 1) * (X - 2)
    X + 2 = 1 + 1 * g₁ ∧
      (X - C (3 / 2 : K)) * (X - C (4 / 3 : K)) =
        C (1 / 6 : K) * ((X - 1) ^ 2 + 1) + C (5 / 6 : K) * g₂ ∧
      X + 2 ∈ AddSubmonoid.quadraticModuleClosure (naturalGenerators S₁) ∧
      (X - C (3 / 2 : K)) * (X - C (4 / 3 : K)) ∈
        AddSubmonoid.quadraticModuleClosure (naturalGenerators S₁) ∧
      (X + 2) * (X - C (3 / 2 : K)) * (X - C (4 / 3 : K)) =
        C (1 / 6 : K) * ((X - 1) ^ 2 + 1) + C (5 / 6 : K) * g₂ +
          C (1 / 6 : K) * ((X - 1) ^ 2 + 1) * g₁ + C (5 / 6 : K) * (g₁ * g₂) ∧
      (X + 2) * (X - C (3 / 2 : K)) * (X - C (4 / 3 : K)) ∈
        Subsemiring.preorderingClosure (naturalGenerators S₁) ∧
      (X + 1) * (X - 1) * (X - 2) ∉ naturalGenerators S₁ := by
  intro S₁ g₁ g₂
  obtain ⟨_, hS₁, hNat⟩ := example_background_set (K := K)
  have hS₁_eq : naturalGenerators S₁ = {g₁, g₂, (X - 2) * (X - 3), -(X - 4)} := by
    dsimp only [S₁]; rw [← hS₁]; exact hNat
  have hid1 : X + 2 = 1 + 1 * g₁ := by dsimp [g₁]; ring
  have hid2 : (X - C (3 / 2 : K)) * (X - C (4 / 3 : K)) =
      C (1 / 6 : K) * ((X - 1) ^ 2 + 1) + C (5 / 6 : K) * g₂ := by
    apply mul_left_cancel₀ (C_ne_zero.mpr (by norm_num : (6 : K) ≠ 0))
    have hc (a b : K) (hb : b ≠ 0) : C b * C (a / b) = C a := by
      rw [← C_mul, mul_div_cancel₀ _ hb]
    calc C (6 : K) * ((X - C (3 / 2 : K)) * (X - C (4 / 3 : K)))
        = (C (2 : K) * X - C 2 * C (3 / 2 : K)) * (C (3 : K) * X - C 3 * C (4 / 3 : K)) := by
            rw [show C (6 : K) = C 2 * C 3 by rw [← C_mul]; norm_num]; ring
      _ = (2 * X - 3) * (3 * X - 4) := by
            rw [hc 3 2 (by norm_num), hc 4 3 (by norm_num)]; simp only [C_ofNat]
      _ = (C (6 : K) * C (1 / 6 : K)) * ((X - 1) ^ 2 + 1) +
            (C (6 : K) * C (5 / 6 : K)) * g₂ := by
            rw [hc 1 6 (by norm_num), hc 5 6 (by norm_num)]; simp only [C_1, C_ofNat, one_mul]
            dsimp [g₂]; ring
      _ = C (6 : K) * (C (1 / 6 : K) * ((X - 1) ^ 2 + 1) + C (5 / 6 : K) * g₂) := by ring
  have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure (naturalGenerators S₁)
  have h1_qm : X + 2 ∈ AddSubmonoid.quadraticModuleClosure (naturalGenerators S₁) := by
    rw [hid1, one_mul]
    exact (AddSubmonoid.quadraticModuleClosure _).add_mem hqm.one_mem
      (AddSubmonoid.subset_quadraticModuleClosure _ (by rw [hS₁_eq]; simp))
  have h2_qm : (X - C (3 / 2 : K)) * (X - C (4 / 3 : K)) ∈
      AddSubmonoid.quadraticModuleClosure (naturalGenerators S₁) := by
    have h16 : IsSumSq (C (1 / 6 : K) : K[X]) := by
      simpa using isSumSq_C_nat_div (K := K) 1 6 (by norm_num)
    have h56 : IsSumSq (C (5 / 6 : K) : K[X]) := by
      simpa using isSumSq_C_nat_div (K := K) 5 6 (by norm_num)
    rw [hid2]
    exact (AddSubmonoid.quadraticModuleClosure _).add_mem
      (hqm.mem_of_isSumSq (h16.mul ((IsSquare.sq _).isSumSq.add .one)))
      (hqm.isSumSq_mul_mem h56
        (AddSubmonoid.subset_quadraticModuleClosure _ (by rw [hS₁_eq]; simp)))
  have hid3 : (X + 2) * (X - C (3 / 2 : K)) * (X - C (4 / 3 : K)) =
      C (1 / 6 : K) * ((X - 1) ^ 2 + 1) + C (5 / 6 : K) * g₂ +
        C (1 / 6 : K) * ((X - 1) ^ 2 + 1) * g₁ + C (5 / 6 : K) * (g₁ * g₂) := by
    rw [mul_assoc, hid1, hid2]; ring
  have hpo : (X + 2) * (X - C (3 / 2 : K)) * (X - C (4 / 3 : K)) ∈
      Subsemiring.preorderingClosure (naturalGenerators S₁) := by
    have hqm_le : AddSubmonoid.quadraticModuleClosure (naturalGenerators S₁) ≤
        (Subsemiring.preorderingClosure (naturalGenerators S₁)).toAddSubmonoid :=
      (AddSubmonoid.quadraticModuleClosure_le_iff
        (Subsemiring.isQuadraticModule_toAddSubmonoid_iff.mpr
          (Subsemiring.sumSq_le_preorderingClosure _))).mpr
        (Subsemiring.subset_preorderingClosure _)
    rw [mul_assoc]; exact (Subsemiring.preorderingClosure _).mul_mem (hqm_le h1_qm) (hqm_le h2_qm)
  have hnot : (X + 1) * (X - 1) * (X - 2) ∉ naturalGenerators S₁ := by
    rw [hS₁_eq]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h | h | h)
    · have hv := congrArg (Polynomial.eval (1 : K)) h; simp [g₁] at hv; norm_num at hv
    · have hv := congrArg (Polynomial.eval (-1 : K)) h; simp [g₂] at hv; norm_num at hv
    · have hv := congrArg (Polynomial.eval (1 : K)) h; simp at hv; norm_num at hv
    · have hv := congrArg (Polynomial.eval (1 : K)) h; simp at hv; norm_num at hv
  exact ⟨hid1, hid2, h1_qm, h2_qm, hid3, hpo, hnot⟩

end BackgroundExample

/-! ### Section 3: Product Certificates (`sec:cert-prod-natur-1`) -/

section ProductExample

/-- **Example `sec:cert-prod-natur-1` (`main.tex:868-871`, Step 3)**:
for `g₁ = X + 3`, `g₂ = (X + 2)(X + 1)`, `g₃ = (X - 1)(X - 2)`, `g₄ = -(X - 3)`,
`σ₃ = 1/40 X^2 + 1/10` and `τ₃ = 1/40` are sums of squares with
`1 = σ₃ * (g₁ * g₄) + τ₃ * (g₂ * g₃)`. -/
theorem example_product_step3 :
    let g₁ : ℚ[X] := X + 3
    let g₂ : ℚ[X] := (X + 2) * (X + 1)
    let g₃ : ℚ[X] := (X - 1) * (X - 2)
    let g₄ : ℚ[X] := -(X - 3)
    let σ₃ : ℚ[X] := C (1 / 40 : ℚ) * X ^ 2 + C (1 / 10 : ℚ)
    let τ₃ : ℚ[X] := C (1 / 40 : ℚ)
    IsSumSq σ₃ ∧ IsSumSq τ₃ ∧ 1 = σ₃ * (g₁ * g₄) + τ₃ * (g₂ * g₃) := by
  intro g₁ g₂ g₃ g₄ σ₃ τ₃
  refine ⟨(isSumSq_C_rat_mul_sq (by norm_num) X).add (isSumSq_C_rat (by norm_num)),
    isSumSq_C_rat (by norm_num), ?_⟩
  apply mul_left_cancel₀ (C_ne_zero.mpr (by norm_num : (40 : ℚ) ≠ 0))
  have h1 : C (40 : ℚ) * C (1 / 40 : ℚ) = 1 := by rw [← C_mul]; norm_num
  have h4 : C (40 : ℚ) * C (1 / 10 : ℚ) = 4 := by rw [← C_mul]; norm_num [C_ofNat]
  rw [show C (40 : ℚ) * (σ₃ * (g₁ * g₄) + τ₃ * (g₂ * g₃)) =
    ((C (40 : ℚ) * C (1 / 40 : ℚ)) * X ^ 2 + C (40 : ℚ) * C (1 / 10 : ℚ)) * (g₁ * g₄) +
      (C (40 : ℚ) * C (1 / 40 : ℚ)) * (g₂ * g₃) by dsimp [σ₃, τ₃]; ring]
  rw [h1, h4, C_ofNat, mul_one, one_mul]; dsimp [g₁, g₂, g₃, g₄]; ring

/-- **Example `sec:cert-prod-natur-1` (`main.tex:851-862`, Step 2)**:
exact `σ₂, τ₂` are sums of squares and satisfy `1 = σ₂ * (g₁ * g₄) + τ₂ * g₂`. -/
theorem example_product_step2 :
    let g₁ : ℚ[X] := X + 3
    let g₂ : ℚ[X] := (X + 2) * (X + 1)
    let g₄ : ℚ[X] := -(X - 3)
    let σ₂ : ℚ[X] :=
      C ((5077893 : ℚ) / 74983750) * (C (-(1210241 : ℚ) / 3385262) * X + 1) ^ 2 +
        C ((51983202049 : ℚ) / 253839639492500) * X ^ 2
    let τ₂ : ℚ[X] :=
      C ((29282713 : ℚ) / 149967500) * (C (-(22495125 : ℚ) / 117130852) * X + 1) ^ 2 +
        C ((116498980322719 : ℚ) / 70263284189240000) * X ^ 2
    IsSumSq σ₂ ∧ IsSumSq τ₂ ∧ 1 = σ₂ * (g₁ * g₄) + τ₂ * g₂ := by
  intro g₁ g₂ g₄ σ₂ τ₂
  refine ⟨(isSumSq_C_rat_mul_sq (by norm_num) _).add (isSumSq_C_rat_mul_sq (by norm_num) X),
    (isSumSq_C_rat_mul_sq (by norm_num) _).add (isSumSq_C_rat_mul_sq (by norm_num) X), ?_⟩
  symm
  refine eq_of_natDegree_le_of_forall_eval_eq (d := 4)
      (by dsimp only [g₁, g₂, g₄, σ₂, τ₂]; compute_degree!) (by compute_degree!) fun i _ ↦ ?_
  simp only [g₁, g₂, g₄, σ₂, τ₂, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X,
    eval_neg, eval_one, eval_ofNat]
  interval_cases i <;> norm_num

/-- **Example `sec:cert-prod-natur-1` (`main.tex:831-845`, Step 1)**:
exact `σ₁, τ₁` are sums of squares and satisfy `1 = σ₁ * (g₁ * g₂ * g₄) + τ₁ * g₃`. -/
theorem example_product_step1 :
    let g₁ : ℚ[X] := X + 3
    let g₂ : ℚ[X] := (X + 2) * (X + 1)
    let g₃ : ℚ[X] := (X - 1) * (X - 2)
    let g₄ : ℚ[X] := -(X - 3)
    let σ₁ : ℚ[X] :=
      C ((2240663747533 : ℚ) / 63928589899840) *
        (C (-(2838880455867 : ℚ) / 35850619960528) * X ^ 3 +
          C (-(5070279942435 : ℚ) / 35850619960528) * X ^ 2 + X +
          C (-(1954774155034 : ℚ) / 6721991242599)) ^ 2 +
      C ((4806615684894157212658049 : ℚ) / 322295566093820521913463120) *
        (C ((1965594740382545239529541 : ℚ) / 307623403833226061610115136) * X ^ 3 +
          C (-(17069241747242628077096889 : ℚ) / 153811701916613030805057568) * X ^ 2 + 1) ^ 2 +
      C ((45055618345457224538985176048524046579 : ℚ) /
          39331860854494354284103736102538215956480) *
        (C (-(60091193011842907178590284062434677153 : ℚ) /
            180222473381828898155940704194096186316) * X ^ 3 + X ^ 2) ^ 2 +
      C ((1608598652282431290179570962045004567738313138857 : ℚ) /
          5898940718879626314976720334559556906740992214317793280) * X ^ 6
    let τ₁ : ℚ[X] :=
      C ((3408243953093221 : ℚ) / 8182859507179520) *
        (C (-(81330974687725 : ℚ) / 3408243953093221) * X ^ 4 +
          C (-(3396784247798305 : ℚ) / 30674195577838989) * X ^ 3 +
          C ((630553521671491 : ℚ) / 3718084312465332) * X ^ 2 + X +
          C ((1844281814531328 : ℚ) / 3408243953093221)) ^ 2 +
      C ((5913932904047613728065258471 : ℚ) / 27235528744488255343321623080) *
        (C ((10740479987679269897853128335 : ℚ) / 1703212676365712753682794439648) * X ^ 4 +
          C (-(260955860135590366578430046149 : ℚ) /
              72670407524937077490465896091648) * X ^ 3 +
          C (-(2379845916734658371072298110809 : ℚ) /
              12111734587489512915077649348608) * X ^ 2 + 1) ^ 2 +
      C ((1085456813189269522216530332633425792209444565 : ℚ) /
          118930347021208299135706252768780883552781729792) *
        (C (-(1602913928501451029422394636199921184431802688 : ℚ) /
            16281852197839042833247954989501386883141668475) * X ^ 4 +
          C ((9671074188052417654083129659829142388068001791 : ℚ) /
              97691113187034256999487729937008321298850010850) * X ^ 3 + X ^ 2) ^ 2 +
      C ((81483365955960571648187500735366010328103022996482467469550969 : ℚ) /
          690675253323385404380206338600288558068186323163031057031692288000) *
        (C ((25734754223651000818159963525358900260248917738032343012730648 : ℚ) /
            81483365955960571648187500735366010328103022996482467469550969) * X ^ 4 + X ^ 3) ^ 2 +
      C ((13317839023340912696096944737535918990630326698700788196454800010845723911 : ℚ) /
          6751015224870915008960015389274073922308658036410110816951164361661316488668160) *
        X ^ 8
    IsSumSq σ₁ ∧ IsSumSq τ₁ ∧ 1 = σ₁ * (g₁ * g₂ * g₄) + τ₁ * g₃ := by
  intro g₁ g₂ g₃ g₄ σ₁ τ₁
  have hq := fun {q : ℚ} (hq : 0 ≤ q) (p : ℚ[X]) ↦ isSumSq_C_rat_mul_sq hq p
  refine ⟨(((hq (by norm_num) _).add (hq (by norm_num) _)).add (hq (by norm_num) _)).add
      (isSumSq_C_rat_mul_X_pow_even (by norm_num) 3),
    ((((hq (by norm_num) _).add (hq (by norm_num) _)).add (hq (by norm_num) _)).add
      (hq (by norm_num) _)).add (isSumSq_C_rat_mul_X_pow_even (by norm_num) 4), ?_⟩
  symm
  refine eq_of_natDegree_le_of_forall_eval_eq (d := 10)
      (by dsimp only [g₁, g₂, g₃, g₄, σ₁, τ₁]; compute_degree!) (by compute_degree!) fun i _ ↦ ?_
  simp only [g₁, g₂, g₃, g₄, σ₁, τ₁, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X,
    eval_neg, eval_one, eval_ofNat]
  interval_cases i <;> norm_num

/-- **Example `sec:cert-prod-natur-1` (`main.tex:824-877`, full product certificate)**:
combines Steps 1–3 and Case 1 (`main.tex:725-728`) to exhibit an explicit quadratic-module
certificate witnessing `g₂ * g₃ ∈ QM({g₁, g₂, g₃, g₄})` over `ℚ[X]`. -/
theorem example_product_cert :
    let g₁ : ℚ[X] := X + 3
    let g₂ : ℚ[X] := (X + 2) * (X + 1)
    let g₃ : ℚ[X] := (X - 1) * (X - 2)
    let g₄ : ℚ[X] := -(X - 3)
    g₂ * g₃ ∈ AddSubmonoid.quadraticModuleClosure ({g₁, g₂, g₃, g₄} : Set ℚ[X]) := by
  intro g₁ g₂ g₃ g₄
  obtain ⟨σ₁, τ₁, hσ₁, hτ₁, hbez1⟩ := (⟨_, _, example_product_step1⟩ : ∃ σ₁ τ₁ : ℚ[X],
    IsSumSq σ₁ ∧ IsSumSq τ₁ ∧ 1 = σ₁ * (g₁ * g₂ * g₄) + τ₁ * g₃)
  obtain ⟨σ₂, τ₂, hσ₂, hτ₂, hbez2⟩ := (⟨_, _, example_product_step2⟩ : ∃ σ₂ τ₂ : ℚ[X],
    IsSumSq σ₂ ∧ IsSumSq τ₂ ∧ 1 = σ₂ * (g₁ * g₄) + τ₂ * g₂)
  obtain ⟨σ₃, τ₃, hσ₃, hτ₃, hbez3⟩ := (⟨_, _, example_product_step3⟩ : ∃ σ₃ τ₃ : ℚ[X],
    IsSumSq σ₃ ∧ IsSumSq τ₃ ∧ 1 = σ₃ * (g₁ * g₄) + τ₃ * (g₂ * g₃))
  set G : Set ℚ[X] := {g₁, g₂, g₃, g₄}
  have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure G
  have h16 : IsSumSq (C (1 / 6 : ℚ)) := isSumSq_C_rat (by norm_num)
  have hid_14 : g₁ * g₄ = C (1 / 6 : ℚ) * ((X - 3) ^ 2 * g₁ + (X + 3) ^ 2 * g₄) := by
    apply mul_left_cancel₀ (C_ne_zero.mpr (by norm_num : (6 : ℚ) ≠ 0))
    have h61 : C (6 : ℚ) * C (1 / 6 : ℚ) = 1 := by rw [← C_mul]; norm_num
    rw [show C (6 : ℚ) * (C (1 / 6 : ℚ) * ((X - 3) ^ 2 * g₁ + (X + 3) ^ 2 * g₄)) =
        (C (6 : ℚ) * C (1 / 6 : ℚ)) * ((X - 3) ^ 2 * g₁ + (X + 3) ^ 2 * g₄) by ring,
      h61, one_mul, C_ofNat]
    dsimp [g₁, g₄]; ring
  have hid_124 : g₁ * g₂ * g₄ = σ₂ * (g₁ * g₄) ^ 2 * g₂ +
      C (1 / 6 : ℚ) * τ₂ * (g₄ * g₂) ^ 2 * g₁ + C (1 / 6 : ℚ) * τ₂ * (g₁ * g₂) ^ 2 * g₄ := by
    calc g₁ * g₂ * g₄ = (σ₂ * (g₁ * g₄) + τ₂ * g₂) * (g₁ * g₂ * g₄) := by rw [← hbez2, one_mul]
      _ = σ₂ * (g₁ * g₄) ^ 2 * g₂ + τ₂ * g₂ ^ 2 * (g₁ * g₄) := by ring
      _ = _ := by rw [hid_14]; ring
  have hg124_qm : g₁ * g₂ * g₄ ∈ AddSubmonoid.quadraticModuleClosure G := by
    rw [hid_124]
    refine (AddSubmonoid.quadraticModuleClosure G).add_mem
      ((AddSubmonoid.quadraticModuleClosure G).add_mem
        (hqm.isSumSq_mul_mem (hσ₂.mul (IsSquare.sq _).isSumSq)
          (AddSubmonoid.subset_quadraticModuleClosure G (by simp [G])))
        (hqm.isSumSq_mul_mem ((h16.mul hτ₂).mul (IsSquare.sq _).isSumSq)
          (AddSubmonoid.subset_quadraticModuleClosure G (by simp [G]))))
      (hqm.isSumSq_mul_mem ((h16.mul hτ₂).mul (IsSquare.sq _).isSumSq)
        (AddSubmonoid.subset_quadraticModuleClosure G (by simp [G])))
  have hg1234_qm : g₁ * g₂ * g₃ * g₄ ∈ AddSubmonoid.quadraticModuleClosure G := by
    rw [show g₁ * g₂ * g₃ * g₄ = σ₁ * (g₁ * g₂ * g₄) ^ 2 * g₃ + τ₁ * g₃ ^ 2 * (g₁ * g₂ * g₄) by
      calc g₁ * g₂ * g₃ * g₄ = (σ₁ * (g₁ * g₂ * g₄) + τ₁ * g₃) * (g₁ * g₂ * g₃ * g₄) := by
            rw [← hbez1, one_mul]
        _ = _ := by ring]
    exact (AddSubmonoid.quadraticModuleClosure G).add_mem
      (hqm.isSumSq_mul_mem (hσ₁.mul (IsSquare.sq _).isSumSq)
        (AddSubmonoid.subset_quadraticModuleClosure G (by simp [G])))
      (hqm.isSumSq_mul_mem (hτ₁.mul (IsSquare.sq _).isSumSq) hg124_qm)
  rw [show g₂ * g₃ = σ₃ * (g₁ * g₂ * g₃ * g₄) + τ₃ * (g₂ * g₃) ^ 2 by
    calc g₂ * g₃ = (σ₃ * (g₁ * g₄) + τ₃ * (g₂ * g₃)) * (g₂ * g₃) := by rw [← hbez3, one_mul]
      _ = _ := by ring]
  exact (AddSubmonoid.quadraticModuleClosure G).add_mem (hqm.isSumSq_mul_mem hσ₃ hg1234_qm)
    (hqm.mem_of_isSumSq (hτ₃.mul (IsSquare.sq _).isSumSq))

end ProductExample

/-! ### Section 4.2: Compactification (`sec:addit-constr-from-2`, `sec:comp-algor-1`, `3`) -/

section CompactificationExamples

/-- **Examples `sec:addit-constr-from-2` & `sec:comp-algor-1` (`main.tex:1007-1025, 1110-1123`)**:
right-unbounded compactification of `g₁ = (X + 1)(X - 2)(X - 4)` with `g₂ = -(X - 1)` via
`h = -(X - 5)` over any ordered field `K`. -/
theorem example_compact_right {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    let g₁ : K[X] := (X + 1) * (X - 2) * (X - 4)
    let g₂ : K[X] := -(X - 1)
    let h : K[X] := -(X - 5)
    let σ : K[X] := C (1 / 18 : K)
    let τ : K[X] := C (1 / 18 : K) * (X ^ 2 + 2)
    IsSumSq σ ∧ IsSumSq τ ∧ 1 = σ * g₁ + τ * h ∧ h = 4 + g₂ ∧
      h = C ((78266 : K) / 78991) *
          ((X - C ((19929 : K) / 78266)) ^ 2 + C ((2949332587 : K) / 6125566756)) +
          C ((39133 : K) / 78991) * g₁ + C ((39133 : K) / 78991) * (X - 1) ^ 2 * g₂ ∧
      g₁ * h = 4 * σ * g₁ ^ 2 + h ^ 2 * τ * g₁ + σ * g₁ ^ 2 * g₂ ∧
      g₁ * h ∈ AddSubmonoid.quadraticModuleClosure ({g₁, g₂} : Set K[X]) ∧
      uniBasicClosedSet ({g₁, g₂} : Set K[X]) = Set.Icc (-1 : K) 1 ∧
      uniBasicClosedSet ({g₁ * h} : Set K[X]) = Set.Icc (-1 : K) 2 ∪ Set.Icc 4 5 := by
  intro g₁ g₂ h σ τ
  have hσ_ss : IsSumSq σ := by simpa [σ] using isSumSq_C_nat_div (K := K) 1 18 (by norm_num)
  have hτ_ss : IsSumSq τ :=
    hσ_ss.mul ((IsSquare.sq X).isSumSq.add ((IsSumSq.natCast 2).map (Nat.castRingHom K[X])))
  have hbez : 1 = σ * g₁ + τ * h := by
    apply mul_left_cancel₀ (C_ne_zero.mpr (by norm_num : (18 : K) ≠ 0))
    rw [show C (18 : K) * (σ * g₁ + τ * h) = (C (18 : K) * C (1 / 18)) * (g₁ + (X ^ 2 + 2) * h)
      by dsimp [σ, τ]; ring]
    rw [← C_mul, show (18 : K) * (1 / 18) = 1 by norm_num, C_1, one_mul, mul_one, C_ofNat]
    dsimp [g₁, h]; ring
  have hh_simple : h = 4 + g₂ := by dsimp [h, g₂]; ring
  have hh_alg : h = C ((78266 : K) / 78991) *
      ((X - C ((19929 : K) / 78266)) ^ 2 + C ((2949332587 : K) / 6125566756)) +
      C ((39133 : K) / 78991) * g₁ + C ((39133 : K) / 78991) * (X - 1) ^ 2 * g₂ := by
    apply mul_left_cancel₀ (C_ne_zero.mpr (by norm_num : (78991 * 78266 : K) ≠ 0))
    have hc1 : C (78991 * 78266 : K) * C ((78266 : K) / 78991) = C (78266 : K) ^ 2 := by
      rw [← C_mul, ← C_pow]; congr 1; norm_num
    have hsq : C (78266 : K) ^ 2 * ((X - C ((19929 : K) / 78266)) ^ 2 +
        C ((2949332587 : K) / 6125566756)) = (78266 * X - 19929) ^ 2 + 2949332587 := by
      calc C (78266 : K) ^ 2 * ((X - C ((19929 : K) / 78266)) ^ 2 +
            C ((2949332587 : K) / 6125566756))
          = (C (78266 : K) * X - C (78266 : K) * C ((19929 : K) / 78266)) ^ 2 +
              C (78266 : K) ^ 2 * C ((2949332587 : K) / 6125566756) := by ring
        _ = (78266 * X - 19929) ^ 2 + 2949332587 := by
            rw [← C_mul, ← C_pow, ← C_mul]; norm_num [C_ofNat]
    have hc4 : C (78991 * 78266 : K) * C ((39133 : K) / 78991) = 78266 * 39133 := by
      rw [← C_mul, show (78991 * 78266 : K) * (39133 / 78991) = 78266 * 39133 by norm_num,
        C_mul, C_ofNat, C_ofNat]
    calc C (78991 * 78266 : K) * h = 78991 * 78266 * h := by rw [C_mul, C_ofNat, C_ofNat]
      _ = (78266 * X - 19929) ^ 2 + 2949332587 +
            78266 * 39133 * g₁ + 78266 * 39133 * (X - 1) ^ 2 * g₂ := by dsimp [h, g₁, g₂]; ring
      _ = _ := by rw [← hsq, ← hc1, ← hc4]; ring
  have hcert : g₁ * h = 4 * σ * g₁ ^ 2 + h ^ 2 * τ * g₁ + σ * g₁ ^ 2 * g₂ := by
    calc g₁ * h = (σ * g₁ + τ * h) * (g₁ * h) := by rw [← hbez, one_mul]
      _ = σ * g₁ ^ 2 * (4 + g₂) + h ^ 2 * τ * g₁ := by rw [← hh_simple]; ring
      _ = 4 * σ * g₁ ^ 2 + h ^ 2 * τ * g₁ + σ * g₁ ^ 2 * g₂ := by ring
  have hqm_mem : g₁ * h ∈ AddSubmonoid.quadraticModuleClosure ({g₁, g₂} : Set K[X]) := by
    rw [hcert]
    have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure ({g₁, g₂} : Set K[X])
    have h4 : IsSumSq (4 : K[X]) := by simpa using (IsSumSq.natCast 4).map (Nat.castRingHom K[X])
    exact (AddSubmonoid.quadraticModuleClosure _).add_mem
      ((AddSubmonoid.quadraticModuleClosure _).add_mem
        (hqm.mem_of_isSumSq ((h4.mul hσ_ss).mul (IsSquare.sq g₁).isSumSq))
        (hqm.isSumSq_mul_mem ((IsSquare.sq h).isSumSq.mul hτ_ss)
          (AddSubmonoid.subset_quadraticModuleClosure _ (by simp))))
      (hqm.isSumSq_mul_mem (hσ_ss.mul (IsSquare.sq g₁).isSumSq)
        (AddSubmonoid.subset_quadraticModuleClosure _ (by simp)))
  have hloc_G : uniBasicClosedSet ({g₁, g₂} : Set K[X]) = Set.Icc (-1 : K) 1 := by
    ext x; simp only [mem_uniBasicClosedSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq, Set.mem_Icc, g₁, g₂, eval_mul, eval_add, eval_sub,
      eval_neg, eval_X, eval_one, eval_ofNat]
    rw [show (x + 1) * (x - 2) * (x - 4) = (x - -1) * (x - 2) * (x - 4) by ring,
      cubic_pos_roots_nonneg_iff (by norm_num) (by norm_num)]
    simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by rcases h1 with ⟨ha, _⟩ | ha <;> linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨Or.inl ⟨h1, by linarith⟩, by linarith⟩⟩
  have hloc_fh : uniBasicClosedSet ({g₁ * h} : Set K[X]) = Set.Icc (-1 : K) 2 ∪ Set.Icc 4 5 := by
    ext x; simp only [mem_uniBasicClosedSet_iff, Set.mem_singleton_iff, forall_eq, g₁, h,
      eval_mul, eval_add, eval_sub, eval_neg, eval_X, eval_one, eval_ofNat]
    rw [show (x + 1) * (x - 2) * (x - 4) * -(x - 5) = -(x - -1) * (x - 2) * (x - 4) * (x - 5)
      by ring]
    exact quartic_four_roots_nonneg_iff (by norm_num) (by norm_num) (by norm_num) x
  exact ⟨hσ_ss, hτ_ss, hbez, hh_simple, hh_alg, hcert, hqm_mem, hloc_G, hloc_fh⟩

/-- **Example `sec:comp-algor-3` (`main.tex:1125-1155`, empty-locus compactification)**:
for `g₁ = X - 1`, `g₂ = -(X + 2)(X + 1)(X - 2)(X - 3)`, `g₃ = (X + 1)(X - 4)`, we have
`uniBasicClosedSet {g₁, g₂, g₃} = ∅`; the printed `ρ₀, ρ₂` (`main.tex:1141-1148`) satisfy
`ρ₀ + ρ₂ * g₂ = -(X - 5)` yielding `g₁ * (-(X - 5)) ∈ QM({g₁, g₂, g₃})`; and an explicit
`QM({g₁, g₂, g₃})` certificate of `h = -(X - 2)` yields `g₁ * (-(X - 2)) ∈ QM({g₁, g₂, g₃})`. -/
theorem example_compact_empty_locus :
    let g₁ : ℚ[X] := X - 1
    let g₂ : ℚ[X] := -(X + 2) * (X + 1) * (X - 2) * (X - 3)
    let g₃ : ℚ[X] := (X + 1) * (X - 4)
    let ρ₀ : ℚ[X] :=
      C ((1616315 : ℚ) / 140311) *
        (C (-(13168023 : ℚ) / 64652600) * X ^ 2 + C ((469529 : ℚ) / 3232630) * X + 1) ^ 2 +
      C ((146587437152 : ℚ) / 226786773965) *
        (C (-(3674166724833 : ℚ) / 11726994972160) * X ^ 2 + X) ^ 2 +
      C ((1304025475172613633 : ℚ) / 658170556615496704000) * X ^ 4
    let ρ₂ : ℚ[X] := C ((76230 : ℚ) / 140311)
    let r₀ : ℚ[X] :=
      C (1 / 10 : ℚ) * (X ^ 2 - X - 7) ^ 2 + C (1 / 10 : ℚ) * (X - C (1 / 2 : ℚ)) ^ 2 +
        C (11 / 40 : ℚ)
    uniBasicClosedSet ({g₁, g₂, g₃} : Set ℚ[X]) = ∅ ∧
      1 = 1 * g₁ + 1 * (-(X - 2)) ∧
      1 = C (1 / 4 : ℚ) * g₁ + C (1 / 4 : ℚ) * (-(X - 5)) ∧
      IsSumSq ρ₀ ∧ IsSumSq ρ₂ ∧ ρ₀ + ρ₂ * g₂ = -(X - 5) ∧
      IsSumSq r₀ ∧ -(X - 2) = r₀ + C (1 / 10 : ℚ) * g₂ + C (1 / 2 : ℚ) * g₃ ∧
      g₁ * (-(X - 5)) ∈ AddSubmonoid.quadraticModuleClosure ({g₁, g₂, g₃} : Set ℚ[X]) ∧
      g₁ * (-(X - 2)) ∈ AddSubmonoid.quadraticModuleClosure ({g₁, g₂, g₃} : Set ℚ[X]) := by
  intro g₁ g₂ g₃ ρ₀ ρ₂ r₀
  have hempty : uniBasicClosedSet ({g₁, g₂, g₃} : Set ℚ[X]) = ∅ := by
    ext x; simp only [mem_uniBasicClosedSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq, Set.mem_empty_iff_false, iff_false, not_and,
      g₁, g₂, g₃, eval_mul, eval_add, eval_sub, eval_neg, eval_X, eval_one, eval_ofNat]
    intro h1 h2 h3
    have hx4 : 4 ≤ x := by nlinarith
    have hp1 : 0 < (x + 2) * (x + 1) := by nlinarith
    have hp2 : 0 < (x - 2) * (x - 3) := by nlinarith
    rw [show -(x + 2) * (x + 1) * (x - 2) * (x - 3) = -((x + 2) * (x + 1) * ((x - 2) * (x - 3)))
      by ring] at h2
    linarith [mul_pos hp1 hp2]
  have hbez2 : 1 = 1 * g₁ + 1 * (-(X - 2)) := by dsimp [g₁]; ring
  have hbez5 : 1 = C (1 / 4 : ℚ) * g₁ + C (1 / 4 : ℚ) * (-(X - 5)) := by
    symm; refine eq_of_natDegree_le_of_forall_eval_eq (d := 1)
      (by dsimp only [g₁]; compute_degree!) (by compute_degree!) fun i _ ↦ ?_
    simp only [g₁, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_neg, eval_one, eval_ofNat]
    interval_cases i <;> norm_num
  have hρ₀_ss : IsSumSq ρ₀ := ((isSumSq_C_rat_mul_sq (by norm_num) _).add
    (isSumSq_C_rat_mul_sq (by norm_num) _)).add (isSumSq_C_rat_mul_X_pow_even (by norm_num) 2)
  have hρ₂_ss : IsSumSq ρ₂ := isSumSq_C_rat (by norm_num)
  have hρ_eq : ρ₀ + ρ₂ * g₂ = -(X - 5) := by
    refine eq_of_natDegree_le_of_forall_eval_eq (d := 4)
        (by dsimp only [ρ₀, ρ₂, g₂]; compute_degree!) (by compute_degree!) fun i _ ↦ ?_
    simp only [ρ₀, ρ₂, g₂, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X,
      eval_neg, eval_one, eval_ofNat]
    interval_cases i <;> norm_num
  have hr₀_ss : IsSumSq r₀ := ((isSumSq_C_rat_mul_sq (by norm_num) _).add
    (isSumSq_C_rat_mul_sq (by norm_num) _)).add (isSumSq_C_rat (by norm_num))
  have hr_eq : -(X - 2) = r₀ + C (1 / 10 : ℚ) * g₂ + C (1 / 2 : ℚ) * g₃ := by
    refine eq_of_natDegree_le_of_forall_eval_eq (d := 4) (by compute_degree!)
        (by dsimp only [r₀, g₂, g₃]; compute_degree!) fun i _ ↦ ?_
    simp only [r₀, g₂, g₃, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X,
      eval_neg, eval_one, eval_ofNat]
    interval_cases i <;> norm_num
  set G : Set ℚ[X] := {g₁, g₂, g₃}
  have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure G
  have h5_qm : -(X - 5) ∈ AddSubmonoid.quadraticModuleClosure G := by
    rw [← hρ_eq]
    exact (AddSubmonoid.quadraticModuleClosure G).add_mem (hqm.mem_of_isSumSq hρ₀_ss)
      (hqm.isSumSq_mul_mem hρ₂_ss (AddSubmonoid.subset_quadraticModuleClosure G (by simp [G])))
  have h2_qm : -(X - 2) ∈ AddSubmonoid.quadraticModuleClosure G := by
    rw [hr_eq]
    exact (AddSubmonoid.quadraticModuleClosure G).add_mem
      ((AddSubmonoid.quadraticModuleClosure G).add_mem (hqm.mem_of_isSumSq hr₀_ss)
        (hqm.isSumSq_mul_mem (isSumSq_C_rat (by norm_num))
          (AddSubmonoid.subset_quadraticModuleClosure G (by simp [G]))))
      (hqm.isSumSq_mul_mem (isSumSq_C_rat (by norm_num))
        (AddSubmonoid.subset_quadraticModuleClosure G (by simp [G])))
  have hg1h5 : g₁ * (-(X - 5)) ∈ AddSubmonoid.quadraticModuleClosure G := by
    rw [show g₁ * (-(X - 5)) = C (1 / 4 : ℚ) * g₁ ^ 2 * (-(X - 5)) +
      C (1 / 4 : ℚ) * (-(X - 5)) ^ 2 * g₁ by
      calc g₁ * (-(X - 5)) = (C (1 / 4 : ℚ) * g₁ + C (1 / 4 : ℚ) * (-(X - 5))) *
            (g₁ * (-(X - 5))) := by rw [← hbez5, one_mul]
        _ = _ := by ring]
    exact (AddSubmonoid.quadraticModuleClosure G).add_mem
      (hqm.isSumSq_mul_mem ((isSumSq_C_rat (by norm_num)).mul (IsSquare.sq g₁).isSumSq) h5_qm)
      (hqm.isSumSq_mul_mem ((isSumSq_C_rat (by norm_num)).mul (IsSquare.sq _).isSumSq)
        (AddSubmonoid.subset_quadraticModuleClosure G (by simp [G])))
  have hg1h2 : g₁ * (-(X - 2)) ∈ AddSubmonoid.quadraticModuleClosure G := by
    rw [show g₁ * (-(X - 2)) = g₁ ^ 2 * (-(X - 2)) + (-(X - 2)) ^ 2 * g₁ by
      calc g₁ * (-(X - 2)) =
            (1 * g₁ + 1 * (-(X - 2))) * (g₁ * (-(X - 2))) := by rw [← hbez2, one_mul]
        _ = _ := by ring]
    exact (AddSubmonoid.quadraticModuleClosure G).add_mem (hqm.sq_mul_mem g₁ h2_qm)
      (hqm.sq_mul_mem (-(X - 2)) (AddSubmonoid.subset_quadraticModuleClosure G (by simp [G])))
  exact ⟨hempty, hbez2, hbez5, hρ₀_ss, hρ₂_ss, hρ_eq, hr₀_ss, hr_eq, hg1h5, hg1h2⟩

end CompactificationExamples

/-! ### Section 4.4: Removing Redundant Intervals -/

section RedundantIntervalExamples

/-- **Example `sec:remov-disj-interv-1` (`main.tex:1286-1308`)**:
removing `[-1, 1]` from `g₁ = -(X + 4)(X + 3)(X + 1)(X - 1)(X - 3)(X - 4)` via
`g₂ = (X + 2)(X - 2)`, computing the locus `[-6, -3] ∪ [3, 6]`, and certifying
`(X + 3)(X - 3) ∈ QM({g₁, g₂})` over `ℝ[X]`. -/
theorem example_remove_disjoint_1 :
    let g₁ : ℝ[X] := -(X + 4) * (X + 3) * (X + 1) * (X - 1) * (X - 3) * (X - 4)
    let g₂ : ℝ[X] := (X + 2) * (X - 2)
    let p : ℝ[X] := g₁ + C (175 / 216 : ℝ) * ((X + 3) * (X - 3)) ^ 2 * g₂
    p = C (1 / 216 : ℝ) * (41 * X ^ 2 + 79) * (-(X + 6) * (X + 3) * (X - 3) * (X - 6)) ∧
      uniBasicClosedSet ({p} : Set ℝ[X]) = Set.Icc (-6 : ℝ) (-3) ∪ Set.Icc 3 6 ∧
      (X + 3) * (X - 3) ∈ AddSubmonoid.quadraticModuleClosure ({g₁, g₂} : Set ℝ[X]) := by
  intro g₁ g₂ p
  have hid : p = C (1 / 216 : ℝ) * (41 * X ^ 2 + 79) *
      (-(X + 6) * (X + 3) * (X - 3) * (X - 6)) := by
    apply mul_left_cancel₀ (C_ne_zero.mpr (by norm_num : (216 : ℝ) ≠ 0))
    have h1 : C (216 : ℝ) * C (175 / 216 : ℝ) = 175 := by rw [← C_mul]; norm_num [C_ofNat]
    rw [show C (216 : ℝ) * (C (1 / 216 : ℝ) * (41 * X ^ 2 + 79) *
        (-(X + 6) * (X + 3) * (X - 3) * (X - 6))) = (C (216 : ℝ) * C (1 / 216 : ℝ)) *
        (41 * X ^ 2 + 79) * (-(X + 6) * (X + 3) * (X - 3) * (X - 6)) by ring]
    rw [← C_mul, show (216 : ℝ) * (1 / 216) = 1 by norm_num, C_1, one_mul]
    rw [show C (216 : ℝ) * p = C (216 : ℝ) * g₁ +
      (C (216 : ℝ) * C (175 / 216 : ℝ)) * ((X + 3) * (X - 3)) ^ 2 * g₂ by dsimp [p]; ring]
    rw [h1, C_ofNat]; dsimp [g₁, g₂]; ring
  have hloc : uniBasicClosedSet ({p} : Set ℝ[X]) = Set.Icc (-6 : ℝ) (-3) ∪ Set.Icc 3 6 := by
    ext x; simp only [mem_uniBasicClosedSet_iff, Set.mem_singleton_iff, forall_eq, hid, eval_mul,
      eval_add, eval_sub, eval_neg, eval_pow, eval_C, eval_X, eval_ofNat]
    have hpos_pre : 0 < ((1 : ℝ) / 216) * (41 * x ^ 2 + 79) := by positivity
    rw [show ((1 : ℝ) / 216) * (41 * x ^ 2 + 79) * (-(x + 6) * (x + 3) * (x - 3) * (x - 6)) =
      (((1 : ℝ) / 216) * (41 * x ^ 2 + 79)) * (-(x - -6) * (x - -3) * (x - 3) * (x - 6)) by ring]
    exact ⟨fun hp ↦ (quartic_four_roots_nonneg_iff (by norm_num) (by norm_num) (by norm_num) x).mp
        (nonneg_of_mul_nonneg_right hp hpos_pre),
      fun hx ↦ mul_nonneg hpos_pre.le
        ((quartic_four_roots_nonneg_iff (by norm_num) (by norm_num) (by norm_num) x).mpr hx)⟩
  have hp_qm : p ∈ AddSubmonoid.quadraticModuleClosure ({g₁, g₂} : Set ℝ[X]) := by
    have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure ({g₁, g₂} : Set ℝ[X])
    have hss : IsSumSq (C (175 / 216 : ℝ) : ℝ[X]) := by
      simpa using isSumSq_C_nat_div (K := ℝ) 175 216 (by norm_num)
    exact (AddSubmonoid.quadraticModuleClosure _).add_mem
      (AddSubmonoid.subset_quadraticModuleClosure _ (by simp))
      (hqm.isSumSq_mul_mem (hss.mul (IsSquare.sq _).isSumSq)
        (AddSubmonoid.subset_quadraticModuleClosure _ (by simp)))
  let t₁ : ℝ[X] := (X + 3) * (X - 3)
  let t₂ : ℝ[X] := C (1 / 216 : ℝ) * (41 * X ^ 2 + 79) * (-(X + 6) * (X - 6))
  have hcop : IsCoprime t₁ t₂ := by
    have h1 : IsCoprime (X + 3 : ℝ[X]) t₂ := by
      rw [show (X + 3 : ℝ[X]) = X - C (-3) by rw [C_neg, C_ofNat]; ring,
        isCoprime_X_sub_C_left_iff]
      dsimp [t₂]; simp only [eval_mul, eval_add, eval_sub, eval_neg, eval_pow, eval_C, eval_X,
        eval_ofNat]; norm_num
    have h2 : IsCoprime (X - 3 : ℝ[X]) t₂ := by
      rw [show (X - 3 : ℝ[X]) = X - C 3 by rw [C_ofNat], isCoprime_X_sub_C_left_iff]
      dsimp [t₂]; simp only [eval_mul, eval_add, eval_sub, eval_neg, eval_pow, eval_C, eval_X,
        eval_ofNat]; norm_num
    exact h1.mul_left h2
  have hbd : ∃ B : ℝ, ∀ x ∈ uniBasicClosedSet ({p} : Set ℝ[X]), |x| ≤ B := by
    refine ⟨6, fun x hx ↦ ?_⟩; rw [hloc] at hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
  have ht₁ : t₁ ∈ posSet (uniBasicClosedSet ({p} : Set ℝ[X])) := by
    rw [mem_posSet_iff, hloc]
    rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> dsimp [t₁] <;> simp only [eval_mul, eval_add, eval_sub,
      eval_X, eval_ofNat] <;> nlinarith
  have ht₂ : t₂ ∈ posSet (uniBasicClosedSet ({p} : Set ℝ[X])) := by
    rw [mem_posSet_iff, hloc]
    rintro x hx; dsimp [t₂]; simp only [eval_mul, eval_add, eval_sub, eval_neg, eval_pow, eval_C,
      eval_X, eval_ofNat]
    have hpre : 0 ≤ ((1 : ℝ) / 216) * (41 * x ^ 2 + 79) := by positivity
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact mul_nonneg hpre (by nlinarith)
  exact ⟨hid, hloc, factor_mem_quadraticModuleClosure_of_bounded
    (by rw [hid]; dsimp [t₁, t₂]; ring) hp_qm hcop hbd ht₁ ht₂⟩

/-- **Example `sec:remov-disj-interv-2` (`main.tex:1310-1327`)**:
odd-multiplicity variant `g₁ = -(X+4)(X+3)^3(X+1)(X-1)(X-3)^5(X-4)` retains the locus
`[-6, -3] ∪ [3, 6]`. -/
theorem example_remove_disjoint_2 {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    let g₁ : K[X] := -(X + 4) * (X + 3) ^ 3 * (X + 1) * (X - 1) * (X - 3) ^ 5 * (X - 4)
    let g₂ : K[X] := (X + 2) * (X - 2)
    let p : K[X] := g₁ + C (175 / 216 : K) * ((X + 3) ^ 2 * (X - 3) ^ 3) ^ 2 * g₂
    p = C (1 / 216 : K) * (41 * X ^ 2 + 79) *
        (-(X + 6) * (X + 3) ^ 3 * (X - 3) ^ 5 * (X - 6)) ∧
      uniBasicClosedSet ({p} : Set K[X]) = Set.Icc (-6 : K) (-3) ∪ Set.Icc 3 6 := by
  intro g₁ g₂ p
  have hid : p = C (1 / 216 : K) * (41 * X ^ 2 + 79) *
      (-(X + 6) * (X + 3) ^ 3 * (X - 3) ^ 5 * (X - 6)) := by
    apply mul_left_cancel₀ (C_ne_zero.mpr (by norm_num : (216 : K) ≠ 0))
    have h1 : C (216 : K) * C (175 / 216 : K) = 175 := by rw [← C_mul]; norm_num [C_ofNat]
    rw [show C (216 : K) * (C (1 / 216 : K) * (41 * X ^ 2 + 79) *
        (-(X + 6) * (X + 3) ^ 3 * (X - 3) ^ 5 * (X - 6))) = (C (216 : K) * C (1 / 216 : K)) *
        (41 * X ^ 2 + 79) * (-(X + 6) * (X + 3) ^ 3 * (X - 3) ^ 5 * (X - 6)) by ring]
    rw [← C_mul, show (216 : K) * (1 / 216) = 1 by norm_num, C_1, one_mul]
    rw [show C (216 : K) * p = C (216 : K) * g₁ +
      (C (216 : K) * C (175 / 216 : K)) * ((X + 3) ^ 2 * (X - 3) ^ 3) ^ 2 * g₂ by
      dsimp [p]; ring]
    rw [h1, C_ofNat]; dsimp [g₁, g₂]; ring
  refine ⟨hid, ?_⟩
  ext x; simp only [mem_uniBasicClosedSet_iff, Set.mem_singleton_iff, forall_eq, hid, eval_mul,
    eval_add, eval_sub, eval_neg, eval_pow, eval_C, eval_X, eval_ofNat]
  have hpre : 0 < ((1 : K) / 216) * (41 * x ^ 2 + 79) := by positivity
  have hsq : 0 ≤ (x + 3) ^ 2 * (x - 3) ^ 4 := by positivity
  rw [show ((1 : K) / 216) * (41 * x ^ 2 + 79) *
      (-(x + 6) * (x + 3) ^ 3 * (x - 3) ^ 5 * (x - 6)) =
    (((1 : K) / 216) * (41 * x ^ 2 + 79)) * ((x + 3) ^ 2 * (x - 3) ^ 4) *
      (-(x - -6) * (x - -3) * (x - 3) * (x - 6)) by ring]
  refine ⟨fun hp ↦ ?_, fun hx ↦ mul_nonneg (mul_nonneg hpre.le hsq)
    ((quartic_four_roots_nonneg_iff (by norm_num) (by norm_num) (by norm_num) x).mpr hx)⟩
  by_cases h3 : x = -3; · left; norm_num [h3]
  by_cases h3' : x = 3; · right; norm_num [h3']
  have ha : x + 3 ≠ 0 := fun h0 ↦ h3 (by linarith)
  have hb : x - 3 ≠ 0 := sub_ne_zero.mpr h3'
  have hsq_pos : 0 < (x + 3) ^ 2 * (x - 3) ^ 4 := by positivity
  exact (quartic_four_roots_nonneg_iff (by norm_num) (by norm_num) (by norm_num) x).mp
    (nonneg_of_mul_nonneg_right hp (mul_pos hpre hsq_pos))

/-- **Example `sec:remov-disj-interv-3` (`main.tex:1329-1352`, corrected identity, non-saturation
phenomenon, and `algRemoveStrictPosBet` repair)**:
for `g₁ = -(X + 3)^2 (X + 1)(X - 1)(X - 3)^4` and `g₂ = (X + 2)(X - 2)`:
1. `lhs₃` equals `1/196 * (5(X^2 - 3)^2 + 44) * (X+4)(X+3)^2(X-3)^4(X-4)` (positive sign on
   `(X+4)...(X-4)` vs. `main.tex:1346`), with unbounded locus `(-∞, -4] ∪ {-3, 3} ∪ [4, ∞)`.
2. `uniBasicClosedSet {g₁, g₂} = {-3, 3}`, yet `(X + 3)(X - 3) ∉ QM({g₁, g₂})`.
3. `algRemoveStrictPosBet g₁ (-3) 3` constructs `p' ∈ QM({g₁, g₂})` with `p' < 0` on `(-3, 3)`
   and `p'.rootMultiplicity (±3) = g₁.rootMultiplicity (±3)`. -/
theorem example_remove_disjoint_3_repaired :
    let g₁ : ℝ[X] := -(X + 3) ^ 2 * (X + 1) * (X - 1) * (X - 3) ^ 4
    let g₂ : ℝ[X] := (X + 2) * (X - 2)
    let lhs₃ : ℝ[X] := g₁ + C (5 / 196 : ℝ) * ((X + 3) ^ 2 * (X - 3) ^ 3) ^ 2 * g₂
    let res := algRemoveStrictPosBet g₁ (-3) 3
    let p' := g₁ + res.2 * res.1
    lhs₃ = C (1 / 196 : ℝ) * (5 * (X ^ 2 - 3) ^ 2 + 44) *
        ((X + 4) * (X + 3) ^ 2 * (X - 3) ^ 4 * (X - 4)) ∧
      uniBasicClosedSet ({lhs₃} : Set ℝ[X]) = Set.Iic (-4 : ℝ) ∪ {-3, 3} ∪ Set.Ici 4 ∧
      uniBasicClosedSet ({g₁, g₂} : Set ℝ[X]) = {-3, 3} ∧
      (X + 3) * (X - 3) ∉ AddSubmonoid.quadraticModuleClosure ({g₁, g₂} : Set ℝ[X]) ∧
      p' ∈ AddSubmonoid.quadraticModuleClosure ({g₁, g₂} : Set ℝ[X]) ∧
      (∀ x ∈ Set.Ioo (-3 : ℝ) 3, p'.eval x < 0) ∧
      p'.rootMultiplicity (-3) = g₁.rootMultiplicity (-3) ∧
      p'.rootMultiplicity 3 = g₁.rootMultiplicity 3 := by
  intro g₁ g₂ lhs₃ res p'
  have hid : lhs₃ = C (1 / 196 : ℝ) * (5 * (X ^ 2 - 3) ^ 2 + 44) *
      ((X + 4) * (X + 3) ^ 2 * (X - 3) ^ 4 * (X - 4)) := by
    apply mul_left_cancel₀ (C_ne_zero.mpr (by norm_num : (196 : ℝ) ≠ 0))
    have h1 : C (196 : ℝ) * C (5 / 196 : ℝ) = 5 := by rw [← C_mul]; norm_num [C_ofNat]
    rw [show C (196 : ℝ) * (C (1 / 196 : ℝ) * (5 * (X ^ 2 - 3) ^ 2 + 44) *
        ((X + 4) * (X + 3) ^ 2 * (X - 3) ^ 4 * (X - 4))) =
      (C (196 : ℝ) * C (1 / 196 : ℝ)) * (5 * (X ^ 2 - 3) ^ 2 + 44) *
        ((X + 4) * (X + 3) ^ 2 * (X - 3) ^ 4 * (X - 4)) by ring]
    rw [← C_mul, show (196 : ℝ) * (1 / 196) = 1 by norm_num, C_1, one_mul]
    rw [show C (196 : ℝ) * lhs₃ = C (196 : ℝ) * g₁ +
      (C (196 : ℝ) * C (5 / 196 : ℝ)) * ((X + 3) ^ 2 * (X - 3) ^ 3) ^ 2 * g₂ by
      dsimp [lhs₃]; ring]
    rw [h1, C_ofNat]; dsimp [g₁, g₂]; ring
  have hloc_lhs : uniBasicClosedSet ({lhs₃} : Set ℝ[X]) =
      Set.Iic (-4 : ℝ) ∪ {-3, 3} ∪ Set.Ici 4 := by
    ext x; simp only [mem_uniBasicClosedSet_iff, Set.mem_singleton_iff, forall_eq, hid,
      Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_insert_iff, eval_mul, eval_add, eval_sub,
      eval_pow, eval_C, eval_X, eval_ofNat]
    have hpre : 0 < ((1 : ℝ) / 196) * (5 * (x ^ 2 - 3) ^ 2 + 44) := by positivity
    have hsq : 0 ≤ (x + 3) ^ 2 * (x - 3) ^ 4 := by positivity
    rw [show ((1 : ℝ) / 196) * (5 * (x ^ 2 - 3) ^ 2 + 44) *
        ((x + 4) * (x + 3) ^ 2 * (x - 3) ^ 4 * (x - 4)) =
      (((1 : ℝ) / 196) * (5 * (x ^ 2 - 3) ^ 2 + 44)) * ((x + 3) ^ 2 * (x - 3) ^ 4) *
        ((x + 4) * (x - 4)) by ring]
    constructor
    · intro hp
      by_cases h3 : x = -3; · exact Or.inl (Or.inr (Or.inl h3))
      by_cases h3' : x = 3; · exact Or.inl (Or.inr (Or.inr h3'))
      rcases le_or_gt x (-4) with h4 | h4; · exact Or.inl (Or.inl h4)
      rcases le_or_gt 4 x with h4' | h4'; · exact Or.inr h4'
      have ha : x + 3 ≠ 0 := fun h0 ↦ h3 (by linarith)
      have hb : x - 3 ≠ 0 := sub_ne_zero.mpr h3'
      have hsq_pos : 0 < (x + 3) ^ 2 * (x - 3) ^ 4 := by positivity
      have hfac := nonneg_of_mul_nonneg_right hp (mul_pos hpre hsq_pos)
      nlinarith
    · rintro ((h | rfl | rfl) | h)
      · exact mul_nonneg (mul_nonneg hpre.le hsq) (by nlinarith)
      · simp
      · simp
      · exact mul_nonneg (mul_nonneg hpre.le hsq) (by nlinarith)
  have hloc_G : uniBasicClosedSet ({g₁, g₂} : Set ℝ[X]) = {-3, 3} := by
    ext x; simp only [mem_uniBasicClosedSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq, g₁, g₂, eval_mul, eval_add, eval_sub, eval_neg, eval_pow,
      eval_X, eval_one, eval_ofNat]
    refine ⟨?_, fun h ↦ by rcases h with rfl | rfl <;> norm_num⟩
    rintro ⟨h1, h2⟩
    by_cases h3 : x = -3; · exact Or.inl h3
    by_cases h3' : x = 3; · exact Or.inr h3'
    have ha : x + 3 ≠ 0 := fun h0 ↦ h3 (by linarith)
    have hb : x - 3 ≠ 0 := sub_ne_zero.mpr h3'
    have hsq_pos : 0 < (x + 3) ^ 2 * (x - 3) ^ 4 := by positivity
    rw [show -(x + 3) ^ 2 * (x + 1) * (x - 1) * (x - 3) ^ 4 =
      ((x + 3) ^ 2 * (x - 3) ^ 4) * (-(x + 1) * (x - 1)) by ring] at h1
    have h11 := nonneg_of_mul_nonneg_right h1 hsq_pos
    linarith
  have hnot : (X + 3) * (X - 3) ∉ AddSubmonoid.quadraticModuleClosure ({g₁, g₂} : Set ℝ[X]) := by
    let M : AddSubmonoid ℝ[X] :=
      { carrier := {f : ℝ[X] | 0 ≤ f.eval (-3) ∧ (f.eval (-3) = 0 → (X + 3) ^ 2 ∣ f)}
        zero_mem' := ⟨by simp, fun _ ↦ dvd_zero _⟩
        add_mem' := by
          intro a b ⟨ha0, ha⟩ ⟨hb0, hb⟩
          exact ⟨by simpa using add_nonneg ha0 hb0, fun hab ↦ by
            rw [eval_add] at hab; exact dvd_add (ha (by linarith)) (hb (by linarith))⟩ }
    have hM : M.IsQuadraticModule := by
      rw [AddSubmonoid.isQuadraticModule_iff]
      refine ⟨⟨by norm_num, fun h ↦ by simp at h⟩, fun a f ⟨hf0, hf⟩ ↦
        ⟨by simpa [eval_mul, eval_pow] using mul_nonneg (sq_nonneg _) hf0, fun h0 ↦ ?_⟩⟩
      rw [eval_mul, eval_pow, mul_eq_zero] at h0
      rcases h0 with ha0 | hf'
      · have hd : X + 3 ∣ a := by
          rw [show (X + 3 : ℝ[X]) = X - C (-3) by rw [C_neg, C_ofNat]; ring, dvd_iff_isRoot]
          exact sq_eq_zero_iff.mp (by simpa [sq] using ha0)
        exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd 2) f
      · exact dvd_mul_of_dvd_right (hf hf') (a ^ 2)
    have hG_sub : ({g₁, g₂} : Set ℝ[X]) ⊆ (M : Set ℝ[X]) := by
      rintro f (rfl | rfl)
      · exact ⟨by dsimp [g₁]; norm_num,
          fun _ ↦ ⟨-(X + 1) * (X - 1) * (X - 3) ^ 4, by dsimp [g₁]; ring⟩⟩
      · exact ⟨by dsimp [g₂]; norm_num, fun h0 ↦ by dsimp [g₂] at h0; norm_num at h0⟩
    intro hmem
    have hdvd : (X + 3 : ℝ[X]) ^ 2 ∣ (X + 3) * (X - 3) :=
      ((AddSubmonoid.quadraticModuleClosure_le_iff hM).mpr hG_sub hmem).2 (by simp)
    have hne : (X + 3 : ℝ[X]) ≠ 0 := fun h0 ↦ by
      have := congrArg (Polynomial.eval 0) h0; norm_num at this
    have h0 := eval_eq_zero_of_dvd_of_eval_eq_zero
      ((mul_dvd_mul_iff_left hne).mp (by simpa [sq] using hdvd))
      (by norm_num : (X + 3 : ℝ[X]).eval (-3) = 0)
    norm_num at h0
  let G : Finset ℝ[X] := {g₁, g₂}
  have hG_coe : (G : Set ℝ[X]) = {g₁, g₂} := by simp [G]
  have hbd : ∃ B : ℝ, ∀ x ∈ uniBasicClosedSet (G : Set ℝ[X]), |x| ≤ B := by
    refine ⟨3, fun x hx ↦ ?_⟩; rw [hG_coe, hloc_G] at hx; rcases hx with rfl | rfl <;> norm_num
  have hG_empty : uniBasicClosedSet (G : Set ℝ[X]) ∩ Set.Ioo (-3 : ℝ) 3 = ∅ := by
    rw [hG_coe, hloc_G]; ext x
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Ioo,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro (rfl | rfl) <;> norm_num
  have hf0 : g₁ ≠ 0 := fun h0 ↦ by
    have := congrArg (Polynomial.eval (0 : ℝ)) h0; dsimp [g₁] at this; norm_num at this
  have hInt : uniBasicClosedSet ({g₁} : Set ℝ[X]) ∩ Set.Ioo (-3 : ℝ) 3 = ∅ ∨
      ∃ (m : ℕ) (c d : Fin (m + 1) → ℝ),
        IsOrderedIntervalFamily c d ∧ (-3 : ℝ) < c 0 ∧ d (Fin.last m) < 3 ∧
        uniBasicClosedSet ({g₁} : Set ℝ[X]) ∩ Set.Ioo (-3 : ℝ) 3 = unionIcc c d := by
    refine Or.inr ⟨0, ![-1], ![1], isOrderedIntervalFamily_iff_succ.mpr
      ⟨fun i ↦ by fin_cases i; norm_num, fun _ _ ↦ by omega⟩, by norm_num, by norm_num, ?_⟩
    ext x; simp only [Set.mem_inter_iff, mem_uniBasicClosedSet_iff, Set.mem_singleton_iff,
      forall_eq, Set.mem_Ioo, mem_unionIcc_iff, g₁, eval_mul, eval_add, eval_sub, eval_neg,
      eval_pow, eval_X, eval_one, eval_ofNat]
    refine ⟨?_, ?_⟩
    · rintro ⟨h1, hxL, hxR⟩
      have ha : x + 3 ≠ 0 := by linarith
      have hb : x - 3 ≠ 0 := by linarith
      have hsq_pos : 0 < (x + 3) ^ 2 * (x - 3) ^ 4 := by positivity
      rw [show -(x + 3) ^ 2 * (x + 1) * (x - 1) * (x - 3) ^ 4 =
        ((x + 3) ^ 2 * (x - 3) ^ 4) * (-(x + 1) * (x - 1)) by ring] at h1
      have h11 := nonneg_of_mul_nonneg_right h1 hsq_pos
      exact ⟨0, by norm_num; constructor <;> by_contra hlt <;> push Not at hlt <;> nlinarith⟩
    · rintro ⟨i, h1, h2⟩; fin_cases i; change -1 ≤ x at h1; change x ≤ 1 at h2
      refine ⟨?_, by linarith, by linarith⟩
      rw [show -(x + 3) ^ 2 * (x + 1) * (x - 1) * (x - 3) ^ 4 =
        ((x + 3) ^ 2 * (x - 3) ^ 4) * (-(x + 1) * (x - 1)) by ring]
      exact mul_nonneg (by positivity) (by nlinarith)
  obtain ⟨hp'_qm, hp'_neg, _, _, _, hp'_m1, _, _, hp'_m2, _, _, _⟩ :=
    algRemoveStrictPosBet_spec hbd hf0
      (AddSubmonoid.subset_quadraticModuleClosure _ (by simp [G]))
      (by norm_num : (-3 : ℝ) < 3) hG_empty hInt
  rw [hG_coe] at hp'_qm; dsimp only [p', res]
  exact ⟨hid, hloc_lhs, hloc_G, hnot, hp'_qm, hp'_neg, hp'_m1, hp'_m2⟩

/-- **Example `sec:remov-redund-strictl-11` (`main.tex:1574-1588`, corrected `[-1, ∞)`)**:
removing the left redundant interval `[-4, -3]` from `g₁ = (X + 4)(X + 3)(X + 1)` over `ℝ[X]`
with `h = X + 2`, `q = (X + 1)^2`, and `α = 1 + (10 - 7 √7) / 54 > 0`. -/
theorem example_remove_left :
    let g₁ : ℝ[X] := (X + 4) * (X + 3) * (X + 1)
    let h : ℝ[X] := X + 2
    let q : ℝ[X] := (X + 1) ^ 2
    let α : ℝ := 1 + (10 - 7 * Real.sqrt 7) / 54
    uniBasicClosedSet ({g₁} : Set ℝ[X]) = Set.Icc (-4 : ℝ) (-3) ∪ Set.Ici (-1) ∧
      0 < α ∧
      g₁ + C α * q * h = C (1 / 54 : ℝ) * (X + 1) *
        (C (776 - 14 * Real.sqrt 7) + C (570 - 21 * Real.sqrt 7) * X +
          C (118 - 7 * Real.sqrt 7) * X ^ 2) ∧
      uniBasicClosedSet ({g₁ + C α * q * h} : Set ℝ[X]) = Set.Ici (-1 : ℝ) := by
  intro g₁ h q α
  have hsq7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hlt3 : Real.sqrt 7 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hloc1 : uniBasicClosedSet ({g₁} : Set ℝ[X]) = Set.Icc (-4 : ℝ) (-3) ∪ Set.Ici (-1) := by
    ext x; simp only [mem_uniBasicClosedSet_iff, Set.mem_singleton_iff, forall_eq, g₁, eval_mul,
      eval_add, eval_X, eval_ofNat, eval_one]
    rw [show (x + 4) * (x + 3) * (x + 1) = (x - -4) * (x - -3) * (x - -1) by ring]
    exact cubic_pos_roots_nonneg_iff (by norm_num) (by norm_num) x
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hid : g₁ + C α * q * h = C (1 / 54 : ℝ) * (X + 1) *
      (C (776 - 14 * Real.sqrt 7) + C (570 - 21 * Real.sqrt 7) * X +
        C (118 - 7 * Real.sqrt 7) * X ^ 2) := by
    apply mul_left_cancel₀ (C_ne_zero.mpr (by norm_num : (54 : ℝ) ≠ 0))
    have h54_α : C (54 : ℝ) * C α = C (64 - 7 * Real.sqrt 7) := by
      rw [← C_mul]; congr 1; dsimp [α]; ring
    rw [← mul_assoc, ← mul_assoc (C (54 : ℝ)), ← C_mul,
      show (54 : ℝ) * (1 / 54) = 1 by norm_num, C_1, one_mul]
    rw [mul_add, show C (54 : ℝ) * (C α * q * h) = (C 54 * C α) * q * h by ring, h54_α, C_ofNat]
    dsimp [g₁, q, h]; simp only [C_sub, C_mul, C_ofNat]; ring
  have hloc2 : uniBasicClosedSet ({g₁ + C α * q * h} : Set ℝ[X]) = Set.Ici (-1 : ℝ) := by
    ext x; simp only [mem_uniBasicClosedSet_iff, Set.mem_singleton_iff, forall_eq, hid,
      Set.mem_Ici, eval_mul, eval_add, eval_pow, eval_C, eval_X, eval_one]
    let A : ℝ := 118 - 7 * Real.sqrt 7
    let B : ℝ := 570 - 21 * Real.sqrt 7
    let C0 : ℝ := 776 - 14 * Real.sqrt 7
    have hA_pos : 0 < A := by dsimp [A]; linarith
    have hdisc : 0 < 4 * A * C0 - B ^ 2 := by
      have : 4 * A * C0 - B ^ 2 = 41029 - 4396 * Real.sqrt 7 := by
        dsimp [A, B, C0]; linear_combination -49 * hsq7
      linarith
    have h4A : 0 < 4 * A * (C0 + B * x + A * x ^ 2) := by
      rw [show 4 * A * (C0 + B * x + A * x ^ 2) = (2 * A * x + B) ^ 2 + (4 * A * C0 - B ^ 2)
        by ring]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) hdisc
    have hQ_pos : 0 < C0 + B * x + A * x ^ 2 := pos_of_mul_pos_right h4A (by positivity)
    have hpre : 0 < ((1 : ℝ) / 54) * (C0 + B * x + A * x ^ 2) := by positivity
    rw [show ((1 : ℝ) / 54) * (x + 1) * (C0 + B * x + A * x ^ 2) =
      (x + 1) * (((1 : ℝ) / 54) * (C0 + B * x + A * x ^ 2)) by ring]
    exact ⟨fun hp ↦ by linarith [nonneg_of_mul_nonneg_left hp hpre],
      fun hx1 ↦ mul_nonneg (by linarith) hpre.le⟩
  exact ⟨hloc1, hα_pos, hid, hloc2⟩

end RedundantIntervalExamples

/-! ### Section 4.5: Certificates of `-1` on Empty Basic Closed Sets (`sec:certificates--1`) -/

section NegOneExamples

/-- **Example `sec:certificates--1` (`main.tex:1736-1770`)**:
for `g₁ = (X + 2)(X + 1)(X - 3)` and `g₂ = -(X + 3)(X - 1)(X - 2)`,
`uniBasicClosedSet {g₁, g₂} = ∅`, and the exact sum-of-squares multipliers `s₀, s₁, s₂`
(`main.tex:1757-1767`) certify `-1 = s₀ + s₁ * g₁ + s₂ * g₂ ∈ QM({g₁, g₂})`. -/
theorem example_neg_one_1 :
    let g₁ : ℚ[X] := (X + 2) * (X + 1) * (X - 3)
    let g₂ : ℚ[X] := -(X + 3) * (X - 1) * (X - 2)
    let s₀ : ℚ[X] :=
      C ((29117 : ℚ) / 4) *
        (-C ((465 : ℚ) / 29117) * X ^ 6 - C ((36296 : ℚ) / 262053) * X ^ 5 +
          C ((50429 : ℚ) / 174702) * X ^ 4 + X ^ 3 + C ((33127 : ℚ) / 58234) * X ^ 2 +
          C ((12841 : ℚ) / 524106) * X - C ((607 : ℚ) / 29117)) ^ 2 +
      C ((16745322875 : ℚ) / 4192848) *
        (C ((363342842 : ℚ) / 16745322875) * X ^ 6 -
          C ((1495292264 : ℚ) / 16745322875) * X ^ 5 -
          C ((10778946873 : ℚ) / 16745322875) * X ^ 4 + X ^ 2 +
          C ((9257474543 : ℚ) / 16745322875) * X + C ((5807084472 : ℚ) / 83726614375)) ^ 2 +
      C ((73883223703533 : ℚ) / 66981291500) *
        (-C ((11446181087671 : ℚ) / 221649671110599) * X ^ 6 +
          C ((1229211466062151 : ℚ) / 3989694079990782) * X ^ 5 + X ^ 4 +
          C ((1067029427027813 : ℚ) / 3989694079990782) * X +
          C ((404381048939809 : ℚ) / 6649490133317970)) ^ 2 +
      C ((1117740136583888157521 : ℚ) / 4308869606390044560) *
        (C ((65437371804073029534 : ℚ) / 1117740136583888157521) * X ^ 6 + X ^ 5 -
          C ((369072239463856436735 : ℚ) / 1117740136583888157521) * X -
          C ((123666976097610416331 : ℚ) / 1117740136583888157521)) ^ 2 +
      C ((1419243873302438492546149 : ℚ) / 11177401365838881575210) *
        (-C ((33027302787456026609361 : ℚ) / 2838487746604876985092298) * X ^ 6 + X +
          C ((1177306232301428228679629 : ℚ) / 2838487746604876985092298)) ^ 2 +
      C ((4299616456470144258174085631 : ℚ) / 510927794388877857316613640) *
        (X ^ 6 +
          C ((1464526336700556542015270577 : ℚ) / 21498082282350721290870428155)) ^ 2 +
      C ((28772713500013993157761011337207 : ℚ) / 19348274054115649161783385339500)
    let s₁ : ℚ[X] := (X * (6 + 17 * X + 20 * X ^ 2 + X ^ 3 + 4 * X ^ 4)) ^ 2
    let s₂ : ℚ[X] :=
      C (1 / 4 : ℚ) * ((1 + 2 * X) * (6 + 17 * X + 20 * X ^ 2 + X ^ 3 + 4 * X ^ 4)) ^ 2
    uniBasicClosedSet ({g₁, g₂} : Set ℚ[X]) = ∅ ∧
      IsSumSq s₀ ∧ IsSumSq s₁ ∧ IsSumSq s₂ ∧ -1 = s₀ + s₁ * g₁ + s₂ * g₂ ∧
      -1 ∈ AddSubmonoid.quadraticModuleClosure ({g₁, g₂} : Set ℚ[X]) := by
  intro g₁ g₂ s₀ s₁ s₂
  have hempty : uniBasicClosedSet ({g₁, g₂} : Set ℚ[X]) = ∅ := by
    ext x; simp only [mem_uniBasicClosedSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq, Set.mem_empty_iff_false, iff_false, not_and,
      g₁, g₂, eval_mul, eval_add, eval_sub, eval_neg, eval_X, eval_one, eval_ofNat]
    rw [show (x + 2) * (x + 1) * (x - 3) = (x - -2) * (x - -1) * (x - 3) by ring,
      show -(x + 3) * (x - 1) * (x - 2) = -(x - -3) * (x - 1) * (x - 2) by ring,
      cubic_pos_roots_nonneg_iff (by norm_num) (by norm_num),
      cubic_neg_roots_nonneg_iff (by norm_num) (by norm_num)]
    simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici, Set.mem_Iic]
    rintro (⟨h1, h2⟩ | h1) (h3 | ⟨h3, h4⟩) <;> linarith
  have hq := fun {q : ℚ} (hq : 0 ≤ q) (p : ℚ[X]) ↦ isSumSq_C_rat_mul_sq hq p
  have hs₀_ss : IsSumSq s₀ := ((((((hq (by norm_num) _).add (hq (by norm_num) _)).add
    (hq (by norm_num) _)).add (hq (by norm_num) _)).add (hq (by norm_num) _)).add
    (hq (by norm_num) _)).add (isSumSq_C_rat (by norm_num))
  have hs₁_ss : IsSumSq s₁ := (IsSquare.sq _).isSumSq
  have hs₂_ss : IsSumSq s₂ := isSumSq_C_rat_mul_sq (by norm_num) _
  have hid : -1 = s₀ + s₁ * g₁ + s₂ * g₂ := by
    symm; refine eq_of_natDegree_le_of_forall_eval_eq (d := 13)
        (by dsimp only [g₁, g₂, s₀, s₁, s₂]; compute_degree!) (by compute_degree!) fun i _ ↦ ?_
    simp only [g₁, g₂, s₀, s₁, s₂, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X,
      eval_neg, eval_one, eval_ofNat]
    interval_cases i <;> norm_num
  have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure ({g₁, g₂} : Set ℚ[X])
  exact ⟨hempty, hs₀_ss, hs₁_ss, hs₂_ss, hid, by
    rw [hid]
    exact (AddSubmonoid.quadraticModuleClosure _).add_mem
      ((AddSubmonoid.quadraticModuleClosure _).add_mem (hqm.mem_of_isSumSq hs₀_ss)
        (hqm.isSumSq_mul_mem hs₁_ss (AddSubmonoid.subset_quadraticModuleClosure _ (by simp))))
      (hqm.isSumSq_mul_mem hs₂_ss (AddSubmonoid.subset_quadraticModuleClosure _ (by simp)))⟩

/-- **Example (`main.tex:1772-1795`)**:
for `g₁ = -(X + 1)^3` and `g₂ = (X - 1)^3`, `uniBasicClosedSet {g₁, g₂} = ∅`, and the exact
sum-of-squares multipliers `s₀, s₁, s₂` (`main.tex:1788-1792`) certify
`-1 = s₀ + s₁ * g₁ + s₂ * g₂ ∈ QM({g₁, g₂})`. -/
theorem example_neg_one_2 :
    let g₁ : ℚ[X] := -(X + 1) ^ 3
    let g₂ : ℚ[X] := (X - 1) ^ 3
    let s₀ : ℚ[X] :=
      C ((17126597 : ℚ) / 18) *
        (-C ((23414157 : ℚ) / 342531940) * X ^ 6 - C ((24360705 : ℚ) / 68506388) * X ^ 5 +
          X ^ 4 - C ((32228775 : ℚ) / 68506388) * X ^ 3 -
          C ((36214623 : ℚ) / 890583044) * X ^ 2 +
          C ((1551483 : ℚ) / 34253194) * X - C ((77125 : ℚ) / 17126597)) ^ 2 +
      C ((2845853977962779 : ℚ) / 7124664352) *
        (C ((58824716915055 : ℚ) / 406550568280397) * X ^ 6 -
          C ((18820203452463907 : ℚ) / 25612685801665011) * X ^ 5 + X ^ 3 -
          C ((217008317257091 : ℚ) / 406550568280397) * X ^ 2 +
          C ((1802315523100690 : ℚ) / 25612685801665011) * X +
          C ((1428537132620 : ℚ) / 2845853977962779)) ^ 2 +
      C ((566586418524550614601987 : ℚ) / 4610283444299701980) *
        (-C ((441293949876084058754595 : ℚ) / 1133172837049101229203974) * X ^ 6 + X ^ 5 -
          C ((4143062391045482797784955 : ℚ) / 14731246881638315979651662) * X ^ 2 +
          C ((1798937864575798316360035 : ℚ) / 14731246881638315979651662) * X -
          C ((14420321768221338393045 : ℚ) / 1133172837049101229203974)) ^ 2 +
      C ((4476823748424340803006975645797 : ℚ) / 226634567409820245840794800) *
        (X ^ 6 -
          C ((185898767017264353856715669836315 : ℚ) / 523788378565647873951816150558249) *
            X ^ 2 +
          C ((11440562998404149526041495015385 : ℚ) / 58198708729516430439090683395361) * X -
          C ((1412446312023354092724091653625 : ℚ) / 58198708729516430439090683395361)) ^ 2 +
      C ((460470784858936482413688371689482081326 : ℚ) / 61283240292180801252362489615315133) *
        (X ^ 2 -
          C ((1795120297195923561216625168705161451155 : ℚ) /
            3683766278871491859309506973515856650608) * X +
          C ((615713974097244985604477960693254249353 : ℚ) /
            9209415697178729648273767433789641626520)) ^ 2 +
      C ((3253754066836303201506521383308561565538761447 : ℚ) /
          24902260045171284968932267140967190958110080) *
        (X -
          C ((996418825596998558913597005026911581215564210 : ℚ) /
            3253754066836303201506521383308561565538761447)) ^ 2 +
      C ((1102747962685314258229584020324746023825986273561231 : ℚ) /
          494895993565801716949141902401232214118445616088700)
    let s₁ : ℚ[X] := 100 * (X * ((-1 + X) ^ 5 - X ^ 2 * (1 + X) ^ 3)) ^ 2
    let s₂ : ℚ[X] := 100 * ((-1 + X) * ((-1 + X) ^ 5 - X ^ 2 * (1 + X) ^ 3)) ^ 2
    uniBasicClosedSet ({g₁, g₂} : Set ℚ[X]) = ∅ ∧
      IsSumSq s₀ ∧ IsSumSq s₁ ∧ IsSumSq s₂ ∧ -1 = s₀ + s₁ * g₁ + s₂ * g₂ ∧
      -1 ∈ AddSubmonoid.quadraticModuleClosure ({g₁, g₂} : Set ℚ[X]) := by
  intro g₁ g₂ s₀ s₁ s₂
  have hempty : uniBasicClosedSet ({g₁, g₂} : Set ℚ[X]) = ∅ := by
    ext x; simp only [mem_uniBasicClosedSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq, Set.mem_empty_iff_false, iff_false, not_and,
      g₁, g₂, eval_neg, eval_pow, eval_add, eval_sub, eval_X, eval_one]
    intro h1 h2
    have hx1 : x ≤ -1 := by
      by_contra hlt; push Not at hlt; linarith [pow_pos (by linarith : 0 < x + 1) 3]
    have hx2 : 1 ≤ x := by
      by_contra hlt; push Not at hlt
      rw [show (x - 1) ^ 3 = (x - 1) ^ 2 * (x - 1) by ring] at h2
      linarith [mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (by linarith : x - 1 ≠ 0))
        (by linarith : x - 1 < 0)]
    linarith
  have hq := fun {q : ℚ} (hq : 0 ≤ q) (p : ℚ[X]) ↦ isSumSq_C_rat_mul_sq hq p
  have hs₀_ss : IsSumSq s₀ := ((((((hq (by norm_num) _).add (hq (by norm_num) _)).add
    (hq (by norm_num) _)).add (hq (by norm_num) _)).add (hq (by norm_num) _)).add
    (hq (by norm_num) _)).add (isSumSq_C_rat (by norm_num))
  have h100 : IsSumSq (100 : ℚ[X]) := by
    simpa using (IsSumSq.natCast 100).map (Nat.castRingHom ℚ[X])
  have hs₁_ss : IsSumSq s₁ := h100.mul (IsSquare.sq _).isSumSq
  have hs₂_ss : IsSumSq s₂ := h100.mul (IsSquare.sq _).isSumSq
  have hid : -1 = s₀ + s₁ * g₁ + s₂ * g₂ := by
    symm; refine eq_of_natDegree_le_of_forall_eval_eq (d := 15)
        (by dsimp only [g₁, g₂, s₀, s₁, s₂]; compute_degree!) (by compute_degree!) fun i _ ↦ ?_
    simp only [g₁, g₂, s₀, s₁, s₂, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X,
      eval_neg, eval_one, eval_ofNat]
    interval_cases i <;> norm_num
  have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure ({g₁, g₂} : Set ℚ[X])
  exact ⟨hempty, hs₀_ss, hs₁_ss, hs₂_ss, hid, by
    rw [hid]
    exact (AddSubmonoid.quadraticModuleClosure _).add_mem
      ((AddSubmonoid.quadraticModuleClosure _).add_mem (hqm.mem_of_isSumSq hs₀_ss)
        (hqm.isSumSq_mul_mem hs₁_ss (AddSubmonoid.subset_quadraticModuleClosure _ (by simp))))
      (hqm.isSumSq_mul_mem hs₂_ss (AddSubmonoid.subset_quadraticModuleClosure _ (by simp)))⟩

end NegOneExamples

end Papers.arxiv_2605_18980
