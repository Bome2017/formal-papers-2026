module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Risto Korhonen, Chengliang Tan, "n-th Tropical Nevanlinna Theory", arXiv:2602.03500,
https://arxiv.org/abs/2602.03500. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2602_03500.Defs

import Mathlib.Topology.Algebra.Polynomial

/-!
# Signed-Quadratic Example, Telescoping Identities, and Midpoint Inequality

Formalization of the Section 2 signed-quadratic non-convexity example, piecewise-polynomial
telescoping Taylor formulas (, –), and the midpoint
inequality for $n$-th tropical entire functions with its converse counterexample
from *n-th Tropical Nevanlinna Theory* (`arXiv:2602.03500`). Re-exported by
`Papers.arxiv_2602_03500.Entire` and `Papers.arxiv_2602_03500.Basic`.

## Main declarations

* `Papers.arxiv_2602_03500.example1Fun`,
  `Papers.arxiv_2602_03500.example1Fun_nowhereVanishing`,
  `Papers.arxiv_2602_03500.example1Shift_jump`, `Papers.arxiv_2602_03500.example1Add_jump`:
  the signed quadratic `sgn(x^+) x^2` illustrating non-closure of tropical entireness under
  shift and tropical addition for `n ≥ 2`.
* `Papers.arxiv_2602_03500.polyDerivJump_telescoping`,
  `Papers.arxiv_2602_03500.right_telescoping`, `Papers.arxiv_2602_03500.left_telescoping`,
  `Papers.arxiv_2602_03500.jensen_sum_identity`: piecewise-polynomial telescoping Taylor
  identities.
* `Papers.arxiv_2602_03500.tropJensen_ineq_of_entire`,
  `Papers.arxiv_2602_03500.tropJensen_eq_of_nowhereVanishingEntire`,
  `Papers.arxiv_2602_03500.example2ConverseFun`,
  `Papers.arxiv_2602_03500.example2ConverseFun_meromorphic`,
  `Papers.arxiv_2602_03500.example2ConverseFun_not_entire`,
  `Papers.arxiv_2602_03500.example2ConverseFun_midpoint`: midpoint inequality for tropical entire
  functions and converse counterexample.

## Source correspondence

* Section 2 signed-quadratic example, Proposition , and Lemma
  (–) of `tropical_tan.tex` (`arXiv:2602.03500`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Polynomial

namespace Papers.arxiv_2602_03500

/-! ### 1. Signed-Quadratic Entire Example (Section 2) -/

/-- Signed quadratic function `f(x) = sgn(x^+) x^2`. -/
def example1Fun (x : ℝ) : ℝ := (if 0 ≤ x then (1 : ℝ) else -1) * x ^ 2

theorem example1Fun_def (x : ℝ) : example1Fun x = sgnRight x * x ^ 2 := by
  rw [example1Fun, sgnRight_def]

theorem example1Fun_eq_sq_of_nonneg {x : ℝ} (hx : 0 ≤ x) : example1Fun x = x ^ 2 := by
  rw [example1Fun_def, sgnRight_nonneg hx, one_mul]

theorem example1Fun_eq_neg_sq_of_nonpos {x : ℝ} (hx : x ≤ 0) : example1Fun x = -x ^ 2 := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · simp [example1Fun]
  · rw [example1Fun_def, sgnRight_neg hlt]; ring

private lemma isPiecewisePolyOn_of_eqOn {n : ℕ} {f : ℝ → ℝ} {P : ℝ[X]} (hP : P.natDegree ≤ n)
    {a b : ℝ} (hEq : Set.EqOn f P.eval (Set.Icc a b)) : IsPiecewisePolyOn n f a b :=
  ⟨P.continuous.continuousOn.congr fun _ ht ↦ hEq ht, fun _ ↦
    ⟨1, fun i ↦ if i = 0 then a else b, fun _ ↦ P, rfl, rfl,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
      fun i ↦ ⟨hP, fun t ht ↦ by fin_cases i; exact hEq ht⟩⟩⟩

theorem example1Fun_meromorphic : IsTropicalMeromorphic 2 example1Fun := by
  have hc1 : ContinuousOn example1Fun (Set.Iic 0) :=
    ((continuous_pow 2).neg.continuousOn).congr fun _ hx ↦ example1Fun_eq_neg_sq_of_nonpos hx
  have hc2 : ContinuousOn example1Fun (Set.Ici 0) :=
    ((continuous_pow 2).continuousOn).congr fun _ hx ↦ example1Fun_eq_sq_of_nonneg hx
  have hcont : Continuous example1Fun := continuousOn_univ.mp <| by
    rw [← Set.Iic_union_Ici (a := (0 : ℝ))]
    exact ContinuousOn.union_of_isClosed hc1 hc2 isClosed_Iic isClosed_Ici
  refine ⟨hcont, fun a b _ ↦ ?_⟩
  rcases le_or_gt b 0 with hb0 | h0b
  · exact isPiecewisePolyOn_of_eqOn (P := -Polynomial.X ^ 2) (by simp)
      fun _ ht ↦ by simpa using example1Fun_eq_neg_sq_of_nonpos (le_trans ht.2 hb0)
  · rcases le_or_gt 0 a with ha0 | ha0
    · exact isPiecewisePolyOn_of_eqOn (P := Polynomial.X ^ 2) (by simp)
        fun _ ht ↦ by simpa using example1Fun_eq_sq_of_nonneg (le_trans ha0 ht.1)
    · exact (isPiecewisePolyOn_of_eqOn (P := -Polynomial.X ^ 2) (by simp) fun _ ht ↦ by
          simpa using example1Fun_eq_neg_sq_of_nonpos ht.2).join ha0.le h0b.le
        (isPiecewisePolyOn_of_eqOn (P := Polynomial.X ^ 2) (by simp) fun _ ht ↦ by
          simpa using example1Fun_eq_sq_of_nonneg ht.1)

private lemma example1Fun_rightPoly (x : ℝ) :
    rightPoly example1Fun x = if 0 ≤ x then Polynomial.X ^ 2 else -Polynomial.X ^ 2 := by
  split_ifs with hx
  · exact rightPoly_eq_of_eqOn zero_lt_one fun _ ht ↦ by
      simpa using example1Fun_eq_sq_of_nonneg (le_trans hx ht.1)
  · exact rightPoly_eq_of_eqOn (neg_pos.mpr (not_le.mp hx)) fun _ ht ↦ by
      simpa using example1Fun_eq_neg_sq_of_nonpos (by linarith [ht.2])

private lemma example1Fun_leftPoly (x : ℝ) :
    leftPoly example1Fun x = if x ≤ 0 then -Polynomial.X ^ 2 else Polynomial.X ^ 2 := by
  split_ifs with hx
  · exact leftPoly_eq_of_eqOn zero_lt_one fun _ ht ↦ by
      simpa using example1Fun_eq_neg_sq_of_nonpos (le_trans ht.2 hx)
  · exact leftPoly_eq_of_eqOn (not_le.mp hx) fun _ ht ↦ by
      simpa using example1Fun_eq_sq_of_nonneg (by linarith [ht.1])

/-- `example1Fun` is `2`-nd tropical nowhere-vanishing entire. -/
theorem example1Fun_nowhereVanishing : IsTropicalNowhereVanishingEntire 2 example1Fun := by
  have hjump : ∀ x : ℝ, ∀ j ∈ Set.Icc 1 2, tropJump example1Fun j x = 0 := by
    intro x j hj
    have hj_mem : j = 1 ∨ j = 2 := by have := hj.1; have := hj.2; omega
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hr : rightPoly example1Fun x = -Polynomial.X ^ 2 := by
        rw [example1Fun_rightPoly, ite_eq_right (not_le.mpr hx)]
      have hl : leftPoly example1Fun x = -Polynomial.X ^ 2 := by
        rw [example1Fun_leftPoly, ite_eq_left hx.le]
      simp [tropJump_def, hr, hl, sgnRight_neg hx, sgnLeft_neg hx]
    · have hr : rightPoly example1Fun 0 = Polynomial.X ^ 2 := by
        rw [example1Fun_rightPoly, ite_eq_left le_rfl]
      have hl : leftPoly example1Fun 0 = -Polynomial.X ^ 2 := by
        rw [example1Fun_leftPoly, ite_eq_left le_rfl]
      rcases hj_mem with rfl | rfl
      · simp [tropJump_def, hr, hl]
      · simp [tropJump_def, hr, hl]; norm_num
    · have hr : rightPoly example1Fun x = Polynomial.X ^ 2 := by
        rw [example1Fun_rightPoly, ite_eq_left hx.le]
      have hl : leftPoly example1Fun x = Polynomial.X ^ 2 := by
        rw [example1Fun_leftPoly, ite_eq_right (not_le.mpr hx)]
      simp [tropJump_def, hr, hl, sgnRight_pos hx, sgnLeft_pos hx]
  exact ⟨⟨example1Fun_meromorphic, fun x j hj ↦ (hjump x j hj).ge⟩, hjump⟩

/-- Shifting `example1Fun` by `1` produces a `2`-nd order pole of multiplicity `2` at `-1`. -/
theorem example1Shift_jump : tropJump (tropShift example1Fun 1) 2 (-1) = -2 := by
  have hr : rightPoly (tropShift example1Fun 1) (-1) = (Polynomial.X + Polynomial.C 1) ^ 2 := by
    rw [rightPoly_tropShift, show (-1 : ℝ) + 1 = 0 by norm_num, example1Fun_rightPoly,
      ite_eq_left le_rfl]; simp
  have hl : leftPoly (tropShift example1Fun 1) (-1) = -((Polynomial.X + Polynomial.C 1) ^ 2) := by
    rw [leftPoly_tropShift, show (-1 : ℝ) + 1 = 0 by norm_num, example1Fun_leftPoly,
      ite_eq_left le_rfl]; simp
  have hpow : (Polynomial.X + Polynomial.C (1 : ℝ)) ^ 2 =
      Polynomial.X ^ 2 + 2 * Polynomial.X + 1 := by
    simp only [Polynomial.C_1]; ring
  rw [tropJump_def, hr, hl, hpow]
  simp [sgnRight_neg (by norm_num : (-1 : ℝ) < 0), sgnLeft_neg (by norm_num : (-1 : ℝ) < 0)]
  norm_num

/-- Tropical addition of `example1Fun` and `id` produces a `2`-nd order pole at `0`. -/
theorem example1Add_jump : tropJump (tropAdd example1Fun id) 2 0 = -1 := by
  have hr : rightPoly (tropAdd example1Fun id) 0 = Polynomial.X := by
    refine rightPoly_eq_of_eqOn zero_lt_one fun t ht ↦ ?_
    simp only [tropAdd_apply, id_eq, Polynomial.eval_X]
    rw [example1Fun_eq_sq_of_nonneg ht.1, max_eq_right (by nlinarith [ht.1, ht.2])]
  have hl : leftPoly (tropAdd example1Fun id) 0 = -Polynomial.X ^ 2 := by
    refine leftPoly_eq_of_eqOn zero_lt_one fun t ht ↦ ?_
    simp only [tropAdd_apply, id_eq, Polynomial.eval_neg, Polynomial.eval_pow, Polynomial.eval_X]
    rw [example1Fun_eq_neg_sq_of_nonpos ht.2, max_eq_left (by nlinarith [ht.1, ht.2])]
  rw [tropJump_def, hr, hl]
  simp [Function.iterate_succ_apply']
  norm_num

/-! ### 2. Telescoping Taylor Identities (Lemma 3.1, Eq. 3p1–3p4) -/

private lemma telescoping_aux {n : ℕ} {f : ℝ → ℝ} :
    ∀ (m : ℕ) (pts : Fin (m + 2) → ℝ) (polys : Fin (m + 1) → ℝ[X]), StrictMono pts →
      (∀ i : Fin (m + 1), (polys i).natDegree ≤ n ∧
        ∀ t ∈ Set.Icc (pts i.castSucc) (pts i.succ), f t = (polys i).eval t) →
      f (pts ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) -
          (polys 0).eval (pts ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) =
        ∑ i : Fin m, ∑ j ∈ Finset.Icc 1 n,
          polyDerivJump f j (pts ⟨i.1 + 1, by omega⟩) *
            (pts ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ - pts ⟨i.1 + 1, by omega⟩) ^ j := by
  intro m
  induction m with
  | zero =>
    intro pts polys hmono hpolys
    have h0 := (hpolys 0).2 (pts ⟨1, Nat.lt_succ_self 1⟩)
      ⟨(hmono (show (0 : Fin 2) < 1 by simp)).le, le_rfl⟩
    rw [h0, sub_self]; simp
  | succ m ih =>
    intro pts polys hmono hpolys
    let b := pts ⟨m + 2, Nat.lt_succ_self (m + 2)⟩
    let x₁ := pts ⟨1, by omega⟩
    have htail : f b - (polys 1).eval b = ∑ i : Fin m, ∑ j ∈ Finset.Icc 1 n,
        polyDerivJump f j (pts ⟨i.1 + 2, by omega⟩) * (b - pts ⟨i.1 + 2, by omega⟩) ^ j :=
      ih (fun i ↦ pts i.succ) (fun i ↦ polys i.succ)
        (fun _ _ hij ↦ hmono (Fin.succ_lt_succ_iff.mpr hij)) (fun i ↦ hpolys i.succ)
    have h12 : (⟨1, by omega⟩ : Fin (m + 3)) < ⟨2, by omega⟩ :=
      Fin.lt_def.mpr (show 1 < 2 by omega)
    have h01 : (0 : Fin (m + 3)) < ⟨1, by omega⟩ :=
      Fin.lt_def.mpr (show ((0 : Fin (m + 3)) : ℕ) < 1 by simp)
    have hr1 : rightPoly f x₁ = polys 1 :=
      rightPoly_eq_of_eqOn (sub_pos.mpr (hmono h12)) fun t ht ↦ (hpolys 1).2 t
        ⟨show pts ⟨1, by omega⟩ ≤ t from ht.1, by change t ≤ pts ⟨2, by omega⟩; linarith [ht.2]⟩
    have hl1 : leftPoly f x₁ = polys 0 :=
      leftPoly_eq_of_eqOn (sub_pos.mpr (hmono h01)) fun t ht ↦ (hpolys 0).2 t
        ⟨by change pts 0 ≤ t; linarith [ht.1], show t ≤ pts ⟨1, by omega⟩ from ht.2⟩
    have hcont1 : (polys 1 - polys 0).eval x₁ = 0 := by
      have h1 := (hpolys 1).2 x₁ ⟨le_rfl, (hmono h12).le⟩
      have h0 := (hpolys 0).2 x₁ ⟨(hmono h01).le, le_rfl⟩
      simp [← h1, ← h0]
    have hsub : (polys 1).eval b - (polys 0).eval b = ∑ j ∈ Finset.Icc 1 n,
        polyDerivJump f j x₁ * (b - x₁) ^ j := by
      have htaylor := poly_eval_sub_eq_sum_Icc
        ((Polynomial.natDegree_sub_le _ _).trans (max_le (hpolys 1).1 (hpolys 0).1)) x₁ b
      rw [hcont1, sub_zero, Polynomial.eval_sub] at htaylor
      rw [htaylor]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [polyDerivJump_def, hr1, hl1, iterate_map_sub Polynomial.derivative]
    change f b - (polys 0).eval b = _
    rw [show f b - (polys 0).eval b = (f b - (polys 1).eval b) + ((polys 1).eval b -
      (polys 0).eval b) by ring, htail, hsub, Fin.sum_univ_succ, add_comm]
    rfl

private lemma polyDerivJump_eq_zero_outside {n : ℕ} {f : ℝ → ℝ} {a b : ℝ} :
    ∀ (k : ℕ) (pts : Fin (k + 1) → ℝ) (polys : Fin k → ℝ[X]),
      pts 0 = a → pts ⟨k, Nat.lt_succ_self k⟩ = b →
      (∀ i : Fin k, (polys i).natDegree ≤ n ∧
        ∀ t ∈ Set.Icc (pts i.castSucc) (pts i.succ), f t = (polys i).eval t) →
      ∀ x ∈ Set.Ioo a b, (∀ i : Fin (k - 1), pts ⟨i.1 + 1, by omega⟩ ≠ x) →
      ∀ j, polyDerivJump f j x = 0 := by
  intro k pts polys h0 hk hpolys x hx hnot j
  have hnot_pts : ∀ i : Fin (k + 1), pts i ≠ x := fun i hi ↦ by
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · linarith [hx.1, h0, (Fin.ext hi0 : i = 0) ▸ hi]
    · by_cases hik : i.1 < k
      · have heq : (⟨(⟨i.1 - 1, by omega⟩ : Fin (k - 1)).1 + 1, by omega⟩ : Fin (k + 1)) = i :=
          Fin.ext (by dsimp; omega)
        exact hnot ⟨i.1 - 1, by omega⟩ (heq ▸ hi)
      · exact absurd ((Fin.ext (by have := i.2; dsimp only at *; omega) :
          i = ⟨k, Nat.lt_succ_self k⟩) ▸ hi) (ne_of_gt (hk ▸ hx.2))
  let S_lt := Finset.univ.filter (fun i : Fin (k + 1) ↦ pts i < x)
  have hSne : S_lt.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0 ▸ hx.1⟩⟩
  let i := S_lt.max' hSne
  have hi_lt : pts i < x := (Finset.mem_filter.mp (Finset.max'_mem _ hSne)).2
  have hik : i.1 < k := by
    by_contra hge
    have hieq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := i.2; dsimp only at *; omega)
    have hib : pts i = b := by rw [hieq, hk]
    linarith [hx.2, hi_lt, hib]
  let idx : Fin k := ⟨i.1, hik⟩
  have hnot_lt : ¬ pts idx.succ < x := fun hlt ↦
    absurd (Finset.le_max' S_lt idx.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
      (not_le.mpr (Nat.lt_succ_self i.1))
  have hi2 : x < pts idx.succ := lt_of_le_of_ne (not_lt.mp hnot_lt) (hnot_pts idx.succ).symm
  have hr := rightPoly_eq_of_eqOn (sub_pos.mpr hi2) fun t ht ↦
    (hpolys idx).2 t ⟨le_trans hi_lt.le ht.1, by linarith [ht.2]⟩
  have hl := leftPoly_eq_of_eqOn (sub_pos.mpr hi_lt) fun t ht ↦ (hpolys idx).2 t
    ⟨by change pts i ≤ t; linarith [ht.1], le_trans ht.2 hi2.le⟩
  exact polyDerivJump_eq_zero_of_eq (hr.trans hl.symm)

/-- General piecewise-polynomial telescoping Taylor formula on `[a, b]` using `polyDerivJump`
(Lemma 3.1, Eq. `3p1`). -/
theorem polyDerivJump_telescoping {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f) {a b : ℝ}
    (hab : a < b) {S : Finset ℝ}
    (hS : ∀ x ∈ Set.Ioo a b, rightPoly f x ≠ leftPoly f x → x ∈ S) :
    f b - (rightPoly f a).eval b = ∑ x ∈ S.filter (fun x ↦ a < x ∧ x < b),
      ∑ j ∈ Finset.Icc 1 n, polyDerivJump f j x * (b - x) ^ j := by
  classical
  obtain ⟨k, pts, polys, h0, hk, hmono, hpolys⟩ := (hf.isPiecewisePolyOn hab.le).2 hab
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by subst hk0; linarith [h0.symm.trans hk]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
  have hr_a : rightPoly f a = polys 0 := rightPoly_eq_of_eqOn
    (sub_pos.mpr (h0 ▸ hmono (show (0 : Fin (m + 2)) < 1 by simp)))
    fun t ht ↦ (hpolys 0).2 t ⟨h0 ▸ ht.1, by change t ≤ pts 1; linarith [ht.2]⟩
  have htel := telescoping_aux m pts polys hmono hpolys
  simp only [hk, ← hr_a] at htel
  rw [htel]
  let g : Fin m → ℝ := fun i ↦ pts ⟨i.1 + 1, by omega⟩
  let T := Finset.univ.image g
  let S' := S.filter (fun x ↦ a < x ∧ x < b)
  let F : ℝ → ℝ := fun x ↦ ∑ j ∈ Finset.Icc 1 n, polyDerivJump f j x * (b - x) ^ j
  have hg_inj : Function.Injective g := fun i₁ i₂ he ↦ by
    have := hmono.injective he; ext; simpa using congr_arg Fin.val this
  have h1 : ∑ i : Fin m, F (g i) = ∑ x ∈ T, F x :=
    (Finset.sum_image fun i₁ _ i₂ _ h ↦ hg_inj h).symm
  have h2 : ∑ x ∈ T, F x = ∑ x ∈ S' ∪ T, F x := by
    refine Finset.sum_subset Finset.subset_union_right fun x hxU hxT ↦ ?_
    have hxS' : x ∈ S' := (Finset.mem_union.mp hxU).elim id (fun h ↦ absurd h hxT)
    have hnot : ∀ i : Fin m, g i ≠ x := fun i he ↦
      hxT (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, he⟩)
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [polyDerivJump_eq_zero_outside (m + 1) pts polys h0 hk hpolys x
        (Finset.mem_filter.mp hxS').2 hnot j, zero_mul]
  have h3 : ∑ x ∈ S', F x = ∑ x ∈ S' ∪ T, F x := by
    refine Finset.sum_subset Finset.subset_union_left fun x hxU hxS' ↦ ?_
    rcases Finset.mem_union.mp hxU with h | hxT
    · exact absurd h hxS'
    · rcases Finset.mem_image.mp hxT with ⟨i, _, rfl⟩
      have hxIoo : g i ∈ Set.Ioo a b :=
        ⟨h0 ▸ hmono (Fin.lt_def.mpr (by dsimp; omega)),
          hk ▸ hmono (Fin.lt_def.mpr (by dsimp; omega))⟩
      have hnotS : g i ∉ S := fun hs ↦ hxS' (Finset.mem_filter.mpr ⟨hs, hxIoo⟩)
      have heq : rightPoly f (g i) = leftPoly f (g i) := by
        by_contra hne; exact hnotS (hS (g i) hxIoo hne)
      exact Finset.sum_eq_zero fun j _ ↦ by rw [polyDerivJump_eq_zero_of_eq heq, zero_mul]
  exact h1.trans (h2.trans h3.symm)

/-- Right-sided telescoping formula on `[a, b]` with `0 ≤ a < b` (Eq. `3p3`). -/
theorem right_telescoping {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) {S : Finset ℝ}
    (hS : ∀ x ∈ Set.Ioo a b, rightPoly f x ≠ leftPoly f x → x ∈ S) :
    f b - (rightPoly f a).eval b = ∑ x ∈ S.filter (fun x ↦ a < x ∧ x < b),
      ∑ j ∈ Finset.Icc 1 n, tropJump f j x * (b - x) ^ j := by
  rw [polyDerivJump_telescoping hf hab hS]
  refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hxpos : 0 < x := lt_of_le_of_lt ha (Finset.mem_filter.mp hx).2.1
  rw [tropJump_eq_polyDerivJump_of_ne_zero f j hxpos.ne', sgnRight_pos hxpos, one_pow, one_mul]

/-- Left-sided telescoping formula on `[a, b]` with `a < b ≤ 0` (Eq. `3p4`). -/
theorem left_telescoping {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f) {a b : ℝ}
    (hab : a < b) (hb : b ≤ 0) {S : Finset ℝ}
    (hS : ∀ x ∈ Set.Ioo a b, rightPoly f x ≠ leftPoly f x → x ∈ S) :
    f a - (leftPoly f b).eval a = ∑ x ∈ S.filter (fun x ↦ a < x ∧ x < b),
      ∑ j ∈ Finset.Icc 1 n, tropJump f j x * (x - a) ^ j := by
  classical
  have hSneg : ∀ y ∈ Set.Ioo (-b) (-a), rightPoly (fun t ↦ f (-t)) y ≠
      leftPoly (fun t ↦ f (-t)) y → y ∈ S.image (-·) := fun y hy hne ↦ by
    have hy' : -y ∈ Set.Ioo a b := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hne' : rightPoly f (-y) ≠ leftPoly f (-y) := fun heq ↦ hne <| by
      rw [rightPoly_comp_neg, leftPoly_comp_neg, heq]
    exact Finset.mem_image.mpr ⟨-y, hS (-y) hy' hne', neg_neg y⟩
  have hrt := right_telescoping hf.comp_neg (neg_nonneg.mpr hb) (neg_lt_neg hab) hSneg
  have heval : (rightPoly (fun t ↦ f (-t)) (-b)).eval (-a) = (leftPoly f b).eval a := by
    rw [rightPoly_comp_neg, neg_neg b, Polynomial.eval_comp, Polynomial.eval_neg,
      Polynomial.eval_X, neg_neg]
  rw [heval, neg_neg] at hrt
  rw [hrt]
  have hflt : (S.image (-·)).filter (fun y ↦ -b < y ∧ y < -a) =
      (S.filter (fun x ↦ a < x ∧ x < b)).image (-·) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, h1, h2⟩; exact ⟨x, ⟨hx, by linarith, by linarith⟩, rfl⟩
    · rintro ⟨x, ⟨hx, h1, h2⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, by linarith, by linarith⟩
  rw [hflt, Finset.sum_image fun x₁ _ x₂ _ h ↦ neg_injective h]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tropJump_neg_arg, show -a - -x = x - a by ring]

/-- Symmetric Jensen jump identity on `(-r, r)` for any `n`-th tropical meromorphic function. -/
theorem jensen_sum_identity {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f) {r : ℝ}
    (hr : 0 < r) {S : Finset ℝ}
    (hS : ∀ x ∈ Set.Ioo (-r) r, (rightPoly f x ≠ leftPoly f x ∨ x = 0) → x ∈ S) :
    f r + f (-r) - 2 * f 0 = ∑ x ∈ S.filter (fun x ↦ -r < x ∧ x < r),
      ∑ j ∈ Finset.Icc 1 n, tropJump f j x * (r - |x|) ^ j := by
  classical
  have hR := right_telescoping hf le_rfl hr fun x hx hne ↦
    hS x ⟨lt_trans (neg_lt_zero.mpr hr) hx.1, hx.2⟩ (Or.inl hne)
  have hL := left_telescoping hf (neg_lt_zero.mpr hr) le_rfl fun x hx hne ↦
    hS x ⟨hx.1, lt_trans hx.2 hr⟩ (Or.inl hne)
  have htR := poly_eval_sub_eq_sum_Icc (rightPoly_natDegree_le hf 0) 0 r
  have htL := poly_eval_sub_eq_sum_Icc (leftPoly_natDegree_le hf 0) 0 (-r)
  rw [rightPoly_eval hf 0, sub_zero] at htR
  rw [leftPoly_eval hf 0, sub_zero] at htL
  have h0 : (rightPoly f 0).eval r - f 0 + ((leftPoly f 0).eval (-r) - f 0) =
      ∑ j ∈ Finset.Icc 1 n, tropJump f j 0 * (r - |(0 : ℝ)|) ^ j := by
    rw [htR, htL, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [tropJump_def, sgnRight_zero, sgnLeft_zero, one_pow, one_mul, abs_zero, sub_zero,
      neg_eq_neg_one_mul r, mul_pow, pow_succ' (-1 : ℝ) j]
    ring
  have hcomb : f r + f (-r) - 2 * f 0 =
      (∑ x ∈ S.filter (fun x ↦ 0 < x ∧ x < r),
        ∑ j ∈ Finset.Icc 1 n, tropJump f j x * (r - |x|) ^ j) +
      (∑ x ∈ S.filter (fun x ↦ -r < x ∧ x < 0),
        ∑ j ∈ Finset.Icc 1 n, tropJump f j x * (r - |x|) ^ j) +
      (∑ j ∈ Finset.Icc 1 n, tropJump f j 0 * (r - |(0 : ℝ)|) ^ j) := by
    have hsumR : ∑ x ∈ S.filter (fun x ↦ 0 < x ∧ x < r),
        ∑ j ∈ Finset.Icc 1 n, tropJump f j x * (r - |x|) ^ j =
        ∑ x ∈ S.filter (fun x ↦ 0 < x ∧ x < r),
          ∑ j ∈ Finset.Icc 1 n, tropJump f j x * (r - x) ^ j :=
      Finset.sum_congr rfl fun x hx ↦ by rw [abs_of_pos (Finset.mem_filter.mp hx).2.1]
    have hsumL : ∑ x ∈ S.filter (fun x ↦ -r < x ∧ x < 0),
        ∑ j ∈ Finset.Icc 1 n, tropJump f j x * (r - |x|) ^ j =
        ∑ x ∈ S.filter (fun x ↦ -r < x ∧ x < 0),
          ∑ j ∈ Finset.Icc 1 n, tropJump f j x * (x - (-r)) ^ j :=
      Finset.sum_congr rfl fun x hx ↦ by
        rw [abs_of_neg (Finset.mem_filter.mp hx).2.2]; ring_nf
    rw [hsumR, hsumL, ← hR, ← hL, ← h0]; ring
  rw [hcomb]
  let S' := S.filter (fun x ↦ -r < x ∧ x < r)
  have h0_mem : (0 : ℝ) ∈ S' :=
    Finset.mem_filter.mpr ⟨hS 0 ⟨neg_lt_zero.mpr hr, hr⟩ (Or.inr rfl), neg_lt_zero.mpr hr, hr⟩
  have hsplit := (Finset.sum_filter_add_sum_filter_not S' (fun x ↦ 0 < x)
    fun x ↦ ∑ j ∈ Finset.Icc 1 n, tropJump f j x * (r - |x|) ^ j).symm
  have hsplit2 := (Finset.sum_filter_add_sum_filter_not (S'.filter (fun x ↦ ¬ 0 < x))
    (fun x ↦ x < 0) fun x ↦ ∑ j ∈ Finset.Icc 1 n, tropJump f j x * (r - |x|) ^ j).symm
  have hp1 : S'.filter (fun x ↦ 0 < x) = S.filter (fun x ↦ 0 < x ∧ x < r) := by
    ext x; simp only [S', Finset.mem_filter, and_assoc]; constructor
    · rintro ⟨h1, _, h3, h4⟩; exact ⟨h1, h4, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, lt_trans (neg_lt_zero.mpr hr) h2, h3, h2⟩
  have hp2 : (S'.filter (fun x ↦ ¬ 0 < x)).filter (fun x ↦ x < 0) =
      S.filter (fun x ↦ -r < x ∧ x < 0) := by
    ext x; simp only [S', Finset.mem_filter, and_assoc]; constructor
    · rintro ⟨h1, h2, _, _, h4⟩; exact ⟨h1, h2, h4⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, lt_trans h3 hr, not_lt.mpr h3.le, h3⟩
  have hp3 : (S'.filter (fun x ↦ ¬ 0 < x)).filter (fun x ↦ ¬ x < 0) = {0} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_singleton]; constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; linarith
    · rintro rfl; exact ⟨⟨h0_mem, not_lt.mpr le_rfl⟩, not_lt.mpr le_rfl⟩
  rw [hp1] at hsplit; rw [hp2, hp3, Finset.sum_singleton] at hsplit2; linarith

/-! ### 3. Midpoint Inequality for Entire Functions and Converse Counterexample -/

/-- Midpoint inequality for any `n`-th tropical entire function `f` and `r > 0`:
`f 0 ≤ (f r + f (-r)) / 2`. -/
theorem tropJensen_ineq_of_entire {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalEntire n f) {r : ℝ}
    (hr : 0 < r) : f 0 ≤ (f r + f (-r)) / 2 := by
  classical
  let S := ((finite_rightPoly_ne_leftPoly hf.isTropicalMeromorphic (-r) r).union
    (Set.finite_singleton 0)).toFinset
  have hid := jensen_sum_identity hf.isTropicalMeromorphic hr (S := S) fun x hx hne ↦ by
    rw [Set.Finite.mem_toFinset]
    exact hne.elim (fun h ↦ Or.inl ⟨⟨hx.1.le, hx.2.le⟩, h⟩) (fun h ↦ Or.inr h)
  have hnn : 0 ≤ f r + f (-r) - 2 * f 0 := by
    rw [hid]
    refine Finset.sum_nonneg fun x hx ↦ Finset.sum_nonneg fun j hj ↦ ?_
    have hsub : 0 ≤ r - |x| := sub_nonneg.mpr (le_of_lt (abs_lt.mpr (Finset.mem_filter.mp hx).2))
    exact mul_nonneg (hf.tropJump_nonneg x (Finset.mem_Icc.mp hj)) (pow_nonneg hsub j)
  linarith

/-- Midpoint equality for any `n`-th tropical nowhere-vanishing entire function `f` and `r > 0`:
`(f r + f (-r)) / 2 = f 0`. -/
theorem tropJensen_eq_of_nowhereVanishingEntire {n : ℕ} {f : ℝ → ℝ}
    (hf : IsTropicalNowhereVanishingEntire n f) {r : ℝ} (hr : 0 < r) :
    (f r + f (-r)) / 2 = f 0 := by
  classical
  let S := ((finite_rightPoly_ne_leftPoly hf.isTropicalEntire.isTropicalMeromorphic (-r) r).union
    (Set.finite_singleton 0)).toFinset
  have hid := jensen_sum_identity hf.isTropicalEntire.isTropicalMeromorphic hr (S := S)
    fun x hx hne ↦ by
      rw [Set.Finite.mem_toFinset]
      exact hne.elim (fun h ↦ Or.inl ⟨⟨hx.1.le, hx.2.le⟩, h⟩) (fun h ↦ Or.inr h)
  have hzero : f r + f (-r) - 2 * f 0 = 0 := by
    rw [hid]
    exact Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun j hj ↦ by
      rw [hf.tropJump_eq_zero x (Finset.mem_Icc.mp hj), zero_mul]
  linarith

/-- Counterexample showing the converse to the midpoint inequality fails: `f` is `1`-st tropical
meromorphic with a pole at `1` (`¬ IsTropicalEntire 1 f`), yet `(f r + f (-r)) / 2 = f 0` for
every `r > 0`. -/
def example2ConverseFun (x : ℝ) : ℝ :=
  if |x| ≤ 1 then 0 else if 1 < x then -x + 1 else -x - 1

theorem example2ConverseFun_meromorphic : IsTropicalMeromorphic 1 example2ConverseFun := by
  have h1 : ∀ x ≤ (-1 : ℝ), example2ConverseFun x = -x - 1 := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hlt
    · simp [example2ConverseFun]
    · have habs : ¬ |x| ≤ 1 := not_le.mpr (by rw [abs_of_neg (by linarith)]; linarith)
      simp [example2ConverseFun, habs, not_lt.mpr (by linarith : x ≤ 1)]
  have h2 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, example2ConverseFun x = 0 := fun x hx ↦ by
    simp [example2ConverseFun, abs_le.mpr hx]
  have h3 : ∀ x : ℝ, 1 ≤ x → example2ConverseFun x = -x + 1 := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hlt
    · simp [example2ConverseFun]
    · have habs : ¬ |x| ≤ 1 := not_le.mpr (by rw [abs_of_pos (by linarith)]; linarith)
      simp [example2ConverseFun, habs, hlt]
  have hc1 : ContinuousOn example2ConverseFun (Set.Iic (-1)) :=
    ((continuous_neg.sub (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ))).continuousOn).congr
      fun x hx ↦ h1 x hx
  have hc2 : ContinuousOn example2ConverseFun (Set.Icc (-1) 1) :=
    continuousOn_const.congr fun x hx ↦ h2 x hx
  have hc3 : ContinuousOn example2ConverseFun (Set.Ici 1) :=
    ((continuous_neg.add (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ))).continuousOn).congr
      fun x hx ↦ h3 x hx
  have hcont : Continuous example2ConverseFun := continuousOn_univ.mp <| by
    have huniv : Set.Iic (-1 : ℝ) ∪ (Set.Icc (-1) 1 ∪ Set.Ici 1) = Set.univ := by
      ext x; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ici, Set.mem_univ,
        iff_true]
      rcases le_total x (-1) with hx1 | hx1
      · exact Or.inl hx1
      · rcases le_total x 1 with hx2 | hx2
        · exact Or.inr (Or.inl ⟨hx1, hx2⟩)
        · exact Or.inr (Or.inr hx2)
    rw [← huniv]
    exact ContinuousOn.union_of_isClosed hc1 (ContinuousOn.union_of_isClosed hc2 hc3
      isClosed_Icc isClosed_Ici) isClosed_Iic (isClosed_Icc.union isClosed_Ici)
  refine ⟨hcont, fun a b _ ↦ ?_⟩
  let m := min a (-1); let M := max b 1
  have hp1 : IsPiecewisePolyOn 1 example2ConverseFun m (-1) :=
    isPiecewisePolyOn_of_eqOn (P := -Polynomial.X - Polynomial.C 1)
      ((Polynomial.natDegree_sub_le _ _).trans (by simp [Polynomial.natDegree_neg]))
      fun t ht ↦ by simp [h1 t ht.2, sub_eq_add_neg]
  have hp2 : IsPiecewisePolyOn 1 example2ConverseFun (-1) 1 :=
    isPiecewisePolyOn_of_eqOn (P := 0) (by simp) fun t ht ↦ by simpa using h2 t ht
  have hp3 : IsPiecewisePolyOn 1 example2ConverseFun 1 M :=
    isPiecewisePolyOn_of_eqOn (P := -Polynomial.X + Polynomial.C 1)
      ((Polynomial.natDegree_add_le _ _).trans (by simp [Polynomial.natDegree_neg]))
      fun t ht ↦ by simpa using h3 t ht.1
  exact (IsPiecewisePolyOn.join ((min_le_right a (-1)).trans (by norm_num)) (le_max_right b 1)
    (IsPiecewisePolyOn.join (min_le_right a (-1)) (by norm_num : (-1 : ℝ) ≤ 1) hp1 hp2) hp3).mono
    (min_le_left a (-1)) (le_max_left b 1)

theorem example2ConverseFun_not_entire : ¬ IsTropicalEntire 1 example2ConverseFun := by
  intro hent
  have hr : rightPoly example2ConverseFun 1 = -Polynomial.X + Polynomial.C 1 := by
    refine rightPoly_eq_of_eqOn zero_lt_one fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · simp [example2ConverseFun]
    · have habs : ¬ |t| ≤ 1 := not_le.mpr (by rw [abs_of_pos (by linarith)]; linarith)
      simp [example2ConverseFun, habs, hlt]
  have hl : leftPoly example2ConverseFun 1 = 0 := by
    refine leftPoly_eq_of_eqOn zero_lt_one fun t ht ↦ ?_
    simp [example2ConverseFun, abs_le.mpr ⟨by linarith [ht.1], ht.2⟩]
  have hjump := hent.tropJump_nonneg 1 ⟨le_rfl, le_rfl⟩
  rw [tropJump_def, hr, hl] at hjump
  simp [sgnRight_pos zero_lt_one, sgnLeft_pos zero_lt_one] at hjump
  linarith

theorem example2ConverseFun_midpoint {r : ℝ} (hr : 0 < r) :
    (example2ConverseFun r + example2ConverseFun (-r)) / 2 = example2ConverseFun 0 := by
  by_cases hle : r ≤ 1
  · have hr1 : |r| ≤ 1 := abs_le.mpr ⟨by linarith, hle⟩
    simp [example2ConverseFun, hr1]
  · have hlt : 1 < r := not_le.mp hle
    have h1 : ¬ |r| ≤ 1 := not_le.mpr (by rw [abs_of_pos hr]; linarith)
    have h2 : ¬ |-r| ≤ 1 := by rw [abs_neg]; exact h1
    have h3 : ¬ 1 < -r := not_lt.mpr (by linarith)
    simp only [example2ConverseFun, h1, ↓reduceIte, hlt, h2, h3, abs_zero, zero_le_one]
    ring

end Papers.arxiv_2602_03500
