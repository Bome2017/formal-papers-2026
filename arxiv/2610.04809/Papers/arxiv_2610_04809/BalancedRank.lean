module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sihong Pan, Mark Skandera, Jiayuan Wang,
   "From Unit Interval Orders to Totally Nonnegative Matrices: Permanental Inequalities and
   Bruhat-Increasing Bijections", arXiv:2610.04809, https://arxiv.org/abs/2610.04809. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04809.BalancedParam

import Mathlib.Tactic.FinCases

/-!
# Permutation Rank Functions, Insertion Formulas, and Inductive Rank Bounds

This module formalizes permutation rank functions $r_w(a, b)$ and rank matrices $R_w$, the
rank-matrix criterion for the strong Bruhat order on $\mathfrak{S}_n$, the parity-block rank
decomposition of $B_k(\alpha, \beta)$, the rank insertion formulas for $I_d^-(w)$ and $I_h^+(w)$,
and the inductive mixed-rank inequality for $F_k(\sigma, \tau)$ from Section 8 of S. Pan,
M. Skandera, and J. Wang, *From Unit Interval Orders to Totally Nonnegative Matrices: Permanental
Inequalities and Bruhat-Increasing Bijections* (`arXiv:2610.04809`), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2610_04809.rankFn`, `Papers.arxiv_2610_04809.rankMatrix`: the rank function
  $r_w(a, b)$ with boundary convention $r_w(0, b) = r_w(a, 0) = 0$ and the $n \times n$ rank
  matrix $R_w$.
* `Papers.arxiv_2610_04809.bruhatLE_iff_rankFn_ge`,
  `Papers.arxiv_2610_04809.bruhatLE_iff_rankMatrix_ge`: the rank-matrix criterion for the
  strong Bruhat order on `Equiv.Perm (Fin n)`, together with the worked $n = 4$ example
  `Papers.arxiv_2610_04809.example_rankMatrix_four`.
* `Papers.arxiv_2610_04809.rankFn_paramA_nw`, `Papers.arxiv_2610_04809.rankFn_paramA_ne`,
  `Papers.arxiv_2610_04809.rankFn_paramA_sw`, `Papers.arxiv_2610_04809.rankFn_paramB`:
  quadrant evaluations of $r_{A_k(\sigma, \tau)}$ and parity decomposition of
  $r_{B_k(\alpha, \beta)}$.
* `Papers.arxiv_2610_04809.rankFn_insMin`, `Papers.arxiv_2610_04809.rankFn_insMax`: rank
  formulas under minimum insertion $I_d^-$ and maximum insertion $I_h^+$.
* `Papers.arxiv_2610_04809.rankFn_paramF_ge`,
  `Papers.arxiv_2610_04809.rankFn_paramF_ge_of_eq`: the inductive northwest mixed-rank bound
  $r_\alpha(p, \lceil b / 2 \rceil) + r_\beta(a - p, \lfloor b / 2 \rfloor) \le r_\sigma(a, b)$.
-/

public section

namespace Papers.arxiv_2610_04809

/-! ### Section 1: `rankFn`, `rankMatrix`, Basic Monotonicity, and the Rank-Matrix Criterion -/

/-- Rank function $r_w(a, b) = |\{i < a \mid w(i) < b\}|$ of a permutation $w \in \mathfrak{S}_n$
in $0$-based indexing, satisfying $r_w(0, b) = r_w(a, 0) = 0$. -/
def rankFn {n : ℕ} (w : Equiv.Perm (Fin n)) (a b : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ i.val < a ∧ (w i).val < b).card

theorem rankFn_def {n : ℕ} (w : Equiv.Perm (Fin n)) (a b : ℕ) :
    rankFn w a b = (Finset.univ.filter fun i : Fin n ↦ i.val < a ∧ (w i).val < b).card := by
  rfl

/-- The $n \times n$ rank matrix $R_w = (r_w(i + 1, j + 1))_{0 \le i, j < n}$ of
$w \in \mathfrak{S}_n$. -/
def rankMatrix {n : ℕ} (w : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j ↦ rankFn w (i.val + 1) (j.val + 1)

theorem rankMatrix_def {n : ℕ} (w : Equiv.Perm (Fin n)) :
    rankMatrix w = Matrix.of fun i j ↦ rankFn w (i.val + 1) (j.val + 1) := by rfl

@[simp, grind =]
theorem rankMatrix_apply {n : ℕ} (w : Equiv.Perm (Fin n)) (i j : Fin n) :
    rankMatrix w i j = rankFn w (i.val + 1) (j.val + 1) := by rfl

@[simp, grind =]
theorem rankFn_zero_left {n : ℕ} (w : Equiv.Perm (Fin n)) (b : ℕ) : rankFn w 0 b = 0 := by
  rw [rankFn_def]; simp

@[simp, grind =]
theorem rankFn_zero_right {n : ℕ} (w : Equiv.Perm (Fin n)) (a : ℕ) : rankFn w a 0 = 0 := by
  rw [rankFn_def]; simp

/-- Symmetry of the rank function under permutation inversion: $r_{w^{-1}}(a, b) = r_w(b, a)$. -/
theorem rankFn_symm {n : ℕ} (w : Equiv.Perm (Fin n)) (a b : ℕ) :
    rankFn w.symm a b = rankFn w b a := by
  rw [rankFn_def, rankFn_def]
  refine Finset.card_bij (fun i _ ↦ w.symm i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ w.symm.injective h)
    (fun j hj ↦ ⟨w j, ?_, w.symm_apply_apply j⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨hi.2, by simpa using hi.1⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨hj.2, by simpa using hj.1⟩

/-- Upper bound $r_w(a, b) \le a$. -/
theorem rankFn_le_left {n : ℕ} (w : Equiv.Perm (Fin n)) (a b : ℕ) : rankFn w a b ≤ a := by
  rw [rankFn_def, ← Finset.card_image_of_injective _ Fin.val_injective]
  refine le_trans (Finset.card_le_card (t := Finset.range a) fun m hm ↦ ?_)
    (by rw [Finset.card_range])
  rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
  exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2.1

/-- Upper bound $r_w(a, b) \le b$. -/
theorem rankFn_le_right {n : ℕ} (w : Equiv.Perm (Fin n)) (a b : ℕ) : rankFn w a b ≤ b := by
  rw [← rankFn_symm]
  exact rankFn_le_left w.symm b a

/-- Full-column evaluation $r_w(a, b) = a$ when $a \le n \le b$. -/
theorem rankFn_full_right {n : ℕ} {w : Equiv.Perm (Fin n)} {a b : ℕ} (ha : a ≤ n) (hb : n ≤ b) :
    rankFn w a b = a := by
  rw [rankFn_def, ← Finset.card_image_of_injective _ Fin.val_injective]
  have himg : (Finset.univ.filter fun i : Fin n ↦ i.val < a ∧ (w i).val < b).image Fin.val =
      Finset.range a := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    refine ⟨fun ⟨i, hi, hm⟩ ↦ hm ▸ hi.1, fun hm ↦ ?_⟩
    exact ⟨⟨m, by omega⟩, ⟨hm, lt_of_lt_of_le (w ⟨m, by omega⟩).isLt hb⟩, rfl⟩
  rw [himg, Finset.card_range]

/-- Full-row evaluation $r_w(a, b) = b$ when $n \le a$ and $b \le n$. -/
theorem rankFn_full_left {n : ℕ} {w : Equiv.Perm (Fin n)} {a b : ℕ} (ha : n ≤ a) (hb : b ≤ n) :
    rankFn w a b = b := by
  rw [← rankFn_symm]
  exact rankFn_full_right hb ha

/-- Monotonicity of $r_w(a, b)$ in the first argument $a$. -/
theorem rankFn_mono_left {n : ℕ} {w : Equiv.Perm (Fin n)} {a₁ a₂ : ℕ} (ha : a₁ ≤ a₂) (b : ℕ) :
    rankFn w a₁ b ≤ rankFn w a₂ b := by
  rw [rankFn_def, rankFn_def]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact ⟨lt_of_lt_of_le hi.1 ha, hi.2⟩

/-- Monotonicity of $r_w(a, b)$ in the second argument $b$. -/
theorem rankFn_mono_right {n : ℕ} {w : Equiv.Perm (Fin n)} (a : ℕ) {b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) :
    rankFn w a b₁ ≤ rankFn w a b₂ := by
  rw [← rankFn_symm w b₁ a, ← rankFn_symm w b₂ a]
  exact rankFn_mono_left hb a

/-- Unit-step upper bound $r_w(a + 1, b) \le r_w(a, b) + 1$. -/
theorem rankFn_succ_left_le {n : ℕ} (w : Equiv.Perm (Fin n)) (a b : ℕ) :
    rankFn w (a + 1) b ≤ rankFn w a b + 1 := by
  rw [rankFn_def, rankFn_def]
  by_cases ha : a < n
  · refine le_trans (Finset.card_le_card (s := _)
      (t := insert ⟨a, ha⟩ (Finset.univ.filter fun i : Fin n ↦ i.val < a ∧ (w i).val < b))
      fun i hi ↦ ?_) (Finset.card_insert_le _ _)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hi ⊢
    rcases eq_or_ne i.val a with hia | hia
    · exact Or.inl (Fin.ext hia)
    · exact Or.inr ⟨by omega, hi.2⟩
  · have heq : (Finset.univ.filter fun i : Fin n ↦ i.val < a + 1 ∧ (w i).val < b) =
        Finset.univ.filter fun i : Fin n ↦ i.val < a ∧ (w i).val < b := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := i.isLt; omega
    rw [heq]; omega

/-- Rank-matrix entry characterization of the strong Bruhat order on $\mathfrak{S}_n$:
$u \le w$ if and only if $R_w(i, j) \le R_u(i, j)$ for all $i, j \in \mathrm{Fin}\,n$. -/
theorem bruhatLE_iff_rankMatrix_ge {n : ℕ} (u w : Equiv.Perm (Fin n)) :
    (TauCeti.permCoxeterSystem n).BruhatLE u w ↔
      ∀ i j : Fin n, rankMatrix w i j ≤ rankMatrix u i j := by
  rw [Equiv.Perm.bruhatLE_permCoxeterSystem_iff_rank_ge]
  have hcard : ∀ (v : Equiv.Perm (Fin n)) (a b : Fin n),
      (Finset.univ.filter fun i : Fin n ↦ i ≤ a ∧ v i ≤ b).card = rankMatrix v a b := by
    intro v a b
    rw [rankMatrix_apply, rankFn_def]
    refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    omega
  simp_rw [hcard]

/-- Rank-function characterization of the strong Bruhat order on $\mathfrak{S}_n$:
$u \le w$ if and only if $r_w(a, b) \le r_u(a, b)$ for all $0 \le a, b \le n$. -/
theorem bruhatLE_iff_rankFn_ge {n : ℕ} (u w : Equiv.Perm (Fin n)) :
    (TauCeti.permCoxeterSystem n).BruhatLE u w ↔
      ∀ a b : ℕ, a ≤ n → b ≤ n → rankFn w a b ≤ rankFn u a b := by
  rw [bruhatLE_iff_rankMatrix_ge]
  refine ⟨fun h a b ha hb ↦ ?_, fun h i j ↦ ?_⟩
  · rcases eq_or_ne a 0 with rfl | ha0
    · simp
    · rcases eq_or_ne b 0 with rfl | hb0
      · simp
      · have hij := h ⟨a - 1, by omega⟩ ⟨b - 1, by omega⟩
        simp only [rankMatrix_apply, show a - 1 + 1 = a by omega,
          show b - 1 + 1 = b by omega] at hij
        exact hij
  · rw [rankMatrix_apply, rankMatrix_apply]
    exact h (i.val + 1) (j.val + 1) (by omega) (by omega)

/-- Worked $n = 4$ rank-matrix example verifying $2143 \le 3241$ in strong Bruhat order via
entrywise comparison of $R_{2143}$ and $R_{3241}$. -/
theorem example_rankMatrix_four :
    let u : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    let w : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 2 3
    rankMatrix u = ![![0, 1, 1, 1], ![1, 2, 2, 2], ![1, 2, 2, 3], ![1, 2, 3, 4]] ∧
      rankMatrix w = ![![0, 0, 1, 1], ![0, 1, 2, 2], ![0, 1, 2, 3], ![1, 2, 3, 4]] ∧
      (TauCeti.permCoxeterSystem 4).BruhatLE u w := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · rw [bruhatLE_iff_rankMatrix_ge]
    intro i j; fin_cases i <;> fin_cases j <;> decide

/-! ### Section 2: `rankFn` of `paramA` and Parity Decomposition of `paramB` -/

private theorem rankFn_paramA_of_le_left {k : ℕ} (σ τ : Equiv.Perm (Fin k)) {a : ℕ} (ha : a ≤ k)
    (b : ℕ) : rankFn (paramA k σ τ) a b = rankFn σ a b := by
  rw [rankFn_def, rankFn_def]
  refine Finset.card_bij (fun (i : Fin (2 * k)) hi ↦
      (⟨i.val, lt_of_lt_of_le (Finset.mem_filter.mp hi).2.1 ha⟩ : Fin k))
    (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j hj ↦ ⟨⟨j.val, by omega⟩, ?_, Fin.ext rfl⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hilt : i.val < k := lt_of_lt_of_le hi.1 ha
    rw [paramA_apply_lt σ τ hilt] at hi
    exact ⟨hi.1, hi.2⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [paramA_apply_lt σ τ j.isLt]
    exact ⟨hj.1, hj.2⟩

/-- Northwest-quadrant identity $r_{A_k(\sigma, \tau)}(a, b) = r_\sigma(a, b)$ for
$a, b \le k$. -/
theorem rankFn_paramA_nw {k : ℕ} (σ τ : Equiv.Perm (Fin k)) {a b : ℕ} (ha : a ≤ k) (hb : b ≤ k) :
    rankFn (paramA k σ τ) a b = rankFn σ a b :=
  let _ := hb
  rankFn_paramA_of_le_left σ τ ha b

/-- Northeast-quadrant identity $r_{A_k(\sigma, \tau)}(a, b) = a$ for $a \le k \le b$. -/
theorem rankFn_paramA_ne {k : ℕ} (σ τ : Equiv.Perm (Fin k)) {a b : ℕ} (ha : a ≤ k) (hb : k ≤ b) :
    rankFn (paramA k σ τ) a b = a := by
  rw [rankFn_paramA_of_le_left σ τ ha, rankFn_full_right ha hb]

/-- Southwest-quadrant identity $r_{A_k(\sigma, \tau)}(a, b) = b$ for $b \le k \le a$. -/
theorem rankFn_paramA_sw {k : ℕ} (σ τ : Equiv.Perm (Fin k)) {a b : ℕ} (ha : k ≤ a) (hb : b ≤ k) :
    rankFn (paramA k σ τ) a b = b := by
  rw [← rankFn_symm, paramA_symm, rankFn_paramA_ne σ.symm τ.symm hb ha]

private def finTwoMulEquiv (k : ℕ) : Fin k ⊕ Fin k ≃ Fin (2 * k) where
  toFun
    | Sum.inl r => ⟨2 * r.val, by omega⟩
    | Sum.inr r => ⟨2 * r.val + 1, by omega⟩
  invFun i :=
    if i.val % 2 = 0 then Sum.inl ⟨i.val / 2, by omega⟩
    else Sum.inr ⟨i.val / 2, by omega⟩
  left_inv x := by
    rcases x with r | r
    · dsimp only; simp only [show (2 * r.val) % 2 = 0 by omega, ↓reduceIte]
      congr 1; ext; dsimp only; omega
    · dsimp only; simp only [show ¬ (2 * r.val + 1) % 2 = 0 by omega, ↓reduceIte]
      congr 1; ext; dsimp only; omega
  right_inv i := by
    rcases Nat.mod_two_eq_zero_or_one i.val with hi | hi
    · dsimp only; simp only [hi, ↓reduceIte]; ext; dsimp only; omega
    · dsimp only; simp only [show ¬ i.val % 2 = 0 by omega, ↓reduceIte]; ext; dsimp only; omega

/-- Parity-block rank decomposition
$r_{B_k(\alpha, \beta)}(a, b) =
r_\alpha(\lceil a / 2 \rceil, \lceil b / 2 \rceil) +
r_\beta(\lfloor a / 2 \rfloor, \lfloor b / 2 \rfloor)$. -/
theorem rankFn_paramB (k : ℕ) (α β : Equiv.Perm (Fin k)) (a b : ℕ) :
    rankFn (paramB k α β) a b =
      rankFn α ((a + 1) / 2) ((b + 1) / 2) + rankFn β (a / 2) (b / 2) := by
  rw [rankFn_def, rankFn_def, rankFn_def, Finset.card_filter, Finset.card_filter,
    Finset.card_filter, ← (finTwoMulEquiv k).sum_comp, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hval : (paramB k α β ⟨2 * r.val, by omega⟩).val = 2 * (α r).val := by
      rw [paramB_apply_even α β (by dsimp only; omega)]
      change 2 * (α ⟨2 * r.val / 2, _⟩).val = 2 * (α r).val
      rw [show (⟨2 * r.val / 2, by omega⟩ : Fin k) = r from
        Fin.ext (by change 2 * r.val / 2 = r.val; omega)]
    change (if 2 * r.val < a ∧ (paramB k α β ⟨2 * r.val, _⟩).val < b then 1 else 0) = _
    rw [hval]
    have hcond : (2 * r.val < a ∧ 2 * (α r).val < b) ↔
        (r.val < (a + 1) / 2 ∧ (α r).val < (b + 1) / 2) := by omega
    simp only [hcond]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hval : (paramB k α β ⟨2 * r.val + 1, by omega⟩).val = 2 * (β r).val + 1 := by
      rw [paramB_apply_odd α β (by dsimp only; omega)]
      change 2 * (β ⟨(2 * r.val + 1) / 2, _⟩).val + 1 = 2 * (β r).val + 1
      rw [show (⟨(2 * r.val + 1) / 2, by omega⟩ : Fin k) = r from
        Fin.ext (by change (2 * r.val + 1) / 2 = r.val; omega)]
    change (if 2 * r.val + 1 < a ∧ (paramB k α β ⟨2 * r.val + 1, _⟩).val < b then 1 else 0) = _
    rw [hval]
    have hcond : (2 * r.val + 1 < a ∧ 2 * (β r).val + 1 < b) ↔
        (r.val < a / 2 ∧ (β r).val < b / 2) := by omega
    simp only [hcond]

/-! ### Section 3: Rank Formulas Under Minimum and Maximum Insertions -/

private theorem val_succAbove_lt_iff {k : ℕ} (d : Fin (k + 1)) (i : Fin k) (a : ℕ) :
    (d.succAbove i).val < a ↔ (if a ≤ d.val then i.val < a else i.val < a - 1) := by
  by_cases hi : i.castSucc < d
  · rw [Fin.succAbove_of_castSucc_lt d i hi, Fin.val_castSucc]
    have hlt : i.val < d.val := Fin.lt_def.mp hi
    split_ifs <;> omega
  · rw [Fin.succAbove_of_le_castSucc d i (not_lt.mp hi), Fin.val_succ]
    have hle : d.val ≤ i.val := Fin.le_def.mp (not_lt.mp hi)
    split_ifs <;> omega

/-- Rank formula for minimum insertion $I_d^-(w)$ when $1 \le b$:
$r_{I_d^-(w)}(a, b) = r_w(a, b - 1)$ if $a \le d$, and $1 + r_w(a - 1, b - 1)$ if $d < a$. -/
theorem rankFn_insMin {k : ℕ} (d : Fin (k + 1)) (w : Equiv.Perm (Fin k)) (a : ℕ) {b : ℕ}
    (hb : 1 ≤ b) :
    rankFn (insMin d w) a b =
      if a ≤ d.val then rankFn w a (b - 1) else 1 + rankFn w (a - 1) (b - 1) := by
  rw [rankFn_def, Finset.card_filter, Fin.sum_univ_succAbove _ d, insMin_apply_same]
  have hval : ∀ i : Fin k, (insMin d w (d.succAbove i)).val < b ↔ (w i).val < b - 1 := fun i ↦ by
    rw [insMin_apply_succAbove, Fin.val_succ]; omega
  simp_rw [val_succAbove_lt_iff d _ a, hval]
  by_cases had : a ≤ d.val
  · simp only [had, ↓reduceIte, show ¬ d.val < a by omega, false_and, zero_add,
      ← Finset.card_filter, ← rankFn_def]
  · simp only [had, ↓reduceIte, show d.val < a by omega, Fin.val_zero,
      show (0 : ℕ) < b by omega, and_self, ← Finset.card_filter, ← rankFn_def]

/-- Rank formula for maximum insertion $I_h^+(w)$ when $b \le k$:
$r_{I_h^+(w)}(a, b) = r_w(a, b)$ if $a \le h$, and $r_w(a - 1, b)$ if $h < a$. -/
theorem rankFn_insMax {k : ℕ} (h : Fin (k + 1)) (w : Equiv.Perm (Fin k)) (a : ℕ) {b : ℕ}
    (hb : b ≤ k) :
    rankFn (insMax h w) a b =
      if a ≤ h.val then rankFn w a b else rankFn w (a - 1) b := by
  rw [rankFn_def, Finset.card_filter, Fin.sum_univ_succAbove _ h, insMax_apply_same, Fin.val_last]
  have hval : ∀ i : Fin k, (insMax h w (h.succAbove i)).val < b ↔ (w i).val < b := fun i ↦ by
    rw [insMax_apply_succAbove, Fin.val_castSucc]
  simp_rw [val_succAbove_lt_iff h _ a, hval]
  have hnb : ¬ k < b := by omega
  by_cases hah : a ≤ h.val
  · simp only [hah, ↓reduceIte, hnb, and_false, zero_add, ← Finset.card_filter, ← rankFn_def]
  · simp only [hah, ↓reduceIte, hnb, and_false, zero_add, ← Finset.card_filter, ← rankFn_def]

/-! ### Section 4: Inductive Mixed-Rank Estimate for `paramF` -/

/-- Inductive northwest mixed-rank inequality for $F_k(\sigma, \tau)$: for all
$a, b \le k$ and $p \le a$,
$r_\alpha(p, \lceil b / 2 \rceil) + r_\beta(a - p, \lfloor b / 2 \rfloor) \le r_\sigma(a, b)$
where $(\alpha, \beta) = F_k(\sigma, \tau)$. -/
theorem rankFn_paramF_ge {k : ℕ} (σ τ : Equiv.Perm (Fin k)) {a b p : ℕ}
    (ha : a ≤ k) (hb : b ≤ k) (hp : p ≤ a) :
    rankFn (paramF k σ τ).1 p ((b + 1) / 2) + rankFn (paramF k σ τ).2 (a - p) (b / 2) ≤
      rankFn σ a b := by
  induction k generalizing a b p with
  | zero =>
    have ha0 : a = 0 := by omega
    have hp0 : p = 0 := by omega
    subst ha0; subst hp0; simp
  | succ k ih =>
    rcases eq_or_ne b 0 with rfl | hb0
    · simp
    · have hb1 : 1 ≤ b := by omega
      have hb_ceil : 1 ≤ (b + 1) / 2 := by omega
      have hb_floor : b / 2 ≤ k := by omega
      obtain ⟨d, σ', rfl⟩ := exists_insMin σ
      let h : Fin (k + 1) := τ.symm (Fin.last k)
      let τ' : Equiv.Perm (Fin k) := removeMax τ
      have hτ : insMax h τ' = τ := by rw [insMax_def]; exact ins_removeMax τ
      rw [← hτ, paramF_insMin_insMax]
      dsimp only
      let α' : Equiv.Perm (Fin k) := (paramF k σ' τ').1
      let β' : Equiv.Perm (Fin k) := (paramF k σ' τ').2
      change rankFn (insMin d β') p ((b + 1) / 2) + rankFn (insMax h α') (a - p) (b / 2) ≤
        rankFn (insMin d σ') a b
      let δ : ℕ := if a ≤ d.val then 0 else 1
      let η : ℕ := if p ≤ d.val then 0 else 1
      let ε : ℕ := if a - p ≤ h.val then 0 else 1
      have hσ_eq : rankFn (insMin d σ') a b = δ + rankFn σ' (a - δ) (b - 1) := by
        rw [rankFn_insMin d σ' a hb1]; dsimp only [δ]; split_ifs <;> simp
      have hα_eq : rankFn (insMin d β') p ((b + 1) / 2) =
          η + rankFn β' (p - η) ((b + 1) / 2 - 1) := by
        rw [rankFn_insMin d β' p hb_ceil]; dsimp only [η]; split_ifs <;> simp
      have hβ_eq : rankFn (insMax h α') (a - p) (b / 2) = rankFn α' (a - p - ε) (b / 2) := by
        rw [rankFn_insMax h α' (a - p) hb_floor]; dsimp only [ε]; split_ifs <;> simp
      rw [hσ_eq, hα_eq, hβ_eq]
      have hd_lt : d.val < k + 1 := d.isLt
      have hh_lt : h.val < k + 1 := h.isLt
      have hb_div1 : (b - 1 + 1) / 2 = b / 2 := by omega
      have hb_div2 : (b - 1) / 2 = (b + 1) / 2 - 1 := by omega
      by_cases hbound : δ = 1 ∧ p = 0 ∧ ε = 0
      · rcases hbound with ⟨hδ1, hp0, hε0⟩
        subst hp0
        have ha_pos : 1 ≤ a := by dsimp only [δ] at hδ1; split_ifs at hδ1; omega
        have ha_le_k : a ≤ k := by dsimp only [ε] at hε0; split_ifs at hε0; omega
        have hη0 : η = 0 := by dsimp only [η]; simp
        have hih := ih σ' τ' (a := a - 1) (b := b - 1) (p := a - 1) (by omega) (by omega) le_rfl
        change rankFn α' (a - 1) ((b - 1 + 1) / 2) +
          rankFn β' (a - 1 - (a - 1)) ((b - 1) / 2) ≤ rankFn σ' (a - 1) (b - 1) at hih
        rw [hb_div1, Nat.sub_self, rankFn_zero_left, add_zero] at hih
        have hstep := rankFn_succ_left_le α' (a - 1) (b / 2)
        rw [show a - 1 + 1 = a by omega] at hstep
        rw [hδ1, hη0, hε0]; simp only [Nat.sub_zero, rankFn_zero_left, zero_add]
        omega
      · let q : ℕ := a - p - ε
        have hδ_le_a : δ ≤ a ∧ a - δ ≤ k := by dsimp only [δ]; split_ifs <;> omega
        have hε_le : ε ≤ a - p ∧ ε ≤ 1 := by dsimp only [ε]; split_ifs <;> omega
        have hδ_le_pe : δ ≤ p + ε := by
          dsimp only [δ, ε] at hbound ⊢; split_ifs at hbound ⊢ <;> omega
        have hq_le : q ≤ a - δ := by dsimp only [q]; omega
        have hsub_eq : a - δ - q = p + ε - δ := by dsimp only [q]; omega
        have hih := ih σ' τ' (a := a - δ) (b := b - 1) (p := q) hδ_le_a.2 (by omega) hq_le
        change rankFn α' q ((b - 1 + 1) / 2) + rankFn β' (a - δ - q) ((b - 1) / 2) ≤
          rankFn σ' (a - δ) (b - 1) at hih
        rw [hb_div1, hb_div2, hsub_eq] at hih
        have hη_le_δ : η ≤ δ := by dsimp only [δ, η]; split_ifs <;> omega
        have hclaim : η + rankFn β' (p - η) ((b + 1) / 2 - 1) ≤
            δ + rankFn β' (p + ε - δ) ((b + 1) / 2 - 1) := by
          by_cases hcmp : p - η ≤ p + ε - δ
          · have hmono := rankFn_mono_left (w := β') hcmp ((b + 1) / 2 - 1)
            omega
          · have hvals : δ = 1 ∧ η = 0 ∧ ε = 0 ∧ 1 ≤ p := by
              dsimp only [δ, η, ε] at hcmp ⊢; split_ifs at hcmp ⊢ <;> omega
            rcases hvals with ⟨hδ1, hη0, hε0, hp1⟩
            have hstep := rankFn_succ_left_le β' (p - 1) ((b + 1) / 2 - 1)
            rw [show p - 1 + 1 = p by omega] at hstep
            rw [hδ1, hη0, hε0]; simp only [Nat.sub_zero, zero_add, add_zero]
            omega
        change η + rankFn β' (p - η) ((b + 1) / 2 - 1) + rankFn α' q (b / 2) ≤ _
        omega

/-- Named-output form of `rankFn_paramF_ge`: if $F_k(\sigma, \tau) = (\alpha, \beta)$, then
$r_\alpha(p, \lceil b / 2 \rceil) + r_\beta(a - p, \lfloor b / 2 \rfloor) \le r_\sigma(a, b)$
for all $a, b \le k$ and $p \le a$. -/
theorem rankFn_paramF_ge_of_eq {k : ℕ} {σ τ α β : Equiv.Perm (Fin k)}
    (hF : paramF k σ τ = (α, β)) {a b p : ℕ} (ha : a ≤ k) (hb : b ≤ k) (hp : p ≤ a) :
    rankFn α p ((b + 1) / 2) + rankFn β (a - p) (b / 2) ≤ rankFn σ a b := by
  have h := rankFn_paramF_ge σ τ ha hb hp
  rw [hF] at h
  exact h

end Papers.arxiv_2610_04809
