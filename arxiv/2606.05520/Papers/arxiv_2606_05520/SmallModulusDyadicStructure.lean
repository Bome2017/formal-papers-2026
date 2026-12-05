module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Guccione, Juan José Guccione,
   Christian Valqui, "Cohomology of Trivial Linear Cycle Sets", arXiv:2606.05520 (v1),
   https://arxiv.org/abs/2606.05520. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05520.CyclicBridge
public import Papers.arxiv_2606_05520.SmallModulusCohomology

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Small-Modulus Dyadic Extension Structure ($p = 2$, $r \in \{1, 2\}$)

This module formalizes the dyadic portion of Subsubsection 2.1.2 (Remark `\label{caso 1 p=2}`,
lines 873–926) of `cohomology_of_trivial_linear_cycle_sets_03_06_2026.tex`
(`arXiv:2606.05520v1`), computing the exact socle and center of
$E_{\gamma, \mathfrak{f}_0}^{\blackdiamond, \Yleft}$ for $p = 2$ with $r = 1$ ($1 \le \eta$) and
$r = 2$ ($2 \le \eta$) across all $12$ parameter triples $(\mathfrak{f}_0, a, b)$ arising from
Theorem `\label{prop 4.10}`, under standard Lean axioms.

## Main declarations

- Case $p = 2, r = 1$: `admissible_dyadic_r1`, `fCocycleZp_dyadic_r1`,
  `socle_dyadic_r1_of_f₀_eq_zero`, `mem_socle_dyadic_r1_of_f₀_eq_one`,
  `center_eq_socle_dyadic_r1`.
- Case $p = 2, r = 2$ setup and cocycle formulas: `admissible_dyadic_r2`,
  `pow_eq_one_iff_dyadic_r2`, `fCocycleZp_dyadic_r2_1_0`, `fCocycleZp_dyadic_r2_1_2`,
  `fCocycleZp_dyadic_r2_3_0`, `fCocycleZp_dyadic_r2_3_2`,
  `f₀_mem_dyadic_r2_of_mem_paramSet21`, `setA21`, `setA21_def`, `mem_setA21_iff`,
  `mem_setA21_iff_two_mul`.
- Exact repaired $r = 2$ socle classification across all $12$ triples:
  `mem_socle_dyadic_r2_0_1_0`, `mem_socle_dyadic_r2_1_1_0`, `mem_socle_dyadic_r2_2_1_0`,
  `mem_socle_dyadic_r2_3_1_0`, `mem_socle_dyadic_r2_0_1_2`, `mem_socle_dyadic_r2_1_1_2`,
  `mem_socle_dyadic_r2_0_3_0`, `mem_socle_dyadic_r2_1_3_0`, `mem_socle_dyadic_r2_0_3_2`,
  `mem_socle_dyadic_r2_1_3_2`, `mem_socle_dyadic_r2_2_3_2`, `mem_socle_dyadic_r2_3_3_2`,
  and the unified classification `mem_socle_dyadic_r2_classification`.
- Exact repaired $r = 2$ center classification across all $12$ triples:
  `mem_center_dyadic_r2_0_1_0`, `mem_center_dyadic_r2_1_1_0`, `mem_center_dyadic_r2_2_1_0`,
  `mem_center_dyadic_r2_3_1_0`, `mem_center_dyadic_r2_0_1_2`, `mem_center_dyadic_r2_1_1_2`,
  `mem_center_dyadic_r2_0_3_0`, `mem_center_dyadic_r2_1_3_0`, `mem_center_dyadic_r2_0_3_2`,
  `mem_center_dyadic_r2_1_3_2`, `mem_center_dyadic_r2_2_3_2`, `mem_center_dyadic_r2_3_3_2`,
  and the unified classification `mem_center_dyadic_r2_classification`.
- Concrete counterexamples to the three dyadic source discrepancies:
  `counterexample_socle_dyadic_r2_3_1_0`, `counterexample_socle_dyadic_r2_2_3_2`,
  `counterexample_center_dyadic_r2_0_1_2`.

## Source correspondence

- `cohomology_of_trivial_linear_cycle_sets_03_06_2026.tex`:
  - Subsubsection 2.1.2, Remark `\label{caso 1 p=2}` (lines 873–888, $r = 1$):
    `admissible_dyadic_r1`, `fCocycleZp_dyadic_r1`, `socle_dyadic_r1_of_f₀_eq_zero`,
    `mem_socle_dyadic_r1_of_f₀_eq_one`, `center_eq_socle_dyadic_r1`.
  - Subsubsection 2.1.2, Remark `\label{caso 1 p=2}` (lines 889–926, $r = 2$, equations
    `\label{pepe4'}`, repaired):
    `admissible_dyadic_r2`, `pow_eq_one_iff_dyadic_r2`, `fCocycleZp_dyadic_r2_*`,
    `f₀_mem_dyadic_r2_of_mem_paramSet21`, `setA21`, `mem_socle_dyadic_r2_*`,
    `mem_center_dyadic_r2_*`, `counterexample_*`.

## Formalization Notes

In Remark `\label{caso 1 p=2}` for $p = 2, r = 2$:
1. In equation `(3pepe4'')` (line 915), $(\mathfrak{f}_0, a, b) = (3, 1, 0)$ has socle
   $\{y + w_h : 4 \mid h\}$, not $\{y + w_h : 2 \mid h\}$
   (`mem_socle_dyadic_r2_3_1_0`, `counterexample_socle_dyadic_r2_3_1_0`).
2. In equation `(3pepe4'')` (line 915), $(\mathfrak{f}_0, a, b) = (2, 3, 2)$ has socle
   $\{y + w_h : 2 \mid y \wedge 2 \mid h\}$, not $\{y + w_h : 2 \mid y\}$
   (`mem_socle_dyadic_r2_2_3_2`, `counterexample_socle_dyadic_r2_2_3_2`).
3. In the center table (line 923), $(\mathfrak{f}_0, a, b) = (0, 1, 2)$ has center
   $\{y + w_h : 2 \mid y \wedge 2 \mid h\}$, not $\{y + w_h : 2 \mid y\}$, due to the
   omitted $b h = 0$ condition (`mem_center_dyadic_r2_0_1_2`,
   `counterexample_center_dyadic_r2_0_1_2`).
-/

public section

namespace Papers.arxiv_2606_05520

open LeftBrace (LinearCycleSet TrivialLinearCycleSet LinearCycleSetHom LinearCycleSetEquiv)

private lemma zmod2_cases (x : ZMod (2 ^ 1)) : x = 0 ∨ x = 1 := by
  revert x; decide

private lemma zmod4_cases (x : ZMod (2 ^ 2)) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  revert x; decide

private lemma zmod4_cases' (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  revert x; decide

private lemma forall_zmod4_iff (P : ZMod 4 → Prop) :
    (∀ l₄ : ZMod 4, P l₄) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ l₄ ↦ by
    rcases zmod4_cases' l₄ with rfl | rfl | rfl | rfl <;> assumption⟩

/-! ### Part 1: Case $p = 2$, $r = 1$ ($1 \le \eta$) -/

section DyadicR1

/-- For $p = 2, r = 1, \eta \ge 1$, the only admissible pair $(a, b) \in (\mathbb{Z}/2\mathbb{Z})^2$
is $(1, 0)$. -/
theorem admissible_dyadic_r1 {η : ℕ} (_hη : 1 ≤ η) {a b : ZMod (2 ^ 1)}
    (hadm : IsAdmissiblePrimePowerPair 2 η 1 a b) : a = 1 ∧ b = 0 := by
  obtain ⟨ha, _, hb2⟩ := isAdmissiblePrimePowerPair_iff.mp hadm
  have h2η_ne : 2 ^ η ≠ 0 := pow_ne_zero η (by decide)
  constructor
  · rcases zmod2_cases a with rfl | rfl
    · rw [zero_pow h2η_ne] at ha; exact absurd ha (by decide)
    · rfl
  · rcases zmod2_cases b with rfl | rfl
    · rfl
    · exact absurd hb2 (by decide)

/-- Explicit $2$-cocycle formula for $p = 2, r = 1$:
$f_{\mathfrak{f}_0}(h, l) = \mathfrak{f}_0 h l$ in $\mathbb{Z}/2\mathbb{Z}$. -/
theorem fCocycleZp_dyadic_r1 {η : ℕ} (f₀ : ZMod (2 ^ 1)) (h l : ZMod (2 ^ η)) :
    fCocycleZp 2 η 1 1 0 f₀ h l =
      f₀ * (h.val : ZMod (2 ^ 1)) * (l.val : ZMod (2 ^ 1)) := by
  rw [fCocycleZp_apply, (remark_reducciones_a_eq_one (p := 2) (η := η) (r := 1) 0 f₀ 0 h l).2]
  ring

/-- For $p = 2, r = 1, \eta \ge 1$ and $\mathfrak{f}_0 = 0$, the socle is the entire extension
$E_{\gamma, 0}^{\blackdiamond, \Yleft}$. -/
theorem socle_dyadic_r1_of_f₀_eq_zero {η : ℕ} (hη : 1 ≤ η) {a b γ f₀ : ZMod (2 ^ 1)}
    (hadm : IsAdmissiblePrimePowerPair 2 η 1 a b)
    (hker : (γ, f₀) ∈ (T1Zp 2 η 1 a).ker ⊓ (T2Zp 2 η 1 a b).ker) (hf₀ : f₀ = 0) :
    LinearCycleSet.socle (ExtCycleSet 2 η 1 a b γ f₀ hadm hker) = ⊤ := by
  obtain ⟨rfl, rfl⟩ := admissible_dyadic_r1 hη hadm
  subst hf₀
  ext x
  obtain ⟨y, h, rfl⟩ := extElem_surj hadm hker x
  simp only [AddSubgroup.mem_top, iff_true]
  rw [mem_socle_extCycleSet_iff_one hadm hker hη, one_pow, fCocycleZp_dyadic_r1]
  simp

/-- For $p = 2, r = 1, \eta \ge 1$ and $\mathfrak{f}_0 = 1$,
$y + w_h \in \mathrm{Soc}(E) \iff 2 \mid h$. -/
theorem mem_socle_dyadic_r1_of_f₀_eq_one {η : ℕ} (hη : 1 ≤ η) {a b γ f₀ : ZMod (2 ^ 1)}
    (hadm : IsAdmissiblePrimePowerPair 2 η 1 a b)
    (hker : (γ, f₀) ∈ (T1Zp 2 η 1 a).ker ⊓ (T2Zp 2 η 1 a b).ker) (hf₀ : f₀ = 1)
    (y : ZMod (2 ^ 1)) (h : ZMod (2 ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.socle (ExtCycleSet 2 η 1 a b γ f₀ hadm hker) ↔
      2 ∣ h.val := by
  obtain ⟨rfl, rfl⟩ := admissible_dyadic_r1 hη hadm
  subst hf₀
  have h1val : (1 : ZMod (2 ^ η)).val = 1 :=
    have : Fact (1 < 2 ^ η) := ⟨one_lt_pow₀ (by decide) (by omega)⟩
    ZMod.val_one (2 ^ η)
  rw [mem_socle_extCycleSet_iff_one hadm hker hη, one_pow, fCocycleZp_dyadic_r1, h1val,
    Nat.cast_one, one_mul, mul_one, neg_zero, zero_mul, eq_self_iff_true, true_and]
  simpa using (ZMod.natCast_eq_zero_iff h.val (2 ^ 1)).trans (by rw [pow_one])

/-- For $p = 2, r = 1, \eta \ge 1$, the center equals the socle. -/
theorem center_eq_socle_dyadic_r1 {η : ℕ} (hη : 1 ≤ η) {a b γ f₀ : ZMod (2 ^ 1)}
    (hadm : IsAdmissiblePrimePowerPair 2 η 1 a b)
    (hker : (γ, f₀) ∈ (T1Zp 2 η 1 a).ker ⊓ (T2Zp 2 η 1 a b).ker) :
    LinearCycleSet.center (ExtCycleSet 2 η 1 a b γ f₀ hadm hker) =
      LinearCycleSet.socle (ExtCycleSet 2 η 1 a b γ f₀ hadm hker) := by
  obtain ⟨rfl, rfl⟩ := admissible_dyadic_r1 hη hadm
  have h1val : (1 : ZMod (2 ^ η)).val = 1 :=
    have : Fact (1 < 2 ^ η) := ⟨one_lt_pow₀ (by decide) (by omega)⟩
    ZMod.val_one (2 ^ η)
  ext x
  obtain ⟨y, h, rfl⟩ := extElem_surj hadm hker x
  rw [mem_center_extCycleSet_iff]
  constructor
  · exact fun hc ↦ hc.1
  · intro hsoc
    refine ⟨hsoc, by simp, fun l ↦ ?_⟩
    rw [mem_socle_extCycleSet_iff_one hadm hker hη] at hsoc
    have hf : f₀ * (h.val : ZMod (2 ^ 1)) = 0 := by
      have h0 : f₀ * (h.val : ZMod (2 ^ 1)) * 1 = 0 := by
        simpa [fCocycleZp_dyadic_r1, h1val, mul_comm, mul_assoc] using hsoc.2
      simpa using h0
    rw [one_pow, one_mul, fCocycleZp_dyadic_r1]
    calc y = y + (f₀ * (h.val : ZMod (2 ^ 1))) * (l.val : ZMod (2 ^ 1)) := by rw [hf]; ring
      _ = y + f₀ * (l.val : ZMod (2 ^ 1)) * (h.val : ZMod (2 ^ 1)) := by ring

end DyadicR1

/-! ### Part 2: Case $p = 2$, $r = 2$ ($2 \le \eta$) setup and cocycle formulas -/

section DyadicR2

/-- For $p = 2, r = 2, \eta \ge 2$, an admissible pair $(a, b) \in (\mathbb{Z}/4\mathbb{Z})^2$
satisfies $a \in \{1, 3\}$ and $b \in \{0, 2\}$. -/
theorem admissible_dyadic_r2 {η : ℕ} (hη : 2 ≤ η) {a b : ZMod (2 ^ 2)}
    (hadm : IsAdmissiblePrimePowerPair 2 η 2 a b) :
    (a = 1 ∨ a = 3) ∧ (b = 0 ∨ b = 2) := by
  obtain ⟨ha, _, hb2⟩ := isAdmissiblePrimePowerPair_iff.mp hadm
  have h2η_ne : 2 ^ η ≠ 0 := pow_ne_zero η (by decide)
  have h2η_ge : 2 ≤ 2 ^ η := by
    have : 2 ^ 2 ≤ 2 ^ η := Nat.pow_le_pow_right (by decide) hη
    omega
  constructor
  · rcases zmod4_cases a with rfl | rfl | rfl | rfl
    · rw [zero_pow h2η_ne] at ha; exact absurd ha (by decide)
    · exact Or.inl rfl
    · have h2pow : (2 : ZMod (2 ^ 2)) ^ (2 ^ η) = 0 := by
        rw [← Nat.sub_add_cancel h2η_ge, pow_add, show (2 : ZMod (2 ^ 2)) ^ 2 = 0 by decide,
          mul_zero]
      rw [h2pow] at ha; exact absurd ha (by decide)
    · exact Or.inr rfl
  · rcases zmod4_cases b with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hb2 (by decide)
    · exact Or.inr rfl
    · exact absurd hb2 (by decide)

/-- Power-one criterion `(pepe4')` for $a \in \{1, 3\} \subset \mathbb{Z}/4\mathbb{Z}$:
$a^h = 1 \iff a = 1 \vee (a = 3 \wedge 2 \mid h)$. -/
theorem pow_eq_one_iff_dyadic_r2 {a : ZMod (2 ^ 2)} (ha : a = 1 ∨ a = 3) (h : ℕ) :
    a ^ h = 1 ↔ a = 1 ∨ (a = 3 ∧ 2 ∣ h) := by
  rcases ha with rfl | rfl
  · simp
  · have h3_pow : ∀ k : ℕ, (3 : ZMod (2 ^ 2)) ^ k = if 2 ∣ k then 1 else 3 := by
      intro k
      induction k with
      | zero => simp
      | succ n ih =>
        rw [pow_succ 3 n, ih]
        split_ifs with h1 h2
        · omega
        · decide
        · decide
        · omega
    rw [h3_pow]
    split_ifs with hd
    · simp [hd]
    · simp only [hd, and_false, or_false]

private lemma two_mul_choose_two_add_self (h : ℕ) :
    (h : ZMod (2 ^ 2)) + 2 * (Nat.choose h 2 : ZMod (2 ^ 2)) = (h : ZMod (2 ^ 2)) ^ 2 := by
  have hnat : h + 2 * Nat.choose h 2 = h ^ 2 := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self h).two_dvd]
    rcases Nat.eq_zero_or_pos h with rfl | hh
    · rfl
    · zify [hh]; ring
  have hcast := congrArg (fun n : ℕ ↦ (n : ZMod (2 ^ 2))) hnat
  push_cast at hcast
  exact hcast

private lemma three_pow_eq_one_add_two_mul (j : ℕ) :
    (3 : ZMod (2 ^ 2)) ^ j = 1 + 2 * (j : ZMod (2 ^ 2)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ 3 j, ih, Nat.cast_add, Nat.cast_one]
    have h4 : (4 : ZMod (2 ^ 2)) = 0 := by decide
    have h2 : (3 : ZMod (2 ^ 2)) = 1 + 2 := by decide
    calc (1 + 2 * (j : ZMod (2 ^ 2))) * 3
        = (1 + 2 * (j : ZMod (2 ^ 2))) * (1 + 2) := by rw [h2]
      _ = 1 + 2 * ((j : ZMod (2 ^ 2)) + 1) + 4 * (j : ZMod (2 ^ 2)) := by ring
      _ = 1 + 2 * ((j : ZMod (2 ^ 2)) + 1) := by rw [h4]; ring

private lemma sum_range_id_zmod (h : ℕ) :
    ∑ j ∈ Finset.range h, (j : ZMod (2 ^ 2)) = (Nat.choose h 2 : ZMod (2 ^ 2)) := by
  rw [← Nat.cast_sum]
  congr 1
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- Formula `(pepe4'')` for $(a, b) = (1, 0)$ in $\mathbb{Z}/4\mathbb{Z}$:
$f_{\mathfrak{f}_0}(h, l) = \mathfrak{f}_0 h l$. -/
theorem fCocycleZp_dyadic_r2_1_0 {η : ℕ} (f₀ : ZMod (2 ^ 2)) (h l : ZMod (2 ^ η)) :
    fCocycleZp 2 η 2 1 0 f₀ h l =
      f₀ * (h.val : ZMod (2 ^ 2)) * (l.val : ZMod (2 ^ 2)) := by
  rw [fCocycleZp_apply, (remark_reducciones_a_eq_one (p := 2) (η := η) (r := 2) 0 f₀ 0 h l).2]
  ring

/-- Formula `(pepe4'')` for $(a, b) = (1, 2)$ in $\mathbb{Z}/4\mathbb{Z}$:
$f_{\mathfrak{f}_0}(h, l) = \mathfrak{f}_0 h^2 l$. -/
theorem fCocycleZp_dyadic_r2_1_2 {η : ℕ} (f₀ : ZMod (2 ^ 2)) (h l : ZMod (2 ^ η)) :
    fCocycleZp 2 η 2 1 2 f₀ h l =
      f₀ * (h.val : ZMod (2 ^ 2)) ^ 2 * (l.val : ZMod (2 ^ 2)) := by
  rw [fCocycleZp_apply, (remark_reducciones_a_eq_one (p := 2) (η := η) (r := 2) 2 f₀ 0 h l).2,
    ← two_mul_choose_two_add_self h.val]
  ring

private lemma fCocycleZp_dyadic_r2_three {η : ℕ} (b f₀ : ZMod (2 ^ 2)) (hb : 2 * b = 0)
    (h l : ZMod (2 ^ η)) :
    fCocycleZp 2 η 2 3 b f₀ h l =
      f₀ * ((h.val : ZMod (2 ^ 2)) ^ 2 + b * (Nat.choose h.val 2 : ZMod (2 ^ 2))) *
        (l.val : ZMod (2 ^ 2)) := by
  rw [fCocycleZp_apply, fCocycle_apply]
  have hraw : ∑ j ∈ Finset.range h.val, l.val • ((mulEnd (3 : ZMod (2 ^ 2))) ^ (h.val - j - 1)) f₀ +
      ∑ j ∈ Finset.Ico 1 h.val, (j * l.val) • mulEnd b (((mulEnd (3 : ZMod (2 ^ 2))) ^ j) f₀) =
      (∑ j ∈ Finset.range h.val, (3 : ZMod (2 ^ 2)) ^ j * f₀ * (l.val : ZMod (2 ^ 2))) +
        (∑ j ∈ Finset.range h.val,
          (j : ZMod (2 ^ 2)) * b * (3 : ZMod (2 ^ 2)) ^ j * f₀ * (l.val : ZMod (2 ^ 2))) := by
    rw [← cocycle_raw_sum_eq (3 : ZMod (2 ^ 2)) b f₀ h.val l.val]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mulEnd_pow, mulEnd_apply, nsmul_eq_mul, Nat.sub_right_comm]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mulEnd_pow, mulEnd_apply, mulEnd_apply, nsmul_eq_mul, Nat.cast_mul]
  rw [hraw]
  have hs1 : ∑ j ∈ Finset.range h.val, (3 : ZMod (2 ^ 2)) ^ j * f₀ * (l.val : ZMod (2 ^ 2)) =
      f₀ * (h.val : ZMod (2 ^ 2)) ^ 2 * (l.val : ZMod (2 ^ 2)) := by
    have hsum : ∑ j ∈ Finset.range h.val, (3 : ZMod (2 ^ 2)) ^ j = (h.val : ZMod (2 ^ 2)) ^ 2 := by
      calc ∑ j ∈ Finset.range h.val, (3 : ZMod (2 ^ 2)) ^ j
          = ∑ j ∈ Finset.range h.val, (1 + 2 * (j : ZMod (2 ^ 2))) :=
            Finset.sum_congr rfl fun j _ ↦ three_pow_eq_one_add_two_mul j
        _ = (h.val : ZMod (2 ^ 2)) + 2 * ∑ j ∈ Finset.range h.val, (j : ZMod (2 ^ 2)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              mul_one, ← Finset.mul_sum]
        _ = (h.val : ZMod (2 ^ 2)) ^ 2 := by
            rw [sum_range_id_zmod, two_mul_choose_two_add_self]
    calc ∑ j ∈ Finset.range h.val, (3 : ZMod (2 ^ 2)) ^ j * f₀ * (l.val : ZMod (2 ^ 2))
        = (∑ j ∈ Finset.range h.val, (3 : ZMod (2 ^ 2)) ^ j) * (f₀ * (l.val : ZMod (2 ^ 2))) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = f₀ * (h.val : ZMod (2 ^ 2)) ^ 2 * (l.val : ZMod (2 ^ 2)) := by rw [hsum]; ring
  have hs2 : ∑ j ∈ Finset.range h.val,
        (j : ZMod (2 ^ 2)) * b * (3 : ZMod (2 ^ 2)) ^ j * f₀ * (l.val : ZMod (2 ^ 2)) =
      f₀ * (b * (Nat.choose h.val 2 : ZMod (2 ^ 2))) * (l.val : ZMod (2 ^ 2)) := by
    have hterm : ∀ j : ℕ, (j : ZMod (2 ^ 2)) * b * (3 : ZMod (2 ^ 2)) ^ j =
        (j : ZMod (2 ^ 2)) * b := fun j ↦ by
        rw [three_pow_eq_one_add_two_mul]
        calc (j : ZMod (2 ^ 2)) * b * (1 + 2 * (j : ZMod (2 ^ 2)))
            = (j : ZMod (2 ^ 2)) * b + (j : ZMod (2 ^ 2)) ^ 2 * (2 * b) := by ring
          _ = (j : ZMod (2 ^ 2)) * b := by rw [hb]; ring
    calc ∑ j ∈ Finset.range h.val,
          (j : ZMod (2 ^ 2)) * b * (3 : ZMod (2 ^ 2)) ^ j * f₀ * (l.val : ZMod (2 ^ 2))
        = (∑ j ∈ Finset.range h.val, (j : ZMod (2 ^ 2))) * (b * f₀ * (l.val : ZMod (2 ^ 2))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hterm j]; ring
      _ = f₀ * (b * (Nat.choose h.val 2 : ZMod (2 ^ 2))) * (l.val : ZMod (2 ^ 2)) := by
          rw [sum_range_id_zmod]; ring
  rw [hs1, hs2]; ring

/-- Formula `(pepe4'')` for $(a, b) = (3, 0)$ in $\mathbb{Z}/4\mathbb{Z}$:
$f_{\mathfrak{f}_0}(h, l) = \mathfrak{f}_0 h^2 l$. -/
theorem fCocycleZp_dyadic_r2_3_0 {η : ℕ} (f₀ : ZMod (2 ^ 2)) (h l : ZMod (2 ^ η)) :
    fCocycleZp 2 η 2 3 0 f₀ h l =
      f₀ * (h.val : ZMod (2 ^ 2)) ^ 2 * (l.val : ZMod (2 ^ 2)) := by
  rw [fCocycleZp_dyadic_r2_three 0 f₀ (by decide)]; ring

/-- Formula `(pepe4'')` for $(a, b) = (3, 2)$ in $\mathbb{Z}/4\mathbb{Z}$:
$f_{\mathfrak{f}_0}(h, l) = \mathfrak{f}_0 h l$. -/
theorem fCocycleZp_dyadic_r2_3_2 {η : ℕ} (f₀ : ZMod (2 ^ 2)) (h l : ZMod (2 ^ η)) :
    fCocycleZp 2 η 2 3 2 f₀ h l =
      f₀ * (h.val : ZMod (2 ^ 2)) * (l.val : ZMod (2 ^ 2)) := by
  rw [fCocycleZp_dyadic_r2_three 2 f₀ (by decide), ← two_mul_choose_two_add_self h.val]
  have h4 : (4 : ZMod (2 ^ 2)) = 0 := by decide
  calc f₀ * ((h.val : ZMod (2 ^ 2)) + 2 * (Nat.choose h.val 2 : ZMod (2 ^ 2)) +
          2 * (Nat.choose h.val 2 : ZMod (2 ^ 2))) * (l.val : ZMod (2 ^ 2))
      = f₀ * (h.val : ZMod (2 ^ 2)) * (l.val : ZMod (2 ^ 2)) +
          4 * (f₀ * (Nat.choose h.val 2 : ZMod (2 ^ 2)) * (l.val : ZMod (2 ^ 2))) := by ring
    _ = f₀ * (h.val : ZMod (2 ^ 2)) * (l.val : ZMod (2 ^ 2)) := by rw [h4]; ring

/-- Parameter range `(2pepe4'')` from Theorem `\label{prop 4.10}` when $p = 2, r = 2$:
$\mathfrak{f}_0 \in \{0, 1, 2, 3\}$ for $(a, b) \in \{(1, 0), (3, 2)\}$, and
$\mathfrak{f}_0 \in \{0, 1\}$ for $(a, b) \in \{(1, 2), (3, 0)\}$. -/
theorem f₀_mem_dyadic_r2_of_mem_paramSet21 {a b γ f₀ : ZMod (2 ^ 2)}
    (hx : (γ, f₀) ∈ paramSet21 2 2 a b) :
    (((a = 1 ∧ b = 0) ∨ (a = 3 ∧ b = 2)) → f₀ ∈ ({0, 1, 2, 3} : Set (ZMod (2 ^ 2)))) ∧
    (((a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 0)) → f₀ ∈ ({0, 1} : Set (ZMod (2 ^ 2)))) := by
  obtain ⟨z₁, z₂, _, hz₂, hpair⟩ := mem_paramSet21_iff.mp hx
  have hf₀ : f₀ = (z₂ : ZMod (2 ^ 2)) := congrArg Prod.snd hpair
  refine ⟨fun _ ↦ ?_, fun hab ↦ ?_⟩
  · rcases zmod4_cases f₀ with rfl | rfl | rfl | rfl <;> simp
  · have hq : qParam 2 2 a b = 1 := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [qParam_def, show (2 : ZMod (2 ^ 2)) * 1 + 1 - 1 = (2 : ZMod (2 ^ 2)) ^ 1 *
          ((1 : (ZMod (2 ^ 2))ˣ) : ZMod (2 ^ 2)) by decide]
        exact ZMod.pVal_pow_mul_unit (by decide) (by omega) 1
      · rw [qParam_def, show (0 : ZMod (2 ^ 2)) * 3 + 3 - 1 = (2 : ZMod (2 ^ 2)) ^ 1 *
          ((1 : (ZMod (2 ^ 2))ˣ) : ZMod (2 ^ 2)) by decide]
        exact ZMod.pVal_pow_mul_unit (by decide) (by omega) 1
    rw [hq, pow_one] at hz₂
    subst hf₀
    interval_cases z₂ <;> simp

/-- Subset $\mathfrak{A} \subseteq \mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/2^\eta\mathbb{Z}$
appearing in Remark `\label{caso 1 p=2}`:
$(y, h) \in \mathfrak{A} \iff (y \in \{0, 2\} \wedge 4 \mid h) \vee
(y \in \{1, 3\} \wedge h \equiv 2 \pmod{4})$. -/
def setA21 (η : ℕ) : Set (ZMod 4 × ZMod (2 ^ η)) :=
  { p | (p.1 ∈ ({0, 2} : Set (ZMod 4)) ∧ 4 ∣ p.2.val) ∨
        (p.1 ∈ ({1, 3} : Set (ZMod 4)) ∧ p.2.val % 4 = 2) }

/-- Definitional unfolding of `setA21`. -/
theorem setA21_def (η : ℕ) :
    setA21 η =
      { p | (p.1 ∈ ({0, 2} : Set (ZMod 4)) ∧ 4 ∣ p.2.val) ∨
            (p.1 ∈ ({1, 3} : Set (ZMod 4)) ∧ p.2.val % 4 = 2) } := by rfl

/-- Membership characterization for `setA21`. -/
@[simp, grind =]
theorem mem_setA21_iff {η : ℕ} {y : ZMod 4} {h : ZMod (2 ^ η)} :
    (y, h) ∈ setA21 η ↔
      (y ∈ ({0, 2} : Set (ZMod 4)) ∧ 4 ∣ h.val) ∨
      (y ∈ ({1, 3} : Set (ZMod 4)) ∧ h.val % 4 = 2) := by rfl

/-- Modular arithmetic characterization of `setA21`:
$(y, h) \in \mathfrak{A} \iff 2 y = (h.\mathrm{val} : \mathbb{Z}/4\mathbb{Z})$. -/
theorem mem_setA21_iff_two_mul {η : ℕ} (y : ZMod 4) (h : ZMod (2 ^ η)) :
    (y, h) ∈ setA21 η ↔ 2 * y = (h.val : ZMod 4) := by
  have hcast : (h.val : ZMod 4) = ((h.val % 4 : ℕ) : ZMod 4) := by
    rw [ZMod.natCast_mod]
  have hmod_lt : h.val % 4 < 4 := Nat.mod_lt _ (by decide)
  rw [mem_setA21_iff, hcast, Nat.dvd_iff_mod_eq_zero]
  set m := h.val % 4
  rcases zmod4_cases' y with rfl | rfl | rfl | rfl <;> interval_cases m <;> decide

/-! ### Private mod-4 reduction helpers for $p = 2, r = 2$ -/

private lemma val_one_two_pow {η : ℕ} (hη : 2 ≤ η) : (1 : ZMod (2 ^ η)).val = 1 :=
  have : Fact (1 < 2 ^ η) := ⟨one_lt_pow₀ (by decide) (by omega)⟩
  ZMod.val_one (2 ^ η)

private lemma two_dvd_val_iff_zmod4 {η : ℕ} (h : ZMod (2 ^ η)) :
    2 ∣ h.val ↔ 2 * (h.val : ZMod 4) = 0 := by
  have hcast : (h.val : ZMod 4) = ((h.val % 4 : ℕ) : ZMod 4) := by rw [ZMod.natCast_mod]
  have hlt : h.val % 4 < 4 := Nat.mod_lt _ (by decide)
  have h2 : 2 ∣ h.val ↔ 2 ∣ h.val % 4 := (Nat.dvd_mod_iff (by decide : 2 ∣ 4)).symm
  rw [h2, hcast]
  set m := h.val % 4
  interval_cases m <;> decide

private lemma four_dvd_val_iff_zmod4 {η : ℕ} (h : ZMod (2 ^ η)) :
    4 ∣ h.val ↔ (h.val : ZMod 4) = 0 :=
  (ZMod.natCast_eq_zero_iff h.val 4).symm

private lemma two_dvd_y_val_iff_zmod4 (y : ZMod 4) : 2 ∣ y.val ↔ 2 * y = 0 := by
  rcases zmod4_cases' y with rfl | rfl | rfl | rfl <;> decide

private lemma forall_l_cast4_iff {η : ℕ} (hη : 2 ≤ η) (P : ZMod 4 → Prop) :
    (∀ l : ZMod (2 ^ η), P (l.val : ZMod 4)) ↔ ∀ l₄ : ZMod 4, P l₄ := by
  have h4le : 4 ≤ 2 ^ η := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ η := Nat.pow_le_pow_right (by decide) hη
  have : NeZero (2 ^ η) := ⟨by omega⟩
  constructor
  · intro h l₄
    have hval : ((l₄.val : ZMod (2 ^ η)).val : ZMod 4) = l₄ := by
      rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le l₄.val_lt h4le), ZMod.natCast_zmod_val]
    simpa only [hval] using h (l₄.val : ZMod (2 ^ η))
  · intro h l; exact h (l.val : ZMod 4)

private lemma three_pow_val_eq_zmod4 {η : ℕ} (l : ZMod (2 ^ η)) :
    (3 : ZMod 4) ^ l.val = (3 : ZMod 4) ^ (l.val : ZMod 4).val := by
  rw [ZMod.val_natCast, three_pow_eq_one_add_two_mul, three_pow_eq_one_add_two_mul,
    ZMod.natCast_mod]

/-! ### Part 3: Exact repaired socle classification for 12 $(f_0, a, b)$ triples ($p = 2, r = 2$) -/

/-- Socle for $(f_0, a, b) = (0, 1, 0)$: all of $E$. -/
theorem mem_socle_dyadic_r2_0_1_0 {η : ℕ} (hη : 2 ≤ η) {γ : ZMod (2 ^ 2)}
    (hadm : IsAdmissiblePrimePowerPair 2 η 2 1 0)
    (hker : (γ, (0 : ZMod (2 ^ 2))) ∈ (T1Zp 2 η 2 1).ker ⊓ (T2Zp 2 η 2 1 0).ker)
    (y : ZMod (2 ^ 2)) (h : ZMod (2 ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.socle (ExtCycleSet 2 η 2 1 0 γ 0 hadm hker) ↔ True := by
  rw [mem_socle_extCycleSet_iff_one hadm hker (by omega), fCocycleZp_dyadic_r2_1_0]; simp

/-- Socle for $(f_0, a, b) = (1, 1, 0)$: $\{y + w_h : 4 \mid h\}$. -/
theorem mem_socle_dyadic_r2_1_1_0 {η : ℕ} (hη : 2 ≤ η) {γ : ZMod (2 ^ 2)}
    (hadm : IsAdmissiblePrimePowerPair 2 η 2 1 0)
    (hker : (γ, (1 : ZMod (2 ^ 2))) ∈ (T1Zp 2 η 2 1).ker ⊓ (T2Zp 2 η 2 1 0).ker)
    (y : ZMod (2 ^ 2)) (h : ZMod (2 ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.socle (ExtCycleSet 2 η 2 1 0 γ 1 hadm hker) ↔
      4 ∣ h.val := by
  rw [mem_socle_extCycleSet_iff_one hadm hker (by omega), fCocycleZp_dyadic_r2_1_0,
    val_one_two_pow hη, four_dvd_val_iff_zmod4]
  simp

/-- Socle for $(f_0, a, b) = (2, 1, 0)$: $\{y + w_h : 2 \mid h\}$. -/
theorem mem_socle_dyadic_r2_2_1_0 {η : ℕ} (hη : 2 ≤ η) {γ : ZMod (2 ^ 2)}
    (hadm : IsAdmissiblePrimePowerPair 2 η 2 1 0)
    (hker : (γ, (2 : ZMod (2 ^ 2))) ∈ (T1Zp 2 η 2 1).ker ⊓ (T2Zp 2 η 2 1 0).ker)
    (y : ZMod (2 ^ 2)) (h : ZMod (2 ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.socle (ExtCycleSet 2 η 2 1 0 γ 2 hadm hker) ↔
      2 ∣ h.val := by
  rw [mem_socle_extCycleSet_iff_one hadm hker (by omega), fCocycleZp_dyadic_r2_1_0,
    val_one_two_pow hη, two_dvd_val_iff_zmod4]
  simp

/-- Repaired socle for $(f_0, a, b) = (3, 1, 0)$: $\{y + w_h : 4 \mid h\}$
(repairing the source paper's $\{2 \mid h\}$ in `(3pepe4'')`). -/
theorem mem_socle_dyadic_r2_3_1_0 {η : ℕ} (hη : 2 ≤ η) {γ : ZMod (2 ^ 2)}
    (hadm : IsAdmissiblePrimePowerPair 2 η 2 1 0)
    (hker : (γ, (3 : ZMod (2 ^ 2))) ∈ (T1Zp 2 η 2 1).ker ⊓ (T2Zp 2 η 2 1 0).ker)
    (y : ZMod (2 ^ 2)) (h : ZMod (2 ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.socle (ExtCycleSet 2 η 2 1 0 γ 3 hadm hker) ↔
      4 ∣ h.val := by
  rw [mem_socle_extCycleSet_iff_one hadm hker (by omega), fCocycleZp_dyadic_r2_1_0,
    val_one_two_pow hη, four_dvd_val_iff_zmod4]
  simp only [one_pow, Nat.cast_one, mul_one, neg_zero, zero_mul, true_and]
  generalize (h.val : ZMod 4) = h₄
  rcases zmod4_cases' h₄ with rfl | rfl | rfl | rfl <;> decide

/-- Socle for $(f_0, a, b) = (0, 1, 2)$: $\{y + w_h : 2 \mid y\}$. -/
theorem mem_socle_dyadic_r2_0_1_2 {η : ℕ} (hη : 2 ≤ η) {γ : ZMod (2 ^ 2)}
    (hadm : IsAdmissiblePrimePowerPair 2 η 2 1 2)
    (hker : (γ, (0 : ZMod (2 ^ 2))) ∈ (T1Zp 2 η 2 1).ker ⊓ (T2Zp 2 η 2 1 2).ker)
    (y : ZMod (2 ^ 2)) (h : ZMod (2 ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.socle (ExtCycleSet 2 η 2 1 2 γ 0 hadm hker) ↔
      2 ∣ y.val := by
  rw [mem_socle_extCycleSet_iff_one hadm hker (by omega), fCocycleZp_dyadic_r2_1_2,
    two_dvd_y_val_iff_zmod4]
  simp only [one_pow, zero_mul, true_and]
  rcases zmod4_cases' y with rfl | rfl | rfl | rfl <;> decide

/-- Socle for $(f_0, a, b) = (1, 1, 2)$: $\{y + w_h : 2 \mid y \wedge 2 \mid h\}$. -/
theorem mem_socle_dyadic_r2_1_1_2 {η : ℕ} (hη : 2 ≤ η) {γ : ZMod (2 ^ 2)}
    (hadm : IsAdmissiblePrimePowerPair 2 η 2 1 2)
    (hker : (γ, (1 : ZMod (2 ^ 2))) ∈ (T1Zp 2 η 2 1).ker ⊓ (T2Zp 2 η 2 1 2).ker)
    (y : ZMod (2 ^ 2)) (h : ZMod (2 ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.socle (ExtCycleSet 2 η 2 1 2 γ 1 hadm hker) ↔
      2 ∣ y.val ∧ 2 ∣ h.val := by
  rw [mem_socle_extCycleSet_iff_one hadm hker (by omega), fCocycleZp_dyadic_r2_1_2,
    val_one_two_pow hη, two_dvd_y_val_iff_zmod4, two_dvd_val_iff_zmod4]
  simp only [one_pow, Nat.cast_one, one_mul, mul_one, true_and]
  generalize (h.val : ZMod 4) = h₄
  rcases zmod4_cases' y with rfl | rfl | rfl | rfl <;>
    rcases zmod4_cases' h₄ with rfl | rfl | rfl | rfl <;> decide

/-- Socle for $(f_0, a, b) = (0, 3, 0)$: $\{y + w_h : 2 \mid h\}$. -/
theorem mem_socle_dyadic_r2_0_3_0 {η : ℕ} (hη : 2 ≤ η) {γ : ZMod (2 ^ 2)}
    (hadm : IsAdmissiblePrimePowerPair 2 η 2 3 0)
    (hker : (γ, (0 : ZMod (2 ^ 2))) ∈ (T1Zp 2 η 2 3).ker ⊓ (T2Zp 2 η 2 3 0).ker)
    (y : ZMod (2 ^ 2)) (h : ZMod (2 ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.socle (ExtCycleSet 2 η 2 3 0 γ 0 hadm hker) ↔
      2 ∣ h.val := by
  rw [mem_socle_extCycleSet_iff_one hadm hker (by omega),
    pow_eq_one_iff_dyadic_r2 (Or.inr rfl), fCocycleZp_dyadic_r2_3_0]
  simp only [zero_mul, neg_zero, and_true]
  simp [show (3 : ZMod 4) ≠ 1 by decide]

/-- Socle for $(f_0, a, b) = (1, 3, 0)$: $\{y + w_h : 2 \mid h\}$. -/
theorem mem_socle_dyadic_r2_1_3_0 {η : ℕ} (hη : 2 ≤ η) {γ : ZMod (2 ^ 2)}
    (hadm : IsAdmissiblePrimePowerPair 2 η 2 3 0)
    (hker : (γ, (1 : ZMod (2 ^ 2))) ∈ (T1Zp 2 η 2 3).ker ⊓ (T2Zp 2 η 2 3 0).ker)
    (y : ZMod (2 ^ 2)) (h : ZMod (2 ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.socle (ExtCycleSet 2 η 2 3 0 γ 1 hadm hker) ↔
      2 ∣ h.val := by
  rw [mem_socle_extCycleSet_iff_one hadm hker (by omega),
    pow_eq_one_iff_dyadic_r2 (Or.inr rfl), fCocycleZp_dyadic_r2_3_0, val_one_two_pow hη,
    two_dvd_val_iff_zmod4]
  simp only [Nat.cast_one, one_mul, mul_one, neg_zero, zero_mul]
  have h31 : (3 : ZMod 4) ≠ 1 := by decide
  simp only [h31, false_or, true_and]
  generalize (h.val : ZMod 4) = h₄
  rcases zmod4_cases' h₄ with rfl | rfl | rfl | rfl <;> decide

/-- Socle for $(f_0, a, b) = (0, 3, 2)$: $\{y + w_h : 2 \mid y \wedge 2 \mid h\}$. -/
theorem mem_socle_dyadic_r2_0_3_2 {η : ℕ} (hη : 2 ≤ η) {γ : ZMod (2 ^ 2)}
    (hadm : IsAdmissiblePrimePowerPair 2 η 2 3 2)
    (hker : (γ, (0 : ZMod (2 ^ 2))) ∈ (T1Zp 2 η 2 3).ker ⊓ (T2Zp 2 η 2 3 2).ker)
    (y : ZMod (2 ^ 2)) (h : ZMod (2 ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.socle (ExtCycleSet 2 η 2 3 2 γ 0 hadm hker) ↔
      2 ∣ y.val ∧ 2 ∣ h.val := by
  rw [mem_socle_extCycleSet_iff_one hadm hker (by omega),
    pow_eq_one_iff_dyadic_r2 (Or.inr rfl), fCocycleZp_dyadic_r2_3_2,
    two_dvd_y_val_iff_zmod4, two_dvd_val_iff_zmod4]
  have h31 : (3 : ZMod 4) ≠ 1 := by decide
  simp only [h31, false_or, true_and, zero_mul]
  generalize (h.val : ZMod 4) = h₄
  rcases zmod4_cases' y with rfl | rfl | rfl | rfl <;>
    rcases zmod4_cases' h₄ with rfl | rfl | rfl | rfl <;> decide

/-- Socle for $(f_0, a, b) = (1, 3, 2)$: $\{y + w_h : (y, h) \in \mathfrak{A}\}$. -/
theorem mem_socle_dyadic_r2_1_3_2 {η : ℕ} (hη : 2 ≤ η) {γ : ZMod (2 ^ 2)}
    (hadm : IsAdmissiblePrimePowerPair 2 η 2 3 2)
    (hker : (γ, (1 : ZMod (2 ^ 2))) ∈ (T1Zp 2 η 2 3).ker ⊓ (T2Zp 2 η 2 3 2).ker)
    (y : ZMod (2 ^ 2)) (h : ZMod (2 ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.socle (ExtCycleSet 2 η 2 3 2 γ 1 hadm hker) ↔
      (y, h) ∈ setA21 η := by
  rw [mem_socle_extCycleSet_iff_one hadm hker (by omega),
    pow_eq_one_iff_dyadic_r2 (Or.inr rfl), fCocycleZp_dyadic_r2_3_2, val_one_two_pow hη,
    two_dvd_val_iff_zmod4, mem_setA21_iff_two_mul]
  have h31 : (3 : ZMod 4) ≠ 1 := by decide
  simp only [h31, false_or, true_and, Nat.cast_one, one_mul, mul_one]
  generalize (h.val : ZMod 4) = h₄
  rcases zmod4_cases' y with rfl | rfl | rfl | rfl <;>
    rcases zmod4_cases' h₄ with rfl | rfl | rfl | rfl <;> decide

/-- Repaired socle for $(f_0, a, b) = (2, 3, 2)$: $\{y + w_h : 2 \mid y \wedge 2 \mid h\}$
(repairing the source paper's $\{2 \mid y\}$ in `(3pepe4'')`). -/
theorem mem_socle_dyadic_r2_2_3_2 {η : ℕ} (hη : 2 ≤ η) {γ : ZMod (2 ^ 2)}
    (hadm : IsAdmissiblePrimePowerPair 2 η 2 3 2)
    (hker : (γ, (2 : ZMod (2 ^ 2))) ∈ (T1Zp 2 η 2 3).ker ⊓ (T2Zp 2 η 2 3 2).ker)
    (y : ZMod (2 ^ 2)) (h : ZMod (2 ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.socle (ExtCycleSet 2 η 2 3 2 γ 2 hadm hker) ↔
      2 ∣ y.val ∧ 2 ∣ h.val := by
  rw [mem_socle_extCycleSet_iff_one hadm hker (by omega),
    pow_eq_one_iff_dyadic_r2 (Or.inr rfl), fCocycleZp_dyadic_r2_3_2, val_one_two_pow hη,
    two_dvd_y_val_iff_zmod4, two_dvd_val_iff_zmod4]
  have h31 : (3 : ZMod 4) ≠ 1 := by decide
  simp only [h31, false_or, true_and, Nat.cast_one, mul_one]
  generalize (h.val : ZMod 4) = h₄
  rcases zmod4_cases' y with rfl | rfl | rfl | rfl <;>
    rcases zmod4_cases' h₄ with rfl | rfl | rfl | rfl <;> decide

/-- Socle for $(f_0, a, b) = (3, 3, 2)$: $\{y + w_h : (y, h) \in \mathfrak{A}\}$. -/
theorem mem_socle_dyadic_r2_3_3_2 {η : ℕ} (hη : 2 ≤ η) {γ : ZMod (2 ^ 2)}
    (hadm : IsAdmissiblePrimePowerPair 2 η 2 3 2)
    (hker : (γ, (3 : ZMod (2 ^ 2))) ∈ (T1Zp 2 η 2 3).ker ⊓ (T2Zp 2 η 2 3 2).ker)
    (y : ZMod (2 ^ 2)) (h : ZMod (2 ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.socle (ExtCycleSet 2 η 2 3 2 γ 3 hadm hker) ↔
      (y, h) ∈ setA21 η := by
  rw [mem_socle_extCycleSet_iff_one hadm hker (by omega),
    pow_eq_one_iff_dyadic_r2 (Or.inr rfl), fCocycleZp_dyadic_r2_3_2, val_one_two_pow hη,
    two_dvd_val_iff_zmod4, mem_setA21_iff_two_mul]
  have h31 : (3 : ZMod 4) ≠ 1 := by decide
  simp only [h31, false_or, true_and, Nat.cast_one, mul_one]
  generalize (h.val : ZMod 4) = h₄
  rcases zmod4_cases' y with rfl | rfl | rfl | rfl <;>
    rcases zmod4_cases' h₄ with rfl | rfl | rfl | rfl <;> decide

/-- Unified repaired socle classification across all $12$ parameter triples $(f_0, a, b)$ for
$p = 2, r = 2, \eta \ge 2$. -/
theorem mem_socle_dyadic_r2_classification {η : ℕ} (hη : 2 ≤ η) {a b γ f₀ : ZMod (2 ^ 2)}
    (hadm : IsAdmissiblePrimePowerPair 2 η 2 a b)
    (hker : (γ, f₀) ∈ (T1Zp 2 η 2 a).ker ⊓ (T2Zp 2 η 2 a b).ker)
    (hparam : (γ, f₀) ∈ paramSet21 2 2 a b) (y : ZMod (2 ^ 2)) (h : ZMod (2 ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.socle (ExtCycleSet 2 η 2 a b γ f₀ hadm hker) ↔
      if (f₀, a, b) = (0, 1, 0) then True
      else if (f₀, a, b) = (1, 1, 0) ∨ (f₀, a, b) = (3, 1, 0) then 4 ∣ h.val
      else if (f₀, a, b) = (2, 1, 0) ∨ (f₀, a, b) = (0, 3, 0) ∨ (f₀, a, b) = (1, 3, 0) then
        2 ∣ h.val
      else if (f₀, a, b) = (0, 1, 2) then 2 ∣ y.val
      else if (f₀, a, b) = (1, 1, 2) ∨ (f₀, a, b) = (0, 3, 2) ∨ (f₀, a, b) = (2, 3, 2) then
        2 ∣ y.val ∧ 2 ∣ h.val
      else (y, h) ∈ setA21 η := by
  obtain ⟨ha, hb⟩ := admissible_dyadic_r2 hη hadm
  have hf := f₀_mem_dyadic_r2_of_mem_paramSet21 hparam
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rcases zmod4_cases f₀ with rfl | rfl | rfl | rfl
    · simpa [show ((0 : ZMod 4), (1 : ZMod 4), (0 : ZMod 4)) = (0, 1, 0) from rfl] using
        mem_socle_dyadic_r2_0_1_0 hη hadm hker y h
    · simpa [show ((1 : ZMod 4), (1 : ZMod 4), (0 : ZMod 4)) ≠ (0, 1, 0) by decide] using
        mem_socle_dyadic_r2_1_1_0 hη hadm hker y h
    · simpa [show ((2 : ZMod 4), (1 : ZMod 4), (0 : ZMod 4)) ≠ (0, 1, 0) by decide,
        show ((2 : ZMod 4), (1 : ZMod 4), (0 : ZMod 4)) ≠ (1, 1, 0) by decide,
        show ((2 : ZMod 4), (1 : ZMod 4), (0 : ZMod 4)) ≠ (3, 1, 0) by decide] using
        mem_socle_dyadic_r2_2_1_0 hη hadm hker y h
    · simpa [show ((3 : ZMod 4), (1 : ZMod 4), (0 : ZMod 4)) ≠ (0, 1, 0) by decide] using
        mem_socle_dyadic_r2_3_1_0 hη hadm hker y h
  · have hf' := hf.2 (Or.inl ⟨rfl, rfl⟩)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf'
    rcases hf' with rfl | rfl
    · simpa [show ((0 : ZMod 4), (1 : ZMod 4), (2 : ZMod 4)) ≠ (0, 1, 0) by decide,
        show ((0 : ZMod 4), (1 : ZMod 4), (2 : ZMod 4)) ≠ (1, 1, 0) by decide,
        show ((0 : ZMod 4), (1 : ZMod 4), (2 : ZMod 4)) ≠ (3, 1, 0) by decide,
        show ((0 : ZMod 4), (1 : ZMod 4), (2 : ZMod 4)) ≠ (2, 1, 0) by decide,
        show ((0 : ZMod 4), (1 : ZMod 4), (2 : ZMod 4)) ≠ (0, 3, 0) by decide,
        show ((0 : ZMod 4), (1 : ZMod 4), (2 : ZMod 4)) ≠ (1, 3, 0) by decide] using
        mem_socle_dyadic_r2_0_1_2 hη hadm hker y h
    · simpa [show ((1 : ZMod 4), (1 : ZMod 4), (2 : ZMod 4)) ≠ (0, 1, 0) by decide,
        show ((1 : ZMod 4), (1 : ZMod 4), (2 : ZMod 4)) ≠ (1, 1, 0) by decide,
        show ((1 : ZMod 4), (1 : ZMod 4), (2 : ZMod 4)) ≠ (3, 1, 0) by decide,
        show ((1 : ZMod 4), (1 : ZMod 4), (2 : ZMod 4)) ≠ (2, 1, 0) by decide,
        show ((1 : ZMod 4), (1 : ZMod 4), (2 : ZMod 4)) ≠ (0, 3, 0) by decide,
        show ((1 : ZMod 4), (1 : ZMod 4), (2 : ZMod 4)) ≠ (1, 3, 0) by decide,
        show ((1 : ZMod 4), (1 : ZMod 4), (2 : ZMod 4)) ≠ (0, 1, 2) by decide] using
        mem_socle_dyadic_r2_1_1_2 hη hadm hker y h
  · have hf' := hf.2 (Or.inr ⟨rfl, rfl⟩)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf'
    rcases hf' with rfl | rfl
    · simpa [show ((0 : ZMod 4), (3 : ZMod 4), (0 : ZMod 4)) ≠ (0, 1, 0) by decide,
        show ((0 : ZMod 4), (3 : ZMod 4), (0 : ZMod 4)) ≠ (1, 1, 0) by decide,
        show ((0 : ZMod 4), (3 : ZMod 4), (0 : ZMod 4)) ≠ (3, 1, 0) by decide] using
        mem_socle_dyadic_r2_0_3_0 hη hadm hker y h
    · simpa [show ((1 : ZMod 4), (3 : ZMod 4), (0 : ZMod 4)) ≠ (0, 1, 0) by decide,
        show ((1 : ZMod 4), (3 : ZMod 4), (0 : ZMod 4)) ≠ (1, 1, 0) by decide,
        show ((1 : ZMod 4), (3 : ZMod 4), (0 : ZMod 4)) ≠ (3, 1, 0) by decide] using
        mem_socle_dyadic_r2_1_3_0 hη hadm hker y h
  · rcases zmod4_cases f₀ with rfl | rfl | rfl | rfl
    · simpa [show ((0 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (0, 1, 0) by decide,
        show ((0 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (1, 1, 0) by decide,
        show ((0 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (3, 1, 0) by decide,
        show ((0 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (2, 1, 0) by decide,
        show ((0 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (0, 3, 0) by decide,
        show ((0 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (1, 3, 0) by decide,
        show ((0 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (0, 1, 2) by decide] using
        mem_socle_dyadic_r2_0_3_2 hη hadm hker y h
    · simpa [show ((1 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (0, 1, 0) by decide,
        show ((1 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (1, 1, 0) by decide,
        show ((1 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (3, 1, 0) by decide,
        show ((1 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (2, 1, 0) by decide,
        show ((1 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (0, 3, 0) by decide,
        show ((1 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (1, 3, 0) by decide,
        show ((1 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (0, 1, 2) by decide,
        show ((1 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (1, 1, 2) by decide,
        show ((1 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (0, 3, 2) by decide,
        show ((1 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (2, 3, 2) by decide] using
        mem_socle_dyadic_r2_1_3_2 hη hadm hker y h
    · simpa [show ((2 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (0, 1, 0) by decide,
        show ((2 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (1, 1, 0) by decide,
        show ((2 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (3, 1, 0) by decide,
        show ((2 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (2, 1, 0) by decide,
        show ((2 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (0, 3, 0) by decide,
        show ((2 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (1, 3, 0) by decide,
        show ((2 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (0, 1, 2) by decide] using
        mem_socle_dyadic_r2_2_3_2 hη hadm hker y h
    · simpa [show ((3 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (0, 1, 0) by decide,
        show ((3 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (1, 1, 0) by decide,
        show ((3 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (3, 1, 0) by decide,
        show ((3 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (2, 1, 0) by decide,
        show ((3 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (0, 3, 0) by decide,
        show ((3 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (1, 3, 0) by decide,
        show ((3 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (0, 1, 2) by decide,
        show ((3 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (1, 1, 2) by decide,
        show ((3 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (0, 3, 2) by decide,
        show ((3 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (2, 3, 2) by decide] using
        mem_socle_dyadic_r2_3_3_2 hη hadm hker y h

/-! ### Part 4: Repaired center classification for 12 $(f_0, a, b)$ triples ($p = 2, r = 2$) -/

/-- Center for $(f_0, a, b) = (0, 1, 0)$: all of $E$. -/
theorem mem_center_dyadic_r2_0_1_0 {η : ℕ} (hη : 2 ≤ η) {γ : ZMod (2 ^ 2)}
    (hadm : IsAdmissiblePrimePowerPair 2 η 2 1 0)
    (hker : (γ, (0 : ZMod (2 ^ 2))) ∈ (T1Zp 2 η 2 1).ker ⊓ (T2Zp 2 η 2 1 0).ker)
    (y : ZMod (2 ^ 2)) (h : ZMod (2 ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.center (ExtCycleSet 2 η 2 1 0 γ 0 hadm hker) ↔
      True := by
  rw [mem_center_extCycleSet_iff, mem_socle_dyadic_r2_0_1_0 hη]
  simp only [zero_mul, one_pow, one_mul, fCocycleZp_dyadic_r2_1_0, add_zero, implies_true,
    and_self]

/-- Center for $(f_0, a, b) = (1, 1, 0)$: $\{y + w_h : 4 \mid h\}$. -/
theorem mem_center_dyadic_r2_1_1_0 {η : ℕ} (hη : 2 ≤ η) {γ : ZMod (2 ^ 2)}
    (hadm : IsAdmissiblePrimePowerPair 2 η 2 1 0)
    (hker : (γ, (1 : ZMod (2 ^ 2))) ∈ (T1Zp 2 η 2 1).ker ⊓ (T2Zp 2 η 2 1 0).ker)
    (y : ZMod (2 ^ 2)) (h : ZMod (2 ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.center (ExtCycleSet 2 η 2 1 0 γ 1 hadm hker) ↔
      4 ∣ h.val := by
  rw [mem_center_extCycleSet_iff, mem_socle_dyadic_r2_1_1_0 hη, four_dvd_val_iff_zmod4]
  simp only [zero_mul, one_pow, one_mul, fCocycleZp_dyadic_r2_1_0, true_and]
  rw [forall_l_cast4_iff hη (fun l₄ ↦ y = y + l₄ * (h.val : ZMod 4)), forall_zmod4_iff]
  generalize (h.val : ZMod 4) = h₄
  rcases zmod4_cases' y with rfl | rfl | rfl | rfl <;>
    rcases zmod4_cases' h₄ with rfl | rfl | rfl | rfl <;> decide

/-- Center for $(f_0, a, b) = (2, 1, 0)$: $\{y + w_h : 2 \mid h\}$. -/
theorem mem_center_dyadic_r2_2_1_0 {η : ℕ} (hη : 2 ≤ η) {γ : ZMod (2 ^ 2)}
    (hadm : IsAdmissiblePrimePowerPair 2 η 2 1 0)
    (hker : (γ, (2 : ZMod (2 ^ 2))) ∈ (T1Zp 2 η 2 1).ker ⊓ (T2Zp 2 η 2 1 0).ker)
    (y : ZMod (2 ^ 2)) (h : ZMod (2 ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.center (ExtCycleSet 2 η 2 1 0 γ 2 hadm hker) ↔
      2 ∣ h.val := by
  rw [mem_center_extCycleSet_iff, mem_socle_dyadic_r2_2_1_0 hη, two_dvd_val_iff_zmod4]
  simp only [zero_mul, one_pow, one_mul, fCocycleZp_dyadic_r2_1_0, true_and]
  rw [forall_l_cast4_iff hη (fun l₄ ↦ y = y + 2 * l₄ * (h.val : ZMod 4)), forall_zmod4_iff]
  generalize (h.val : ZMod 4) = h₄
  rcases zmod4_cases' y with rfl | rfl | rfl | rfl <;>
    rcases zmod4_cases' h₄ with rfl | rfl | rfl | rfl <;> decide

/-- Center for $(f_0, a, b) = (3, 1, 0)$: $\{y + w_h : 4 \mid h\}$. -/
theorem mem_center_dyadic_r2_3_1_0 {η : ℕ} (hη : 2 ≤ η) {γ : ZMod (2 ^ 2)}
    (hadm : IsAdmissiblePrimePowerPair 2 η 2 1 0)
    (hker : (γ, (3 : ZMod (2 ^ 2))) ∈ (T1Zp 2 η 2 1).ker ⊓ (T2Zp 2 η 2 1 0).ker)
    (y : ZMod (2 ^ 2)) (h : ZMod (2 ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.center (ExtCycleSet 2 η 2 1 0 γ 3 hadm hker) ↔
      4 ∣ h.val := by
  rw [mem_center_extCycleSet_iff, mem_socle_dyadic_r2_3_1_0 hη, four_dvd_val_iff_zmod4]
  simp only [zero_mul, one_pow, one_mul, fCocycleZp_dyadic_r2_1_0, true_and]
  rw [forall_l_cast4_iff hη (fun l₄ ↦ y = y + 3 * l₄ * (h.val : ZMod 4)), forall_zmod4_iff]
  generalize (h.val : ZMod 4) = h₄
  rcases zmod4_cases' y with rfl | rfl | rfl | rfl <;>
    rcases zmod4_cases' h₄ with rfl | rfl | rfl | rfl <;> decide

/-- Repaired center for $(f_0, a, b) = (0, 1, 2)$: $\{y + w_h : 2 \mid y \wedge 2 \mid h\}$
(repairing the source paper's $\{2 \mid y\}$ in Remark `\label{caso 1 p=2}`). -/
theorem mem_center_dyadic_r2_0_1_2 {η : ℕ} (hη : 2 ≤ η) {γ : ZMod (2 ^ 2)}
    (hadm : IsAdmissiblePrimePowerPair 2 η 2 1 2)
    (hker : (γ, (0 : ZMod (2 ^ 2))) ∈ (T1Zp 2 η 2 1).ker ⊓ (T2Zp 2 η 2 1 2).ker)
    (y : ZMod (2 ^ 2)) (h : ZMod (2 ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.center (ExtCycleSet 2 η 2 1 2 γ 0 hadm hker) ↔
      2 ∣ y.val ∧ 2 ∣ h.val := by
  rw [mem_center_extCycleSet_iff, mem_socle_dyadic_r2_0_1_2 hη, two_dvd_y_val_iff_zmod4,
    two_dvd_val_iff_zmod4]
  simp only [one_pow, one_mul, fCocycleZp_dyadic_r2_1_2, zero_mul, add_zero, implies_true, and_true]

/-- Center for $(f_0, a, b) = (1, 1, 2)$: $\{y + w_h : 2 \mid y \wedge 4 \mid h\}$. -/
theorem mem_center_dyadic_r2_1_1_2 {η : ℕ} (hη : 2 ≤ η) {γ : ZMod (2 ^ 2)}
    (hadm : IsAdmissiblePrimePowerPair 2 η 2 1 2)
    (hker : (γ, (1 : ZMod (2 ^ 2))) ∈ (T1Zp 2 η 2 1).ker ⊓ (T2Zp 2 η 2 1 2).ker)
    (y : ZMod (2 ^ 2)) (h : ZMod (2 ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.center (ExtCycleSet 2 η 2 1 2 γ 1 hadm hker) ↔
      2 ∣ y.val ∧ 4 ∣ h.val := by
  rw [mem_center_extCycleSet_iff, mem_socle_dyadic_r2_1_1_2 hη, two_dvd_y_val_iff_zmod4,
    two_dvd_val_iff_zmod4, four_dvd_val_iff_zmod4]
  simp only [one_pow, one_mul, fCocycleZp_dyadic_r2_1_2]
  rw [forall_l_cast4_iff hη (fun l₄ ↦ y = y + l₄ ^ 2 * (h.val : ZMod 4)), forall_zmod4_iff]
  generalize (h.val : ZMod 4) = h₄
  rcases zmod4_cases' y with rfl | rfl | rfl | rfl <;>
    rcases zmod4_cases' h₄ with rfl | rfl | rfl | rfl <;> decide

/-- Center for $(f_0, a, b) = (0, 3, 0)$: $\{y + w_h : 2 \mid y \wedge 2 \mid h\}$. -/
theorem mem_center_dyadic_r2_0_3_0 {η : ℕ} (hη : 2 ≤ η) {γ : ZMod (2 ^ 2)}
    (hadm : IsAdmissiblePrimePowerPair 2 η 2 3 0)
    (hker : (γ, (0 : ZMod (2 ^ 2))) ∈ (T1Zp 2 η 2 3).ker ⊓ (T2Zp 2 η 2 3 0).ker)
    (y : ZMod (2 ^ 2)) (h : ZMod (2 ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.center (ExtCycleSet 2 η 2 3 0 γ 0 hadm hker) ↔
      2 ∣ y.val ∧ 2 ∣ h.val := by
  rw [mem_center_extCycleSet_iff, mem_socle_dyadic_r2_0_3_0 hη, two_dvd_y_val_iff_zmod4,
    two_dvd_val_iff_zmod4]
  simp only [zero_mul, fCocycleZp_dyadic_r2_3_0, add_zero, true_and]
  have hrew : (∀ l : ZMod (2 ^ η), y = (3 : ZMod 4) ^ l.val * y) ↔
      ∀ l₄ : ZMod 4, y = (3 : ZMod 4) ^ l₄.val * y := by
    simpa only [← three_pow_val_eq_zmod4] using
      forall_l_cast4_iff hη (fun l₄ ↦ y = (3 : ZMod 4) ^ l₄.val * y)
  rw [hrew, forall_zmod4_iff]
  generalize (h.val : ZMod 4) = h₄
  rcases zmod4_cases' y with rfl | rfl | rfl | rfl <;>
    rcases zmod4_cases' h₄ with rfl | rfl | rfl | rfl <;> decide

/-- Center for $(f_0, a, b) = (1, 3, 0)$: $\{y + w_h : (y, h) \in \mathfrak{A}\}$. -/
theorem mem_center_dyadic_r2_1_3_0 {η : ℕ} (hη : 2 ≤ η) {γ : ZMod (2 ^ 2)}
    (hadm : IsAdmissiblePrimePowerPair 2 η 2 3 0)
    (hker : (γ, (1 : ZMod (2 ^ 2))) ∈ (T1Zp 2 η 2 3).ker ⊓ (T2Zp 2 η 2 3 0).ker)
    (y : ZMod (2 ^ 2)) (h : ZMod (2 ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.center (ExtCycleSet 2 η 2 3 0 γ 1 hadm hker) ↔
      (y, h) ∈ setA21 η := by
  rw [mem_center_extCycleSet_iff, mem_socle_dyadic_r2_1_3_0 hη, two_dvd_val_iff_zmod4,
    mem_setA21_iff_two_mul]
  simp only [zero_mul, fCocycleZp_dyadic_r2_3_0, one_mul, true_and]
  have hrew : (∀ l : ZMod (2 ^ η), y = (3 : ZMod 4) ^ l.val * y +
        (l.val : ZMod 4) ^ 2 * (h.val : ZMod 4)) ↔
      ∀ l₄ : ZMod 4, y = (3 : ZMod 4) ^ l₄.val * y + l₄ ^ 2 * (h.val : ZMod 4) := by
    simpa only [← three_pow_val_eq_zmod4] using
      forall_l_cast4_iff hη (fun l₄ ↦ y = (3 : ZMod 4) ^ l₄.val * y + l₄ ^ 2 * (h.val : ZMod 4))
  rw [hrew, forall_zmod4_iff]
  generalize (h.val : ZMod 4) = h₄
  rcases zmod4_cases' y with rfl | rfl | rfl | rfl <;>
    rcases zmod4_cases' h₄ with rfl | rfl | rfl | rfl <;> decide

/-- Center for $(f_0, a, b) = (0, 3, 2)$: $\{y + w_h : 2 \mid y \wedge 2 \mid h\}$. -/
theorem mem_center_dyadic_r2_0_3_2 {η : ℕ} (hη : 2 ≤ η) {γ : ZMod (2 ^ 2)}
    (hadm : IsAdmissiblePrimePowerPair 2 η 2 3 2)
    (hker : (γ, (0 : ZMod (2 ^ 2))) ∈ (T1Zp 2 η 2 3).ker ⊓ (T2Zp 2 η 2 3 2).ker)
    (y : ZMod (2 ^ 2)) (h : ZMod (2 ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.center (ExtCycleSet 2 η 2 3 2 γ 0 hadm hker) ↔
      2 ∣ y.val ∧ 2 ∣ h.val := by
  rw [mem_center_extCycleSet_iff, mem_socle_dyadic_r2_0_3_2 hη, two_dvd_y_val_iff_zmod4,
    two_dvd_val_iff_zmod4]
  simp only [fCocycleZp_dyadic_r2_3_2, zero_mul, add_zero]
  have hrew : (∀ l : ZMod (2 ^ η), y = (3 : ZMod 4) ^ l.val * y) ↔
      ∀ l₄ : ZMod 4, y = (3 : ZMod 4) ^ l₄.val * y := by
    simpa only [← three_pow_val_eq_zmod4] using
      forall_l_cast4_iff hη (fun l₄ ↦ y = (3 : ZMod 4) ^ l₄.val * y)
  rw [hrew, forall_zmod4_iff]
  generalize (h.val : ZMod 4) = h₄
  rcases zmod4_cases' y with rfl | rfl | rfl | rfl <;>
    rcases zmod4_cases' h₄ with rfl | rfl | rfl | rfl <;> decide

/-- Center for $(f_0, a, b) = (1, 3, 2)$: $\{y + w_h : (y, h) \in \mathfrak{A}\}$. -/
theorem mem_center_dyadic_r2_1_3_2 {η : ℕ} (hη : 2 ≤ η) {γ : ZMod (2 ^ 2)}
    (hadm : IsAdmissiblePrimePowerPair 2 η 2 3 2)
    (hker : (γ, (1 : ZMod (2 ^ 2))) ∈ (T1Zp 2 η 2 3).ker ⊓ (T2Zp 2 η 2 3 2).ker)
    (y : ZMod (2 ^ 2)) (h : ZMod (2 ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.center (ExtCycleSet 2 η 2 3 2 γ 1 hadm hker) ↔
      (y, h) ∈ setA21 η := by
  rw [mem_center_extCycleSet_iff, mem_socle_dyadic_r2_1_3_2 hη, mem_setA21_iff_two_mul]
  simp only [fCocycleZp_dyadic_r2_3_2, one_mul]
  have hrew : (∀ l : ZMod (2 ^ η), y = (3 : ZMod 4) ^ l.val * y +
        (l.val : ZMod 4) * (h.val : ZMod 4)) ↔
      ∀ l₄ : ZMod 4, y = (3 : ZMod 4) ^ l₄.val * y + l₄ * (h.val : ZMod 4) := by
    simpa only [← three_pow_val_eq_zmod4] using
      forall_l_cast4_iff hη (fun l₄ ↦ y = (3 : ZMod 4) ^ l₄.val * y + l₄ * (h.val : ZMod 4))
  rw [hrew, forall_zmod4_iff]
  generalize (h.val : ZMod 4) = h₄
  rcases zmod4_cases' y with rfl | rfl | rfl | rfl <;>
    rcases zmod4_cases' h₄ with rfl | rfl | rfl | rfl <;> decide

/-- Center for $(f_0, a, b) = (2, 3, 2)$: $\{y + w_h : 2 \mid y \wedge 2 \mid h\}$. -/
theorem mem_center_dyadic_r2_2_3_2 {η : ℕ} (hη : 2 ≤ η) {γ : ZMod (2 ^ 2)}
    (hadm : IsAdmissiblePrimePowerPair 2 η 2 3 2)
    (hker : (γ, (2 : ZMod (2 ^ 2))) ∈ (T1Zp 2 η 2 3).ker ⊓ (T2Zp 2 η 2 3 2).ker)
    (y : ZMod (2 ^ 2)) (h : ZMod (2 ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.center (ExtCycleSet 2 η 2 3 2 γ 2 hadm hker) ↔
      2 ∣ y.val ∧ 2 ∣ h.val := by
  rw [mem_center_extCycleSet_iff, mem_socle_dyadic_r2_2_3_2 hη, two_dvd_y_val_iff_zmod4,
    two_dvd_val_iff_zmod4]
  simp only [fCocycleZp_dyadic_r2_3_2]
  have hrew : (∀ l : ZMod (2 ^ η), y = (3 : ZMod 4) ^ l.val * y +
        2 * (l.val : ZMod 4) * (h.val : ZMod 4)) ↔
      ∀ l₄ : ZMod 4, y = (3 : ZMod 4) ^ l₄.val * y + 2 * l₄ * (h.val : ZMod 4) := by
    simpa only [← three_pow_val_eq_zmod4] using
      forall_l_cast4_iff hη (fun l₄ ↦ y = (3 : ZMod 4) ^ l₄.val * y + 2 * l₄ * (h.val : ZMod 4))
  rw [hrew, forall_zmod4_iff]
  generalize (h.val : ZMod 4) = h₄
  rcases zmod4_cases' y with rfl | rfl | rfl | rfl <;>
    rcases zmod4_cases' h₄ with rfl | rfl | rfl | rfl <;> decide

/-- Center for $(f_0, a, b) = (3, 3, 2)$: $\{y + w_h : (y, h) \in \mathfrak{A}\}$. -/
theorem mem_center_dyadic_r2_3_3_2 {η : ℕ} (hη : 2 ≤ η) {γ : ZMod (2 ^ 2)}
    (hadm : IsAdmissiblePrimePowerPair 2 η 2 3 2)
    (hker : (γ, (3 : ZMod (2 ^ 2))) ∈ (T1Zp 2 η 2 3).ker ⊓ (T2Zp 2 η 2 3 2).ker)
    (y : ZMod (2 ^ 2)) (h : ZMod (2 ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.center (ExtCycleSet 2 η 2 3 2 γ 3 hadm hker) ↔
      (y, h) ∈ setA21 η := by
  rw [mem_center_extCycleSet_iff, mem_socle_dyadic_r2_3_3_2 hη, mem_setA21_iff_two_mul]
  simp only [fCocycleZp_dyadic_r2_3_2]
  have hrew : (∀ l : ZMod (2 ^ η), y = (3 : ZMod 4) ^ l.val * y +
        3 * (l.val : ZMod 4) * (h.val : ZMod 4)) ↔
      ∀ l₄ : ZMod 4, y = (3 : ZMod 4) ^ l₄.val * y + 3 * l₄ * (h.val : ZMod 4) := by
    simpa only [← three_pow_val_eq_zmod4] using
      forall_l_cast4_iff hη (fun l₄ ↦ y = (3 : ZMod 4) ^ l₄.val * y + 3 * l₄ * (h.val : ZMod 4))
  rw [hrew, forall_zmod4_iff]
  generalize (h.val : ZMod 4) = h₄
  rcases zmod4_cases' y with rfl | rfl | rfl | rfl <;>
    rcases zmod4_cases' h₄ with rfl | rfl | rfl | rfl <;> decide

/-- Unified repaired center classification across all $12$ parameter triples $(f_0, a, b)$ for
$p = 2, r = 2, \eta \ge 2$. -/
theorem mem_center_dyadic_r2_classification {η : ℕ} (hη : 2 ≤ η) {a b γ f₀ : ZMod (2 ^ 2)}
    (hadm : IsAdmissiblePrimePowerPair 2 η 2 a b)
    (hker : (γ, f₀) ∈ (T1Zp 2 η 2 a).ker ⊓ (T2Zp 2 η 2 a b).ker)
    (hparam : (γ, f₀) ∈ paramSet21 2 2 a b) (y : ZMod (2 ^ 2)) (h : ZMod (2 ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.center (ExtCycleSet 2 η 2 a b γ f₀ hadm hker) ↔
      if (f₀, a, b) = (0, 1, 0) then True
      else if (f₀, a, b) = (1, 1, 0) ∨ (f₀, a, b) = (3, 1, 0) then 4 ∣ h.val
      else if (f₀, a, b) = (2, 1, 0) then 2 ∣ h.val
      else if (f₀, a, b) = (0, 1, 2) ∨ (f₀, a, b) = (0, 3, 0) ∨
          (f₀, a, b) = (0, 3, 2) ∨ (f₀, a, b) = (2, 3, 2) then 2 ∣ y.val ∧ 2 ∣ h.val
      else if (f₀, a, b) = (1, 1, 2) then 2 ∣ y.val ∧ 4 ∣ h.val
      else (y, h) ∈ setA21 η := by
  obtain ⟨ha, hb⟩ := admissible_dyadic_r2 hη hadm
  have hf := f₀_mem_dyadic_r2_of_mem_paramSet21 hparam
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rcases zmod4_cases f₀ with rfl | rfl | rfl | rfl
    · simpa [show ((0 : ZMod 4), (1 : ZMod 4), (0 : ZMod 4)) = (0, 1, 0) from rfl] using
        mem_center_dyadic_r2_0_1_0 hη hadm hker y h
    · simpa [show ((1 : ZMod 4), (1 : ZMod 4), (0 : ZMod 4)) ≠ (0, 1, 0) by decide] using
        mem_center_dyadic_r2_1_1_0 hη hadm hker y h
    · simpa [show ((2 : ZMod 4), (1 : ZMod 4), (0 : ZMod 4)) ≠ (0, 1, 0) by decide,
        show ((2 : ZMod 4), (1 : ZMod 4), (0 : ZMod 4)) ≠ (1, 1, 0) by decide,
        show ((2 : ZMod 4), (1 : ZMod 4), (0 : ZMod 4)) ≠ (3, 1, 0) by decide] using
        mem_center_dyadic_r2_2_1_0 hη hadm hker y h
    · simpa [show ((3 : ZMod 4), (1 : ZMod 4), (0 : ZMod 4)) ≠ (0, 1, 0) by decide] using
        mem_center_dyadic_r2_3_1_0 hη hadm hker y h
  · have hf' := hf.2 (Or.inl ⟨rfl, rfl⟩)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf'
    rcases hf' with rfl | rfl
    · simpa [show ((0 : ZMod 4), (1 : ZMod 4), (2 : ZMod 4)) ≠ (0, 1, 0) by decide,
        show ((0 : ZMod 4), (1 : ZMod 4), (2 : ZMod 4)) ≠ (1, 1, 0) by decide,
        show ((0 : ZMod 4), (1 : ZMod 4), (2 : ZMod 4)) ≠ (3, 1, 0) by decide,
        show ((0 : ZMod 4), (1 : ZMod 4), (2 : ZMod 4)) ≠ (2, 1, 0) by decide] using
        mem_center_dyadic_r2_0_1_2 hη hadm hker y h
    · simpa [show ((1 : ZMod 4), (1 : ZMod 4), (2 : ZMod 4)) ≠ (0, 1, 0) by decide,
        show ((1 : ZMod 4), (1 : ZMod 4), (2 : ZMod 4)) ≠ (1, 1, 0) by decide,
        show ((1 : ZMod 4), (1 : ZMod 4), (2 : ZMod 4)) ≠ (3, 1, 0) by decide,
        show ((1 : ZMod 4), (1 : ZMod 4), (2 : ZMod 4)) ≠ (2, 1, 0) by decide,
        show ((1 : ZMod 4), (1 : ZMod 4), (2 : ZMod 4)) ≠ (0, 1, 2) by decide,
        show ((1 : ZMod 4), (1 : ZMod 4), (2 : ZMod 4)) ≠ (0, 3, 0) by decide,
        show ((1 : ZMod 4), (1 : ZMod 4), (2 : ZMod 4)) ≠ (0, 3, 2) by decide,
        show ((1 : ZMod 4), (1 : ZMod 4), (2 : ZMod 4)) ≠ (2, 3, 2) by decide] using
        mem_center_dyadic_r2_1_1_2 hη hadm hker y h
  · have hf' := hf.2 (Or.inr ⟨rfl, rfl⟩)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf'
    rcases hf' with rfl | rfl
    · simpa [show ((0 : ZMod 4), (3 : ZMod 4), (0 : ZMod 4)) ≠ (0, 1, 0) by decide,
        show ((0 : ZMod 4), (3 : ZMod 4), (0 : ZMod 4)) ≠ (1, 1, 0) by decide,
        show ((0 : ZMod 4), (3 : ZMod 4), (0 : ZMod 4)) ≠ (3, 1, 0) by decide,
        show ((0 : ZMod 4), (3 : ZMod 4), (0 : ZMod 4)) ≠ (2, 1, 0) by decide] using
        mem_center_dyadic_r2_0_3_0 hη hadm hker y h
    · simpa [show ((1 : ZMod 4), (3 : ZMod 4), (0 : ZMod 4)) ≠ (0, 1, 0) by decide,
        show ((1 : ZMod 4), (3 : ZMod 4), (0 : ZMod 4)) ≠ (1, 1, 0) by decide,
        show ((1 : ZMod 4), (3 : ZMod 4), (0 : ZMod 4)) ≠ (3, 1, 0) by decide,
        show ((1 : ZMod 4), (3 : ZMod 4), (0 : ZMod 4)) ≠ (2, 1, 0) by decide,
        show ((1 : ZMod 4), (3 : ZMod 4), (0 : ZMod 4)) ≠ (0, 1, 2) by decide,
        show ((1 : ZMod 4), (3 : ZMod 4), (0 : ZMod 4)) ≠ (0, 3, 0) by decide,
        show ((1 : ZMod 4), (3 : ZMod 4), (0 : ZMod 4)) ≠ (0, 3, 2) by decide,
        show ((1 : ZMod 4), (3 : ZMod 4), (0 : ZMod 4)) ≠ (2, 3, 2) by decide,
        show ((1 : ZMod 4), (3 : ZMod 4), (0 : ZMod 4)) ≠ (1, 1, 2) by decide] using
        mem_center_dyadic_r2_1_3_0 hη hadm hker y h
  · rcases zmod4_cases f₀ with rfl | rfl | rfl | rfl
    · simpa [show ((0 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (0, 1, 0) by decide,
        show ((0 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (1, 1, 0) by decide,
        show ((0 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (3, 1, 0) by decide,
        show ((0 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (2, 1, 0) by decide] using
        mem_center_dyadic_r2_0_3_2 hη hadm hker y h
    · simpa [show ((1 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (0, 1, 0) by decide,
        show ((1 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (1, 1, 0) by decide,
        show ((1 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (3, 1, 0) by decide,
        show ((1 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (2, 1, 0) by decide,
        show ((1 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (0, 1, 2) by decide,
        show ((1 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (0, 3, 0) by decide,
        show ((1 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (0, 3, 2) by decide,
        show ((1 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (2, 3, 2) by decide,
        show ((1 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (1, 1, 2) by decide] using
        mem_center_dyadic_r2_1_3_2 hη hadm hker y h
    · simpa [show ((2 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (0, 1, 0) by decide,
        show ((2 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (1, 1, 0) by decide,
        show ((2 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (3, 1, 0) by decide,
        show ((2 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (2, 1, 0) by decide] using
        mem_center_dyadic_r2_2_3_2 hη hadm hker y h
    · simpa [show ((3 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (0, 1, 0) by decide,
        show ((3 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (1, 1, 0) by decide,
        show ((3 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (3, 1, 0) by decide,
        show ((3 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (2, 1, 0) by decide,
        show ((3 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (0, 1, 2) by decide,
        show ((3 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (0, 3, 0) by decide,
        show ((3 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (0, 3, 2) by decide,
        show ((3 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (2, 3, 2) by decide,
        show ((3 : ZMod 4), (3 : ZMod 4), (2 : ZMod 4)) ≠ (1, 1, 2) by decide] using
        mem_center_dyadic_r2_3_3_2 hη hadm hker y h

/-! ### Part 5: Concrete counterexamples to the three dyadic source discrepancies -/

private lemma isSubsec21Regime_two_two : IsSubsec21Regime 2 2 2 :=
  isSubsec21Regime_iff.mpr ⟨by omega, Or.inr ⟨rfl, le_rfl⟩⟩

/-- Counterexample to the source paper's socle entry for $(f_0, a, b) = (3, 1, 0)$ at
$\eta = 2, \gamma = 0$: $(0, 3)$ lies in Theorem `\label{prop 4.10}`'s parameter set `paramSet21`,
and the element $0 + w_2$ satisfies $2 \mid 2$ yet lies outside the socle. -/
theorem counterexample_socle_dyadic_r2_3_1_0 :
    ∃ (hadm : IsAdmissiblePrimePowerPair 2 2 2 1 0)
      (hker : ((0 : ZMod (2 ^ 2)), (3 : ZMod (2 ^ 2))) ∈
        (T1Zp 2 2 2 1).ker ⊓ (T2Zp 2 2 2 1 0).ker),
      ((0 : ZMod (2 ^ 2)), (3 : ZMod (2 ^ 2))) ∈ paramSet21 2 2 1 0 ∧
        2 ∣ (2 : ZMod (2 ^ 2)).val ∧
        extElem hadm hker 0 2 ∉
          LinearCycleSet.socle (ExtCycleSet 2 2 2 1 0 0 3 hadm hker) := by
  have hadm : IsAdmissiblePrimePowerPair 2 2 2 1 0 := by
    rw [isAdmissiblePrimePowerPair_iff]; decide
  have hker : ((0 : ZMod (2 ^ 2)), (3 : ZMod (2 ^ 2))) ∈
      (T1Zp 2 2 2 1).ker ⊓ (T2Zp 2 2 2 1 0).ker := by
    rw [mem_ker_inf_iff_subsec21 isSubsec21Regime_two_two hadm, ZMod.pVal_zero]
    exact Nat.sub_le _ _
  have hparam : ((0 : ZMod (2 ^ 2)), (3 : ZMod (2 ^ 2))) ∈ paramSet21 2 2 1 0 := by
    rw [mem_paramSet21_iff]
    refine ⟨0, 3, Nat.pow_pos (by decide), ?_, by simp⟩
    have hq : qParam 2 2 (1 : ZMod (2 ^ 2)) 0 = 2 := by
      rw [qParam_def, show (0 : ZMod (2 ^ 2)) * 1 + 1 - 1 = 0 by decide, ZMod.pVal_zero]
    rw [hq]; decide
  refine ⟨hadm, hker, hparam, by decide, ?_⟩
  rw [mem_socle_dyadic_r2_3_1_0 le_rfl hadm hker]
  decide

/-- Counterexample to the source paper's socle entry for $(f_0, a, b) = (2, 3, 2)$ at
$\eta = 2, \gamma = 0$: $(0, 2)$ lies in Theorem `\label{prop 4.10}`'s parameter set `paramSet21`,
and the element $0 + w_1$ satisfies $2 \mid 0$ yet lies outside the socle. -/
theorem counterexample_socle_dyadic_r2_2_3_2 :
    ∃ (hadm : IsAdmissiblePrimePowerPair 2 2 2 3 2)
      (hker : ((0 : ZMod (2 ^ 2)), (2 : ZMod (2 ^ 2))) ∈
        (T1Zp 2 2 2 3).ker ⊓ (T2Zp 2 2 2 3 2).ker),
      ((0 : ZMod (2 ^ 2)), (2 : ZMod (2 ^ 2))) ∈ paramSet21 2 2 3 2 ∧
        2 ∣ (0 : ZMod (2 ^ 2)).val ∧
        extElem hadm hker 0 1 ∉
          LinearCycleSet.socle (ExtCycleSet 2 2 2 3 2 0 2 hadm hker) := by
  have hadm : IsAdmissiblePrimePowerPair 2 2 2 3 2 := by
    rw [isAdmissiblePrimePowerPair_iff]; decide
  have hker : ((0 : ZMod (2 ^ 2)), (2 : ZMod (2 ^ 2))) ∈
      (T1Zp 2 2 2 3).ker ⊓ (T2Zp 2 2 2 3 2).ker := by
    rw [mem_ker_inf_iff_subsec21 isSubsec21Regime_two_two hadm, ZMod.pVal_zero]
    exact Nat.sub_le _ _
  have hparam : ((0 : ZMod (2 ^ 2)), (2 : ZMod (2 ^ 2))) ∈ paramSet21 2 2 3 2 := by
    rw [mem_paramSet21_iff]
    refine ⟨0, 2, Nat.pow_pos (by decide), ?_, by simp⟩
    have hq : qParam 2 2 (3 : ZMod (2 ^ 2)) 2 = 2 := by
      rw [qParam_def, show (2 : ZMod (2 ^ 2)) * 3 + 3 - 1 = 0 by decide, ZMod.pVal_zero]
    rw [hq]; decide
  refine ⟨hadm, hker, hparam, by decide, ?_⟩
  rw [mem_socle_dyadic_r2_2_3_2 le_rfl hadm hker]
  decide

/-- Counterexample to the source paper's center entry for $(f_0, a, b) = (0, 1, 2)$ at
$\eta = 2, \gamma = 0$: $(0, 0)$ lies in Theorem `\label{prop 4.10}`'s parameter set `paramSet21`,
and the element $0 + w_1$ satisfies $2 \mid 0$ yet lies outside the center. -/
theorem counterexample_center_dyadic_r2_0_1_2 :
    ∃ (hadm : IsAdmissiblePrimePowerPair 2 2 2 1 2)
      (hker : ((0 : ZMod (2 ^ 2)), (0 : ZMod (2 ^ 2))) ∈
        (T1Zp 2 2 2 1).ker ⊓ (T2Zp 2 2 2 1 2).ker),
      ((0 : ZMod (2 ^ 2)), (0 : ZMod (2 ^ 2))) ∈ paramSet21 2 2 1 2 ∧
        2 ∣ (0 : ZMod (2 ^ 2)).val ∧
        extElem hadm hker 0 1 ∉
          LinearCycleSet.center (ExtCycleSet 2 2 2 1 2 0 0 hadm hker) := by
  have hadm : IsAdmissiblePrimePowerPair 2 2 2 1 2 := by
    rw [isAdmissiblePrimePowerPair_iff]; decide
  have hker : ((0 : ZMod (2 ^ 2)), (0 : ZMod (2 ^ 2))) ∈
      (T1Zp 2 2 2 1).ker ⊓ (T2Zp 2 2 2 1 2).ker := by
    rw [mem_ker_inf_iff_subsec21 isSubsec21Regime_two_two hadm, ZMod.pVal_zero]
    exact Nat.sub_le _ _
  have hparam : ((0 : ZMod (2 ^ 2)), (0 : ZMod (2 ^ 2))) ∈ paramSet21 2 2 1 2 := by
    rw [mem_paramSet21_iff]
    exact ⟨0, 0, Nat.pow_pos (by decide), Nat.pow_pos (by decide), by simp⟩
  refine ⟨hadm, hker, hparam, by decide, ?_⟩
  rw [mem_center_dyadic_r2_0_1_2 le_rfl hadm hker]
  decide

end DyadicR2

end Papers.arxiv_2606_05520
