module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Aram Berendsohn, Jean Cardinal,
   John Iacono, László Kozma, "The chromatic number of the associahedron: simple and
   logarithmic", arXiv:2610.11426, https://arxiv.org/abs/2610.11426. Original paper copyright
   (c) 2026 Benjamin Aram Berendsohn, Jean Cardinal, John Iacono, László Kozma, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_11426.HeavyPaths

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The 16-Case Rotation Analysis

This module formalizes the complete 16-case analysis from the proof of Theorem 1 and Figure 1 of
Berendsohn, Cardinal, Iacono, and Kozma (`arXiv:2610.11426`).

For a left rotation $A \triangle (B \triangle C) \mapsto (A \triangle B) \triangle C$ on nodes
$x$ (with children $A, y$) and $y$ (with children $B, C$), the 16 combinations of left/right
heaviness of $(x, y)$ before and $(y, x)$ after split into four groups:

1. **Impossible cases (Cases VI, VII, XI)**: ruled out by subtree-size contradictions
   (`case_VI_impossible`, `case_VII_impossible`, `case_XI_impossible`).
2. **Left-color cases (Cases II–V, VIII, IX, XII–XV)**: $|L(T)|$ changes by $1$ or $2$, so
   $c_\ell(T) = |L(T)| \bmod 3$ changes (`root_rotation_leftHeavyCount_mod_three_ne`).
3. **Heavy-child-color cases (Cases I and XVI)**: $\sum_{z \in H(T)} \log_2 s_T(z)$ changes by an
   amount $\Delta$ satisfying $1 \le \Delta < \log_2 n$, so $c_h(T)$ changes
   (`root_rotation_case_I_bounds`, `root_rotation_case_XVI_bounds`,
   `ceil_mod_heavyModulus_ne_of_diff`). For Case XVI we treat both $|B| \ge 1$ (where the decrease
   is $\log_2 \frac{|B| + |C| + 1}{|B|} > 1$) and the leaf boundary $|A| = |B| = 0$ (where $x$
   becomes a leaf with no heavy child and the decrease is $\log_2(|C| + 1) \ge 1$).
4. **Path-color case (Case X)**: $x$ and $y$ swap adjacent positions on the same heavy path while
   retaining their heaviness, flipping the parity of left-heavy nodes at even heavy path depth
   (`root_rotation_case_X`).

We lift this root analysis through arbitrary subtree rotations (`rotationStep_changes_component`)
to prove that every single rotation changes `treeColor n` (`treeColor_ne_of_rotationStep`).

## Main declarations

* `Papers.arxiv_2610_11426.case_VI_impossible`,
  `Papers.arxiv_2610_11426.case_VII_impossible`,
  `Papers.arxiv_2610_11426.case_XI_impossible`: the three impossible heaviness configurations.
* `Papers.arxiv_2610_11426.root_rotation_leftHeavyCount_mod_three_ne`: Cases II–V, VIII, IX,
  XII–XV change $c_\ell(T)$.
* `Papers.arxiv_2610_11426.root_rotation_case_I_diff`,
  `Papers.arxiv_2610_11426.root_rotation_case_I_bounds`,
  `Papers.arxiv_2610_11426.root_rotation_case_XVI_bounds`: heavy log-sum change in Cases I and
  XVI.
* `Papers.arxiv_2610_11426.root_rotation_case_X`: Case X flips path parity for every starting
  heavy-path depth `d`.
* `Papers.arxiv_2610_11426.rotationStep_changes_component`: structural induction lifting all
  cases to arbitrary `BinaryTree.RotationStep`.
* `Papers.arxiv_2610_11426.treeColor_ne_of_rotationStep`: any single rotation changes
  `treeColor n`.
-/

@[expose] public section

namespace Papers.arxiv_2610_11426

open PaperLib
open scoped BinaryTree

/-! ### Basic properties of `BinaryTree.RotationStep` -/

/-- Any tree admitting a single rotation has at least 2 internal nodes. -/
theorem rotationStep_numNodes_ge_two {t t' : BinaryTree Unit}
    (h : BinaryTree.RotationStep t t') : 2 ≤ t.numNodes := by
  induction h with
  | root A B C =>
    simp [BinaryTree.numNodes]
    omega
  | left R _ ih =>
    simp [BinaryTree.numNodes]
    omega
  | right L _ ih =>
    simp [BinaryTree.numNodes]
    omega

/-! ### Group 4: Impossible cases (Cases VI, VII, XI) -/

/-- **Case VI** is impossible: $|A| > |B| + |C| + 1 > |B|$ contradicts $|A| \le |B|$. -/
theorem case_VI_impossible (A B C : BinaryTree Unit)
    (hx_before : (B △ C).numNodes < A.numNodes)
    (hx_after : A.numNodes ≤ B.numNodes) : False := by
  simp only [BinaryTree.numNodes] at hx_before
  omega

/-- **Case VII** is impossible: $|A| > |B| + |C| + 1 > |C|$ contradicts
$|C| \ge |A| + |B| + 1 > |A|$. -/
theorem case_VII_impossible (A B C : BinaryTree Unit)
    (hx_before : (B △ C).numNodes < A.numNodes)
    (hy_after : (A △ B).numNodes ≤ C.numNodes) : False := by
  simp only [BinaryTree.numNodes] at hx_before hy_after
  omega

/-- **Case XI** is impossible: $|B| > |C|$ contradicts $|C| \ge |A| + |B| + 1 > |B|$. -/
theorem case_XI_impossible (A B C : BinaryTree Unit)
    (hy_before : C.numNodes < B.numNodes)
    (hy_after : (A △ B).numNodes ≤ C.numNodes) : False := by
  simp only [BinaryTree.numNodes] at hy_after
  omega

/-! ### Group 1: Left-color cases (Cases II–V, VIII, IX, XII–XV) -/

/-- In **Cases II–V, VIII, IX, XII–XV**, the local number of left-heavy nodes among $\{x, y\}$
changes by $1$ or $2$, so `leftHeavyCount` changes modulo $3$. -/
theorem root_rotation_leftHeavyCount_mod_three_ne (A B C : BinaryTree Unit)
    (hdiff :
      (if (B △ C).numNodes < A.numNodes then 1 else 0) +
        (if C.numNodes < B.numNodes then 1 else 0) ≠
      (if C.numNodes < (A △ B).numNodes then 1 else 0) +
        (if B.numNodes < A.numNodes then 1 else 0)) :
    leftHeavyCount (A △ (B △ C)) % 3 ≠ leftHeavyCount ((A △ B) △ C) % 3 := by
  simp only [leftHeavyCount_node]
  split_ifs at hdiff ⊢ <;> omega

/-! ### Group 2: Heavy-child-color cases (Cases I and XVI) -/

/-- Exact heavy log-sum increase in **Case I** ($x, y$ left-heavy before and after):
$\sum_{z \in H(T')} \log_2 s_{T'}(z) - \sum_{z \in H(T)} \log_2 s_T(z)
= \log_2 \frac{|A| + |B| + 1}{|B|}$. -/
theorem root_rotation_case_I_diff (A B C : BinaryTree Unit)
    (hx_before : (B △ C).numNodes < A.numNodes)
    (hy_before : C.numNodes < B.numNodes) :
    heavyLogSumRec ((A △ B) △ C) - heavyLogSumRec (A △ (B △ C)) =
      Real.logb 2 (((A.numNodes + B.numNodes + 1 : ℕ) : ℝ) / (B.numNodes : ℝ)) := by
  have hy_after : C.numNodes < (A △ B).numNodes := by
    simp only [BinaryTree.numNodes] at hx_before ⊢
    omega
  have hx_after : B.numNodes < A.numNodes := by
    simp only [BinaryTree.numNodes] at hx_before
    omega
  have hB_pos : (0 : ℝ) < (B.numNodes : ℝ) := by
    exact_mod_cast (show 0 < B.numNodes by omega)
  have hAB_pos : (0 : ℝ) < ((A.numNodes + B.numNodes + 1 : ℕ) : ℝ) := by positivity
  simp only [heavyLogSumRec_node, hx_before, hy_before, hy_after, hx_after, ↓reduceIte]
  simp only [BinaryTree.numNodes]
  rw [Real.logb_div (ne_of_gt hAB_pos) (ne_of_gt hB_pos)]
  ring

/-- In **Case I**, the heavy log-sum strictly increases by more than $1$ and strictly less than
$\log_2 |T|$. -/
theorem root_rotation_case_I_bounds (A B C : BinaryTree Unit)
    (hx_before : (B △ C).numNodes < A.numNodes)
    (hy_before : C.numNodes < B.numNodes) :
    1 < heavyLogSumRec ((A △ B) △ C) - heavyLogSumRec (A △ (B △ C)) ∧
      heavyLogSumRec ((A △ B) △ C) - heavyLogSumRec (A △ (B △ C)) <
        Real.logb 2 ((A △ (B △ C)).numNodes : ℝ) := by
  rw [root_rotation_case_I_diff A B C hx_before hy_before]
  have hB_pos_nat : 0 < B.numNodes := by omega
  have hB_pos : (0 : ℝ) < (B.numNodes : ℝ) := by exact_mod_cast hB_pos_nat
  have hB_ge_one : (1 : ℝ) ≤ (B.numNodes : ℝ) := by exact_mod_cast hB_pos_nat
  have hA_gt_B : B.numNodes < A.numNodes := by
    simp only [BinaryTree.numNodes] at hx_before
    omega
  have hratio_gt_two :
      (2 : ℝ) < ((A.numNodes + B.numNodes + 1 : ℕ) : ℝ) / (B.numNodes : ℝ) := by
    rw [lt_div_iff₀ hB_pos]
    have hnat : 2 * B.numNodes < A.numNodes + B.numNodes + 1 := by omega
    exact_mod_cast hnat
  have hratio_pos :
      (0 : ℝ) < ((A.numNodes + B.numNodes + 1 : ℕ) : ℝ) / (B.numNodes : ℝ) := by
    linarith
  have hratio_lt_n :
      ((A.numNodes + B.numNodes + 1 : ℕ) : ℝ) / (B.numNodes : ℝ) <
        ((A △ (B △ C)).numNodes : ℝ) := by
    have hdiv_le :
        ((A.numNodes + B.numNodes + 1 : ℕ) : ℝ) / (B.numNodes : ℝ) ≤
          ((A.numNodes + B.numNodes + 1 : ℕ) : ℝ) :=
      div_le_self (by positivity) hB_ge_one
    have hlt_nat : A.numNodes + B.numNodes + 1 < (A △ (B △ C)).numNodes := by
      simp only [BinaryTree.numNodes]
      omega
    have hlt_real :
        ((A.numNodes + B.numNodes + 1 : ℕ) : ℝ) < ((A △ (B △ C)).numNodes : ℝ) := by
      exact_mod_cast hlt_nat
    linarith
  constructor
  · calc
      (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ < Real.logb 2 (((A.numNodes + B.numNodes + 1 : ℕ) : ℝ) / (B.numNodes : ℝ)) :=
        Real.logb_lt_logb (by norm_num) (by norm_num) hratio_gt_two
  · exact Real.logb_lt_logb (by norm_num) hratio_pos hratio_lt_n

/-- In **Case XVI** ($x, y$ right-heavy before and after), the heavy log-sum decreases by at least
$1$ and strictly less than $\log_2 |T|$.

When $|B| \ge 1$, the decrease equals $\log_2 \frac{|B| + |C| + 1}{|B|} > 1$. When $|B| = 0$
(so $|A| = 0$ and $x = A \triangle B$ becomes a leaf with no heavy child in $T'$), the decrease
equals $\log_2(|C| + 1) \ge 1$. -/
theorem root_rotation_case_XVI_bounds (A B C : BinaryTree Unit)
    (hy_after : (A △ B).numNodes ≤ C.numNodes)
    (hx_after : A.numNodes ≤ B.numNodes) :
    1 ≤ heavyLogSumRec (A △ (B △ C)) - heavyLogSumRec ((A △ B) △ C) ∧
      heavyLogSumRec (A △ (B △ C)) - heavyLogSumRec ((A △ B) △ C) <
        Real.logb 2 ((A △ (B △ C)).numNodes : ℝ) := by
  have hx_before : ¬ (B △ C).numNodes < A.numNodes := by
    simp only [BinaryTree.numNodes] at hy_after ⊢
    omega
  have hy_before : ¬ C.numNodes < B.numNodes := by
    simp only [BinaryTree.numNodes] at hy_after
    omega
  have hny_after : ¬ C.numNodes < (A △ B).numNodes := by omega
  have hnx_after : ¬ B.numNodes < A.numNodes := by omega
  have hC_pos : 0 < C.numNodes := by
    simp only [BinaryTree.numNodes] at hy_after
    omega
  have hBC_pos : 0 < (B △ C).numNodes := by
    simp only [BinaryTree.numNodes]
    omega
  by_cases hB : 0 < B.numNodes
  · have hdiff :
        heavyLogSumRec (A △ (B △ C)) - heavyLogSumRec ((A △ B) △ C) =
          Real.logb 2 (((B.numNodes + C.numNodes + 1 : ℕ) : ℝ) / (B.numNodes : ℝ)) := by
      have hB_pos : (0 : ℝ) < (B.numNodes : ℝ) := by exact_mod_cast hB
      have hBC_pos_r : (0 : ℝ) < ((B.numNodes + C.numNodes + 1 : ℕ) : ℝ) := by positivity
      simp only [heavyLogSumRec_node, hx_before, hy_before, hny_after, hnx_after, hC_pos,
        hBC_pos, hB, ↓reduceIte]
      simp only [BinaryTree.numNodes]
      rw [Real.logb_div (ne_of_gt hBC_pos_r) (ne_of_gt hB_pos)]
      ring
    rw [hdiff]
    have hB_pos : (0 : ℝ) < (B.numNodes : ℝ) := by exact_mod_cast hB
    have hB_ge_one : (1 : ℝ) ≤ (B.numNodes : ℝ) := by exact_mod_cast hB
    have hratio_gt_two :
        (2 : ℝ) < ((B.numNodes + C.numNodes + 1 : ℕ) : ℝ) / (B.numNodes : ℝ) := by
      rw [lt_div_iff₀ hB_pos]
      have hnat : 2 * B.numNodes < B.numNodes + C.numNodes + 1 := by
        simp only [BinaryTree.numNodes] at hy_after
        omega
      exact_mod_cast hnat
    have hratio_pos :
        (0 : ℝ) < ((B.numNodes + C.numNodes + 1 : ℕ) : ℝ) / (B.numNodes : ℝ) := by
      linarith
    have hratio_lt_n :
        ((B.numNodes + C.numNodes + 1 : ℕ) : ℝ) / (B.numNodes : ℝ) <
          ((A △ (B △ C)).numNodes : ℝ) := by
      have hdiv_le :
          ((B.numNodes + C.numNodes + 1 : ℕ) : ℝ) / (B.numNodes : ℝ) ≤
            ((B.numNodes + C.numNodes + 1 : ℕ) : ℝ) :=
        div_le_self (by positivity) hB_ge_one
      have hlt_nat : B.numNodes + C.numNodes + 1 < (A △ (B △ C)).numNodes := by
        simp only [BinaryTree.numNodes]
        omega
      have hlt_real :
          ((B.numNodes + C.numNodes + 1 : ℕ) : ℝ) < ((A △ (B △ C)).numNodes : ℝ) := by
        exact_mod_cast hlt_nat
      linarith
    constructor
    · exact le_of_lt <| by
        calc
          (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
          _ < Real.logb 2 (((B.numNodes + C.numNodes + 1 : ℕ) : ℝ) / (B.numNodes : ℝ)) :=
            Real.logb_lt_logb (by norm_num) (by norm_num) hratio_gt_two
    · exact Real.logb_lt_logb (by norm_num) hratio_pos hratio_lt_n
  · have hB0 : B.numNodes = 0 := by omega
    have hdiff :
        heavyLogSumRec (A △ (B △ C)) - heavyLogSumRec ((A △ B) △ C) =
          Real.logb 2 ((C.numNodes + 1 : ℕ) : ℝ) := by
      simp only [heavyLogSumRec_node, hx_before, hy_before, hny_after, hnx_after, hC_pos,
        hBC_pos, hB, ↓reduceIte]
      simp only [BinaryTree.numNodes, hB0, zero_add]
      ring
    rw [hdiff]
    have hC1_ge_two : (2 : ℝ) ≤ ((C.numNodes + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 2 ≤ C.numNodes + 1 by omega)
    have hC1_pos : (0 : ℝ) < ((C.numNodes + 1 : ℕ) : ℝ) := by positivity
    have hC1_lt_n : ((C.numNodes + 1 : ℕ) : ℝ) < ((A △ (B △ C)).numNodes : ℝ) := by
      have hnat : C.numNodes + 1 < (A △ (B △ C)).numNodes := by
        simp only [BinaryTree.numNodes]
        omega
      exact_mod_cast hnat
    constructor
    · calc
        (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ Real.logb 2 ((C.numNodes + 1 : ℕ) : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) hC1_ge_two
    · exact Real.logb_lt_logb (by norm_num) hC1_pos hC1_lt_n

/-- If two nonnegative reals `s₁, s₂` satisfy $1 \le |s_2 - s_1| < \log_2 n$ (for $n \ge 1$),
then their ceilings are incongruent modulo $\lceil \log_2 n + 1 \rceil$. -/
theorem ceil_mod_heavyModulus_ne_of_diff {n : ℕ} (hn : 0 < n) {s₁ s₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hlo : 1 ≤ |s₂ - s₁|) (hhi : |s₂ - s₁| < Real.logb 2 (n : ℝ)) :
    Nat.ceil s₁ % heavyModulus n ≠ Nat.ceil s₂ % heavyModulus n := by
  have haux : ∀ a b : ℝ, 0 ≤ a → 1 ≤ b - a → b - a < Real.logb 2 (n : ℝ) →
      Nat.ceil a % heavyModulus n ≠ Nat.ceil b % heavyModulus n := by
    intro a b ha h1 h2
    have hstep_lo : Nat.ceil a + 1 ≤ Nat.ceil b := by
      have hle : a + 1 ≤ b := by linarith
      have hceil_le : Nat.ceil (a + 1) ≤ Nat.ceil b := Nat.ceil_mono hle
      have hceil_add : Nat.ceil (a + 1) = Nat.ceil a + 1 := Nat.ceil_add_one ha
      omega
    have hstep_hi : Nat.ceil b < Nat.ceil a + heavyModulus n := by
      have hmod : heavyModulus n = Nat.ceil (Real.logb 2 (n : ℝ)) + 1 :=
        heavyModulus_eq_ceil_add_one hn
      have ha_le : a ≤ (Nat.ceil a : ℝ) := Nat.le_ceil a
      have hlog_le : Real.logb 2 (n : ℝ) ≤ (Nat.ceil (Real.logb 2 (n : ℝ)) : ℝ) :=
        Nat.le_ceil _
      have hb_le : b ≤ ((Nat.ceil a + Nat.ceil (Real.logb 2 (n : ℝ)) : ℕ) : ℝ) := by
        push_cast
        linarith
      have hceil_b_le : Nat.ceil b ≤ Nat.ceil a + Nat.ceil (Real.logb 2 (n : ℝ)) :=
        Nat.ceil_le.mpr hb_le
      omega
    intro heq
    have hdiv : heavyModulus n ∣ Nat.ceil b - Nat.ceil a :=
      (Nat.modEq_iff_dvd' (by omega)).mp heq
    have hpos : 0 < Nat.ceil b - Nat.ceil a := by omega
    have hle := Nat.le_of_dvd hpos hdiv
    omega
  rcases le_or_gt s₁ s₂ with hle | hgt
  · rw [abs_of_nonneg (by linarith)] at hlo hhi
    exact haux s₁ s₂ hs₁ hlo hhi
  · rw [abs_of_neg (by linarith)] at hlo hhi
    exact (haux s₂ s₁ hs₂ (by linarith) (by linarith)).symm

/-! ### Group 3: Path-color case (Case X) -/

/-- In **Case X** ($x$ right-heavy and $y$ left-heavy before; $y$ left-heavy and $x$ right-heavy
after), the two nodes swap adjacent positions on their heavy path while every other subtree
receives the exact same starting heavy-path depth, flipping the parity of left-heavy nodes at even
depth for every starting depth `d`. -/
theorem root_rotation_case_X (A B C : BinaryTree Unit)
    (hx_before : ¬ (B △ C).numNodes < A.numNodes)
    (hy_before : C.numNodes < B.numNodes)
    (hy_after : C.numNodes < (A △ B).numNodes)
    (hx_after : ¬ B.numNodes < A.numNodes) (d : ℕ) :
    evenDepthLeftHeavyCountAux d (A △ (B △ C)) % 2 ≠
      evenDepthLeftHeavyCountAux d ((A △ B) △ C) % 2 := by
  simp only [evenDepthLeftHeavyCountAux_node, hx_before, hy_before, hy_after, hx_after,
    ↓reduceIte, false_and]
  by_cases hd : Even d
  · have hd1 : ¬ Even (d + 1) := by rwa [Nat.even_add_one, not_not]
    simp only [hd, hd1, and_true, and_false, ↓reduceIte]
    omega
  · have hd1 : Even (d + 1) := by rwa [Nat.even_add_one]
    simp only [hd, hd1, and_true, and_false, ↓reduceIte]
    omega

/-! ### Unified 16-case root theorem and lifting to arbitrary rotations -/

/-- Unified 16-case root theorem: a root rotation $A \triangle (B \triangle C) \mapsto
(A \triangle B) \triangle C$ changes either the left color modulo $3$, the heavy log-sum by an
amount in $[1, \log_2 |T|)$, or the even-depth left-heavy parity for every starting depth `d`. -/
theorem root_rotation_changes_component (A B C : BinaryTree Unit) :
    leftHeavyCount (A △ (B △ C)) % 3 ≠ leftHeavyCount ((A △ B) △ C) % 3 ∨
      (1 ≤ |heavyLogSumRec ((A △ B) △ C) - heavyLogSumRec (A △ (B △ C))| ∧
        |heavyLogSumRec ((A △ B) △ C) - heavyLogSumRec (A △ (B △ C))| <
          Real.logb 2 ((A △ (B △ C)).numNodes : ℝ)) ∨
      ∀ d : ℕ,
        evenDepthLeftHeavyCountAux d (A △ (B △ C)) % 2 ≠
          evenDepthLeftHeavyCountAux d ((A △ B) △ C) % 2 := by
  by_cases hxb : (B △ C).numNodes < A.numNodes <;>
  by_cases hyb : C.numNodes < B.numNodes <;>
  by_cases hya : C.numNodes < (A △ B).numNodes <;>
  by_cases hxa : B.numNodes < A.numNodes
  · -- Case I: (L, L) -> (L, L)
    right; left
    have ⟨hlo, hhi⟩ := root_rotation_case_I_bounds A B C hxb hyb
    rw [abs_of_pos (by linarith)]
    exact ⟨le_of_lt hlo, hhi⟩
  · -- Case II: (L, L) -> (L, R)
    left
    exact root_rotation_leftHeavyCount_mod_three_ne A B C
      (by simp only [hxb, hyb, hya, hxa, ↓reduceIte]; omega)
  · -- Case III: (L, L) -> (R, L)
    left
    exact root_rotation_leftHeavyCount_mod_three_ne A B C
      (by simp only [hxb, hyb, hya, hxa, ↓reduceIte]; omega)
  · -- Case IV: (L, L) -> (R, R)
    left
    exact root_rotation_leftHeavyCount_mod_three_ne A B C
      (by simp only [hxb, hyb, hya, hxa, ↓reduceIte]; omega)
  · -- Case V: (L, R) -> (L, L)
    left
    exact root_rotation_leftHeavyCount_mod_three_ne A B C
      (by simp only [hxb, hyb, hya, hxa, ↓reduceIte]; omega)
  · -- Case VI: (L, R) -> (L, R) — impossible
    exact False.elim (case_VI_impossible A B C hxb (not_lt.mp hxa))
  · -- Case VII: (L, R) -> (R, L) — impossible
    exact False.elim (case_VII_impossible A B C hxb (not_lt.mp hya))
  · -- Case VIII: (L, R) -> (R, R)
    left
    exact root_rotation_leftHeavyCount_mod_three_ne A B C
      (by simp only [hxb, hyb, hya, hxa, ↓reduceIte]; omega)
  · -- Case IX: (R, L) -> (L, L)
    left
    exact root_rotation_leftHeavyCount_mod_three_ne A B C
      (by simp only [hxb, hyb, hya, hxa, ↓reduceIte]; omega)
  · -- Case X: (R, L) -> (L, R) — path color changes
    right; right
    exact root_rotation_case_X A B C hxb hyb hya hxa
  · -- Case XI: (R, L) -> (R, L) — impossible
    exact False.elim (case_XI_impossible A B C hyb (not_lt.mp hya))
  · -- Case XII: (R, L) -> (R, R)
    left
    exact root_rotation_leftHeavyCount_mod_three_ne A B C
      (by simp only [hxb, hyb, hya, hxa, ↓reduceIte]; omega)
  · -- Case XIII: (R, R) -> (L, L)
    left
    exact root_rotation_leftHeavyCount_mod_three_ne A B C
      (by simp only [hxb, hyb, hya, hxa, ↓reduceIte]; omega)
  · -- Case XIV: (R, R) -> (L, R)
    left
    exact root_rotation_leftHeavyCount_mod_three_ne A B C
      (by simp only [hxb, hyb, hya, hxa, ↓reduceIte]; omega)
  · -- Case XV: (R, R) -> (R, L)
    left
    exact root_rotation_leftHeavyCount_mod_three_ne A B C
      (by simp only [hxb, hyb, hya, hxa, ↓reduceIte]; omega)
  · -- Case XVI: (R, R) -> (R, R)
    right; left
    have ⟨hlo, hhi⟩ := root_rotation_case_XVI_bounds A B C (not_lt.mp hya) (not_lt.mp hxa)
    rw [abs_sub_comm, abs_of_pos (by linarith)]
    exact ⟨hlo, hhi⟩

/-- Lifting the 16-case analysis across arbitrary subtree rotations `BinaryTree.RotationStep`. -/
theorem rotationStep_changes_component {t t' : BinaryTree Unit}
    (h : BinaryTree.RotationStep t t') :
    leftHeavyCount t % 3 ≠ leftHeavyCount t' % 3 ∨
      (1 ≤ |heavyLogSumRec t' - heavyLogSumRec t| ∧
        |heavyLogSumRec t' - heavyLogSumRec t| < Real.logb 2 (t.numNodes : ℝ)) ∨
      ∀ d : ℕ,
        evenDepthLeftHeavyCountAux d t % 2 ≠ evenDepthLeftHeavyCountAux d t' % 2 := by
  induction h with
  | root A B C => exact root_rotation_changes_component A B C
  | @left L L' R hstep ih =>
    have hnum : L.numNodes = L'.numNodes := hstep.numNodes_eq
    rcases ih with hleft | ⟨hlo, hhi⟩ | hpath
    · left
      simp only [leftHeavyCount_node, hnum]
      omega
    · right; left
      have hdiff_eq :
          heavyLogSumRec (L' △ R) - heavyLogSumRec (L △ R) =
            heavyLogSumRec L' - heavyLogSumRec L := by
        simp only [heavyLogSumRec_node, hnum]
        ring
      rw [hdiff_eq]
      refine ⟨hlo, hhi.trans ?_⟩
      have hpos : (0 : ℝ) < (L.numNodes : ℝ) := by
        exact_mod_cast (show 0 < L.numNodes by have := rotationStep_numNodes_ge_two hstep; omega)
      have hlt : (L.numNodes : ℝ) < ((L △ R).numNodes : ℝ) := by
        exact_mod_cast (show L.numNodes < (L △ R).numNodes by simp [BinaryTree.numNodes])
      exact Real.logb_lt_logb (by norm_num) hpos hlt
    · right; right
      intro d
      simp only [evenDepthLeftHeavyCountAux_node, hnum]
      have hd := hpath (if R.numNodes < L'.numNodes then d + 1 else 0)
      omega
  | @right L R R' hstep ih =>
    have hnum : R.numNodes = R'.numNodes := hstep.numNodes_eq
    rcases ih with hleft | ⟨hlo, hhi⟩ | hpath
    · left
      simp only [leftHeavyCount_node, hnum]
      omega
    · right; left
      have hdiff_eq :
          heavyLogSumRec (L △ R') - heavyLogSumRec (L △ R) =
            heavyLogSumRec R' - heavyLogSumRec R := by
        simp only [heavyLogSumRec_node, hnum]
        ring
      rw [hdiff_eq]
      refine ⟨hlo, hhi.trans ?_⟩
      have hpos : (0 : ℝ) < (R.numNodes : ℝ) := by
        exact_mod_cast (show 0 < R.numNodes by have := rotationStep_numNodes_ge_two hstep; omega)
      have hlt : (R.numNodes : ℝ) < ((L △ R).numNodes : ℝ) := by
        exact_mod_cast (show R.numNodes < (L △ R).numNodes by simp [BinaryTree.numNodes])
      exact Real.logb_lt_logb (by norm_num) hpos hlt
    · right; right
      intro d
      simp only [evenDepthLeftHeavyCountAux_node, hnum]
      have hd := hpath (if R'.numNodes < L.numNodes then 0 else d + 1)
      omega

/-- Every single rotation between $n$-node binary trees changes the combined color `treeColor n`.
-/
theorem treeColor_ne_of_rotationStep {n : ℕ} (hn : 0 < n) {t t' : BinaryTree Unit}
    (ht : t.numNodes = n) (h : BinaryTree.RotationStep t t') :
    treeColor n t ≠ treeColor n t' := by
  apply treeColor_ne_of_component_ne
  rcases rotationStep_changes_component h with hleft | ⟨hlo, hhi⟩ | hpath
  · right; left
    rwa [leftColor_eq_mod, leftColor_eq_mod]
  · left
    rw [heavyColor_def, heavyColor_def, heavyLogSum_eq_rec, heavyLogSum_eq_rec]
    have hs1 : 0 ≤ heavyLogSumRec t := by
      rw [← heavyLogSum_eq_rec]; exact heavyLogSum_nonneg t
    have hs2 : 0 ≤ heavyLogSumRec t' := by
      rw [← heavyLogSum_eq_rec]; exact heavyLogSum_nonneg t'
    rw [ht] at hhi
    exact ceil_mod_heavyModulus_ne_of_diff hn hs1 hs2 hlo hhi
  · right; right
    rw [pathColor_eq_mod, pathColor_eq_mod]
    exact hpath 0

end Papers.arxiv_2610_11426
