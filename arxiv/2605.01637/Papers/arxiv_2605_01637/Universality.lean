module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gorgi Pavlov, "The Banach-Butterfly
   Invariant: Influence-Adaptive Walsh Geometry for Ternary Polynomial Threshold Functions",
   arXiv:2605.01637 (v1), https://arxiv.org/abs/2605.01637. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01637.NPNClasses

/-!
# Exact $n = 4$ NPN Orbit Enumeration and Unconditional Ternary PTF Universality ($n \le 4$)

Formalizes Section 6 (`\label{sec:universality}`, Theorem 6.1 `\label{thm:universality}`),
Section 6.1 (`\label{sec:support_stats}`, Table 1 `\label{tab:support}`), the $222$-class NPN
orbit decomposition at $n = 4$ (Section 6.2), and the exact integer certificate verification
procedure of Appendix A from Gorgi Pavlov, *The Banach-Butterfly
Invariant: Influence-Adaptive Walsh Geometry for Ternary Polynomial Threshold Functions*
(`arXiv:2605.01637v1`), proved under standard Lean axioms:

- Exact orbit-stabilizer enumeration of the $222$ NPN equivalence classes at $n = 4$
  (`rep4`, `exists_mem_orbit_rep4`, `card_npnClasses_fin4`), partitioning all $65{,}536$
  $4$-variable Boolean functions.
- Unconditional ternary Walsh-threshold universality through $n = 4$ (`hasTernaryPTF_of_le_four`)
  together with the sharp odd-support sparsity certificates (`Odd (maskSupport w).card` and
  `|\mathrm{supp}(w)| \le 9` at $n = 4$, `|\mathrm{supp}(w)| \le 5` at $n = 3$,
  `|\mathrm{supp}(w)| \le 3` at $n = 2$, and `|\mathrm{supp}(w)| = 1` for $n \le 1$).

## Main declarations

- `Papers.arxiv_2605_01637.rep4`, `Papers.arxiv_2605_01637.exists_mem_orbit_rep4`,
  `Papers.arxiv_2605_01637.card_npnClasses_fin4`.
- `Papers.arxiv_2605_01637.rep4Fun`, `Papers.arxiv_2605_01637.mask4`,
  `Papers.arxiv_2605_01637.mask4_cert`.
- `Papers.arxiv_2605_01637.exists_odd_le_nine_ternaryPTF_fin4`,
  `Papers.arxiv_2605_01637.exists_odd_le_five_ternaryPTF_fin3`,
  `Papers.arxiv_2605_01637.exists_odd_le_nine_ternaryPTF_of_le_four`,
  `Papers.arxiv_2605_01637.hasTernaryPTF_of_le_four`.

## Source correspondence

- `bbt_paper.tex` (`arXiv:2605.01637v1`):
  - Section 6 (`\label{sec:universality}`, Theorem 6.1 `\label{thm:universality}`, L495–510) &
    Appendix A (`\label{app:reproducibility}`, L887–910): `hasTernaryPTF_of_le_four`,
    `exists_odd_le_nine_ternaryPTF_of_le_four`.
  - Section 6.1 (`\label{sec:support_stats}`, Table 1 `\label{tab:support}`, L512–539):
    `mask4_cert`, `exists_odd_le_nine_ternaryPTF_fin4`, `exists_odd_le_five_ternaryPTF_fin3`.
  - Section 6.2 (L540–544): `rep4`, `exists_mem_orbit_rep4`, `card_npnClasses_fin4`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2605_01637

open BooleanFunction
open CommunicationComplexity (boolSign boolSign_false boolSign_true boolSign_eq_one_or_neg_one)

/-! ### Exact NPN Equivalence Class Enumeration at $n = 4$ ($222$ Classes) -/

private def rep4Slice0 : List ℕ := [15555, 27030, 7905, 6630, 7140, 5865, 5782, 5820, 5785, 5737,
  6627, 6120, 5801, 6625, 5790, 5786, 5805, 5804, 6060, 5738, 5787, 7128, 6375, 6038, 6042, 6040,
  5767, 5783]
private def rep4Slice1 : List ℕ := [5742, 2040, 1912, 5739, 4080, 1980, 5784, 2025, 1972, 5736,
  5771, 5766, 5769, 2017, 5774, 1974, 1914, 2022, 1721, 2034, 2018, 5763, 1657, 1913, 2032, 1717,
  5758, 1718]
private def rep4Slice2 : List ℕ := [1785, 6030, 1777, 2033, 1716, 1725, 1658, 892, 1656, 2019,
  1969, 1686, 1778, 1782, 1973, 1910, 1641, 982, 1687, 1713, 1654, 988, 2016, 985, 1662, 1918,
  1020, 1683]
private def rep4Slice3 : List ℕ := [1968, 1643, 984, 1715, 990, 876, 1719, 894, 5761, 1776, 877,
  1714, 1659, 6014, 878, 1650, 873, 980, 1639, 1651, 862, 1635, 1681, 1638, 987, 1695, 893, 828]
private def rep4Slice4 : List ℕ := [981, 966, 989, 967, 858, 874, 382, 1712, 875, 829, 1647, 965,
  872, 983, 1633, 444, 489, 857, 446, 963, 445, 366, 491, 494, 414, 859, 490, 854]
private def rep4Slice5 : List ℕ := [856, 1634, 879, 363, 510, 975, 429, 367, 318, 961, 362, 361,
  406, 415, 430, 488, 411, 407, 1680, 495, 863, 316, 317, 431, 410, 855, 428, 447]
private def rep4Slice6 : List ℕ := [409, 383, 427, 425, 831, 319, 360, 1632, 399, 286, 301, 303,
  391, 126, 426, 287, 408, 395, 111, 960, 127, 300, 390, 107, 283, 424, 63, 61]
private def rep4Slice7 : List ℕ := [282, 393, 255, 105, 387, 279, 278, 281, 31, 60, 30, 280, 27,
  386, 23, 385, 22, 15, 25, 7, 384, 24, 6, 3, 1, 0]

private def stab4Slice0 : List ℕ := [96, 384, 16, 4, 8, 12, 6, 2, 2, 24, 4, 24, 4, 8, 4, 1, 2, 2,
  2, 6, 2, 32, 24, 12, 2, 2, 2, 12]
private def stab4Slice1 : List ℕ := [4, 4, 4, 12, 64, 2, 4, 4, 1, 48, 2, 4, 6, 2, 2, 1, 2, 4, 2,
  2, 2, 4, 2, 4, 4, 1, 6, 2]
private def stab4Slice2 : List ℕ := [8, 8, 2, 4, 2, 2, 1, 2, 2, 2, 1, 4, 2, 8, 2, 8, 8, 2, 2, 1,
  2, 1, 8, 1, 2, 4, 8, 2]
private def stab4Slice3 : List ℕ := [4, 4, 2, 1, 1, 1, 2, 2, 24, 8, 1, 2, 2, 24, 1, 2, 2, 2, 4, 2,
  2, 2, 2, 8, 2, 16, 2, 12]
private def stab4Slice4 : List ℕ := [2, 2, 2, 1, 1, 2, 6, 4, 2, 6, 16, 2, 2, 2, 8, 2, 6, 2, 2, 4,
  2, 2, 2, 2, 2, 1, 2, 8]
private def stab4Slice5 : List ℕ := [2, 4, 2, 2, 12, 8, 1, 2, 2, 2, 2, 6, 6, 2, 1, 6, 1, 6, 16, 4,
  4, 2, 2, 1, 1, 8, 1, 4]
private def stab4Slice6 : List ℕ := [2, 12, 2, 2, 24, 2, 6, 32, 4, 4, 1, 2, 2, 12, 4, 4, 2, 2, 4,
  24, 6, 2, 4, 6, 2, 4, 4, 2]
private def stab4Slice7 : List ℕ := [2, 4, 96, 24, 2, 24, 24, 4, 2, 8, 2, 4, 2, 8, 6, 6, 6, 16, 2,
  4, 48, 12, 8, 12, 24, 384]

private def rep4ListSlice : ℕ → List ℕ
  | 0 => rep4Slice0
  | 1 => rep4Slice1
  | 2 => rep4Slice2
  | 3 => rep4Slice3
  | 4 => rep4Slice4
  | 5 => rep4Slice5
  | 6 => rep4Slice6
  | _ => rep4Slice7

private def stab4ListSlice : ℕ → List ℕ
  | 0 => stab4Slice0
  | 1 => stab4Slice1
  | 2 => stab4Slice2
  | 3 => stab4Slice3
  | 4 => stab4Slice4
  | 5 => stab4Slice5
  | 6 => stab4Slice6
  | _ => stab4Slice7

/-- Natural-number code of the $i$-th canonical $4$-variable NPN representative. -/
def rep4At (i : ℕ) : ℕ :=
  (rep4ListSlice (i / 28)).getD (i % 28) 0

private def stab4At (i : ℕ) : ℕ :=
  (stab4ListSlice (i / 28)).getD (i % 28) 0

private lemma rep4Slice_lengths :
    rep4Slice0.length = 28 ∧ rep4Slice1.length = 28 ∧ rep4Slice2.length = 28 ∧
      rep4Slice3.length = 28 ∧ rep4Slice4.length = 28 ∧ rep4Slice5.length = 28 ∧
      rep4Slice6.length = 28 ∧ rep4Slice7.length = 26 := by
  decide

private lemma stab4Slice_lengths :
    stab4Slice0.length = 28 ∧ stab4Slice1.length = 28 ∧ stab4Slice2.length = 28 ∧
      stab4Slice3.length = 28 ∧ stab4Slice4.length = 28 ∧ stab4Slice5.length = 28 ∧
      stab4Slice6.length = 28 ∧ stab4Slice7.length = 26 := by
  decide

/-- Canonical representatives of the $222$ NPN equivalence classes of $4$-variable Boolean
functions. -/
def rep4 (i : Fin 222) : (Fin 4 → Bool) → Bool :=
  decodeTruthTable 4 (rep4At i.val)

lemma rep4_def (i : Fin 222) : rep4 i = decodeTruthTable 4 (rep4At i.val) := by rfl

private lemma sig_s0 : (rep4Slice0.map (fastNpnSig 4)).IsChain (· < ·) := by decide
private lemma sig_s1 : (rep4Slice1.map (fastNpnSig 4)).IsChain (· < ·) := by decide
private lemma sig_s2 : (rep4Slice2.map (fastNpnSig 4)).IsChain (· < ·) := by decide
private lemma sig_s3 : (rep4Slice3.map (fastNpnSig 4)).IsChain (· < ·) := by decide
private lemma sig_s4 : (rep4Slice4.map (fastNpnSig 4)).IsChain (· < ·) := by decide
private lemma sig_s5 : (rep4Slice5.map (fastNpnSig 4)).IsChain (· < ·) := by decide
private lemma sig_s6 : (rep4Slice6.map (fastNpnSig 4)).IsChain (· < ·) := by decide
private lemma sig_s7 : (rep4Slice7.map (fastNpnSig 4)).IsChain (· < ·) := by decide

private lemma sig_b01 :
    fastNpnSig 4 (rep4Slice0.getD 27 0) < fastNpnSig 4 (rep4Slice1.getD 0 0) := by decide
private lemma sig_b12 :
    fastNpnSig 4 (rep4Slice1.getD 27 0) < fastNpnSig 4 (rep4Slice2.getD 0 0) := by decide
private lemma sig_b23 :
    fastNpnSig 4 (rep4Slice2.getD 27 0) < fastNpnSig 4 (rep4Slice3.getD 0 0) := by decide
private lemma sig_b34 :
    fastNpnSig 4 (rep4Slice3.getD 27 0) < fastNpnSig 4 (rep4Slice4.getD 0 0) := by decide
private lemma sig_b45 :
    fastNpnSig 4 (rep4Slice4.getD 27 0) < fastNpnSig 4 (rep4Slice5.getD 0 0) := by decide
private lemma sig_b56 :
    fastNpnSig 4 (rep4Slice5.getD 27 0) < fastNpnSig 4 (rep4Slice6.getD 0 0) := by decide
private lemma sig_b67 :
    fastNpnSig 4 (rep4Slice6.getD 27 0) < fastNpnSig 4 (rep4Slice7.getD 0 0) := by decide

private lemma getD_lt_of_isChain :
    ∀ (l : List ℕ) (i : ℕ), l.IsChain (· < ·) → i + 1 < l.length →
      l.getD i 0 < l.getD (i + 1) 0
  | [], _, _, hlen => by simp at hlen
  | _ :: [], _, _, hlen => by simp at hlen
  | _ :: b :: l, i, hc, hlen => by
    cases i with
    | zero => exact (List.isChain_cons_cons.mp hc).1
    | succ i' =>
      exact getD_lt_of_isChain (b :: l) i' (List.isChain_cons_cons.mp hc).2 (by simpa using hlen)

private lemma getD_map_eq {α β : Type*} (f : α → β) (d₀ : α) (d₁ : β) :
    ∀ (l : List α) (i : ℕ), i < l.length → (l.map f).getD i d₁ = f (l.getD i d₀)
  | [], _, hi => by simp at hi
  | _ :: l, i, hi => by
    cases i with
    | zero => rfl
    | succ i' => exact getD_map_eq f d₀ d₁ l i' (by simpa using hi)

private lemma slice_sig_lt {l : List ℕ} (hc : (l.map (fastNpnSig 4)).IsChain (· < ·))
    {j : ℕ} (hj : j + 1 < l.length) :
    fastNpnSig 4 (l.getD j 0) < fastNpnSig 4 (l.getD (j + 1) 0) := by
  have hj0 : j < l.length := Nat.lt_of_succ_lt hj
  have hmap : j + 1 < (l.map (fastNpnSig 4)).length := by rw [List.length_map]; exact hj
  have hlt := getD_lt_of_isChain (l.map (fastNpnSig 4)) j hc hmap
  rw [getD_map_eq _ 0 0 l j hj0, getD_map_eq _ 0 0 l (j + 1) hj] at hlt
  exact hlt

private lemma rep4_sig_lt_aux : ∀ m : ℕ, m < 221 →
    fastNpnSig 4 (rep4At m) < fastNpnSig 4 (rep4At (m + 1)) := by
  intro m hm
  rcases rep4Slice_lengths with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  simp only [rep4At]
  by_cases c0 : m < 27
  · rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact slice_sig_lt sig_s0 (by omega)
  · by_cases b0 : m = 27
    · subst b0; exact sig_b01
    · by_cases c1 : m < 55
      · rw [show m / 28 = 1 by omega, show (m + 1) / 28 = 1 by omega,
          show m % 28 = m - 28 by omega, show (m + 1) % 28 = m - 28 + 1 by omega]
        exact slice_sig_lt sig_s1 (by omega)
      · by_cases b1 : m = 55
        · subst b1; exact sig_b12
        · by_cases c2 : m < 83
          · rw [show m / 28 = 2 by omega, show (m + 1) / 28 = 2 by omega,
              show m % 28 = m - 56 by omega, show (m + 1) % 28 = m - 56 + 1 by omega]
            exact slice_sig_lt sig_s2 (by omega)
          · by_cases b2 : m = 83
            · subst b2; exact sig_b23
            · by_cases c3 : m < 111
              · rw [show m / 28 = 3 by omega, show (m + 1) / 28 = 3 by omega,
                  show m % 28 = m - 84 by omega, show (m + 1) % 28 = m - 84 + 1 by omega]
                exact slice_sig_lt sig_s3 (by omega)
              · by_cases b3 : m = 111
                · subst b3; exact sig_b34
                · by_cases c4 : m < 139
                  · rw [show m / 28 = 4 by omega, show (m + 1) / 28 = 4 by omega,
                      show m % 28 = m - 112 by omega, show (m + 1) % 28 = m - 112 + 1 by omega]
                    exact slice_sig_lt sig_s4 (by omega)
                  · by_cases b4 : m = 139
                    · subst b4; exact sig_b45
                    · by_cases c5 : m < 167
                      · rw [show m / 28 = 5 by omega, show (m + 1) / 28 = 5 by omega,
                          show m % 28 = m - 140 by omega, show (m + 1) % 28 = m - 140 + 1 by omega]
                        exact slice_sig_lt sig_s5 (by omega)
                      · by_cases b5 : m = 167
                        · subst b5; exact sig_b56
                        · by_cases c6 : m < 195
                          · rw [show m / 28 = 6 by omega, show (m + 1) / 28 = 6 by omega,
                              show m % 28 = m - 168 by omega,
                              show (m + 1) % 28 = m - 168 + 1 by omega]
                            exact slice_sig_lt sig_s6 (by omega)
                          · by_cases b6 : m = 195
                            · subst b6; exact sig_b67
                            · rw [show m / 28 = 7 by omega, show (m + 1) / 28 = 7 by omega,
                                show m % 28 = m - 196 by omega,
                                show (m + 1) % 28 = m - 196 + 1 by omega]
                              exact slice_sig_lt sig_s7 (by omega)

private lemma rep4_sig_lt (k : Fin 221) :
    fastNpnSig 4 (rep4At k.castSucc.val) < fastNpnSig 4 (rep4At k.succ.val) :=
  rep4_sig_lt_aux k.val k.isLt

/-! #### Fast Unrolled $n = 4$ Stabilizer Evaluator -/

private def allPerms4 : List (Fin 4 → Fin 4) :=
  [ stepPermMap 0 (stepPermMap 0 (stepPermMap 0 (stepPermMap 0 Fin.elim0))),
    stepPermMap 0 (stepPermMap 0 (stepPermMap 1 (stepPermMap 0 Fin.elim0))),
    stepPermMap 0 (stepPermMap 1 (stepPermMap 0 (stepPermMap 0 Fin.elim0))),
    stepPermMap 0 (stepPermMap 1 (stepPermMap 1 (stepPermMap 0 Fin.elim0))),
    stepPermMap 0 (stepPermMap 2 (stepPermMap 0 (stepPermMap 0 Fin.elim0))),
    stepPermMap 0 (stepPermMap 2 (stepPermMap 1 (stepPermMap 0 Fin.elim0))),
    stepPermMap 1 (stepPermMap 0 (stepPermMap 0 (stepPermMap 0 Fin.elim0))),
    stepPermMap 1 (stepPermMap 0 (stepPermMap 1 (stepPermMap 0 Fin.elim0))),
    stepPermMap 1 (stepPermMap 1 (stepPermMap 0 (stepPermMap 0 Fin.elim0))),
    stepPermMap 1 (stepPermMap 1 (stepPermMap 1 (stepPermMap 0 Fin.elim0))),
    stepPermMap 1 (stepPermMap 2 (stepPermMap 0 (stepPermMap 0 Fin.elim0))),
    stepPermMap 1 (stepPermMap 2 (stepPermMap 1 (stepPermMap 0 Fin.elim0))),
    stepPermMap 2 (stepPermMap 0 (stepPermMap 0 (stepPermMap 0 Fin.elim0))),
    stepPermMap 2 (stepPermMap 0 (stepPermMap 1 (stepPermMap 0 Fin.elim0))),
    stepPermMap 2 (stepPermMap 1 (stepPermMap 0 (stepPermMap 0 Fin.elim0))),
    stepPermMap 2 (stepPermMap 1 (stepPermMap 1 (stepPermMap 0 Fin.elim0))),
    stepPermMap 2 (stepPermMap 2 (stepPermMap 0 (stepPermMap 0 Fin.elim0))),
    stepPermMap 2 (stepPermMap 2 (stepPermMap 1 (stepPermMap 0 Fin.elim0))),
    stepPermMap 3 (stepPermMap 0 (stepPermMap 0 (stepPermMap 0 Fin.elim0))),
    stepPermMap 3 (stepPermMap 0 (stepPermMap 1 (stepPermMap 0 Fin.elim0))),
    stepPermMap 3 (stepPermMap 1 (stepPermMap 0 (stepPermMap 0 Fin.elim0))),
    stepPermMap 3 (stepPermMap 1 (stepPermMap 1 (stepPermMap 0 Fin.elim0))),
    stepPermMap 3 (stepPermMap 2 (stepPermMap 0 (stepPermMap 0 Fin.elim0))),
    stepPermMap 3 (stepPermMap 2 (stepPermMap 1 (stepPermMap 0 Fin.elim0))) ]

private def permRows4 : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
   [0, 1, 2, 3, 8, 9, 10, 11, 4, 5, 6, 7, 12, 13, 14, 15],
   [0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 12, 13, 10, 11, 14, 15],
   [0, 1, 8, 9, 2, 3, 10, 11, 4, 5, 12, 13, 6, 7, 14, 15],
   [0, 1, 8, 9, 4, 5, 12, 13, 2, 3, 10, 11, 6, 7, 14, 15],
   [0, 1, 4, 5, 8, 9, 12, 13, 2, 3, 6, 7, 10, 11, 14, 15],
   [0, 2, 1, 3, 4, 6, 5, 7, 8, 10, 9, 11, 12, 14, 13, 15],
   [0, 2, 1, 3, 8, 10, 9, 11, 4, 6, 5, 7, 12, 14, 13, 15],
   [0, 4, 1, 5, 2, 6, 3, 7, 8, 12, 9, 13, 10, 14, 11, 15],
   [0, 8, 1, 9, 2, 10, 3, 11, 4, 12, 5, 13, 6, 14, 7, 15],
   [0, 8, 1, 9, 4, 12, 5, 13, 2, 10, 3, 11, 6, 14, 7, 15],
   [0, 4, 1, 5, 8, 12, 9, 13, 2, 6, 3, 7, 10, 14, 11, 15],
   [0, 4, 2, 6, 1, 5, 3, 7, 8, 12, 10, 14, 9, 13, 11, 15],
   [0, 8, 2, 10, 1, 9, 3, 11, 4, 12, 6, 14, 5, 13, 7, 15],
   [0, 2, 4, 6, 1, 3, 5, 7, 8, 10, 12, 14, 9, 11, 13, 15],
   [0, 2, 8, 10, 1, 3, 9, 11, 4, 6, 12, 14, 5, 7, 13, 15],
   [0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15],
   [0, 8, 4, 12, 1, 9, 5, 13, 2, 10, 6, 14, 3, 11, 7, 15],
   [0, 8, 2, 10, 4, 12, 6, 14, 1, 9, 3, 11, 5, 13, 7, 15],
   [0, 4, 2, 6, 8, 12, 10, 14, 1, 5, 3, 7, 9, 13, 11, 15],
   [0, 8, 4, 12, 2, 10, 6, 14, 1, 9, 5, 13, 3, 11, 7, 15],
   [0, 4, 8, 12, 2, 6, 10, 14, 1, 5, 9, 13, 3, 7, 11, 15],
   [0, 2, 8, 10, 4, 6, 12, 14, 1, 3, 9, 11, 5, 7, 13, 15],
   [0, 2, 4, 6, 8, 10, 12, 14, 1, 3, 5, 7, 9, 11, 13, 15]]

private lemma permRows4_eq :
    permRows4 = allPerms4.map (fun σ ↦
      (List.finRange 16).map fun x ↦
        (bitEncode (fun i : Fin 4 ↦ x.val.testBit (σ i).val)).val) := by
  decide

private lemma finSum_eq_add_one (g : Fin 1 → ℕ) : finSum 1 g = g 0 := by
  rw [finSum_succ, finSum_zero, zero_add]; rfl

private lemma finSum_eq_add_two (g : Fin 2 → ℕ) : finSum 2 g = g 0 + g 1 := by
  rw [finSum_succ, finSum_eq_add_one]; rfl

private lemma finSum_eq_add_three (g : Fin 3 → ℕ) : finSum 3 g = g 0 + g 1 + g 2 := by
  rw [finSum_succ, finSum_eq_add_two]; rfl

private lemma finSum_eq_add_four (g : Fin 4 → ℕ) : finSum 4 g = g 0 + g 1 + g 2 + g 3 := by
  rw [finSum_succ, finSum_eq_add_three]; rfl

private lemma forPermSum_one (F : (Fin 1 → Fin 1) → ℕ) :
    forPermSum 1 F = F (stepPermMap 0 Fin.elim0) := by
  rw [forPermSum_succ, finSum_eq_add_one, forPermSum_zero]

private lemma forPermSum_two (F : (Fin 2 → Fin 2) → ℕ) :
    forPermSum 2 F =
      F (stepPermMap 0 (stepPermMap 0 Fin.elim0)) +
      F (stepPermMap 1 (stepPermMap 0 Fin.elim0)) := by
  rw [forPermSum_succ, finSum_eq_add_two, forPermSum_one, forPermSum_one]

private lemma forPermSum_three (F : (Fin 3 → Fin 3) → ℕ) :
    forPermSum 3 F =
      F (stepPermMap 0 (stepPermMap 0 (stepPermMap 0 Fin.elim0))) +
      F (stepPermMap 0 (stepPermMap 1 (stepPermMap 0 Fin.elim0))) +
      (F (stepPermMap 1 (stepPermMap 0 (stepPermMap 0 Fin.elim0))) +
      F (stepPermMap 1 (stepPermMap 1 (stepPermMap 0 Fin.elim0)))) +
      (F (stepPermMap 2 (stepPermMap 0 (stepPermMap 0 Fin.elim0))) +
      F (stepPermMap 2 (stepPermMap 1 (stepPermMap 0 Fin.elim0)))) := by
  rw [forPermSum_succ, finSum_eq_add_three, forPermSum_two, forPermSum_two, forPermSum_two]

private lemma forPermSum4_eq (F : (Fin 4 → Fin 4) → ℕ) :
    forPermSum 4 F = (allPerms4.map F).sum := by
  rw [forPermSum_succ, finSum_eq_add_four, forPermSum_three, forPermSum_three, forPermSum_three,
    forPermSum_three]
  simp only [allPerms4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Nat.add_assoc]

private lemma finAll16_eq (p : Fin 16 → Bool) :
    finAll 16 p =
      (p 0 && p 1 && p 2 && p 3 && p 4 && p 5 && p 6 && p 7 &&
        p 8 && p 9 && p 10 && p 11 && p 12 && p 13 && p 14 && p 15) := by
  simp only [finAll_succ, finAll_zero, Bool.and_assoc, Bool.and_true, Fin.reduceSucc]

private def rowStabLoop (r p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℕ) :
    ℕ → ℕ → ℕ
  | 0, acc => acc
  | m + 1, acc =>
    let b0 := r.testBit 0
    let neg := Bool.xor (r.testBit m) b0
    let ok :=
      (Bool.xor neg (r.testBit (p0 ^^^ m)) == r.testBit 0) &&
      (Bool.xor neg (r.testBit (p1 ^^^ m)) == r.testBit 1) &&
      (Bool.xor neg (r.testBit (p2 ^^^ m)) == r.testBit 2) &&
      (Bool.xor neg (r.testBit (p3 ^^^ m)) == r.testBit 3) &&
      (Bool.xor neg (r.testBit (p4 ^^^ m)) == r.testBit 4) &&
      (Bool.xor neg (r.testBit (p5 ^^^ m)) == r.testBit 5) &&
      (Bool.xor neg (r.testBit (p6 ^^^ m)) == r.testBit 6) &&
      (Bool.xor neg (r.testBit (p7 ^^^ m)) == r.testBit 7) &&
      (Bool.xor neg (r.testBit (p8 ^^^ m)) == r.testBit 8) &&
      (Bool.xor neg (r.testBit (p9 ^^^ m)) == r.testBit 9) &&
      (Bool.xor neg (r.testBit (p10 ^^^ m)) == r.testBit 10) &&
      (Bool.xor neg (r.testBit (p11 ^^^ m)) == r.testBit 11) &&
      (Bool.xor neg (r.testBit (p12 ^^^ m)) == r.testBit 12) &&
      (Bool.xor neg (r.testBit (p13 ^^^ m)) == r.testBit 13) &&
      (Bool.xor neg (r.testBit (p14 ^^^ m)) == r.testBit 14) &&
      (Bool.xor neg (r.testBit (p15 ^^^ m)) == r.testBit 15)
    rowStabLoop r p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 m
      (if ok then acc + 1 else acc)

private lemma rowStabLoop_eq (r p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℕ) :
    ∀ k acc : ℕ,
      rowStabLoop r p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 k acc =
      acc + finSum k fun m ↦
        let neg := Bool.xor (r.testBit m.val) (r.testBit 0)
        if
          (Bool.xor neg (r.testBit (p0 ^^^ m.val)) == r.testBit 0) &&
          (Bool.xor neg (r.testBit (p1 ^^^ m.val)) == r.testBit 1) &&
          (Bool.xor neg (r.testBit (p2 ^^^ m.val)) == r.testBit 2) &&
          (Bool.xor neg (r.testBit (p3 ^^^ m.val)) == r.testBit 3) &&
          (Bool.xor neg (r.testBit (p4 ^^^ m.val)) == r.testBit 4) &&
          (Bool.xor neg (r.testBit (p5 ^^^ m.val)) == r.testBit 5) &&
          (Bool.xor neg (r.testBit (p6 ^^^ m.val)) == r.testBit 6) &&
          (Bool.xor neg (r.testBit (p7 ^^^ m.val)) == r.testBit 7) &&
          (Bool.xor neg (r.testBit (p8 ^^^ m.val)) == r.testBit 8) &&
          (Bool.xor neg (r.testBit (p9 ^^^ m.val)) == r.testBit 9) &&
          (Bool.xor neg (r.testBit (p10 ^^^ m.val)) == r.testBit 10) &&
          (Bool.xor neg (r.testBit (p11 ^^^ m.val)) == r.testBit 11) &&
          (Bool.xor neg (r.testBit (p12 ^^^ m.val)) == r.testBit 12) &&
          (Bool.xor neg (r.testBit (p13 ^^^ m.val)) == r.testBit 13) &&
          (Bool.xor neg (r.testBit (p14 ^^^ m.val)) == r.testBit 14) &&
          (Bool.xor neg (r.testBit (p15 ^^^ m.val)) == r.testBit 15)
        then 1 else 0
  | 0, acc => by rw [rowStabLoop, finSum_zero, add_zero]
  | k + 1, acc => by
    rw [rowStabLoop, rowStabLoop_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k]
    rw [finSum_succ]
    dsimp only [Fin.val_castSucc, Fin.val_last]
    split_ifs <;> omega

private def fastRowStab (r : ℕ) : List ℕ → ℕ
  | [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15] =>
    rowStabLoop r p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 16 0
  | _ => 0

private def fastStab4 (r : ℕ) : ℕ :=
  (permRows4.map (fastRowStab r)).sum

private lemma fastStabCount_four_eq (r : ℕ) : fastStabCount 4 r = fastStab4 r := by
  rw [fastStabCount_def, forPermSum4_eq, fastStab4, permRows4_eq, List.map_map]
  congr 1
  rw [List.map_congr_left]
  intro σ _
  dsimp only [Function.comp_apply]
  simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    Fin.val_zero, Fin.reduceSucc, Fin.val_one, fastRowStab, rowStabLoop_eq, zero_add]
  have h16_eq : (finSum (2 ^ 4) fun fCode ↦
      if finAll (2 ^ 4) (fun x ↦
          let px := (bitEncode (fun i : Fin 4 ↦ x.val.testBit (σ i).val)).val
          Bool.xor (Bool.xor (r.testBit fCode.val) (r.testBit 0)) (r.testBit (px ^^^ fCode.val)) ==
            r.testBit x.val) = true
        then 1 else 0) =
      finSum 16 (fun m : Fin 16 ↦
        if finAll 16 (fun x : Fin 16 ↦
            let px := (bitEncode (fun i : Fin 4 ↦ x.val.testBit (σ i).val)).val
            Bool.xor (Bool.xor (r.testBit m.val) (r.testBit 0)) (r.testBit (px ^^^ m.val)) ==
              r.testBit x.val) = true
          then 1 else 0) := rfl
  rw [h16_eq]
  congr 1
  ext fCode
  rw [finAll16_eq]
  simp only [Fin.val_zero, Fin.val_one]
  rfl

private lemma stab_s0 :
    (rep4Slice0.zipWith (fun r s ↦ decide (fastStab4 r = s)) stab4Slice0).all id = true := by
  decide
private lemma stab_s1 :
    (rep4Slice1.zipWith (fun r s ↦ decide (fastStab4 r = s)) stab4Slice1).all id = true := by
  decide
private lemma stab_s2 :
    (rep4Slice2.zipWith (fun r s ↦ decide (fastStab4 r = s)) stab4Slice2).all id = true := by
  decide
private lemma stab_s3 :
    (rep4Slice3.zipWith (fun r s ↦ decide (fastStab4 r = s)) stab4Slice3).all id = true := by
  decide
private lemma stab_s4 :
    (rep4Slice4.zipWith (fun r s ↦ decide (fastStab4 r = s)) stab4Slice4).all id = true := by
  decide
private lemma stab_s5 :
    (rep4Slice5.zipWith (fun r s ↦ decide (fastStab4 r = s)) stab4Slice5).all id = true := by
  decide
private lemma stab_s6 :
    (rep4Slice6.zipWith (fun r s ↦ decide (fastStab4 r = s)) stab4Slice6).all id = true := by
  decide
private lemma stab_s7 :
    (rep4Slice7.zipWith (fun r s ↦ decide (fastStab4 r = s)) stab4Slice7).all id = true := by
  decide

private lemma list_all_eq_true :
    ∀ (l : List Bool) (j : ℕ), l.all id = true → j < l.length → l.getD j false = true
  | [], _, _, hj => by simp at hj
  | hd :: tl, j, hall, hj => by
    simp only [List.all_cons, Bool.and_eq_true, id_eq] at hall
    cases j with
    | zero => exact hall.1
    | succ j' => exact list_all_eq_true tl j' hall.2 (by simpa using hj)

private lemma getD_zipWith_eq {α β γ : Type*} (f : α → β → γ)
    (da : α) (db : β) (dc : γ) :
    ∀ (l₁ : List α) (l₂ : List β) (k : ℕ),
      k < l₁.length → k < l₂.length →
      (l₁.zipWith f l₂).getD k dc = f (l₁.getD k da) (l₂.getD k db)
  | [], _, _, h1, _ => by simp at h1
  | _, [], _, _, h2 => by simp at h2
  | _ :: l₁, _ :: l₂, k, h1, h2 => by
    cases k with
    | zero => rfl
    | succ k' => exact getD_zipWith_eq f da db dc l₁ l₂ k' (by simpa using h1) (by simpa using h2)

private lemma length_zipWith_eq {α β γ : Type*} (f : α → β → γ) (l₁ : List α) (l₂ : List β) :
    (l₁.zipWith f l₂).length = min l₁.length l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons _ l₁ ih =>
    cases l₂ with
    | nil => simp
    | cons _ l₂ => simp [List.zipWith_cons_cons, ih, Nat.succ_min_succ]

private lemma slice_zip_ok {α β : Type*} (f : α → β → Bool) (da : α) (db : β)
    {l₁ : List α} {l₂ : List β} {j : ℕ}
    (hall : (l₁.zipWith f l₂).all id = true) (h1 : j < l₁.length) (h2 : j < l₂.length) :
    f (l₁.getD j da) (l₂.getD j db) = true := by
  have hj : j < (l₁.zipWith f l₂).length := by rw [length_zipWith_eq]; exact lt_min h1 h2
  have ht := list_all_eq_true (l₁.zipWith f l₂) j hall hj
  rwa [getD_zipWith_eq f da db false l₁ l₂ j h1 h2] at ht

private lemma sliced_zip_222 {α β : Type*} (da : α) (db : β)
    (sa : ℕ → List α) (sb : ℕ → List β) (f : α → β → Bool)
    (ha : (sa 0).length = 28 ∧ (sa 1).length = 28 ∧ (sa 2).length = 28 ∧ (sa 3).length = 28 ∧
      (sa 4).length = 28 ∧ (sa 5).length = 28 ∧ (sa 6).length = 28 ∧ (sa 7).length = 26)
    (hb : (sb 0).length = 28 ∧ (sb 1).length = 28 ∧ (sb 2).length = 28 ∧ (sb 3).length = 28 ∧
      (sb 4).length = 28 ∧ (sb 5).length = 28 ∧ (sb 6).length = 28 ∧ (sb 7).length = 26)
    (hz0 : ((sa 0).zipWith f (sb 0)).all id = true)
    (hz1 : ((sa 1).zipWith f (sb 1)).all id = true)
    (hz2 : ((sa 2).zipWith f (sb 2)).all id = true)
    (hz3 : ((sa 3).zipWith f (sb 3)).all id = true)
    (hz4 : ((sa 4).zipWith f (sb 4)).all id = true)
    (hz5 : ((sa 5).zipWith f (sb 5)).all id = true)
    (hz6 : ((sa 6).zipWith f (sb 6)).all id = true)
    (hz7 : ((sa 7).zipWith f (sb 7)).all id = true)
    (k : ℕ) (hk : k < 222) :
    f ((sa (k / 28)).getD (k % 28) da) ((sb (k / 28)).getD (k % 28) db) = true := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩
  rcases hb with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩
  by_cases c0 : k < 28
  · rw [show k / 28 = 0 by omega]
    exact slice_zip_ok f da db hz0 (by omega) (by omega)
  · by_cases c1 : k < 56
    · rw [show k / 28 = 1 by omega]
      exact slice_zip_ok f da db hz1 (by omega) (by omega)
    · by_cases c2 : k < 84
      · rw [show k / 28 = 2 by omega]
        exact slice_zip_ok f da db hz2 (by omega) (by omega)
      · by_cases c3 : k < 112
        · rw [show k / 28 = 3 by omega]
          exact slice_zip_ok f da db hz3 (by omega) (by omega)
        · by_cases c4 : k < 140
          · rw [show k / 28 = 4 by omega]
            exact slice_zip_ok f da db hz4 (by omega) (by omega)
          · by_cases c5 : k < 168
            · rw [show k / 28 = 5 by omega]
              exact slice_zip_ok f da db hz5 (by omega) (by omega)
            · by_cases c6 : k < 196
              · rw [show k / 28 = 6 by omega]
                exact slice_zip_ok f da db hz6 (by omega) (by omega)
              · rw [show k / 28 = 7 by omega]
                exact slice_zip_ok f da db hz7 (by omega) (by omega)

private lemma rep4_stab_eq (i : Fin 222) : fastStabCount 4 (rep4At i.val) = stab4At i.val := by
  rw [fastStabCount_four_eq]
  exact decide_eq_true_eq.mp (sliced_zip_222 0 0 rep4ListSlice stab4ListSlice
    (fun r s ↦ decide (fastStab4 r = s)) rep4Slice_lengths stab4Slice_lengths
    stab_s0 stab_s1 stab_s2 stab_s3 stab_s4 stab_s5 stab_s6 stab_s7 i.val i.isLt)

private lemma finSum_add {a b : ℕ} (f : Fin (a + b) → ℕ) :
    finSum (a + b) f =
      finSum a (fun i ↦ f ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩) +
        finSum b (fun i ↦ f ⟨a + i.val, Nat.add_lt_add_left i.isLt a⟩) := by
  induction b with
  | zero =>
    have hz : finSum 0 (fun i ↦ f ⟨a + i.val, Nat.add_lt_add_left i.isLt a⟩) = 0 :=
      finSum_zero _
    rw [hz, Nat.add_zero (finSum a _)]
    rfl
  | succ b' ih =>
    change finSum ((a + b') + 1) f = _
    rw [finSum_succ, ih, finSum_succ, Nat.add_assoc]
    rfl

private lemma finSum_slice_eq_list_sum :
    ∀ (m : ℕ) (l : List ℕ) (f : ℕ → ℕ), l.length = m →
      finSum m (fun i ↦ f (l.getD i.val 0)) = (l.map f).sum
  | 0, [], _, _ => rfl
  | 0, _ :: _, _, hlen => by simp at hlen
  | m + 1, l, f, hlen => by
    have hdrop : l.dropLast.length = m := by simp [List.length_dropLast, hlen]
    have hl_ne : l ≠ [] := fun h ↦ by simp [h] at hlen
    have hlast : l.getD m 0 = l.getLast hl_ne := by
      simp only [List.getD, List.getLast_eq_getElem]
      have hm : m < l.length := by omega
      rw [List.getElem?_eq_getElem hm]
      simp [hlen]
    have hl_eq : l = l.dropLast ++ [l.getLast hl_ne] := (List.dropLast_append_getLast hl_ne).symm
    have hpref : ∀ i : Fin m, l.getD i.castSucc.val 0 = l.dropLast.getD i.val 0 := by
      intro i
      have hi2 : i.val < l.length := by omega
      have hi3 : i.val < l.dropLast.length := by omega
      have hcast : i.castSucc.val = i.val := rfl
      simp only [List.getD, hcast, List.getElem?_eq_getElem hi2, List.getElem?_eq_getElem hi3,
        List.getElem_dropLast]
    have heq : finSum (m + 1) (fun i ↦ f (l.getD i.val 0)) =
        finSum m (fun i ↦ f (l.getD i.castSucc.val 0)) + f (l.getD (Fin.last m).val 0) :=
      finSum_succ m (fun i ↦ f (l.getD i.val 0))
    rw [heq]
    simp_rw [hpref]
    rw [finSum_slice_eq_list_sum m l.dropLast f hdrop]
    conv_rhs => rw [hl_eq]
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, Fin.val_last,
      hlast]

private lemma orbit_sum_s0 :
    (stab4Slice0.map fun s ↦ 768 / s).sum = 5810 := by decide
private lemma orbit_sum_s1 :
    (stab4Slice1.map fun s ↦ 768 / s).sum = 8412 := by decide
private lemma orbit_sum_s2 :
    (stab4Slice2.map fun s ↦ 768 / s).sum = 10080 := by decide
private lemma orbit_sum_s3 :
    (stab4Slice3.map fun s ↦ 768 / s).sum = 10160 := by decide
private lemma orbit_sum_s4 :
    (stab4Slice4.map fun s ↦ 768 / s).sum = 9840 := by decide
private lemma orbit_sum_s5 :
    (stab4Slice5.map fun s ↦ 768 / s).sum = 10032 := by decide
private lemma orbit_sum_s6 :
    (stab4Slice6.map fun s ↦ 768 / s).sum = 7128 := by decide
private lemma orbit_sum_s7 :
    (stab4Slice7.map fun s ↦ 768 / s).sum = 4074 := by decide

private lemma rep4_orbit_sum :
    finSum 222 (fun i ↦ (2 * 2 ^ 4 * Nat.factorial 4) / stab4At i.val) = 2 ^ (2 ^ 4) := by
  rcases stab4Slice_lengths with ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩
  have h768 : 2 * 2 ^ 4 * Nat.factorial 4 = 768 := by decide
  rw [h768]
  change finSum (28 + (28 + (28 + (28 + (28 + (28 + (28 + 26)))))))
      (fun i ↦ 768 / stab4At i.val) = 2 ^ (2 ^ 4)
  simp only [finSum_add]
  have p0 : finSum 28 (fun j ↦ 768 / stab4At j.val) = (stab4Slice0.map fun s ↦ 768 / s).sum := by
    rw [← finSum_slice_eq_list_sum 28 stab4Slice0 _ hs0]
    congr 1; ext j; dsimp only [stab4At]
    rw [Nat.div_eq_of_lt j.isLt, Nat.mod_eq_of_lt j.isLt]; rfl
  have p1 : finSum 28 (fun j ↦ 768 / stab4At (28 + j.val)) =
      (stab4Slice1.map fun s ↦ 768 / s).sum := by
    rw [← finSum_slice_eq_list_sum 28 stab4Slice1 _ hs1]
    congr 1; ext j; dsimp only [stab4At]
    rw [show (28 + j.val) / 28 = 1 by omega, show (28 + j.val) % 28 = j.val by omega]; rfl
  have p2 : finSum 28 (fun j ↦ 768 / stab4At (28 + (28 + j.val))) =
      (stab4Slice2.map fun s ↦ 768 / s).sum := by
    rw [← finSum_slice_eq_list_sum 28 stab4Slice2 _ hs2]
    congr 1; ext j; dsimp only [stab4At]
    rw [show (28 + (28 + j.val)) / 28 = 2 by omega,
      show (28 + (28 + j.val)) % 28 = j.val by omega]; rfl
  have p3 : finSum 28 (fun j ↦ 768 / stab4At (28 + (28 + (28 + j.val)))) =
      (stab4Slice3.map fun s ↦ 768 / s).sum := by
    rw [← finSum_slice_eq_list_sum 28 stab4Slice3 _ hs3]
    congr 1; ext j; dsimp only [stab4At]
    rw [show (28 + (28 + (28 + j.val))) / 28 = 3 by omega,
      show (28 + (28 + (28 + j.val))) % 28 = j.val by omega]; rfl
  have p4 : finSum 28 (fun j ↦ 768 / stab4At (28 + (28 + (28 + (28 + j.val))))) =
      (stab4Slice4.map fun s ↦ 768 / s).sum := by
    rw [← finSum_slice_eq_list_sum 28 stab4Slice4 _ hs4]
    congr 1; ext j; dsimp only [stab4At]
    rw [show (28 + (28 + (28 + (28 + j.val)))) / 28 = 4 by omega,
      show (28 + (28 + (28 + (28 + j.val)))) % 28 = j.val by omega]; rfl
  have p5 : finSum 28 (fun j ↦ 768 / stab4At (28 + (28 + (28 + (28 + (28 + j.val)))))) =
      (stab4Slice5.map fun s ↦ 768 / s).sum := by
    rw [← finSum_slice_eq_list_sum 28 stab4Slice5 _ hs5]
    congr 1; ext j; dsimp only [stab4At]
    rw [show (28 + (28 + (28 + (28 + (28 + j.val))))) / 28 = 5 by omega,
      show (28 + (28 + (28 + (28 + (28 + j.val))))) % 28 = j.val by omega]; rfl
  have p6 : finSum 28 (fun j ↦ 768 / stab4At (28 + (28 + (28 + (28 + (28 + (28 + j.val))))))) =
      (stab4Slice6.map fun s ↦ 768 / s).sum := by
    rw [← finSum_slice_eq_list_sum 28 stab4Slice6 _ hs6]
    congr 1; ext j; dsimp only [stab4At]
    rw [show (28 + (28 + (28 + (28 + (28 + (28 + j.val)))))) / 28 = 6 by omega,
      show (28 + (28 + (28 + (28 + (28 + (28 + j.val)))))) % 28 = j.val by omega]; rfl
  have p7 : finSum 26 (fun j ↦
      768 / stab4At (28 + (28 + (28 + (28 + (28 + (28 + (28 + j.val)))))))) =
      (stab4Slice7.map fun s ↦ 768 / s).sum := by
    rw [← finSum_slice_eq_list_sum 26 stab4Slice7 _ hs7]
    congr 1; ext j; dsimp only [stab4At]
    rw [show (28 + (28 + (28 + (28 + (28 + (28 + (28 + j.val))))))) / 28 = 7 by omega,
      show (28 + (28 + (28 + (28 + (28 + (28 + (28 + j.val))))))) % 28 = j.val by omega]; rfl
  rw [p0, p1, p2, p3, p4, p5, p6, p7, orbit_sum_s0, orbit_sum_s1, orbit_sum_s2, orbit_sum_s3,
    orbit_sum_s4, orbit_sum_s5, orbit_sum_s6, orbit_sum_s7]
  norm_num

private lemma rep4_sig_lt_npn (k : Fin 221) :
    npnSignature (rep4 k.castSucc) < npnSignature (rep4 k.succ) := by
  rw [rep4_def, rep4_def, npnSignature_decodeTruthTable, npnSignature_decodeTruthTable]
  exact rep4_sig_lt k

private lemma rep4_stab_card (i : Fin 222) :
    Fintype.card (MulAction.stabilizer (NPNTransform 4) (rep4 i)) = stab4At i.val := by
  rw [rep4_def, card_stabilizer_decodeTruthTable]
  exact rep4_stab_eq i

/-- Every $4$-variable Boolean function lies in the `NPNTransform 4`-orbit of `rep4 i` for some
$i \in \mathrm{Fin}\,222$. -/
theorem exists_mem_orbit_rep4 (b : (Fin 4 → Bool) → Bool) :
    ∃ i : Fin 222, b ∈ MulAction.orbit (NPNTransform 4) (rep4 i) :=
  (npn_orbits_partition_and_card rep4 (fun i ↦ stab4At i.val)
    rep4_sig_lt_npn rep4_stab_card rep4_orbit_sum).1 b

/-- Under NPN equivalence, the $65{,}536$ Boolean functions on $n = 4$ variables partition into
exactly $222$ equivalence classes. -/
theorem card_npnClasses_fin4 :
    Fintype.card
      (Quotient (MulAction.orbitRel (NPNTransform 4) ((Fin 4 → Bool) → Bool))) = 222 :=
  (npn_orbits_partition_and_card rep4 (fun i ↦ stab4At i.val)
    rep4_sig_lt_npn rep4_stab_card rep4_orbit_sum).2

/-! ### Section 6 & Appendix A: Ternary PTF Certificate Verification and Universality ($n \le 4$) -/

/-- Extracts the $s$-th base-$4$-encoded ternary weight entry in $\{-1, 0, 1\}$ from `code`. -/
@[expose] def decodeTernaryEntry (code s : ℕ) : ℤ :=
  match (code >>> (2 * s)) &&& 3 with
  | 1 => 1
  | 2 => -1
  | _ => 0

private lemma decodeTernaryEntry_mem (code s : ℕ) :
    decodeTernaryEntry code s = -1 ∨
      decodeTernaryEntry code s = 0 ∨
      decodeTernaryEntry code s = 1 := by
  unfold decodeTernaryEntry
  split
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

/-- Counts the nonzero ternary entries in `code` among indices $s < 2^n$. -/
@[expose] def fastMaskSupp (n code : ℕ) : ℕ :=
  finSum (2 ^ n) fun s ↦ if decodeTernaryEntry code s.val == 0 then 0 else 1

/-- Fast integer Walsh character $\chi_S(x) \in \{-1, +1\}$ for bitmask indices `s`, `x`. -/
@[expose] def fastWalshProd : (n : ℕ) → ℕ → ℕ → ℤ
  | 0, _, _ => 1
  | n + 1, s, x =>
    (if (s.testBit 0 && x.testBit 0) then -1 else 1) * fastWalshProd n (s / 2) (x / 2)

/-- Fast integer evaluation $\sum_S w_S \chi_S(x)$ of a base-$4$-encoded ternary mask. -/
@[expose] def fastWalshEval (n code x : ℕ) : ℤ :=
  finSumInt (2 ^ n) fun s ↦ decodeTernaryEntry code s.val * fastWalshProd n s.val x

/-- Decidable certificate check that `code` encodes an odd-support ($\le \mathrm{maxSupp}$)
ternary PTF for truth table `r`. -/
@[expose] def fastCheckCert (n maxSupp r code : ℕ) : Bool :=
  let supp := fastMaskSupp n code
  (supp % 2 == 1) && decide (supp ≤ maxSupp) &&
    finAll (2 ^ n) fun x ↦
      let fx : ℤ := if r.testBit x.val then -1 else 1
      decide (1 ≤ fx * fastWalshEval n code x.val)

private def mask0CodeList : List ℕ := [1, 2]
private def mask1CodeList : List ℕ := [1, 8, 4, 2]
private def mask2CodeList : List ℕ :=
  [1, 168, 100, 32, 88, 8, 64, 104, 148, 128, 4, 164, 16, 152, 84, 2]

private def mask3CodeList : List ℕ :=
  [32768, 4096, 21504, 38528, 1664, 18016, 16928, 5248, 25184, 512, 16960, 8736, 43521, 1]

private def mask4Slice0 : List ℕ := [0x20000000, 0x40000000, 0x29000000, 0x29560000, 0x1500000,
  0x80960000, 0x964069, 0x1965000, 0x80904089, 0x80009669, 0x2042a0a0, 0x1140000, 0xa8840005,
  0x9408080, 0x165600, 0x845405, 0x88025a00, 0x8145000, 0x1145a00, 0xa0040445, 0x208646a0,
  0x100480, 0x8420000, 0x1144228, 0x19446a0, 0x944080, 0x28006209, 0x8824228]
private def mask4Slice1 : List ℕ := [0x80165640, 0x1960000, 0x95020201, 0x80000660, 0x1000000,
  0x11025a00, 0x1945481, 0x8102aa00, 0x19004809, 0x80001441, 0x20844200, 0x8144241, 0x80844281,
  0x89002809, 0x145205, 0x11064a60, 0x5020660, 0x1166a40, 0x81a20005, 0x1006060, 0x5042045,
  0x28846221, 0x91820009, 0x81028228, 0x1006969, 0x1824800, 0x25440, 0x1025045]
private def mask4Slice2 : List ℕ := [0x1820000, 0x44200, 0x89820009, 0x1002828, 0x9825841,
  0x1825a00, 0x5020440, 0x91120009, 0x81021441, 0x21062a60, 0x9800829, 0x1824241, 0x5024045,
  0x24040, 0x9824a28, 0x5424268, 0x80008241, 0x1126000, 0x826209, 0x1824821, 0x1024069,
  0x11920009, 0x1002841, 0x922080, 0x15025640, 0x5020240, 0x1120000, 0x1a26221]
private def mask4Slice3 : List ℕ := [0x1004821, 0xa0020245, 0x1122481, 0xa24020, 0x1126600,
  0x10128241, 0x1a24a60, 0x10120660, 0x28804001, 0x1004141, 0x10128200, 0x1264065, 0x80220660,
  0x554022a, 0x520240, 0x5224461, 0x8112a221, 0x1126009, 0x80020269, 0x1220060, 0x4120600,
  0x81222261, 0x1824029, 0x1424241, 0x19226a0, 0x24200, 0x100a8228, 0x10001221]
private def mask4Slice4 : List ℕ := [0x1a2008, 0x1526241, 0x1a2288, 0x126209, 0x5122621,
  0x5520225, 0x14460009, 0x81804025, 0x2a220, 0x90020229, 0x20240, 0x11a2a09, 0x11108001,
  0x11a6228, 0x81200249, 0x10061881, 0x116a881, 0x928629, 0x50160021, 0x1122221, 0x10060889,
  0x468241, 0x16a021, 0x1560201, 0x40064281, 0x22620, 0x16a005, 0x1120669]
private def mask4Slice5 : List ℕ := [0x5100401, 0x81002245, 0x1052a260, 0x446a221, 0x15560000,
  0x22200, 0x8168a81, 0x468209, 0x10061221, 0x1102829, 0x468001, 0x80028229, 0x41024029,
  0x40060289, 0x160a05, 0x168001, 0x48622a1, 0x40022aa9, 0x804001, 0x2aa00, 0x41a2628, 0x14021029,
  0x10021aa9, 0x160a21, 0x4060081, 0x22228, 0x160801, 0x20aa0]
private def mask4Slice6 : List ℕ := [0x822289, 0x28228, 0x602a5, 0x28881, 0x20220, 0x10060229,
  0x15568001, 0x1000041, 0x2162a81, 0x14020201, 0x28a01, 0x2468a21, 0x22a01, 0x21441, 0x40060225,
  0x160202a9, 0x1960081, 0x22281, 0x28241, 0x102001, 0x29669, 0x10169a01, 0x40166a01, 0x80428025,
  0x202a1, 0x1168885, 0x21221, 0x10821029]
private def mask4Slice7 : List ℕ := [0x140606a1, 0x2aa81, 0x20000, 0x28001, 0x22aa1, 0x20229,
  0x44424229, 0x282a9, 0x2820229, 0x21001, 0x16025601, 0x14000689, 0x2a206a1, 0x400420a5,
  0x22a4229, 0x62889, 0x40024069, 0x20201, 0x820689, 0x2020269, 0x1142881, 0x4821481, 0x2424241,
  0x2222221, 0x28828229, 0x1]

private def mask4ListSlice : ℕ → List ℕ
  | 0 => mask4Slice0
  | 1 => mask4Slice1
  | 2 => mask4Slice2
  | 3 => mask4Slice3
  | 4 => mask4Slice4
  | 5 => mask4Slice5
  | 6 => mask4Slice6
  | _ => mask4Slice7

/-- Base-$4$-packed ternary weight mask code for the $i$-th canonical $n = 4$ NPN
representative. -/
def mask4At (i : ℕ) : ℕ :=
  (mask4ListSlice (i / 28)).getD (i % 28) 0

private lemma mask4Slice_lengths :
    mask4Slice0.length = 28 ∧ mask4Slice1.length = 28 ∧ mask4Slice2.length = 28 ∧
      mask4Slice3.length = 28 ∧ mask4Slice4.length = 28 ∧ mask4Slice5.length = 28 ∧
      mask4Slice6.length = 28 ∧ mask4Slice7.length = 26 := by
  decide

private lemma checkCert_fin0 :
    ∀ k : Fin 2, fastCheckCert 0 1 k.val (mask0CodeList.getD k.val 0) = true := by
  decide

private lemma checkCert_fin1 :
    ∀ k : Fin 4, fastCheckCert 1 1 k.val (mask1CodeList.getD k.val 0) = true := by
  decide

private lemma checkCert_fin2 :
    ∀ k : Fin 16, fastCheckCert 2 3 k.val (mask2CodeList.getD k.val 0) = true := by
  decide

private lemma checkCert_rep3 :
    ∀ i : Fin 14,
      fastCheckCert 3 5 (rep3CodeList.getD i.val 0) (mask3CodeList.getD i.val 0) = true := by
  decide

private lemma checkCert_s0 :
    (rep4Slice0.zipWith (fastCheckCert 4 9) mask4Slice0).all id = true := by decide
private lemma checkCert_s1 :
    (rep4Slice1.zipWith (fastCheckCert 4 9) mask4Slice1).all id = true := by decide
private lemma checkCert_s2 :
    (rep4Slice2.zipWith (fastCheckCert 4 9) mask4Slice2).all id = true := by decide
private lemma checkCert_s3 :
    (rep4Slice3.zipWith (fastCheckCert 4 9) mask4Slice3).all id = true := by decide
private lemma checkCert_s4 :
    (rep4Slice4.zipWith (fastCheckCert 4 9) mask4Slice4).all id = true := by decide
private lemma checkCert_s5 :
    (rep4Slice5.zipWith (fastCheckCert 4 9) mask4Slice5).all id = true := by decide
private lemma checkCert_s6 :
    (rep4Slice6.zipWith (fastCheckCert 4 9) mask4Slice6).all id = true := by decide
private lemma checkCert_s7 :
    (rep4Slice7.zipWith (fastCheckCert 4 9) mask4Slice7).all id = true := by decide

private lemma checkCert_rep4 (i : Fin 222) :
    fastCheckCert 4 9 (rep4At i.val) (mask4At i.val) = true :=
  sliced_zip_222 0 0 rep4ListSlice mask4ListSlice (fastCheckCert 4 9)
    rep4Slice_lengths mask4Slice_lengths
    checkCert_s0 checkCert_s1 checkCert_s2 checkCert_s3
    checkCert_s4 checkCert_s5 checkCert_s6 checkCert_s7 i.val i.isLt

noncomputable section

private def subsetCodeEquiv (n : ℕ) : Finset (Fin n) ≃ Fin (2 ^ n) :=
  (boolSupportOrderIso (Fin n)).symm.toEquiv.trans (cubeCodeEquiv n)

/-- Decodes a base-$4$-packed natural number `code` into a ternary Walsh weight mask
$w : \mathrm{Finset}\,(\mathrm{Fin}\,n) \to \mathbb{Z}$. -/
def decodeTernaryMask (n : ℕ) (code : ℕ) (S : Finset (Fin n)) : ℤ :=
  decodeTernaryEntry code (subsetCodeEquiv n S).val

private lemma isTernaryWeight_decodeTernaryMask (n code : ℕ) :
    IsTernaryWeight (decodeTernaryMask n code) := by
  rw [isTernaryWeight_iff]
  exact fun S ↦ decodeTernaryEntry_mem code (subsetCodeEquiv n S).val

private lemma card_maskSupport_decodeTernaryMask (n code : ℕ) :
    (maskSupport (decodeTernaryMask n code)).card = fastMaskSupp n code := by
  rw [maskSupport_def, Finset.card_filter, ← Equiv.sum_comp (subsetCodeEquiv n).symm,
    sum_fin_eq_finSum, fastMaskSupp]
  congr 1
  ext s
  have hs : subsetCodeEquiv n ((subsetCodeEquiv n).symm s) = s :=
    (subsetCodeEquiv n).apply_symm_apply s
  simp only [decodeTernaryMask, hs]
  by_cases hz : decodeTernaryEntry code s.val = 0 <;> simp [hz]

private lemma prod_fin_eq_fastWalshProd :
    ∀ (n s x : ℕ),
      (∏ i : Fin n, if (s.testBit i.val && x.testBit i.val) then (-1 : ℤ) else 1) =
        fastWalshProd n s x
  | 0, _, _ => by simp [fastWalshProd]
  | n + 1, s, x => by
    rw [Fin.prod_univ_succ, fastWalshProd]
    congr 1
    simp_rw [Fin.val_succ, Nat.testBit_succ]
    exact prod_fin_eq_fastWalshProd n (s / 2) (x / 2)

private lemma walshCharInt_subsetCodeEquiv_symm (n : ℕ) (s x : Fin (2 ^ n)) :
    walshCharInt ((subsetCodeEquiv n).symm s) ((cubeCodeEquiv n).symm x) =
      fastWalshProd n s.val x.val := by
  rw [walshCharInt_def, ← prod_fin_eq_fastWalshProd n s.val x.val]
  have hs : (subsetCodeEquiv n).symm s =
      Finset.univ.filter (fun i : Fin n ↦ s.val.testBit i.val = true) := by
    ext i
    simp [subsetCodeEquiv]
  rw [hs, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun i : Fin n ↦ s.val.testBit i.val = true)
    (fun i : Fin n ↦ if (s.val.testBit i.val && x.val.testBit i.val) then (-1 : ℤ) else 1)]
  have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬s.val.testBit i.val = true),
      if (s.val.testBit i.val && x.val.testBit i.val) then (-1 : ℤ) else 1) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      have hfalse : s.val.testBit i.val = false :=
        Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
      simp [hfalse]
  rw [h1, mul_one]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have htrue : s.val.testBit i.val = true := (Finset.mem_filter.mp hi).2
  simp [htrue]

private lemma walshEval_decodeTernaryMask (n code : ℕ) (x : Fin (2 ^ n)) :
    walshEval (decodeTernaryMask n code) ((cubeCodeEquiv n).symm x) =
      fastWalshEval n code x.val := by
  rw [walshEval_def, ← Equiv.sum_comp (subsetCodeEquiv n).symm, sum_fin_eq_finSumInt,
    fastWalshEval]
  congr 1
  ext s
  have hs : subsetCodeEquiv n ((subsetCodeEquiv n).symm s) = s :=
    (subsetCodeEquiv n).apply_symm_apply s
  rw [decodeTernaryMask, hs, walshCharInt_subsetCodeEquiv_symm]

private lemma cert_of_fastCheckCert {n maxSupp r code : ℕ}
    (h : fastCheckCert n maxSupp r code = true) :
    IsTernaryPTF (fun x ↦ boolSign (decodeTruthTable n r x)) (decodeTernaryMask n code) ∧
      Odd (maskSupport (decodeTernaryMask n code)).card ∧
      (maskSupport (decodeTernaryMask n code)).card ≤ maxSupp := by
  unfold fastCheckCert at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, finAll_eq_true_iff] at h
  rcases h with ⟨⟨hodd_mod, hle⟩, hmargin⟩
  have hf_bool : IsBoolValued (fun x ↦ boolSign (decodeTruthTable n r x)) :=
    fun x ↦ boolSign_eq_one_or_neg_one _
  refine ⟨?_, ?_, ?_⟩
  · rw [isTernaryPTF_iff_pos_margin hf_bool]
    refine ⟨isTernaryWeight_decodeTernaryMask n code, fun x ↦ ?_⟩
    set k := cubeCodeEquiv n x
    have hk : (cubeCodeEquiv n).symm k = x := (cubeCodeEquiv n).symm_apply_apply x
    rw [← hk, ← cast_walshEval, walshEval_decodeTernaryMask]
    have hm := hmargin k
    have hsign : boolSign (decodeTruthTable n r ((cubeCodeEquiv n).symm k)) =
        (((if r.testBit k.val then (-1 : ℤ) else 1) : ℤ) : ℝ) := by
      simp only [decodeTruthTable_apply, (cubeCodeEquiv n).apply_symm_apply]
      cases r.testBit k.val <;> simp
    rw [hsign, ← Int.cast_mul]
    have hm_real : (1 : ℝ) ≤
        ((((if r.testBit k.val then (-1 : ℤ) else 1) * fastWalshEval n code k.val : ℤ)) : ℝ) := by
      exact_mod_cast hm
    linarith
  · rw [card_maskSupport_decodeTernaryMask]
    exact Nat.odd_iff.mpr hodd_mod
  · rw [card_maskSupport_decodeTernaryMask]
    exact hle

/-- Bridge from any Boolean-valued real function $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to
\mathbb{R}$ to its underlying Boolean truth table `b` with $f(x) = \mathrm{boolSign}(b(x))$. -/
private lemma exists_boolTruthTable_of_isBoolValued {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolValued f) :
    ∃ b : (Fin n → Bool) → Bool, f = fun x ↦ boolSign (b x) := by
  refine ⟨fun x ↦ decide (f x < 0), ?_⟩
  ext x
  dsimp only
  rcases hf x with hx | hx
  · rw [hx]
    have hd : decide ((1 : ℝ) < 0) = false := decide_eq_false (by norm_num)
    rw [hd, boolSign_false]
  · rw [hx]
    have hd : decide ((-1 : ℝ) < 0) = true := decide_eq_true (by norm_num)
    rw [hd, boolSign_true]

/-- Real $\{-1, +1\}$-valued function corresponding to the $i$-th canonical $n = 4$ NPN
representative `rep4 i`. -/
def rep4Fun (i : Fin 222) (x : Fin 4 → Bool) : ℝ :=
  boolSign (rep4 i x)

lemma rep4Fun_def (i : Fin 222) (x : Fin 4 → Bool) :
    rep4Fun i x = boolSign (rep4 i x) := by rfl

/-- Certified odd-support ($\le 9$) ternary Walsh weight mask for `rep4Fun i`. -/
def mask4 (i : Fin 222) : Finset (Fin 4) → ℤ :=
  decodeTernaryMask 4 (mask4At i.val)

lemma mask4_def (i : Fin 222) :
    mask4 i = decodeTernaryMask 4 (mask4At i.val) := by rfl

/-- Each of the $222$ canonical $n = 4$ NPN representatives admits an explicit ternary PTF mask
with odd support of size at most $9$. -/
theorem mask4_cert (i : Fin 222) :
    IsTernaryPTF (rep4Fun i) (mask4 i) ∧
      Odd (maskSupport (mask4 i)).card ∧
      (maskSupport (mask4 i)).card ≤ 9 := by
  have hc := cert_of_fastCheckCert (checkCert_rep4 i)
  have hfun : (fun x ↦ boolSign (decodeTruthTable 4 (rep4At i.val) x)) = rep4Fun i := by
    ext x; rw [rep4Fun_def, rep4_def]
  rw [hfun, ← mask4_def i] at hc
  exact hc

/-- Every Boolean-valued function $f : (\mathrm{Fin}\,4 \to \mathrm{Bool}) \to \mathbb{R}$ admits
a ternary Walsh-threshold representation with odd support of cardinality at most $9$. -/
theorem exists_odd_le_nine_ternaryPTF_fin4 {f : (Fin 4 → Bool) → ℝ} (hf : IsBoolValued f) :
    ∃ w : Finset (Fin 4) → ℤ,
      IsTernaryPTF f w ∧ Odd (maskSupport w).card ∧ (maskSupport w).card ≤ 9 := by
  obtain ⟨b, rfl⟩ := exists_boolTruthTable_of_isBoolValued hf
  obtain ⟨i, hbi⟩ := exists_mem_orbit_rep4 b
  obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hbi
  obtain ⟨hptf, hodd, hle⟩ := mask4_cert i
  refine ⟨npnActMask g (mask4 i), ?_, ?_, ?_⟩
  · rw [boolSign_npnActBool]
    exact isTernaryPTF_npnActMask g hptf
  · rwa [card_maskSupport_npnActMask]
  · rwa [card_maskSupport_npnActMask]

/-- Every Boolean-valued function $f : (\mathrm{Fin}\,3 \to \mathrm{Bool}) \to \mathbb{R}$ admits
a ternary Walsh-threshold representation with odd support of cardinality at most $5$. -/
theorem exists_odd_le_five_ternaryPTF_fin3 {f : (Fin 3 → Bool) → ℝ} (hf : IsBoolValued f) :
    ∃ w : Finset (Fin 3) → ℤ,
      IsTernaryPTF f w ∧ Odd (maskSupport w).card ∧ (maskSupport w).card ≤ 5 := by
  obtain ⟨b, rfl⟩ := exists_boolTruthTable_of_isBoolValued hf
  obtain ⟨i, hbi⟩ := exists_mem_orbit_rep3 b
  obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hbi
  obtain ⟨hptf, hodd, hle⟩ := cert_of_fastCheckCert (checkCert_rep3 i)
  refine ⟨npnActMask g (decodeTernaryMask 3 (mask3CodeList.getD i.val 0)), ?_, ?_, ?_⟩
  · rw [boolSign_npnActBool, rep3_def]
    exact isTernaryPTF_npnActMask g hptf
  · rwa [card_maskSupport_npnActMask]
  · rwa [card_maskSupport_npnActMask]

private lemma exists_odd_le_one_ternaryPTF_fin0 {f : (Fin 0 → Bool) → ℝ} (hf : IsBoolValued f) :
    ∃ w : Finset (Fin 0) → ℤ,
      IsTernaryPTF f w ∧ Odd (maskSupport w).card ∧ (maskSupport w).card ≤ 1 := by
  obtain ⟨b, rfl⟩ := exists_boolTruthTable_of_isBoolValued hf
  let k : Fin 2 := truthTableEquiv 0 b
  have hb : b = decodeTruthTable 0 k.val := by
    rw [← truthTableEquiv_symm_eq_decodeTruthTable 0 k]
    exact ((truthTableEquiv 0).symm_apply_apply b).symm
  rw [hb]
  exact ⟨decodeTernaryMask 0 (mask0CodeList.getD k.val 0), cert_of_fastCheckCert (checkCert_fin0 k)⟩

private lemma exists_odd_le_one_ternaryPTF_fin1 {f : (Fin 1 → Bool) → ℝ} (hf : IsBoolValued f) :
    ∃ w : Finset (Fin 1) → ℤ,
      IsTernaryPTF f w ∧ Odd (maskSupport w).card ∧ (maskSupport w).card ≤ 1 := by
  obtain ⟨b, rfl⟩ := exists_boolTruthTable_of_isBoolValued hf
  let k : Fin 4 := truthTableEquiv 1 b
  have hb : b = decodeTruthTable 1 k.val := by
    rw [← truthTableEquiv_symm_eq_decodeTruthTable 1 k]
    exact ((truthTableEquiv 1).symm_apply_apply b).symm
  rw [hb]
  exact ⟨decodeTernaryMask 1 (mask1CodeList.getD k.val 0), cert_of_fastCheckCert (checkCert_fin1 k)⟩

private lemma exists_odd_le_three_ternaryPTF_fin2 {f : (Fin 2 → Bool) → ℝ} (hf : IsBoolValued f) :
    ∃ w : Finset (Fin 2) → ℤ,
      IsTernaryPTF f w ∧ Odd (maskSupport w).card ∧ (maskSupport w).card ≤ 3 := by
  obtain ⟨b, rfl⟩ := exists_boolTruthTable_of_isBoolValued hf
  let k : Fin 16 := truthTableEquiv 2 b
  have hb : b = decodeTruthTable 2 k.val := by
    rw [← truthTableEquiv_symm_eq_decodeTruthTable 2 k]
    exact ((truthTableEquiv 2).symm_apply_apply b).symm
  rw [hb]
  exact ⟨decodeTernaryMask 2 (mask2CodeList.getD k.val 0), cert_of_fastCheckCert (checkCert_fin2 k)⟩

/-- Every Boolean-valued function $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$ in
dimension $n \le 4$ admits a ternary Walsh-threshold representation with odd support of
cardinality at most $9$. -/
theorem exists_odd_le_nine_ternaryPTF_of_le_four {n : ℕ} (hn : n ≤ 4)
    {f : (Fin n → Bool) → ℝ} (hf : IsBoolValued f) :
    ∃ w : Finset (Fin n) → ℤ,
      IsTernaryPTF f w ∧ Odd (maskSupport w).card ∧ (maskSupport w).card ≤ 9 := by
  rcases n with _ | _ | _ | _ | _ | n
  · obtain ⟨w, hw, hodd, hle⟩ := exists_odd_le_one_ternaryPTF_fin0 hf
    exact ⟨w, hw, hodd, by omega⟩
  · obtain ⟨w, hw, hodd, hle⟩ := exists_odd_le_one_ternaryPTF_fin1 hf
    exact ⟨w, hw, hodd, by omega⟩
  · obtain ⟨w, hw, hodd, hle⟩ := exists_odd_le_three_ternaryPTF_fin2 hf
    exact ⟨w, hw, hodd, by omega⟩
  · obtain ⟨w, hw, hodd, hle⟩ := exists_odd_le_five_ternaryPTF_fin3 hf
    exact ⟨w, hw, hodd, by omega⟩
  · exact exists_odd_le_nine_ternaryPTF_fin4 hf
  · omega

/-- **Ternary Walsh-Threshold Universality through $n = 4$**: every Boolean-valued function
$f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$ with $n \le 4$ admits a ternary weight
vector $w \in \{-1, 0, +1\}^{2^n}$ such that $\mathrm{sign}(H_n w) = f$. -/
theorem hasTernaryPTF_of_le_four {n : ℕ} (hn : n ≤ 4) {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolValued f) : HasTernaryPTF f := by
  obtain ⟨w, hw, _, _⟩ := exists_odd_le_nine_ternaryPTF_of_le_four hn hf
  exact hasTernaryPTF_iff.mpr ⟨w, hw⟩

end

end Papers.arxiv_2605_01637
end
