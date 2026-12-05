module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vince Knight, "The Vote-Left Equilibrium: A
   Deterministic Coordination Strategy for the Faithful in The Traitors", arXiv:2605.10233 (v1),
   https://arxiv.org/abs/2605.10233. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10233.Recurrences
public import Papers.arxiv_2605_10233.Equilibrium
import Mathlib.Tactic

/-!
# Numerical Evaluation, Table 1, and Extensions (Sections 5, 6, and 7)

This module formalizes Section 5 (`sec:sim`, Table 1 `tab:paramsweep`), Section 6
(`sec:discussion`), and Section 7 of Vince Knight, *"The Vote-Left Equilibrium: A Deterministic
Coordination Strategy for the Faithful in The Traitors"* (`arXiv:2605.10233v1`), building on
`Recurrences` (`rvcWinProb`, `vlOptWinProb`) and `Equilibrium` (`theorem1_voteLeft_is_BNE`):

* **Uniform-target late-game collusion at $m = 1, n \in \{3, 4\}$**: Combinatorial derivation
  of the day-phase Faithful banishment probability `uniformTargetSingleTraitorDayBanishProb` from
  `subsetBanishProb` over `cfg.faithful`, proving it equals `uniformTargetSingleTraitorLateWinProb`
  ($5/6$ at $(3, 1)$, $11/12$ at $(4, 1)$), and defining the uniform-target recurrence
  `vlOptUniformTargetWinProb`.
* **Table 1 (`tab:paramsweep`) and sandwich hierarchy**: Proof of
  $w(n, m) \le w_{\dagger,\mathrm{unif}}(n, m) \le w_\dagger(n, m)$
  (`migdalWinProb_le_vlOptUniformTargetWinProb_and_le_vlOptWinProb`), exact rational evaluations
  for all 13 rows of Table 1 (`table1_vlOptUniformTargetWinProb_small_configs`,
  `table1_vlOptUniformTargetWinProb_televised_configs`), strict-gap comparison against Equation (4)
  (`table1_uniformTarget_strictly_lt_prop3`), 3-decimal rounding verification against
  `tab_paramsweep.tex` (`table1_decimal_rounding_check`), and the Section 7 6–11 percentage-point
  late-game Traitor gain (`televised_lateGame_traitor_gain_six_to_eleven_percent`).
* **Section 6 (`sec:discussion`, lines 698–712)**: Mid-game recruitment transition
  $(n_t, m_t) \mapsto (n_t, m_t + 1)$ (`postRecruitmentState`), the recruitment rationality
  threshold $n_t > 2(m_t + 1) + 2 = 2m_t + 4$ (`recruitment_preserves_BNE`), and late-recruitment
  entry into the collusion region (`late_recruitment_triggers_collusion`).
-/

public section

namespace Papers.arxiv_2605_10233

open Finset

/-! ## Section 5: Table 1 (`tab:paramsweep`) and Uniform-Target Late-Game Collusion -/

/-- **Uniform-random Faithful target selection in the late-game phase ($m = 1$)**:
In any configuration `cfg : TraitorsGameConfig n 1` ($n \ge 3$) with sole Traitor `t`, if all
Faithful comply with `voteLeftPerm n` while `t` chooses a Faithful target $k \in F$ uniformly at
random, then `k = L(t)` reproduces full Vote-Left compliance (Faithful banishment probability
$(n - 1)/n$) while each of the remaining $n - 2$ choices $k \ne L(t)$ forces Faithful banishment
with probability $1$. -/
def uniformTargetSingleTraitorDayBanishProb {n : ℕ} (cfg : TraitorsGameConfig n 1) : ℚ :=
  (1 / (cfg.faithful.card : ℚ)) *
    ∑ k ∈ cfg.faithful,
      subsetBanishProb (fun i => if i ∈ cfg.faithful then voteLeftPerm n i else k) cfg.faithful

/-- Closed-form single-Traitor late-game win probability under uniform-random Faithful target
selection: $\frac{1}{n - 1} \cdot \frac{n - 1}{n} + \frac{n - 2}{n - 1} \cdot 1 =
1 - \frac{1}{n(n - 1)}$.

Source correspondence: Proposition 3 (`prop:vlopt`) and Table 1 (`tab:paramsweep`); see
`README.md#formalization-notes`. -/
def uniformTargetSingleTraitorLateWinProb (n : ℕ) : ℚ :=
  (1 / ((n - 1 : ℕ) : ℚ)) * (((n - 1 : ℕ) : ℚ) / (n : ℚ)) +
    (((n - 2 : ℕ) : ℚ) / ((n - 1 : ℕ) : ℚ)) * 1

/-- Combinatorial derivation equating `uniformTargetSingleTraitorDayBanishProb cfg` for any
`cfg : TraitorsGameConfig n 1` ($n \ge 3$) with `uniformTargetSingleTraitorLateWinProb n`. -/
theorem uniformTargetSingleTraitorDayBanishProb_eq {n : ℕ} (hn : 3 ≤ n)
    (cfg : TraitorsGameConfig n 1) :
    uniformTargetSingleTraitorDayBanishProb cfg = uniformTargetSingleTraitorLateWinProb n := by
  have : NeZero n := ⟨by omega⟩
  rcases Finset.card_eq_one.mp cfg.card_traitors with ⟨t, ht⟩
  let kL : Fin n := voteLeftPerm n t
  have hkL_ne : kL ≠ t := voteLeftPerm_mem_derangements (by omega : 2 ≤ n) t
  have hkL_mem : kL ∈ cfg.faithful := by
    rw [TraitorsGameConfig.mem_faithful_iff, ht, mem_singleton]
    exact hkL_ne
  have hsdiff : Finset.univ \ cfg.faithful = cfg.traitors := by
    ext x; simp [TraitorsGameConfig.mem_faithful_iff]
  have hterm_kL :
      subsetBanishProb (fun i => if i ∈ cfg.faithful then voteLeftPerm n i else kL) cfg.faithful =
        ((n - 1 : ℕ) : ℚ) / (n : ℚ) := by
    have hprof :
        (fun i => if i ∈ cfg.faithful then voteLeftPerm n i else kL) = voteLeftProfile n := by
      ext i
      by_cases hi : i ∈ cfg.faithful
      · simp [hi, voteLeftProfile_apply]
      · have hit : i = t := by
          have : i ∈ cfg.traitors := by simpa [TraitorsGameConfig.mem_faithful_iff] using hi
          rw [ht, mem_singleton] at this
          exact this
        subst hit
        simp [hi, kL, voteLeftProfile_apply]
    rw [hprof, subsetBanishProb_voteLeftProfile_faithful cfg]
  have hterm_ne :
      ∀ k ∈ cfg.faithful.erase kL,
        subsetBanishProb (fun i => if i ∈ cfg.faithful then voteLeftPerm n i else k)
          cfg.faithful = 1 := by
    intro k hk
    have hk_ne : k ≠ kL := (mem_erase.mp hk).1
    have hkF : k ∈ cfg.faithful := (mem_erase.mp hk).2
    have htF : t ∉ cfg.faithful := by
      rw [TraitorsGameConfig.mem_faithful_iff, ht, mem_singleton]; simp
    have hcoll :
        2 ≤ (Finset.univ \ cfg.faithful).card ∨
          ∃ t' : Fin n, t' ∉ cfg.faithful ∧ (Finset.univ \ cfg.faithful) = {t'} ∧
            k ≠ voteLeftPerm n t' :=
      Or.inr ⟨t, htF, by rw [hsdiff, ht], hk_ne⟩
    exact (voteLeft_collusion_forces_faithful_banishment cfg.faithful k
      (fun i => if i ∈ cfg.faithful then voteLeftPerm n i else k) hkF
      (fun i hi => by simp [hi]) (fun i hi => by simp [hi]) hcoll).2.2
  have hsum :
      (∑ k ∈ cfg.faithful,
          subsetBanishProb (fun i => if i ∈ cfg.faithful then voteLeftPerm n i else k)
            cfg.faithful) =
        ((n - 1 : ℕ) : ℚ) / (n : ℚ) + ((n - 2 : ℕ) : ℚ) * 1 := by
    rw [← Finset.add_sum_erase cfg.faithful _ hkL_mem, hterm_kL,
      Finset.sum_congr rfl hterm_ne, Finset.sum_const,
      Finset.card_erase_of_mem hkL_mem, cfg.card_faithful, nsmul_eq_mul]
    have hsub : ((n - 1 - 1 : ℕ) : ℚ) = ((n - 2 : ℕ) : ℚ) := by rfl
    rw [hsub]
  unfold uniformTargetSingleTraitorDayBanishProb uniformTargetSingleTraitorLateWinProb
  rw [hsum, cfg.card_faithful]
  ring

theorem uniformTargetSingleTraitorLateWinProb_3 :
    uniformTargetSingleTraitorLateWinProb 3 = 5 / 6 := by
  norm_num [uniformTargetSingleTraitorLateWinProb]

theorem uniformTargetSingleTraitorLateWinProb_4 :
    uniformTargetSingleTraitorLateWinProb 4 = 11 / 12 := by
  norm_num [uniformTargetSingleTraitorLateWinProb]

/-- The uniform-target late-game collusion recurrence $w_{\dagger,\mathrm{unif}}(n, m)$ that
generates the exact $w_\dagger$ column of Table 1 (`tab:paramsweep`): identical to Equation (4)
(`vlOptWinProb`) except at the single-Traitor late-game boundary states $(3, 1)$ (where
$w_{\dagger,\mathrm{unif}}(3, 1) = 5/6$) and $(4, 1)$ (where
$w_{\dagger,\mathrm{unif}}(4, 1) = 11/12$).

Source correspondence: Table 1 (`tab:paramsweep`, `tab_paramsweep.tex`) and Proposition 3
(`prop:vlopt`); see `README.md#formalization-notes`. -/
def vlOptUniformTargetWinProb : ℕ → ℕ → ℚ
  | _, 0 => 0
  | n, m + 1 =>
    if n ≤ 2 * (m + 1) then
      1
    else if n ≤ 2 * (m + 1) + 2 then
      if m = 0 then
        uniformTargetSingleTraitorLateWinProb n
      else
        1
    else
      ((n - (m + 1) : ℚ) / (n : ℚ)) * vlOptUniformTargetWinProb (n - 2) (m + 1) +
        (((m + 1 : ℕ) : ℚ) / (n : ℚ)) * vlOptUniformTargetWinProb (n - 2) m
termination_by n _ => n
decreasing_by
  all_goals omega

@[simp]
theorem vlOptUniformTargetWinProb_zero_right (n : ℕ) :
    vlOptUniformTargetWinProb n 0 = 0 := by
  unfold vlOptUniformTargetWinProb
  rfl

theorem vlOptUniformTargetWinProb_3_1 :
    vlOptUniformTargetWinProb 3 1 = 5 / 6 := by
  norm_num [vlOptUniformTargetWinProb, uniformTargetSingleTraitorLateWinProb]

theorem vlOptUniformTargetWinProb_4_1 :
    vlOptUniformTargetWinProb 4 1 = 11 / 12 := by
  norm_num [vlOptUniformTargetWinProb, uniformTargetSingleTraitorLateWinProb]

theorem vlOptUniformTargetWinProb_of_two_mul_add_two_lt {n m : ℕ} (hlt : 2 * m + 2 < n) :
    vlOptUniformTargetWinProb n m =
      ((n - m : ℚ) / (n : ℚ)) * vlOptUniformTargetWinProb (n - 2) m +
        ((m : ℚ) / (n : ℚ)) * vlOptUniformTargetWinProb (n - 2) (m - 1) := by
  cases m with
  | zero => simp
  | succ m =>
    have hnot1 : ¬ n ≤ 2 * (m + 1) := by omega
    have hnot2 : ¬ n ≤ 2 * (m + 1) + 2 := by omega
    conv_lhs => unfold vlOptUniformTargetWinProb
    simp [hnot1, hnot2]

/-- For every state $(n, m)$, the uniform-target late-game collusion win probability satisfies the
sandwich inequality $w(n, m) \le w_{\dagger,\mathrm{unif}}(n, m) \le w_\dagger(n, m)$.

Source correspondence: Section 5 (Figure 6D–E and Figure 7A/D) and Table 1 (`tab:paramsweep`). -/
theorem migdalWinProb_le_vlOptUniformTargetWinProb_and_le_vlOptWinProb (n : ℕ) :
    ∀ m : ℕ,
      migdalWinProb n m ≤ vlOptUniformTargetWinProb n m ∧
        vlOptUniformTargetWinProb n m ≤ vlOptWinProb n m := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m
    cases m with
    | zero => simp
    | succ m =>
      by_cases hle1 : n ≤ 2 * (m + 1)
      · have hm : m + 1 ≠ 0 := Nat.succ_ne_zero m
        have hle2 : n ≤ 2 * (m + 1) + 2 := by omega
        rw [migdalWinProb_of_le_two_mul hm hle1,
          vlOptWinProb_of_le_two_mul_add_two hm hle2]
        unfold vlOptUniformTargetWinProb
        simp [hle1]
      · by_cases hle2 : n ≤ 2 * (m + 1) + 2
        · have hm : m + 1 ≠ 0 := Nat.succ_ne_zero m
          rw [vlOptWinProb_of_le_two_mul_add_two hm hle2]
          by_cases hm0 : m = 0
          · subst hm0
            have hn34 : n = 3 ∨ n = 4 := by omega
            rcases hn34 with rfl | rfl
            · rw [migdalWinProb_3_1, vlOptUniformTargetWinProb_3_1]
              constructor <;> norm_num
            · rw [migdalWinProb_4_1, vlOptUniformTargetWinProb_4_1]
              constructor <;> norm_num
          · have hunif : vlOptUniformTargetWinProb n (m + 1) = 1 := by
              unfold vlOptUniformTargetWinProb
              simp [hle1, hle2, hm0]
            rw [hunif]
            exact ⟨migdalWinProb_le_one n (m + 1), le_rfl⟩
        · have hlt : 2 * (m + 1) + 2 < n := Nat.lt_of_not_ge hle2
          rw [migdalWinProb_of_two_mul_lt (by omega),
            vlOptUniformTargetWinProb_of_two_mul_add_two_lt hlt,
            vlOptWinProb_of_two_mul_add_two_lt hlt]
          have hn2 : n - 2 < n := by omega
          have h1 := ih (n - 2) hn2 (m + 1)
          have h2 := ih (n - 2) hn2 m
          have hnm : (0 : ℚ) ≤ (n - ↑(m + 1) : ℚ) / (n : ℚ) := by
            apply div_nonneg
            · exact sub_nonneg.mpr (by exact_mod_cast (by omega : m + 1 ≤ n))
            · exact Nat.cast_nonneg n
          have hmn : (0 : ℚ) ≤ ((m + 1 : ℕ) : ℚ) / (n : ℚ) := by positivity
          simp only [Nat.add_sub_cancel]
          constructor <;> gcongr <;> [exact h1.1; exact h2.1; exact h1.2; exact h2.2]

/-- Exact rational values of `vlOptUniformTargetWinProb` matching all 6 small-configuration rows of
the $w_\dagger$ column in Table 1 (`tab:paramsweep`, `tab_paramsweep.tex` lines 5–10).

Source correspondence: Table 1 (`tab:paramsweep`, `tab_paramsweep.tex` lines 5–10). -/
theorem table1_vlOptUniformTargetWinProb_small_configs :
    vlOptUniformTargetWinProb 7 2 = 19 / 21 ∧
      vlOptUniformTargetWinProb 8 2 = 271 / 288 ∧
      vlOptUniformTargetWinProb 9 3 = 61 / 63 ∧
      vlOptUniformTargetWinProb 10 3 = 943 / 960 ∧
      vlOptUniformTargetWinProb 11 3 = 215 / 231 ∧
      vlOptUniformTargetWinProb 11 5 = 1 := by
  norm_num [vlOptUniformTargetWinProb, uniformTargetSingleTraitorLateWinProb]

/-- Exact rational values of `vlOptUniformTargetWinProb` matching all 7 televised rows of the
$w_\dagger$ column in Table 1 (`tab:paramsweep`, `tab_paramsweep.tex` lines 12–18).

Source correspondence: Table 1 (`tab:paramsweep`, `tab_paramsweep.tex` lines 12–18). -/
theorem table1_vlOptUniformTargetWinProb_televised_configs :
    vlOptUniformTargetWinProb 15 2 = 881 / 1287 ∧
      vlOptUniformTargetWinProb 20 3 = 70483 / 81920 ∧
      vlOptUniformTargetWinProb 22 3 = 3628715 / 4325376 ∧
      vlOptUniformTargetWinProb 24 3 = 1287953 / 1572864 ∧
      vlOptUniformTargetWinProb 25 3 = 2469689 / 3380195 ∧
      vlOptUniformTargetWinProb 22 4 = 227903 / 245760 ∧
      vlOptUniformTargetWinProb 25 4 = 124853 / 146965 := by
  norm_num [vlOptUniformTargetWinProb, uniformTargetSingleTraitorLateWinProb]

/-- Verification that all 13 `migdalWinProb` ($w$) values and all 13 `vlOptUniformTargetWinProb`
($w_\dagger$) values match the 3-decimal-place figures printed in Table 1 (`tab_paramsweep.tex`,
lines 5–18) within rounding tolerance $< 5 \times 10^{-4}$.

Source correspondence: Table 1 (`tab:paramsweep`, `tab_paramsweep.tex` lines 5–18). -/
theorem table1_decimal_rounding_check :
    (|migdalWinProb 7 2 - 771 / 1000| < 5 / 10000 ∧
      |migdalWinProb 8 2 - 844 / 1000| < 5 / 10000 ∧
      |migdalWinProb 9 3 - 886 / 1000| < 5 / 10000 ∧
      |migdalWinProb 10 3 - 931 / 1000| < 5 / 10000 ∧
      |migdalWinProb 11 3 - 835 / 1000| < 5 / 10000 ∧
      |migdalWinProb 11 5 - 988 / 1000| < 5 / 10000 ∧
      |migdalWinProb 15 2 - 570 / 1000| < 5 / 10000 ∧
      |migdalWinProb 20 3 - 776 / 1000| < 5 / 10000 ∧
      |migdalWinProb 22 3 - 752 / 1000| < 5 / 10000 ∧
      |migdalWinProb 24 3 - 731 / 1000| < 5 / 10000 ∧
      |migdalWinProb 25 3 - 625 / 1000| < 5 / 10000 ∧
      |migdalWinProb 22 4 - 864 / 1000| < 5 / 10000 ∧
      |migdalWinProb 25 4 - 754 / 1000| < 5 / 10000) ∧
    (|vlOptUniformTargetWinProb 7 2 - 905 / 1000| < 5 / 10000 ∧
      |vlOptUniformTargetWinProb 8 2 - 941 / 1000| < 5 / 10000 ∧
      |vlOptUniformTargetWinProb 9 3 - 968 / 1000| < 5 / 10000 ∧
      |vlOptUniformTargetWinProb 10 3 - 982 / 1000| < 5 / 10000 ∧
      |vlOptUniformTargetWinProb 11 3 - 931 / 1000| < 5 / 10000 ∧
      |vlOptUniformTargetWinProb 11 5 - 1000 / 1000| < 5 / 10000 ∧
      |vlOptUniformTargetWinProb 15 2 - 685 / 1000| < 5 / 10000 ∧
      |vlOptUniformTargetWinProb 20 3 - 860 / 1000| < 5 / 10000 ∧
      |vlOptUniformTargetWinProb 22 3 - 839 / 1000| < 5 / 10000 ∧
      |vlOptUniformTargetWinProb 24 3 - 819 / 1000| < 5 / 10000 ∧
      |vlOptUniformTargetWinProb 25 3 - 731 / 1000| < 5 / 10000 ∧
      |vlOptUniformTargetWinProb 22 4 - 927 / 1000| < 5 / 10000 ∧
      |vlOptUniformTargetWinProb 25 4 - 850 / 1000| < 5 / 10000) := by
  rw [migdalWinProb_7_2, migdalWinProb_8_2, migdalWinProb_9_3, migdalWinProb_10_3,
    migdalWinProb_11_3, migdalWinProb_11_5, migdalWinProb_15_2, migdalWinProb_20_3,
    migdalWinProb_22_3, migdalWinProb_24_3, migdalWinProb_25_3, migdalWinProb_22_4,
    migdalWinProb_25_4]
  rcases table1_vlOptUniformTargetWinProb_small_configs with
    ⟨h7, h8, h9, h10, h11_3, h11_5⟩
  rcases table1_vlOptUniformTargetWinProb_televised_configs with
    ⟨h15, h20, h22_3, h24, h25_3, h22_4, h25_4⟩
  rw [h7, h8, h9, h10, h11_3, h11_5, h15, h20, h22_3, h24, h25_3, h22_4, h25_4]
  constructor <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Strict gap $w_{\dagger,\mathrm{unif}}(n, m) < w_\dagger(n, m)$ across the 12 Table 1
configurations with $m < 5$ (while $w_{\dagger,\mathrm{unif}}(11, 5) = w_\dagger(11, 5) = 1$),
highlighting the difference between uniform-random and off-protocol single-Traitor late-game
target selection at $(3, 1)$ and $(4, 1)$.

Source correspondence: Proposition 3 (`prop:vlopt`, Equation `eq:vlopt`) and Table 1
(`tab:paramsweep`); see `README.md#formalization-notes`. -/
theorem table1_uniformTarget_strictly_lt_prop3 :
    (vlOptUniformTargetWinProb 7 2 < vlOptWinProb 7 2 ∧
      vlOptUniformTargetWinProb 8 2 < vlOptWinProb 8 2 ∧
      vlOptUniformTargetWinProb 9 3 < vlOptWinProb 9 3 ∧
      vlOptUniformTargetWinProb 10 3 < vlOptWinProb 10 3 ∧
      vlOptUniformTargetWinProb 11 3 < vlOptWinProb 11 3 ∧
      vlOptUniformTargetWinProb 11 5 = vlOptWinProb 11 5) ∧
    (vlOptUniformTargetWinProb 15 2 < vlOptWinProb 15 2 ∧
      vlOptUniformTargetWinProb 20 3 < vlOptWinProb 20 3 ∧
      vlOptUniformTargetWinProb 22 3 < vlOptWinProb 22 3 ∧
      vlOptUniformTargetWinProb 24 3 < vlOptWinProb 24 3 ∧
      vlOptUniformTargetWinProb 25 3 < vlOptWinProb 25 3 ∧
      vlOptUniformTargetWinProb 22 4 < vlOptWinProb 22 4 ∧
      vlOptUniformTargetWinProb 25 4 < vlOptWinProb 25 4) := by
  rcases table1_vlOptUniformTargetWinProb_small_configs with
    ⟨hu7, hu8, hu9, hu10, hu11_3, hu11_5⟩
  rcases table1_vlOptUniformTargetWinProb_televised_configs with
    ⟨hu15, hu20, hu22_3, hu24, hu25_3, hu22_4, hu25_4⟩
  rcases prop3_vlOptWinProb_exact_values with
    ⟨hp7, hp8, hp9, hp10, hp11_3, hp11_5, hp15, hp20, hp22_3, hp24, hp25_3, hp22_4, hp25_4⟩
  rw [hu7, hu8, hu9, hu10, hu11_3, hu11_5, hu15, hu20, hu22_3, hu24, hu25_3, hu22_4, hu25_4,
    hp7, hp8, hp9, hp10, hp11_3, hp11_5, hp15, hp20, hp22_3, hp24, hp25_3, hp22_4, hp25_4]
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- **Section 7 quantitative conclusion (lines 754–757)**: Across the six televised configurations
$(n, m) \in \{(20, 3), (22, 3), (24, 3), (25, 3), (22, 4), (25, 4)\}$ in Table 1, the Traitor gain
$w_{\dagger,\mathrm{unif}}(n, m) - w(n, m)$ from late-game deviation over the compliance baseline
lies between $6$ and $11$ percentage points ($0.06 \le w_{\dagger,\mathrm{unif}} - w \le 0.11$).

Source correspondence: Section 7 (Conclusion, lines 754–757) and Table 1 (`tab:paramsweep`). -/
theorem televised_lateGame_traitor_gain_six_to_eleven_percent :
    (6 / 100 : ℚ) ≤ vlOptUniformTargetWinProb 20 3 - migdalWinProb 20 3 ∧
      vlOptUniformTargetWinProb 20 3 - migdalWinProb 20 3 ≤ 11 / 100 ∧
    (6 / 100 : ℚ) ≤ vlOptUniformTargetWinProb 22 3 - migdalWinProb 22 3 ∧
      vlOptUniformTargetWinProb 22 3 - migdalWinProb 22 3 ≤ 11 / 100 ∧
    (6 / 100 : ℚ) ≤ vlOptUniformTargetWinProb 24 3 - migdalWinProb 24 3 ∧
      vlOptUniformTargetWinProb 24 3 - migdalWinProb 24 3 ≤ 11 / 100 ∧
    (6 / 100 : ℚ) ≤ vlOptUniformTargetWinProb 25 3 - migdalWinProb 25 3 ∧
      vlOptUniformTargetWinProb 25 3 - migdalWinProb 25 3 ≤ 11 / 100 ∧
    (6 / 100 : ℚ) ≤ vlOptUniformTargetWinProb 22 4 - migdalWinProb 22 4 ∧
      vlOptUniformTargetWinProb 22 4 - migdalWinProb 22 4 ≤ 11 / 100 ∧
    (6 / 100 : ℚ) ≤ vlOptUniformTargetWinProb 25 4 - migdalWinProb 25 4 ∧
      vlOptUniformTargetWinProb 25 4 - migdalWinProb 25 4 ≤ 11 / 100 := by
  rw [migdalWinProb_20_3, migdalWinProb_22_3, migdalWinProb_24_3, migdalWinProb_25_3,
    migdalWinProb_22_4, migdalWinProb_25_4]
  rcases table1_vlOptUniformTargetWinProb_televised_configs with
    ⟨_, h20_3, h22_3, h24_3, h25_3, h22_4, h25_4⟩
  rw [h20_3, h22_3, h24_3, h25_3, h22_4, h25_4]
  norm_num

/-! ## Section 6: Discussion — Mid-Game Recruitment Rationality Threshold -/

/-- Mid-game recruitment state transition (Section 6, lines 698–703): when the Traitors recruit a
surviving Faithful player mid-game in state $s = (n_t, m_t)$, the recruited player joins the
Traitor coalition and the post-recruitment state is $(n_t, m_t + 1)$.

Source correspondence: Section 6 (`sec:discussion`, lines 698–703). -/
def postRecruitmentState (s : GameState) : GameState :=
  ⟨s.n, s.m + 1⟩

@[simp]
theorem postRecruitmentState_n (s : GameState) :
    (postRecruitmentState s).n = s.n := by
  unfold postRecruitmentState; rfl

@[simp]
theorem postRecruitmentState_m (s : GameState) :
    (postRecruitmentState s).m = s.m + 1 := by
  unfold postRecruitmentState; rfl

theorem postRecruitmentState_faithfulCount (s : GameState) :
    (postRecruitmentState s).faithfulCount = s.faithfulCount - 1 := by
  simp only [postRecruitmentState, GameState.faithfulCount_def]
  omega

/-- **Post-recruitment Vote-Left compliance rationality (Section 6, lines 700–704)**:
Compliance with Vote-Left ($\sigma^*$) remains a Bayesian Nash Equilibrium in the post-recruitment
state $(n_t, m_t + 1)$ whenever $n_t > 2(m_t + 1) + 2 = 2m_t + 4$.

Source correspondence: Section 6 (`sec:discussion`, lines 698–705) and Theorem 1 (`thm:pbe`). -/
theorem recruitment_preserves_BNE {n m : ℕ} (hrec : 2 * (m + 1) + 2 < n) :
    isMainGamePhase (postRecruitmentState ⟨n, m⟩).n (postRecruitmentState ⟨n, m⟩).m ∧
      sigmaDaggerDecision (postRecruitmentState ⟨n, m⟩).n
        (postRecruitmentState ⟨n, m⟩).m = .complyVoteLeft ∧
      IsBayesianNashEquilibriumSigmaStar
        (postRecruitmentState ⟨n, m⟩).n (postRecruitmentState ⟨n, m⟩).m := by
  dsimp [postRecruitmentState]
  exact ⟨(isMainGamePhase_iff n (m + 1)).mpr hrec,
    sigmaDaggerDecision_of_mainGame hrec,
    (theorem1_voteLeft_is_BNE hrec).1⟩

/-- **Late recruitment into the profitable-deviation region (Section 6, lines 704–708)**:
Whenever recruitment occurs in a pre-recruitment state $(n_t, m_t)$ satisfying
$2m_t + 2 < n_t \le 2(m_t + 1) + 2$ (i.e., $n_t \in \{2m_t + 3, 2m_t + 4\}$), the pre-recruitment
state lies in the main-game compliance region (`sigmaDaggerDecision n m = .complyVoteLeft` and
$\sigma^*$ is a BNE), whereas recruitment pushes the post-recruitment state $(n_t, m_t + 1)$ into
the late-game phase (`isLateGamePhase n (m + 1)`), switching the optimal Traitor strategy
$\sigma^\dagger$ to `.collude`.

Source correspondence: Section 6 (`sec:discussion`, lines 704–708). -/
theorem late_recruitment_triggers_collusion {n m : ℕ}
    (hpre : 2 * m + 2 < n) (hpost : n ≤ 2 * (m + 1) + 2) :
    isMainGamePhase n m ∧
      sigmaDaggerDecision n m = .complyVoteLeft ∧
      IsBayesianNashEquilibriumSigmaStar n m ∧
      isLateGamePhase (postRecruitmentState ⟨n, m⟩).n (postRecruitmentState ⟨n, m⟩).m ∧
      sigmaDaggerDecision (postRecruitmentState ⟨n, m⟩).n
        (postRecruitmentState ⟨n, m⟩).m = .collude := by
  dsimp [postRecruitmentState]
  exact ⟨(isMainGamePhase_iff n m).mpr hpre,
    sigmaDaggerDecision_of_mainGame hpre,
    (theorem1_voteLeft_is_BNE hpre).1,
    (isLateGamePhase_iff n (m + 1)).mpr hpost,
    sigmaDaggerDecision_of_lateGame hpost⟩

end Papers.arxiv_2605_10233

end
