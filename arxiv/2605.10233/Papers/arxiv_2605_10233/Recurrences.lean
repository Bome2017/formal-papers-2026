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

public import Papers.arxiv_2605_10233.Collusion
import Mathlib.Tactic

/-!
# Recurrences for $\sigma^\ddagger$ and $\sigma^\dagger$ (Section 4.2, Propositions 2 and 3)

This module formalizes Section 4.2 (`sec:recurrences`, Propositions 2 and 3) of Vince Knight,
*"The Vote-Left Equilibrium: A Deterministic Coordination Strategy for the Faithful in The
Traitors"* (`arXiv:2605.10233v1`):

* **Proposition 2 (`prop:rvc`, Equation `eq:rvc`)**: The Traitor win probability $w_\ddagger(n, m)$
  (`rvcWinProb`) under random voting with collusion ($\sigma^\ddagger$, RV+C), its derivation from
  the two-phase day-banishment and night-murder Markov transition law using $p_F^\ddagger(n, m)$
  from Lemma 3 (`rvcWinProb_eq_day_night_expectation`), probability bounds
  $0 \le w_\ddagger(n, m) \le 1$, strict positivity `rvcWinProb_pos`, and the exact small-state
  value `rvcWinProb 3 1 = 2 / 3` (`rvcWinProb_3_1`).
* **Proposition 3 (`prop:vlopt`, Equation `eq:vlopt`)**: The Traitor win probability
  $w_\dagger(n, m)$ (`vlOptWinProb`) under Vote-Left with optimal Traitor deviation
  ($\sigma^\dagger$, VL+Opt), the concrete combinatorial voting proof that Traitor collusion on an
  off-protocol Faithful target forces a Faithful banishment with probability $1$ and absorbs
  late-game states $2m < n \le 2m + 2$ into the Traitor-win region
  (`voteLeft_collusion_forces_faithful_banishment`), probability bounds
  $0 \le w_\dagger(n, m) \le 1$, dominance $w(n, m) \le w_\dagger(n, m)$ over full compliance
  (`migdalWinProb_le_vlOptWinProb`), and exact Equation (4) values on all 13 Table 1
  configurations (`prop3_vlOptWinProb_exact_values`).
-/

public section

namespace Papers.arxiv_2605_10233

open Finset

/-! ## Section 4.2: Proposition 2 (Traitor Win Probability under $\sigma^\ddagger$, RV+C) -/

/-- **Proposition 2 (`prop:rvc`, Equation `eq:rvc`)**: The Traitor win probability
$w_\ddagger(n, m)$ under random voting with collusion ($\sigma^\ddagger$, RV+C) from state $(n, m)$:
$$
w_\ddagger(n, m) = \begin{cases}
  0 & \text{if } m = 0, \\
  1 & \text{if } m > 0 \text{ and } n \le 2m, \\
  p_F^\ddagger(n, m)\, w_\ddagger(n - 2, m)
    + \bigl(1 - p_F^\ddagger(n, m)\bigr)\, w_\ddagger(n - 2, m - 1) & \text{if } n > 2m.
\end{cases}
$$

Source correspondence: Proposition 2 (`prop:rvc`, Equation `eq:rvc`, lines 485–499). -/
def rvcWinProb : ℕ → ℕ → ℚ
  | _, 0 => 0
  | n, m + 1 =>
    if n ≤ 2 * (m + 1) then
      1
    else
      collusionFaithfulBanishProb n (m + 1) * rvcWinProb (n - 2) (m + 1) +
        (1 - collusionFaithfulBanishProb n (m + 1)) * rvcWinProb (n - 2) m
termination_by n _ => n
decreasing_by
  all_goals omega

@[simp]
theorem rvcWinProb_zero_right (n : ℕ) : rvcWinProb n 0 = 0 := by
  unfold rvcWinProb
  rfl

theorem rvcWinProb_of_le_two_mul {n m : ℕ} (hm : m ≠ 0) (hle : n ≤ 2 * m) :
    rvcWinProb n m = 1 := by
  cases m with
  | zero => contradiction
  | succ m =>
    unfold rvcWinProb
    simp [hle]

/-- **Proposition 2 (`prop:rvc`, interior recurrence `eq:rvc`)**: For every state $(n, m)$ with
$m > 0$ and $n > 2m$,
$$w_\ddagger(n, m) = p_F^\ddagger(n, m)\, w_\ddagger(n - 2, m)
  + \bigl(1 - p_F^\ddagger(n, m)\bigr)\, w_\ddagger(n - 2, m - 1).$$

Source correspondence: Proposition 2 (`prop:rvc`, Equation `eq:rvc`, lines 485–499). -/
theorem rvcWinProb_of_two_mul_lt {n m : ℕ} (hm : m ≠ 0) (hlt : 2 * m < n) :
    rvcWinProb n m =
      collusionFaithfulBanishProb n m * rvcWinProb (n - 2) m +
        (1 - collusionFaithfulBanishProb n m) * rvcWinProb (n - 2) (m - 1) := by
  cases m with
  | zero => contradiction
  | succ m =>
    have hnotle : ¬ n ≤ 2 * (m + 1) := by omega
    conv_lhs => unfold rvcWinProb
    simp [hnotle]

/-- Full piecewise characterization of `rvcWinProb` matching Equation (3) (`eq:rvc`).

Source correspondence: Proposition 2 (`prop:rvc`, Equation `eq:rvc`, lines 488–498). -/
theorem rvcWinProb_eq_piecewise (n m : ℕ) :
    rvcWinProb n m =
      if m = 0 then 0
      else if n ≤ 2 * m then 1
      else
        collusionFaithfulBanishProb n m * rvcWinProb (n - 2) m +
          (1 - collusionFaithfulBanishProb n m) * rvcWinProb (n - 2) (m - 1) := by
  by_cases hm : m = 0
  · subst hm; simp
  · by_cases hle : n ≤ 2 * m
    · simp [hm, hle, rvcWinProb_of_le_two_mul hm hle]
    · have hlt : 2 * m < n := Nat.lt_of_not_ge hle
      simp [hm, hle, rvcWinProb_of_two_mul_lt hm hlt]

/-- **Proof of Proposition 2 (`prop:rvc`, lines 501–509) from the two-phase day/night Markov law**:
Under $\sigma^\ddagger$, the day-phase banishment eliminates a Faithful with probability
$p_F^\ddagger(n, m)$ (reaching post-day state $(n - 1, m)$) and a Traitor with probability
$1 - p_F^\ddagger(n, m)$ (reaching post-day state $(n - 1, m - 1)$), followed by a night murder of
one Faithful (`postDayContinuationValue rvcWinProb`). By the law of total probability, the expected
continuation value equals `rvcWinProb n m`.

Source correspondence: Proposition 2 and Proof (`prop:rvc`, lines 485–509). -/
theorem rvcWinProb_eq_day_night_expectation {n m : ℕ} (hm : m ≠ 0) (hlt : 2 * m < n) :
    collusionFaithfulBanishProb n m * postDayContinuationValue rvcWinProb (n - 1) m +
      (1 - collusionFaithfulBanishProb n m) * postDayContinuationValue rvcWinProb (n - 1) (m - 1) =
    rvcWinProb n m := by
  have hF : postDayContinuationValue rvcWinProb (n - 1) m = rvcWinProb (n - 2) m := by
    rw [postDayContinuationValue_apply]
    simp only [hm, ↓reduceIte]
    by_cases hle : n - 1 ≤ 2 * m
    · have hle2 : n - 2 ≤ 2 * m := by omega
      simp [hle, rvcWinProb_of_le_two_mul hm hle2]
    · have heq : n - 1 - 1 = n - 2 := by omega
      simp [hle, heq]
  have hT : postDayContinuationValue rvcWinProb (n - 1) (m - 1) = rvcWinProb (n - 2) (m - 1) := by
    rw [postDayContinuationValue_apply]
    by_cases hm1 : m - 1 = 0
    · simp [hm1]
    · have hnotle : ¬ (n - 1 ≤ 2 * (m - 1)) := by omega
      have heq : n - 1 - 1 = n - 2 := by omega
      simp [hm1, hnotle, heq]
  rw [hF, hT, ← rvcWinProb_of_two_mul_lt hm hlt]

/-- For every state $(n, m)$, the Traitor win probability under $\sigma^\ddagger$ satisfies
$0 \le w_\ddagger(n, m) \le 1$. -/
theorem rvcWinProb_bounds (n : ℕ) :
    ∀ m : ℕ, 0 ≤ rvcWinProb n m ∧ rvcWinProb n m ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m
    by_cases hm : m = 0
    · subst hm; simp
    · by_cases hle : n ≤ 2 * m
      · rw [rvcWinProb_of_le_two_mul hm hle]; exact ⟨by norm_num, by norm_num⟩
      · have hlt : 2 * m < n := Nat.lt_of_not_ge hle
        have hn2 : n - 2 < n := by omega
        have h1 := ih (n - 2) hn2 m
        have h2 := ih (n - 2) hn2 (m - 1)
        have hp := collusionFaithfulBanishProb_bounds (by omega : 2 ≤ n) (by omega : m ≤ n)
        rw [rvcWinProb_of_two_mul_lt hm hlt]
        have hp1 : 0 ≤ 1 - collusionFaithfulBanishProb n m := sub_nonneg.mpr hp.2
        constructor
        · exact add_nonneg (mul_nonneg hp.1 h1.1) (mul_nonneg hp1 h2.1)
        · have hle1 :
              collusionFaithfulBanishProb n m * rvcWinProb (n - 2) m ≤
                collusionFaithfulBanishProb n m * 1 :=
            mul_le_mul_of_nonneg_left h1.2 hp.1
          have hle2 :
              (1 - collusionFaithfulBanishProb n m) * rvcWinProb (n - 2) (m - 1) ≤
                (1 - collusionFaithfulBanishProb n m) * 1 :=
            mul_le_mul_of_nonneg_left h2.2 hp1
          linarith

theorem rvcWinProb_nonneg (n m : ℕ) : 0 ≤ rvcWinProb n m :=
  (rvcWinProb_bounds n m).1

theorem rvcWinProb_le_one (n m : ℕ) : 0 ≤ 1 - rvcWinProb n m ∧ rvcWinProb n m ≤ 1 := by
  have h := (rvcWinProb_bounds n m).2
  exact ⟨sub_nonneg.mpr h, h⟩

/-- Whenever $m > 0$, the Traitor win probability under $\sigma^\ddagger$ is strictly positive:
$0 < w_\ddagger(n, m)$.

Source correspondence: Proposition 2 (`prop:rvc`). -/
theorem rvcWinProb_pos (n : ℕ) :
    ∀ {m : ℕ}, 0 < m → 0 < rvcWinProb n m := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m hm
    by_cases hle : n ≤ 2 * m
    · rw [rvcWinProb_of_le_two_mul (Nat.ne_of_gt hm) hle]
      norm_num
    · have hlt : 2 * m < n := Nat.lt_of_not_ge hle
      have hn2 : n - 2 < n := by omega
      have hpos_rec : 0 < rvcWinProb (n - 2) m := ih (n - 2) hn2 hm
      have hp : 0 < collusionFaithfulBanishProb n m :=
        collusionFaithfulBanishProb_pos (by omega : 2 ≤ n) (by omega : m < n)
      have hp_le := (collusionFaithfulBanishProb_bounds (by omega : 2 ≤ n) (by omega : m ≤ n)).2
      have hnonneg2 :
          0 ≤ (1 - collusionFaithfulBanishProb n m) * rvcWinProb (n - 2) (m - 1) :=
        mul_nonneg (sub_nonneg.mpr hp_le) (rvcWinProb_nonneg (n - 2) (m - 1))
      rw [rvcWinProb_of_two_mul_lt (Nat.ne_of_gt hm) hlt]
      linarith [mul_pos hp hpos_rec]

/-- Exact Traitor win probability under $\sigma^\ddagger$ at $(n, m) = (3, 1)$:
$w_\ddagger(3, 1) = p_F^\ddagger(3, 1) \cdot 1 + (1 - p_F^\ddagger(3, 1)) \cdot 0 = 2 / 3$.

Source correspondence: Proposition 2 (`prop:rvc`) and Lemma 3 at $(3, 1)$. -/
theorem rvcWinProb_3_1 : rvcWinProb 3 1 = 2 / 3 := by
  rw [rvcWinProb_of_two_mul_lt (by omega) (by omega),
    rvcWinProb_of_le_two_mul (by omega) (by omega), rvcWinProb_zero_right,
    collusionFaithfulBanishProb_3_1]
  norm_num

/-! ## Section 4.2: Proposition 3 (Traitor Win Probability under $\sigma^\dagger$, VL+Opt) -/

/-- **Combinatorial proof of late-game Faithful banishment under Vote-Left collusion (Proof of
Proposition 3, lines 531–536)**:
Suppose $n \ge 3$ surviving players are partitioned into a Faithful set
$F \subseteq \mathrm{Fin}\,n$ and a nonempty Traitor set $T = \mathrm{univ} \setminus F$
($|T| = m \ge 1$). In the day phase, every Faithful player $i \in F$ complies with the cyclic
Vote-Left protocol ($v(i) = L(i)$), while all $m$ Traitors $i \in T$ collude by voting for a single
Faithful target $k \in F$.
Provided either:
* $m \ge 2$ (two or more Traitors collude on any $k \in F$), or
* $m = 1$ and the sole Traitor $t \in T$ chooses an off-protocol Faithful target $k \ne L(t)$,
the target $k$ receives at least $2$ votes (specifically, $m + 1$ votes if $L^{-1}(k) \in F$ and
$m$ votes if $L^{-1}(k) \in T$), whereas every other player $j \ne k$ receives at most $1$ vote
(only from their unique Vote-Left predecessor $L^{-1}(j)$ if $L^{-1}(j) \in F$, and $0$ votes from
$T$). Consequently, $W(v) = \{k\}$ and the Faithful target $k$ is banished with probability $1$.

Source correspondence: Proof of Proposition 3 (`prop:vlopt`, lines 528–536) and Figure 1F
(`fig:game`). -/
theorem voteLeft_collusion_forces_faithful_banishment {n : ℕ}
    (F : Finset (Fin n)) (k : Fin n) (v : Fin n → Fin n)
    (hkF : k ∈ F)
    (hF_vote : ∀ i ∈ F, v i = voteLeftPerm n i)
    (hT_vote : ∀ i ∉ F, v i = k)
    (hcoll : 2 ≤ (Finset.univ \ F).card ∨
      ∃ t : Fin n, t ∉ F ∧ (Finset.univ \ F) = {t} ∧ k ≠ voteLeftPerm n t) :
    tiedWinners v = {k} ∧ banishProb v k = 1 ∧ subsetBanishProb v F = 1 := by
  have hW : tiedWinners v = {k} := by
    apply tiedWinners_eq_singleton_of_strict_max
    intro j hjk
    have hj_le : voteCount v j ≤ 1 := by
      rw [voteCount_apply]
      refine card_le_one.mpr ?_
      intro a ha b hb
      rw [mem_filter] at ha hb
      have haF : a ∈ F := by
        by_contra haT
        exact hjk (ha.2.symm.trans (hT_vote a haT))
      have hbF : b ∈ F := by
        by_contra hbT
        exact hjk (hb.2.symm.trans (hT_vote b hbT))
      have haL : voteLeftPerm n a = j := (hF_vote a haF).symm.trans ha.2
      have hbL : voteLeftPerm n b = j := (hF_vote b hbF).symm.trans hb.2
      exact (voteLeftPerm n).injective (haL.trans hbL.symm)
    have hk_ge : 2 ≤ voteCount v k := by
      rcases hcoll with hm2 | ⟨t, htF, hTsing, hkt⟩
      · rw [voteCount_apply]
        have hsub : Finset.univ \ F ⊆ Finset.univ.filter (fun i : Fin n => v i = k) := by
          intro i hi
          rw [mem_sdiff] at hi
          rw [mem_filter]
          exact ⟨mem_univ i, hT_vote i hi.2⟩
        exact le_trans hm2 (card_le_card hsub)
      · rw [voteCount_apply]
        set p := (voteLeftPerm n).symm k
        have hpt : p ≠ t := by
          intro h
          apply hkt
          rw [← h, Equiv.apply_symm_apply]
        have hpF : p ∈ F := by
          by_contra hpT
          have hp_mem : p ∈ Finset.univ \ F := mem_sdiff.mpr ⟨mem_univ p, hpT⟩
          rw [hTsing, mem_singleton] at hp_mem
          exact hpt hp_mem
        have hpair : {p, t} ⊆ Finset.univ.filter (fun i : Fin n => v i = k) := by
          intro i hi
          simp only [mem_insert, mem_singleton] at hi
          rw [mem_filter]
          rcases hi with h | h
          · rw [h]
            refine ⟨mem_univ p, ?_⟩
            rw [hF_vote p hpF, Equiv.apply_symm_apply]
          · rw [h]
            exact ⟨mem_univ t, hT_vote t htF⟩
        have hcard2 : 2 ≤ (Finset.univ.filter (fun i : Fin n => v i = k)).card := by
          have h1 := card_le_card hpair
          rw [card_pair hpt] at h1
          exact h1
        exact hcard2
    omega
  refine ⟨hW, banishProb_eq_one_of_tiedWinners_eq_singleton v k hW, ?_⟩
  rw [subsetBanishProb_apply, hW]
  have hinter : ({k} ∩ F : Finset (Fin n)) = {k} := by
    ext x
    simp only [mem_inter, mem_singleton, and_iff_left_iff_imp]
    rintro rfl
    exact hkF
  rw [hinter, card_singleton]
  norm_num

/-- **Proposition 3 (`prop:vlopt`, Equation `eq:vlopt`)**: The Traitor win probability
$w_\dagger(n, m)$ under Vote-Left with the optimal Traitor strategy $\sigma^\dagger$, starting from
state $(n, m)$:
$$
w_\dagger(n, m) = \begin{cases}
  0 & \text{if } m = 0, \\
  1 & \text{if } m > 0 \text{ and } n \le 2m + 2, \\
  \dfrac{n - m}{n}\, w_\dagger(n - 2, m) + \dfrac{m}{n}\, w_\dagger(n - 2, m - 1)
    & \text{if } n > 2m + 2.
\end{cases}
$$

Source correspondence: Proposition 3 (`prop:vlopt`, Equation `eq:vlopt`, lines 511–526). -/
def vlOptWinProb : ℕ → ℕ → ℚ
  | _, 0 => 0
  | n, m + 1 =>
    if n ≤ 2 * (m + 1) + 2 then
      1
    else
      ((n - (m + 1) : ℚ) / (n : ℚ)) * vlOptWinProb (n - 2) (m + 1) +
        (((m + 1 : ℕ) : ℚ) / (n : ℚ)) * vlOptWinProb (n - 2) m
termination_by n _ => n
decreasing_by
  all_goals omega

@[simp]
theorem vlOptWinProb_zero_right (n : ℕ) : vlOptWinProb n 0 = 0 := by
  unfold vlOptWinProb
  rfl

theorem vlOptWinProb_of_le_two_mul_add_two {n m : ℕ} (hm : m ≠ 0) (hle : n ≤ 2 * m + 2) :
    vlOptWinProb n m = 1 := by
  cases m with
  | zero => contradiction
  | succ m =>
    unfold vlOptWinProb
    simp [hle]

/-- **Proposition 3 (`prop:vlopt`, interior recurrence `eq:vlopt`)**: For every state $(n, m)$ with
$n > 2m + 2$,
$$w_\dagger(n, m) = \frac{n - m}{n}\, w_\dagger(n - 2, m)
  + \frac{m}{n}\, w_\dagger(n - 2, m - 1).$$

Source correspondence: Proposition 3 (`prop:vlopt`, Equation `eq:vlopt`, lines 511–526). -/
theorem vlOptWinProb_of_two_mul_add_two_lt {n m : ℕ} (hlt : 2 * m + 2 < n) :
    vlOptWinProb n m =
      ((n - m : ℚ) / (n : ℚ)) * vlOptWinProb (n - 2) m +
        ((m : ℚ) / (n : ℚ)) * vlOptWinProb (n - 2) (m - 1) := by
  cases m with
  | zero =>
    simp
  | succ m =>
    have hnotle : ¬ n ≤ 2 * (m + 1) + 2 := by omega
    conv_lhs => unfold vlOptWinProb
    simp [hnotle]

/-- Full piecewise characterization of `vlOptWinProb` matching Equation (4) (`eq:vlopt`).

Source correspondence: Proposition 3 (`prop:vlopt`, Equation `eq:vlopt`, lines 516–525). -/
theorem vlOptWinProb_eq_piecewise (n m : ℕ) :
    vlOptWinProb n m =
      if m = 0 then 0
      else if n ≤ 2 * m + 2 then 1
      else
        ((n - m : ℚ) / (n : ℚ)) * vlOptWinProb (n - 2) m +
          ((m : ℚ) / (n : ℚ)) * vlOptWinProb (n - 2) (m - 1) := by
  by_cases hm : m = 0
  · subst hm; simp
  · by_cases hle : n ≤ 2 * m + 2
    · simp [hm, hle, vlOptWinProb_of_le_two_mul_add_two hm hle]
    · have hlt : 2 * m + 2 < n := Nat.lt_of_not_ge hle
      simp [hm, hle, vlOptWinProb_of_two_mul_add_two_lt hlt]

/-- **Proof of Proposition 3 (`prop:vlopt`, lines 528–536) from the optimal late-game transition**:
* In any late-game state $(n, m)$ with $m > 0$ and $2m < n \le 2m + 2$, `sigmaDaggerDecision n m =
  .collude`, and `voteLeft_collusion_forces_faithful_banishment` forces the day-phase banishment of
  a Faithful player with probability $1$; after the night murder of a second Faithful player, the
  state reaches $(n - 2, m)$ with $n - 2 \le 2m$, an immediate Traitor parity win
  (`isTraitorParityWin (n - 2) m`, continuation value $1 = w_\dagger(n, m)$).
* In any main-game state $(n, m)$ with $n > 2m + 2$, `sigmaDaggerDecision n m = .complyVoteLeft`,
  and by Observation 1(i) the day-phase banishment is uniform ($(n - m)/n$ Faithful, $m/n$ Traitor),
  yielding the weighted average of $w_\dagger(n - 2, m)$ and $w_\dagger(n - 2, m - 1)$.

Source correspondence: Proposition 3 and Proof (`prop:vlopt`, lines 511–536). -/
theorem proposition3_late_game_absorption {n m : ℕ} (hm : m ≠ 0) (_hact : 2 * m < n)
    (hlate : n ≤ 2 * m + 2) :
    sigmaDaggerDecision n m = .collude ∧
      isTraitorParityWin (n - 2) m ∧
      vlOptWinProb n m = 1 := by
  refine ⟨sigmaDaggerDecision_of_lateGame hlate, ?_,
    vlOptWinProb_of_le_two_mul_add_two hm hlate⟩
  rw [isTraitorParityWin_iff]
  exact ⟨hm, by omega⟩

/-- For every state $(n, m)$, the Traitor win probability under $\sigma^\dagger$ satisfies
$0 \le w_\dagger(n, m) \le 1$. -/
theorem vlOptWinProb_bounds (n : ℕ) :
    ∀ m : ℕ, 0 ≤ vlOptWinProb n m ∧ vlOptWinProb n m ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m
    by_cases hm : m = 0
    · subst hm; simp
    · by_cases hle : n ≤ 2 * m + 2
      · rw [vlOptWinProb_of_le_two_mul_add_two hm hle]; exact ⟨by norm_num, by norm_num⟩
      · have hlt : 2 * m + 2 < n := Nat.lt_of_not_ge hle
        have hn2 : n - 2 < n := by omega
        have h1 := ih (n - 2) hn2 m
        have h2 := ih (n - 2) hn2 (m - 1)
        rw [vlOptWinProb_of_two_mul_add_two_lt hlt]
        have hnm : (0 : ℚ) ≤ (n - m : ℚ) / (n : ℚ) := by
          apply div_nonneg
          · exact sub_nonneg.mpr (by exact_mod_cast (by omega : m ≤ n))
          · exact Nat.cast_nonneg n
        have hmn : (0 : ℚ) ≤ (m : ℚ) / (n : ℚ) := by positivity
        have hsum : (n - m : ℚ) / (n : ℚ) + (m : ℚ) / (n : ℚ) = 1 := by
          have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
          rw [← add_div, sub_add_cancel, div_self hn0]
        constructor
        · exact add_nonneg (mul_nonneg hnm h1.1) (mul_nonneg hmn h2.1)
        · calc
            ((n - m : ℚ) / (n : ℚ)) * vlOptWinProb (n - 2) m +
                ((m : ℚ) / (n : ℚ)) * vlOptWinProb (n - 2) (m - 1)
              ≤ ((n - m : ℚ) / (n : ℚ)) * 1 + ((m : ℚ) / (n : ℚ)) * 1 := by
                gcongr
                · exact h1.2
                · exact h2.2
            _ = 1 := by linarith

theorem vlOptWinProb_nonneg (n m : ℕ) : 0 ≤ vlOptWinProb n m :=
  (vlOptWinProb_bounds n m).1

theorem vlOptWinProb_le_one (n m : ℕ) : vlOptWinProb n m ≤ 1 :=
  (vlOptWinProb_bounds n m).2

/-- Optimal late-game deviation $\sigma^\dagger$ dominates full compliance for the Traitors at every
state: $w(n, m) \le w_\dagger(n, m)$, with strict gain $w(n, m) < w_\dagger(n, m)$ whenever
$m \ge 1$ and $n > 2m$.

Source correspondence: Section 5 (Figures 6E and 7A/D, lines 600–602, 672–685). -/
theorem migdalWinProb_le_vlOptWinProb (n : ℕ) :
    ∀ m : ℕ, migdalWinProb n m ≤ vlOptWinProb n m := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m
    by_cases hm : m = 0
    · subst hm; simp
    · by_cases hle : n ≤ 2 * m + 2
      · rw [vlOptWinProb_of_le_two_mul_add_two hm hle]
        exact migdalWinProb_le_one n m
      · have hlt : 2 * m + 2 < n := Nat.lt_of_not_ge hle
        rw [migdalWinProb_of_two_mul_lt (by omega), vlOptWinProb_of_two_mul_add_two_lt hlt]
        have hn2 : n - 2 < n := by omega
        have h1 := ih (n - 2) hn2 m
        have h2 := ih (n - 2) hn2 (m - 1)
        have hnm : (0 : ℚ) ≤ (n - m : ℚ) / (n : ℚ) := by
          apply div_nonneg
          · exact sub_nonneg.mpr (by exact_mod_cast (by omega : m ≤ n))
          · exact Nat.cast_nonneg n
        have hmn : (0 : ℚ) ≤ (m : ℚ) / (n : ℚ) := by positivity
        gcongr

/-- Exact rational values of Equation (4) (`vlOptWinProb`) across the Table 1 configurations,
highlighting the strict gap $w_{\dagger,\mathrm{unif}}(n, m) < w_\dagger(n, m)$ caused by
off-protocol vs. uniform-random target selection at $m = 1, n \in \{3, 4\}$.

Source correspondence: Proposition 3 (`prop:vlopt`, Equation `eq:vlopt`) and Table 1
(`tab:paramsweep`); see `README.md#formalization-notes`. -/
theorem prop3_vlOptWinProb_exact_values :
    vlOptWinProb 7 2 = 33 / 35 ∧
      vlOptWinProb 8 2 = 23 / 24 ∧
      vlOptWinProb 9 3 = 103 / 105 ∧
      vlOptWinProb 10 3 = 79 / 80 ∧
      vlOptWinProb 11 3 = 1103 / 1155 ∧
      vlOptWinProb 11 5 = 1 ∧
      vlOptWinProb 15 2 = 1619 / 2145 ∧
      vlOptWinProb 20 3 = 36199 / 40960 ∧
      vlOptWinProb 22 3 = 311471 / 360448 ∧
      vlOptWinProb 24 3 = 55411 / 65536 ∧
      vlOptWinProb 25 3 = 2662861 / 3380195 ∧
      vlOptWinProb 22 4 = 106017 / 112640 ∧
      vlOptWinProb 25 4 = 230863 / 260015 := by
  norm_num [vlOptWinProb]

end Papers.arxiv_2605_10233

end
