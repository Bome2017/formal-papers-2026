module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baby C. J., Kamalika Bhattacharjee,
   "Algebraic Characterization of Reversible First Degree Cellular Automata over
   $\mathbb{Z}_d$", arXiv:2603.05253, https://arxiv.org/abs/2603.05253. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2603_05253.Main

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Worked Examples, Table 1 Verification, and Formalization-Note Witnesses

Formal verification of every worked example, Table 1 radical check, non-vacuity witness, and
formalization-note counterexample for Baby C. J. and Kamalika Bhattacharjee,
"Algebraic Characterization of Reversible First Degree Cellular Automata over $\mathbb{Z}_d$"
(`arXiv:2603.05253`).

## Main results

- Section 2 example (`main.tex:197, 202`): `sec2Rule_reversible`, `sec2Rule_reachable_1010`,
  `sec2Rule_not_reachable_1000`.
- Example 1 (`main.tex:212-215`): `example1Rule_reversible` (also non-linear composite witness).
- Example 2 (`main.tex:246-271`): `example2Rule_collision`, `example2Rule_not_reversible`.
- Example 3 (`main.tex:344-362`): `example3Rule_collision`, `example3Rule_not_reversible`.
- Example 4 (`main.tex:415-427`): `example4Rule_collision`, `example4Rule_not_reversible`.
- Section 5 examples (`main.tex:1036-1037`): `sec5ReversibleRule_reversible`,
  `sec5IrreversibleRule_not_reversible`.
- Table 1 (`tab:FDCA_rules_compact_final`, `main.tex:620-702`): `radical_table_values`.
- Formalization-note counterexamples (`main.tex:272`, `main.tex:723`):
  `counterexample_not_strictly_irreversible_of_not_coprime` and
  `counterexample_composite_no_nonlinear_reversible`.
-/

public section

namespace Papers.arxiv_2603_05253

/-! ### Radical values for Table 1 and examples -/

/-- Radical values for the state sizes appearing in Table 1 and Examples 1–4. -/
theorem radical_table_values :
    radical 2 = 2 ∧ radical 3 = 3 ∧ radical 4 = 2 ∧ radical 5 = 5 ∧
      radical 6 = 6 ∧ radical 7 = 7 ∧ radical 8 = 2 ∧ radical 9 = 3 ∧ radical 12 = 6 := by
  have h2 : radical 2 = 2 := radical_of_prime (by decide)
  have h3 : radical 3 = 3 := radical_of_prime (by decide)
  have h4 : radical 4 = 2 := radical_prime_pow (p := 2) (k := 2) (by decide) (by decide)
  have h5 : radical 5 = 5 := radical_of_prime (by decide)
  have h6 : radical 6 = 6 := by
    have hmul := radical_mul_of_coprime (a := 2) (b := 3) (by decide) (by decide) (by decide)
    simpa [h2, h3] using hmul
  have h7 : radical 7 = 7 := radical_of_prime (by decide)
  have h8 : radical 8 = 2 := radical_prime_pow (p := 2) (k := 3) (by decide) (by decide)
  have h9 : radical 9 = 3 := radical_prime_pow (p := 3) (k := 2) (by decide) (by decide)
  have h12 : radical 12 = 6 := by
    have hmul := radical_mul_of_coprime (a := 4) (b := 3) (by decide) (by decide) (by decide)
    simpa [h4, h3] using hmul
  exact ⟨h2, h3, h4, h5, h6, h7, h8, h9, h12⟩

/-- Table 1 (`\label{tab:FDCA_rules_compact_final}`, `main.tex:620-702`) composite-modulus
specializations of Theorem 1 for $d \in \{4, 6, 8, 9\}$. -/
theorem table1_composite_characterizations :
    (∀ r : FDCARule 4, r.IsReversible ↔
      Nat.gcd r.c5.val 4 = 1 ∧ 2 ∣ r.c0.val ∧ 2 ∣ r.c1.val ∧ 2 ∣ r.c2.val ∧
        2 ∣ r.c3.val ∧ 2 ∣ r.c4.val * r.c6.val) ∧
    (∀ r : FDCARule 6, r.IsReversible ↔
      Nat.gcd r.c5.val 6 = 1 ∧ 6 ∣ r.c0.val ∧ 6 ∣ r.c1.val ∧ 6 ∣ r.c2.val ∧
        6 ∣ r.c3.val ∧ 6 ∣ r.c4.val * r.c6.val) ∧
    (∀ r : FDCARule 8, r.IsReversible ↔
      Nat.gcd r.c5.val 8 = 1 ∧ 2 ∣ r.c0.val ∧ 2 ∣ r.c1.val ∧ 2 ∣ r.c2.val ∧
        2 ∣ r.c3.val ∧ 2 ∣ r.c4.val * r.c6.val) ∧
    (∀ r : FDCARule 9, r.IsReversible ↔
      Nat.gcd r.c5.val 9 = 1 ∧ 3 ∣ r.c0.val ∧ 3 ∣ r.c1.val ∧ 3 ∣ r.c2.val ∧
        3 ∣ r.c3.val ∧ 3 ∣ r.c4.val * r.c6.val) := by
  rcases radical_table_values with ⟨_, _, h4, _, h6, _, h8, h9, _⟩
  refine ⟨fun r ↦ ?_, fun r ↦ ?_, fun r ↦ ?_, fun r ↦ ?_⟩
  · simpa [h4] using theorem_reversibility_characterization r
  · simpa [h6] using theorem_reversibility_characterization r
  · simpa [h8] using theorem_reversibility_characterization r
  · simpa [h9] using theorem_reversibility_characterization r

/-! ### Section 2 example (`main.tex:197, 202`) -/

/-- Section 2 example rule ($d = 2$, $\langle 0, 0, 0, 0, 1, 1, 0, 1 \rangle$). -/
@[expose] def sec2Rule : FDCARule 2 :=
  ⟨0, 0, 0, 0, 1, 1, 0, 1⟩

/-- The Section 2 rule $\langle 0, 0, 0, 0, 1, 1, 0, 1 \rangle$ over $\mathbb{Z}_2$ is reversible
for all lattice sizes $n \in \mathbb{N}$ (and in particular at $n = 4$). -/
theorem sec2Rule_reversible : sec2Rule.IsReversible := by
  rw [theorem_reversibility_characterization, radical_table_values.1]
  decide

private lemma sec2Rule_step0 : sec2Rule.globalTransition 4 ![0, 0, 0, 0] = ![1, 1, 1, 1] := by
  decide

private lemma sec2Rule_step1 : sec2Rule.globalTransition 4 ![1, 1, 1, 1] = ![0, 1, 1, 1] := by
  decide

private lemma sec2Rule_step2 : sec2Rule.globalTransition 4 ![0, 1, 1, 1] = ![1, 0, 1, 1] := by
  decide

private lemma sec2Rule_step3 : sec2Rule.globalTransition 4 ![1, 0, 1, 1] = ![0, 0, 0, 1] := by
  decide

private lemma sec2Rule_step4 : sec2Rule.globalTransition 4 ![0, 0, 0, 1] = ![1, 1, 1, 0] := by
  decide

private lemma sec2Rule_step5 : sec2Rule.globalTransition 4 ![1, 1, 1, 0] = ![0, 1, 1, 0] := by
  decide

private lemma sec2Rule_step6 : sec2Rule.globalTransition 4 ![0, 1, 1, 0] = ![1, 0, 1, 0] := by
  decide

private lemma sec2Rule_step7 : sec2Rule.globalTransition 4 ![1, 0, 1, 0] = ![0, 0, 0, 0] := by
  decide

/-- Under `sec2Rule` at $n = 4$, configuration `1010` is reachable from `0000` in 7 steps. -/
theorem sec2Rule_reachable_1010 :
    (sec2Rule.globalTransition 4)^[7] ![0, 0, 0, 0] = ![1, 0, 1, 0] := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply,
    sec2Rule_step0, sec2Rule_step1, sec2Rule_step2, sec2Rule_step3,
    sec2Rule_step4, sec2Rule_step5, sec2Rule_step6]

/-- Under `sec2Rule` at $n = 4$, configuration `0000` has orbit period 8, and `1000` is not
reachable from `0000` in any number of steps. -/
theorem sec2Rule_not_reachable_1000 :
    ∀ k : ℕ, (sec2Rule.globalTransition 4)^[k] ![0, 0, 0, 0] ≠ ![1, 0, 0, 0] := by
  have hper : (sec2Rule.globalTransition 4)^[8] ![0, 0, 0, 0] = ![0, 0, 0, 0] := by
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply,
      sec2Rule_step0, sec2Rule_step1, sec2Rule_step2, sec2Rule_step3,
      sec2Rule_step4, sec2Rule_step5, sec2Rule_step6, sec2Rule_step7]
  have hmod : ∀ k : ℕ, (sec2Rule.globalTransition 4)^[k] ![0, 0, 0, 0] =
      (sec2Rule.globalTransition 4)^[k % 8] ![0, 0, 0, 0] := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hk : k < 8
      · rw [Nat.mod_eq_of_lt hk]
      · have hle : 8 ≤ k := Nat.le_of_not_lt hk
        have hlt : k - 8 < k := by omega
        calc (sec2Rule.globalTransition 4)^[k] ![0, 0, 0, 0]
            = (sec2Rule.globalTransition 4)^[k - 8 + 8] ![0, 0, 0, 0] := by
                rw [Nat.sub_add_cancel hle]
          _ = (sec2Rule.globalTransition 4)^[k - 8]
                ((sec2Rule.globalTransition 4)^[8] ![0, 0, 0, 0]) :=
                Function.iterate_add_apply _ _ _ _
          _ = (sec2Rule.globalTransition 4)^[k - 8] ![0, 0, 0, 0] := by rw [hper]
          _ = (sec2Rule.globalTransition 4)^[(k - 8) % 8] ![0, 0, 0, 0] := ih _ hlt
          _ = (sec2Rule.globalTransition 4)^[k % 8] ![0, 0, 0, 0] := by
                congr 1
                omega
  intro k
  rw [hmod k]
  have hr : k % 8 < 8 := Nat.mod_lt k (by decide)
  interval_cases (k % 8) <;>
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply,
      sec2Rule_step0, sec2Rule_step1, sec2Rule_step2, sec2Rule_step3,
      sec2Rule_step4, sec2Rule_step5, sec2Rule_step6] <;>
    decide

/-! ### Example 1 (`main.tex:212-215`) -/

/-- Example 1 rule ($d = 8$, $\langle 2, 4, 0, 6, 3, 3, 2, 1 \rangle$). -/
@[expose] def example1Rule : FDCARule 8 :=
  ⟨2, 4, 0, 6, 3, 3, 2, 1⟩

/-- Example 1 (`main.tex:212-215`): $\langle 2, 4, 0, 6, 3, 3, 2, 1 \rangle$ over $\mathbb{Z}_8$
is reversible for all $n \in \mathbb{N}$ and is non-linear (also serving as a non-degenerate
composite witness for Theorem 1 and Lemmas 1–3). -/
theorem example1Rule_reversible : example1Rule.IsReversible ∧ ¬ example1Rule.IsLinear := by
  constructor
  · rw [theorem_reversibility_characterization, radical_table_values.2.2.2.2.2.2.1]
    decide
  · intro hlin
    have hc0 : example1Rule.c0 = 0 := ((example1Rule.isLinear_iff).mp hlin).1
    exact absurd hc0 (by decide)

/-! ### Example 2 (`main.tex:246-271`) -/

/-- Example 2 rule ($d = 6$, $\langle 0, 0, 0, 0, 0, 3, 0, 1 \rangle$). -/
@[expose] def example2Rule : FDCARule 6 :=
  ⟨0, 0, 0, 0, 0, 3, 0, 1⟩

/-- Example 2 (`main.tex:246-271`): at $n = 3$, both $(0, 0, 2)$ and $(0, 0, 4)$ transition to
$(1, 1, 1)$ under `example2Rule`. -/
theorem example2Rule_collision :
    example2Rule.globalTransition 3 ![0, 0, 2] = ![1, 1, 1] ∧
      example2Rule.globalTransition 3 ![0, 0, 4] = ![1, 1, 1] := by
  constructor <;> decide

/-- Example 2 (`main.tex:246-271`): `example2Rule` is irreversible at $n = 3$ and hence not
globally reversible. -/
theorem example2Rule_not_reversible :
    ¬ example2Rule.IsReversibleAt 3 ∧ ¬ example2Rule.IsReversible := by
  have h3 : ¬ example2Rule.IsReversibleAt 3 := by
    intro hrev
    have hcol : example2Rule.globalTransition 3 ![0, 0, 2] =
        example2Rule.globalTransition 3 ![0, 0, 4] :=
      example2Rule_collision.1.trans example2Rule_collision.2.symm
    have heq := congrFun (hrev.injective hcol) 2
    exact absurd heq (by decide)
  exact ⟨h3, fun h ↦ h3 (h.at 3)⟩

/-! ### Example 3 (`main.tex:344-362`) -/

/-- Example 3 rule ($d = 8$, $\langle 0, 1, 0, 0, 5, 1, 2, 0 \rangle$). -/
@[expose] def example3Rule : FDCARule 8 :=
  ⟨0, 1, 0, 0, 5, 1, 2, 0⟩

/-- Example 3 (`main.tex:344-362`): at $n = 2$, both $(7, 0)$ and $(7, 4)$ transition to
$(7, 3)$ under `example3Rule`. -/
theorem example3Rule_collision :
    example3Rule.globalTransition 2 ![7, 0] = ![7, 3] ∧
      example3Rule.globalTransition 2 ![7, 4] = ![7, 3] := by
  constructor <;> decide

/-- Example 3 (`main.tex:344-362`): `example3Rule` is irreversible at $n = 2$ and hence not
globally reversible. -/
theorem example3Rule_not_reversible :
    ¬ example3Rule.IsReversibleAt 2 ∧ ¬ example3Rule.IsReversible := by
  have h2 : ¬ example3Rule.IsReversibleAt 2 := by
    intro hrev
    have hcol : example3Rule.globalTransition 2 ![7, 0] =
        example3Rule.globalTransition 2 ![7, 4] :=
      example3Rule_collision.1.trans example3Rule_collision.2.symm
    have heq := congrFun (hrev.injective hcol) 1
    exact absurd heq (by decide)
  exact ⟨h2, fun h ↦ h2 (h.at 2)⟩

/-! ### Example 4 (`main.tex:415-427`) -/

/-- Example 4 rule ($d = 12$, $\langle 0, 0, 0, 0, 5, 1, 1, 0 \rangle$). -/
@[expose] def example4Rule : FDCARule 12 :=
  ⟨0, 0, 0, 0, 5, 1, 1, 0⟩

/-- Example 4 (`main.tex:415-427`): at $n = 2$, both $(6, 3)$ and $(3, 6)$ transition to
$(9, 9)$ under `example4Rule`. -/
theorem example4Rule_collision :
    example4Rule.globalTransition 2 ![6, 3] = ![9, 9] ∧
      example4Rule.globalTransition 2 ![3, 6] = ![9, 9] := by
  constructor <;> decide

/-- Example 4 (`main.tex:415-427`): `example4Rule` is irreversible at $n = 2$ and hence not
globally reversible. -/
theorem example4Rule_not_reversible :
    ¬ example4Rule.IsReversibleAt 2 ∧ ¬ example4Rule.IsReversible := by
  have h2 : ¬ example4Rule.IsReversibleAt 2 := by
    intro hrev
    have hcol : example4Rule.globalTransition 2 ![6, 3] =
        example4Rule.globalTransition 2 ![3, 6] :=
      example4Rule_collision.1.trans example4Rule_collision.2.symm
    have heq := congrFun (hrev.injective hcol) 0
    exact absurd heq (by decide)
  exact ⟨h2, fun h ↦ h2 (h.at 2)⟩

/-! ### Section 5 examples (`main.tex:1036-1037`) -/

/-- Section 5 reversible example rule ($d = 5$, $\langle 0, 0, 0, 0, 2, 3, 0, 4 \rangle$). -/
@[expose] def sec5ReversibleRule : FDCARule 5 :=
  ⟨0, 0, 0, 0, 2, 3, 0, 4⟩

/-- Section 5 (`main.tex:1036-1037`): $\langle 0, 0, 0, 0, 2, 3, 0, 4 \rangle$ over $\mathbb{Z}_5$
is reversible for all $n \in \mathbb{N}$ (also serving as a non-degenerate prime witness for
Corollary 1). -/
theorem sec5ReversibleRule_reversible :
    sec5ReversibleRule.IsReversible ∧ checkReversible sec5ReversibleRule = true := by
  have hrev : sec5ReversibleRule.IsReversible := by
    rw [theorem_reversibility_characterization, radical_table_values.2.2.2.1]
    decide
  exact ⟨hrev, (checkReversible_eq_true_iff sec5ReversibleRule).mpr hrev⟩

/-- Section 5 irreversible example rule ($d = 5$, $\langle 2, 0, 0, 0, 2, 3, 0, 4 \rangle$). -/
@[expose] def sec5IrreversibleRule : FDCARule 5 :=
  ⟨2, 0, 0, 0, 2, 3, 0, 4⟩

/-- Section 5 (`main.tex:1036-1037`): $\langle 2, 0, 0, 0, 2, 3, 0, 4 \rangle$ over $\mathbb{Z}_5$
is rejected by Algorithm 1 and fails reversibility at $n = 3$ and $n = 5$ via explicit colliding
configurations. -/
theorem sec5IrreversibleRule_not_reversible :
    checkReversible sec5IrreversibleRule = false ∧
      ¬ sec5IrreversibleRule.IsReversibleAt 3 ∧
      ¬ sec5IrreversibleRule.IsReversibleAt 5 ∧
      ¬ sec5IrreversibleRule.IsReversible := by
  have h3 : ¬ sec5IrreversibleRule.IsReversibleAt 3 := by
    intro hrev
    have hcol : sec5IrreversibleRule.globalTransition 3 ![2, 0, 2] =
        sec5IrreversibleRule.globalTransition 3 ![2, 1, 3] := by decide
    have heq := congrFun (hrev.injective hcol) 1
    exact absurd heq (by decide)
  have h5 : ¬ sec5IrreversibleRule.IsReversibleAt 5 := by
    intro hrev
    have hcol : sec5IrreversibleRule.globalTransition 5 ![0, 0, 2, 0, 2] =
        sec5IrreversibleRule.globalTransition 5 ![0, 0, 2, 1, 3] := by decide
    have heq := congrFun (hrev.injective hcol) 3
    exact absurd heq (by decide)
  have hnot : ¬ sec5IrreversibleRule.IsReversible := fun h ↦ h3 (h.at 3)
  have hchk : checkReversible sec5IrreversibleRule = false :=
    (checkReversible_eq_false_iff sec5IrreversibleRule).mpr hnot
  exact ⟨hchk, h3, h5, hnot⟩

/-! ### Formalization-note counterexamples for prose remarks (`main.tex:272`, `main.tex:723`) -/

/-- Counterexample rule ($d = 4$, $\langle 0, 0, 0, 0, 1, 2, 1, 0 \rangle$) for the prose remark
at `main.tex:272` following Lemma 1. -/
@[expose] def notStrictlyIrreversibleRule : FDCARule 4 :=
  ⟨0, 0, 0, 0, 1, 2, 1, 0⟩

/-- **Formalization note (`main.tex:272`)**: Violating $\gcd(c_5, d) = 1$ does not imply that
the FDCA is strictly irreversible (irreversible for all $n \ge 1$). For $d = 4$ and
$\langle 0, 0, 0, 0, 1, 2, 1, 0 \rangle$, we have $c_5 = 2 \ne 0$ and $\gcd(c_5, 4) = 2 \ne 1$,
yet $G_2(u_0, u_1) = (2 u_0 + u_1, u_0 + 2 u_1)$ is bijective on $(\mathbb{Z}_4)^2$ (with inverse
$(y_0, y_1) \mapsto (y_1 - 2 y_0, y_0 - 2 y_1)$), while $G_1$ is irreversible; hence the rule is
semi-reversible rather than strictly irreversible. -/
theorem counterexample_not_strictly_irreversible_of_not_coprime :
    notStrictlyIrreversibleRule.c5 ≠ 0 ∧
      Nat.gcd notStrictlyIrreversibleRule.c5.val 4 ≠ 1 ∧
      notStrictlyIrreversibleRule.IsReversibleAt 2 ∧
      ¬ notStrictlyIrreversibleRule.IsReversibleAt 1 ∧
      notStrictlyIrreversibleRule.IsSemiReversible ∧
      ¬ notStrictlyIrreversibleRule.IsStrictlyIrreversible := by
  have hc5_ne : notStrictlyIrreversibleRule.c5 ≠ 0 := by decide
  have hgcd : Nat.gcd notStrictlyIrreversibleRule.c5.val 4 ≠ 1 := by decide
  have hrev2 : notStrictlyIrreversibleRule.IsReversibleAt 2 := by
    rw [notStrictlyIrreversibleRule.isReversibleAt_iff_injective]
    intro u v huv
    have h0 : 2 * u 0 + u 1 = 2 * v 0 + v 1 := by
      have := congrFun huv ⟨0, by decide⟩
      rw [notStrictlyIrreversibleRule.globalTransition_two_zero,
        notStrictlyIrreversibleRule.globalTransition_two_zero] at this
      simpa [notStrictlyIrreversibleRule] using this
    have h1 : u 0 + 2 * u 1 = v 0 + 2 * v 1 := by
      have := congrFun huv ⟨1, by decide⟩
      rw [notStrictlyIrreversibleRule.globalTransition_two_one,
        notStrictlyIrreversibleRule.globalTransition_two_one] at this
      simpa [notStrictlyIrreversibleRule] using this
    have hu0 : u 0 = v 0 := by
      have hsub : (1 - 4 : ZMod 4) * (u 0 - v 0) = 0 := by
        have hstep : (u 0 + 2 * u 1 - (v 0 + 2 * v 1)) -
            2 * (2 * u 0 + u 1 - (2 * v 0 + v 1)) = 0 := by
          rw [h0, h1]
          ring
        calc (1 - 4 : ZMod 4) * (u 0 - v 0)
            = (u 0 + 2 * u 1 - (v 0 + 2 * v 1)) - 2 * (2 * u 0 + u 1 - (2 * v 0 + v 1)) := by ring
          _ = 0 := hstep
      have h3 : (1 - 4 : ZMod 4) = 1 := by decide
      rw [h3, one_mul] at hsub
      exact sub_eq_zero.mp hsub
    have hu1 : u 1 = v 1 := by
      rw [hu0] at h0
      exact add_left_cancel h0
    funext i
    fin_cases i
    · exact hu0
    · exact hu1
  have hirr1 : ¬ notStrictlyIrreversibleRule.IsReversibleAt 1 := by
    intro hrev
    have hcol : notStrictlyIrreversibleRule.globalTransition 1 ![0] =
        notStrictlyIrreversibleRule.globalTransition 1 ![2] := by decide
    have heq := congrFun (hrev.injective hcol) 0
    exact absurd heq (by decide)
  have hsemi : notStrictlyIrreversibleRule.IsSemiReversible :=
    (notStrictlyIrreversibleRule.isSemiReversible_iff).mpr
      ⟨⟨2, by decide, hrev2⟩, ⟨1, by decide, hirr1⟩⟩
  have hnot_strict : ¬ notStrictlyIrreversibleRule.IsStrictlyIrreversible := by
    intro hst
    exact ((notStrictlyIrreversibleRule.isStrictlyIrreversible_iff).mp hst 2 (by decide)) hrev2
  exact ⟨hc5_ne, hgcd, hrev2, hirr1, hsemi, hnot_strict⟩

/-- **Formalization note (`main.tex:723`)**: Not every composite state count $d$ admits a
non-linear reversible FDCA rule. For the squarefree composite $d = 6$, $\mathrm{rad}(6) = 6$, so
every reversible FDCA rule over $\mathbb{Z}_6$ is linear (as reflected in Table 1). By
`exists_nonlinear_reversible_iff`, non-linear reversible rules exist if and only if $d$ is not
squarefree. -/
theorem counterexample_composite_no_nonlinear_reversible :
    ¬ Nat.Prime 6 ∧ 1 < 6 ∧ ∀ r : FDCARule 6, r.IsReversible → r.IsLinear := by
  refine ⟨by decide, by decide, ?_⟩
  intro r hr
  by_contra hnl
  have hnsf : ¬ Squarefree 6 := (exists_nonlinear_reversible_iff (d := 6)).mp ⟨r, hr, hnl⟩
  have hsf : Squarefree 6 :=
    (radical_eq_self_iff_squarefree (d := 6) (by decide)).mp radical_table_values.2.2.2.2.1
  exact hnsf hsf

end Papers.arxiv_2603_05253
