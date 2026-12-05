module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. V. Pratsiovytyi, O. P. Makarchuk, S. P.
   Ratushniak, "An analogue of the Gauss-Kuzmin problem for continued A2-fractions",
   arXiv:2606.03229 (v1), https://arxiv.org/abs/2606.03229. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03229.GaussKuzmin

/-!
# Formalization Notes Counterexamples on Genuine $A_2$-Carriers

Compiling counterexamples demonstrating that the small-index ($n \in \{0, 1\}$) boundary
cases of four unguarded statements in `arXiv:2606.03229v1`
(`PMR_2026.tex`) fail on genuine $A_2$-objects (`a2Word`, `a2Den`,
`a2PrevDen`, `a2PreimageMeasure`, `a2DistFunc`, `derivWithin (a2DistFunc n) a2UnitInterval`),
together with references to the repaired $n \ge 2$ statements in the main formalization.

See `README.md#formalization-notes` for full narrative explanations and exact source line
citations.
-/

@[expose] public section

namespace Papers.arxiv_2606_03229

private lemma sum_fin_one_bool (g : (Fin 1 → Bool) → ℝ) :
    (∑ u : Fin 1 → Bool, g u) = g (fun _ ↦ true) + g (fun _ ↦ false) := by
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm, Fintype.sum_bool]
  rfl

private lemma a2Word_const_true : a2Word (fun _ : Fin 1 ↦ true) = [1] := by
  simp only [a2Word_one, a2Digit_true]

private lemma a2Word_const_false : a2Word (fun _ : Fin 1 ↦ false) = [1 / 2] := by
  simp only [a2Word_one, a2Digit_false]

/-! ### Erratum 1: Continuant ratio $q_n / q_{n-1} \in [5/6, 3]$ at $n = 1$ (lines 300–302) -/

/-- Counterexample to `q_n / q_{n-1} ∈ [5/6, 3]` at $n = 1$: for the rank-$1$ $A_2$-word
$w = [1/2]$, we have $q_1 / q_0 = 1/2 < 5/6$.
(Repaired for all $n \ge 2$ in `five_sixths_le_a2Den_div_a2PrevDen_and_le_three`.) -/
theorem erratum_continuant_ratio_n_eq_one :
    let u : Fin 1 → Bool := fun _ ↦ false
    (∀ a ∈ a2Word u, IsA2Digit a) ∧
    (a2Word u).length = 1 ∧
    a2Den (a2Word u) / a2PrevDen (a2Word u) = 1 / 2 ∧
    a2Den (a2Word u) / a2PrevDen (a2Word u) < 5 / 6 := by
  dsimp only
  refine ⟨fun a ha ↦ isA2Digit_mem_a2Word _ ha,
    by rw [a2Word_const_false]; simp, ?_, ?_⟩
  · rw [a2Word_const_false, a2Den_singleton, a2PrevDen_singleton]; norm_num
  · rw [a2Word_const_false, a2Den_singleton, a2PrevDen_singleton]; norm_num

/-! ### Erratum 2: Theorem 6 (`lema2`, `PMR_2026.tex`, lines 272–277) at $n = 0$ and $n = 1$ -/

/-- Counterexample to Theorem 6 (`lema2`) at $n = 0$ on $[1/2, 3/5] \subseteq I$:
$F_0(1/2; 3/5) = 1/5 < 2/9 = \frac{\frac{32}{3}(3/5 - 1/2)}{(1/2 + 5/6)(3/5 + 3)}$.
(Repaired for all $n \ge 2$ in `a2PreimageMeasure_bounds`.) -/
theorem erratum_lema2_n_eq_zero :
    (1 / 2 : ℝ) ∈ a2UnitInterval ∧ (3 / 5 : ℝ) ∈ a2UnitInterval ∧ (1 / 2 : ℝ) ≤ 3 / 5 ∧
    a2PreimageMeasure 0 (1 / 2) (3 / 5) <
      (32 / 3 : ℝ) * (3 / 5 - 1 / 2) / ((1 / 2 + 5 / 6) * (3 / 5 + 3)) := by
  have h1 : (1 / 2 : ℝ) ∈ a2UnitInterval := ⟨le_rfl, by norm_num⟩
  have h2 : (3 / 5 : ℝ) ∈ a2UnitInterval := ⟨by norm_num, by norm_num⟩
  refine ⟨h1, h2, by norm_num, ?_⟩
  rw [a2PreimageMeasure_eq_sum 0 h1.1 h2.2 (by norm_num)]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  have hw : ∀ u : Fin 0 → Bool, a2Word u = [] :=
    fun u ↦ List.eq_nil_of_length_eq_zero (a2Word_length u)
  rw [hw, a2Den_nil, a2PrevDen_nil]
  norm_num

/-- Counterexample to Theorem 6 (`lema2`) at $n = 1$ on $[99/100, 1] \subseteq I$:
$F_1(99/100; 1) = \frac{2039}{177906} < \frac{8}{547} =
\frac{\frac{32}{3}(1 - 99/100)}{(99/100 + 5/6)(1 + 3)}$. -/
theorem erratum_lema2_n_eq_one :
    (99 / 100 : ℝ) ∈ a2UnitInterval ∧ (1 : ℝ) ∈ a2UnitInterval ∧ (99 / 100 : ℝ) ≤ 1 ∧
    a2PreimageMeasure 1 (99 / 100) 1 <
      (32 / 3 : ℝ) * (1 - 99 / 100) / ((99 / 100 + 5 / 6) * (1 + 3)) := by
  have h1 : (99 / 100 : ℝ) ∈ a2UnitInterval := ⟨by norm_num, by norm_num⟩
  have h2 : (1 : ℝ) ∈ a2UnitInterval := ⟨by norm_num, le_rfl⟩
  refine ⟨h1, h2, by norm_num, ?_⟩
  rw [a2PreimageMeasure_eq_sum 1 h1.1 h2.2 (by norm_num), sum_fin_one_bool,
    a2Word_const_true, a2Word_const_false, a2Den_singleton, a2PrevDen_singleton,
    a2Den_singleton, a2PrevDen_singleton]
  norm_num

/-! ### Erratum 3: Lemma 9 (`lema3`, `PMR_2026.tex`, lines 351–356) at $n = 0$ and $n = 1$ -/

/-- Counterexample to Lemma 9 (`lema3`) at $n = 0$ ($x = 1/2$ and $x = 1$) and $n = 1$
($x = 1$ and $x = 1/2$):
- $f_0'(1/2) = 2 < 16/7 = \frac{60/7}{(1/2 + 1)(1/2 + 2)}$ and
  $f_0'(1) = 2 > 7/4 = \frac{21/2}{(1 + 1)(1 + 2)}$;
- $f_1'(1) = 25/18 < 7/5 = \frac{60/7}{(1 + 1)(1 + 2)}$ and
  $f_1'(1/2) = 26/9 > 14/5 = \frac{21/2}{(1/2 + 1)(1/2 + 2)}$.
(Repaired for all $n \ge 2$ in `derivWithin_a2DistFunc_bounds`.) -/
theorem erratum_lema3_n_zero_and_one :
    derivWithin (a2DistFunc 0) a2UnitInterval (1 / 2) <
      (60 / 7 : ℝ) / ((1 / 2 + 1) * (1 / 2 + 2)) ∧
    (21 / 2 : ℝ) / ((1 + 1) * (1 + 2)) <
      derivWithin (a2DistFunc 0) a2UnitInterval 1 ∧
    derivWithin (a2DistFunc 1) a2UnitInterval 1 <
      (60 / 7 : ℝ) / ((1 + 1) * (1 + 2)) ∧
    (21 / 2 : ℝ) / ((1 / 2 + 1) * (1 / 2 + 2)) <
      derivWithin (a2DistFunc 1) a2UnitInterval (1 / 2) := by
  have hw0 : ∀ u : Fin 0 → Bool, a2Word u = [] :=
    fun u ↦ List.eq_nil_of_length_eq_zero (a2Word_length u)
  have h0_half : derivWithin (a2DistFunc 0) a2UnitInterval (1 / 2) = 2 := by
    rw [derivWithin_a2DistFunc_eq_sum 0 ⟨le_rfl, by norm_num⟩]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [hw0, a2Den_nil, a2PrevDen_nil]; norm_num
  have h0_one : derivWithin (a2DistFunc 0) a2UnitInterval 1 = 2 := by
    rw [derivWithin_a2DistFunc_eq_sum 0 ⟨by norm_num, le_rfl⟩]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [hw0, a2Den_nil, a2PrevDen_nil]; norm_num
  have h1_one : derivWithin (a2DistFunc 1) a2UnitInterval 1 = 25 / 18 := by
    rw [derivWithin_a2DistFunc_eq_sum 1 ⟨by norm_num, le_rfl⟩, sum_fin_one_bool,
      a2Word_const_true, a2Word_const_false, a2Den_singleton, a2PrevDen_singleton,
      a2Den_singleton, a2PrevDen_singleton]
    norm_num
  have h1_half : derivWithin (a2DistFunc 1) a2UnitInterval (1 / 2) = 26 / 9 := by
    rw [derivWithin_a2DistFunc_eq_sum 1 ⟨le_rfl, by norm_num⟩, sum_fin_one_bool,
      a2Word_const_true, a2Word_const_false, a2Den_singleton, a2PrevDen_singleton,
      a2Den_singleton, a2PrevDen_singleton]
    norm_num
  rw [h0_half, h0_one, h1_one, h1_half]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### Erratum 4: Lemma 10 (`lema4`, `PMR_2026.tex`, lines 382–385) at $n = 1$ -/

/-- Counterexample to Lemma 10 (`lema4`) at $n = 1, x = 1/2$:
$|f_1''(1/2)| = 140/27 > 33/8$.
(Repaired for all $n \ge 2$ in `abs_secondDerivWithin_a2DistFunc_le`.) -/
theorem erratum_lema4_n_eq_one :
    (33 / 8 : ℝ) <
      |derivWithin (derivWithin (a2DistFunc 1) a2UnitInterval) a2UnitInterval (1 / 2)| := by
  rw [secondDerivWithin_a2DistFunc_eq_sum 1 ⟨le_rfl, by norm_num⟩, sum_fin_one_bool,
    a2Word_const_true, a2Word_const_false, a2Den_singleton, a2PrevDen_singleton,
    a2Den_singleton, a2PrevDen_singleton]
  norm_num

end Papers.arxiv_2606_03229
