module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Godard and Lucas Reis,
   "Graphs from quadratic forms and vector spaces over finite fields", arXiv:2605.21866 (v1),
   https://arxiv.org/abs/2605.21866v1. Original paper copyright (c) 2026 Jean Godard and Lucas Reis,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import Papers.arxiv_2605_21866.ParametricGraphs
public import Papers.arxiv_2605_21866.PlusMinusGraphs

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Unified Main Theorems, Degree-$4$ Connectivity Threshold, and Joint Intended-Domain Witnesses

This module assembles the headline connectedness, clique-number, and diameter theorems for the
quadratic subspace graphs $\Gamma(Q_+, V)$, $\Gamma(Q_-, V)$, and $\Gamma(Q_b, V)$ from Jean Godard
and Lucas Reis, *Graphs from quadratic forms and vector spaces over finite fields*
(`arXiv:2605.21866v1`):

1. **Unified main theorem (`thm_main`, `thm_main_general`)**: packages disconnectedness of
   $\Gamma(Q_\pm, V)$, the exact component count $|E| / |V|$ of $\Gamma(Q_-, V)$ when
   $\sqrt{|E|} < |V|$, the exact clique-number formulas for $\Gamma(Q_+, V)$ and $\Gamma(Q_-, V)$
   together with their odd-degree evaluations, the uniform clique bound
   $\omega(Q_b, V) \le \sqrt{|E|} + 2$ for $b \neq 0$, and the square-root deviation estimate
   $|\omega(Q_\pm, V) - |V|| \le \sqrt{|E|}$.
2. **Sharp connectivity exponent $s(4) = 3$ for degree-$4$ extensions
   (`connectivity_threshold_finrank_four`)**: over any finite field $F$ of odd characteristic and
   extension $E / F$ of degree $4$, every proper $F$-subspace $V$ with $|F|^3 \le |V|$ makes
   $\Gamma(Q_b, V)$ connected of diameter $2$ for all $b \neq 0$, whereas there exists a proper
   nonzero $F$-subspace $U$ of cardinality $|F|^2$ such that $\Gamma(Q_b, U)$ is disconnected for
   all $b \in E$.
3. **Joint intended-domain non-vacuity (`joint_nonvacuity_galoisField_three_four`)**: verifies on a
   single non-degenerate proper subspace
   $V = \ker(\mathrm{Tr}_{\mathbb{F}_{3^4}/\mathbb{F}_3}) \subsetneq \mathbb{F}_{3^4}$ ($q = 3$,
   $n = 4$, $|V| = 27$) that all hypotheses and conclusions of `thm_first`, `thm_main`, and
   `thm_diam` hold simultaneously.

## Main declarations

- `QuadraticSubspaceGraph.thm_main`: unified statement of the five-part connectedness and
  clique-number theorem for proper nonzero subspaces $V$ (`V ≠ ⊤`, `V ≠ ⊥`) in odd characteristic.
- `QuadraticSubspaceGraph.thm_main_general`: unconditional proper-subspace (`V ≠ ⊤`) refinement
  including $V = \bot$.
- `QuadraticSubspaceGraph.connectivity_threshold_finrank_four`: exact connectivity threshold
  $s(4) = 3$ for $\Gamma(Q_b, V)$ in degree-$4$ extensions of odd characteristic.
- `QuadraticSubspaceGraph.joint_nonvacuity_galoisField_three_four`: simultaneous concrete
  instantiation of `thm_first`, `thm_main`, and `thm_diam` over $\mathbb{F}_{3^4} / \mathbb{F}_3$.

## Source correspondence

Corresponds to `godard-reis.tex` (`arXiv:2605.21866v1`):
- `\label{thm:main}` and `\label{eq:near}` (lines 123–141, proved in Section 4.2 lines 312–331):
  `QuadraticSubspaceGraph.thm_main`, `QuadraticSubspaceGraph.thm_main_general`.
- Section 5 connectivity threshold $s(4) = 3$ (lines 363–367):
  `QuadraticSubspaceGraph.connectivity_threshold_finrank_four`.
- Simultaneous non-vacuity across `\label{thm:first}`, `\label{thm:main}`, and `\label{thm:diam}`:
  `QuadraticSubspaceGraph.joint_nonvacuity_galoisField_three_four`.
-/

public section

namespace Papers.arxiv_2605_21866

namespace QuadraticSubspaceGraph

/-! ### 1. Unified Connectedness and Clique-Number Theorem -/

/-- **Main connectedness and clique-number theorem for quadratic subspace graphs**: over a finite
field extension $E / F$ of odd characteristic (`ringChar E ≠ 2`), for every proper nonzero
$F$-subspace $V \subsetneq E$ (`V ≠ ⊤`, `V ≠ ⊥`):
1. $\Gamma(Q_+, V)$ and $\Gamma(Q_-, V)$ are disconnected, and if $\sqrt{|E|} < |V|$ then
   $\Gamma(Q_-, V)$ has $|E| / |V|$ connected components;
2. $\omega(Q_+, V) = 2$ if $N(0, V) = 1$ and $\omega(Q_+, V) = N(0, V)$ otherwise, with
   $\omega(Q_+, V) = |V|$ whenever $[E : F]$ is odd;
3. $\omega(Q_-, V) = \max_{u \in E} N(u^2, V)$, with $N(0, V) = |V| \le \omega(Q_-, V)$ whenever
   $[E : F]$ is odd;
4. for every $b \in E^\times$, $\omega(Q_b, V) \le \sqrt{|E|} + 2$;
5. $|\omega(Q_+, V) - |V|| \le \sqrt{|E|}$ and $|\omega(Q_-, V) - |V|| \le \sqrt{|E|}$. -/
theorem thm_main {F E : Type*} [Field F] [Field E] [Fintype E] [Algebra F E]
    (hchar : ringChar E ≠ 2) {V : Submodule F E} (hV_top : V ≠ ⊤) (hV_bot : V ≠ ⊥) :
    ((¬ (graphPlus V).Connected ∧ ¬ (graphMinus V).Connected) ∧
      (Real.sqrt (Fintype.card E) < (Fintype.card V : ℝ) →
        Nat.card (graphMinus V).ConnectedComponent = Fintype.card E / Fintype.card V)) ∧
    (((graphPlus V).cliqueNum = if sqPreimageCard 0 V = 1 then 2 else sqPreimageCard 0 V) ∧
      (Odd (Module.finrank F E) → (graphPlus V).cliqueNum = Fintype.card V)) ∧
    (((graphMinus V).cliqueNum =
        Finset.univ.sup' Finset.univ_nonempty (fun u : E ↦ sqPreimageCard (u ^ 2) V)) ∧
      (Odd (Module.finrank F E) →
        sqPreimageCard 0 V = Fintype.card V ∧ Fintype.card V ≤ (graphMinus V).cliqueNum)) ∧
    (∀ b : E, b ≠ 0 → ((graphParam b V).cliqueNum : ℝ) ≤ Real.sqrt (Fintype.card E) + 2) ∧
    (|((graphPlus V).cliqueNum : ℝ) - (Fintype.card V : ℝ)| ≤ Real.sqrt (Fintype.card E) ∧
      |((graphMinus V).cliqueNum : ℝ) - (Fintype.card V : ℝ)| ≤ Real.sqrt (Fintype.card E)) :=
  ⟨⟨⟨not_connected_graphPlus hchar hV_top, not_connected_graphMinus hchar hV_top⟩,
      fun hcard ↦ natCard_connectedComponent_graphMinus_eq_div_of_sqrt_lt_card hchar hcard⟩,
    ⟨cliqueNum_graphPlus_eq hchar hV_bot,
      fun hodd ↦ cliqueNum_graphPlus_eq_card_of_odd hchar hodd hV_bot⟩,
    ⟨cliqueNum_graphMinus_eq_sup V,
      fun hodd ↦ card_le_cliqueNum_graphMinus_of_odd hchar hodd V⟩,
    fun _ hb ↦ cliqueNum_graphParam_le_sqrt_add_two hV_top hb,
    ⟨abs_cliqueNum_graphPlus_sub_card_le_sqrt hchar V,
      abs_cliqueNum_graphMinus_sub_card_le_sqrt hchar V⟩⟩

/-- **Unconditional proper-subspace refinement** (`V ≠ ⊤`, including $V = \bot$): all clauses hold
for every proper $F$-subspace $V \subsetneq E$ in odd characteristic when $\omega(Q_+, V)$ at
$N(0, V) = 1$ is evaluated via `IsSquare (-1 : E)`. -/
theorem thm_main_general {F E : Type*} [Field F] [Field E] [Fintype E] [Algebra F E]
    (hchar : ringChar E ≠ 2) {V : Submodule F E} (hV_top : V ≠ ⊤) :
    ((¬ (graphPlus V).Connected ∧ ¬ (graphMinus V).Connected) ∧
      (Real.sqrt (Fintype.card E) < (Fintype.card V : ℝ) →
        Nat.card (graphMinus V).ConnectedComponent = Fintype.card E / Fintype.card V)) ∧
    ((graphPlus V).cliqueNum =
      by classical exact
        if sqPreimageCard 0 V = 1 then (if IsSquare (-1 : E) then 2 else 1)
        else sqPreimageCard 0 V) ∧
    ((graphMinus V).cliqueNum =
      Finset.univ.sup' Finset.univ_nonempty (fun u : E ↦ sqPreimageCard (u ^ 2) V)) ∧
    (∀ b : E, b ≠ 0 → ((graphParam b V).cliqueNum : ℝ) ≤ Real.sqrt (Fintype.card E) + 2) ∧
    (|((graphPlus V).cliqueNum : ℝ) - (Fintype.card V : ℝ)| ≤ Real.sqrt (Fintype.card E) ∧
      |((graphMinus V).cliqueNum : ℝ) - (Fintype.card V : ℝ)| ≤ Real.sqrt (Fintype.card E)) :=
  ⟨⟨⟨not_connected_graphPlus hchar hV_top, not_connected_graphMinus hchar hV_top⟩,
      fun hcard ↦ natCard_connectedComponent_graphMinus_eq_div_of_sqrt_lt_card hchar hcard⟩,
    cliqueNum_graphPlus_eq_general hchar V,
    cliqueNum_graphMinus_eq_sup V,
    fun _ hb ↦ cliqueNum_graphParam_le_sqrt_add_two hV_top hb,
    ⟨abs_cliqueNum_graphPlus_sub_card_le_sqrt hchar V,
      abs_cliqueNum_graphMinus_sub_card_le_sqrt hchar V⟩⟩

/-! ### 2. Exact Connectivity Exponent $s(4) = 3$ for Degree-$4$ Extensions -/

/-- **Sharp connectivity threshold $s(4) = 3$ in degree-$4$ extensions**: over any finite field
extension $E / F$ of odd characteristic with $[E : F] = 4$, every proper $F$-subspace
$V \subsetneq E$ with $|F|^3 \le |V|$ gives a connected graph $\Gamma(Q_b, V)$ of diameter $2$ for
every $b \neq 0$, whereas there exists a proper nonzero $F$-subspace $U \subsetneq E$ of
cardinality $|F|^2$ for which $\Gamma(Q_b, U)$ is disconnected for all $b \in E$. -/
theorem connectivity_threshold_finrank_four {F E : Type*} [Field F] [Fintype F] [Field E]
    [Fintype E] [Algebra F E] (hchar : ringChar E ≠ 2) (hfin : Module.finrank F E = 4) :
    (∀ V : Submodule F E, V ≠ ⊤ → (Fintype.card F) ^ 3 ≤ Fintype.card V →
      ∀ b : E, b ≠ 0 →
        (graphParam b V).Connected ∧ (graphParam b V).ediam = 2 ∧ (graphParam b V).diam = 2) ∧
    (∃ U : Submodule F E,
      U ≠ ⊤ ∧ U ≠ ⊥ ∧ Fintype.card U = (Fintype.card F) ^ 2 ∧
      ∀ b : E, ¬ (graphParam b U).Connected) := by
  refine ⟨fun V hV hcard b hb ↦ ?_, ?_⟩
  · refine thm_diam hchar hV ?_ hb
    rw [hfin, Nat.cast_ofNat, show (3 * (4 : ℝ) / 4) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, ← Nat.cast_pow]
    exact_mod_cast hcard
  · obtain ⟨U, hUt, hUb, hUc, hdis⟩ :=
      exists_subspace_card_eq_pow_not_connected_graphParam hchar (k := 2) (by omega) hfin
    exact ⟨U, hUt, hUb, hUc, fun b ↦ (hdis b).2⟩

/-! ### 3. Joint Intended-Domain Non-Vacuity Over $\mathbb{F}_{3^4} / \mathbb{F}_3$ -/

/-- **Simultaneous concrete verification over $\mathbb{F}_{3^4} / \mathbb{F}_3$**: on the trace-zero
hyperplane $V = \ker(\mathrm{Tr}_{\mathbb{F}_{3^4}/\mathbb{F}_3}) \subsetneq \mathbb{F}_{3^4}$ of
cardinality $27 = 3^3$, `quadPlus`, `quadMinus`, and `quadParam 1` are universally undirected while
$X^2 + X Y - Y^2$ is not universally undirected via `thm_first`, $\Gamma(Q_\pm, V)$ are disconnected
with $\Gamma(Q_-, V)$ having $3$ connected components and $|\omega(Q_\pm, V) - 27| \le 9$ via
`thm_main`, and $\Gamma(Q_1, V)$ is connected of diameter $2$ with $\omega(Q_1, V) \le 11$ via
`thm_diam` and `thm_main`. -/
theorem joint_nonvacuity_galoisField_three_four :
    let E := GaloisField 3 4
    let V : Submodule (ZMod 3) E := LinearMap.ker (Algebra.trace (ZMod 3) E)
    V ≠ ⊤ ∧
      V ≠ ⊥ ∧
      Fintype.card V = 27 ∧
      (∀ W : Submodule (ZMod 3) E,
        IsUndirectedQuadDigraph (quadPlus : QuadraticForm E (E × E)) W ∧
        IsUndirectedQuadDigraph (quadMinus : QuadraticForm E (E × E)) W ∧
        IsUndirectedQuadDigraph (quadParam (1 : E)) W) ∧
      (∃ W : Submodule (ZMod 3) E,
        ¬ IsUndirectedQuadDigraph (mkBinaryQuadForm (1 : E) 1 (-1)) W) ∧
      ¬ (graphPlus V).Connected ∧
      ¬ (graphMinus V).Connected ∧
      Nat.card (graphMinus V).ConnectedComponent = 3 ∧
      |((graphPlus V).cliqueNum : ℝ) - 27| ≤ 9 ∧
      |((graphMinus V).cliqueNum : ℝ) - 27| ≤ 9 ∧
      (graphParam (1 : E) V).cliqueNum ≤ 11 ∧
      (graphParam (1 : E) V).Connected ∧
      (graphParam (1 : E) V).ediam = 2 ∧
      (graphParam (1 : E) V).diam = 2 := by
  intro E V
  have hnv : V ≠ ⊤ ∧ V ≠ ⊥ ∧ Fintype.card V = 27 ∧
      (3 : ℝ) ^ (3 * (4 : ℝ) / 4) ≤ (Fintype.card V : ℝ) ∧
      ((graphParam (1 : E) V).Connected ∧
        (graphParam (1 : E) V).ediam = 2 ∧
        (graphParam (1 : E) V).diam = 2) := nonvacuity_thm_diam_galoisField_three_four
  obtain ⟨hVt, hVb, hcardV, -, hconn1, hediam1, hdiam1⟩ := hnv
  have hchar : ringChar E ≠ 2 := by
    rw [ringChar.eq E 3]
    decide
  have hfinE : Module.finrank (ZMod 3) E = 4 := GaloisField.finrank 3 (by decide)
  have hcardE : Fintype.card E = 81 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 4 (by decide)]
    norm_num
  have hsqrtE : Real.sqrt (Fintype.card E) = 9 := by
    rw [hcardE, show ((81 : ℕ) : ℝ) = (9 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hund_plus : ∀ W : Submodule (ZMod 3) E,
      IsUndirectedQuadDigraph (quadPlus : QuadraticForm E (E × E)) W :=
    (thm_first hchar (by omega : 2 ≤ Module.finrank (ZMod 3) E) quadPlus_ne_zero).mpr
      (Or.inl (by rw [quadPlus_def]; simp))
  have hund_minus : ∀ W : Submodule (ZMod 3) E,
      IsUndirectedQuadDigraph (quadMinus : QuadraticForm E (E × E)) W :=
    (thm_first hchar (by omega : 2 ≤ Module.finrank (ZMod 3) E) quadMinus_ne_zero).mpr
      (Or.inr ⟨by rw [quadMinus_def]; simp, by rw [quadMinus_def]; simp,
        by rw [quadMinus_def]; simp⟩)
  have hund_param : ∀ W : Submodule (ZMod 3) E,
      IsUndirectedQuadDigraph (quadParam (1 : E)) W :=
    (thm_first hchar (by omega : 2 ≤ Module.finrank (ZMod 3) E) (quadParam_ne_zero 1)).mpr
      (Or.inl (by rw [quadParam_def]; simp))
  have hnot_und : ∃ W : Submodule (ZMod 3) E,
      ¬ IsUndirectedQuadDigraph (mkBinaryQuadForm (1 : E) 1 (-1)) W := by
    by_contra! hall
    have hQ0 : mkBinaryQuadForm (1 : E) 1 (-1) ≠ 0 := by
      rw [ne_eq, quadForm_eq_zero_iff]
      simp
    have hiff := (thm_first hchar (by omega : 2 ≤ Module.finrank (ZMod 3) E) hQ0).mp hall
    simp only [quadFormCoeffA_mkBinaryQuadForm, quadFormCoeffB_mkBinaryQuadForm,
      quadFormCoeffC_mkBinaryQuadForm, one_ne_zero, false_and, or_false] at hiff
    exact Ring.neg_one_ne_one_of_char_ne_two hchar hiff.symm
  have hmain := thm_main hchar hVt hVb
  obtain ⟨⟨⟨hnconnP, hnconnM⟩, hcompM⟩, -, -, hparamB, ⟨hdevP, hdevM⟩⟩ := hmain
  have hcomp3 : Nat.card (graphMinus V).ConnectedComponent = 3 := by
    have hgt : Real.sqrt (Fintype.card E) < (Fintype.card V : ℝ) := by
      rw [hsqrtE, hcardV]
      norm_num
    rw [hcompM hgt, hcardE, hcardV]
  have hdevP9 : |((graphPlus V).cliqueNum : ℝ) - 27| ≤ 9 := by
    rwa [hcardV, Nat.cast_ofNat, hsqrtE] at hdevP
  have hdevM9 : |((graphMinus V).cliqueNum : ℝ) - 27| ≤ 9 := by
    rwa [hcardV, Nat.cast_ofNat, hsqrtE] at hdevM
  have hcl11 : (graphParam (1 : E) V).cliqueNum ≤ 11 := by
    have h1 : ((graphParam (1 : E) V).cliqueNum : ℝ) ≤ (11 : ℕ) := by
      rw [Nat.cast_ofNat]
      linarith [hparamB 1 one_ne_zero, hsqrtE]
    exact Nat.cast_le.mp h1
  exact ⟨hVt, hVb, hcardV, fun W ↦ ⟨hund_plus W, hund_minus W, hund_param W⟩,
    hnot_und, hnconnP, hnconnM, hcomp3, hdevP9, hdevM9, hcl11, hconn1, hediam1, hdiam1⟩

end QuadraticSubspaceGraph

end Papers.arxiv_2605_21866
