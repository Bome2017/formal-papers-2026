module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mason Shurman, Scott Albert Sibley, "An
   Upper Bound on the Hat Guessing Number of Graphs", arXiv:2607.07994,
   https://arxiv.org/abs/2607.07994. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2607_07994.AuxiliaryGraph

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Main Hat Guessing Upper Bound, Quadratic Relaxation, and Sharpness

Formalization under standard Lean axioms of the deterministic main results of Sections 1 and 4 of
Mason Shurman and Scott Albert Sibley, *"An Upper Bound on the Hat Guessing Number of Graphs"*
(`arXiv:2607.07994`).

Combining the piecewise rational lower bound on $|V| / k$ from the bipartite auxiliary-graph
double-counting argument with quadratic completion of the square yields the general upper bound
$$\mathrm{HG}(G) \le 1 + \frac{\Delta}{2} +
  \frac{\sqrt{(\Delta + 2)^2 + 2(n^2 - 3n - n\Delta)}}{2}$$
for every finite simple graph $G$ on $n = |V|$ vertices with maximum degree $\Delta$, together with
strict improvement over $n$ whenever $\Delta + 1 < n$, the rational relaxation
$\mathrm{HG}(G) \le 1 + \frac{3n}{4} + \frac{\Delta^2}{4n}$, and the uniform linear separation
$\mathrm{HG}(G) \le (1 - \zeta) n$ for graphs satisfying $\Delta \le (1 - \varepsilon) n$. We also
establish exact equality on complete graphs $K_n$ and $E_2$, exhibit the connected non-complete
path $P_3$ on `Fin 3` where $\Delta(P_3) = 2 = n - 1$ and the upper bound equals $n$, prove the
sharp explicit threshold $n \ge 8 / \varepsilon$ for $\zeta(\varepsilon) = \varepsilon / 8$
alongside a $K_9$ counterexample to the literal threshold $n > 8$ written in the proof, and
construct a concrete $100$-vertex balanced bipartite witness in the large-degree regime
$n / e < \Delta \le (1 - \varepsilon) n$.

## Main declarations

- **Upper-bound function & radicand properties**: `hatUpperBound`, `hatUpperBound_def`,
  `radicand_nonneg`, `div_two_le_hatUpperBound`.
- **Main upper bound & strictness criterion**: `le_hatUpperBound_of_hasWinningStrategy`,
  `hatGuessingNumber_le_hatUpperBound`, `hatGuessingNumber_le_upperBound`,
  `hatUpperBound_lt_card_iff`, `hatGuessingNumber_lt_card_of_maxDegree_add_one_lt`.
- **Quadratic relaxation & asymptotic gap**: `hatGuessingNumber_le_one_add_three_quarters_add_sq`,
  `hatGuessingNumber_le_one_sub_div_eight`, `exists_pos_hatGuessingNumber_le_one_sub_mul`,
  `exists_pos_eventually_hatGuessingNumber_le_one_sub_mul`.
- **Complete-graph sharpness, counterexamples & intended-domain witness**:
  `hatGuessingNumber_top`, `hatGuessingNumber_top_eq_upperBound`,
  `hatGuessingNumber_eq_upperBound_top_fin_one`, `hatGuessingNumber_eq_upperBound_bot_fin_two`,
  `hatGuessingNumber_eq_upperBound_top_fin_two`,
  `exists_noncomplete_connected_hatUpperBound_eq_card`,
  `not_hatGuessingNumber_le_one_sub_div_eight_completeGraph_nine`,
  `exists_noncomplete_large_maxDegree_witness`.

## Source correspondence

Corresponds to `draft.tex` (`arXiv:2607.07994`):
- Section 1, Theorem 1.1 and Section 4 proof: `hatUpperBound`,
  `hatUpperBound_def`, `radicand_nonneg`, `div_two_le_hatUpperBound`,
  `le_hatUpperBound_of_hasWinningStrategy`, `hatGuessingNumber_le_hatUpperBound`,
  `hatGuessingNumber_le_upperBound`.
- Section 1 strictness remark (line 248): `hatUpperBound_lt_card_iff`,
  `hatGuessingNumber_lt_card_of_maxDegree_add_one_lt`,
  `exists_noncomplete_connected_hatUpperBound_eq_card`.
- Section 1, Corollary 2 and Section 4 proof:
  `hatGuessingNumber_le_one_add_three_quarters_add_sq`, `hatGuessingNumber_le_one_sub_div_eight`,
  `exists_pos_hatGuessingNumber_le_one_sub_mul`,
  `exists_pos_eventually_hatGuessingNumber_le_one_sub_mul`.
- Sharpness, line-248 and line-493 counterexamples, and regime $\Delta > n / e$ witness:
  `hatGuessingNumber_top`, `hatGuessingNumber_top_eq_upperBound`,
  `hatGuessingNumber_eq_upperBound_top_fin_one`, `hatGuessingNumber_eq_upperBound_bot_fin_two`,
  `hatGuessingNumber_eq_upperBound_top_fin_two`,
  `exists_noncomplete_connected_hatUpperBound_eq_card`,
  `not_hatGuessingNumber_le_one_sub_div_eight_completeGraph_nine`,
  `exists_noncomplete_large_maxDegree_witness`.

## Formalization Notes

- **Prose strictness remark in Section 1 (`draft.tex`, line 248)**:
  Commenting on Theorem 1.1, line 248 remarks that the bound is "always
  better than the trivial bound for non-complete graphs". Since Theorem 1.1 depends on $G$ only
  through $n$ and $\Delta$, strict inequality `hatUpperBound n Δ < n` holds if and only if $G$ has
  no universal vertex, i.e., $\Delta < n - 1$ (`hatUpperBound_lt_card_iff`,
  `hatGuessingNumber_lt_card_of_maxDegree_add_one_lt`). On the connected non-complete $3$-vertex
  path $P_3 = K_{1, 2}$ (`Fin 3` with center `1` adjacent to `0` and `2`), one has $P_3 \ne K_3$
  and $\Delta(P_3) = 2 = n - 1$, so the Theorem 1.1 bound evaluates to $3 = n$
  (`exists_noncomplete_connected_hatUpperBound_eq_card`).
- **Proof-step threshold typo in Section 4, Proof of Corollary 2 (`draft.tex`, line 493)**:
  The statement of Corollary 2 holds as stated ("for $n$ sufficiently large"),
  and the preceding inequality $\mathrm{HG}(G) \le 1 + (1 - \varepsilon / 2 + \varepsilon^2 / 4) n$
  for $\varepsilon \in (0, 1]$ and $\Delta \le (1 - \varepsilon) n$ holds for all $n \ge 1$. On
  line 493, when specializing to $\zeta(\varepsilon) = \varepsilon / 8$, the proof writes
  "for graphs $G$ on $n > 8$ vertices, $\mathrm{HG}(G) \le (1 - \zeta) n$", omitting division by
  $\varepsilon$ in the threshold $n \ge 8 / \varepsilon$. For $G = K_9$ and $\varepsilon = 1 / 10$,
  one has $n = 9 > 8$ and $\Delta = 8 < 8.1 = (1 - \varepsilon) n$, whereas
  $\mathrm{HG}(K_9) = 9 > 711 / 80 = (1 - \varepsilon / 8) n$
  (`not_hatGuessingNumber_le_one_sub_div_eight_completeGraph_nine`). Replacing $n > 8$ by
  $n \ge 8 / \varepsilon$ makes the explicit bound $\zeta(\varepsilon) = \varepsilon / 8$ hold for
  all $\varepsilon \in (0, 1]$ (`hatGuessingNumber_le_one_sub_div_eight`).
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2607_07994

/-! ### 1. Upper-Bound Function and Algebraic Radicand Properties -/

section UpperBoundFunction

/-- Upper-bound expression
$1 + \frac{\Delta}{2} + \frac{1}{2}\sqrt{(\Delta + 2)^2 + 2(n^2 - 3n - n\Delta)}$
for the hat guessing number of an $n$-vertex graph of maximum degree $\Delta$. -/
noncomputable def hatUpperBound (n Δ : ℕ) : ℝ :=
  1 + (Δ : ℝ) / 2 +
    Real.sqrt (((Δ : ℝ) + 2) ^ 2 + 2 * ((n : ℝ) ^ 2 - 3 * (n : ℝ) - (n : ℝ) * (Δ : ℝ))) / 2

/-- Definitional expansion of `hatUpperBound`. -/
theorem hatUpperBound_def (n Δ : ℕ) :
    hatUpperBound n Δ =
      1 + (Δ : ℝ) / 2 +
        Real.sqrt (((Δ : ℝ) + 2) ^ 2 +
          2 * ((n : ℝ) ^ 2 - 3 * (n : ℝ) - (n : ℝ) * (Δ : ℝ))) / 2 := rfl

private lemma radicand_eq_sum_sq (n Δ : ℝ) :
    (Δ + 2) ^ 2 + 2 * (n ^ 2 - 3 * n - n * Δ) =
      (n - 2 - Δ) ^ 2 + (n - 1) ^ 2 - 1 := by
  ring

private lemma radicand_nonneg_of_two_le {n : ℕ} (hn : 2 ≤ n) (Δ : ℕ) :
    0 ≤ ((Δ : ℝ) + 2) ^ 2 + 2 * ((n : ℝ) ^ 2 - 3 * (n : ℝ) - (n : ℝ) * (Δ : ℝ)) := by
  rw [radicand_eq_sum_sq]
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq1 : (1 : ℝ) ≤ ((n : ℝ) - 1) ^ 2 := by nlinarith
  have hsq0 : (0 : ℝ) ≤ ((n : ℝ) - 2 - (Δ : ℝ)) ^ 2 := sq_nonneg _
  linarith

/-- Nonnegativity of the discriminant radicand
$(\Delta + 2)^2 + 2(n^2 - 3n - n\Delta)$ across all degree pairs `(n, Δ)` realizable by finite
simple graphs (`(n = 0 ∧ Δ = 0) ∨ (1 ≤ n ∧ Δ ≤ n - 1)`). -/
theorem radicand_nonneg {n Δ : ℕ} (h : (n = 0 ∧ Δ = 0) ∨ (1 ≤ n ∧ Δ ≤ n - 1)) :
    0 ≤ ((Δ : ℝ) + 2) ^ 2 + 2 * ((n : ℝ) ^ 2 - 3 * (n : ℝ) - (n : ℝ) * (Δ : ℝ)) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hn1, hΔ⟩
  · norm_num
  · by_cases hn2 : 2 ≤ n
    · exact radicand_nonneg_of_two_le hn2 Δ
    · have hn_eq : n = 1 := by omega
      have hΔ_eq : Δ = 0 := by omega
      subst hn_eq hΔ_eq
      norm_num

private lemma le_sqrt_of_sq_le_real {x y : ℝ} (h : x ^ 2 ≤ y) : x ≤ Real.sqrt y := by
  by_cases hx : x ≤ 0
  · exact hx.trans (Real.sqrt_nonneg y)
  · push Not at hx
    exact (Real.sqrt_sq hx.le).symm.trans_le (Real.sqrt_le_sqrt h)

/-- For every `n ≥ 2` and every `Δ : ℕ`, `(n : ℝ) / 2 ≤ hatUpperBound n Δ`. -/
theorem div_two_le_hatUpperBound {n : ℕ} (hn : 2 ≤ n) (Δ : ℕ) :
    (n : ℝ) / 2 ≤ hatUpperBound n Δ := by
  rw [hatUpperBound_def]
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq1 : (1 : ℝ) ≤ ((n : ℝ) - 1) ^ 2 := by nlinarith
  have hsq_le : ((n : ℝ) - 2 - (Δ : ℝ)) ^ 2 ≤
      ((Δ : ℝ) + 2) ^ 2 + 2 * ((n : ℝ) ^ 2 - 3 * (n : ℝ) - (n : ℝ) * (Δ : ℝ)) := by
    rw [radicand_eq_sum_sq]
    linarith
  have hsqrt : (n : ℝ) - 2 - (Δ : ℝ) ≤
      Real.sqrt (((Δ : ℝ) + 2) ^ 2 +
        2 * ((n : ℝ) ^ 2 - 3 * (n : ℝ) - (n : ℝ) * (Δ : ℝ))) :=
    le_sqrt_of_sq_le_real hsq_le
  linarith

end UpperBoundFunction

/-! ### 2. Main Upper Bound and Strictness Criterion -/

section MainUpperBound

private lemma maxDegree_le_card_sub_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.maxDegree ≤ Fintype.card V - 1 :=
  G.maxDegree_le_of_forall_degree_le (Fintype.card V - 1) fun v ↦
    Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)

private lemma cast_maxDegree_le_card_sub_one {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.maxDegree : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  have hnat : G.maxDegree ≤ Fintype.card V - 1 := maxDegree_le_card_sub_one G
  have hcast : (G.maxDegree : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
  rwa [Nat.cast_sub hn, Nat.cast_one] at hcast

/-- Every winning `k`-color ordinary hat-guessing strategy on a finite graph `G` satisfies
`(k : ℝ) ≤ hatUpperBound (Fintype.card V) G.maxDegree`. -/
theorem le_hatUpperBound_of_hasWinningStrategy {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hwin : G.HasWinningStrategy k) :
    (k : ℝ) ≤ hatUpperBound (Fintype.card V) G.maxDegree := by
  have hk0 : 0 < k := hwin.1
  have hk_le_card : k ≤ Fintype.card V := hwin.le_card
  by_cases hk1 : k = 1
  · subst hk1
    rw [hatUpperBound_def, Nat.cast_one]
    have hΔ_nn : (0 : ℝ) ≤ (G.maxDegree : ℝ) := Nat.cast_nonneg _
    have hsqrt_nn : (0 : ℝ) ≤
        Real.sqrt (((G.maxDegree : ℝ) + 2) ^ 2 +
          2 * ((Fintype.card V : ℝ) ^ 2 - 3 * (Fintype.card V : ℝ) -
            (Fintype.card V : ℝ) * (G.maxDegree : ℝ))) :=
      Real.sqrt_nonneg _
    linarith
  · have hk2 : 1 < k := by omega
    have hn2 : 2 ≤ Fintype.card V := by omega
    have hmin := min_two_one_add_le_card_div_of_hasWinningStrategy hk2 hwin
    have hkr_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
    set n : ℝ := (Fintype.card V : ℝ)
    set Δ : ℝ := (G.maxDegree : ℝ)
    set kr : ℝ := (k : ℝ)
    have hkr_pos : 0 < kr := by linarith
    have hkr1_pos : 0 < kr - 1 := by linarith
    set B : ℝ := 1 + (2 - n / kr) * ((1 / 2 : ℝ) * ((n - 1 - Δ) / (kr - 1)))
    by_cases hcase : 2 ≤ B
    · have h2le : 2 ≤ n / kr := by
        simpa [min_eq_left hcase] using hmin
      have hkr_le_half : kr ≤ n / 2 := by
        have hmul : 2 * kr ≤ n := (le_div_iff₀ hkr_pos).mp h2le
        linarith
      exact hkr_le_half.trans (div_two_le_hatUpperBound hn2 G.maxDegree)
    · push Not at hcase
      have hBle : B ≤ n / kr := by
        simpa [min_eq_right hcase.le] using hmin
      have hprod_pos : 0 < 2 * kr * (kr - 1) := by positivity
      have hmul : B * (2 * kr * (kr - 1)) ≤ (n / kr) * (2 * kr * (kr - 1)) :=
        mul_le_mul_of_nonneg_right hBle hprod_pos.le
      have hB_simp : B * (2 * kr * (kr - 1)) =
          2 * kr * (kr - 1) + (2 * kr - n) * (n - 1 - Δ) := by
        dsimp only [B]
        field_simp [hkr_pos.ne', hkr1_pos.ne']
      have hR_simp : (n / kr) * (2 * kr * (kr - 1)) = 2 * n * (kr - 1) := by
        field_simp [hkr_pos.ne']
      rw [hB_simp, hR_simp] at hmul
      have hsq : (2 * kr - (Δ + 2)) ^ 2 ≤
          (Δ + 2) ^ 2 + 2 * (n ^ 2 - 3 * n - n * Δ) := by
        have hid : ((Δ + 2) ^ 2 + 2 * (n ^ 2 - 3 * n - n * Δ)) - (2 * kr - (Δ + 2)) ^ 2 =
            2 * (2 * n * (kr - 1) - (2 * kr * (kr - 1) + (2 * kr - n) * (n - 1 - Δ))) := by
          ring
        linarith
      have hsqrt : 2 * kr - (Δ + 2) ≤
          Real.sqrt ((Δ + 2) ^ 2 + 2 * (n ^ 2 - 3 * n - n * Δ)) :=
        le_sqrt_of_sq_le_real hsq
      rw [hatUpperBound_def]
      linarith

/-- Upper bound `(G.hatGuessingNumber : ℝ) ≤ hatUpperBound (Fintype.card V) G.maxDegree` for any
finite simple graph `G`. -/
theorem hatGuessingNumber_le_hatUpperBound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.hatGuessingNumber : ℝ) ≤ hatUpperBound (Fintype.card V) G.maxDegree := by
  by_cases hV : Nonempty V
  · exact le_hatUpperBound_of_hasWinningStrategy
      (SimpleGraph.hasWinningStrategy_iff_pos_le.mpr ⟨SimpleGraph.hatGuessingNumber_pos G, le_rfl⟩)
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [SimpleGraph.hatGuessingNumber_of_isEmpty G, Nat.cast_zero, hatUpperBound_def]
    have hΔ_nn : (0 : ℝ) ≤ (G.maxDegree : ℝ) := Nat.cast_nonneg _
    have hsqrt_nn : (0 : ℝ) ≤
        Real.sqrt (((G.maxDegree : ℝ) + 2) ^ 2 +
          2 * ((Fintype.card V : ℝ) ^ 2 - 3 * (Fintype.card V : ℝ) -
            (Fintype.card V : ℝ) * (G.maxDegree : ℝ))) :=
      Real.sqrt_nonneg _
    linarith

/-- For any finite graph `G` on `|V|` vertices with maximum degree `G.maxDegree`,
$$\mathrm{HG}(G) \le 1 + \frac{\Delta}{2} +
  \frac{\sqrt{(\Delta + 2)^2 + 2(|V|^2 - 3|V| - |V|\Delta)}}{2}.$$ -/
theorem hatGuessingNumber_le_upperBound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.hatGuessingNumber : ℝ) ≤
      1 + (G.maxDegree : ℝ) / 2 +
        Real.sqrt (((G.maxDegree : ℝ) + 2) ^ 2 +
          2 * ((Fintype.card V : ℝ) ^ 2 - 3 * (Fintype.card V : ℝ) -
            (Fintype.card V : ℝ) * (G.maxDegree : ℝ))) / 2 :=
  hatGuessingNumber_le_hatUpperBound G

/-- On any nonempty finite graph `G`, `hatUpperBound (Fintype.card V) G.maxDegree` is strictly
smaller than `Fintype.card V` if and only if `G.maxDegree + 1 < Fintype.card V`. -/
theorem hatUpperBound_lt_card_iff {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    hatUpperBound (Fintype.card V) G.maxDegree < (Fintype.card V : ℝ) ↔
      G.maxDegree + 1 < Fintype.card V := by
  have hn_nat : 1 ≤ Fintype.card V := Fintype.card_pos
  have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.one_le_cast.mpr hn_nat
  have hΔ_nat : G.maxDegree ≤ Fintype.card V - 1 := maxDegree_le_card_sub_one G
  have hrad_nn : 0 ≤
      ((G.maxDegree : ℝ) + 2) ^ 2 +
        2 * ((Fintype.card V : ℝ) ^ 2 - 3 * (Fintype.card V : ℝ) -
          (Fintype.card V : ℝ) * (G.maxDegree : ℝ)) :=
    radicand_nonneg (Or.inr ⟨hn_nat, hΔ_nat⟩)
  set n : ℝ := (Fintype.card V : ℝ)
  set Δ : ℝ := (G.maxDegree : ℝ)
  set R : ℝ := (Δ + 2) ^ 2 + 2 * (n ^ 2 - 3 * n - n * Δ)
  have hΔ_le : Δ ≤ n - 1 := cast_maxDegree_le_card_sub_one G
  have hM_nn : 0 ≤ 2 * n - 2 - Δ := by linarith
  have hdiff : (2 * n - 2 - Δ) ^ 2 - R = 2 * n * (n - 1 - Δ) := by
    dsimp only [R]
    ring
  rw [hatUpperBound_def]
  change 1 + Δ / 2 + Real.sqrt R / 2 < n ↔ G.maxDegree + 1 < Fintype.card V
  have hlin : 1 + Δ / 2 + Real.sqrt R / 2 < n ↔ Real.sqrt R < 2 * n - 2 - Δ := by
    constructor <;> intro h <;> linarith
  rw [hlin]
  have hsqrt_iff : Real.sqrt R < 2 * n - 2 - Δ ↔ R < (2 * n - 2 - Δ) ^ 2 := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hsq := mul_self_lt_mul_self (Real.sqrt_nonneg R) h
      simpa only [sq, Real.mul_self_sqrt hrad_nn] using hsq
    · by_contra! hge
      have hsq := mul_self_le_mul_self hM_nn hge
      rw [Real.mul_self_sqrt hrad_nn] at hsq
      linarith [show (2 * n - 2 - Δ) * (2 * n - 2 - Δ) = (2 * n - 2 - Δ) ^ 2 by ring]
  rw [hsqrt_iff]
  have hpos_iff : R < (2 * n - 2 - Δ) ^ 2 ↔ Δ + 1 < n := by
    constructor
    · intro h
      have hprod_pos : 0 < 2 * n * (n - 1 - Δ) := by linarith
      have h2n_pos : 0 < 2 * n := by positivity
      have hsub_pos : 0 < n - 1 - Δ := pos_of_mul_pos_right hprod_pos h2n_pos.le
      linarith
    · intro h
      have hprod_pos : 0 < 2 * n * (n - 1 - Δ) := mul_pos (by positivity) (by linarith)
      linarith
  rw [hpos_iff]
  dsimp only [Δ, n]
  exact_mod_cast Iff.rfl

/-- Every finite graph `G` with `G.maxDegree + 1 < Fintype.card V` satisfies the strict inequality
`G.hatGuessingNumber < Fintype.card V`. -/
theorem hatGuessingNumber_lt_card_of_maxDegree_add_one_lt {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hΔ : G.maxDegree + 1 < Fintype.card V) :
    G.hatGuessingNumber < Fintype.card V := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hlt : (G.hatGuessingNumber : ℝ) < (Fintype.card V : ℝ) :=
    (hatGuessingNumber_le_hatUpperBound G).trans_lt ((hatUpperBound_lt_card_iff G).mpr hΔ)
  exact_mod_cast hlt

end MainUpperBound

/-! ### 3. Quadratic Relaxation and Asymptotic Linear Gap -/

section QuadraticRelaxation

/-- Rational upper bound
$$\mathrm{HG}(G) \le 1 + \frac{3|V|}{4} + \frac{\Delta^2}{4|V|}$$
for every nonempty finite graph `G`. -/
theorem hatGuessingNumber_le_one_add_three_quarters_add_sq {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.hatGuessingNumber : ℝ) ≤
      1 + 3 * (Fintype.card V : ℝ) / 4 +
        (G.maxDegree : ℝ) ^ 2 / (4 * (Fintype.card V : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  set n : ℝ := (Fintype.card V : ℝ)
  set Δ : ℝ := (G.maxDegree : ℝ)
  have hn_pos : 0 < n := by positivity
  have hΔ_le : Δ ≤ n - 1 := cast_maxDegree_le_card_sub_one G
  have hrad_le : (Δ + 2) ^ 2 + 2 * (n ^ 2 - 3 * n - n * Δ) ≤ n ^ 2 + (n - Δ) ^ 2 := by
    have hid : (n ^ 2 + (n - Δ) ^ 2) - ((Δ + 2) ^ 2 + 2 * (n ^ 2 - 3 * n - n * Δ)) =
        4 * (n - 1 - Δ) + 2 * n := by ring
    linarith
  have hsqrt1 : Real.sqrt ((Δ + 2) ^ 2 + 2 * (n ^ 2 - 3 * n - n * Δ)) ≤
      Real.sqrt (n ^ 2 + (n - Δ) ^ 2) :=
    Real.sqrt_le_sqrt hrad_le
  have hsqrt2 : Real.sqrt (n ^ 2 + (n - Δ) ^ 2) ≤ n + (n - Δ) ^ 2 / (2 * n) := by
    have hrhs_nn : 0 ≤ n + (n - Δ) ^ 2 / (2 * n) := by positivity
    have hsq : n ^ 2 + (n - Δ) ^ 2 ≤ (n + (n - Δ) ^ 2 / (2 * n)) ^ 2 := by
      have hid : (n + (n - Δ) ^ 2 / (2 * n)) ^ 2 - (n ^ 2 + (n - Δ) ^ 2) =
          ((n - Δ) ^ 2 / (2 * n)) ^ 2 := by
        field_simp [hn_pos.ne']
        ring
      have hsq_nn : 0 ≤ ((n - Δ) ^ 2 / (2 * n)) ^ 2 := sq_nonneg _
      linarith
    exact (Real.sqrt_le_iff).mpr ⟨hrhs_nn, hsq⟩
  have hmain := hatGuessingNumber_le_upperBound G
  have halg : 1 + Δ / 2 + (n + (n - Δ) ^ 2 / (2 * n)) / 2 =
      1 + 3 * n / 4 + Δ ^ 2 / (4 * n) := by
    field_simp [hn_pos.ne']
    ring
  calc (G.hatGuessingNumber : ℝ)
      ≤ 1 + Δ / 2 + Real.sqrt ((Δ + 2) ^ 2 + 2 * (n ^ 2 - 3 * n - n * Δ)) / 2 := hmain
    _ ≤ 1 + Δ / 2 + Real.sqrt (n ^ 2 + (n - Δ) ^ 2) / 2 := by linarith
    _ ≤ 1 + Δ / 2 + (n + (n - Δ) ^ 2 / (2 * n)) / 2 := by linarith
    _ = 1 + 3 * n / 4 + Δ ^ 2 / (4 * n) := halg

/-- Explicit threshold bound: for `0 < ε ≤ 1`, every finite graph `G` with
`8 / ε ≤ (Fintype.card V : ℝ)` and `(G.maxDegree : ℝ) ≤ (1 - ε) * (Fintype.card V : ℝ)` satisfies
`(G.hatGuessingNumber : ℝ) ≤ (1 - ε / 8) * (Fintype.card V : ℝ)`. -/
theorem hatGuessingNumber_le_one_sub_div_eight {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hn : 8 / ε ≤ (Fintype.card V : ℝ))
    (hΔ : (G.maxDegree : ℝ) ≤ (1 - ε) * (Fintype.card V : ℝ)) :
    (G.hatGuessingNumber : ℝ) ≤ (1 - ε / 8) * (Fintype.card V : ℝ) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := lt_of_lt_of_le (by positivity) hn
  have hne : Nonempty V := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hn_pos)
  set n : ℝ := (Fintype.card V : ℝ)
  set Δ : ℝ := (G.maxDegree : ℝ)
  have hquad := hatGuessingNumber_le_one_add_three_quarters_add_sq G
  have hΔ_nn : 0 ≤ Δ := Nat.cast_nonneg _
  have hΔ_sq : Δ ^ 2 ≤ ((1 - ε) * n) ^ 2 := by
    have hmul := mul_self_le_mul_self hΔ_nn hΔ
    simpa only [sq] using hmul
  have hdiv : Δ ^ 2 / (4 * n) ≤ ((1 - ε) * n) ^ 2 / (4 * n) :=
    div_le_div_of_nonneg_right hΔ_sq (by positivity)
  have hsimp_div : ((1 - ε) * n) ^ 2 / (4 * n) = (1 - ε) ^ 2 * n / 4 := by
    field_simp [hn_pos.ne']
  have hstep1 : (G.hatGuessingNumber : ℝ) ≤ 1 + (1 - ε / 2 + ε ^ 2 / 4) * n := by
    calc (G.hatGuessingNumber : ℝ)
        ≤ 1 + 3 * n / 4 + Δ ^ 2 / (4 * n) := hquad
      _ ≤ 1 + 3 * n / 4 + (1 - ε) ^ 2 * n / 4 := by linarith [hdiv, hsimp_div]
      _ = 1 + (1 - ε / 2 + ε ^ 2 / 4) * n := by ring
  have h1 : 1 ≤ (ε / 8) * n := by
    have hmul := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ ε / 8)
    have hcancel : (ε / 8) * (8 / ε) = 1 := by field_simp [hε0.ne']
    linarith
  have hrem_nn : 0 ≤ (ε * (1 - ε) / 4) * n := by
    have h1sub : 0 ≤ 1 - ε := by linarith
    positivity
  have hgap : 1 + (1 - ε / 2 + ε ^ 2 / 4) * n ≤ (1 - ε / 8) * n := by
    have hid : (1 - ε / 8) * n - (1 + (1 - ε / 2 + ε ^ 2 / 4) * n) =
        ((ε / 8) * n - 1) + (ε * (1 - ε) / 4) * n := by ring
    linarith
  exact hstep1.trans hgap

/-- For every `ε > 0`, there exist `ζ > 0` and `N : ℕ` (uniform across all finite vertex types `V`)
such that every graph `G` with `N ≤ Fintype.card V` and
`(G.maxDegree : ℝ) ≤ (1 - ε) * (Fintype.card V : ℝ)` satisfies
`(G.hatGuessingNumber : ℝ) ≤ (1 - ζ) * (Fintype.card V : ℝ)`. -/
theorem exists_pos_hatGuessingNumber_le_one_sub_mul.{u} {ε : ℝ} (hε : 0 < ε) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ N : ℕ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V)
      [DecidableRel G.Adj], N ≤ Fintype.card V →
      (G.maxDegree : ℝ) ≤ (1 - ε) * (Fintype.card V : ℝ) →
      (G.hatGuessingNumber : ℝ) ≤ (1 - ζ) * (Fintype.card V : ℝ) := by
  set ε₀ : ℝ := min ε 1
  have hε₀_pos : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀_le1 : ε₀ ≤ 1 := min_le_right ε 1
  have hε₀_leε : ε₀ ≤ ε := min_le_left ε 1
  refine ⟨ε₀ / 8, by positivity, ⌈8 / ε₀⌉₊ + 1, fun V _ G _ hN hΔ ↦ ?_⟩
  have hn_ceil : 8 / ε₀ ≤ (⌈8 / ε₀⌉₊ : ℝ) := Nat.le_ceil (8 / ε₀)
  have hN_cast : (⌈8 / ε₀⌉₊ : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by exact_mod_cast hN
  have hn_ge : 8 / ε₀ ≤ (Fintype.card V : ℝ) := by linarith
  have hΔ₀ : (G.maxDegree : ℝ) ≤ (1 - ε₀) * (Fintype.card V : ℝ) := by
    have hn_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    have hcoef : 1 - ε ≤ 1 - ε₀ := by linarith
    exact hΔ.trans (mul_le_mul_of_nonneg_right hcoef hn_nn)
  exact hatGuessingNumber_le_one_sub_div_eight G hε₀_pos hε₀_le1 hn_ge hΔ₀

/-- Eventual `Filter.atTop` formulation on `Fin n`: for every `ε > 0`, there exists `ζ > 0` such
that eventually for all `n`, every simple graph `G` on `Fin n` with
`(G.maxDegree : ℝ) ≤ (1 - ε) * n` satisfies `(G.hatGuessingNumber : ℝ) ≤ (1 - ζ) * n`. -/
theorem exists_pos_eventually_hatGuessingNumber_le_one_sub_mul {ε : ℝ} (hε : 0 < ε) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (G.maxDegree : ℝ) ≤ (1 - ε) * (n : ℝ) →
        (G.hatGuessingNumber : ℝ) ≤ (1 - ζ) * (n : ℝ) := by
  obtain ⟨ζ, hζ, N, hN⟩ := exists_pos_hatGuessingNumber_le_one_sub_mul.{0} hε
  refine ⟨ζ, hζ, Filter.eventually_atTop.mpr ⟨N, fun n hn G hdec hΔ ↦ ?_⟩⟩
  simpa using @hN (Fin n) inferInstance G hdec (by simpa using hn) (by simpa using hΔ)

end QuadraticRelaxation

/-! ### 4. Complete-Graph Sharpness, Counterexamples, and Large-Degree Witness -/

section SharpnessAndWitnesses

private lemma hatGuessingNumber_top_fin (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).hatGuessingNumber = n := by
  rcases n with _ | m
  · exact SimpleGraph.hatGuessingNumber_of_isEmpty _
  · refine le_antisymm
      ((SimpleGraph.hatGuessingNumber_le_card _).trans_eq (Fintype.card_fin (m + 1))) ?_
    let S : (⊤ : SimpleGraph (Fin (m + 1))).HatStrategy (Fin (m + 1)) :=
      ⟨fun u σ ↦ u - ∑ v ∈ (Finset.univ.erase u).attach,
        σ ⟨v.1, (Finset.mem_erase.mp v.2).1.symm⟩⟩
    refine le_csSup (SimpleGraph.bddAbove_hasWinningStrategy _)
      ⟨Nat.succ_pos m, S, fun c ↦ ?_⟩
    let u : Fin (m + 1) := ∑ x : Fin (m + 1), c x
    have u_def : u = ∑ x : Fin (m + 1), c x := rfl
    refine ⟨u, ?_⟩
    change u - ∑ v ∈ (Finset.univ.erase u).attach, c v.1 = c u
    rw [Finset.sum_attach (Finset.univ.erase u) c]
    have hsplit : u = c u + ∑ x ∈ Finset.univ.erase u, c x :=
      u_def.trans (Finset.add_sum_erase Finset.univ c (Finset.mem_univ u)).symm
    exact sub_eq_of_eq_add hsplit

/-- The complete graph on any finite vertex type `V` satisfies
`(⊤ : SimpleGraph V).hatGuessingNumber = Fintype.card V`. -/
theorem hatGuessingNumber_top {V : Type*} [Fintype V] :
    (⊤ : SimpleGraph V).hatGuessingNumber = Fintype.card V := by
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let eG : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph (Fin (Fintype.card V))) :=
    { toEquiv := eV
      map_rel_iff' := by
        intro x y
        exact eV.injective.ne_iff }
  exact eG.hatGuessingNumber_eq.trans (hatGuessingNumber_top_fin (Fintype.card V))

private lemma degree_top_eq {V : Type*} [Fintype V] [DecidableRel (⊤ : SimpleGraph V).Adj]
    (v : V) :
    (⊤ : SimpleGraph V).degree v = Fintype.card V - 1 := by
  classical
  rw [← (⊤ : SimpleGraph V).card_neighborFinset_eq_degree v]
  have heq : (⊤ : SimpleGraph V).neighborFinset v = Finset.univ.erase v := by
    ext w
    simp [eq_comm]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

private lemma maxDegree_top_eq {V : Type*} [Fintype V] [Nonempty V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] :
    (⊤ : SimpleGraph V).maxDegree = Fintype.card V - 1 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine le_antisymm
    ((⊤ : SimpleGraph V).maxDegree_le_of_forall_degree_le _ fun v ↦ (degree_top_eq v).le) ?_
  calc Fintype.card V - 1
      = (⊤ : SimpleGraph V).degree v₀ := (degree_top_eq v₀).symm
    _ ≤ (⊤ : SimpleGraph V).maxDegree := (⊤ : SimpleGraph V).degree_le_maxDegree v₀

/-- On every nonempty complete graph `(⊤ : SimpleGraph V)`, the main upper bound holds with exact
equality. -/
theorem hatGuessingNumber_top_eq_upperBound {V : Type*} [Fintype V] [Nonempty V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] :
    ((⊤ : SimpleGraph V).hatGuessingNumber : ℝ) =
      1 + ((⊤ : SimpleGraph V).maxDegree : ℝ) / 2 +
        Real.sqrt ((((⊤ : SimpleGraph V).maxDegree : ℝ) + 2) ^ 2 +
          2 * ((Fintype.card V : ℝ) ^ 2 - 3 * (Fintype.card V : ℝ) -
            (Fintype.card V : ℝ) * ((⊤ : SimpleGraph V).maxDegree : ℝ))) / 2 := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  have hn_real : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hΔ : ((⊤ : SimpleGraph V).maxDegree : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [maxDegree_top_eq, Nat.cast_sub hn, Nat.cast_one]
  rw [hatGuessingNumber_top, hΔ]
  set n : ℝ := (Fintype.card V : ℝ)
  have hrad : ((n - 1) + 2) ^ 2 + 2 * (n ^ 2 - 3 * n - n * (n - 1)) = (n - 1) ^ 2 := by ring
  have hnn : 0 ≤ n - 1 := by linarith
  rw [hrad, Real.sqrt_sq hnn]
  ring

/-- Exact equality in the main upper bound on $K_1$ (`(⊤ : SimpleGraph (Fin 1))`). -/
theorem hatGuessingNumber_eq_upperBound_top_fin_one :
    ((⊤ : SimpleGraph (Fin 1)).hatGuessingNumber : ℝ) =
      1 + ((⊤ : SimpleGraph (Fin 1)).maxDegree : ℝ) / 2 +
        Real.sqrt ((((⊤ : SimpleGraph (Fin 1)).maxDegree : ℝ) + 2) ^ 2 +
          2 * ((Fintype.card (Fin 1) : ℝ) ^ 2 - 3 * (Fintype.card (Fin 1) : ℝ) -
            (Fintype.card (Fin 1) : ℝ) * ((⊤ : SimpleGraph (Fin 1)).maxDegree : ℝ))) / 2 :=
  hatGuessingNumber_top_eq_upperBound

/-- Exact equality in the main upper bound on the edgeless graph $E_2$
(`(⊥ : SimpleGraph (Fin 2))`), a non-complete graph where both sides equal `1`. -/
theorem hatGuessingNumber_eq_upperBound_bot_fin_two :
    ((⊥ : SimpleGraph (Fin 2)).hatGuessingNumber : ℝ) =
      1 + ((⊥ : SimpleGraph (Fin 2)).maxDegree : ℝ) / 2 +
        Real.sqrt ((((⊥ : SimpleGraph (Fin 2)).maxDegree : ℝ) + 2) ^ 2 +
          2 * ((Fintype.card (Fin 2) : ℝ) ^ 2 - 3 * (Fintype.card (Fin 2) : ℝ) -
            (Fintype.card (Fin 2) : ℝ) * ((⊥ : SimpleGraph (Fin 2)).maxDegree : ℝ))) / 2 := by
  have hbot_max : (⊥ : SimpleGraph (Fin 2)).maxDegree = 0 :=
    Nat.eq_zero_of_le_zero <|
      (⊥ : SimpleGraph (Fin 2)).maxDegree_le_of_forall_degree_le 0 fun v ↦ by simp
  rw [SimpleGraph.hatGuessingNumber_bot, hbot_max, Fintype.card_fin]
  norm_num

/-- Exact equality in the main upper bound on $K_2$ (`(⊤ : SimpleGraph (Fin 2))`). -/
theorem hatGuessingNumber_eq_upperBound_top_fin_two :
    ((⊤ : SimpleGraph (Fin 2)).hatGuessingNumber : ℝ) =
      1 + ((⊤ : SimpleGraph (Fin 2)).maxDegree : ℝ) / 2 +
        Real.sqrt ((((⊤ : SimpleGraph (Fin 2)).maxDegree : ℝ) + 2) ^ 2 +
          2 * ((Fintype.card (Fin 2) : ℝ) ^ 2 - 3 * (Fintype.card (Fin 2) : ℝ) -
            (Fintype.card (Fin 2) : ℝ) * ((⊤ : SimpleGraph (Fin 2)).maxDegree : ℝ))) / 2 :=
  hatGuessingNumber_top_eq_upperBound

private def pathFinThree : SimpleGraph (Fin 3) where
  Adj u v := u ≠ v ∧ (u = 1 ∨ v = 1)
  symm := ⟨fun _ _ ⟨hne, h1⟩ ↦ ⟨hne.symm, h1.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private instance instDecidableRelPathFinThreeAdj :
    DecidableRel pathFinThree.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ (u = 1 ∨ v = 1)))

/-- Connected non-complete graph on `Fin 3` for which `hatUpperBound` equals the vertex count: on
the $3$-vertex path $P_3 = K_{1, 2}$, one has `G ≠ ⊤`, `G.Connected`, and `Δ = 2 = |V| - 1`, so
`hatUpperBound |V| Δ = 3 = |V|` (showing that strict improvement over `|V|` characterizes
`Δ + 1 < |V|` rather than `G ≠ ⊤`). -/
theorem exists_noncomplete_connected_hatUpperBound_eq_card :
    ∃ (G : SimpleGraph (Fin 3)) (hdec : DecidableRel G.Adj),
      G ≠ ⊤ ∧ G.Connected ∧
        hatUpperBound (Fintype.card (Fin 3)) (@SimpleGraph.maxDegree _ G _ hdec) =
          (Fintype.card (Fin 3) : ℝ) := by
  refine ⟨pathFinThree, instDecidableRelPathFinThreeAdj, ?_, ?_, ?_⟩
  · intro htop
    have hadj : pathFinThree.Adj 0 2 := htop ▸ (by simp : (⊤ : SimpleGraph (Fin 3)).Adj 0 2)
    simp [pathFinThree] at hadj
  · refine pathFinThree.connected_iff_exists_forall_reachable.mpr ⟨1, fun w ↦ ?_⟩
    by_cases hw : (1 : Fin 3) = w
    · subst hw
      exact SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable ⟨hw, Or.inl rfl⟩
  · have hdeg1 : pathFinThree.degree 1 = 2 := by
      rw [← pathFinThree.card_neighborFinset_eq_degree 1]
      have heq : pathFinThree.neighborFinset 1 = Finset.univ.erase 1 := by
        ext w
        rw [pathFinThree.mem_neighborFinset, Finset.mem_erase]
        exact ⟨fun h ↦ ⟨h.1.symm, Finset.mem_univ w⟩, fun h ↦ ⟨h.1.symm, Or.inl rfl⟩⟩
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ, Fintype.card_fin]
    have hmax : pathFinThree.maxDegree = 2 := by
      refine le_antisymm ?_ ?_
      · simpa using maxDegree_le_card_sub_one pathFinThree
      · exact hdeg1.symm.trans_le (pathFinThree.degree_le_maxDegree 1)
    change hatUpperBound (Fintype.card (Fin 3)) pathFinThree.maxDegree =
      (Fintype.card (Fin 3) : ℝ)
    rw [hmax, Fintype.card_fin, hatUpperBound_def]
    have hrad : (((2 : ℕ) : ℝ) + 2) ^ 2 +
        2 * (((3 : ℕ) : ℝ) ^ 2 - 3 * ((3 : ℕ) : ℝ) - ((3 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) =
        (2 : ℝ) ^ 2 := by
      norm_num
    rw [hrad, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num

/-- Concrete genuine-carrier counterexample to the literal `n > 8` threshold written in the final
sentence of the proof of the quadratic corollary: on `G = (⊤ : SimpleGraph (Fin 9))` ($K_9$) with
`ε = 1 / 10`, one has `ε ∈ (0, 1]`, `8 < |V|`, and `Δ = 8 < 8.1 = (1 - ε) |V|`, whereas
`HG(K_9) = 9 > 711 / 80 = (1 - ε / 8) |V|`. -/
theorem not_hatGuessingNumber_le_one_sub_div_eight_completeGraph_nine :
    (1 / 10 : ℝ) ∈ Set.Ioc 0 1 ∧
      8 < Fintype.card (Fin 9) ∧
      ((⊤ : SimpleGraph (Fin 9)).maxDegree : ℝ) <
        (1 - 1 / 10) * (Fintype.card (Fin 9) : ℝ) ∧
      ¬ (((⊤ : SimpleGraph (Fin 9)).hatGuessingNumber : ℝ) ≤
        (1 - (1 / 10 : ℝ) / 8) * (Fintype.card (Fin 9) : ℝ)) := by
  have hmax : (⊤ : SimpleGraph (Fin 9)).maxDegree = 8 := by
    rw [maxDegree_top_eq, Fintype.card_fin]
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor <;> norm_num
  · simp
  · rw [hmax, Fintype.card_fin]
    norm_num
  · rw [hatGuessingNumber_top, Fintype.card_fin]
    norm_num

private def balancedBipartiteFin100 : SimpleGraph (Fin 100) where
  Adj i j := decide (i.1 < 50) ≠ decide (j.1 < 50)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

private instance instDecidableRelBalancedBipartiteFin100Adj :
    DecidableRel balancedBipartiteFin100.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (decide (i.1 < 50) ≠ decide (j.1 < 50)))

private lemma degree_balancedBipartiteFin100 (v : Fin 100) :
    balancedBipartiteFin100.degree v = 50 := by
  rw [← balancedBipartiteFin100.card_neighborFinset_eq_degree v]
  by_cases hv : v.1 < 50
  · have hbij : #(Finset.univ : Finset (Fin 50)) =
        #(balancedBipartiteFin100.neighborFinset v) := by
      refine Finset.card_bij (fun k _ ↦ ⟨k.1 + 50, by omega⟩)
        (fun k _ ↦ ?_) (fun k₁ _ k₂ _ heq ↦ ?_) (fun j hj ↦ ?_)
      · rw [balancedBipartiteFin100.mem_neighborFinset]
        change decide (v.1 < 50) ≠ decide (k.1 + 50 < 50)
        have hk50 : ¬ (k.1 + 50 < 50) := by omega
        simp [hv, hk50]
      · exact Fin.ext (by
          have hval := congrArg Fin.val heq
          dsimp at hval
          omega)
      · have hadj : decide (v.1 < 50) ≠ decide (j.1 < 50) :=
          (balancedBipartiteFin100.mem_neighborFinset v j).mp hj
        have hj50 : ¬ (j.1 < 50) := by
          intro hjlt
          simp [hv, hjlt] at hadj
        exact ⟨⟨j.1 - 50, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    simpa using hbij.symm
  · have hbij : #(Finset.univ : Finset (Fin 50)) =
        #(balancedBipartiteFin100.neighborFinset v) := by
      refine Finset.card_bij (fun k _ ↦ ⟨k.1, by omega⟩)
        (fun k _ ↦ ?_) (fun k₁ _ k₂ _ heq ↦ ?_) (fun j hj ↦ ?_)
      · rw [balancedBipartiteFin100.mem_neighborFinset]
        change decide (v.1 < 50) ≠ decide (k.1 < 50)
        simp [hv, k.isLt]
      · exact Fin.ext (by
          have hval := congrArg Fin.val heq
          simpa using hval)
      · have hadj : decide (v.1 < 50) ≠ decide (j.1 < 50) :=
          (balancedBipartiteFin100.mem_neighborFinset v j).mp hj
        have hjlt : j.1 < 50 := by
          by_contra hjge
          simp [hv, hjge] at hadj
        exact ⟨⟨j.1, hjlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    simpa using hbij.symm

private lemma maxDegree_balancedBipartiteFin100 :
    balancedBipartiteFin100.maxDegree = 50 := by
  refine le_antisymm
    (balancedBipartiteFin100.maxDegree_le_of_forall_degree_le 50 fun v ↦
      (degree_balancedBipartiteFin100 v).le) ?_
  calc 50 = balancedBipartiteFin100.degree 0 := (degree_balancedBipartiteFin100 0).symm
    _ ≤ balancedBipartiteFin100.maxDegree := balancedBipartiteFin100.degree_le_maxDegree 0

/-- Intended-domain witness in the large-degree regime `|V| / e < Δ ≤ (1 - ε) |V|` where the Lovász
Local Lemma bound `e Δ` exceeds `|V|`: the balanced complete bipartite graph $K_{50, 50}$ on
`Fin 100` has `Δ = 50 > 100 / e`, satisfies `Δ ≤ (1 - 1 / 2) * 100` and `8 / (1 / 2) ≤ 100`, and
satisfies `HG(G) ≤ 88 < 100`. -/
theorem exists_noncomplete_large_maxDegree_witness :
    ∃ (G : SimpleGraph (Fin 100)) (hdec : DecidableRel G.Adj),
      (Fintype.card (Fin 100) : ℝ) / Real.exp 1 < (@SimpleGraph.maxDegree _ G _ hdec : ℝ) ∧
        (@SimpleGraph.maxDegree _ G _ hdec : ℝ) ≤ (1 - 1 / 2) * (Fintype.card (Fin 100) : ℝ) ∧
        8 / (1 / 2 : ℝ) ≤ (Fintype.card (Fin 100) : ℝ) ∧
        (G.hatGuessingNumber : ℝ) ≤ 88 := by
  refine ⟨balancedBipartiteFin100, instDecidableRelBalancedBipartiteFin100Adj, ?_, ?_, ?_, ?_⟩
  · rw [maxDegree_balancedBipartiteFin100, Fintype.card_fin]
    push_cast
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have h2lt : (2 : ℝ) < Real.exp 1 := by
      have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      linarith
    rw [div_lt_iff₀ hexp_pos]
    linarith
  · rw [maxDegree_balancedBipartiteFin100, Fintype.card_fin]
    norm_num
  · rw [Fintype.card_fin]
    norm_num
  · have hquad := hatGuessingNumber_le_one_add_three_quarters_add_sq balancedBipartiteFin100
    rw [maxDegree_balancedBipartiteFin100, Fintype.card_fin] at hquad
    linarith [show (1 : ℝ) + 3 * (100 : ℝ) / 4 + (50 : ℝ) ^ 2 / (4 * (100 : ℝ)) ≤ 88 by norm_num]

end SharpnessAndWitnesses

end Papers.arxiv_2607_07994
