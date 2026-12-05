module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Nyadjo Fonga, "The Multiplicative
   Persistence Conjecture: Resolving the \(2\)-Adic Obstruction for Nonzero Even Targets",
   arXiv:2608.27802, https://arxiv.org/abs/2608.27802. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_27802/README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2608_27802.ExactSearch

import Mathlib.Data.Nat.Factorization.Basic

/-!
# Backward Predecessor Graphs and Finite Reduction for Nonzero Even Targets

This module formalizes Section 5 (`sec:even-program`, including Figure 1 `fig:B4-graph`) and the
supporting Section 2 prime-factor decomposition from Patrick Nyadjo Fonga, *The Multiplicative
Persistence Conjecture: Resolving the $2$-Adic Obstruction for Nonzero Even Targets*
(`arXiv:2608.27802`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_27802.BackwardVertex`, `Papers.arxiv_2608_27802.BackwardEdge`,
  `Papers.arxiv_2608_27802.backwardEdge_iff_digitProduct`: full backward graph $A_\delta =
  (V_\delta, E_\delta)$.
- `Papers.arxiv_2608_27802.multPersistence_le_ncard_of_finite`: uniform persistence bound when
  $V_\delta$ is finite.
- `Papers.arxiv_2608_27802.IsBackwardClosed`,
  `Papers.arxiv_2608_27802.backwardVertex_eq_of_isBackwardClosed`: backward-closure
  completeness criterion `eq:backward-closure`.
- `Papers.arxiv_2608_27802.candidateU4`, `Papers.arxiv_2608_27802.candidateF4`,
  `Papers.arxiv_2608_27802.candidateU4_subset_backwardVertex`,
  `Papers.arxiv_2608_27802.candidateF4_subset_backwardEdge`,
  `Papers.arxiv_2608_27802.backwardVertex_four_eq_candidateU4_of_isBackwardClosed`:
  candidate backward graph $B_4 = (U_4, F_4)$ from Figure 1 (`fig:B4-graph`).
- `Papers.arxiv_2608_27802.extendFin8`, `Papers.arxiv_2608_27802.digitFactorizations`,
  `Papers.arxiv_2608_27802.digitFactorizations_finite`,
  `Papers.arxiv_2608_27802.exists_mem_digitFactorizations_of_digitProduct`: digit-factorization
  set $\mathcal{F}(s)$ and its finiteness.
- `Papers.arxiv_2608_27802.multTerminal_eq_zero_or_five_of_five_dvd`,
  `Papers.arxiv_2608_27802.exists_two_three_five_seven_pow_of_digitProduct_pos`,
  `Papers.arxiv_2608_27802.exists_two_three_seven_pow_of_even_terminal`,
  `Papers.arxiv_2608_27802.exists_digitProduct_eq_two_three_seven_pow`: prime-factor $5$
  exclusion for nonzero even terminal digits $\delta \in \{2, 4, 6, 8\}$.
- `Papers.arxiv_2608_27802.IsEvenPredecessorSolution`,
  `Papers.arxiv_2608_27802.even_predecessor_iff_solution`,
  `Papers.arxiv_2608_27802.isBackwardClosed_iff_even_solutions`,
  `Papers.arxiv_2608_27802.finite_even_equation_families`: exponential Diophantine equation
  `eq:general-even-equation` under `eq:even-position-conditions` with $0 \le t \le t_{\max}$ and
  finiteness of the reduced parameter space.

## Source correspondence

- `main.tex` (`arXiv:2608.27802`):
  - Section 2 (`sec:digit-families`, lines 251--260):
    `exists_two_three_five_seven_pow_of_digitProduct_pos`.
  - Section 5 (`sec:even-program`, lines 1066--1313, Figure 1 `fig:B4-graph`):
    - Full backward graph $A_\delta = (V_\delta, E_\delta)$: `BackwardVertex`, `BackwardEdge`,
      `backwardEdge_iff_digitProduct`, `multTerminal_eq_of_backwardVertex`,
      `pos_of_backwardVertex`, `multPersistence_le_ncard_of_finite`.
    - Backward closure `eq:backward-closure`: `IsBackwardClosed`,
      `backwardVertex_eq_of_isBackwardClosed`, `backwardEdge_eq_of_isBackwardClosed`.
    - Candidate graph $B_4 = (U_4, F_4)$ (`fig:B4-graph`): `candidateU4`, `candidateF4`,
      `candidateU4_card`, `candidateF4_card`, `digitProduct_candidateU4_edges`,
      `candidateU4_subset_backwardVertex`, `candidateF4_subset_backwardEdge`,
      `mem_candidateF4_iff`, `backwardVertex_four_eq_candidateU4_of_isBackwardClosed`.
    - Digit factorizations $\mathcal{F}(s)$ and prime-factor exclusion: `extendFin8`,
      `digitFactorizations`, `digitFactorizations_finite`,
      `exists_mem_digitFactorizations_of_digitProduct`,
      `multTerminal_eq_zero_or_five_of_five_dvd`,
      `exists_two_three_seven_pow_of_even_terminal`,
      `exists_digitProduct_eq_two_three_seven_pow`.
    - Equation `eq:general-even-equation` and finite reduction: `IsEvenPredecessorSolution`,
      `even_predecessor_iff_solution`, `isBackwardClosed_iff_even_solutions`,
      `finite_even_equation_families`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_27802

open PaperLib

/-! ### 1. Full Backward Graph $A_\delta = (V_\delta, E_\delta)$ and Persistence Bound -/

/-- Vertex set `V_δ` of the full backward graph `A_δ`: the smallest set containing `δ` and
closed under adding `y = digitProduct 10 x` whenever `s ∈ V_δ`, `0 < x`, and
`(digitProduct 10)^[2] x = s`. -/
inductive BackwardVertex (δ : ℕ) : ℕ → Prop
  | root : BackwardVertex δ δ
  | step {s x : ℕ} (hs : BackwardVertex δ s) (hx : 0 < x)
      (h2 : (Nat.digitProduct 10)^[2] x = s) : BackwardVertex δ (Nat.digitProduct 10 x)

/-- Edge set `E_δ` of the full backward graph `A_δ`: `s → y` belongs to `E_δ` if `s ∈ V_δ`
and `y = digitProduct 10 x` for some `x > 0` with `(digitProduct 10)^[2] x = s`. -/
def BackwardEdge (δ s y : ℕ) : Prop :=
  BackwardVertex δ s ∧ ∃ x : ℕ, 0 < x ∧ Nat.digitProduct 10 x = y ∧ Nat.digitProduct 10 y = s

/-- Definitional equality for `BackwardEdge`. -/
theorem backwardEdge_def (δ s y : ℕ) :
    BackwardEdge δ s y ↔
      BackwardVertex δ s ∧
        ∃ x : ℕ, 0 < x ∧ Nat.digitProduct 10 x = y ∧ Nat.digitProduct 10 y = s := by
  rfl

/-- Every edge target `y` of `BackwardEdge δ s y` belongs to the vertex set `BackwardVertex δ`. -/
theorem backwardEdge_mem_right {δ s y : ℕ} (h : BackwardEdge δ s y) : BackwardVertex δ y := by
  rcases h with ⟨hs, x, hx, rfl, hy⟩
  exact BackwardVertex.step hs hx (by simpa [Function.iterate_succ_apply'] using hy)

/-- Every vertex in `BackwardVertex δ` has the same base-`10` terminal digit as `δ`. -/
theorem multTerminal_eq_of_backwardVertex {δ y : ℕ} (hy : BackwardVertex δ y) :
    Nat.multTerminal 10 y = Nat.multTerminal 10 δ := by
  induction hy with
  | root => rfl
  | @step s x _ _ h2 ih =>
    have hstep : Nat.multTerminal 10 (Nat.digitProduct 10 x) = Nat.multTerminal 10 x :=
      Nat.multTerminal_digitProduct (by omega) x
    rw [hstep, ← Nat.multTerminal_iterate_digitProduct (by omega) 2 x, h2, ih]

/-- If `0 < δ`, then every vertex in `BackwardVertex δ` is positive. -/
theorem pos_of_backwardVertex {δ y : ℕ} (hδ : 0 < δ) (hy : BackwardVertex δ y) : 0 < y := by
  induction hy with
  | root => exact hδ
  | @step s x _ _ h2 ih =>
    have hs_pos : 0 < s := ih
    rw [← h2, Function.iterate_succ_apply', Function.iterate_one] at hs_pos
    rcases Nat.eq_zero_or_pos (Nat.digitProduct 10 x) with h0 | hpos
    · rw [h0, Nat.digitProduct_zero] at hs_pos
      exact absurd hs_pos (Nat.lt_irrefl 0)
    · exact hpos

/-- For `0 < δ < 10`, an edge `BackwardEdge δ s y` holds if and only if both `s` and `y` belong
to `BackwardVertex δ` and `Nat.digitProduct 10 y = s`. -/
theorem backwardEdge_iff_digitProduct {δ s y : ℕ} (hδ_pos : 0 < δ) (hδ_lt : δ < 10) :
    BackwardEdge δ s y ↔
      BackwardVertex δ s ∧ BackwardVertex δ y ∧ Nat.digitProduct 10 y = s := by
  constructor
  · intro h
    refine ⟨h.1, backwardEdge_mem_right h, ?_⟩
    rcases h with ⟨_, _, _, rfl, hy⟩
    exact hy
  · rintro ⟨hs, hy, hsy⟩
    refine ⟨hs, ?_⟩
    cases hy with
    | root =>
      refine ⟨δ, hδ_pos, Nat.digitProduct_of_lt (by omega) hδ_pos hδ_lt, ?_⟩
      simpa [Nat.digitProduct_of_lt (by omega) hδ_pos hδ_lt] using hsy
    | @step s' x _ hx _ =>
      exact ⟨x, hx, rfl, hsy⟩

/-- Along the orbit of any `x : ℕ` with terminal digit `δ > 0`, every iterate
`(Nat.digitProduct 10)^[k] x` with `1 ≤ k ≤ Nat.multPersistence 10 x` lies in
`BackwardVertex δ`. -/
theorem iterate_digitProduct_mem_backwardVertex {δ x k : ℕ} (hδ_pos : 0 < δ)
    (hterm : Nat.multTerminal 10 x = δ)
    (hk1 : 1 ≤ k) (hk2 : k ≤ Nat.multPersistence 10 x) :
    BackwardVertex δ ((Nat.digitProduct 10)^[k] x) := by
  set p := Nat.multPersistence 10 x
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk2
  induction m generalizing k with
  | zero =>
    have hkp : k = p := by omega
    subst hkp
    have hterm_eq : (Nat.digitProduct 10)^[p] x = δ := by
      simpa [p, Nat.multTerminal_def] using hterm
    rw [hterm_eq]
    exact BackwardVertex.root
  | succ m ih =>
    have hs_mem : BackwardVertex δ ((Nat.digitProduct 10)^[k + 1] x) :=
      ih (by omega) (by omega) (by omega)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    have hj_pos : 0 < (Nat.digitProduct 10)^[j] x := by
      by_contra h0
      have hzero : (Nat.digitProduct 10)^[j] x = 0 := by omega
      have hterm0 : Nat.multTerminal 10 x = 0 := by
        rw [← Nat.multTerminal_iterate_digitProduct (by omega) j x, hzero, Nat.multTerminal_zero]
      omega
    have h2 : (Nat.digitProduct 10)^[2] ((Nat.digitProduct 10)^[j] x) =
        (Nat.digitProduct 10)^[j + 1 + 1] x := by
      rw [show j + 1 + 1 = 2 + j by omega, Function.iterate_add_apply]
    have h1 : Nat.digitProduct 10 ((Nat.digitProduct 10)^[j] x) =
        (Nat.digitProduct 10)^[j + 1] x := by
      rw [← Function.iterate_succ_apply' (Nat.digitProduct 10) j x]
    rw [← h1]
    exact BackwardVertex.step hs_mem hj_pos (by simpa [add_assoc] using h2)

/-- Uniform persistence bound from finiteness of `A_δ`: if `0 < δ` and `V_δ` is finite,
then every `x : ℕ` with terminal digit `δ` satisfies `Nat.multPersistence 10 x ≤ Set.ncard V_δ`.
-/
theorem multPersistence_le_ncard_of_finite {δ x : ℕ} (hδ_pos : 0 < δ)
    (hfin : {y | BackwardVertex δ y}.Finite)
    (hterm : Nat.multTerminal 10 x = δ) :
    Nat.multPersistence 10 x ≤ Set.ncard {y | BackwardVertex δ y} := by
  classical
  let f : ℕ → ℕ := fun k ↦ (Nat.digitProduct 10)^[k] x
  let I : Finset ℕ := Finset.Icc 1 (Nat.multPersistence 10 x)
  have hinj : Set.InjOn f I := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij (Nat.strictAntiOn_iterate_digitProduct 10 x i j hlt hj.2).ne'
    · rfl
    · exact absurd hij.symm (Nat.strictAntiOn_iterate_digitProduct 10 x j i hgt hi.2).ne'
  have himg : ∀ k ∈ I, f k ∈ hfin.toFinset := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    exact hfin.mem_toFinset.mpr
      (iterate_digitProduct_mem_backwardVertex hδ_pos hterm hk.1 hk.2)
  have hcard : I.card ≤ hfin.toFinset.card :=
    Finset.card_le_card_of_injOn f himg hinj
  simpa [I, Nat.card_Icc, Set.ncard_eq_toFinset_card {y | BackwardVertex δ y} hfin] using hcard

/-! ### 2. Backward-Closure Criterion (`eq:backward-closure`) -/

/-- Backward-closure condition `eq:backward-closure` on a candidate vertex set `U`:
whenever `s ∈ U`, `0 < x`, and `(digitProduct 10)^[2] x = s`, we have `digitProduct 10 x ∈ U`.
-/
def IsBackwardClosed (U : Set ℕ) : Prop :=
  ∀ s ∈ U, ∀ x : ℕ, 0 < x → (Nat.digitProduct 10)^[2] x = s → Nat.digitProduct 10 x ∈ U

/-- Definitional equality for `IsBackwardClosed`. -/
theorem isBackwardClosed_def (U : Set ℕ) :
    IsBackwardClosed U ↔
      ∀ s ∈ U, ∀ x : ℕ, 0 < x → (Nat.digitProduct 10)^[2] x = s → Nat.digitProduct 10 x ∈ U := by
  rfl

/-- Completeness criterion for candidate vertex sets: if `δ ∈ U`, `U ⊆ V_δ`, and `U` is
backward-closed, then `V_δ = U`. -/
theorem backwardVertex_eq_of_isBackwardClosed {δ : ℕ} {U : Set ℕ}
    (hδ : δ ∈ U) (hsub : U ⊆ {y | BackwardVertex δ y}) (hclosed : IsBackwardClosed U) :
    {y | BackwardVertex δ y} = U := by
  apply Set.Subset.antisymm _ hsub
  intro y hy
  induction hy with
  | root => exact hδ
  | step _ hx h2 ih => exact hclosed _ ih _ hx h2

/-- Edge-completeness criterion: if `0 < δ < 10`, `δ ∈ U`, `U ⊆ V_δ`, and `U` is backward-closed,
then `BackwardEdge δ s y` holds if and only if `s ∈ U`, `y ∈ U`, and `Nat.digitProduct 10 y = s`.
-/
theorem backwardEdge_eq_of_isBackwardClosed {δ : ℕ} {U : Set ℕ}
    (hδ_pos : 0 < δ) (hδ_lt : δ < 10)
    (hδ : δ ∈ U) (hsub : U ⊆ {y | BackwardVertex δ y}) (hclosed : IsBackwardClosed U) :
    ∀ s y, BackwardEdge δ s y ↔ s ∈ U ∧ y ∈ U ∧ Nat.digitProduct 10 y = s := by
  intro s y
  have hV : {y | BackwardVertex δ y} = U :=
    backwardVertex_eq_of_isBackwardClosed hδ hsub hclosed
  have hmem : ∀ z, BackwardVertex δ z ↔ z ∈ U := fun z ↦ by
    change z ∈ {w | BackwardVertex δ w} ↔ z ∈ U
    rw [hV]
  rw [backwardEdge_iff_digitProduct hδ_pos hδ_lt, hmem s, hmem y]

/-! ### 3. Candidate Graph $B_4 = (U_4, F_4)$ from Figure 1 (`fig:B4-graph`) -/

/-- Candidate vertex set `U_4 = {4, 14, 27, 72, 98, 189, 294, 1161216, 2^23 * 3^7 * 7}` for the
terminal digit `4` (Figure 1 `fig:B4-graph`). -/
def candidateU4 : Finset ℕ :=
  {4, 14, 27, 72, 98, 189, 294, 1161216, 2 ^ 23 * 3 ^ 7 * 7}

/-- Definitional equality for `candidateU4`. -/
theorem candidateU4_def :
    candidateU4 = {4, 14, 27, 72, 98, 189, 294, 1161216, 2 ^ 23 * 3 ^ 7 * 7} := by
  rfl

/-- Candidate directed edge set `F_4` for the terminal digit `4` (Figure 1 `fig:B4-graph`). -/
def candidateF4 : Finset (ℕ × ℕ) :=
  {(4, 4), (4, 14), (14, 27), (14, 72), (72, 98), (72, 189), (72, 294), (72, 1161216),
    (1161216, 2 ^ 23 * 3 ^ 7 * 7)}

/-- Definitional equality for `candidateF4`. -/
theorem candidateF4_def :
    candidateF4 =
      {(4, 4), (4, 14), (14, 27), (14, 72), (72, 98), (72, 189), (72, 294), (72, 1161216),
        (1161216, 2 ^ 23 * 3 ^ 7 * 7)} := by
  rfl

/-- `U_4` has cardinality `9`. -/
theorem candidateU4_card : candidateU4.card = 9 := by
  rw [candidateU4_def]
  decide

/-- `F_4` has cardinality `9`. -/
theorem candidateF4_card : candidateF4.card = 9 := by
  rw [candidateF4_def]
  decide

/-- Every edge `(s, y) ∈ F_4` satisfies `Nat.digitProduct 10 y = s`. -/
theorem digitProduct_candidateU4_edges :
    Nat.digitProduct 10 4 = 4 ∧
      Nat.digitProduct 10 14 = 4 ∧
      Nat.digitProduct 10 27 = 14 ∧
      Nat.digitProduct 10 72 = 14 ∧
      Nat.digitProduct 10 98 = 72 ∧
      Nat.digitProduct 10 189 = 72 ∧
      Nat.digitProduct 10 294 = 72 ∧
      Nat.digitProduct 10 1161216 = 72 ∧
      Nat.digitProduct 10 (2 ^ 23 * 3 ^ 7 * 7) = 1161216 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Explicit base-`10` predecessor of any `2^a * 3^b * 7^c` obtained from `a` digits `2`, `b` digits
`3`, and `c` digits `7` (or `1` when all exponents vanish). -/
theorem exists_digitProduct_eq_two_three_seven_pow (t u w : ℕ) :
    ∃ x : ℕ, 0 < x ∧ Nat.digitProduct 10 x = 2 ^ t * 3 ^ u * 7 ^ w := by
  let L0 : List ℕ := List.replicate t 2 ++ List.replicate u 3 ++ List.replicate w 7
  let L : List ℕ := if L0 = [] then [1] else L0
  have hL_ne : L ≠ [] := by
    dsimp only [L]
    split_ifs with h
    · simp
    · exact h
  have hdig : ∀ d ∈ L, 1 ≤ d ∧ d < 10 := by
    intro d hd
    dsimp only [L] at hd
    split_ifs at hd with h
    · simp only [List.mem_singleton] at hd
      omega
    · simp only [L0, List.mem_append, List.mem_replicate] at hd
      rcases hd with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega
  have hlast : L.getLast hL_ne ≠ 0 := by
    have := (hdig _ (List.getLast_mem hL_ne)).1
    omega
  have hprod : L.prod = 2 ^ t * 3 ^ u * 7 ^ w := by
    dsimp only [L]
    split_ifs with h
    · have ht0 : t = 0 := by
        by_contra ht
        have hmem : 2 ∈ L0 := by simp [L0, ht]
        rw [h] at hmem
        simp at hmem
      have hu0 : u = 0 := by
        by_contra hu
        have hmem : 3 ∈ L0 := by simp [L0, hu]
        rw [h] at hmem
        simp at hmem
      have hw0 : w = 0 := by
        by_contra hw
        have hmem : 7 ∈ L0 := by simp [L0, hw]
        rw [h] at hmem
        simp at hmem
      subst ht0; subst hu0; subst hw0
      simp
    · simp [L0, List.prod_append, List.prod_replicate, mul_assoc]
  refine ⟨Nat.ofDigits 10 L, ?_, ?_⟩
  · have hdigits : Nat.digits 10 (Nat.ofDigits 10 L) = L :=
      Nat.digits_ofDigits 10 (by omega) L (fun d hd ↦ (hdig d hd).2) (fun _ ↦ hlast)
    rw [Nat.pos_iff_ne_zero, ← Nat.digits_ne_nil_iff_ne_zero (b := 10), hdigits]
    exact hL_ne
  · rw [Nat.digitProduct_ofDigits (by omega) hL_ne (fun d hd ↦ (hdig d hd).2) hlast, hprod]

private lemma backwardVertex_of_smooth_step {δ s y t u w : ℕ}
    (hs : BackwardVertex δ s) (hy_eq : y = 2 ^ t * 3 ^ u * 7 ^ w)
    (hsy : Nat.digitProduct 10 y = s) : BackwardVertex δ y := by
  obtain ⟨x, hx, hx_eq⟩ := exists_digitProduct_eq_two_three_seven_pow t u w
  have hxy : Nat.digitProduct 10 x = y := hx_eq.trans hy_eq.symm
  have h2 : (Nat.digitProduct 10)^[2] x = s := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hxy, hsy]
  rw [← hxy]
  exact BackwardVertex.step hs hx h2

/-- Every vertex of `U_4` is a `7`-smooth integer occurring in `BackwardVertex 4`. -/
theorem candidateU4_subset_backwardVertex :
    (candidateU4 : Set ℕ) ⊆ {y | BackwardVertex 4 y} := by
  have hed := digitProduct_candidateU4_edges
  have h4 : BackwardVertex 4 4 := BackwardVertex.root
  have h14 : BackwardVertex 4 14 :=
    backwardVertex_of_smooth_step h4 (t := 1) (u := 0) (w := 1) (by norm_num) hed.2.1
  have h27 : BackwardVertex 4 27 :=
    backwardVertex_of_smooth_step h14 (t := 0) (u := 3) (w := 0) (by norm_num) hed.2.2.1
  have h72 : BackwardVertex 4 72 :=
    backwardVertex_of_smooth_step h14 (t := 3) (u := 2) (w := 0) (by norm_num) hed.2.2.2.1
  have h98 : BackwardVertex 4 98 :=
    backwardVertex_of_smooth_step h72 (t := 1) (u := 0) (w := 2) (by norm_num) hed.2.2.2.2.1
  have h189 : BackwardVertex 4 189 :=
    backwardVertex_of_smooth_step h72 (t := 0) (u := 3) (w := 1) (by norm_num) hed.2.2.2.2.2.1
  have h294 : BackwardVertex 4 294 :=
    backwardVertex_of_smooth_step h72 (t := 1) (u := 1) (w := 2) (by norm_num) hed.2.2.2.2.2.2.1
  have h116 : BackwardVertex 4 1161216 :=
    backwardVertex_of_smooth_step h72 (t := 11) (u := 4) (w := 1) (by norm_num)
      hed.2.2.2.2.2.2.2.1
  have hlast : BackwardVertex 4 (2 ^ 23 * 3 ^ 7 * 7) :=
    backwardVertex_of_smooth_step h116 (t := 23) (u := 7) (w := 1) (by ring)
      hed.2.2.2.2.2.2.2.2
  intro y hy
  rw [Finset.mem_coe, candidateU4_def] at hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- On `U_4`, membership in `F_4` agrees exactly with `Nat.digitProduct 10 y = s`. -/
theorem mem_candidateF4_iff :
    ∀ s ∈ candidateU4, ∀ y ∈ candidateU4, (s, y) ∈ candidateF4 ↔ Nat.digitProduct 10 y = s := by
  intro s hs y hy
  rw [candidateU4_def] at hs hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs hy
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

private lemma candidateF4_endpoints_mem {e : ℕ × ℕ} (he : e ∈ candidateF4) :
    e.1 ∈ candidateU4 ∧ e.2 ∈ candidateU4 := by
  rw [candidateF4_def] at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [candidateU4_def]

/-- Every directed edge `(s, y) ∈ F_4` belongs to `BackwardEdge 4 s y`. -/
theorem candidateF4_subset_backwardEdge : ∀ e ∈ candidateF4, BackwardEdge 4 e.1 e.2 := by
  intro e he
  obtain ⟨hs, hy⟩ := candidateF4_endpoints_mem he
  rw [backwardEdge_iff_digitProduct (by omega) (by omega)]
  exact ⟨candidateU4_subset_backwardVertex hs, candidateU4_subset_backwardVertex hy,
    (mem_candidateF4_iff e.1 hs e.2 hy).mp he⟩

/-- Conditional completeness of `B_4`: if `U_4` satisfies `IsBackwardClosed`, then `V_4 = U_4`,
`E_4 = F_4`, and every positive integer with terminal digit `4` has persistence at most `9`. -/
theorem backwardVertex_four_eq_candidateU4_of_isBackwardClosed
    (hclosed : IsBackwardClosed (candidateU4 : Set ℕ)) :
    {y | BackwardVertex 4 y} = (candidateU4 : Set ℕ) ∧
      (∀ s y, BackwardEdge 4 s y ↔ (s, y) ∈ candidateF4) ∧
      (∀ x, 0 < x → Nat.multTerminal 10 x = 4 → Nat.multPersistence 10 x ≤ 9) := by
  have h4 : (4 : ℕ) ∈ (candidateU4 : Set ℕ) := by simp [candidateU4_def]
  have hV : {y | BackwardVertex 4 y} = (candidateU4 : Set ℕ) :=
    backwardVertex_eq_of_isBackwardClosed h4 candidateU4_subset_backwardVertex hclosed
  refine ⟨hV, ?_, ?_⟩
  · intro s y
    rw [backwardEdge_eq_of_isBackwardClosed (by omega) (by omega) h4
      candidateU4_subset_backwardVertex hclosed]
    constructor
    · rintro ⟨hs, hy, hsy⟩
      exact (mem_candidateF4_iff s hs y hy).mpr hsy
    · intro he
      obtain ⟨hs, hy⟩ := candidateF4_endpoints_mem he
      exact ⟨hs, hy, (mem_candidateF4_iff s hs y hy).mp he⟩
  · intro x _ hterm
    have hfin : {y | BackwardVertex 4 y}.Finite := by
      rw [hV]
      exact candidateU4.finite_toSet
    have hle := multPersistence_le_ncard_of_finite (by omega) hfin hterm
    have hcard : Set.ncard {y | BackwardVertex 4 y} = 9 := by
      rw [hV, Set.ncard_coe_finset, candidateU4_card]
    omega

/-! ### 4. Digit Factorizations $\mathcal{F}(s)$ and Finiteness -/

/-- Extends an `8`-tuple `n : Fin 8 → ℕ` of digit multiplicities for `{2, ..., 9}` to `ℕ → ℕ`,
mapping `d ∈ {2, ..., 9}` to `n ⟨d - 2, _⟩` and all other `d` to `0`. -/
def extendFin8 (n : Fin 8 → ℕ) (d : ℕ) : ℕ :=
  if h : 2 ≤ d ∧ d < 10 then n ⟨d - 2, by omega⟩ else 0

/-- Definitional equality for `extendFin8`. -/
theorem extendFin8_def (n : Fin 8 → ℕ) (d : ℕ) :
    extendFin8 n d = if h : 2 ≤ d ∧ d < 10 then n ⟨d - 2, by omega⟩ else 0 := by
  rfl

/-- Evaluation of `extendFin8` on `2 ≤ d < 10`. -/
@[simp]
theorem extendFin8_of_mem (n : Fin 8 → ℕ) {d : ℕ} (h1 : 2 ≤ d) (h2 : d < 10) :
    extendFin8 n d = n ⟨d - 2, by omega⟩ := by
  rw [extendFin8_def]
  have hmem : 2 ≤ d ∧ d < 10 := ⟨h1, h2⟩
  simp [hmem]

/-- Evaluation of `extendFin8` at `i.1 + 2` for `i : Fin 8`. -/
@[simp]
theorem extendFin8_add_two (n : Fin 8 → ℕ) (i : Fin 8) :
    extendFin8 n (i.1 + 2) = n i := by
  rw [extendFin8_of_mem n (by omega) (by omega)]
  congr 1

/-- Evaluation of `extendFin8` outside `{2, ..., 9}`. -/
@[simp]
theorem extendFin8_of_not_mem (n : Fin 8 → ℕ) {d : ℕ} (h : ¬ (2 ≤ d ∧ d < 10)) :
    extendFin8 n d = 0 := by
  rw [extendFin8_def]
  simp [h]

private lemma prod_Ico_extendFin8 (n : Fin 8 → ℕ) :
    ∏ d ∈ Finset.Ico 2 10, d ^ extendFin8 n d = ∏ i : Fin 8, (i.1 + 2) ^ n i := by
  have hbij : Finset.Ico 2 10 = Finset.univ.image (fun i : Fin 8 ↦ i.1 + 2) := by
    decide
  rw [hbij, Finset.prod_image (fun i _ j _ h ↦ Fin.ext (by omega))]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [extendFin8_add_two]

/-- The set `ℱ(s)` of digit factorizations `n : Fin 8 → ℕ` satisfying
`∏ i : Fin 8, (i.1 + 2) ^ n i = s`. -/
def digitFactorizations (s : ℕ) : Set (Fin 8 → ℕ) :=
  {n | ∏ i : Fin 8, (i.1 + 2) ^ n i = s}

/-- Definitional equality for `digitFactorizations`. -/
theorem digitFactorizations_def (s : ℕ) :
    digitFactorizations s = {n | ∏ i : Fin 8, (i.1 + 2) ^ n i = s} := by
  rfl

/-- Membership characterization for `digitFactorizations`. -/
@[simp]
theorem mem_digitFactorizations_iff {s : ℕ} {n : Fin 8 → ℕ} :
    n ∈ digitFactorizations s ↔ ∏ i : Fin 8, (i.1 + 2) ^ n i = s := by
  rfl

/-- For every `s > 0`, the digit-factorization set `ℱ(s)` is finite. -/
theorem digitFactorizations_finite {s : ℕ} (hs : 0 < s) : (digitFactorizations s).Finite := by
  have hsub : digitFactorizations s ⊆ Set.univ.pi (fun _ : Fin 8 ↦ (Finset.Iic s : Set ℕ)) := by
    intro n hn i _
    rw [mem_digitFactorizations_iff] at hn
    have hdvd : (i.1 + 2) ^ n i ∣ s := by
      rw [← hn]
      exact Finset.dvd_prod_of_mem (fun j ↦ (j.1 + 2) ^ n j) (Finset.mem_univ i)
    have hpow_le : (i.1 + 2) ^ n i ≤ s := Nat.le_of_dvd hs hdvd
    have h2_le : 2 ^ n i ≤ (i.1 + 2) ^ n i := Nat.pow_le_pow_left (by omega) _
    have hlt_pow : n i < 2 ^ n i := Nat.lt_two_pow_self
    have hle_s : n i ≤ s := (lt_of_lt_of_le hlt_pow (le_trans h2_le hpow_le)).le
    exact Finset.mem_coe.mpr (Finset.mem_Iic.mpr hle_s)
  exact (Set.Finite.pi fun _ ↦ (Finset.Iic s).finite_toSet).subset hsub

/-- If `0 < s` and `Nat.digitProduct 10 y = s`, then `y` belongs to `FixedDigitFamily 10
(extendFin8 n)` for some digit factorization `n ∈ digitFactorizations s`. -/
theorem exists_mem_digitFactorizations_of_digitProduct {s y : ℕ} (hs : 0 < s)
    (hsy : Nat.digitProduct 10 y = s) :
    ∃ n ∈ digitFactorizations s, y ∈ FixedDigitFamily 10 (extendFin8 n) := by
  have hy_pos : 0 < y := ((Nat.digitProduct_pos_iff (by omega)).mp (hsy ▸ hs)).1
  have hy_0 : 0 ∉ Nat.digits 10 y := ((Nat.digitProduct_pos_iff (by omega)).mp (hsy ▸ hs)).2
  let n : Fin 8 → ℕ := fun i ↦ (Nat.digits 10 y).count (i.1 + 2)
  have hy_mem : y ∈ FixedDigitFamily 10 (extendFin8 n) := by
    rw [mem_fixedDigitFamily_iff]
    refine ⟨hy_pos, hy_0, fun d h1 h2 ↦ ?_⟩
    rw [extendFin8_of_mem n h1 h2]
    dsimp only [n]
    congr 1
    omega
  have hprod : ∏ i : Fin 8, (i.1 + 2) ^ n i = s := by
    have hdp := digitProduct_eq_prod_pow_of_mem_fixedDigitFamily (by omega) hy_mem
    rw [hsy, prod_Ico_extendFin8] at hdp
    exact hdp.symm
  exact ⟨n, hprod, hy_mem⟩

/-! ### 5. Prime-Factor $5$ Exclusion for Nonzero Even Terminal Digits -/

/-- Any integer divisible by `5` has decimal terminal digit `0` or `5`. -/
theorem multTerminal_eq_zero_or_five_of_five_dvd {y : ℕ} (h5 : 5 ∣ y) :
    Nat.multTerminal 10 y = 0 ∨ Nat.multTerminal 10 y = 5 := by
  induction y using Nat.strong_induction_on with
  | ind y ih =>
    by_cases hy10 : y < 10
    · rw [Nat.multTerminal_of_lt hy10]
      omega
    · have hy_ge : 10 ≤ y := Nat.le_of_not_lt hy10
      have hdiv_eq : y = y % 10 + 10 * (y / 10) := by
        rw [Nat.add_comm, Nat.div_add_mod]
      have h5_mod : 5 ∣ y % 10 := by
        have h10 : 5 ∣ 10 * (y / 10) := dvd_mul_of_dvd_left (by decide : 5 ∣ 10) _
        exact (Nat.dvd_add_left h10).mp (hdiv_eq ▸ h5)
      have hq_pos : 0 < y / 10 := Nat.div_pos hy_ge (by omega)
      have hdp_eq : Nat.digitProduct 10 y = (y % 10) * Nat.digitProduct 10 (y / 10) := by
        conv_lhs => rw [hdiv_eq]
        exact Nat.digitProduct_add (by omega) (Nat.mod_lt y (by omega)) hq_pos
      have h5_dp : 5 ∣ Nat.digitProduct 10 y := by
        rw [hdp_eq]
        exact dvd_mul_of_dvd_left h5_mod _
      rw [← Nat.multTerminal_digitProduct (by omega)]
      exact ih (Nat.digitProduct 10 y) (Nat.digitProduct_lt_self (by omega) hy_ge) h5_dp

/-- Section 2 prime-factor decomposition: any positive decimal digit product `y = digitProduct 10 x`
with `y > 0` factors as `2 ^ t * 3 ^ u * 5 ^ v * 7 ^ w` with `t = padicValNat 2 y`. -/
theorem exists_two_three_five_seven_pow_of_digitProduct_pos {x : ℕ}
    (hy : 0 < Nat.digitProduct 10 x) :
    ∃ t u v w : ℕ,
      Nat.digitProduct 10 x = 2 ^ t * 3 ^ u * 5 ^ v * 7 ^ w ∧
        t = padicValNat 2 (Nat.digitProduct 10 x) := by
  let y := Nat.digitProduct 10 x
  let t := y.factorization 2
  let u := y.factorization 3
  let v := y.factorization 5
  let w := y.factorization 7
  have hfac : ∏ p ∈ y.primeFactors, p ^ y.factorization p = 2 ^ t * 3 ^ u * 5 ^ v * 7 ^ w := by
    have hsub : y.primeFactors ⊆ {2, 3, 5, 7} := fun q hq ↦ by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using
        Nat.mem_primeFactors_digitProduct_ten (n := x) hq
    rw [Finset.prod_subset hsub]
    · simp [t, u, v, w, mul_assoc]
    · intro q _ hq_not
      have hfq0 : y.factorization q = 0 := Finsupp.notMem_support_iff.mp (by simpa using hq_not)
      simp [hfq0]
  have hy_eq : y = 2 ^ t * 3 ^ u * 5 ^ v * 7 ^ w := by
    have hy_ne : y ≠ 0 := hy.ne'
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hy_ne]
    exact hfac
  have ht_val : t = padicValNat 2 y := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [Nat.padicValNat_def]
    simp [t, Nat.factorization_def _ Nat.prime_two]
  exact ⟨t, u, v, w, hy_eq, ht_val⟩

/-- Prime-factor exclusion of `5`: if `y = Nat.digitProduct 10 x` and the terminal digit of `y`
lies in `{2, 4, 6, 8}`, then `y = 2 ^ t * 3 ^ u * 7 ^ w` with `t = padicValNat 2 y`. -/
theorem exists_two_three_seven_pow_of_even_terminal {x y : ℕ}
    (hy : y = Nat.digitProduct 10 x)
    (heven : Nat.multTerminal 10 y ∈ ({2, 4, 6, 8} : Set ℕ)) :
    ∃ t u w : ℕ, y = 2 ^ t * 3 ^ u * 7 ^ w ∧ t = padicValNat 2 y := by
  have hy_pos : 0 < y := by
    by_contra h0
    have hy0 : y = 0 := by omega
    rw [hy0, Nat.multTerminal_zero] at heven
    simp at heven
  obtain ⟨t, u, v, w, hy_eq, ht_val⟩ :=
    exists_two_three_five_seven_pow_of_digitProduct_pos (hy ▸ hy_pos)
  rw [← hy] at hy_eq ht_val
  have hv0 : v = 0 := by
    by_contra hv_ne
    have h5_dvd : 5 ∣ y := by
      rw [hy_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 5 hv_ne) _) _
    rcases multTerminal_eq_zero_or_five_of_five_dvd h5_dvd with hterm0 | hterm5
    · rw [hterm0] at heven
      simp at heven
    · rw [hterm5] at heven
      simp at heven
  subst hv0
  exact ⟨t, u, w, by simpa using hy_eq, ht_val⟩

/-! ### 6. Diophantine Equation `(eq:general-even-equation)` and Finite Reduction -/

/-- Solution predicate for equation `eq:general-even-equation` under the positional conditions
`eq:even-position-conditions` associated with the digit multiplicity `extendFin8 n`. -/
def IsEvenPredecessorSolution (n : Fin 8 → ℕ) (t u w : ℕ) : Prop :=
  ∃ (a₀ : ℕ) (a d : Fin (exceptionalCount 10 (extendFin8 n)) → ℕ),
    0 < a₀ ∧
    Function.Injective a ∧
    (∀ i, a i < a₀) ∧
    Finset.univ.val.map d = exceptionalMultiset 10 (extendFin8 n) ∧
    10 ^ a₀ - 1 + ∑ i, 9 * (d i - 1) * 10 ^ a i = 2 ^ t * 3 ^ (u + 2) * 7 ^ w

/-- Definitional equality for `IsEvenPredecessorSolution`. -/
theorem isEvenPredecessorSolution_def (n : Fin 8 → ℕ) (t u w : ℕ) :
    IsEvenPredecessorSolution n t u w ↔
      ∃ (a₀ : ℕ) (a d : Fin (exceptionalCount 10 (extendFin8 n)) → ℕ),
        0 < a₀ ∧
        Function.Injective a ∧
        (∀ i, a i < a₀) ∧
        Finset.univ.val.map d = exceptionalMultiset 10 (extendFin8 n) ∧
        10 ^ a₀ - 1 + ∑ i, 9 * (d i - 1) * 10 ^ a i = 2 ^ t * 3 ^ (u + 2) * 7 ^ w := by
  rfl

/-- Exact equivalence between two-step predecessors of `s` (with `Nat.multTerminal 10 s = δ` and
`δ ∈ {2, 4, 6, 8}`) and solutions of equation `eq:general-even-equation` with `n ∈ ℱ(s)` and
`t ≤ exactMaxVal 2 10 (extendFin8 n)`. -/
theorem even_predecessor_iff_solution {δ s y : ℕ}
    (hδ : δ ∈ ({2, 4, 6, 8} : Set ℕ)) (hterm_s : Nat.multTerminal 10 s = δ) :
    (∃ x : ℕ, 0 < x ∧ Nat.digitProduct 10 x = y ∧ (Nat.digitProduct 10)^[2] x = s) ↔
      ∃ n ∈ digitFactorizations s,
        ∃ t ≤ exactMaxVal 2 10 (extendFin8 n),
          ∃ u w : ℕ, y = 2 ^ t * 3 ^ u * 7 ^ w ∧ IsEvenPredecessorSolution n t u w := by
  have hs_pos : 0 < s := by
    by_contra hs0
    have hs_eq : s = 0 := by omega
    rw [hs_eq, Nat.multTerminal_zero] at hterm_s
    rw [← hterm_s] at hδ
    simp at hδ
  constructor
  · rintro ⟨x, _, hxy, h2⟩
    have hsy : Nat.digitProduct 10 y = s := by
      simpa [Function.iterate_succ_apply', Function.iterate_one, hxy] using h2
    have hterm_y : Nat.multTerminal 10 y ∈ ({2, 4, 6, 8} : Set ℕ) := by
      rw [← Nat.multTerminal_digitProduct (by omega) y, hsy, hterm_s]
      exact hδ
    obtain ⟨t, u, w, hy_pow, ht_val⟩ :=
      exists_two_three_seven_pow_of_even_terminal hxy.symm hterm_y
    obtain ⟨n, hn_mem, hy_fam⟩ := exists_mem_digitFactorizations_of_digitProduct hs_pos hsy
    have ht_le : t ≤ exactMaxVal 2 10 (extendFin8 n) := by
      rw [ht_val]
      exact padicValNat_le_exactMaxVal Nat.prime_two (by omega) (by decide : 2 ∣ 10) hy_fam
    obtain ⟨hLpos, a, d, ha_mono, ha_lt, _, _, _, hmap, _, hmul⟩ :=
      exists_ordered_exceptional_positions (by omega) hy_fam
    have heq :
        10 ^ (Nat.digits 10 y).length - 1 + ∑ i, 9 * (d i - 1) * 10 ^ a i =
          2 ^ t * 3 ^ (u + 2) * 7 ^ w := by
      calc
        10 ^ (Nat.digits 10 y).length - 1 + ∑ i, 9 * (d i - 1) * 10 ^ a i
          = (10 - 1) * y := by simpa using hmul.symm
        _ = 9 * (2 ^ t * 3 ^ u * 7 ^ w) := by rw [hy_pow]
        _ = 2 ^ t * 3 ^ (u + 2) * 7 ^ w := by ring
    exact ⟨n, hn_mem, t, ht_le, u, w, hy_pow, (Nat.digits 10 y).length, a, d, hLpos,
      ha_mono.injective, ha_lt, hmap, heq⟩
  · rintro ⟨n, hn_mem, t, _, u, w, rfl, a₀, a, d, ha₀, ha_inj, ha_lt, hmap, heq⟩
    obtain ⟨y', hy'_fam, _, _, hmul⟩ :=
      exists_mem_fixedDigitFamily_of_positions (b := 10) (ν := extendFin8 n)
        (by omega) ha₀ ha_inj ha_lt hmap
    have h9y' : 9 * y' = 2 ^ t * 3 ^ (u + 2) * 7 ^ w := by
      calc
        9 * y' = (10 - 1) * y' := by norm_num
        _ = 10 ^ a₀ - 1 + ∑ i, 9 * (d i - 1) * 10 ^ a i := by simpa using hmul
        _ = 2 ^ t * 3 ^ (u + 2) * 7 ^ w := heq
    have hy'_eq : y' = 2 ^ t * 3 ^ u * 7 ^ w :=
      Nat.mul_left_cancel (by omega) (show 9 * y' = 9 * (2 ^ t * 3 ^ u * 7 ^ w) by rw [h9y']; ring)
    have hy_fam : 2 ^ t * 3 ^ u * 7 ^ w ∈ FixedDigitFamily 10 (extendFin8 n) := hy'_eq ▸ hy'_fam
    have hdp_y : Nat.digitProduct 10 (2 ^ t * 3 ^ u * 7 ^ w) = s := by
      rw [digitProduct_eq_prod_pow_of_mem_fixedDigitFamily (by omega) hy_fam, prod_Ico_extendFin8]
      exact mem_digitFactorizations_iff.mp hn_mem
    obtain ⟨x, hx_pos, hxy⟩ := exists_digitProduct_eq_two_three_seven_pow t u w
    refine ⟨x, hx_pos, hxy, ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_one, hxy, hdp_y]

/-- Equivalence between `IsBackwardClosed U` and exhaustive verification over all `s ∈ U`,
`n ∈ ℱ(s)`, `t ≤ exactMaxVal 2 10 (extendFin8 n)`, and solutions `(u, w)` of
`IsEvenPredecessorSolution n t u w`. -/
theorem isBackwardClosed_iff_even_solutions {δ : ℕ} {U : Set ℕ}
    (hδ : δ ∈ ({2, 4, 6, 8} : Set ℕ))
    (hterm_U : ∀ s ∈ U, Nat.multTerminal 10 s = δ) :
    IsBackwardClosed U ↔
      ∀ s ∈ U, ∀ n ∈ digitFactorizations s,
        ∀ t ≤ exactMaxVal 2 10 (extendFin8 n), ∀ u w : ℕ,
          IsEvenPredecessorSolution n t u w → 2 ^ t * 3 ^ u * 7 ^ w ∈ U := by
  constructor
  · intro hclosed s hs n hn t ht_le u w hsol
    have hpred : ∃ x : ℕ, 0 < x ∧ Nat.digitProduct 10 x = 2 ^ t * 3 ^ u * 7 ^ w ∧
        (Nat.digitProduct 10)^[2] x = s :=
      (even_predecessor_iff_solution hδ (hterm_U s hs)).mpr
        ⟨n, hn, t, ht_le, u, w, rfl, hsol⟩
    obtain ⟨x, hx_pos, hxy, h2⟩ := hpred
    rw [← hxy]
    exact hclosed s hs x hx_pos h2
  · intro hall s hs x hx_pos h2
    have hpred : ∃ x' : ℕ, 0 < x' ∧ Nat.digitProduct 10 x' = Nat.digitProduct 10 x ∧
        (Nat.digitProduct 10)^[2] x' = s := ⟨x, hx_pos, rfl, h2⟩
    obtain ⟨n, hn, t, ht_le, u, w, hy_eq, hsol⟩ :=
      (even_predecessor_iff_solution hδ (hterm_U s hs)).mp hpred
    rw [hy_eq]
    exact hall s hs n hn t ht_le u w hsol

/-- Finiteness of the reduced equation-parameter space `{(s, n, t) | s ∈ U, n ∈ ℱ(s),
t ≤ exactMaxVal 2 10 (extendFin8 n)}` whenever `U` is finite and consists of positive integers. -/
theorem finite_even_equation_families {U : Set ℕ} (hU_fin : U.Finite) (hU_pos : ∀ s ∈ U, 0 < s) :
    {p : ℕ × (Fin 8 → ℕ) × ℕ |
      p.1 ∈ U ∧ p.2.1 ∈ digitFactorizations p.1 ∧
        p.2.2 ≤ exactMaxVal 2 10 (extendFin8 p.2.1)}.Finite := by
  classical
  have h12 : {q : ℕ × (Fin 8 → ℕ) | q.1 ∈ U ∧ q.2 ∈ digitFactorizations q.1}.Finite := by
    have hbind : {q : ℕ × (Fin 8 → ℕ) | q.1 ∈ U ∧ q.2 ∈ digitFactorizations q.1} =
        ⋃ s ∈ U, (fun n ↦ (s, n)) '' digitFactorizations s := by
      ext ⟨s, n⟩
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, exists_prop,
        Prod.mk.injEq]
      exact ⟨fun ⟨hs, hn⟩ ↦ ⟨s, hs, n, hn, rfl, rfl⟩,
        fun ⟨_, hs', _, hn', h1, h2⟩ ↦ ⟨h1 ▸ hs', h1 ▸ h2 ▸ hn'⟩⟩
    rw [hbind]
    exact hU_fin.biUnion fun s hs ↦ (digitFactorizations_finite (hU_pos s hs)).image _
  have htriple :
      {p : ℕ × (Fin 8 → ℕ) × ℕ |
        p.1 ∈ U ∧ p.2.1 ∈ digitFactorizations p.1 ∧
          p.2.2 ≤ exactMaxVal 2 10 (extendFin8 p.2.1)} =
      ⋃ q ∈ {q : ℕ × (Fin 8 → ℕ) | q.1 ∈ U ∧ q.2 ∈ digitFactorizations q.1},
        (fun t ↦ (q.1, q.2, t)) '' {t : ℕ | t ≤ exactMaxVal 2 10 (extendFin8 q.2)} := by
    ext ⟨s, n, t⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, exists_prop, Prod.mk.injEq]
    exact ⟨fun ⟨hs, hn, ht⟩ ↦ ⟨(s, n), ⟨hs, hn⟩, t, ht, rfl, rfl, rfl⟩,
      fun ⟨⟨_, _⟩, ⟨hs', hn'⟩, _, ht', h1, h2, h3⟩ ↦ ⟨h1 ▸ hs', h1 ▸ h2 ▸ hn', h2 ▸ h3 ▸ ht'⟩⟩
  rw [htriple]
  exact h12.biUnion fun q _ ↦ (Set.finite_le_nat _).image _

end Papers.arxiv_2608_27802
