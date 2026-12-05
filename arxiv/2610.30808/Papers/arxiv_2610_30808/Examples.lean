module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoran Lv, Chengjin Ni, Manqin Wang, Shenli
   He, "Global Convergence of Detailed Balanced Mass Action Systems", arXiv:2610.30808 (v1),
   https://arxiv.org/abs/2610.30808. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30808.HornJacksonConvergence

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Explicit Mass-Action Examples and Boundary Dissipation Asymptotics

Concrete instantiations of the detailed-balanced mass-action theory developed in Sections 2–3,
covering the three-species numerical example (`A + B ⇌ C`, `2A ⇌ B`) of Section 5.1 together with
the five rational initial conditions of Figure 1, and the two-species boundary-equilibrium
example (`2A ⇌ A + B`) of Example 5.1.

## Main declarations

* `Papers.arxiv_2610_30808.sec51CRN`: the three-species reaction network `A + B ⇌ C`, `2A ⇌ B`.
* `Papers.arxiv_2610_30808.sec51_reversible`,
  `Papers.arxiv_2610_30808.sec51_detailedBalanced_forall_pos`: reversibility and universal
  detailed balance for any positive rate constants via
  `exists_detailedBalanced_of_linearIndependent`.
* `Papers.arxiv_2610_30808.sec51_rates`, `Papers.arxiv_2610_30808.sec51_detailedBalanced`,
  `Papers.arxiv_2610_30808.sec51_stoichOrth_span`,
  `Papers.arxiv_2610_30808.sec51_total_conserved`,
  `Papers.arxiv_2610_30808.sec51_unique_eq_and_attracts_of_total_eq_three`: explicit rates
  `(2, 1, 1, 1/2)`, equilibrium `(1/2, 1/2, 1/2)`, conservation law `x_A + 2 x_B + 3 x_C`, and
  global convergence in the class `x_A + 2 x_B + 3 x_C = 3`.
* `Papers.arxiv_2610_30808.fig1InitStates`,
  `Papers.arxiv_2610_30808.figure_initial_states_positive`,
  `Papers.arxiv_2610_30808.figure_initial_states_total`,
  `Papers.arxiv_2610_30808.figure_initial_states_converge`: exact rational Figure 1 initial
  conditions and convergence of every global forward solution from them to `(1/2, 1/2, 1/2)`.
* `Papers.arxiv_2610_30808.ex51CRN`, `Papers.arxiv_2610_30808.ex51_detailedBalanced_forall_pos`,
  `Papers.arxiv_2610_30808.ex51_conserved`, `Papers.arxiv_2610_30808.ex51_ode_logistic`,
  `Papers.arxiv_2610_30808.ex51_boundary_equilibrium`,
  `Papers.arxiv_2610_30808.ex51_positive_equilibrium`,
  `Papers.arxiv_2610_30808.ex51_dissipation_tendsto_zero_at_boundary`: Example 5.1 (`2A ⇌ A + B`)
  logistic reduction, positive and boundary equilibria, and `D(a, T - a) = O(a |ln a|) → 0` as
  `a → 0⁺`.

## Source correspondence

* Section 5.1 and Figure 1 (`main.tex:550-563`).
* Section 5.2, Example 5.1 (`main.tex:564-572`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2610_30808

open Finset
open scoped Topology

public section

/-! ### Section 5.1: Three-species network `A + B ⇌ C`, `2A ⇌ B` -/

/-- Complex `A + B = (1, 1, 0)` of Section 5.1. -/
@[expose] def sec51C_AB : Fin 3 → ℕ := ![1, 1, 0]
/-- Complex `C = (0, 0, 1)` of Section 5.1. -/
@[expose] def sec51C_C : Fin 3 → ℕ := ![0, 0, 1]
/-- Complex `2A = (2, 0, 0)` of Section 5.1. -/
@[expose] def sec51C_2A : Fin 3 → ℕ := ![2, 0, 0]
/-- Complex `B = (0, 1, 0)` of Section 5.1. -/
@[expose] def sec51C_B : Fin 3 → ℕ := ![0, 1, 0]

/-- Complexes `{A + B, C, 2A, B}` of the Section 5.1 three-species network. -/
@[expose] def sec51Complexes : Finset (Fin 3 → ℕ) :=
  {sec51C_AB, sec51C_C, sec51C_2A, sec51C_B}

/-- Reactions `{A + B → C, C → A + B, 2A → B, B → 2A}` of the Section 5.1 network. -/
@[expose] def sec51Reactions : Finset ((Fin 3 → ℕ) × (Fin 3 → ℕ)) :=
  {(sec51C_AB, sec51C_C), (sec51C_C, sec51C_AB), (sec51C_2A, sec51C_B), (sec51C_B, sec51C_2A)}

private lemma sec51_complex_ne :
    sec51C_AB ≠ sec51C_C ∧ sec51C_C ≠ sec51C_AB ∧
      sec51C_2A ≠ sec51C_B ∧ sec51C_B ≠ sec51C_2A := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h
  · have := congrFun h 0; norm_num [sec51C_AB, sec51C_C] at this
  · have := congrFun h 0; norm_num [sec51C_AB, sec51C_C] at this
  · have := congrFun h 0; norm_num [sec51C_2A, sec51C_B] at this
  · have := congrFun h 0; norm_num [sec51C_2A, sec51C_B] at this

/-- Three-species reaction network `A + B ⇌ C`, `2A ⇌ B` of Section 5.1. -/
@[expose] def sec51CRN : CRN 3 where
  complexes := sec51Complexes
  reactions := sec51Reactions
  source_mem e he := by
    simp only [sec51Reactions, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [sec51Complexes]
  target_mem e he := by
    simp only [sec51Reactions, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [sec51Complexes]
  source_ne_target e he := by
    simp only [sec51Reactions, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact sec51_complex_ne.1
    · exact sec51_complex_ne.2.1
    · exact sec51_complex_ne.2.2.1
    · exact sec51_complex_ne.2.2.2

/-- Reversibility of `sec51CRN`. -/
lemma sec51_reversible : IsReversible sec51CRN := by
  intro e he
  simp only [sec51CRN, sec51Reactions, Finset.mem_insert, Finset.mem_singleton] at he ⊢
  rcases he with rfl | rfl | rfl | rfl <;> simp

private def sec51Rxn_1 : RxnIdx sec51CRN :=
  ⟨(sec51C_AB, sec51C_C), by simp [sec51CRN, sec51Reactions]⟩

private def sec51Rxn_3 : RxnIdx sec51CRN :=
  ⟨(sec51C_2A, sec51C_B), by simp [sec51CRN, sec51Reactions]⟩

/-- Every positive choice of rate constants on `sec51CRN` admits a detailed balanced equilibrium,
because the two representative reaction vectors `(-1, -1, 1)` and `(-2, 1, 0)` are linearly
independent (Section 5.1 via Remark 2.4). -/
theorem sec51_detailedBalanced_forall_pos {κ : RxnIdx sec51CRN → ℝ} (hκ : ∀ e, 0 < κ e) :
    ∃ xStar : Fin 3 → ℝ, IsDetailedBalanced sec51CRN κ xStar := by
  let rep : Fin 2 → RxnIdx sec51CRN := ![sec51Rxn_1, sec51Rxn_3]
  have hcover : ∀ e : RxnIdx sec51CRN,
      ∃ p : Fin 2, rep p = e ∨ oppRxn sec51_reversible (rep p) = e := by
    intro e
    have he := e.2
    simp only [sec51CRN, sec51Reactions, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with he | he | he | he
    · refine ⟨0, Or.inl ?_⟩
      ext <;> simp [rep, sec51Rxn_1, he]
    · refine ⟨0, Or.inr ?_⟩
      ext <;> simp [rep, oppRxn_val, sec51Rxn_1, he]
    · refine ⟨1, Or.inl ?_⟩
      ext <;> simp [rep, sec51Rxn_3, he]
    · refine ⟨1, Or.inr ?_⟩
      ext <;> simp [rep, oppRxn_val, sec51Rxn_3, he]
  have hli : LinearIndependent ℝ (fun p : Fin 2 ↦ reactionVec (rep p)) := by
    rw [Fintype.linearIndependent_iff]
    intro α hα p
    have hc2 := congrFun hα 2
    have hc1 := congrFun hα 1
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, reactionVec_apply, rep, Matrix.cons_val_zero, Matrix.cons_val_one,
      sec51Rxn_1, sec51Rxn_3, sec51C_AB, sec51C_C, sec51C_2A, sec51C_B] at hc1 hc2
    norm_num at hc1 hc2
    have h0 : α 0 = 0 := by linarith
    have h1 : α 1 = 0 := by linarith
    fin_cases p <;> assumption
  exact exists_detailedBalanced_of_linearIndependent sec51_reversible hκ rep hcover hli

/-- Rate constants `κ₁ = 2`, `κ₂ = 1`, `κ₃ = 1`, `κ₄ = 1/2` for Section 5.1. -/
@[expose] noncomputable def sec51_rates (e : RxnIdx sec51CRN) : ℝ :=
  if e.1 = (sec51C_AB, sec51C_C) then 2
  else if e.1 = (sec51C_C, sec51C_AB) then 1
  else if e.1 = (sec51C_2A, sec51C_B) then 1
  else 1 / 2

private lemma sec51_pair_ne :
    (sec51C_AB, sec51C_C) ≠ (sec51C_C, sec51C_AB) ∧
    (sec51C_AB, sec51C_C) ≠ (sec51C_2A, sec51C_B) ∧
    (sec51C_AB, sec51C_C) ≠ (sec51C_B, sec51C_2A) ∧
    (sec51C_C, sec51C_AB) ≠ (sec51C_2A, sec51C_B) ∧
    (sec51C_C, sec51C_AB) ≠ (sec51C_B, sec51C_2A) ∧
    (sec51C_2A, sec51C_B) ≠ (sec51C_B, sec51C_2A) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
  · have := congrFun (congrArg Prod.fst h) 0; norm_num [sec51C_AB, sec51C_C] at this
  · have := congrFun (congrArg Prod.fst h) 0; norm_num [sec51C_AB, sec51C_2A] at this
  · have := congrFun (congrArg Prod.fst h) 0; norm_num [sec51C_AB, sec51C_B] at this
  · have := congrFun (congrArg Prod.fst h) 0; norm_num [sec51C_C, sec51C_2A] at this
  · have := congrFun (congrArg Prod.fst h) 2; norm_num [sec51C_C, sec51C_B] at this
  · have := congrFun (congrArg Prod.fst h) 0; norm_num [sec51C_2A, sec51C_B] at this

lemma sec51_rates_pos (e : RxnIdx sec51CRN) : 0 < sec51_rates e := by
  dsimp [sec51_rates]
  split_ifs <;> norm_num

/-- Reference equilibrium `x^* = (1/2, 1/2, 1/2)` for the Section 5.1 rates. -/
@[expose] noncomputable def sec51_eq : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 / 2]

lemma sec51_eq_pos : InOpenOrthant sec51_eq := by
  intro i
  fin_cases i <;> norm_num [sec51_eq]

/-- Detailed balance holds at `x^* = (1/2, 1/2, 1/2)` for `sec51_rates`. -/
theorem sec51_detailedBalanced : IsDetailedBalanced sec51CRN sec51_rates sec51_eq := by
  refine ⟨sec51_reversible, sec51_eq_pos, fun e ↦ ?_⟩
  have he := e.2
  simp only [sec51CRN, sec51Reactions, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with he | he | he | he
  · simp only [sec51_rates, oppRxn_val, sourceComplex_apply, targetComplex_apply, he,
      sec51_pair_ne.1.symm, ↓reduceIte, xPow_def, Fin.prod_univ_three, sec51_eq]
    norm_num [sec51C_AB, sec51C_C]
  · simp only [sec51_rates, oppRxn_val, sourceComplex_apply, targetComplex_apply, he,
      ↓reduceIte, xPow_def, Fin.prod_univ_three, sec51_eq]
    norm_num [sec51C_AB, sec51C_C]
  · simp only [sec51_rates, oppRxn_val, sourceComplex_apply, targetComplex_apply, he,
      sec51_pair_ne.2.1.symm, sec51_pair_ne.2.2.2.1.symm, sec51_pair_ne.2.2.1.symm,
      sec51_pair_ne.2.2.2.2.1.symm, sec51_pair_ne.2.2.2.2.2.symm,
      ↓reduceIte, xPow_def, Fin.prod_univ_three, sec51_eq]
    norm_num [sec51C_2A, sec51C_B]
  · have hne1 : (sec51C_B, sec51C_2A) ≠ (sec51C_AB, sec51C_C) := sec51_pair_ne.2.2.1.symm
    have hne2 : (sec51C_B, sec51C_2A) ≠ (sec51C_C, sec51C_AB) := sec51_pair_ne.2.2.2.2.1.symm
    have hne3 : (sec51C_B, sec51C_2A) ≠ (sec51C_2A, sec51C_B) := sec51_pair_ne.2.2.2.2.2.symm
    simp only [sec51_rates, oppRxn_val, sourceComplex_apply, targetComplex_apply, he, hne1, hne2,
      hne3, sec51_pair_ne.2.1.symm, sec51_pair_ne.2.2.2.1.symm, ↓reduceIte, xPow_def,
      Fin.prod_univ_three, sec51_eq]
    norm_num [sec51C_2A, sec51C_B]

/-- Conserved quantity `x_A + 2 x_B + 3 x_C` in Section 5.1. -/
@[expose] def sec51_total (x : Fin 3 → ℝ) : ℝ :=
  x 0 + 2 * x 1 + 3 * x 2

/-- `S^⊥` for `sec51CRN` is spanned by `(1, 2, 3)`. -/
theorem sec51_stoichOrth_span :
    stoichOrth sec51CRN = Submodule.span ℝ {(![1, 2, 3] : Fin 3 → ℝ)} := by
  ext u
  rw [mem_stoichOrth_iff_forall_rxn, Submodule.mem_span_singleton]
  constructor
  · intro hu
    have h1 := hu sec51Rxn_1
    have h3 := hu sec51Rxn_3
    simp only [dotProduct, Fin.sum_univ_three, reactionVec_apply, sec51Rxn_1, sec51Rxn_3,
      sec51C_AB, sec51C_C, sec51C_2A, sec51C_B] at h1 h3
    norm_num at h1 h3
    refine ⟨u 0, ?_⟩
    ext i
    fin_cases i <;> simp only [Pi.smul_apply, smul_eq_mul] <;> norm_num <;> linarith
  · rintro ⟨c, rfl⟩ e
    have he := e.2
    simp only [sec51CRN, sec51Reactions, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with he | he | he | he <;>
      simp only [dotProduct, Fin.sum_univ_three, reactionVec_apply, he, Pi.smul_apply,
        smul_eq_mul, sec51C_AB, sec51C_C, sec51C_2A, sec51C_B] <;>
      norm_num <;>
      ring

/-- Invariance of `x_A + 2 x_B + 3 x_C` along every global forward solution of `sec51CRN`. -/
theorem sec51_total_conserved {κ : RxnIdx sec51CRN → ℝ} {x₀ : Fin 3 → ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx : SolvesForward sec51CRN κ x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    sec51_total (x t) = sec51_total x₀ := by
  have hmem := forward_solution_sub_mem_stoichSpan hx ht
  have horth : (![1, 2, 3] : Fin 3 → ℝ) ∈ stoichOrth sec51CRN := by
    rw [sec51_stoichOrth_span]
    exact Submodule.subset_span rfl
  have hzero : dotProduct (x t - x₀) (![1, 2, 3] : Fin 3 → ℝ) = 0 :=
    (mem_stoichOrth_iff.mp horth) (x t - x₀) hmem
  have hdiff : dotProduct (x t - x₀) (![1, 2, 3] : Fin 3 → ℝ) =
      sec51_total (x t) - sec51_total x₀ := by
    simp only [dotProduct, Pi.sub_apply, Fin.sum_univ_three, sec51_total]
    norm_num
    ring
  linarith

private lemma sec51_sub_eq_stoichSpan_iff {x y : Fin 3 → ℝ} :
    x - y ∈ stoichSpan sec51CRN ↔ sec51_total x = sec51_total y := by
  constructor
  · intro hmem
    have horth : (![1, 2, 3] : Fin 3 → ℝ) ∈ stoichOrth sec51CRN := by
      rw [sec51_stoichOrth_span]
      exact Submodule.subset_span rfl
    have hzero : dotProduct (x - y) (![1, 2, 3] : Fin 3 → ℝ) = 0 :=
      (mem_stoichOrth_iff.mp horth) (x - y) hmem
    have hdiff : dotProduct (x - y) (![1, 2, 3] : Fin 3 → ℝ) =
        sec51_total x - sec51_total y := by
      simp only [dotProduct, Pi.sub_apply, Fin.sum_univ_three, sec51_total]
      norm_num
      ring
    linarith
  · intro htot
    let e1 := reactionVec sec51Rxn_1
    let e3 := reactionVec sec51Rxn_3
    have hlin : x - y = (x 2 - y 2) • e1 + (x 1 - y 1 + x 2 - y 2) • e3 := by
      ext i
      fin_cases i
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, e1, e3,
          reactionVec_apply, sec51Rxn_1, sec51Rxn_3, sec51C_AB, sec51C_C, sec51C_2A, sec51C_B]
        norm_num
        simp only [sec51_total] at htot
        linarith
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, e1, e3,
          reactionVec_apply, sec51Rxn_1, sec51Rxn_3, sec51C_AB, sec51C_C, sec51C_2A, sec51C_B]
        norm_num
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, e1, e3,
          reactionVec_apply, sec51Rxn_1, sec51Rxn_3, sec51C_AB, sec51C_C, sec51C_2A, sec51C_B]
        norm_num
    rw [hlin]
    exact (stoichSpan sec51CRN).add_mem
      ((stoichSpan sec51CRN).smul_mem _ (reactionVec_mem_stoichSpan sec51Rxn_1))
      ((stoichSpan sec51CRN).smul_mem _ (reactionVec_mem_stoichSpan sec51Rxn_3))

private lemma sec51_eq_rateField_zero : rateField sec51CRN sec51_rates sec51_eq = 0 := by
  have hmem : sec51_eq ∈ expParam sec51_eq '' (stoichOrth sec51CRN : Set (Fin 3 → ℝ)) := by
    refine ⟨0, (stoichOrth sec51CRN).zero_mem, ?_⟩
    ext i
    simp [expParam_apply]
  rw [← positive_equilibria_eq_expParam_orth sec51_rates_pos sec51_detailedBalanced] at hmem
  exact hmem.2

/-- In the compatibility class `x_A + 2 x_B + 3 x_C = 3`, `x̄ = (1/2, 1/2, 1/2)` is the unique
positive equilibrium and every global forward solution from every positive state in the class
converges to `x̄` (Section 5.1). -/
theorem sec51_unique_eq_and_attracts_of_total_eq_three (x₀ : Fin 3 → ℝ) (hx₀ : InOpenOrthant x₀)
    (htot : sec51_total x₀ = 3) :
    (∀ z : Fin 3 → ℝ, InOpenOrthant z → rateField sec51CRN sec51_rates z = 0 →
      sec51_total z = 3 → z = sec51_eq) ∧
    (∃ x : ℝ → Fin 3 → ℝ, SolvesForward sec51CRN sec51_rates x₀ x) ∧
    ∀ x : ℝ → Fin 3 → ℝ, SolvesForward sec51CRN sec51_rates x₀ x →
      Filter.Tendsto x Filter.atTop (𝓝 sec51_eq) := by
  obtain ⟨xBar, hxBar_pos, hxBar_eq, hxBar_class, huniq, hex, hconv⟩ :=
    db_unique_equilibrium_attracts sec51CRN sec51_rates sec51_rates_pos
      sec51_detailedBalanced x₀ hx₀
  have htot_eq : sec51_total sec51_eq = 3 := by
    norm_num [sec51_total, sec51_eq]
  have hclass_eq : sec51_eq - x₀ ∈ stoichSpan sec51CRN :=
    sec51_sub_eq_stoichSpan_iff.2 (htot_eq.trans htot.symm)
  have hbar_eq : xBar = sec51_eq :=
    (huniq sec51_eq sec51_eq_pos sec51_eq_rateField_zero hclass_eq).symm
  subst hbar_eq
  refine ⟨fun z hz_pos hz_eq hz_tot ↦ ?_, hex, hconv⟩
  exact huniq z hz_pos hz_eq (sec51_sub_eq_stoichSpan_iff.2 (hz_tot.trans htot.symm))

/-- Exact rational coordinates of the five initial conditions shown in Figure 1 of Section 5.1. -/
@[expose] noncomputable def fig1InitStates : Fin 5 → Fin 3 → ℝ :=
  ![![2997 / 1000, 1 / 1000, 1 / 3000],
    ![1 / 1000, 1499 / 1000, 1 / 3000],
    ![1 / 1000, 22 / 100, 2559 / 3000],
    ![1, 1 / 2, 1 / 3],
    ![3 / 10, 3 / 10, 7 / 10]]

lemma figure_initial_states_positive (k : Fin 5) : InOpenOrthant (fig1InitStates k) := by
  intro i
  fin_cases k <;> fin_cases i <;> norm_num [fig1InitStates]

lemma figure_initial_states_total (k : Fin 5) : sec51_total (fig1InitStates k) = 3 := by
  fin_cases k <;> norm_num [sec51_total, fig1InitStates]

theorem figure_initial_states_converge (k : Fin 5) :
    (∃ x : ℝ → Fin 3 → ℝ, SolvesForward sec51CRN sec51_rates (fig1InitStates k) x) ∧
    ∀ x : ℝ → Fin 3 → ℝ, SolvesForward sec51CRN sec51_rates (fig1InitStates k) x →
      Filter.Tendsto x Filter.atTop (𝓝 sec51_eq) :=
  (sec51_unique_eq_and_attracts_of_total_eq_three (fig1InitStates k)
    (figure_initial_states_positive k) (figure_initial_states_total k)).2

/-! ### Section 5.2, Example 5.1: `2A ⇌ A + B` and boundary dissipation -/

/-- Complex `2A = (2, 0)` of Example 5.1. -/
@[expose] def ex51C_2A : Fin 2 → ℕ := ![2, 0]
/-- Complex `A + B = (1, 1)` of Example 5.1. -/
@[expose] def ex51C_AB : Fin 2 → ℕ := ![1, 1]

/-- Complexes `{2A, A + B}` of Example 5.1 (`2A ⇌ A + B`). -/
@[expose] def ex51Complexes : Finset (Fin 2 → ℕ) := {ex51C_2A, ex51C_AB}

/-- Reactions `{2A → A + B, A + B → 2A}` of Example 5.1. -/
@[expose] def ex51Reactions : Finset ((Fin 2 → ℕ) × (Fin 2 → ℕ)) :=
  {(ex51C_2A, ex51C_AB), (ex51C_AB, ex51C_2A)}

private lemma ex51_complex_ne : ex51C_2A ≠ ex51C_AB ∧ ex51C_AB ≠ ex51C_2A := by
  refine ⟨?_, ?_⟩ <;> intro h
  · have := congrFun h 0; norm_num [ex51C_2A, ex51C_AB] at this
  · have := congrFun h 0; norm_num [ex51C_2A, ex51C_AB] at this

private lemma ex51_pair_ne : (ex51C_2A, ex51C_AB) ≠ (ex51C_AB, ex51C_2A) := by
  intro h
  exact ex51_complex_ne.1 (congrArg Prod.fst h)

/-- Two-species network `2A ⇌ A + B` of Example 5.1. -/
@[expose] def ex51CRN : CRN 2 where
  complexes := ex51Complexes
  reactions := ex51Reactions
  source_mem e he := by
    simp only [ex51Reactions, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp [ex51Complexes]
  target_mem e he := by
    simp only [ex51Reactions, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp [ex51Complexes]
  source_ne_target e he := by
    simp only [ex51Reactions, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact ex51_complex_ne.1
    · exact ex51_complex_ne.2

lemma ex51_reversible : IsReversible ex51CRN := by
  intro e he
  simp only [ex51CRN, ex51Reactions, Finset.mem_insert, Finset.mem_singleton] at he ⊢
  rcases he with rfl | rfl <;> simp

/-- Parametric rate constants `(κ₁, κ₂)` for `2A ⇌ A + B`. -/
@[expose] noncomputable def ex51_rates (κ₁ κ₂ : ℝ) (e : RxnIdx ex51CRN) : ℝ :=
  if e.1 = (ex51C_2A, ex51C_AB) then κ₁ else κ₂

lemma ex51_rates_pos {κ₁ κ₂ : ℝ} (h₁ : 0 < κ₁) (h₂ : 0 < κ₂) (e : RxnIdx ex51CRN) :
    0 < ex51_rates κ₁ κ₂ e := by
  dsimp [ex51_rates]
  split_ifs <;> assumption

/-- For all `κ₁, κ₂ > 0`, `2A ⇌ A + B` is detailed balanced at `(1, κ₁ / κ₂)` (Example 5.1). -/
theorem ex51_detailedBalanced_forall_pos {κ₁ κ₂ : ℝ} (h₁ : 0 < κ₁) (h₂ : 0 < κ₂) :
    IsDetailedBalanced ex51CRN (ex51_rates κ₁ κ₂) ![1, κ₁ / κ₂] := by
  refine ⟨ex51_reversible, fun i ↦ ?_, fun e ↦ ?_⟩
  · fin_cases i
    · exact zero_lt_one
    · exact div_pos h₁ h₂
  · have he := e.2
    simp only [ex51CRN, ex51Reactions, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with he | he
    · simp only [ex51_rates, oppRxn_val, sourceComplex_apply, targetComplex_apply, he,
        ex51_pair_ne.symm, ↓reduceIte, xPow_def, Fin.prod_univ_two]
      norm_num [ex51C_2A, ex51C_AB]
      field_simp [h₂.ne']
    · simp only [ex51_rates, oppRxn_val, sourceComplex_apply, targetComplex_apply, he,
        ↓reduceIte, xPow_def, Fin.prod_univ_two]
      norm_num [ex51C_2A, ex51C_AB]
      field_simp [h₂.ne']

/-- Conservation of `a + b` along forward solutions of `2A ⇌ A + B`. -/
theorem ex51_conserved {κ₁ κ₂ : ℝ} {x₀ : Fin 2 → ℝ} {x : ℝ → Fin 2 → ℝ}
    (hx : SolvesForward ex51CRN (ex51_rates κ₁ κ₂) x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    x t 0 + x t 1 = x₀ 0 + x₀ 1 := by
  have hmem := forward_solution_sub_mem_stoichSpan hx ht
  have horth : (![1, 1] : Fin 2 → ℝ) ∈ stoichOrth ex51CRN := by
    rw [mem_stoichOrth_iff_forall_rxn]
    intro e
    have he := e.2
    simp only [ex51CRN, ex51Reactions, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with he | he <;>
      simp only [dotProduct, Fin.sum_univ_two, reactionVec_apply, he, ex51C_2A, ex51C_AB] <;>
      norm_num
  have hzero : dotProduct (x t - x₀) (![1, 1] : Fin 2 → ℝ) = 0 :=
    (mem_stoichOrth_iff.mp horth) (x t - x₀) hmem
  simp only [dotProduct, Pi.sub_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one] at hzero
  linarith

/-- Explicit logistic vector field of Example 5.1 on the invariant line `a + b = T`:
`f₀(a, T - a) = a * (κ₂ * T - (κ₁ + κ₂) * a)` and `f₁(a, T - a) = -f₀(a, T - a)`. -/
theorem ex51_ode_logistic (κ₁ κ₂ a T : ℝ) :
    rateField ex51CRN (ex51_rates κ₁ κ₂) ![a, T - a] 0 = a * (κ₂ * T - (κ₁ + κ₂) * a) ∧
    rateField ex51CRN (ex51_rates κ₁ κ₂) ![a, T - a] 1 = -(a * (κ₂ * T - (κ₁ + κ₂) * a)) := by
  let rxn1 : RxnIdx ex51CRN := ⟨(ex51C_2A, ex51C_AB), by simp [ex51CRN, ex51Reactions]⟩
  let rxn2 : RxnIdx ex51CRN := ⟨(ex51C_AB, ex51C_2A), by simp [ex51CRN, ex51Reactions]⟩
  have hne_rxn : rxn1 ≠ rxn2 := fun h ↦ ex51_pair_ne (congrArg Subtype.val h)
  have huniv : (Finset.univ : Finset (RxnIdx ex51CRN)) = {rxn1, rxn2} := by
    ext e
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have he := e.2
    simp only [ex51CRN, ex51Reactions, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with he | he
    · left; exact Subtype.ext he
    · right; exact Subtype.ext he
  have hsum : rateField ex51CRN (ex51_rates κ₁ κ₂) ![a, T - a] =
      (ex51_rates κ₁ κ₂ rxn1 * xPow ![a, T - a] (sourceComplex rxn1)) • reactionVec rxn1 +
      (ex51_rates κ₁ κ₂ rxn2 * xPow ![a, T - a] (sourceComplex rxn2)) • reactionVec rxn2 := by
    rw [rateField_def, huniv, Finset.sum_pair hne_rxn]
  have hf0 := congrFun hsum 0
  have hf1 := congrFun hsum 1
  conv_rhs at hf0 =>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rxn1, rxn2, ex51_rates, ↓reduceIte,
      sourceComplex_apply, xPow_def, Fin.prod_univ_two, reactionVec_apply, ex51C_2A, ex51C_AB,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  conv_rhs at hf1 =>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rxn1, rxn2, ex51_rates, ↓reduceIte,
      sourceComplex_apply, xPow_def, Fin.prod_univ_two, reactionVec_apply, ex51C_2A, ex51C_AB,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  rw [hf0, hf1]
  constructor <;> ring

/-- Boundary equilibrium `(0, T)` on the closure of the compatibility class in Example 5.1. -/
theorem ex51_boundary_equilibrium (κ₁ κ₂ T : ℝ) :
    rateField ex51CRN (ex51_rates κ₁ κ₂) ![0, T] = 0 := by
  have hlog := ex51_ode_logistic κ₁ κ₂ 0 T
  have hvec : (![0, T] : Fin 2 → ℝ) = ![0, T - 0] := by
    ext i
    fin_cases i <;> simp
  rw [hvec]
  ext i
  fin_cases i
  · simp only [Pi.zero_apply]; exact hlog.1.trans (by ring)
  · simp only [Pi.zero_apply]; exact hlog.2.trans (by ring)

/-- Positive equilibrium `(κ₂ T / (κ₁ + κ₂), κ₁ T / (κ₁ + κ₂))` in Example 5.1. -/
theorem ex51_positive_equilibrium {κ₁ κ₂ T : ℝ} (h₁ : 0 < κ₁) (h₂ : 0 < κ₂) (hT : 0 < T) :
    InOpenOrthant ![κ₂ * T / (κ₁ + κ₂), κ₁ * T / (κ₁ + κ₂)] ∧
    rateField ex51CRN (ex51_rates κ₁ κ₂) ![κ₂ * T / (κ₁ + κ₂), κ₁ * T / (κ₁ + κ₂)] = 0 := by
  have hden : κ₁ + κ₂ ≠ 0 := by linarith
  have hsub : T - κ₂ * T / (κ₁ + κ₂) = κ₁ * T / (κ₁ + κ₂) := by
    field_simp [hden]
    ring
  have hlog := ex51_ode_logistic κ₁ κ₂ (κ₂ * T / (κ₁ + κ₂)) T
  have hzero : κ₂ * T - (κ₁ + κ₂) * (κ₂ * T / (κ₁ + κ₂)) = 0 := by
    field_simp [hden]
    ring
  rw [hzero, mul_zero] at hlog
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact div_pos (mul_pos h₂ hT) (add_pos h₁ h₂)
    · exact div_pos (mul_pos h₁ hT) (add_pos h₁ h₂)
  · have hvec : (![κ₂ * T / (κ₁ + κ₂), κ₁ * T / (κ₁ + κ₂)] : Fin 2 → ℝ) =
        ![κ₂ * T / (κ₁ + κ₂), T - κ₂ * T / (κ₁ + κ₂)] := by
      ext i
      fin_cases i <;> simp [hsub]
    rw [hvec]
    ext i
    fin_cases i
    · simp only [Pi.zero_apply]; exact hlog.1
    · simp only [Pi.zero_apply]; exact hlog.2.trans neg_zero

/-- In Example 5.1 (`2A ⇌ A + B`), the entropy dissipation satisfies `D(a, T - a) → 0` as
`a → 0⁺` (`D = O(a |ln a|)`), showing that vanishing dissipation also occurs at the boundary
equilibrium `(0, T)`. -/
theorem ex51_dissipation_tendsto_zero_at_boundary (κ₁ κ₂ : ℝ) {T : ℝ} (hT : 0 < T) :
    Filter.Tendsto
      (fun a : ℝ ↦ entropyDissipation ex51CRN (ex51_rates κ₁ κ₂) ![1, κ₁ / κ₂] ![a, T - a])
      (𝓝[>] 0) (𝓝 0) := by
  let xStar : Fin 2 → ℝ := ![1, κ₁ / κ₂]
  let expr : ℝ → ℝ := fun a ↦
    (Real.log a - Real.log (T - a) + Real.log (κ₁ / κ₂)) * (a * (κ₂ * T - (κ₁ + κ₂) * a))
  have hev_eq : (fun a ↦ entropyDissipation ex51CRN (ex51_rates κ₁ κ₂) xStar ![a, T - a]) =ᶠ[𝓝[>] 0]
      expr := by
    refine Filter.eventually_of_mem (Ioo_mem_nhdsGT hT) fun a ha ↦ ?_
    have hlog := ex51_ode_logistic κ₁ κ₂ a T
    simp only [entropyDissipation_def, Fin.sum_univ_two, hlog.1, hlog.2,
      Matrix.cons_val_zero, Matrix.cons_val_one, xStar, Real.log_one, sub_zero, expr]
    ring
  have hev_lim : Filter.Tendsto expr (𝓝[>] 0) (𝓝 0) := by
    have hmul_log : Filter.Tendsto (fun a : ℝ ↦ a * Real.log a) (𝓝[>] 0) (𝓝 0) :=
      (Real.continuous_mul_log.continuousWithinAt (s := Set.Ioi 0) (x := 0)).trans_eq (by simp)
    have hpoly : Filter.Tendsto (fun a : ℝ ↦ κ₂ * T - (κ₁ + κ₂) * a) (𝓝[>] 0) (𝓝 (κ₂ * T)) :=
      ((continuous_const.sub (continuous_const.mul continuous_id)).continuousWithinAt
        (s := Set.Ioi 0) (x := 0)).trans_eq (by simp)
    have hterm1 : Filter.Tendsto
        (fun a : ℝ ↦ (a * Real.log a) * (κ₂ * T - (κ₁ + κ₂) * a)) (𝓝[>] 0) (𝓝 (0 * (κ₂ * T))) :=
      hmul_log.mul hpoly
    rw [zero_mul] at hterm1
    have hrem_cont : ContinuousAt
        (fun a : ℝ ↦ (-Real.log (T - a) + Real.log (κ₁ / κ₂)) * (a * (κ₂ * T - (κ₁ + κ₂) * a)))
        0 := by
      have hlogT : ContinuousAt (fun a : ℝ ↦ -Real.log (T - a) + Real.log (κ₁ / κ₂)) 0 := by
        have hsub : ContinuousAt (fun a : ℝ ↦ T - a) 0 :=
          (continuous_const.sub continuous_id).continuousAt
        have hne : T - (0 : ℝ) ≠ 0 := by linarith
        exact ((hsub.log hne).neg).add continuousAt_const
      exact hlogT.mul (continuous_id.mul (continuous_const.sub
        (continuous_const.mul continuous_id))).continuousAt
    have hterm2 : Filter.Tendsto
        (fun a : ℝ ↦ (-Real.log (T - a) + Real.log (κ₁ / κ₂)) * (a * (κ₂ * T - (κ₁ + κ₂) * a)))
        (𝓝[>] 0) (𝓝 0) := by
      refine (hrem_cont.continuousWithinAt (s := Set.Ioi 0)).trans_eq ?_
      simp
    have hsum := hterm1.add hterm2
    rw [add_zero] at hsum
    refine hsum.congr' (Filter.Eventually.of_forall fun a ↦ ?_)
    dsimp [expr]
    ring
  exact hev_lim.congr' hev_eq.symm

end

end Papers.arxiv_2610_30808
