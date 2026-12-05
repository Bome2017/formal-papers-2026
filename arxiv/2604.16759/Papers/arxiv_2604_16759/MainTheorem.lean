module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Liang, Muxi Li, "A Weak Solution of
   Inverse Treblecross", arXiv:2604.16759, https://arxiv.org/abs/2604.16759. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2604_16759.R0R1Lemmas
public import «Papers».arxiv_2604_16759.RStarLemmas

import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Tactic.IntervalCases

/-!
# Reduction Mechanism and Main Sprague–Grundy Theorem for Inverse Treblecross

This module synthesizes the case analyses for $R_s^{(0)}$, $R_s^{(1)}$, and $R_s^*$ from
`R0R1Lemmas` and `RStarLemmas` to establish the unified reduction mechanism and complete the
weak solution of Inverse Treblecross from *A Weak Solution of Inverse Treblecross*
(`arXiv:2604.16759v2`, Section 1 and Section 4.6):

1. **Counterexample and sharp refinement for `thm:reduction_mechanism`** (`mainthm.tex:361-369`):
   we disprove the literal universal reply claim via `thm_reduction_mechanism_counterexample` on
   `[1] ∈ R_{-1}^{(0)}` (which steps to the terminal board `[X]`), and formalize the sharp
   reactive/proactive mechanisms `thm_reduction_mechanism_reactive`,
   `thm_reduction_mechanism_proactive`, and `thm_reduction_mechanism`.
2. **Non-terminality of $R_{-1}$**: every board in $R_{-1}$ admits at least one legal move
   (`nonempty_legalMove_of_inRegular_neg_one`).
3. **Sprague–Grundy evaluation (`thm:main_SG`) and Section 1 Main Theorem (`thm:intro`)**: strong
   induction on empty cell count using the parity isomorphism `grundy_sumGame_of_parity` proves
   `thm_main_SG`, `thm_main_SG_chi1`, `thm_main_SG_emptyBoard`, and `intro_main_theorem`.

## Main declarations

- `Papers.«arxiv-2604.16759».thm_reduction_mechanism_counterexample`: counterexample to the
  literal universal reply clause of `thm:reduction_mechanism` on `[1] ↦ [X]`.
- `Papers.«arxiv-2604.16759».thm_reduction_mechanism_reactive`: sharp reactive reduction for
  arbitrary moves from regular positions.
- `Papers.«arxiv-2604.16759».thm_reduction_mechanism_proactive`: outbound parity-inverting move
  from any non-terminal regular position.
- `Papers.«arxiv-2604.16759».thm_reduction_mechanism`: combined reactive and proactive mechanisms.
- `Papers.«arxiv-2604.16759».nonempty_legalMove_of_inRegular_neg_one`: every position in
  $R_{-1}$ has at least one legal move.
- `Papers.«arxiv-2604.16759».thm_main_SG`: $\mathcal{G}([w]) = (1 - s)/2$ for every
  $[w] \in R_s$ ($s \in \{1, -1\}$).
- `Papers.«arxiv-2604.16759».thm_main_SG_chi1`: $\mathcal{G}([n])$ in terms of $\chi_1(n)$.
- `Papers.«arxiv-2604.16759».thm_main_SG_emptyBoard`: residue characterization modulo $10$ of
  $\mathcal{G}([n]) = 0$ and $\mathcal{G}([n]) = 1$.
- `Papers.«arxiv-2604.16759».intro_main_theorem`: Section 1 (`intro.tex`, `thm:intro`)
  formulation combining Sprague–Grundy values $0, 1$ and second-player winning equivalence
  (`Equiv 0`).

## Source correspondence

- `intro.tex` (Section 1, lines 38–41): Theorem `thm:intro` (`intro_main_theorem`,
  `thm_main_SG_emptyBoard`).
- `mainthm.tex` (Subsection 4.6, lines 361–414): `thm:reduction_mechanism`
  (`thm_reduction_mechanism_reactive`, `thm_reduction_mechanism_proactive`,
  `thm_reduction_mechanism`), `eq:isomorphism`, and `thm:main_SG` (`thm_main_SG`,
  `thm_main_SG_chi1`).

## Formalization notes

- `thm:reduction_mechanism` (`mainthm.tex:361-369`, `arXiv:2604.16759v2`): Item (1) asserts that
  from any non-terminal regular board `[w] ∈ R_s` and any legal move `[w] ↦ [w']`, the responding
  player has a legal reply `[w'] ↦ ⊕_j [v_j]` decomposing into parity $s$. Near-terminal regular
  states in $R_{-1}$ refute this literal statement: for example, `[1] ∈ R_{-1}^{(0)}` is
  non-terminal, yet `[1] ↦ [X]` lands on `[X]`, which has no legal moves
  (`thm_reduction_mechanism_counterexample`); similarly `[X 1] ∈ R_{-1}^*` and
  `[X 2] ∈ R_{-1}^{(1)}` can step directly to terminal boards (`[X X]`, `[X X 1]`, `[X 1 X]`).
  The sharp dichotomy `thm_reduction_mechanism_reactive` proves that every move `[w] ↦ [w']`
  either directly reduces to a parity-$(-s)$ sum of strictly smaller regular positions or admits
  a legal reply `[w'] ↦ [v]` reducing to a parity-$s$ sum, directly yielding `thm:main_SG` and
  `thm:intro`.
-/

public section

namespace Papers.arxiv_2604_16759

open SetTheory

/-! ### 1. Private Helpers for Regular Parity Witnesses and Modular Values -/

private theorem neg_eq_pm_one {s : ℤ} (hs : s = 1 ∨ s = -1) : -s = 1 ∨ -s = -1 := by
  rcases hs with rfl | rfl <;> decide

private theorem inRegular_of_inR0 {s : ℤ} {w : Board} (h : InR0 s w) : InRegular s w :=
  (inRegular_iff s w).mpr (Or.inl h)

private theorem inRegular_of_inR1 {s : ℤ} {w : Board} (h : InR1 s w) : InRegular s w :=
  (inRegular_iff s w).mpr (Or.inr (Or.inl h))

private theorem inRegular_of_inRStar {s : ℤ} {w : Board} (h : InRStar s w) : InRegular s w :=
  (inRegular_iff s w).mpr (Or.inr (Or.inr h))

private theorem inR0_sign {s : ℤ} {w : Board} (h : InR0 s w) : s = 1 ∨ s = -1 := by
  rcases (inR0_iff s w).mp h with ⟨a, _, rfl⟩
  exact chi1_eq_one_or_neg_one (a : ZMod 10)

private theorem emptyCount_lt_of_step {w u : Board} (h : Step w u) :
    emptyCount u < emptyCount w := by
  obtain ⟨m, rfl⟩ := (step_iff w u).mp h
  exact emptyCount_set_true_lt m.1 m.2.1

private theorem witness_of_single {n : ℕ} {z r : Board} {t : ℤ}
    (ht : t = 1 ∨ t = -1) (hr : InRegular t r) (hlt : emptyCount r < n)
    (heq : (treblecrossGame z).Equiv (treblecrossGame r)) :
    ∃ ps : List (ℤ × Board),
      (∀ p ∈ ps, (p.1 = 1 ∨ p.1 = -1) ∧ InRegular p.1 p.2 ∧ emptyCount p.2 < n) ∧
      (ps.map Prod.fst).prod = t ∧
      (treblecrossGame z).Equiv (sumGame (ps.map Prod.snd)) := by
  refine ⟨[(t, r)], ?_, by simp, heq.trans (equiv_sumGame_singleton r)⟩
  intro p hp
  rw [List.mem_singleton] at hp
  subst hp
  exact ⟨ht, hr, hlt⟩

private theorem witness_of_pair {n : ℕ} {z v₁ v₂ : Board} {s₁ s₂ t : ℤ}
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (hv₁ : InRegular s₁ v₁) (hv₂ : InRegular s₂ v₂)
    (hlt₁ : emptyCount v₁ < n) (hlt₂ : emptyCount v₂ < n) (hprod : s₁ * s₂ = t)
    (heq : (treblecrossGame z).Equiv (treblecrossGame v₁ + treblecrossGame v₂)) :
    ∃ ps : List (ℤ × Board),
      (∀ p ∈ ps, (p.1 = 1 ∨ p.1 = -1) ∧ InRegular p.1 p.2 ∧ emptyCount p.2 < n) ∧
      (ps.map Prod.fst).prod = t ∧
      (treblecrossGame z).Equiv (sumGame (ps.map Prod.snd)) := by
  refine ⟨[(s₁, v₁), (s₂, v₂)], ?_, by simp [hprod], heq.trans (add_equiv_sumGame_pair v₁ v₂)⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp'
  · exact ⟨hs₁, hv₁, hlt₁⟩
  · rw [List.mem_singleton] at hp'
    subst hp'
    exact ⟨hs₂, hv₂, hlt₂⟩

private theorem sgValue_eq_of_sumGame {z : Board} {ps : List (ℤ × Board)}
    (hp : ∀ p ∈ ps, (p.1 = 1 ∨ p.1 = -1) ∧ sgValue p.2 = if p.1 = 1 then 0 else 1)
    (heq : (treblecrossGame z).Equiv (sumGame (ps.map Prod.snd))) :
    sgValue z = if (ps.map Prod.fst).prod = 1 then 0 else 1 := by
  have hg := PGame.IsImpartial.equiv_iff_grundy_eq.mp heq
  rw [grundy_sumGame_of_parity ps hp, ← natCast_sgValue, Nat.cast_inj] at hg
  exact hg

private theorem chi1_zero_eq_one : chi1 (0 : ZMod 10) = 1 := by decide

private theorem chi1_one_eq_neg_one : chi1 ((1 : ℕ) : ZMod 10) = -1 := by decide

private theorem chi2_zero_mul_zero :
    chi2 (0 : ZMod 10) * chi2 (0 : ZMod 10) = 1 := by decide

private theorem chi1_eq_one_iff_mod (n : ℕ) :
    chi1 (n : ZMod 10) = 1 ↔
      n % 10 = 0 ∨ n % 10 = 2 ∨ n % 10 = 3 ∨ n % 10 = 6 ∨ n % 10 = 9 := by
  rw [chi1_natCast_mod n]
  have hlt : n % 10 < 10 := Nat.mod_lt n (by omega)
  interval_cases (n % 10) <;> decide

private theorem chi1_eq_neg_one_iff_mod (n : ℕ) :
    chi1 (n : ZMod 10) = -1 ↔
      n % 10 = 1 ∨ n % 10 = 4 ∨ n % 10 = 5 ∨ n % 10 = 7 ∨ n % 10 = 8 := by
  rw [chi1_natCast_mod n]
  have hlt : n % 10 < 10 := Nat.mod_lt n (by omega)
  interval_cases (n % 10) <;> decide

/-! ### 2. Counterexample and Reduction Mechanism (`thm:reduction_mechanism`) -/

/-- Counterexample refuting the literal universal reply claim of `thm:reduction_mechanism`
(`mainthm.tex:361-369`, `arXiv:2604.16759v2`): the non-terminal regular board
`[1] ∈ R_{-1}^{(0)}` admits the legal move `[1] ↦ [X]`, whose target `[true]` has empty
`LegalMove` type and admits no continuation `Step [true] v`. -/
theorem thm_reduction_mechanism_counterexample :
    InRegular (-1) (emptyBoard 1) ∧
    Nonempty (LegalMove (emptyBoard 1)) ∧
    Step (emptyBoard 1) [true] ∧
    IsEmpty (LegalMove [true]) ∧
    ¬ ∃ v : Board, Step [true] v := by
  have hstep : Step (emptyBoard 1) [true] := by
    simpa [singleX] using step_emptyBoard (a₁ := 0) (a₂ := 0) (a := 1) rfl
  have hne : Nonempty (LegalMove (emptyBoard 1)) := by
    obtain ⟨m, _⟩ := (step_iff _ _).mp hstep
    exact ⟨m⟩
  have hempty : IsEmpty (LegalMove [true]) := by
    refine ⟨fun m ↦ ?_⟩
    have hm : m.1.1 = 0 := by
      have hlt := m.1.2
      simp only [List.length_cons, List.length_nil] at hlt
      omega
    have h0 : ([true])[0] = false := by
      simpa [hm] using m.2.1
    cases h0
  refine ⟨inRegular_of_inR0 ((inR0_iff (-1) (emptyBoard 1)).mpr ⟨1, rfl, chi1_one_eq_neg_one⟩),
    hne, hstep, hempty, ?_⟩
  rintro ⟨v, hv⟩
  obtain ⟨m, _⟩ := (step_iff _ _).mp hv
  exact hempty.false m

/-- Sharp reactive reduction mechanism (`thm:reduction_mechanism`, Item 1, `mainthm.tex`):
for any regular board `w ∈ R_s` (`s ∈ {1, -1}`) and any move `Step w w'`, either `w'` directly
decomposes into a sum of strictly smaller regular positions of product parity `-s`, or there
exists a reply `Step w' v` decomposing into strictly smaller regular positions of product
parity `s`. -/
theorem thm_reduction_mechanism_reactive {s : ℤ} {w w' : Board}
    (hs : s = 1 ∨ s = -1) (hw : InRegular s w) (hstep : Step w w') :
    (∃ ps : List (ℤ × Board),
      (∀ p ∈ ps, (p.1 = 1 ∨ p.1 = -1) ∧ InRegular p.1 p.2 ∧
        emptyCount p.2 < emptyCount w) ∧
      (ps.map Prod.fst).prod = -s ∧
      (treblecrossGame w').Equiv (sumGame (ps.map Prod.snd))) ∨
    (∃ v : Board, Step w' v ∧
      ∃ ps : List (ℤ × Board),
        (∀ p ∈ ps, (p.1 = 1 ∨ p.1 = -1) ∧ InRegular p.1 p.2 ∧
          emptyCount p.2 < emptyCount w) ∧
        (ps.map Prod.fst).prod = s ∧
        (treblecrossGame v).Equiv (sumGame (ps.map Prod.snd))) := by
  rw [inRegular_iff] at hw
  rcases hw with hR0 | hR1 | hRStar
  · obtain ⟨a, rfl, hchi⟩ := (inR0_iff s w).mp hR0
    rw [emptyCount_emptyBoard]
    obtain ⟨a₁, a₂, hsum, rfl⟩ := (step_emptyBoard_iff a w').mp hstep
    rcases Nat.lt_or_ge a 2 with ha2 | ha2
    · have ha1 : a = 1 := by omega
      subst ha1
      have ha10 : a₁ = 0 := by omega
      have ha20 : a₂ = 0 := by omega
      subst ha10 ha20
      have hsneg : s = -1 := by rw [← hchi]; exact chi1_one_eq_neg_one
      subst hsneg
      exact Or.inl (witness_of_single (Or.inl rfl)
        (inRegular_of_inR1 ((inR1_iff 1 (singleX 0 0)).mpr ⟨0, 0, rfl, chi2_zero_mul_zero⟩))
        (by simp) (PGame.Equiv.refl _))
    · by_cases ha10 : a₁ = 0
      · subst ha10
        have ha2eq : a₂ = a - 1 := by omega
        subst ha2eq
        obtain ⟨v, hvstep, r, hr, hlt, heq⟩ := lem_R0_border hR0 ha2
        exact Or.inr ⟨v, hvstep, witness_of_single hs hr hlt heq⟩
      · by_cases ha20 : a₂ = 0
        · subst ha20
          have ha1eq : a₁ = a - 1 := by omega
          subst ha1eq
          obtain ⟨v, hvstep, r, hr, hlt, heq⟩ := lem_R0_border_right hR0 ha2
          exact Or.inr ⟨v, hvstep, witness_of_single hs hr hlt heq⟩
        · obtain ⟨v, hvstep, v₁, v₂, s₁, s₂, hv1, hv2, hprod, hc1, hc2, heq⟩ :=
            lem_R0_normal hR0 hsum (by omega) (by omega)
          exact Or.inr ⟨v, hvstep, witness_of_pair (inR0_sign hv1) (inR0_sign hv2)
            (inRegular_of_inR0 hv1) (inRegular_of_inR0 hv2) hc1 hc2 hprod heq⟩
  · obtain ⟨a, b, rfl, _⟩ := (inR1_iff s w).mp hR1
    rw [emptyCount_singleX]
    rcases (step_singleX_iff a b w').mp hstep with
        ⟨a₁, a₂, hsum, rfl⟩ | ⟨b₁, b₂, hsum, rfl⟩
    · by_cases ha20 : a₂ = 0
      · obtain ⟨v₁, v₂, s₁, s₂, hs1, hs2, hv1, hv2, hprod, hc1, hc2, heq⟩ :=
          lem_R1_reduce_left hs hR1 hsum ha20
        exact Or.inl (witness_of_pair hs1 hs2 hv1 hv2 hc1 hc2 hprod heq)
      · by_cases ha21 : a₂ = 1
        · subst ha21
          rcases lem_R1_dist2_left hs hR1 hsum with
              ⟨ha2, r, hr, hlt, heq⟩ |
              ⟨_, v, hvstep, v₁, v₂, s₁, s₂, hs1, hs2, hv1, hv2, hprod, hc1, hc2, heq⟩
          · have ha10 : a₁ = 0 := by omega
            subst ha10
            exact Or.inl (witness_of_single (neg_eq_pm_one hs) (inRegular_of_inR1 hr) hlt heq)
          · exact Or.inr ⟨v, hvstep, witness_of_pair hs1 hs2 hv1 hv2 hc1 hc2 hprod heq⟩
        · by_cases ha1 : a₁ = 0
          · subst ha1
            have ha2eq : a₂ = a - 1 := by omega
            subst ha2eq
            obtain ⟨v, hvstep, v₁, v₂, s₁, s₂, hs1, hs2, hv1, hv2, hprod, hc1, hc2, heq⟩ :=
              lem_R1_border_left hs hR1 (by omega)
            exact Or.inr ⟨v, hvstep, witness_of_pair hs1 hs2 hv1 hv2 hc1 hc2 hprod heq⟩
          · obtain ⟨v, hvstep, v₁, v₂, s₁, s₂, hs1, hs2, hv1, hv2, hprod, hc1, hc2, heq⟩ :=
              lem_R1_normal_left hs hR1 hsum (by omega) (by omega)
            exact Or.inr ⟨v, hvstep, witness_of_pair hs1 hs2 hv1 hv2 hc1 hc2 hprod heq⟩
    · by_cases hb10 : b₁ = 0
      · obtain ⟨v₁, v₂, s₁, s₂, hs1, hs2, hv1, hv2, hprod, hc1, hc2, heq⟩ :=
          lem_R1_reduce hs hR1 hsum hb10
        exact Or.inl (witness_of_pair hs1 hs2 hv1 hv2 hc1 hc2 hprod heq)
      · by_cases hb11 : b₁ = 1
        · subst hb11
          rcases lem_R1_dist2 hs hR1 hsum with
              ⟨hb2, r, hr, hlt, heq⟩ |
              ⟨_, v, hvstep, v₁, v₂, s₁, s₂, hs1, hs2, hv1, hv2, hprod, hc1, hc2, heq⟩
          · have hb20 : b₂ = 0 := by omega
            subst hb20
            exact Or.inl (witness_of_single (neg_eq_pm_one hs) (inRegular_of_inR1 hr) hlt heq)
          · exact Or.inr ⟨v, hvstep, witness_of_pair hs1 hs2 hv1 hv2 hc1 hc2 hprod heq⟩
        · by_cases hb2 : b₂ = 0
          · subst hb2
            have hb1eq : b₁ = b - 1 := by omega
            subst hb1eq
            obtain ⟨v, hvstep, v₁, v₂, s₁, s₂, hs1, hs2, hv1, hv2, hprod, hc1, hc2, heq⟩ :=
              lem_R1_border hs hR1 (by omega)
            exact Or.inr ⟨v, hvstep, witness_of_pair hs1 hs2 hv1 hv2 hc1 hc2 hprod heq⟩
          · obtain ⟨v, hvstep, v₁, v₂, s₁, s₂, hs1, hs2, hv1, hv2, hprod, hc1, hc2, heq⟩ :=
              lem_R1_normal hs hR1 hsum (by omega) (by omega)
            exact Or.inr ⟨v, hvstep, witness_of_pair hs1 hs2 hv1 hv2 hc1 hc2 hprod heq⟩
  · rcases lem_Rs_reactive hRStar hstep with
        ⟨r, hr, hlt, heq⟩ | ⟨v, hvstep, ps, hps, hprod, heq⟩
    · exact Or.inl (witness_of_single (neg_eq_pm_one hs) hr hlt heq)
    · exact Or.inr ⟨v, hvstep, ps, hps, hprod, heq⟩

/-- Proactive reduction mechanism (`thm:reduction_mechanism`, Item 2, `mainthm.tex`): any
non-terminal regular position `w ∈ R_s` (`s ∈ {1, -1}`) has a legal move `Step w u` decomposing
into a sum of strictly smaller regular positions of product parity `-s`. -/
theorem thm_reduction_mechanism_proactive {s : ℤ} {w : Board}
    (hs : s = 1 ∨ s = -1) (hw : InRegular s w) (hne : Nonempty (LegalMove w)) :
    ∃ u : Board, Step w u ∧
      ∃ ps : List (ℤ × Board),
        (∀ p ∈ ps, (p.1 = 1 ∨ p.1 = -1) ∧ InRegular p.1 p.2 ∧
          emptyCount p.2 < emptyCount w) ∧
        (ps.map Prod.fst).prod = -s ∧
        (treblecrossGame u).Equiv (sumGame (ps.map Prod.snd)) := by
  rw [inRegular_iff] at hw
  rcases hw with hR0 | hR1 | hRStar
  · obtain ⟨a, rfl, _⟩ := (inR0_iff s w).mp hR0
    obtain ⟨m⟩ := hne
    have ha1 : 1 ≤ a := by
      have hm := m.1.2
      simp only [emptyBoard_length] at hm
      omega
    obtain ⟨u, hustep, hreg⟩ := lem_R0_reduce hR0 ha1
    have huReg : InRegular (-s) u := hreg.elim inRegular_of_inR1 inRegular_of_inRStar
    exact ⟨u, hustep, witness_of_single (neg_eq_pm_one hs) huReg
      (emptyCount_lt_of_step hustep) (PGame.Equiv.refl _)⟩
  · obtain ⟨a, b, rfl, _⟩ := (inR1_iff s w).mp hR1
    obtain ⟨m⟩ := hne
    have hab : 1 ≤ a ∨ 1 ≤ b := by
      by_contra hnone
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0 hb0
      have hm : m.1.1 = 0 := by
        have hlt := m.1.2
        simp only [singleX_length, Nat.zero_add] at hlt
        omega
      have h0 : (singleX 0 0)[0] = false := by
        simpa [hm] using m.2.1
      cases h0
    rcases hab with ha1 | hb1
    · obtain ⟨v₁, v₂, s₁, s₂, hs1, hs2, hv1, hv2, hprod, hc1, hc2, heq⟩ :=
        lem_R1_reduce_left hs hR1 (by omega : (a - 1) + 0 + 1 = a) rfl
      refine ⟨betweenX (a - 1) 0 b, step_singleX_left (by omega), ?_⟩
      rw [emptyCount_singleX]
      exact witness_of_pair hs1 hs2 hv1 hv2 hc1 hc2 hprod heq
    · obtain ⟨v₁, v₂, s₁, s₂, hs1, hs2, hv1, hv2, hprod, hc1, hc2, heq⟩ :=
        lem_R1_reduce hs hR1 (by omega : 0 + (b - 1) + 1 = b) rfl
      refine ⟨betweenX a 0 (b - 1), step_singleX_right (by omega), ?_⟩
      rw [emptyCount_singleX]
      exact witness_of_pair hs1 hs2 hv1 hv2 hc1 hc2 hprod heq
  · obtain ⟨u, hustep, r, hr, hlt, heq⟩ := lem_Rs_proactive hRStar
    exact ⟨u, hustep, witness_of_single (neg_eq_pm_one hs) hr hlt heq⟩

/-- Combined universal reduction mechanism (`thm:reduction_mechanism`, `mainthm.tex`,
sharpened for near-terminal positions in $R_{-1}$). -/
theorem thm_reduction_mechanism :
    (∀ s : ℤ, ∀ w w' : Board, (s = 1 ∨ s = -1) → InRegular s w → Step w w' →
      (∃ ps : List (ℤ × Board),
        (∀ p ∈ ps, (p.1 = 1 ∨ p.1 = -1) ∧ InRegular p.1 p.2 ∧
          emptyCount p.2 < emptyCount w) ∧
        (ps.map Prod.fst).prod = -s ∧
        (treblecrossGame w').Equiv (sumGame (ps.map Prod.snd))) ∨
      (∃ v : Board, Step w' v ∧
        ∃ ps : List (ℤ × Board),
          (∀ p ∈ ps, (p.1 = 1 ∨ p.1 = -1) ∧ InRegular p.1 p.2 ∧
            emptyCount p.2 < emptyCount w) ∧
          (ps.map Prod.fst).prod = s ∧
          (treblecrossGame v).Equiv (sumGame (ps.map Prod.snd)))) ∧
    (∀ s : ℤ, ∀ w : Board, (s = 1 ∨ s = -1) → InRegular s w → Nonempty (LegalMove w) →
      ∃ u : Board, Step w u ∧
        ∃ ps : List (ℤ × Board),
          (∀ p ∈ ps, (p.1 = 1 ∨ p.1 = -1) ∧ InRegular p.1 p.2 ∧
            emptyCount p.2 < emptyCount w) ∧
          (ps.map Prod.fst).prod = -s ∧
          (treblecrossGame u).Equiv (sumGame (ps.map Prod.snd))) :=
  ⟨fun _ _ _ hs hw hstep ↦ thm_reduction_mechanism_reactive hs hw hstep,
   fun _ _ hs hw hne ↦ thm_reduction_mechanism_proactive hs hw hne⟩

/-! ### 3. Non-Terminality of $R_{-1}$ and the Main Sprague–Grundy Theorems -/

/-- Every regular position of parity `-1` is non-terminal (`Nonempty (LegalMove w)`). -/
theorem nonempty_legalMove_of_inRegular_neg_one {w : Board} (hw : InRegular (-1) w) :
    Nonempty (LegalMove w) := by
  rw [inRegular_iff] at hw
  rcases hw with hR0 | hR1 | hRStar
  · obtain ⟨a, rfl, ha⟩ := (inR0_iff (-1) w).mp hR0
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [Nat.cast_zero] at ha
      rw [chi1_zero_eq_one] at ha
      cases ha
    obtain ⟨m, _⟩ := (step_iff _ _).mp
      (step_emptyBoard (a₁ := 0) (a₂ := a - 1) (a := a) (by omega))
    exact ⟨m⟩
  · obtain ⟨a, b, rfl, hab⟩ := (inR1_iff (-1) w).mp hR1
    have habne : 1 ≤ a ∨ 1 ≤ b := by
      by_contra hnone
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0 hb0
      rw [Nat.cast_zero] at hab
      rw [chi2_zero_mul_zero] at hab
      cases hab
    rcases habne with ha1 | hb1
    · obtain ⟨m, _⟩ := (step_iff _ _).mp
        (step_singleX_left (a₁ := a - 1) (a₂ := 0) (a := a) (b := b) (by omega))
      exact ⟨m⟩
    · obtain ⟨m, _⟩ := (step_iff _ _).mp
        (step_singleX_right (a := a) (b₁ := 0) (b₂ := b - 1) (b := b) (by omega))
      exact ⟨m⟩
  · obtain ⟨u, hustep, _⟩ := lem_Rs_proactive hRStar
    obtain ⟨m, _⟩ := (step_iff w u).mp hustep
    exact ⟨m⟩

/-- **Main Structural Theorem** (`thm:main_SG`, `mainthm.tex:381-414`): every regular
position `w ∈ R_s` (`s ∈ {1, -1}`) has Sprague–Grundy value `0` when `s = 1` and `1` when
`s = -1`. -/
theorem thm_main_SG {s : ℤ} {w : Board} (hs : s = 1 ∨ s = -1) (hw : InRegular s w) :
    sgValue w = if s = 1 then 0 else 1 := by
  have hind : ∀ n : ℕ, ∀ {s : ℤ} {w : Board},
      emptyCount w = n → (s = 1 ∨ s = -1) → InRegular s w →
      sgValue w = if s = 1 then 0 else 1 := by
    intro n
    refine Nat.strongRecOn (motive := fun k ↦ ∀ {s : ℤ} {w : Board},
        emptyCount w = k → (s = 1 ∨ s = -1) → InRegular s w →
        sgValue w = if s = 1 then 0 else 1) n fun n ih s w hcnt hs hw ↦ ?_
    have hsum_val : ∀ {z : Board} {ps : List (ℤ × Board)},
        (∀ p ∈ ps, (p.1 = 1 ∨ p.1 = -1) ∧ InRegular p.1 p.2 ∧ emptyCount p.2 < emptyCount w) →
        (treblecrossGame z).Equiv (sumGame (ps.map Prod.snd)) →
        sgValue z = if (ps.map Prod.fst).prod = 1 then 0 else 1 := by
      intro z ps hps heq
      refine sgValue_eq_of_sumGame (fun p hp ↦ ?_) heq
      obtain ⟨hp1, hp2, hplt⟩ := hps p hp
      exact ⟨hp1, ih (emptyCount p.2) (by omega) rfl hp1 hp2⟩
    have h_all_moves : ∀ m : LegalMove w,
        sgValue (w.set m.1 true) ≠ if s = 1 then 0 else 1 := by
      intro m
      let w' := w.set m.1 true
      have hstep : Step w w' := (step_iff w w').mpr ⟨m, rfl⟩
      rcases thm_reduction_mechanism_reactive hs hw hstep with
          ⟨ps, hps, hprod, heq⟩ | ⟨v, hvstep, ps, hps, hprod, heq⟩
      · have hval := hsum_val hps heq
        rw [hprod] at hval
        rw [hval]
        rcases hs with rfl | rfl <;> decide
      · have hval := hsum_val hps heq
        rw [hprod] at hval
        obtain ⟨m', hm'⟩ := (step_iff w' v).mp hvstep
        rw [← hm'] at hval
        exact sgValue_ne_of_step hval
    rcases hs with rfl | rfl
    · exact sgValue_eq_zero_of_forall_step (by simpa using h_all_moves)
    · obtain ⟨u, hustep, ps, hps, hprod, heq⟩ := thm_reduction_mechanism_proactive
        (Or.inr rfl) hw (nonempty_legalMove_of_inRegular_neg_one hw)
      have hval := hsum_val hps heq
      rw [hprod] at hval
      obtain ⟨m, hm⟩ := (step_iff w u).mp hustep
      rw [← hm] at hval
      exact sgValue_eq_one_of_steps (by simpa using h_all_moves)
        ⟨m, by simpa using hval⟩
  exact hind (emptyCount w) rfl hs hw

/-- Sprague–Grundy value of an empty `1 × n` board `[n]` in terms of `chi1 (n : ZMod 10)`
(`thm:main_SG`, `mainthm.tex`). -/
theorem thm_main_SG_chi1 (n : ℕ) :
    sgValue (emptyBoard n) = if chi1 (n : ZMod 10) = 1 then 0 else 1 :=
  thm_main_SG (chi1_eq_one_or_neg_one (n : ZMod 10))
    (inRegular_of_inR0 ((inR0_iff _ _).mpr ⟨n, rfl, rfl⟩))

/-- Weak solution for Inverse Treblecross (`thm:main_SG`, `mainthm.tex`, and Section 1
`intro.tex`, `thm:intro`): an empty `1 × n` board has Sprague–Grundy value `0` iff
`n % 10 ∈ {0, 2, 3, 6, 9}`, and Sprague–Grundy value `1` iff `n % 10 ∈ {1, 4, 5, 7, 8}`. -/
theorem thm_main_SG_emptyBoard (n : ℕ) :
    (sgValue (emptyBoard n) = 0 ↔
      n % 10 = 0 ∨ n % 10 = 2 ∨ n % 10 = 3 ∨ n % 10 = 6 ∨ n % 10 = 9) ∧
    (sgValue (emptyBoard n) = 1 ↔
      n % 10 = 1 ∨ n % 10 = 4 ∨ n % 10 = 5 ∨ n % 10 = 7 ∨ n % 10 = 8) := by
  have hval := thm_main_SG_chi1 n
  have h0 : sgValue (emptyBoard n) = 0 ↔ chi1 (n : ZMod 10) = 1 := by
    rw [hval]
    split_ifs with h <;> simp [h]
  have h1 : sgValue (emptyBoard n) = 1 ↔ chi1 (n : ZMod 10) = -1 := by
    rw [hval]
    rcases chi1_eq_one_or_neg_one (n : ZMod 10) with hc | hc <;> simp [hc]
  exact ⟨h0.trans (chi1_eq_one_iff_mod n), h1.trans (chi1_eq_neg_one_iff_mod n)⟩

/-- **Main Theorem** (`intro.tex`, Section 1, `thm:intro`): an empty board `[n]` has
Sprague–Grundy value `0` (equivalently, second-player win
`(treblecrossGame (emptyBoard n)).Equiv 0`) if and only if `n ≡ 0, 2, 3, 6, 9 (mod 10)`, and has
Sprague–Grundy value `1` if and only if `n ≡ 1, 4, 5, 7, 8 (mod 10)`. -/
theorem intro_main_theorem (n : ℕ) :
    (sgValue (emptyBoard n) = 0 ↔
      n % 10 = 0 ∨ n % 10 = 2 ∨ n % 10 = 3 ∨ n % 10 = 6 ∨ n % 10 = 9) ∧
    ((treblecrossGame (emptyBoard n)).Equiv 0 ↔
      n % 10 = 0 ∨ n % 10 = 2 ∨ n % 10 = 3 ∨ n % 10 = 6 ∨ n % 10 = 9) ∧
    (sgValue (emptyBoard n) = 1 ↔
      n % 10 = 1 ∨ n % 10 = 4 ∨ n % 10 = 5 ∨ n % 10 = 7 ∨ n % 10 = 8) :=
  ⟨(thm_main_SG_emptyBoard n).1,
   (sgValue_eq_zero_iff_equiv_zero (emptyBoard n)).symm.trans (thm_main_SG_emptyBoard n).1,
   (thm_main_SG_emptyBoard n).2⟩

end Papers.arxiv_2604_16759
