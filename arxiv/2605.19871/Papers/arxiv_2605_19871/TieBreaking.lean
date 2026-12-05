module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiechen Zhang, "Threshold Rules for the
   Classical Prophet Inequality", arXiv:2605.19871, https://arxiv.org/abs/2605.19871. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19871.Decomposition
public import Papers.arxiv_2605_19871.DeterministicThresholds
public import Papers.arxiv_2605_19871.RandomImplementations
public import Papers.arxiv_2605_19871.TailDominance
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Infinitesimal Tie-Breaking & Concrete Witness (`arXiv:2605.19871`, Section 1 & Appendix A)

Formalizes the general tie-breaking extension via independent infinitesimal perturbations
(Section 1, line 48; Appendix A, lines 464–471) together with an explicit concrete two-item
$\mathrm{Uniform}(0, 1)$ prophet instance verifying non-vacuity from Jiechen Zhang, *Threshold
Rules for the Classical Prophet Inequality* (`arXiv:2605.19871`):

* `lexStrictLt`, `lexLe`, `lexMax2`, `lexMaxPair`, `tieBrokenPrefixMax`: lexicographic tie-breaking
  order on `(value, perturbation) : ℝ × ℝ`.
* `tieBrokenStopIndicator`, `tieBrokenThresholdAlg`: stopping rule breaking ties lexicographically
  while paying the original unperturbed value $X_i$ (Appendix A, line 471).
* `tieBroken_pointwise_tail_dominance`, `tieBroken_sampleMax_prophet_ineq`: unconditional
  pointwise tail dominance $\mathbb{P}(\mathsf{ALG} > z) \ge \frac{1}{2}\mathbb{P}(\mathsf{M} > z)$
  and $1/2$ prophet inequality $\mathbb{E}[\mathsf{ALG}] \ge \frac{1}{2}\mathbb{E}[\mathsf{M}]$
  for arbitrary distributions (including distributions with point masses) under independent
  atomless tie-breakers.
* `uniformZeroOneMeasure`, `concreteTwoItemMeasure`, `concreteTwoItemX`,
  `concrete_two_item_prophet_ineq`, `concrete_two_item_prophetMax_pos`: explicit concrete 2-item
  $\mathrm{Uniform}(0, 1)$ instance with strictly positive prophet expectation.

## Source correspondence

* `main.tex`:
  * Section 1 (line 48, independent infinitesimal tie-breaking perturbations) & Appendix A
    (lines 464–471):
    `lexStrictLt`, `lexLe`, `lexMaxPair`, `tieBrokenStopIndicator`, `tieBrokenThresholdAlg`,
    `tieBroken_pointwise_tail_dominance`, `tieBroken_sampleMax_prophet_ineq`.

## Formalization Notes

* None.
-/

@[expose] public section

namespace Papers.arxiv_2605_19871

open MeasureTheory ProbabilityTheory Finset

noncomputable section

section LexOrder

/-- Strict lexicographic order on `(value, tieBreaker) : ℝ × ℝ` (Appendix A, line 471). -/
def lexStrictLt (a b : ℝ × ℝ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

/-- Weak lexicographic order on `(value, tieBreaker) : ℝ × ℝ` (Appendix A, line 471). -/
def lexLe (a b : ℝ × ℝ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

/-- Lexicographic maximum of two `(value, tieBreaker)` pairs. -/
def lexMax2 (a b : ℝ × ℝ) : ℝ × ℝ :=
  if a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2) then b else a

theorem lexStrictLt_iff (a b : ℝ × ℝ) :
    lexStrictLt a b ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2) :=
  Iff.rfl

theorem lexLe_iff (a b : ℝ × ℝ) :
    lexLe a b ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2) :=
  Iff.rfl

theorem lexMax2_def (a b : ℝ × ℝ) :
    lexMax2 a b = if a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2) then b else a :=
  rfl

theorem lexStrictLt_irrefl (a : ℝ × ℝ) : ¬ lexStrictLt a a := by
  rintro (hlt | ⟨_, hlt⟩) <;> exact lt_irrefl _ hlt

theorem lexStrictLt_asymm {a b : ℝ × ℝ} (h : lexStrictLt a b) : ¬ lexStrictLt b a := by
  rintro (h1 | ⟨heq1, h1⟩)
  · rcases h with h2 | ⟨heq2, _⟩
    · exact lt_asymm h1 h2
    · rw [heq2] at h1
      exact lt_irrefl _ h1
  · rcases h with h2 | ⟨_, h2⟩
    · rw [heq1] at h2
      exact lt_irrefl _ h2
    · exact lt_asymm h1 h2

theorem lexStrictLt_not_lexLe {a b : ℝ × ℝ} (hlt : lexStrictLt b a) (hle : lexLe a b) : False := by
  rcases hlt with h1 | ⟨e1, h1⟩ <;> rcases hle with h2 | ⟨e2, h2⟩
  · exact lt_asymm h1 h2
  · rw [e2] at h1
    exact lt_irrefl _ h1
  · rw [e1] at h2
    exact lt_irrefl _ h2
  · exact not_lt.mpr h2 h1

theorem lexLe_of_lexStrictLt {a b : ℝ × ℝ} (h : lexStrictLt a b) : lexLe a b := by
  rcases h with hlt | ⟨heq, hlt⟩
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, le_of_lt hlt⟩

theorem not_lexStrictLt_iff_lexLe (a b : ℝ × ℝ) : ¬ lexStrictLt b a ↔ lexLe a b := by
  constructor
  · intro hnot
    rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, le_of_not_gt fun hgt2 ↦ hnot (Or.inr ⟨heq.symm, hgt2⟩)⟩
    · exact absurd (Or.inl hgt) hnot
  · intro hle hlt
    exact lexStrictLt_not_lexLe hlt hle

theorem lexLe_trans {a b c : ℝ × ℝ} (hab : lexLe a b) (hbc : lexLe b c) : lexLe a c := by
  rcases hab with h1 | ⟨e1, h1⟩ <;> rcases hbc with h2 | ⟨e2, h2⟩
  · exact Or.inl (lt_trans h1 h2)
  · rw [e2] at h1
    exact Or.inl h1
  · rw [← e1] at h2
    exact Or.inl h2
  · exact Or.inr ⟨e1.trans e2, le_trans h1 h2⟩

theorem lexStrictLt_of_lexLe_of_lexStrictLt {a b c : ℝ × ℝ}
    (hab : lexLe a b) (hbc : lexStrictLt b c) : lexStrictLt a c := by
  rcases hab with h1 | ⟨e1, h1⟩ <;> rcases hbc with h2 | ⟨e2, h2⟩
  · exact Or.inl (lt_trans h1 h2)
  · rw [e2] at h1
    exact Or.inl h1
  · rw [← e1] at h2
    exact Or.inl h2
  · exact Or.inr ⟨e1.trans e2, lt_of_le_of_lt h1 h2⟩

theorem lexLe_total (a b : ℝ × ℝ) : lexLe a b ∨ lexLe b a := by
  rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases le_total a.2 b.2 with hle | hge
    · exact Or.inl (Or.inr ⟨heq, hle⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, hge⟩)
  · exact Or.inr (Or.inl hgt)

theorem lexLe_antisymm {a b : ℝ × ℝ} (hab : lexLe a b) (hba : lexLe b a) : a = b := by
  rcases hab with h1 | ⟨e1, h1⟩ <;> rcases hba with h2 | ⟨e2, h2⟩
  · exact absurd h1 (lt_asymm h2)
  · rw [e2] at h1
    exact absurd h1 (lt_irrefl _)
  · rw [e1] at h2
    exact absurd h2 (lt_irrefl _)
  · exact Prod.ext e1 (le_antisymm h1 h2)

theorem lexMax2_fst (a b : ℝ × ℝ) : (lexMax2 a b).1 = max a.1 b.1 := by
  rw [lexMax2_def]
  split_ifs with h
  · rcases h with hlt | ⟨heq, _⟩
    · exact (max_eq_right (le_of_lt hlt)).symm
    · rw [heq, max_self]
  · have hba : lexLe b a :=
      (not_lexStrictLt_iff_lexLe b a).mp fun hlt ↦ h (lexLe_of_lexStrictLt hlt)
    rcases hba with hlt | ⟨heq, _⟩
    · exact (max_eq_left (le_of_lt hlt)).symm
    · rw [heq, max_self]

theorem left_lexLe_lexMax2 (a b : ℝ × ℝ) : lexLe a (lexMax2 a b) := by
  rw [lexMax2_def]
  split_ifs with h
  · exact h
  · exact Or.inr ⟨rfl, le_rfl⟩

theorem right_lexLe_lexMax2 (a b : ℝ × ℝ) : lexLe b (lexMax2 a b) := by
  rw [lexMax2_def]
  split_ifs with h
  · exact Or.inr ⟨rfl, le_rfl⟩
  · exact (not_lexStrictLt_iff_lexLe b a).mp fun hlt ↦ h (lexLe_of_lexStrictLt hlt)

theorem lexMax2_le_iff (a b c : ℝ × ℝ) : lexLe (lexMax2 a b) c ↔ lexLe a c ∧ lexLe b c := by
  constructor
  · intro h
    exact ⟨lexLe_trans (left_lexLe_lexMax2 a b) h, lexLe_trans (right_lexLe_lexMax2 a b) h⟩
  · rintro ⟨ha, hb⟩
    rw [lexMax2_def]
    split_ifs <;> assumption

theorem lexMax2_comm (a b : ℝ × ℝ) : lexMax2 a b = lexMax2 b a :=
  lexLe_antisymm
    ((lexMax2_le_iff a b _).mpr ⟨right_lexLe_lexMax2 b a, left_lexLe_lexMax2 b a⟩)
    ((lexMax2_le_iff b a _).mpr ⟨right_lexLe_lexMax2 a b, left_lexLe_lexMax2 a b⟩)

theorem lexMax2_assoc (a b c : ℝ × ℝ) : lexMax2 (lexMax2 a b) c = lexMax2 a (lexMax2 b c) := by
  refine lexLe_antisymm ?_ ?_
  · rw [lexMax2_le_iff, lexMax2_le_iff]
    exact ⟨⟨left_lexLe_lexMax2 a _,
      lexLe_trans (left_lexLe_lexMax2 b c) (right_lexLe_lexMax2 a _)⟩,
      lexLe_trans (right_lexLe_lexMax2 b c) (right_lexLe_lexMax2 a _)⟩
  · rw [lexMax2_le_iff, lexMax2_le_iff]
    exact ⟨lexLe_trans (left_lexLe_lexMax2 a b) (left_lexLe_lexMax2 _ c),
      ⟨lexLe_trans (right_lexLe_lexMax2 a b) (left_lexLe_lexMax2 _ c), right_lexLe_lexMax2 _ c⟩⟩

instance : Std.Commutative lexMax2 := ⟨lexMax2_comm⟩
instance : Std.Associative lexMax2 := ⟨lexMax2_assoc⟩

end LexOrder

section TieBrokenDefinitions

/-- Tie-broken stopping indicator $I_i^{\mathrm{tie}}$ stopping at the first index $i$ where
$(X_i, U_i) >_{\mathrm{lex}} (\tau, V)$ (Section 1 line 48; Appendix A line 471). -/
def tieBrokenStopIndicator {Ω : Type*} {n : ℕ} (X U : Fin n → Ω → ℝ) (τ V : Ω → ℝ)
    (i : Fin n) (ω : Ω) : ℝ :=
  Set.indicator
    {ω' | lexStrictLt (τ ω', V ω') (X i ω', U i ω') ∧
      ∀ j < i, lexLe (X j ω', U j ω') (τ ω', V ω')}
    (fun _ ↦ (1 : ℝ)) ω

/-- Tie-broken threshold algorithm collecting the original unperturbed payoff $X_i$ at the
tie-broken stopping index (Appendix A, line 471). -/
def tieBrokenThresholdAlg {Ω : Type*} {n : ℕ} (X U : Fin n → Ω → ℝ) (τ V : Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i : Fin n, X i ω * tieBrokenStopIndicator X U τ V i ω

/-- Lexicographic maximum pair $\max^{\mathrm{lex}}_i (X_i, U_i)$ over $i \in \{0, \dots, n-1\}$,
with empty maximum $(0, 0)$. -/
def lexMaxPair {Ω : Type*} {n : ℕ} (X U : Fin n → Ω → ℝ) (ω : Ω) : ℝ × ℝ :=
  Finset.fold lexMax2 (0, 0) (fun i ↦ (X i ω, U i ω)) Finset.univ

/-- Tie-broken prefix maximum $\max^{\mathrm{lex}}_{j < i} (X_j, U_j)$, with empty maximum $(0, 0)$.
-/
def tieBrokenPrefixMax {Ω : Type*} {n : ℕ} (X U : Fin n → Ω → ℝ) (i : Fin n) (ω : Ω) : ℝ × ℝ :=
  Finset.fold lexMax2 (0, 0) (fun j ↦ (X j ω, U j ω)) (Finset.Iio i)

theorem tieBrokenStopIndicator_def {Ω : Type*} {n : ℕ} (X U : Fin n → Ω → ℝ) (τ V : Ω → ℝ)
    (i : Fin n) (ω : Ω) :
    tieBrokenStopIndicator X U τ V i ω =
      Set.indicator
        {ω' | lexStrictLt (τ ω', V ω') (X i ω', U i ω') ∧
          ∀ j < i, lexLe (X j ω', U j ω') (τ ω', V ω')}
        (fun _ ↦ (1 : ℝ)) ω :=
  rfl

theorem tieBrokenThresholdAlg_def {Ω : Type*} {n : ℕ} (X U : Fin n → Ω → ℝ) (τ V : Ω → ℝ) (ω : Ω) :
    tieBrokenThresholdAlg X U τ V ω =
      ∑ i : Fin n, X i ω * tieBrokenStopIndicator X U τ V i ω :=
  rfl

theorem lexMaxPair_def {Ω : Type*} {n : ℕ} (X U : Fin n → Ω → ℝ) (ω : Ω) :
    lexMaxPair X U ω = Finset.fold lexMax2 (0, 0) (fun i ↦ (X i ω, U i ω)) Finset.univ :=
  rfl

theorem tieBrokenPrefixMax_def {Ω : Type*} {n : ℕ} (X U : Fin n → Ω → ℝ) (i : Fin n) (ω : Ω) :
    tieBrokenPrefixMax X U i ω =
      Finset.fold lexMax2 (0, 0) (fun j ↦ (X j ω, U j ω)) (Finset.Iio i) :=
  rfl

theorem lexMaxPair_fst {Ω : Type*} {n : ℕ} (X U : Fin n → Ω → ℝ) (ω : Ω) :
    (lexMaxPair X U ω).1 = prophetMax X ω := by
  simp_rw [lexMaxPair_def, prophetMax_def]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, Finset.fold_insert ha, lexMax2_fst, ih]

theorem lexMaxPair_snd_nonneg {Ω : Type*} {n : ℕ} (ω : Ω) {X U : Fin n → Ω → ℝ}
    (hU_nn : ∀ i, 0 ≤ U i ω) :
    0 ≤ (lexMaxPair X U ω).2 := by
  rw [lexMaxPair_def]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, lexMax2_def]
    split_ifs
    · exact ih
    · exact hU_nn a

theorem le_lexMaxPair {Ω : Type*} {n : ℕ} (X U : Fin n → Ω → ℝ) (i : Fin n) (ω : Ω) :
    lexLe (X i ω, U i ω) (lexMaxPair X U ω) := by
  rw [lexMaxPair_def]
  have hi : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
  revert hi
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty =>
    intro hi
    simp at hi
  | insert a s ha ih =>
    intro hi
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact left_lexLe_lexMax2 _ _
    · exact lexLe_trans (ih his) (right_lexLe_lexMax2 _ _)

theorem le_tieBrokenPrefixMax {Ω : Type*} {n : ℕ} (X U : Fin n → Ω → ℝ) {j i : Fin n}
    (hji : j < i) (ω : Ω) : lexLe (X j ω, U j ω) (tieBrokenPrefixMax X U i ω) := by
  rw [tieBrokenPrefixMax_def]
  have hj : j ∈ Finset.Iio i := Finset.mem_Iio.mpr hji
  revert hj
  induction (Finset.Iio i) using Finset.induction_on with
  | empty =>
    intro hj
    simp at hj
  | insert a s ha ih =>
    intro hj
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · exact left_lexLe_lexMax2 _ _
    · exact lexLe_trans (ih hjs) (right_lexLe_lexMax2 _ _)

theorem tieBrokenPrefixMax_le_lexMaxPair {Ω : Type*} {n : ℕ} (ω : Ω) {X U : Fin n → Ω → ℝ}
    (hX_nn : ∀ k, 0 ≤ X k ω) (hU_nn : ∀ k, 0 ≤ U k ω) (i : Fin n) :
    lexLe (tieBrokenPrefixMax X U i ω) (lexMaxPair X U ω) := by
  rw [tieBrokenPrefixMax_def]
  induction (Finset.Iio i) using Finset.induction_on with
  | empty =>
    simp only [Finset.fold_empty]
    have h0_le : lexLe (0, 0) (X i ω, U i ω) := by
      rcases lt_or_eq_of_le (hX_nn i) with hpos | heq
      · exact Or.inl hpos
      · exact Or.inr ⟨heq, hU_nn i⟩
    exact lexLe_trans h0_le (le_lexMaxPair X U i ω)
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, lexMax2_le_iff]
    exact ⟨le_lexMaxPair X U a ω, ih⟩

theorem tieBrokenThresholdAlg_le_prophetMax {Ω : Type*} {n : ℕ} (X U : Fin n → Ω → ℝ)
    (τ V : Ω → ℝ) (ω : Ω) :
    tieBrokenThresholdAlg X U τ V ω ≤ prophetMax X ω := by
  rw [tieBrokenThresholdAlg_def]
  have hsum : (∑ i : Fin n, tieBrokenStopIndicator X U τ V i ω) ≤ 1 := by
    by_cases hex : ∃ i : Fin n, tieBrokenStopIndicator X U τ V i ω ≠ 0
    · rcases hex with ⟨i₀, hi₀⟩
      have hi₀_mem : lexStrictLt (τ ω, V ω) (X i₀ ω, U i₀ ω) ∧
          ∀ j < i₀, lexLe (X j ω, U j ω) (τ ω, V ω) := by
        rw [tieBrokenStopIndicator_def] at hi₀
        by_contra hnot
        exact hi₀ (Set.indicator_of_notMem hnot _)
      have hother : ∀ j : Fin n, j ≠ i₀ → tieBrokenStopIndicator X U τ V j ω = 0 := by
        intro j hjne
        rw [tieBrokenStopIndicator_def]
        refine Set.indicator_of_notMem (fun h ↦ ?_) _
        rcases lt_or_gt_of_ne hjne with hlt | hgt
        · exact lexStrictLt_not_lexLe h.1 (hi₀_mem.2 j hlt)
        · exact lexStrictLt_not_lexLe hi₀_mem.1 (h.2 i₀ hgt)
      rw [Finset.sum_eq_single i₀
        (fun j _ hjne ↦ hother j hjne)
        (fun h ↦ absurd (Finset.mem_univ i₀) h)]
      rw [tieBrokenStopIndicator_def,
        Set.indicator_of_mem
          (show ω ∈ {ω' | lexStrictLt (τ ω', V ω') (X i₀ ω', U i₀ ω') ∧
            ∀ j < i₀, lexLe (X j ω', U j ω') (τ ω', V ω')} from hi₀_mem)]
    · push Not at hex
      simp [hex]
  calc ∑ i : Fin n, X i ω * tieBrokenStopIndicator X U τ V i ω
      ≤ ∑ i : Fin n, prophetMax X ω * tieBrokenStopIndicator X U τ V i ω := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hnn : 0 ≤ tieBrokenStopIndicator X U τ V i ω := by
          rw [tieBrokenStopIndicator_def]
          exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
        exact mul_le_mul_of_nonneg_right (le_prophetMax X i ω) hnn
    _ = prophetMax X ω * ∑ i : Fin n, tieBrokenStopIndicator X U τ V i ω := by
        rw [← Finset.mul_sum]
    _ ≤ prophetMax X ω * 1 :=
        mul_le_mul_of_nonneg_left hsum (prophetMax_nonneg X ω)
    _ = prophetMax X ω := mul_one _

theorem tieBrokenThresholdAlg_nonneg {Ω : Type*} {n : ℕ} {X U : Fin n → Ω → ℝ}
    (hX_nn : ∀ k ω, 0 ≤ X k ω) (τ V : Ω → ℝ) (ω : Ω) :
    0 ≤ tieBrokenThresholdAlg X U τ V ω := by
  rw [tieBrokenThresholdAlg_def]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hX_nn i ω) ?_
  rw [tieBrokenStopIndicator_def]
  exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

end TieBrokenDefinitions

section TieBreakingHelpers

private lemma measurable_lexMax2 : Measurable (Function.uncurry lexMax2) := by
  have h1 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.1.1) := measurable_fst.comp measurable_fst
  have h2 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.2.1) := measurable_fst.comp measurable_snd
  have h3 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.1.2) := measurable_snd.comp measurable_fst
  have h4 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.2.2) := measurable_snd.comp measurable_snd
  have hcond : MeasurableSet
      {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 < p.2.1 ∨ (p.1.1 = p.2.1 ∧ p.1.2 ≤ p.2.2)} :=
    (measurableSet_lt h1 h2).union ((measurableSet_eq_fun h1 h2).inter (measurableSet_le h3 h4))
  exact measurable_snd.piecewise hcond measurable_fst

private lemma measurable_lexMaxPair {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X U : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i)) (hU_meas : ∀ i, Measurable (U i)) :
    Measurable (lexMaxPair X U) := by
  have hdef : lexMaxPair X U =
      fun ω ↦ Finset.fold lexMax2 (0, 0) (fun i ↦ (X i ω, U i ω)) Finset.univ :=
    funext (lexMaxPair_def X U)
  rw [hdef]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp [measurable_const]
  | insert a s ha ih =>
    simp_rw [Finset.fold_insert ha]
    exact measurable_lexMax2.comp (((hX_meas a).prodMk (hU_meas a)).prodMk ih)

private lemma measurable_tieBrokenPrefixMax {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X U : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i)) (hU_meas : ∀ i, Measurable (U i))
    (i : Fin n) : Measurable (tieBrokenPrefixMax X U i) := by
  have hdef : tieBrokenPrefixMax X U i =
      fun ω ↦ Finset.fold lexMax2 (0, 0) (fun j ↦ (X j ω, U j ω)) (Finset.Iio i) :=
    funext (tieBrokenPrefixMax_def X U i)
  rw [hdef]
  induction (Finset.Iio i) using Finset.induction_on with
  | empty => simp [measurable_const]
  | insert a s ha ih =>
    simp_rw [Finset.fold_insert ha]
    exact measurable_lexMax2.comp (((hX_meas a).prodMk (hU_meas a)).prodMk ih)

private lemma measurable_tieBrokenStopIndicator {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X U : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i)) (hU_meas : ∀ i, Measurable (U i))
    {τ V : Ω → ℝ} (hτ_meas : Measurable τ) (hV_meas : Measurable V) (i : Fin n) :
    Measurable (tieBrokenStopIndicator X U τ V i) := by
  have hdef : tieBrokenStopIndicator X U τ V i =
      Set.indicator
        {ω' | lexStrictLt (τ ω', V ω') (X i ω', U i ω') ∧
          ∀ j < i, lexLe (X j ω', U j ω') (τ ω', V ω')}
        (fun _ ↦ (1 : ℝ)) :=
    funext (tieBrokenStopIndicator_def X U τ V i)
  rw [hdef]
  refine measurable_const.indicator ?_
  have h1 : MeasurableSet {ω' : Ω | lexStrictLt (τ ω', V ω') (X i ω', U i ω')} :=
    (measurableSet_lt hτ_meas (hX_meas i)).union
      ((measurableSet_eq_fun hτ_meas (hX_meas i)).inter (measurableSet_lt hV_meas (hU_meas i)))
  have h2 : MeasurableSet {ω' : Ω | ∀ j < i, lexLe (X j ω', U j ω') (τ ω', V ω')} := by
    have heq : {ω' : Ω | ∀ j < i, lexLe (X j ω', U j ω') (τ ω', V ω')} =
        ⋂ j ∈ Finset.Iio i, {ω' : Ω | lexLe (X j ω', U j ω') (τ ω', V ω')} := by
      ext ω'
      simp
    rw [heq]
    refine Finset.measurableSet_biInter _ fun j _ ↦ ?_
    exact (measurableSet_lt (hX_meas j) hτ_meas).union
      ((measurableSet_eq_fun (hX_meas j) hτ_meas).inter (measurableSet_le (hU_meas j) hV_meas))
  exact h1.inter h2

private lemma measurable_tieBrokenThresholdAlg {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X U : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i)) (hU_meas : ∀ i, Measurable (U i))
    {τ V : Ω → ℝ} (hτ_meas : Measurable τ) (hV_meas : Measurable V) :
    Measurable (tieBrokenThresholdAlg X U τ V) := by
  have hdef : tieBrokenThresholdAlg X U τ V =
      fun ω ↦ ∑ i : Fin n, X i ω * tieBrokenStopIndicator X U τ V i ω :=
    funext (tieBrokenThresholdAlg_def X U τ V)
  rw [hdef]
  exact Finset.measurable_sum _ fun i _ ↦
    (hX_meas i).mul (measurable_tieBrokenStopIndicator hX_meas hU_meas hτ_meas hV_meas i)

private lemma integrable_tieBrokenThresholdAlg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X U : Fin n → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_nn : ∀ i ω, 0 ≤ X i ω)
    (hX_int : ∀ i, Integrable (X i) P) (hU_meas : ∀ i, Measurable (U i))
    {τ V : Ω → ℝ} (hτ_meas : Measurable τ) (hV_meas : Measurable V) :
    Integrable (tieBrokenThresholdAlg X U τ V) P := by
  refine (integrable_prophetMax hX_meas hX_nn hX_int).mono'
    (measurable_tieBrokenThresholdAlg hX_meas hU_meas hτ_meas hV_meas).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (tieBrokenThresholdAlg_nonneg hX_nn τ V ω)]
  exact tieBrokenThresholdAlg_le_prophetMax X U τ V ω

private lemma lexMaxPair_eq_pair_of_nonneg {Ω : Type*} {n : ℕ} (hn : 0 < n) (ω : Ω)
    {X U : Fin n → Ω → ℝ} (hX_nn : ∀ i, 0 ≤ X i ω) (hU_nn : ∀ i, 0 ≤ U i ω) :
    ∃ i : Fin n, lexMaxPair X U ω = (X i ω, U i ω) := by
  rw [lexMaxPair_def]
  have hsub : ∀ s : Finset (Fin n), s.Nonempty →
      ∃ i ∈ s, Finset.fold lexMax2 (0, 0) (fun k ↦ (X k ω, U k ω)) s = (X i ω, U i ω) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro hs
      exact absurd hs Finset.not_nonempty_empty
    | insert a s ha ih =>
      intro _
      rw [Finset.fold_insert ha]
      rcases s.eq_empty_or_nonempty with rfl | hsne
      · simp only [Finset.fold_empty, lexMax2_def]
        refine ⟨a, Finset.mem_insert_self a ∅, ?_⟩
        split_ifs with hcond
        · rcases hcond with h1 | ⟨e1, h2⟩
          · exact absurd h1 (not_lt.mpr (hX_nn a))
          · exact Prod.ext e1.symm (le_antisymm (hU_nn a) h2)
        · rfl
      · rcases ih hsne with ⟨i, his, hfold⟩
        rw [hfold, lexMax2_def]
        split_ifs
        · exact ⟨i, Finset.mem_insert_of_mem his, rfl⟩
        · exact ⟨a, Finset.mem_insert_self a s, rfl⟩
  rcases hsub Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

/-- If `U, V : Ω → ℝ` are independent measurable random variables and `P.map V` has no atoms
(`NullSingletonClass (P.map V)`), then `P {ω | U ω = V ω} = 0`. -/
private lemma measure_eq_zero_of_indepFun_nullSingleton {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : Ω → ℝ}
    (hU_meas : Measurable U) (hV_meas : Measurable V)
    (hUV_indep : IndepFun U V P) [NullSingletonClass (P.map V)] :
    P {ω | U ω = V ω} = 0 := by
  have hpre : {ω : Ω | U ω = V ω} = (fun ω ↦ (U ω, V ω)) ⁻¹' {q : ℝ × ℝ | q.1 = q.2} := rfl
  have hdiag : MeasurableSet {q : ℝ × ℝ | q.1 = q.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  rw [hpre, ← Measure.map_apply (hU_meas.prodMk hV_meas) hdiag,
    (indepFun_iff_map_prod_eq_prod_map_map hU_meas.aemeasurable hV_meas.aemeasurable).mp hUV_indep,
    Measure.prod_apply hdiag]
  have hsec : ∀ x : ℝ, (P.map V) (Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 = q.2}) = 0 := by
    intro x
    have hset : Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 = q.2} = {x} := by
      ext y
      simp [eq_comm]
    rw [hset]
    exact measure_singleton x
  simp

/-- Coordinate-wise prefix swap on `Bool × Fin n → ℝ × ℝ`. -/
private def swapPrefixPairs {n : ℕ} (i : Fin n) (w : Bool × Fin n → ℝ × ℝ)
    (p : Bool × Fin n) : ℝ × ℝ :=
  if p.2 < i then w (!p.1, p.2) else w p

private lemma measurable_swapPrefixPairs {n : ℕ} (i : Fin n) :
    Measurable (swapPrefixPairs (n := n) i) := by
  refine measurable_pi_iff.mpr fun p ↦ ?_
  dsimp [swapPrefixPairs]
  split_ifs
  · exact measurable_pi_apply (!p.1, p.2)
  · exact measurable_pi_apply p

private lemma measurePreserving_swapPrefixPairs {n : ℕ} (μ : Fin n → Measure (ℝ × ℝ))
    [∀ k, IsProbabilityMeasure (μ k)] (i : Fin n) :
    MeasurePreserving (swapPrefixPairs (n := n) i)
      (Measure.pi (fun p : Bool × Fin n ↦ μ p.2))
      (Measure.pi (fun p : Bool × Fin n ↦ μ p.2)) := by
  refine ⟨measurable_swapPrefixPairs i, ?_⟩
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (measurable_swapPrefixPairs i) (MeasurableSet.univ_pi hs)]
  have hpre : swapPrefixPairs (n := n) i ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun p : Bool × Fin n ↦ if p.2 < i then s (!p.1, p.2) else s p) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h p
      by_cases hp : p.2 < i
      · have h' := h (!p.1, p.2)
        simpa [swapPrefixPairs, hp] using h'
      · have h' := h p
        simpa [swapPrefixPairs, hp] using h'
    · intro h p
      by_cases hp : p.2 < i
      · have h' := h (!p.1, p.2)
        simpa [swapPrefixPairs, hp] using h'
      · have h' := h p
        simpa [swapPrefixPairs, hp] using h'
  rw [hpre, Measure.pi_pi, Fintype.prod_prod_type, Fintype.prod_prod_type]
  simp only [Fintype.prod_bool]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  by_cases hk : k < i
  · simp [hk, mul_comm]
  · simp [hk]

/-- Full coordinate swap `(!p.1, p.2)` on `Bool × Fin n → ℝ × ℝ`. -/
private def swapAllPairs {n : ℕ} (w : Bool × Fin n → ℝ × ℝ) (p : Bool × Fin n) : ℝ × ℝ :=
  w (!p.1, p.2)

private lemma measurable_swapAllPairs {n : ℕ} : Measurable (swapAllPairs (n := n)) :=
  measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (!p.1, p.2)

private lemma measurePreserving_swapAllPairs {n : ℕ} (μ : Fin n → Measure (ℝ × ℝ))
    [∀ k, IsProbabilityMeasure (μ k)] :
    MeasurePreserving (swapAllPairs (n := n))
      (Measure.pi (fun p : Bool × Fin n ↦ μ p.2))
      (Measure.pi (fun p : Bool × Fin n ↦ μ p.2)) := by
  refine ⟨measurable_swapAllPairs, ?_⟩
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply measurable_swapAllPairs (MeasurableSet.univ_pi hs)]
  have hpre : swapAllPairs (n := n) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun p : Bool × Fin n ↦ s (!p.1, p.2)) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_univ_pi, swapAllPairs]
    exact ⟨fun h p ↦ by simpa using h (!p.1, p.2), fun h p ↦ by simpa using h (!p.1, p.2)⟩
  rw [hpre, Measure.pi_pi, Fintype.prod_prod_type, Fintype.prod_prod_type]
  simp only [Fintype.prod_bool]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ by simp [mul_comm]

private lemma lexStrictLt_lexMaxPair_iff {Ω : Type*} {n : ℕ} {X U : Fin n → Ω → ℝ}
    {τ V : Ω → ℝ} {ω : Ω} (hτ_nn : 0 ≤ τ ω) (hV_nn : 0 ≤ V ω) :
    lexStrictLt (τ ω, V ω) (lexMaxPair X U ω) ↔
      ∃ i : Fin n, lexStrictLt (τ ω, V ω) (X i ω, U i ω) := by
  constructor
  · intro hlt
    rw [lexMaxPair_def] at hlt
    revert hlt
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty =>
      intro hlt
      simp only [Finset.fold_empty] at hlt
      rcases hlt with h1 | ⟨_, h2⟩
      · exact absurd h1 (not_lt.mpr hτ_nn)
      · exact absurd h2 (not_lt.mpr hV_nn)
    | insert a s ha ih =>
      intro hlt
      rw [Finset.fold_insert ha, lexMax2_def] at hlt
      split_ifs at hlt
      · exact ih hlt
      · exact ⟨a, hlt⟩
  · rintro ⟨i, hi⟩
    have hle := le_lexMaxPair X U i ω
    rcases hi with h1 | ⟨e1, h1⟩ <;> rcases hle with h2 | ⟨e2, h2⟩
    · exact Or.inl (lt_trans h1 h2)
    · rw [e2] at h1
      exact Or.inl h1
    · rw [← e1] at h2
      exact Or.inl h2
    · exact Or.inr ⟨e1.trans e2, lt_of_lt_of_le h1 h2⟩

private lemma le_tieBrokenThresholdAlg_of_lexStrictLt {Ω : Type*} {n : ℕ} {X U : Fin n → Ω → ℝ}
    {τ V : Ω → ℝ} {ω : Ω} (hτ_nn : 0 ≤ τ ω) (hV_nn : 0 ≤ V ω)
    (hlt : lexStrictLt (τ ω, V ω) (lexMaxPair X U ω)) :
    τ ω ≤ tieBrokenThresholdAlg X U τ V ω := by
  classical
  have hex : ∃ i : Fin n, lexStrictLt (τ ω, V ω) (X i ω, U i ω) :=
    (lexStrictLt_lexMaxPair_iff hτ_nn hV_nn).mp hlt
  let S : Finset (Fin n) := Finset.univ.filter fun k ↦ lexStrictLt (τ ω, V ω) (X k ω, U k ω)
  have hSne : S.Nonempty := by
    rcases hex with ⟨k, hk⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let i₀ := S.min' hSne
  have hi₀_gt : lexStrictLt (τ ω, V ω) (X i₀ ω, U i₀ ω) :=
    (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
  have hprev : ∀ j < i₀, lexLe (X j ω, U j ω) (τ ω, V ω) := by
    intro j hji
    rw [← not_lexStrictLt_iff_lexLe]
    intro hgt
    exact not_lt.mpr
      (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩)) hji
  have hstop_i₀ : tieBrokenStopIndicator X U τ V i₀ ω = 1 := by
    rw [tieBrokenStopIndicator_def]
    exact Set.indicator_of_mem
      (show ω ∈ {ω' | lexStrictLt (τ ω', V ω') (X i₀ ω', U i₀ ω') ∧
        ∀ j < i₀, lexLe (X j ω', U j ω') (τ ω', V ω')} from ⟨hi₀_gt, hprev⟩) _
  have hother : ∀ j : Fin n, j ≠ i₀ → tieBrokenStopIndicator X U τ V j ω = 0 := by
    intro j hjne
    rw [tieBrokenStopIndicator_def]
    refine Set.indicator_of_notMem (fun h ↦ ?_) _
    rcases lt_or_gt_of_ne hjne with hlt_j | hgt_j
    · exact lexStrictLt_not_lexLe h.1 (hprev j hlt_j)
    · exact lexStrictLt_not_lexLe hi₀_gt (h.2 i₀ hgt_j)
  rw [tieBrokenThresholdAlg_def]
  rw [Finset.sum_eq_single i₀
    (fun j _ hjne ↦ by rw [hother j hjne, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ i₀) h), hstop_i₀, mul_one]
  rcases hi₀_gt with h1 | ⟨e1, _⟩
  · exact le_of_lt h1
  · exact le_of_eq e1

private lemma tieBrokenThresholdAlg_eq_of_first_exceed {Ω : Type*} {n : ℕ} (X U : Fin n → Ω → ℝ)
    (τ V : Ω → ℝ) (i : Fin n) (ω : Ω) {z : ℝ}
    (hpref : lexLe (tieBrokenPrefixMax X U i ω) (τ ω, V ω))
    (hXi : z < X i ω) (hτz : τ ω ≤ z) :
    tieBrokenThresholdAlg X U τ V ω = X i ω := by
  have hprev : ∀ j < i, lexLe (X j ω, U j ω) (τ ω, V ω) := fun j hji ↦
    lexLe_trans (le_tieBrokenPrefixMax X U hji ω) hpref
  have hXi_gt : lexStrictLt (τ ω, V ω) (X i ω, U i ω) := Or.inl (lt_of_le_of_lt hτz hXi)
  have hstop_i : tieBrokenStopIndicator X U τ V i ω = 1 := by
    rw [tieBrokenStopIndicator_def]
    exact Set.indicator_of_mem
      (show ω ∈ {ω' | lexStrictLt (τ ω', V ω') (X i ω', U i ω') ∧
        ∀ j < i, lexLe (X j ω', U j ω') (τ ω', V ω')} from ⟨hXi_gt, hprev⟩) _
  have hother : ∀ j : Fin n, j ≠ i → tieBrokenStopIndicator X U τ V j ω = 0 := by
    intro j hjne
    rw [tieBrokenStopIndicator_def]
    refine Set.indicator_of_notMem (fun h ↦ ?_) _
    rcases lt_or_gt_of_ne hjne with hlt_j | hgt_j
    · exact lexStrictLt_not_lexLe h.1 (hprev j hlt_j)
    · exact lexStrictLt_not_lexLe hXi_gt (h.2 i hgt_j)
  rw [tieBrokenThresholdAlg_def]
  rw [Finset.sum_eq_single i
    (fun j _ hjne ↦ by rw [hother j hjne, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ i) h), hstop_i, mul_one]

private lemma integral_eq_tail_toReal_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY_meas : Measurable Y)
    (hY_nn : ∀ ω, 0 ≤ Y ω) (hY_int : Integrable Y P) :
    (∫ ω, Y ω ∂P) = ∫ z in Set.Ioi (0 : ℝ), (P {ω | z < Y ω}).toReal := by
  let ind : Ω → ℝ → ENNReal := fun ω z ↦
    Set.indicator {(ω, z) : Ω × ℝ | z < Y ω} (1 : Ω × ℝ → ENNReal) (ω, z)
  have hind_meas : Measurable (Function.uncurry ind) :=
    measurable_const.indicator (measurableSet_lt measurable_snd (hY_meas.comp measurable_fst))
  have h_enn : (∫⁻ ω, ENNReal.ofReal (Y ω) ∂P) =
      ∫⁻ z in Set.Ioi (0 : ℝ), P {ω | z < Y ω} := by
    have h_inner : ∀ ω, ENNReal.ofReal (Y ω) = ∫⁻ z in Set.Ioi (0 : ℝ), ind ω z ∂volume := by
      intro ω
      have heq : (fun z ↦ ind ω z) = Set.indicator (Set.Iio (Y ω)) (fun _ ↦ (1 : ENNReal)) := by
        ext z
        by_cases hlt : z < Y ω <;> simp [ind, Set.indicator, hlt]
      rw [heq, lintegral_indicator measurableSet_Iio,
        Measure.restrict_restrict measurableSet_Iio,
        Set.inter_comm, Set.Ioi_inter_Iio, setLIntegral_const, one_mul, Real.volume_Ioo,
        sub_zero]
    simp_rw [h_inner]
    rw [lintegral_lintegral_swap hind_meas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
    have heq : (fun ω ↦ ind ω z) = Set.indicator (Y ⁻¹' Set.Ioi z) (fun _ ↦ (1 : ENNReal)) := by
      ext ω
      by_cases hlt : z < Y ω <;> simp [ind, Set.indicator, hlt]
    rw [heq, lintegral_indicator (hY_meas measurableSet_Ioi), setLIntegral_const, one_mul]
    rfl
  have h_meas_tail : Measurable (fun z : ℝ ↦ (P {ω | z < Y ω}).toReal) :=
    Antitone.measurable fun a b hab ↦
      ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun ω hlt ↦ lt_of_le_of_lt hab hlt)
  have ha := integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall hY_nn) hY_int.aestronglyMeasurable
  have hb := integral_eq_lintegral_of_nonneg_ae (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) h_meas_tail.aestronglyMeasurable
  rw [ha, hb, h_enn]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
  rw [ENNReal.ofReal_toReal (measure_ne_top P _)]

private lemma integrableOn_const_mul_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY_meas : Measurable Y)
    (hY_nn : ∀ ω, 0 ≤ Y ω) (hY_int : Integrable Y P) {c : ℝ} (hc : 0 ≤ c) :
    IntegrableOn (fun z : ℝ ↦ c * (P {ω | z < Y ω}).toReal) (Set.Ioi 0) volume := by
  let ind : Ω → ℝ → ENNReal := fun ω z ↦
    Set.indicator {(ω, z) : Ω × ℝ | z < Y ω} (1 : Ω × ℝ → ENNReal) (ω, z)
  have hind_meas : Measurable (Function.uncurry ind) :=
    measurable_const.indicator (measurableSet_lt measurable_snd (hY_meas.comp measurable_fst))
  have h_meas_tail : Measurable (fun z : ℝ ↦ (P {ω | z < Y ω}).toReal) :=
    Antitone.measurable fun a b hab ↦
      ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun ω hlt ↦ lt_of_le_of_lt hab hlt)
  refine ⟨(measurable_const.mul h_meas_tail).aestronglyMeasurable, ?_⟩
  have heq_n : ∀ z, ‖c * (P {ω | z < Y ω}).toReal‖ₑ =
      ENNReal.ofReal c * P {ω | z < Y ω} := fun z ↦ by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg hc ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul hc, ENNReal.ofReal_toReal (measure_ne_top P _)]
  rw [HasFiniteIntegral, setLIntegral_congr_fun measurableSet_Ioi fun z _ ↦ heq_n z]
  rw [lintegral_const_mul _ (Antitone.measurable fun a b hab ↦
    measure_mono fun ω hlt ↦ lt_of_le_of_lt hab hlt)]
  have h_enn : (∫⁻ z in Set.Ioi (0 : ℝ), P {ω | z < Y ω}) =
      ∫⁻ ω, ENNReal.ofReal (Y ω) ∂P := by
    have h_inner : ∀ ω, ENNReal.ofReal (Y ω) = ∫⁻ z in Set.Ioi (0 : ℝ), ind ω z ∂volume := by
      intro ω
      have heq : (fun z ↦ ind ω z) = Set.indicator (Set.Iio (Y ω)) (fun _ ↦ (1 : ENNReal)) := by
        ext z
        by_cases hlt : z < Y ω <;> simp [ind, Set.indicator, hlt]
      rw [heq, lintegral_indicator measurableSet_Iio,
        Measure.restrict_restrict measurableSet_Iio,
        Set.inter_comm, Set.Ioi_inter_Iio, setLIntegral_const, one_mul, Real.volume_Ioo,
        sub_zero]
    simp_rw [h_inner]
    rw [lintegral_lintegral_swap hind_meas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
    have heq : (fun ω ↦ ind ω z) = Set.indicator (Y ⁻¹' Set.Ioi z) (fun _ ↦ (1 : ENNReal)) := by
      ext ω
      by_cases hlt : z < Y ω <;> simp [ind, Set.indicator, hlt]
    rw [heq, lintegral_indicator (hY_meas measurableSet_Ioi), setLIntegral_const, one_mul]
    rfl
  rw [h_enn]
  have h_en : (∫⁻ ω, ENNReal.ofReal (Y ω) ∂P) = ∫⁻ ω, ‖Y ω‖ₑ ∂P :=
    lintegral_congr fun ω ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hY_nn ω)]
  rw [h_en]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hY_int.2

end TieBreakingHelpers

section TieBrokenMainTheorems

/-- Pointwise tail dominance with independent infinitesimal tie-breaking perturbations
(Section 1 line 48; Appendix A lines 464–471, `eq:tail-dominance`): for ANY nonnegative
independent random variables $X_1, \dots, X_n$ (even with arbitrary point masses / atoms),
an independent copy $S_1, \dots, S_n$ with $S_i \overset{d}{=} X_i$, and nonnegative independent
atomless tie-breakers $U_1, \dots, U_n, V_1, \dots, V_n$, for every $z \ge 0$,
$$\mathbb{P}(\mathsf{ALG}^{\mathrm{tie}} > z) \ge \frac{1}{2}\mathbb{P}(\mathsf{M} > z),$$
where $\mathsf{ALG}^{\mathrm{tie}}$ breaks ties lexicographically using $(U_i)$ and $(V_i)$ while
collecting the unperturbed payoff $X_i$. -/
theorem tieBroken_pointwise_tail_dominance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X S U V : Fin n → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_nn : ∀ i ω, 0 ≤ X i ω)
    (hS_meas : ∀ i, Measurable (S i)) (hS_nn : ∀ i ω, 0 ≤ S i ω)
    (h_id_XS : ∀ i, IdentDistrib (S i) (X i) P P)
    (hU_meas : ∀ i, Measurable (U i)) (hU_nn : ∀ i ω, 0 ≤ U i ω)
    (hV_meas : ∀ i, Measurable (V i)) (hV_nn : ∀ i ω, 0 ≤ V i ω)
    (h_id_UV : ∀ i, IdentDistrib (V i) (U i) P P)
    [∀ i, NullSingletonClass (P.map (U i))]
    (hXU_indep : ∀ i, IndepFun (X i) (U i) P)
    (hSV_indep : ∀ i, IndepFun (S i) (V i) P)
    (h_joint_indep :
      iIndepFun (fun (p : Bool × Fin n) (ω : Ω) ↦
        if p.1 then (S p.2 ω, V p.2 ω) else (X p.2 ω, U p.2 ω)) P)
    {z : ℝ} (hz : 0 ≤ z) :
    (1 / 2 : ℝ) * (P {ω | z < prophetMax X ω}).toReal ≤
      (P {ω | z < tieBrokenThresholdAlg X U (sampleMaxThreshold S)
        (fun ω' ↦ (lexMaxPair S V ω').2) ω}).toReal := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hemp : {ω | z < prophetMax X ω} = ∅ := by
      ext ω
      simp [prophetMax_zero, not_lt.mpr hz]
    rw [hemp]
    simp
  have h_pos_n : 0 < n := Nat.pos_of_ne_zero hn
  let Z : Bool × Fin n → Ω → ℝ × ℝ := fun p ω ↦
    if p.1 then (S p.2 ω, V p.2 ω) else (X p.2 ω, U p.2 ω)
  have hZ_meas : ∀ p, Measurable (Z p) := fun ⟨b, k⟩ ↦ by
    cases b
    · exact (hX_meas k).prodMk (hU_meas k)
    · exact (hS_meas k).prodMk (hV_meas k)
  -- Step 1: No ties in lexicographic order between `lexMaxPair X U` and `lexMaxPair S V`.
  have hV_noAtoms : ∀ k : Fin n, NullSingletonClass (P.map (V k)) := fun k ↦ by
    rw [(h_id_UV k).map_eq]
    infer_instance
  have hUV_pair_indep : ∀ i k : Fin n, IndepFun (U i) (V k) P := fun i k ↦
    (h_joint_indep.indepFun (show (false, i) ≠ (true, k) by simp)).comp
      measurable_snd measurable_snd
  have h_no_lex_ties : P {ω | lexMaxPair X U ω = lexMaxPair S V ω} = 0 := by
    have hsub : {ω | lexMaxPair X U ω = lexMaxPair S V ω} ⊆
        ⋃ i : Fin n, ⋃ k : Fin n, {ω | U i ω = V k ω} := by
      intro ω heq
      have hsnd : (lexMaxPair X U ω).2 = (lexMaxPair S V ω).2 := congrArg Prod.snd heq
      rcases lexMaxPair_eq_pair_of_nonneg h_pos_n ω (fun i ↦ hX_nn i ω) (fun i ↦ hU_nn i ω) with
        ⟨i, hi⟩
      rcases lexMaxPair_eq_pair_of_nonneg h_pos_n ω (fun k ↦ hS_nn k ω) (fun k ↦ hV_nn k ω) with
        ⟨k, hk⟩
      rw [hi, hk] at hsnd
      exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨k, hsnd⟩⟩
    refine measure_mono_null hsub (measure_iUnion_null fun i ↦ measure_iUnion_null fun k ↦ ?_)
    have : NullSingletonClass (P.map (V k)) := hV_noAtoms k
    exact measure_eq_zero_of_indepFun_nullSingleton (hU_meas i) (hV_meas k) (hUV_pair_indep i k)
  -- Step 2: Transport `(X, S, U, V)` to canonical product space `Ω₀ := Bool × Fin n → ℝ × ℝ`.
  let μi : Fin n → Measure (ℝ × ℝ) := fun i ↦ (P.map (X i)).prod (P.map (U i))
  have h_prob_X : ∀ i, IsProbabilityMeasure (P.map (X i)) := fun i ↦
    ⟨by
      rw [Measure.map_apply (hX_meas i) MeasurableSet.univ, Set.preimage_univ]
      exact measure_univ⟩
  have h_prob_U : ∀ i, IsProbabilityMeasure (P.map (U i)) := fun i ↦
    ⟨by
      rw [Measure.map_apply (hU_meas i) MeasurableSet.univ, Set.preimage_univ]
      exact measure_univ⟩
  have h_prob_i : ∀ i, IsProbabilityMeasure (μi i) := fun i ↦ inferInstance
  let Ω₀ := Bool × Fin n → ℝ × ℝ
  let P₀ : Measure Ω₀ := Measure.pi (fun p : Bool × Fin n ↦ μi p.2)
  let X₀ : Fin n → Ω₀ → ℝ := fun i w ↦ (w (false, i)).1
  let U₀ : Fin n → Ω₀ → ℝ := fun i w ↦ (w (false, i)).2
  let S₀ : Fin n → Ω₀ → ℝ := fun i w ↦ (w (true, i)).1
  let V₀ : Fin n → Ω₀ → ℝ := fun i w ↦ (w (true, i)).2
  let τ₀ : Ω₀ → ℝ := sampleMaxThreshold S₀
  let Vmax₀ : Ω₀ → ℝ := fun w ↦ (lexMaxPair S₀ V₀ w).2
  let Φ : Ω → Ω₀ := fun ω p ↦ Z p ω
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr hZ_meas
  have h_map_Φ : P.map Φ = P₀ := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun p ↦ (hZ_meas p).aemeasurable).mp h_joint_indep]
    refine (Measure.pi_eq fun s _ ↦ ?_).symm
    rw [Measure.pi_pi]
    refine Finset.prod_congr rfl fun ⟨b, i⟩ _ ↦ ?_
    cases b
    · have hZ_eq : Z (false, i) = fun ω ↦ (X i ω, U i ω) := rfl
      rw [hZ_eq,
        (indepFun_iff_map_prod_eq_prod_map_map (hX_meas i).aemeasurable
          (hU_meas i).aemeasurable).mp (hXU_indep i)]
    · have hZ_eq : Z (true, i) = fun ω ↦ (S i ω, V i ω) := rfl
      rw [hZ_eq,
        (indepFun_iff_map_prod_eq_prod_map_map (hS_meas i).aemeasurable
          (hV_meas i).aemeasurable).mp (hSV_indep i),
        (h_id_XS i).map_eq, (h_id_UV i).map_eq]
  have hX₀_meas : ∀ i, Measurable (X₀ i) :=
    fun i ↦ measurable_fst.comp (measurable_pi_apply (false, i))
  have hU₀_meas : ∀ i, Measurable (U₀ i) :=
    fun i ↦ measurable_snd.comp (measurable_pi_apply (false, i))
  have hS₀_meas : ∀ i, Measurable (S₀ i) :=
    fun i ↦ measurable_fst.comp (measurable_pi_apply (true, i))
  have hV₀_meas : ∀ i, Measurable (V₀ i) :=
    fun i ↦ measurable_snd.comp (measurable_pi_apply (true, i))
  have hM₀_meas : Measurable (prophetMax X₀) := measurable_prophetMax hX₀_meas
  have hτ₀_meas : Measurable τ₀ := measurable_prophetMax hS₀_meas
  have hlexXU₀_meas : Measurable (lexMaxPair X₀ U₀) := measurable_lexMaxPair hX₀_meas hU₀_meas
  have hlexSV₀_meas : Measurable (lexMaxPair S₀ V₀) := measurable_lexMaxPair hS₀_meas hV₀_meas
  have hVmax₀_meas : Measurable Vmax₀ := measurable_snd.comp hlexSV₀_meas
  have hALG₀_meas : Measurable (tieBrokenThresholdAlg X₀ U₀ τ₀ Vmax₀) :=
    measurable_tieBrokenThresholdAlg hX₀_meas hU₀_meas hτ₀_meas hVmax₀_meas
  have h_noties₀ : P₀ {w | lexMaxPair X₀ U₀ w = lexMaxPair S₀ V₀ w} = 0 := by
    rw [← h_map_Φ, Measure.map_apply hΦ_meas (measurableSet_eq_fun hlexXU₀_meas hlexSV₀_meas)]
    have hpre : Φ ⁻¹' {w | lexMaxPair X₀ U₀ w = lexMaxPair S₀ V₀ w} =
        {ω | lexMaxPair X U ω = lexMaxPair S V ω} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, lexMaxPair_def, X₀, U₀, S₀, V₀, Φ, Z]
      rfl
    rw [hpre, h_no_lex_ties]
  have h_lhs_eq : P {ω | z < prophetMax X ω} = P₀ {w | z < prophetMax X₀ w} := by
    rw [← h_map_Φ, Measure.map_apply hΦ_meas (measurableSet_lt measurable_const hM₀_meas)]
    congr 1
  have h_rhs_eq :
      P {ω | z < tieBrokenThresholdAlg X U (sampleMaxThreshold S)
        (fun ω' ↦ (lexMaxPair S V ω').2) ω} =
        P₀ {w | z < tieBrokenThresholdAlg X₀ U₀ τ₀ Vmax₀ w} := by
    rw [← h_map_Φ, Measure.map_apply hΦ_meas (measurableSet_lt measurable_const hALG₀_meas)]
    congr 1
  rw [h_lhs_eq, h_rhs_eq]
  -- Nonnegativity holds `P₀`-a.e.
  have h_ae_nn : ∀ᵐ w ∂P₀,
      (∀ i, 0 ≤ X₀ i w) ∧ (∀ i, 0 ≤ U₀ i w) ∧ (∀ i, 0 ≤ S₀ i w) ∧ (∀ i, 0 ≤ V₀ i w) := by
    rw [← h_map_Φ, ae_map_iff hΦ_meas.aemeasurable]
    · exact Filter.Eventually.of_forall fun ω ↦
        ⟨fun i ↦ hX_nn i ω, fun i ↦ hU_nn i ω, fun i ↦ hS_nn i ω, fun i ↦ hV_nn i ω⟩
    · have h1 : MeasurableSet {w : Ω₀ | ∀ i, 0 ≤ X₀ i w} := by
        have heq : {w : Ω₀ | ∀ i, 0 ≤ X₀ i w} = ⋂ i : Fin n, {w : Ω₀ | 0 ≤ X₀ i w} := by
          ext w; simp
        rw [heq]
        exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (hX₀_meas i)
      have h2 : MeasurableSet {w : Ω₀ | ∀ i, 0 ≤ U₀ i w} := by
        have heq : {w : Ω₀ | ∀ i, 0 ≤ U₀ i w} = ⋂ i : Fin n, {w : Ω₀ | 0 ≤ U₀ i w} := by
          ext w; simp
        rw [heq]
        exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (hU₀_meas i)
      have h3 : MeasurableSet {w : Ω₀ | ∀ i, 0 ≤ S₀ i w} := by
        have heq : {w : Ω₀ | ∀ i, 0 ≤ S₀ i w} = ⋂ i : Fin n, {w : Ω₀ | 0 ≤ S₀ i w} := by
          ext w; simp
        rw [heq]
        exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (hS₀_meas i)
      have h4 : MeasurableSet {w : Ω₀ | ∀ i, 0 ≤ V₀ i w} := by
        have heq : {w : Ω₀ | ∀ i, 0 ≤ V₀ i w} = ⋂ i : Fin n, {w : Ω₀ | 0 ≤ V₀ i w} := by
          ext w; simp
        rw [heq]
        exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (hV₀_meas i)
      exact h1.inter (h2.inter (h3.inter h4))
  let N_neg : Set Ω₀ :=
    {w | ¬ ((∀ i, 0 ≤ X₀ i w) ∧ (∀ i, 0 ≤ U₀ i w) ∧ (∀ i, 0 ≤ S₀ i w) ∧ (∀ i, 0 ≤ V₀ i w))}
  have hN_neg : P₀ N_neg = 0 := ae_iff.mp h_ae_nn
  -- Case 1: `E_gt := {w | z < τ₀ w}`
  let E_gt : Set Ω₀ := {w | z < τ₀ w}
  let E_le : Set Ω₀ := {w | τ₀ w ≤ z}
  have hE_gt_meas : MeasurableSet E_gt := measurableSet_lt measurable_const hτ₀_meas
  have h_case1 : (1 / 2 : ℝ) * (P₀ ({w | z < prophetMax X₀ w} ∩ E_gt)).toReal ≤
      (P₀ ({w | z < tieBrokenThresholdAlg X₀ U₀ τ₀ Vmax₀ w} ∩ E_gt)).toReal := by
    let A1 : Set Ω₀ := {w | lexStrictLt (lexMaxPair S₀ V₀ w) (lexMaxPair X₀ U₀ w)} ∩ E_gt
    let A2 : Set Ω₀ :=
      {w | lexStrictLt (lexMaxPair X₀ U₀ w) (lexMaxPair S₀ V₀ w)} ∩ {w | z < prophetMax X₀ w}
    have hsub : A1 \ N_neg ⊆ {w | z < tieBrokenThresholdAlg X₀ U₀ τ₀ Vmax₀ w} ∩ E_gt := by
      rintro w ⟨⟨hlt, hgt⟩, hnn⟩
      simp only [N_neg, Set.mem_ofPred_eq, not_not] at hnn
      rcases hnn with ⟨_, _, hS0, hV0⟩
      change lexStrictLt (lexMaxPair S₀ V₀ w) (lexMaxPair X₀ U₀ w) at hlt
      have hpair : lexMaxPair S₀ V₀ w = (τ₀ w, Vmax₀ w) :=
        Prod.ext (lexMaxPair_fst S₀ V₀ w) rfl
      rw [hpair] at hlt
      have halg := le_tieBrokenThresholdAlg_of_lexStrictLt
        (prophetMax_nonneg S₀ w) (lexMaxPair_snd_nonneg w hV0) hlt
      exact ⟨lt_of_lt_of_le hgt halg, hgt⟩
    have hA2_meas : MeasurableSet A2 := by
      have h1 :
          MeasurableSet {w : Ω₀ | lexStrictLt (lexMaxPair X₀ U₀ w) (lexMaxPair S₀ V₀ w)} :=
        (measurableSet_lt
            (measurable_fst.comp hlexXU₀_meas) (measurable_fst.comp hlexSV₀_meas)).union
          ((measurableSet_eq_fun (measurable_fst.comp hlexXU₀_meas)
              (measurable_fst.comp hlexSV₀_meas)).inter
            (measurableSet_lt (measurable_snd.comp hlexXU₀_meas)
              (measurable_snd.comp hlexSV₀_meas)))
      exact h1.inter (measurableSet_lt measurable_const hM₀_meas)
    have hswap_eq : P₀ A1 = P₀ A2 := by
      have hmp := measurePreserving_swapAllPairs μi
      have hpre : swapAllPairs (n := n) ⁻¹' A2 = A1 := by
        ext w
        simp only [Set.mem_preimage, Set.mem_inter_iff, lexMaxPair_def, prophetMax_def,
          sampleMaxThreshold_def, X₀, U₀, S₀, V₀, τ₀, E_gt, A1, A2]
        rfl
      rw [← hpre, hmp.measure_preimage hA2_meas.nullMeasurableSet]
    have hunion : A1 ∪ A2 =
        ({w | z < prophetMax X₀ w} ∩ E_gt) \ {w | lexMaxPair X₀ U₀ w = lexMaxPair S₀ V₀ w} := by
      ext w
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_sdiff, E_gt, A1, A2]
      have hM_fst : (lexMaxPair X₀ U₀ w).1 = prophetMax X₀ w := lexMaxPair_fst X₀ U₀ w
      have hτ_fst : (lexMaxPair S₀ V₀ w).1 = τ₀ w := lexMaxPair_fst S₀ V₀ w
      constructor
      · rintro (⟨hlt, hτz⟩ | ⟨hlt, hMz⟩)
        · refine ⟨⟨?_, hτz⟩, fun heq ↦ by rw [heq] at hlt; exact lexStrictLt_irrefl _ hlt⟩
          rcases hlt with h1 | ⟨e1, _⟩
          · rw [hτ_fst, hM_fst] at h1
            exact lt_trans hτz h1
          · rw [hτ_fst, hM_fst] at e1
            rw [← e1]
            exact hτz
        · refine ⟨⟨hMz, ?_⟩, fun heq ↦ by rw [heq] at hlt; exact lexStrictLt_irrefl _ hlt⟩
          rcases hlt with h1 | ⟨e1, _⟩
          · rw [hM_fst, hτ_fst] at h1
            exact lt_trans hMz h1
          · rw [hM_fst, hτ_fst] at e1
            rw [← e1]
            exact hMz
      · rintro ⟨⟨hMz, hτz⟩, hne⟩
        rcases lexLe_total (lexMaxPair X₀ U₀ w) (lexMaxPair S₀ V₀ w) with hle1 | hle2
        · refine Or.inr ⟨?_, hMz⟩
          rcases hle1 with h1 | ⟨e1, h2⟩
          · exact Or.inl h1
          · rcases lt_or_eq_of_le h2 with hlt2 | heq2
            · exact Or.inr ⟨e1, hlt2⟩
            · exact absurd (Prod.ext e1 heq2) hne
        · refine Or.inl ⟨?_, hτz⟩
          rcases hle2 with h1 | ⟨e1, h2⟩
          · exact Or.inl h1
          · rcases lt_or_eq_of_le h2 with hlt2 | heq2
            · exact Or.inr ⟨e1, hlt2⟩
            · exact absurd (Prod.ext e1.symm heq2.symm) hne
    have hdisj : Disjoint A1 A2 := by
      rw [Set.disjoint_left]
      rintro w ⟨h1, _⟩ ⟨h2, _⟩
      exact lexStrictLt_asymm h1 h2
    have hsum_meas : P₀ ({w | z < prophetMax X₀ w} ∩ E_gt) = P₀ A1 + P₀ A2 := by
      rw [← measure_union hdisj hA2_meas, hunion, measure_sdiff_null h_noties₀]
    have h_two : (P₀ ({w | z < prophetMax X₀ w} ∩ E_gt)).toReal = 2 * (P₀ A1).toReal := by
      rw [hsum_meas, ← hswap_eq, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      ring
    have hA1_diff : P₀ (A1 \ N_neg) = P₀ A1 := measure_sdiff_null hN_neg
    have hmono : (P₀ A1).toReal ≤
        (P₀ ({w | z < tieBrokenThresholdAlg X₀ U₀ τ₀ Vmax₀ w} ∩ E_gt)).toReal := by
      rw [← hA1_diff]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    linarith
  -- Case 2: `E_le := {w | τ₀ w ≤ z}`
  let B : Fin n → Set Ω₀ := fun i ↦
    {w | (∀ j < i, X₀ j w ≤ z) ∧ (∀ j < i, S₀ j w ≤ z) ∧ z < X₀ i w ∧ (∀ k ≥ i, S₀ k w ≤ z)}
  have hB_meas : ∀ i, MeasurableSet (B i) := fun i ↦ by
    have h1 : MeasurableSet {w : Ω₀ | ∀ j < i, X₀ j w ≤ z} := by
      have heq : {w : Ω₀ | ∀ j < i, X₀ j w ≤ z} = ⋂ j ∈ Finset.Iio i, {w : Ω₀ | X₀ j w ≤ z} := by
        ext w; simp
      rw [heq]
      exact Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_le (hX₀_meas j) measurable_const
    have h2 : MeasurableSet {w : Ω₀ | ∀ j < i, S₀ j w ≤ z} := by
      have heq : {w : Ω₀ | ∀ j < i, S₀ j w ≤ z} = ⋂ j ∈ Finset.Iio i, {w : Ω₀ | S₀ j w ≤ z} := by
        ext w; simp
      rw [heq]
      exact Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_le (hS₀_meas j) measurable_const
    have h3 : MeasurableSet {w : Ω₀ | z < X₀ i w} := measurableSet_lt measurable_const (hX₀_meas i)
    have h4 : MeasurableSet {w : Ω₀ | ∀ k ≥ i, S₀ k w ≤ z} := by
      have heq : {w : Ω₀ | ∀ k ≥ i, S₀ k w ≤ z} = ⋂ k ∈ Finset.Ici i, {w : Ω₀ | S₀ k w ≤ z} := by
        ext w; simp
      rw [heq]
      exact Finset.measurableSet_biInter _ fun k _ ↦ measurableSet_le (hS₀_meas k) measurable_const
    exact h1.inter (h2.inter (h3.inter h4))
  have hB_disj : ∀ ⦃i₁ i₂ : Fin n⦄, i₁ ≠ i₂ → Disjoint (B i₁) (B i₂) := by
    intro i₁ i₂ hne
    rw [Set.disjoint_left]
    rintro w ⟨hX₁, _, hXi₁, _⟩ ⟨hX₂, _, hXi₂, _⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact not_lt.mpr (hX₂ i₁ hlt) hXi₁
    · exact not_lt.mpr (hX₁ i₂ hgt) hXi₂
  have hB_union : (⋃ i : Fin n, B i) = {w | z < prophetMax X₀ w} ∩ E_le := by
    classical
    ext w
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, B, E_le, τ₀,
      sampleMaxThreshold_def]
    constructor
    · rintro ⟨i, hX_prev, hS_prev, hXi, hS_rest⟩
      refine ⟨lt_of_lt_of_le hXi (le_prophetMax X₀ i w), ?_⟩
      refine (prophetMax_le_iff S₀ hz w).mpr fun k ↦ ?_
      rcases lt_or_ge k i with hlt | hge
      · exact hS_prev k hlt
      · exact hS_rest k hge
    · rintro ⟨hM_gt, hτ_le⟩
      have hS_all : ∀ k, S₀ k w ≤ z := (prophetMax_le_iff S₀ hz w).mp hτ_le
      have hex : ∃ k : Fin n, z < X₀ k w := (lt_prophetMax_iff X₀ hz w).mp hM_gt
      let S_idx : Finset (Fin n) := Finset.univ.filter fun k ↦ z < X₀ k w
      have hSne : S_idx.Nonempty := by
        rcases hex with ⟨k, hk⟩
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
      let i₀ := S_idx.min' hSne
      refine ⟨i₀, ?_, fun j _ ↦ hS_all j, (Finset.mem_filter.mp (Finset.min'_mem S_idx hSne)).2,
        fun k _ ↦ hS_all k⟩
      intro j hji
      by_contra hgt
      push Not at hgt
      exact not_lt.mpr
        (Finset.min'_le S_idx j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩)) hji
  have h_case2_i : ∀ i : Fin n,
      (1 / 2 : ℝ) * (P₀ (B i)).toReal ≤
        (P₀ (B i ∩
          {w | lexLe (tieBrokenPrefixMax X₀ U₀ i w) (tieBrokenPrefixMax S₀ V₀ i w)})).toReal := by
    intro i
    let Y_le : Set Ω₀ := {w | lexLe (tieBrokenPrefixMax X₀ U₀ i w) (tieBrokenPrefixMax S₀ V₀ i w)}
    let Y_ge : Set Ω₀ := {w | lexLe (tieBrokenPrefixMax S₀ V₀ i w) (tieBrokenPrefixMax X₀ U₀ i w)}
    have hY_ge_meas : MeasurableSet Y_ge :=
      (measurableSet_lt
          (measurable_fst.comp (measurable_tieBrokenPrefixMax hS₀_meas hV₀_meas i))
          (measurable_fst.comp (measurable_tieBrokenPrefixMax hX₀_meas hU₀_meas i))).union
        ((measurableSet_eq_fun
            (measurable_fst.comp (measurable_tieBrokenPrefixMax hS₀_meas hV₀_meas i))
            (measurable_fst.comp (measurable_tieBrokenPrefixMax hX₀_meas hU₀_meas i))).inter
          (measurableSet_le
            (measurable_snd.comp (measurable_tieBrokenPrefixMax hS₀_meas hV₀_meas i))
            (measurable_snd.comp (measurable_tieBrokenPrefixMax hX₀_meas hU₀_meas i))))
    have hswap_i : P₀ (B i ∩ Y_le) = P₀ (B i ∩ Y_ge) := by
      have hmp := measurePreserving_swapPrefixPairs μi i
      have hpre : swapPrefixPairs (n := n) i ⁻¹' (B i ∩ Y_ge) = B i ∩ Y_le := by
        ext w
        simp only [Set.mem_preimage, Set.mem_inter_iff, B, Y_le, Y_ge]
        have hX_sw : ∀ j < i, X₀ j (swapPrefixPairs i w) = S₀ j w := fun j hj ↦ by
          simp [X₀, S₀, swapPrefixPairs, hj]
        have hU_sw : ∀ j < i, U₀ j (swapPrefixPairs i w) = V₀ j w := fun j hj ↦ by
          simp [U₀, V₀, swapPrefixPairs, hj]
        have hS_sw : ∀ j < i, S₀ j (swapPrefixPairs i w) = X₀ j w := fun j hj ↦ by
          simp [X₀, S₀, swapPrefixPairs, hj]
        have hV_sw : ∀ j < i, V₀ j (swapPrefixPairs i w) = U₀ j w := fun j hj ↦ by
          simp [U₀, V₀, swapPrefixPairs, hj]
        have hXi_sw : X₀ i (swapPrefixPairs i w) = X₀ i w := by
          simp [X₀, swapPrefixPairs]
        have hSk_sw : ∀ k ≥ i, S₀ k (swapPrefixPairs i w) = S₀ k w := fun k hk ↦ by
          simp [S₀, swapPrefixPairs, not_lt.mpr hk]
        have hprefX : tieBrokenPrefixMax X₀ U₀ i (swapPrefixPairs i w) =
            tieBrokenPrefixMax S₀ V₀ i w := by
          rw [tieBrokenPrefixMax_def, tieBrokenPrefixMax_def]
          refine Finset.fold_congr fun j hj ↦ ?_
          have hji := Finset.mem_Iio.mp hj
          exact Prod.ext (hX_sw j hji) (hU_sw j hji)
        have hprefS : tieBrokenPrefixMax S₀ V₀ i (swapPrefixPairs i w) =
            tieBrokenPrefixMax X₀ U₀ i w := by
          rw [tieBrokenPrefixMax_def, tieBrokenPrefixMax_def]
          refine Finset.fold_congr fun j hj ↦ ?_
          have hji := Finset.mem_Iio.mp hj
          exact Prod.ext (hS_sw j hji) (hV_sw j hji)
        constructor
        · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
          refine ⟨⟨fun j hj ↦ ?_, fun j hj ↦ ?_, ?_, fun k hk ↦ ?_⟩, ?_⟩
          · rw [← hS_sw j hj]; exact h2 j hj
          · rw [← hX_sw j hj]; exact h1 j hj
          · rw [← hXi_sw]; exact h3
          · rw [← hSk_sw k hk]; exact h4 k hk
          · change lexLe (tieBrokenPrefixMax S₀ V₀ i (swapPrefixPairs i w))
              (tieBrokenPrefixMax X₀ U₀ i (swapPrefixPairs i w)) at h5
            change lexLe (tieBrokenPrefixMax X₀ U₀ i w) (tieBrokenPrefixMax S₀ V₀ i w)
            rw [← hprefS, ← hprefX]; exact h5
        · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
          refine ⟨⟨fun j hj ↦ ?_, fun j hj ↦ ?_, ?_, fun k hk ↦ ?_⟩, ?_⟩
          · rw [hX_sw j hj]; exact h2 j hj
          · rw [hS_sw j hj]; exact h1 j hj
          · rw [hXi_sw]; exact h3
          · rw [hSk_sw k hk]; exact h4 k hk
          · change lexLe (tieBrokenPrefixMax X₀ U₀ i w) (tieBrokenPrefixMax S₀ V₀ i w) at h5
            change lexLe (tieBrokenPrefixMax S₀ V₀ i (swapPrefixPairs i w))
              (tieBrokenPrefixMax X₀ U₀ i (swapPrefixPairs i w))
            rw [hprefS, hprefX]; exact h5
      rw [← hpre, hmp.measure_preimage ((hB_meas i).inter hY_ge_meas).nullMeasurableSet]
    have hcov : B i ⊆ (B i ∩ Y_le) ∪ (B i ∩ Y_ge) := by
      intro w hw
      rcases lexLe_total (tieBrokenPrefixMax X₀ U₀ i w) (tieBrokenPrefixMax S₀ V₀ i w) with
        hle | hge
      · exact Or.inl ⟨hw, hle⟩
      · exact Or.inr ⟨hw, hge⟩
    have hle_sum : P₀ (B i) ≤ P₀ (B i ∩ Y_le) + P₀ (B i ∩ Y_ge) :=
      (measure_mono hcov).trans (measure_union_le _ _)
    rw [← hswap_i] at hle_sum
    have hreal : (P₀ (B i)).toReal ≤ 2 * (P₀ (B i ∩ Y_le)).toReal := by
      have h1 := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top P₀ _, measure_ne_top P₀ _⟩) hle_sum
      rw [ENNReal.toReal_add (measure_ne_top P₀ _) (measure_ne_top P₀ _)] at h1
      linarith
    linarith
  have h_case2 : (1 / 2 : ℝ) * (P₀ ({w | z < prophetMax X₀ w} ∩ E_le)).toReal ≤
      (P₀ ({w | z < tieBrokenThresholdAlg X₀ U₀ τ₀ Vmax₀ w} ∩ E_le)).toReal := by
    let C : Fin n → Set Ω₀ := fun i ↦
      B i ∩ {w | lexLe (tieBrokenPrefixMax X₀ U₀ i w) (tieBrokenPrefixMax S₀ V₀ i w)}
    have hsub_union : ((⋃ i : Fin n, C i) \ N_neg) ⊆
        {w | z < tieBrokenThresholdAlg X₀ U₀ τ₀ Vmax₀ w} ∩ E_le := by
      rintro w ⟨⟨_, ⟨i, rfl⟩, ⟨hX_prev, hS_prev, hXi, hS_rest⟩, hpref⟩, hnn⟩
      simp only [N_neg, Set.mem_ofPred_eq, not_not] at hnn
      rcases hnn with ⟨_, _, hS0, hV0⟩
      have hτz : τ₀ w ≤ z := (prophetMax_le_iff S₀ hz w).mpr fun k ↦ by
        rcases lt_or_ge k i with hlt | hge
        · exact hS_prev k hlt
        · exact hS_rest k hge
      have hpref_τ : lexLe (tieBrokenPrefixMax X₀ U₀ i w) (τ₀ w, Vmax₀ w) := by
        have hle2 := tieBrokenPrefixMax_le_lexMaxPair w hS0 hV0 i
        have hpair : lexMaxPair S₀ V₀ w = (τ₀ w, Vmax₀ w) :=
          Prod.ext (lexMaxPair_fst S₀ V₀ w) rfl
        rw [hpair] at hle2
        exact lexLe_trans hpref hle2
      have halg_eq : tieBrokenThresholdAlg X₀ U₀ τ₀ Vmax₀ w = X₀ i w :=
        tieBrokenThresholdAlg_eq_of_first_exceed X₀ U₀ τ₀ Vmax₀ i w hpref_τ hXi hτz
      exact ⟨by
        change z < tieBrokenThresholdAlg X₀ U₀ τ₀ Vmax₀ w
        rw [halg_eq]
        exact hXi, hτz⟩
    have hdisj_sub : ∀ ⦃i₁ i₂ : Fin n⦄, i₁ ≠ i₂ → Disjoint (C i₁) (C i₂) := fun i₁ i₂ hne ↦
      (hB_disj hne).mono Set.inter_subset_left Set.inter_subset_left
    have hmeas_sub : ∀ i : Fin n, MeasurableSet (C i) := fun i ↦
      (hB_meas i).inter
        ((measurableSet_lt
            (measurable_fst.comp (measurable_tieBrokenPrefixMax hX₀_meas hU₀_meas i))
            (measurable_fst.comp (measurable_tieBrokenPrefixMax hS₀_meas hV₀_meas i))).union
          ((measurableSet_eq_fun
              (measurable_fst.comp (measurable_tieBrokenPrefixMax hX₀_meas hU₀_meas i))
              (measurable_fst.comp (measurable_tieBrokenPrefixMax hS₀_meas hV₀_meas i))).inter
            (measurableSet_le
              (measurable_snd.comp (measurable_tieBrokenPrefixMax hX₀_meas hU₀_meas i))
              (measurable_snd.comp (measurable_tieBrokenPrefixMax hS₀_meas hV₀_meas i)))))
    have hP_union_B : (P₀ ({w | z < prophetMax X₀ w} ∩ E_le)).toReal =
        ∑ i : Fin n, (P₀ (B i)).toReal := by
      rw [← hB_union, measure_iUnion hB_disj hB_meas, tsum_fintype,
        ENNReal.toReal_sum fun i _ ↦ measure_ne_top P₀ _]
    have hP_union_sub : (P₀ (⋃ i : Fin n, C i)).toReal = ∑ i : Fin n, (P₀ (C i)).toReal := by
      rw [measure_iUnion hdisj_sub hmeas_sub, tsum_fintype,
        ENNReal.toReal_sum fun i _ ↦ measure_ne_top P₀ _]
    have hC_diff : P₀ ((⋃ i : Fin n, C i) \ N_neg) = P₀ (⋃ i : Fin n, C i) :=
      measure_sdiff_null hN_neg
    have hmono := ENNReal.toReal_mono (measure_ne_top P₀ _) (measure_mono hsub_union)
    rw [hC_diff, hP_union_sub] at hmono
    rw [hP_union_B, Finset.mul_sum]
    exact (Finset.sum_le_sum fun i _ ↦ h_case2_i i).trans hmono
  -- Combine {τ₀ > z} and {τ₀ ≤ z}
  have h_split_M : (P₀ {w | z < prophetMax X₀ w}).toReal =
      (P₀ ({w | z < prophetMax X₀ w} ∩ E_gt)).toReal +
        (P₀ ({w | z < prophetMax X₀ w} ∩ E_le)).toReal := by
    have hcompl : E_le = E_gtᶜ := by
      ext w
      simp [E_gt, E_le]
    rw [hcompl, ← measure_inter_add_sdiff _ hE_gt_meas, Set.sdiff_eq,
      ENNReal.toReal_add (measure_ne_top P₀ _) (measure_ne_top P₀ _)]
  have h_split_ALG : (P₀ {w | z < tieBrokenThresholdAlg X₀ U₀ τ₀ Vmax₀ w}).toReal =
      (P₀ ({w | z < tieBrokenThresholdAlg X₀ U₀ τ₀ Vmax₀ w} ∩ E_gt)).toReal +
        (P₀ ({w | z < tieBrokenThresholdAlg X₀ U₀ τ₀ Vmax₀ w} ∩ E_le)).toReal := by
    have hcompl : E_le = E_gtᶜ := by
      ext w
      simp [E_gt, E_le]
    rw [hcompl, ← measure_inter_add_sdiff _ hE_gt_meas, Set.sdiff_eq,
      ENNReal.toReal_add (measure_ne_top P₀ _) (measure_ne_top P₀ _)]
  linarith

/-- The $1/2$ prophet inequality with independent infinitesimal tie-breaking perturbations
(Section 1 line 48; Appendix A lines 464–471): for ANY nonnegative integrable independent
random variables $X_1, \dots, X_n$ (even with arbitrary point masses / atoms), an independent
copy $S_1, \dots, S_n$ with $S_i \overset{d}{=} X_i$, and nonnegative independent atomless
tie-breakers $U_1, \dots, U_n, V_1, \dots, V_n$,
$$\mathbb{E}\!\left[\mathsf{ALG}^{\mathrm{tie}}\right] \ge \frac{1}{2}\mathbb{E}[\mathsf{M}].$$ -/
theorem tieBroken_sampleMax_prophet_ineq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X S U V : Fin n → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_nn : ∀ i ω, 0 ≤ X i ω) (hX_int : ∀ i, Integrable (X i) P)
    (hS_meas : ∀ i, Measurable (S i)) (hS_nn : ∀ i ω, 0 ≤ S i ω)
    (h_id_XS : ∀ i, IdentDistrib (S i) (X i) P P)
    (hU_meas : ∀ i, Measurable (U i)) (hU_nn : ∀ i ω, 0 ≤ U i ω)
    (hV_meas : ∀ i, Measurable (V i)) (hV_nn : ∀ i ω, 0 ≤ V i ω)
    (h_id_UV : ∀ i, IdentDistrib (V i) (U i) P P)
    [∀ i, NullSingletonClass (P.map (U i))]
    (hXU_indep : ∀ i, IndepFun (X i) (U i) P)
    (hSV_indep : ∀ i, IndepFun (S i) (V i) P)
    (h_joint_indep :
      iIndepFun (fun (p : Bool × Fin n) (ω : Ω) ↦
        if p.1 then (S p.2 ω, V p.2 ω) else (X p.2 ω, U p.2 ω)) P) :
    (1 / 2 : ℝ) * (∫ ω, prophetMax X ω ∂P) ≤
      ∫ ω, tieBrokenThresholdAlg X U (sampleMaxThreshold S)
        (fun ω' ↦ (lexMaxPair S V ω').2) ω ∂P := by
  let M := prophetMax X
  let A := tieBrokenThresholdAlg X U (sampleMaxThreshold S) (fun ω' ↦ (lexMaxPair S V ω').2)
  have hM_meas : Measurable M := measurable_prophetMax hX_meas
  have hA_meas : Measurable A := measurable_tieBrokenThresholdAlg hX_meas hU_meas
    (measurable_prophetMax hS_meas) (measurable_snd.comp (measurable_lexMaxPair hS_meas hV_meas))
  have hM_nn : ∀ ω, 0 ≤ M ω := prophetMax_nonneg X
  have hA_nn : ∀ ω, 0 ≤ A ω := tieBrokenThresholdAlg_nonneg hX_nn _ _
  have hM_int : Integrable M P := integrable_prophetMax hX_meas hX_nn hX_int
  have hA_int : Integrable A P := integrable_tieBrokenThresholdAlg hX_meas hX_nn hX_int hU_meas
    (measurable_prophetMax hS_meas) (measurable_snd.comp (measurable_lexMaxPair hS_meas hV_meas))
  rw [integral_eq_tail_toReal_of_nonneg hM_meas hM_nn hM_int,
    integral_eq_tail_toReal_of_nonneg hA_meas hA_nn hA_int, ← integral_const_mul]
  exact setIntegral_mono_on
    (integrableOn_const_mul_tail hM_meas hM_nn hM_int (by norm_num))
    (by simpa using integrableOn_const_mul_tail hA_meas hA_nn hA_int zero_le_one)
    measurableSet_Ioi
    (fun z hz ↦ tieBroken_pointwise_tail_dominance hX_meas hX_nn hS_meas hS_nn h_id_XS
      hU_meas hU_nn hV_meas hV_nn h_id_UV hXU_indep hSV_indep h_joint_indep (le_of_lt hz))

end TieBrokenMainTheorems

section ConcreteWitness

/-- Standard $\mathrm{Uniform}(0, 1)$ probability measure on $\mathbb{R}$. -/
def uniformZeroOneMeasure : Measure ℝ :=
  volume.restrict (Set.Ioo (0 : ℝ) 1)

instance isProbabilityMeasure_uniformZeroOne : IsProbabilityMeasure uniformZeroOneMeasure := by
  refine ⟨?_⟩
  rw [uniformZeroOneMeasure, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
    ENNReal.ofReal_one]

instance nullSingletonClass_uniformZeroOne : NullSingletonClass uniformZeroOneMeasure := by
  refine ⟨fun x ↦ ?_⟩
  rw [uniformZeroOneMeasure, Measure.restrict_apply (measurableSet_singleton x)]
  exact measure_mono_null Set.inter_subset_left (measure_singleton x)

/-- Product probability space for a concrete two-item i.i.d. $\mathrm{Uniform}(0, 1)$ prophet
instance. -/
def concreteTwoItemMeasure : Measure (Fin 2 → ℝ) :=
  Measure.pi (fun _ : Fin 2 ↦ uniformZeroOneMeasure)

instance isProbabilityMeasure_concreteTwoItem : IsProbabilityMeasure concreteTwoItemMeasure := by
  unfold concreteTwoItemMeasure
  infer_instance

/-- Two i.i.d. $\mathrm{Uniform}(0, 1)$ item values $X_0, X_1 \in [0, 1]$ on `Fin 2 → ℝ`. -/
def concreteTwoItemX (i : Fin 2) (ω : Fin 2 → ℝ) : ℝ :=
  max 0 (min 1 (ω i))

theorem concreteTwoItemX_measurable (i : Fin 2) : Measurable (concreteTwoItemX i) :=
  measurable_const.max (measurable_const.min (measurable_pi_apply i))

theorem concreteTwoItemX_nonneg (i : Fin 2) (ω : Fin 2 → ℝ) : 0 ≤ concreteTwoItemX i ω :=
  le_max_left 0 _

theorem concreteTwoItemX_integrable (i : Fin 2) :
    Integrable (concreteTwoItemX i) concreteTwoItemMeasure := by
  refine (integrable_const (1 : ℝ)).mono' (concreteTwoItemX_measurable i).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (concreteTwoItemX_nonneg i ω)]
  exact max_le zero_le_one (min_le_left 1 _)

theorem concreteTwoItemX_iIndepFun : iIndepFun concreteTwoItemX concreteTwoItemMeasure := by
  have hcomp : concreteTwoItemX =
      fun (i : Fin 2) (ω : Fin 2 → ℝ) ↦ (fun x : ℝ ↦ max 0 (min 1 x)) (ω i) := rfl
  rw [hcomp]
  exact iIndepFun_pi fun i ↦
    (measurable_const.max (measurable_const.min measurable_id)).aemeasurable

/-- Non-vacuity witness: the prophet maximum on the two-item $\mathrm{Uniform}(0, 1)$ instance has
strictly positive expectation ($\mathbb{E}[\mathsf{M}] \ge 1/4 > 0$). -/
theorem concrete_two_item_prophetMax_pos :
    0 < ∫ ω, prophetMax concreteTwoItemX ω ∂concreteTwoItemMeasure := by
  let E : Set (Fin 2 → ℝ) := {ω | (1 / 2 : ℝ) < ω 0}
  have hE_meas : MeasurableSet E := measurableSet_lt measurable_const (measurable_pi_apply 0)
  have hE_pre :
      E = Set.univ.pi (fun i : Fin 2 ↦ if i = 0 then Set.Ioi (1 / 2 : ℝ) else Set.univ) := by
    ext ω
    simp [E]
  have hE_prob : concreteTwoItemMeasure E = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [hE_pre, concreteTwoItemMeasure, Measure.pi_pi, Fin.prod_univ_two]
    simp only [↓reduceIte, Fin.isValue, one_ne_zero, measure_univ, mul_one]
    rw [uniformZeroOneMeasure, Measure.restrict_apply measurableSet_Ioi,
      Set.Ioi_inter_Ioo, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.volume_Ioo]
    norm_num
  have h_le : (1 / 2 : ℝ) * (concreteTwoItemMeasure E).toReal ≤
      ∫ ω, prophetMax concreteTwoItemX ω ∂concreteTwoItemMeasure := by
    calc (1 / 2 : ℝ) * (concreteTwoItemMeasure E).toReal
        = ∫ _ in E, (1 / 2 : ℝ) ∂concreteTwoItemMeasure := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
      _ ≤ ∫ ω in E, prophetMax concreteTwoItemX ω ∂concreteTwoItemMeasure := by
          refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
            (integrable_prophetMax concreteTwoItemX_measurable concreteTwoItemX_nonneg
              concreteTwoItemX_integrable).integrableOn hE_meas fun ω hω ↦ ?_
          have h0 : (1 / 2 : ℝ) ≤ concreteTwoItemX 0 ω := by
            have hlt : (1 / 2 : ℝ) < ω 0 := hω
            exact le_max_of_le_right (le_min (by norm_num) (le_of_lt hlt))
          exact le_trans h0 (le_prophetMax concreteTwoItemX 0 ω)
      _ ≤ ∫ ω, prophetMax concreteTwoItemX ω ∂concreteTwoItemMeasure :=
          setIntegral_le_integral
            (integrable_prophetMax concreteTwoItemX_measurable concreteTwoItemX_nonneg
              concreteTwoItemX_integrable)
            (Filter.Eventually.of_forall (prophetMax_nonneg concreteTwoItemX))
  rw [hE_prob, ENNReal.toReal_ofReal (by norm_num)] at h_le
  linarith

/-- Concrete instantiation of the half-mean threshold prophet inequality on the two-item
$\mathrm{Uniform}(0, 1)$ instance (`halfmean_threshold_prophet_ineq`). -/
theorem concrete_two_item_prophet_ineq :
    (1 / 2 : ℝ) * (∫ ω, prophetMax concreteTwoItemX ω ∂concreteTwoItemMeasure) ≤
      ∫ ω, thresholdAlg concreteTwoItemX
        (fun _ ↦ (1 / 2 : ℝ) * ∫ ω, prophetMax concreteTwoItemX ω ∂concreteTwoItemMeasure) ω
        ∂concreteTwoItemMeasure :=
  halfmean_threshold_prophet_ineq
    concreteTwoItemX_measurable concreteTwoItemX_nonneg concreteTwoItemX_integrable
    concreteTwoItemX_iIndepFun

end ConcreteWitness

end

end Papers.arxiv_2605_19871
