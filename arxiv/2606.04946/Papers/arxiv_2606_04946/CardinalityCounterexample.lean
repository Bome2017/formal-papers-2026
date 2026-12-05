module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Dütting, Federico Fusco, Silvio
   Lattanzi, Ashkan Norouzi-Fard, Ola Svensson, Morteza Zadimoghaddam, "A General Framework for
   Dynamic Consistent Submodular Maximization", arXiv:2606.04946,
   https://arxiv.org/abs/2606.04946. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04946.Cardinality

/-!
# Formal Disproof of the Literal `O(1 / ε²)` Consistency Claim for `ConsistentCardinality`

In Section 5 (`main.tex:707, 713-715`) and Appendix A.1 (`Lemma A.3`, `lem:consistenty_cardinality`,
`main.tex:931-937`), `ConsistentCardinality` sets single-level deletion robustness
`d = d_0 = d_ℓ = ε² k` in `Random-Scheduling` (`main.tex:437, 447`), which yields `|L| = 1`,
`ε' = ε`, and transition window length `w = ε' d_0 = ε d = ε³ k` (rather than `ε² k` as stated in
`main.tex:936`).

This module proves, unconditionally under standard Lean axioms, that for **every** constant `C : ℝ`
and **every** window-length scale `M ≥ 1`, there exists an explicit `weightedCoverage` instance,
exact parameters `ε = 1 / q ∈ (0, 1/2)`, `k = M q³`, `d = ε² k = M q`, `w = ε³ k = M`,
`s = d / ε = M q²`, `r = (1 - 2ε) k`, and a valid dynamic stream `S` of length `n` with `d ∣ n`
such that:
1. At `t₁ ∈ T_0`, `Robust-Greedy` outputs `(I₁, C₁) = ({none}, ∅)` with positive probability;
2. By `t₂ - 1 = t₁ + d - 1`, `none` has been deleted and no insertions occurred since `t₁`, so
   the maintained solution satisfies `(I₁ ∪ C₁) ∩ X_{t₂ - 1} ∪ (X_{t₂ - 1} \ X_{t₁}) = ∅`;
3. At `t₂ = t₁ + d ∈ T_0`, every output `(I₂, C₂)` of `Robust-Greedy` satisfies
   `|I₂| = r = (1 - 2ε) k` and `I₂ ⊆ X_{t₂ + w - 1}`;
4. Consequently, **every** transition sequence moving from `ALG_{t₂ - 1} = ∅` to a superset of
   `I₂` across the length-`w = ε³ k` transition window `[t₂, t₂ + w)` must make strictly more
   than `C / ε²` changes at some time step `t ∈ [t₂, t₂ + w)`.

The sharp repaired `O(1 / ε³)` consistency guarantee and `(1/2 - 3ε)` approximation are proved in
`Papers/arxiv_2606_04946/Cardinality.lean`.

## Main definitions
* `Papers.arxiv_2606_04946.ceCover`
* `Papers.arxiv_2606_04946.ceObj`
* `Papers.arxiv_2606_04946.ceStream`

## Main results
* `Papers.arxiv_2606_04946.ceObj_isNormMonoSubmod`
* `Papers.arxiv_2606_04946.cardinality_inv_sq_consistency_counterexample`

## References
* Paul Dütting, Federico Fusco, Silvio Lattanzi, Ashkan Norouzi-Fard, Ola Svensson,
  Morteza Zadimoghaddam, *A General Framework for Dynamic Consistent Submodular Maximization*,
  arXiv:2606.04946 (Section 5, lines 707–732; Appendix A.1, lines 931–937).
-/

namespace Papers.arxiv_2606_04946

open Cslib.Algorithms.Lean.Submodular
open Cslib.Probability
open scoped symmDiff

public section

section CounterexampleConstruction

/-- Universe-element coverage map for the counterexample: `none` covers the first `2 * k` universe
elements (`Fin (2 * k + M)` with index `< 2 * k`), while `some i` covers `{i}`. -/
def ceCover (k M : ℕ) : Option (Fin (2 * k + M)) → Finset (Fin (2 * k + M))
  | none => Finset.univ.filter (fun i : Fin (2 * k + M) => i.1 < 2 * k)
  | some i => {i}

/-- Normalized monotone submodular weighted coverage objective for the counterexample. -/
def ceObj (k M : ℕ) (S : Finset (Option (Fin (2 * k + M)))) : ℝ :=
  weightedCoverage (ceCover k M) (fun _ => (1 : ℝ)) S

theorem ceObj_isNormMonoSubmod (k M : ℕ) : IsNormMonoSubmod (ceObj k M) where
  map_empty := weightedCoverage_empty (ceCover k M) (fun _ => (1 : ℝ))
  monotone := monotone_weightedCoverage (ceCover k M) (fun _ => by norm_num)
  submodular := isSubmodular_weightedCoverage (ceCover k M) (fun _ => by norm_num)

private theorem ceObj_eq_card_biUnion (k M : ℕ) (S : Finset (Option (Fin (2 * k + M)))) :
    ceObj k M S = ((S.biUnion (ceCover k M)).card : ℝ) := by
  simp [ceObj, weightedCoverage]

private theorem card_ceCover_none (k M : ℕ) : (ceCover k M none).card = 2 * k := by
  unfold ceCover
  have hbij : (Finset.univ.filter (fun i : Fin (2 * k + M) => i.1 < 2 * k)).card =
      (Finset.range (2 * k)).card := by
    apply Finset.card_bij (fun i _ => i.1)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr hi
    · intro i₁ _ i₂ _ heq
      exact Fin.ext heq
    · intro j hj
      have hj' : j < 2 * k := Finset.mem_range.mp hj
      refine ⟨⟨j, by omega⟩, ?_, rfl⟩
      simp [hj']
  rw [hbij, Finset.card_range]

private theorem ceObj_singleton_none (k M : ℕ) : ceObj k M {none} = (2 * k : ℝ) := by
  rw [ceObj_eq_card_biUnion, Finset.singleton_biUnion, card_ceCover_none]
  push_cast
  rfl

private theorem ceObj_of_notMem_none (k M : ℕ) {S : Finset (Option (Fin (2 * k + M)))}
    (hnone : none ∉ S) :
    ceObj k M S = (S.card : ℝ) := by
  rw [ceObj_eq_card_biUnion]
  congr 1
  apply Finset.card_bij (fun i _ => some i)
  · intro i hi
    rw [Finset.mem_biUnion] at hi
    obtain ⟨x, hxS, hix⟩ := hi
    cases x with
    | none => exact False.elim (hnone hxS)
    | some j =>
      simp only [ceCover, Finset.mem_singleton] at hix
      subst hix
      exact hxS
  · intro i₁ _ i₂ _ h
    exact Option.some.inj h
  · intro x hxS
    cases x with
    | none => exact False.elim (hnone hxS)
    | some j =>
      exact ⟨j, Finset.mem_biUnion.mpr ⟨some j, hxS, by simp [ceCover]⟩, rfl⟩

private theorem ceObj_marginal_empty_none (k M : ℕ) :
    marginalGain (ceObj k M) ∅ none = (2 * k : ℝ) := by
  unfold marginalGain
  change ceObj k M {none} - ceObj k M ∅ = (2 * k : ℝ)
  rw [ceObj_singleton_none, (ceObj_isNormMonoSubmod k M).map_empty, sub_zero]

private theorem ceObj_marginal_of_notMem_none (k M : ℕ) {S : Finset (Option (Fin (2 * k + M)))}
    (hnone : none ∉ S) {i : Fin (2 * k + M)} (hi : some i ∉ S) :
    marginalGain (ceObj k M) S (some i) = 1 := by
  unfold marginalGain
  have hnone' : none ∉ insert (some i) S := by simp [hnone]
  rw [ceObj_of_notMem_none k M hnone', ceObj_of_notMem_none k M hnone,
    Finset.card_insert_of_notMem hi]
  push_cast
  ring

private theorem ceObj_marginal_singleton_none (k M : ℕ) {x : Option (Fin (2 * k + M))}
    (hx : ∀ i, x = some i → i.1 < 2 * k) :
    marginalGain (ceObj k M) {none} x = 0 := by
  unfold marginalGain
  have heq : (insert x ({none} : Finset (Option (Fin (2 * k + M))))).biUnion (ceCover k M) =
      ceCover k M none := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨y, rfl | rfl, hiy⟩
      · cases y with
        | none => exact hiy
        | some j =>
          simp only [ceCover, Finset.mem_singleton] at hiy
          subst hiy
          simp [ceCover, hx i rfl]
      · exact hiy
    · intro hi
      exact ⟨none, Or.inr rfl, hi⟩
  rw [ceObj_eq_card_biUnion, ceObj_eq_card_biUnion, heq, Finset.singleton_biUnion, sub_self]

/-- Operation sequence of length `2 * k + 2 * d` for the counterexample (`1 ≤ M`, `4 ≤ q`,
`k = M * q³`, `d = M * q`). -/
def ceOps (k d M : ℕ) (hd_lt : 2 * d < 2 * k)
    (t : Fin (2 * k + 2 * d)) : DynamicOp (Option (Fin (2 * k + M))) :=
  if h1 : t.1 < 2 * k - 1 then
    .insert (some ⟨t.1, by omega⟩)
  else if h2 : t.1 = 2 * k - 1 then
    .insert none
  else if h3 : t.1 = 2 * k then
    .insert (some ⟨2 * k - 1, by omega⟩)
  else if h4 : t.1 = 2 * k + 1 then
    .delete none
  else if h5 : t.1 ≤ 2 * k + d then
    .delete (some ⟨t.1 - (2 * k + 2), by omega⟩)
  else if h6 : t.1 < 2 * k + d + M then
    .insert (some ⟨2 * k + (t.1 - (2 * k + d + 1)), by omega⟩)
  else
    .delete (some ⟨d - 1 + (t.1 - (2 * k + d + M)), by omega⟩)

/-- Exact membership characterization of `activeSetBeforeAux (ceOps ...)` at every time
`t ≤ 2 * k + 2 * d`. -/
private theorem mem_activeSetBeforeAux_ceOps (k d M : ℕ) (hk : 1 ≤ k) (hd : 2 ≤ d)
    (hM : 1 ≤ M) (hd_lt : 2 * d < 2 * k) (hMd : M ≤ d) :
    ∀ t ≤ 2 * k + 2 * d, ∀ x : Option (Fin (2 * k + M)),
      x ∈ activeSetBeforeAux (ceOps k d M hd_lt) t ↔
        match x with
        | none => 2 * k ≤ t ∧ t ≤ 2 * k + 1
        | some i =>
          (i.1 < 2 * k - 1 ∧ i.1 < t ∧
            (t ≤ 2 * k + 2 + i.1 ∨ 2 * k + d < 2 * k + 2 + i.1) ∧
            (i.1 < d - 1 ∨ t ≤ 2 * k + d + M + (i.1 - (d - 1)))) ∨
          (i.1 = 2 * k - 1 ∧ 2 * k + 1 ≤ t) ∨
          (2 * k ≤ i.1 ∧ i.1 < 2 * k + M - 1 ∧ 2 * k + d + 1 + (i.1 - 2 * k) < t) := by
  intro t ht
  induction t with
  | zero =>
    intro x
    cases x with
    | none => simp [activeSetBeforeAux_zero]; omega
    | some i => simp [activeSetBeforeAux_zero]
  | succ t ih =>
    intro x
    have ht_lt : t < 2 * k + 2 * d := by omega
    rw [activeSetBeforeAux_succ_of_lt (ceOps k d M hd_lt) ht_lt]
    have hop_def : ceOps k d M hd_lt ⟨t, ht_lt⟩ =
        if h1 : t < 2 * k - 1 then .insert (some ⟨t, by omega⟩)
        else if h2 : t = 2 * k - 1 then .insert none
        else if h3 : t = 2 * k then .insert (some ⟨2 * k - 1, by omega⟩)
        else if h4 : t = 2 * k + 1 then .delete none
        else if h5 : t ≤ 2 * k + d then .delete (some ⟨t - (2 * k + 2), by omega⟩)
        else if h6 : t < 2 * k + d + M then .insert (some ⟨2 * k + (t - (2 * k + d + 1)), by omega⟩)
        else .delete (some ⟨d - 1 + (t - (2 * k + d + M)), by omega⟩) := rfl
    rw [hop_def]
    have hih := ih (by omega) x
    by_cases h1 : t < 2 * k - 1
    · rw [dite_eq_left_of_eq_true (eq_true h1)]
      simp only [applyDynamicOp_insert, Finset.mem_insert, hih]
      cases x with
      | none => simp; omega
      | some i =>
        simp only [Option.some.injEq, Fin.ext_iff]
        omega
    · rw [dite_eq_right_of_eq_false (eq_false h1)]
      by_cases h2 : t = 2 * k - 1
      · rw [dite_eq_left_of_eq_true (eq_true h2)]
        simp only [applyDynamicOp_insert, Finset.mem_insert, hih]
        cases x with
        | none => simp; omega
        | some i => simp; omega
      · rw [dite_eq_right_of_eq_false (eq_false h2)]
        by_cases h3 : t = 2 * k
        · rw [dite_eq_left_of_eq_true (eq_true h3)]
          simp only [applyDynamicOp_insert, Finset.mem_insert, hih]
          cases x with
          | none => simp; omega
          | some i =>
            simp only [Option.some.injEq, Fin.ext_iff]
            omega
        · rw [dite_eq_right_of_eq_false (eq_false h3)]
          by_cases h4 : t = 2 * k + 1
          · rw [dite_eq_left_of_eq_true (eq_true h4)]
            simp only [applyDynamicOp_delete, Finset.mem_erase, hih]
            cases x with
            | none => simp; omega
            | some i => simp; omega
          · rw [dite_eq_right_of_eq_false (eq_false h4)]
            by_cases h5 : t ≤ 2 * k + d
            · rw [dite_eq_left_of_eq_true (eq_true h5)]
              simp only [applyDynamicOp_delete, Finset.mem_erase, hih]
              cases x with
              | none => simp; omega
              | some i =>
                simp only [ne_eq, Option.some.injEq, Fin.ext_iff]
                omega
            · rw [dite_eq_right_of_eq_false (eq_false h5)]
              by_cases h6 : t < 2 * k + d + M
              · rw [dite_eq_left_of_eq_true (eq_true h6)]
                simp only [applyDynamicOp_insert, Finset.mem_insert, hih]
                cases x with
                | none => simp; omega
                | some i =>
                  simp only [Option.some.injEq, Fin.ext_iff]
                  omega
              · rw [dite_eq_right_of_eq_false (eq_false h6)]
                simp only [applyDynamicOp_delete, Finset.mem_erase, hih]
                cases x with
                | none => simp; omega
                | some i =>
                  simp only [ne_eq, Option.some.injEq, Fin.ext_iff]
                  omega

/-- Valid fully dynamic stream `ceStream` for the counterexample (no re-insertions, every deletion
targets a currently active element). -/
def ceStream (k d M : ℕ) (hk : 1 ≤ k) (hd : 2 ≤ d) (hM : 1 ≤ M)
    (hd_lt : 2 * d < 2 * k) (hMd : M ≤ d) :
    DynamicStream (Option (Fin (2 * k + M))) (2 * k + 2 * d) where
  ops := ceOps k d M hd_lt
  insert_fresh := by
    intro t x hx s hst hsx
    have hlt : s.1 < t.1 := hst
    unfold ceOps at hx hsx
    split_ifs at hx <;> cases hx <;> split_ifs at hsx <;> grind
  delete_active := by
    intro t x hx
    rw [mem_activeSetBeforeAux_ceOps k d M hk hd hM hd_lt hMd t.1 (le_of_lt t.2)]
    unfold ceOps at hx
    split_ifs at hx <;> cases hx
    all_goals
      dsimp only
      omega

/-- Triangle-inequality lower bound over a length-`w` window `[t₂, t₂ + w)`:
if `alg (t₂ - 1) = ∅` and `I ⊆ alg (t₂ + w - 1)`, then
`|I| ≤ ∑_{j < w} |alg (t₂ + j) ∆ prevAlg alg (t₂ + j)|`. -/
private theorem card_le_sum_symmDiff_window {α : Type*} [DecidableEq α]
    (alg : ℕ → Finset α) (t₂ w : ℕ) (ht₂ : 0 < t₂) (hw : 0 < w)
    (hprev0 : alg (t₂ - 1) = ∅) :
    (alg (t₂ + w - 1)).card ≤
      ∑ j ∈ Finset.range w, (alg (t₂ + j) ∆ prevAlg alg (t₂ + j)).card := by
  have hrec : ∀ m : ℕ, 0 < m →
      (alg (t₂ + m - 1)).card ≤
        ∑ j ∈ Finset.range m, (alg (t₂ + j) ∆ prevAlg alg (t₂ + j)).card := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro _
      cases m with
      | zero =>
        simp only [zero_add, Finset.sum_range_one, Nat.add_zero]
        have hpa : prevAlg alg t₂ = alg (t₂ - 1) := by
          cases t₂ with | zero => omega | succ t' => rfl
        have heq : t₂ + 1 - 1 = t₂ := by omega
        rw [heq, hpa, hprev0, card_symmDiff_empty_right]
      | succ m' =>
        rw [Finset.sum_range_succ]
        have ih' := ih (Nat.succ_pos m')
        have hpa : prevAlg alg (t₂ + (m' + 1)) = alg (t₂ + m') := by
          have : t₂ + (m' + 1) = (t₂ + m') + 1 := by omega
          rw [this]; rfl
        have hidx1 : t₂ + (m' + 1 + 1) - 1 = t₂ + (m' + 1) := by omega
        have hidx2 : t₂ + (m' + 1) - 1 = t₂ + m' := by omega
        rw [hidx1, hpa]
        rw [hidx2] at ih'
        have htri := card_symmDiff_triangle (alg (t₂ + (m' + 1))) (alg (t₂ + m')) ∅
        rw [card_symmDiff_empty_right, card_symmDiff_empty_right] at htri
        omega
  exact hrec w hw

/-- **Formal Case-1 Disproof of the Literal `O(1 / ε²)` Consistency Claim** (`main.tex:714, 933`):
For **every** constant `C : ℝ` and **every** transition-window length `M ≥ 1`, there exist
precision `ε ∈ (0, 1/2)`, cardinality bound `k = M q³`, exact single-level schedule parameters
`P` (`maxLevel = 0`, `d = ε² k = M q`, `w = ε³ k = M`, `P.effEps = ε`), candidate threshold
`s = d / ε = M q²`, iteration count `r = (1 - 2ε) k`, stream length `n` with `P.period ∣ n`,
normalized monotone submodular coverage function `f = ceObj k M`, valid dynamic stream `S`,
and shift `τ = 0` with consecutive transition starts `t₁, t₂ = t₁ + d ∈ T_0` such that:
1. `({none}, ∅)` lies in the support of `robustGreedyPMF f s r (S.activeSet t₁)`;
2. At `t₂ - 1`, `none` has been deleted and no insertions occurred since `t₁`, so the maintained
   non-transition solution satisfies `({none} ∪ ∅) ∩ X_{t₂ - 1} ∪ (X_{t₂ - 1} \ X_{t₁}) = ∅`;
3. Every `(I₂, C₂)` in the support of `robustGreedyPMF f s r (S.activeSet t₂)` has
   `I₂.card = r = (1 - 2ε) k` and `I₂ ⊆ S.activeSet (t₂ + w - 1)`;
4. For **every** sequence `alg : ℕ → Finset _` transitioning from `alg (t₂ - 1) = ∅` to a
   superset of `I₂` over the length-`w = ε³ k` transition window `[t₂, t₂ + w)`, there exists a
   step `t ∈ [t₂, t₂ + w)` (`t < n`) with `C / ε² < |(alg t ∆ prevAlg alg t).card|`. -/
theorem cardinality_inv_sq_consistency_counterexample (C : ℝ) (M : ℕ) (hM : 1 ≤ M) :
    ∃ (ε : ℝ) (k d w s r n : ℕ) (P : ScheduleParams) (τ : Fin P.period)
      (S : DynamicStream (Option (Fin (2 * k + M))) n) (t₁ t₂ : ℕ),
      0 < ε ∧ ε < 1 / 2 ∧
      IsNormMonoSubmod (ceObj k M) ∧
      P.maxLevel = 0 ∧
      P.baseRobust = d ∧ (d : ℝ) = ε ^ 2 * (k : ℝ) ∧
      P.baseWindow = w ∧ w = M ∧ (w : ℝ) = ε ^ 3 * (k : ℝ) ∧
      P.effEps = ε ∧ P.period ∣ n ∧
      (s : ℝ) = (d : ℝ) / ε ∧ (r : ℝ) = (1 - 2 * ε) * (k : ℝ) ∧
      t₁ < t₂ ∧ t₂ + w ≤ n ∧ t₂ = t₁ + d ∧
      isTransStart P τ 0 t₁ ∧ isTransStart P τ 0 t₂ ∧
      ({none}, (∅ : Finset (Option (Fin (2 * k + M))))) ∈
        (robustGreedyPMF (ceObj k M) s r (S.activeSet t₁)).support ∧
      (({none} ∩ S.activeSet (t₂ - 1)) ∪ (S.activeSet (t₂ - 1) \ S.activeSet t₁) = ∅) ∧
      (∀ p ∈ (robustGreedyPMF (ceObj k M) s r (S.activeSet t₂)).support,
        p.1.card = r ∧ p.1 ⊆ S.activeSet (t₂ + w - 1) ∧
        ∀ alg : ℕ → Finset (Option (Fin (2 * k + M))),
          alg (t₂ - 1) = ∅ → p.1 ⊆ alg (t₂ + w - 1) →
          ∃ t, t₂ ≤ t ∧ t < t₂ + w ∧ t < n ∧
            C / ε ^ 2 < ((alg t ∆ prevAlg alg t).card : ℝ)) := by
  let q : ℕ := max 4 (Nat.ceil (2 * max C 0 + 5))
  have hq4 : 4 ≤ q := le_max_left _ _
  have hqC : 2 * max C 0 + 5 ≤ (q : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 4 (Nat.ceil (2 * max C 0 + 5)))
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  let ε : ℝ := (1 : ℝ) / (q : ℝ)
  let k : ℕ := M * q ^ 3
  let d : ℕ := M * q
  let w : ℕ := M
  let s : ℕ := M * q ^ 2
  let r : ℕ := M * (q ^ 3 - 2 * q ^ 2)
  let n : ℕ := 2 * k + 2 * d
  have hq2_le_q3 : 2 * q ^ 2 ≤ q ^ 3 := by nlinarith
  have hk_ge1 : 1 ≤ k := by
    have : 1 ≤ q ^ 3 := by nlinarith
    exact Nat.mul_pos hM this
  have hd_ge2 : 2 ≤ d := by dsimp only [d]; nlinarith
  have hMd : M ≤ d := Nat.le_mul_of_pos_right M (by omega)
  have hd_lt : 2 * d < 2 * k := by
    dsimp only [d, k]
    have : q < q ^ 3 := by nlinarith
    nlinarith
  have hw_lt_d : (0 + 1) * w < d := by dsimp only [w, d]; nlinarith
  let P : ScheduleParams :=
    { maxLevel := 0
      baseRobust := d
      baseWindow := w
      baseWindow_pos := hM
      totalWindow_lt := hw_lt_d }
  let τ : Fin P.period := ⟨0, P.period_pos⟩
  let S := ceStream k d M hk_ge1 hd_ge2 hM hd_lt hMd
  let t₁ : ℕ := 2 * k
  let t₂ : ℕ := 2 * k + d
  have hε0 : 0 < ε := by positivity
  have hε2 : ε < 1 / 2 := by
    dsimp only [ε]
    rw [div_lt_div_iff₀ hq_pos (by norm_num)]
    have : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq4
    linarith
  have hd_eq : (d : ℝ) = ε ^ 2 * (k : ℝ) := by
    dsimp only [d, k, ε]; push_cast; field_simp [ne_of_gt hq_pos]
  have hw_eq : (w : ℝ) = ε ^ 3 * (k : ℝ) := by
    dsimp only [w, k, ε]; push_cast; field_simp [ne_of_gt hq_pos]
  have heff : P.effEps = ε := by
    rw [P.effEps_eq_of_maxLevel_zero rfl]
    dsimp only [P, w, d, ε]
    push_cast
    have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    field_simp [hM_ne, ne_of_gt hq_pos]
  have hp_eq : P.period = d := P.period_eq_baseRobust_of_maxLevel_zero rfl
  have hdvd : P.period ∣ n := by
    refine ⟨2 * q ^ 2 + 2, ?_⟩
    show n = P.period * (2 * q ^ 2 + 2)
    rw [hp_eq]
    dsimp only [n, k, d]
    ring
  have hs_eq : (s : ℝ) = (d : ℝ) / ε := by
    dsimp only [s, d, ε]; push_cast; field_simp [ne_of_gt hq_pos]
  have hr_eq : (r : ℝ) = (1 - 2 * ε) * (k : ℝ) := by
    dsimp only [r, k, ε]
    rw [Nat.cast_mul, Nat.cast_sub hq2_le_q3]
    push_cast
    field_simp [ne_of_gt hq_pos]
  have ht₁_start : isTransStart P τ 0 t₁ := by
    refine ⟨le_rfl, 0, by simp, ?_⟩
    rw [P.baseStart_zero, unshiftedPos_zero_shift P, hp_eq]
    have : t₁ = d * (2 * q ^ 2) := by dsimp only [t₁, k, d]; ring
    rw [this, Nat.mul_mod_right]
  have ht₂_start : isTransStart P τ 0 t₂ := by
    refine ⟨le_rfl, 0, by simp, ?_⟩
    rw [P.baseStart_zero, unshiftedPos_zero_shift P, hp_eq]
    have : t₂ = d * (2 * q ^ 2 + 1) := by dsimp only [t₂, k, d]; ring
    rw [this, Nat.mul_mod_right]
  -- Exact active sets at `t₁`, `t₂ - 1`, `t₂`, and `t₂ + w - 1`
  have hX_t₁ : ∀ x : Option (Fin (2 * k + M)),
      x ∈ S.activeSet t₁ ↔ match x with | none => True | some i => i.1 < 2 * k := by
    intro x
    change x ∈ activeSetBeforeAux (ceOps k d M hd_lt) (t₁ + 1) ↔ _
    rw [mem_activeSetBeforeAux_ceOps k d M hk_ge1 hd_ge2 hM hd_lt hMd (t₁ + 1) (by omega)]
    cases x with
    | none => simp [t₁]
    | some i => simp [t₁]; omega
  have hX_t₂_pred : ∀ x : Option (Fin (2 * k + M)),
      x ∈ S.activeSet (t₂ - 1) ↔
        match x with | none => False | some i => d - 2 ≤ i.1 ∧ i.1 < 2 * k := by
    intro x
    have hidx : t₂ - 1 + 1 = t₂ := by omega
    change x ∈ activeSetBeforeAux (ceOps k d M hd_lt) (t₂ - 1 + 1) ↔ _
    rw [hidx, mem_activeSetBeforeAux_ceOps k d M hk_ge1 hd_ge2 hM hd_lt hMd t₂ (by omega)]
    cases x with
    | none => simp [t₂]; omega
    | some i => simp [t₂]; omega
  have hX_t₂ : ∀ x : Option (Fin (2 * k + M)),
      x ∈ S.activeSet t₂ ↔
        match x with | none => False | some i => d - 1 ≤ i.1 ∧ i.1 < 2 * k := by
    intro x
    change x ∈ activeSetBeforeAux (ceOps k d M hd_lt) (t₂ + 1) ↔ _
    rw [mem_activeSetBeforeAux_ceOps k d M hk_ge1 hd_ge2 hM hd_lt hMd (t₂ + 1) (by omega)]
    cases x with
    | none => simp [t₂]; omega
    | some i => simp [t₂]; omega
  have hX_t₂_sub_end : S.activeSet t₂ ⊆ S.activeSet (t₂ + w - 1) := by
    intro x hx
    rw [hX_t₂] at hx
    have hidx : t₂ + w - 1 + 1 = t₂ + w := by omega
    change x ∈ activeSetBeforeAux (ceOps k d M hd_lt) (t₂ + w - 1 + 1)
    rw [hidx, mem_activeSetBeforeAux_ceOps k d M hk_ge1 hd_ge2 hM hd_lt hMd (t₂ + w) (by omega)]
    cases x with
    | none => exact False.elim hx
    | some i => simp [t₂, w]; omega
  -- Property 1: `({none}, ∅)` is in the support of `robustGreedyPMF (ceObj k M) s r (S.activeSet
  -- t₁)`
  have hsupp₁ : ({none}, (∅ : Finset (Option (Fin (2 * k + M))))) ∈
      (robustGreedyPMF (ceObj k M) s r (S.activeSet t₁)).support := by
    have hr_pos : 1 ≤ r := by
      have h1 : 2 * q ^ 2 + 1 ≤ q ^ 3 := by nlinarith
      exact Nat.mul_pos hM (by omega)
    have hr_succ : r = (r - 1) + 1 := by omega
    rw [hr_succ]
    set Cpos := posCandidates (ceObj k M) ∅ (S.activeSet t₁) with hCpos_def
    have hCpos_eq : Cpos = S.activeSet t₁ := by
      ext x
      rw [mem_posCandidates]
      constructor
      · exact fun h => h.1
      · intro hx
        refine ⟨hx, ?_⟩
        cases x with
        | none =>
          rw [ceObj_marginal_empty_none]
          exact_mod_cast (by omega : 0 < 2 * k)
        | some i =>
          rw [ceObj_marginal_of_notMem_none k M (by simp) (by simp)]
          norm_num
    have hcard_t₁ : (S.activeSet t₁).card = 2 * k + 1 := by
      let mkElem : {j : ℕ // j ∈ Finset.range (2 * k)} → Option (Fin (2 * k + M)) :=
        fun j => some ⟨j.1, lt_of_lt_of_le (Finset.mem_range.mp j.2) (Nat.le_add_right _ _)⟩
      have hsub : insert (none : Option (Fin (2 * k + M)))
          ((Finset.range (2 * k)).attach.image mkElem) = S.activeSet t₁ := by
        ext x
        rw [hX_t₁, Finset.mem_insert, Finset.mem_image]
        cases x with
        | none => simp
        | some i =>
          simp only [mkElem, reduceCtorEq, false_or, Option.some.injEq, Fin.ext_iff]
          constructor
          · rintro ⟨⟨j, hj⟩, _, rfl⟩; exact Finset.mem_range.mp hj
          · intro hi; exact ⟨⟨i.1, Finset.mem_range.mpr hi⟩, Finset.mem_attach _ _, rfl⟩
      rw [← hsub, Finset.card_insert_of_notMem (by simp [mkElem])]
      have hinj : Function.Injective mkElem := by
        intro a b hab
        simp only [mkElem, Option.some.injEq, Fin.ext_iff] at hab
        exact Subtype.ext hab
      rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, Finset.card_range]
    have hs_pos : 0 < s := by
      have : 0 < q ^ 2 := by nlinarith
      exact Nat.mul_pos hM this
    have hs_lt : s < Cpos.card := by
      rw [hCpos_eq, hcard_t₁]
      dsimp only [s, k]
      nlinarith
    set C' := topCandidates (ceObj k M) ∅ Cpos s with hC'_def
    have hC'_card : C'.card = s := by rw [card_topCandidates, Nat.min_eq_right (le_of_lt hs_lt)]
    have hC'_ne : C'.Nonempty := Finset.card_pos.mp (by omega)
    have hnone_mem : none ∈ C' := by
      by_contra hnot
      obtain ⟨x, hx⟩ := hC'_ne
      have hnone_pos : none ∈ Cpos := by rw [hCpos_eq, hX_t₁]; trivial
      have hge := topCandidates_ge (ceObj k M) ∅ Cpos s x hx none (Finset.mem_sdiff.mpr ⟨hnone_pos,
        hnot⟩)
      cases x with
      | none => exact hnot hx
      | some i =>
        rw [ceObj_marginal_empty_none, ceObj_marginal_of_notMem_none k M (by simp) (by simp)] at hge
        have : (2 : ℝ) ≤ (2 * k : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * k)
        linarith
    apply mem_support_robustGreedyPMF_step hs_pos hs_lt hnone_mem
    have hpos_empty : posCandidates (ceObj k M) {none} Cpos = ∅ := by
      ext x
      simp only [mem_posCandidates, Finset.notMem_empty, iff_false, not_and]
      intro hx
      rw [hCpos_eq, hX_t₁] at hx
      have hx' : ∀ i, x = some i → i.1 < 2 * k := by
        intro i hxi
        subst hxi
        exact hx
      rw [ceObj_marginal_singleton_none k M hx']
      linarith
    cases hrm : r - 1 with
    | zero =>
      rw [robustGreedyLoop_zero, ← hCpos_def, hpos_empty,
        topCandidates_eq_self_of_card_le _ _ _ (Nat.zero_le s)]
      simp
    | succ r' =>
      have hle : (posCandidates (ceObj k M) {none} Cpos).card ≤ s := by
        rw [hpos_empty]; simp
      rw [← hCpos_def, robustGreedyLoop_succ_of_le (ceObj k M) r' {none} Cpos hle, hpos_empty,
        PMF.mem_support_pure_iff]
  -- Property 2: At `t₂ - 1`, `({none} ∩ X_{t₂ - 1}) ∪ (X_{t₂ - 1} \ X_{t₁}) = ∅`
  have hprev_empty :
      (({none} ∩ S.activeSet (t₂ - 1)) ∪ (S.activeSet (t₂ - 1) \ S.activeSet t₁) :
        Finset (Option (Fin (2 * k + M)))) = ∅ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_singleton, Finset.mem_sdiff,
      Finset.notMem_empty, iff_false, hX_t₂_pred, hX_t₁]
    cases x with
    | none => simp
    | some i =>
      rintro (⟨h1, _⟩ | ⟨⟨_, h2⟩, h3⟩)
      · cases h1
      · exact h3 h2
  -- Property 3 & 4: At `t₂`, every `p ∈ (robustGreedyPMF ...).support` has `p.1.card = r`
  have hcard_t₂ : (S.activeSet t₂).card = 2 * k - (d - 1) := by
    have hbij : (S.activeSet t₂).card = (Finset.Ico (d - 1) (2 * k)).card := by
      apply Finset.card_bij (fun x hx => match x with | none => 0 | some i => i.1)
      · intro x hx
        rw [hX_t₂] at hx
        cases x with
        | none => exact False.elim hx
        | some i => exact Finset.mem_Ico.mpr hx
      · intro x₁ hx₁ x₂ hx₂ heq
        rw [hX_t₂] at hx₁ hx₂
        cases x₁ with
        | none => exact False.elim hx₁
        | some i₁ =>
          cases x₂ with
          | none => exact False.elim hx₂
          | some i₂ => exact congrArg some (Fin.ext heq)
      · intro j hj
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hj
        exact ⟨some ⟨j, by omega⟩, (hX_t₂ _).mpr ⟨hlo, hhi⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
  refine ⟨ε, k, d, w, s, r, n, P, τ, S, t₁, t₂, hε0, hε2, ceObj_isNormMonoSubmod k M,
    rfl, rfl, hd_eq, rfl, rfl, hw_eq, heff, hdvd, hs_eq, hr_eq, by omega, by omega, rfl,
    ht₁_start, ht₂_start, hsupp₁, hprev_empty, ?_⟩
  intro p hp
  have hs_pos : 0 < s := by
    have : 0 < q ^ 2 := by nlinarith
    exact Nat.mul_pos hM this
  have hnone_not_t₂ : none ∉ S.activeSet t₂ := by rw [hX_t₂]; simp
  have hpos_t₂ : ∀ J ⊆ S.activeSet t₂,
      ∀ u ∈ S.activeSet t₂ \ J, 0 < marginalGain (ceObj k M) J u := by
    intro J hJ u hu
    rw [Finset.mem_sdiff] at hu
    have hnone_J : none ∉ J := fun h => hnone_not_t₂ (hJ h)
    cases u with
    | none => exact False.elim (hnone_not_t₂ hu.1)
    | some i =>
      rw [ceObj_marginal_of_notMem_none k M hnone_J hu.2]
      norm_num
  have hcard_gt : r + s < (S.activeSet t₂).card := by
    rw [hcard_t₂]
    dsimp only [r, s, k, d]
    have hq_lt : q < q ^ 3 := by nlinarith
    have hmq_lt : M * q < M * q ^ 3 := Nat.mul_lt_mul_of_pos_left hq_lt hM
    have h1 : M * (q ^ 3 - 2 * q ^ 2) + M * q ^ 2 ≤ M * q ^ 3 := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left M (by omega)
    omega
  have hp1_card : p.1.card = r :=
    robustGreedyPMF_card_fst_of_pos hs_pos hpos_t₂ hcard_gt hp
  have hp1_sub : p.1 ⊆ S.activeSet (t₂ + w - 1) :=
    Finset.Subset.trans (robustGreedyPMF_spec (ceObj_isNormMonoSubmod k M) hs_pos hp).1
      hX_t₂_sub_end
  refine ⟨hp1_card, hp1_sub, ?_⟩
  intro alg halg_prev hp1_alg
  by_contra hall
  push Not at hall
  have hsum_bound :
      ((∑ j ∈ Finset.range w, (alg (t₂ + j) ∆ prevAlg alg (t₂ + j)).card : ℕ) : ℝ) ≤
        (w : ℝ) * (C / ε ^ 2) := by
    rw [Nat.cast_sum]
    calc
      ∑ j ∈ Finset.range w, ((alg (t₂ + j) ∆ prevAlg alg (t₂ + j)).card : ℝ)
          ≤ ∑ _j ∈ Finset.range w, (C / ε ^ 2) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjw : j < w := Finset.mem_range.mp hj
        exact hall (t₂ + j) (Nat.le_add_right _ _) (by omega) (by omega)
      _ = (w : ℝ) * (C / ε ^ 2) := by simp
  have hwin := card_le_sum_symmDiff_window alg t₂ w (by omega) hM halg_prev
  have hr_le_sum : (r : ℝ) ≤ (w : ℝ) * (C / ε ^ 2) := by
    have h1 : r ≤ (alg (t₂ + w - 1)).card := hp1_card ▸ Finset.card_le_card hp1_alg
    have h2 : (r : ℝ) ≤ ((∑ j ∈ Finset.range w,
        (alg (t₂ + j) ∆ prevAlg alg (t₂ + j)).card : ℕ) : ℝ) := by
      exact_mod_cast le_trans h1 hwin
    linarith
  have hw_C : (w : ℝ) * (C / ε ^ 2) = (M : ℝ) * (C * (q : ℝ) ^ 2) := by
    dsimp only [w, ε]; field_simp [ne_of_gt hq_pos]
  have hr_exp : (r : ℝ) = (M : ℝ) * (((q : ℝ) - 2) * (q : ℝ) ^ 2) := by
    dsimp only [r]
    rw [Nat.cast_mul, Nat.cast_sub hq2_le_q3]
    push_cast
    ring
  rw [hw_C, hr_exp] at hr_le_sum
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hq2_pos_r : (0 : ℝ) < (q : ℝ) ^ 2 := pow_pos hq_pos 2
  have hq_sub_le : (q : ℝ) - 2 ≤ C := by
    have h1 : ((q : ℝ) - 2) * (q : ℝ) ^ 2 ≤ C * (q : ℝ) ^ 2 :=
      le_of_mul_le_mul_left hr_le_sum hM_pos_r
    exact le_of_mul_le_mul_right h1 hq2_pos_r
  have hC_le : C ≤ max C 0 := le_max_left C 0
  have hmax_nn : 0 ≤ max C 0 := le_max_right C 0
  linarith

end CounterexampleConstruction

end

end Papers.arxiv_2606_04946
