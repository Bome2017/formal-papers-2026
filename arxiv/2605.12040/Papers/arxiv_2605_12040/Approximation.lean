module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleni Batziou, Georgios Birmpas, Georgios
   Chionas, Piotr Krysta, "Position Auctions with a Capacity Constraint", arXiv:2605.12040,
   https://arxiv.org/abs/2605.12040. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12040.Defs
public import Papers.arxiv_2605_12040.AugmGreedy
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Approximation Guarantees for Augmented Greedy Mechanisms

Formalizes Section 3.1 (`lem:rearlemma`, `lem:main_apprx`, `thm:main_approx` upper bound) and
the 12-approximation upper bound of Section 4 (`prop:ubfix`) from *Position Auctions with a
Capacity Constraint* (`arXiv:2605.12040`).

## Main results

* `rearrangement_inequality`: **Lemma 1 (`lem:rearlemma`, `main.tex:362-364`)**, density and size
  dominance imply value dominance (plus weak-inequality variant `rearrangement_inequality_le`).
* `unified_approx_of_usedCap_le` and `lemma_main_approx`: **Lemma 2 (`lem:main_apprx`,
  `main.tex:388-390`)**, proving `v(M) ≤ 2 · v(M^G) + v(G(v_max))` for every feasible matching
  `M` with used capacity at most `W^G`, uniformly for repaired Mechanism 1 and Mechanism 3.
* `unified_three_plus_three_bound`, `theorem_main_approx_upper`: **Theorem 1 (`thm:main_approx`,
  `main.tex:412-414`)**, proving that Mechanism 2 (with repaired Mechanism 1) achieves an expected
  6-approximation to optimal social welfare.
* `prop_ubfix_approx_upper`: **Proposition 3 (`prop:ubfix`, `main.tex:576-578`, approximation
  upper bound)**, proving directly that Mechanism 4 achieves an expected 12-approximation for
  general capacity-constrained matching.
-/

public section

namespace Papers.arxiv_2605_12040

/-! ### Lemma 1: Rearrangement Inequality (`lem:rearlemma`) -/

/-- Weak-inequality rearrangement bound: if every element in `A` has density at least every element
in `B` and `∑_{j ∈ A} s_j ≥ ∑_{k ∈ B} s_k` with positive sizes, then
`∑_{j ∈ A} v_j ≥ ∑_{k ∈ B} v_k`. -/
theorem rearrangement_inequality_le {α β : Type*} (A : Finset α) (B : Finset β)
    (vA sA : α → ℝ) (vB sB : β → ℝ)
    (hsA : ∀ a ∈ A, 0 < sA a) (hsB : ∀ b ∈ B, 0 < sB b)
    (hvB : ∀ b ∈ B, 0 ≤ vB b) (hvA : ∀ a ∈ A, 0 ≤ vA a)
    (hd : ∀ a ∈ A, ∀ b ∈ B, vB b / sB b ≤ vA a / sA a)
    (hsize : ∑ b ∈ B, sB b ≤ ∑ a ∈ A, sA a) :
    ∑ b ∈ B, vB b ≤ ∑ a ∈ A, vA a := by
  by_cases hA : A.Nonempty
  · obtain ⟨a₀, ha₀, hmin⟩ := A.exists_min_image (fun a ↦ vA a / sA a) hA
    set m := vA a₀ / sA a₀
    have hm0 : 0 ≤ m := div_nonneg (hvA a₀ ha₀) (hsA a₀ ha₀).le
    have hB : ∑ b ∈ B, vB b ≤ m * ∑ b ∈ B, sB b := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b hb ↦ ?_
      have hbd : vB b / sB b ≤ m := hd a₀ ha₀ b hb
      have hsb : 0 < sB b := hsB b hb
      calc vB b = (vB b / sB b) * sB b := by field_simp
        _ ≤ m * sB b := mul_le_mul_of_nonneg_right hbd hsb.le
    have hA_lb : m * ∑ a ∈ A, sA a ≤ ∑ a ∈ A, vA a := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha ↦ ?_
      have had : m ≤ vA a / sA a := hmin a ha
      have hsa : 0 < sA a := hsA a ha
      calc m * sA a ≤ (vA a / sA a) * sA a := mul_le_mul_of_nonneg_right had hsa.le
        _ = vA a := by field_simp
    calc ∑ b ∈ B, vB b ≤ m * ∑ b ∈ B, sB b := hB
      _ ≤ m * ∑ a ∈ A, sA a := mul_le_mul_of_nonneg_left hsize hm0
      _ ≤ ∑ a ∈ A, vA a := hA_lb
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    subst hA
    simp only [Finset.sum_empty] at hsize ⊢
    by_cases hB : B.Nonempty
    · obtain ⟨b₀, hb₀⟩ := hB
      have hpos : 0 < ∑ b ∈ B, sB b :=
        Finset.sum_pos (fun b hb ↦ hsB b hb) ⟨b₀, hb₀⟩
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hB
      subst hB
      simp

/-- **Lemma 1 (`lem:rearlemma`, `main.tex:362-364`)**: Rearrangement Inequality for two sets `A, B`
of elements with positive values and sizes, strict density dominance `d_j > d_k` (which
automatically implies `Disjoint A B`), and size dominance `∑_{j ∈ A} s_j ≥ ∑_{k ∈ B} s_k`. -/
theorem rearrangement_inequality {α : Type*} (A B : Finset α)
    (v s : α → ℝ)
    (hvA : ∀ a ∈ A, 0 < v a) (hsA : ∀ a ∈ A, 0 < s a)
    (hvB : ∀ b ∈ B, 0 < v b) (hsB : ∀ b ∈ B, 0 < s b)
    (hd : ∀ a ∈ A, ∀ b ∈ B, v b / s b < v a / s a)
    (hsize : ∑ b ∈ B, s b ≤ ∑ a ∈ A, s a) :
    ∑ b ∈ B, v b ≤ ∑ a ∈ A, v a :=
  rearrangement_inequality_le A B v s v s hsA hsB (fun b hb ↦ (hvB b hb).le)
    (fun a ha ↦ (hvA a ha).le) (fun a ha b hb ↦ (hd a ha b hb).le) hsize

/-! ### Unified Invariants for Repaired Mechanism 1 and Mechanism 3 -/

/-- Modes whose replacement rule accepts every strict value improvement and halts on capacity
overflow: repaired Mechanism 1 (`.mech1Repaired`) and Mechanism 3 (`.mech3Fix`). -/
@[expose] def IsGoodApproxMode (mode : AugmGreedyMode) : Prop :=
  mode = .mech1Repaired ∨ mode = .mech3Fix

private theorem goodMode_stopOnFail {mode : AugmGreedyMode} (h : IsGoodApproxMode mode) :
    mode.stopOnFail = true := by
  rcases h with rfl | rfl <;> rfl

private theorem goodMode_val_le_of_replaces {n k : ℕ} {mode : AugmGreedyMode}
    (h : IsGoodApproxMode mode) {inst : MatchingInstance n k} {i ip : Fin n} {j : Fin k}
    (hrep : mode.replaces inst i ip j) : inst.val ip j ≤ inst.val i j := by
  rcases h with rfl | rfl
  · exact hrep.le
  · rcases hrep with hlt | ⟨heq, _⟩ | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.ge
    · exact heq.ge

private theorem goodMode_replaces_of_lt {n k : ℕ} {mode : AugmGreedyMode}
    (h : IsGoodApproxMode mode) {inst : MatchingInstance n k} {i ip : Fin n} {j : Fin k}
    (hlt : inst.val ip j < inst.val i j) : mode.replaces inst i ip j := by
  rcases h with rfl | rfl
  · exact hlt
  · exact Or.inl hlt

private theorem goodMode_remCap_lt_of_not_fits {mode : AugmGreedyMode}
    (h : IsGoodApproxMode mode) {w s_i s_ip : ℝ} (hsip : 0 < s_ip)
    (hnf : ¬ mode.fitsOccupied w s_i s_ip) : w < s_i := by
  rcases h with rfl | rfl
  · simp only [AugmGreedyMode.fitsOccupied_mech1Repaired, not_le] at hnf
    linarith
  · simp only [AugmGreedyMode.fitsOccupied_mech3Fix, not_le] at hnf
    exact hnf

/-- Every examined pair stays examined, and for every examined pair `(i, j)`, position `j` is
occupied by some agent with value at least `inst.val i j`. -/
theorem augmGreedyTrace_examined_val_le {n k : ℕ} {mode : AugmGreedyMode}
    (hmode : IsGoodApproxMode mode) (inst : MatchingInstance n k) (t : ℕ) :
    ∀ p ∈ (augmGreedyTrace mode inst t).examined,
      ∃ a : Fin n, (augmGreedyTrace mode inst t).occ p.2 = some a ∧
        inst.val p.1 p.2 ≤ inst.val a p.2 := by
  induction t with
  | zero =>
    intro p hp; simp [augmGreedyTrace_zero] at hp
  | succ t ih =>
    rw [augmGreedyTrace_succ]
    set st := augmGreedyTrace mode inst t
    cases hhalt : st.halted with
    | true =>
      rw [augmGreedyStep_of_halted mode inst hhalt]; exact ih
    | false =>
      by_cases hne : st.active.Nonempty
      · set p := minPair inst st.active hne
        have hp : minPair inst st.active hne = p := rfl
        cases hj : st.occ p.2 with
        | none =>
          by_cases hfit : inst.size p.1 ≤ st.remCap
          · rw [augmGreedyStep_none_fit mode inst hhalt hne hp hj hfit]; dsimp only
            intro q hq
            rcases Finset.mem_insert.1 hq with rfl | hq'
            · exact ⟨p.1, by rw [Function.update_self], le_rfl⟩
            · obtain ⟨a, ha, hle⟩ := ih q hq'
              have hne_j : q.2 ≠ p.2 := fun heq ↦ by rw [heq, hj] at ha; cases ha
              exact ⟨a, by rw [Function.update_of_ne hne_j]; exact ha, hle⟩
          · rw [augmGreedyStep_none_fail_stop mode inst hhalt hne hp hj hfit
              (goodMode_stopOnFail hmode)]
            exact ih
        | some ip =>
          by_cases hfit : mode.fitsOccupied st.remCap (inst.size p.1) (inst.size ip)
          · by_cases hrep : mode.replaces inst p.1 ip p.2
            · rw [augmGreedyStep_some_replace mode inst hhalt hne hp hj hfit hrep]; dsimp only
              intro q hq
              rcases Finset.mem_insert.1 hq with rfl | hq'
              · exact ⟨p.1, by rw [Function.update_self], le_rfl⟩
              · obtain ⟨a, ha, hle⟩ := ih q hq'
                by_cases hjeq : q.2 = p.2
                · rw [hjeq, hj] at ha; cases ha
                  refine ⟨p.1, by rw [hjeq, Function.update_self], ?_⟩
                  rw [hjeq] at hle ⊢
                  exact le_trans hle (goodMode_val_le_of_replaces hmode hrep)
                · exact ⟨a, by rw [Function.update_of_ne hjeq]; exact ha, hle⟩
            · rw [augmGreedyStep_some_reject mode inst hhalt hne hp hj hfit hrep]
              intro q hq
              rcases Finset.mem_insert.1 hq with rfl | hq'
              · have hle : inst.val p.1 p.2 ≤ inst.val ip p.2 := by
                  by_contra hlt
                  exact hrep (goodMode_replaces_of_lt hmode (lt_of_not_ge hlt))
                exact ⟨ip, hj, hle⟩
              · exact ih q hq'
          · rw [augmGreedyStep_some_fail_stop mode inst hhalt hne hp hj hfit
              (goodMode_stopOnFail hmode)]
            exact ih
      · rw [augmGreedyStep_of_empty mode inst hhalt hne]; exact ih

/-- Examined sets are monotonically increasing along the trace. -/
theorem augmGreedyTrace_examined_mono {n k : ℕ} (mode : AugmGreedyMode)
    (inst : MatchingInstance n k) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    (augmGreedyTrace mode inst t₁).examined ⊆ (augmGreedyTrace mode inst t₂).examined := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => exact Finset.Subset.refl _
  | succ d ih =>
    refine Finset.Subset.trans ih ?_
    rw [Nat.add_succ, augmGreedyTrace_succ]
    exact augmGreedyStep_cases mode inst (augmGreedyTrace mode inst (t₁ + d))
      (fun s ↦ (augmGreedyTrace mode inst (t₁ + d)).examined ⊆ s.examined)
      (fun _ ↦ Finset.Subset.refl _) (fun _ _ ↦ Finset.Subset.refl _)
      (fun _ _ _ _ _ _ ↦ Finset.subset_insert _ _) (fun _ _ _ _ _ ↦ Finset.Subset.refl _)
      (fun _ _ _ _ ↦ Finset.subset_insert _ _)
      (fun _ _ _ _ _ _ _ _ ↦ Finset.subset_insert _ _)

private theorem augmGreedyTrace_stopPair_none_of_not_halted {n k : ℕ} {mode : AugmGreedyMode}
    (inst : MatchingInstance n k) (t : ℕ)
    (hh : (augmGreedyTrace mode inst t).halted = false) :
    (augmGreedyTrace mode inst t).stopPair = none := by
  induction t with
  | zero => rfl
  | succ s ihs =>
    rw [augmGreedyTrace_succ] at hh ⊢
    exact augmGreedyStep_cases mode inst (augmGreedyTrace mode inst s)
      (fun st ↦ st.halted = false → st.stopPair = none)
      (fun hh' h ↦ absurd (hh'.symm.trans h) Bool.noConfusion)
      (fun _ _ h ↦ absurd h Bool.noConfusion)
      (fun _ _ _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ h ↦ absurd h Bool.noConfusion)
      (fun hh' _ _ _ _ ↦ ihs hh') (fun _ _ _ _ _ _ _ _ _ ↦ rfl) hh

/-- Stopping-state invariant for halting modes: whenever the trace has halted, either `active = ∅`
(and `stopPair = none`) or `stopPair = some p` where `p` is the minimum of `active` and
`st.remCap < inst.size p.1`. -/
theorem augmGreedyTrace_halted_spec {n k : ℕ} {mode : AugmGreedyMode}
    (hmode : IsGoodApproxMode mode) (inst : MatchingInstance n k)
    (hsize : ∀ i, 0 < inst.size i) (t : ℕ) :
    let st := augmGreedyTrace mode inst t
    st.halted = true →
      (st.stopPair = none ∧ st.active = ∅) ∨
      (∃ p : Fin n × Fin k, st.stopPair = some p ∧ p ∈ st.active ∧
        (∀ q ∈ st.active, q = p ∨ pairLt inst p q) ∧ st.remCap < inst.size p.1) := by
  dsimp only
  induction t with
  | zero => intro h; simp [augmGreedyTrace_zero] at h
  | succ t ih =>
    intro h
    rw [augmGreedyTrace_succ] at h ⊢
    set st := augmGreedyTrace mode inst t
    cases hhalt : st.halted with
    | true => rw [augmGreedyStep_of_halted mode inst hhalt]; exact ih hhalt
    | false =>
      by_cases hne : st.active.Nonempty
      · set p := minPair inst st.active hne
        have hp : minPair inst st.active hne = p := rfl
        cases hj : st.occ p.2 with
        | none =>
          by_cases hfit : inst.size p.1 ≤ st.remCap
          · rw [augmGreedyStep_none_fit mode inst hhalt hne hp hj hfit] at h
            exact absurd h Bool.false_ne_true
          · rw [augmGreedyStep_none_fail_stop mode inst hhalt hne hp hj hfit
              (goodMode_stopOnFail hmode)]
            exact Or.inr ⟨p, rfl, minPair_mem inst st.active hne,
              fun q hq ↦ minPair_le inst st.active hne hq, lt_of_not_ge hfit⟩
        | some ip =>
          by_cases hfit : mode.fitsOccupied st.remCap (inst.size p.1) (inst.size ip)
          · by_cases hrep : mode.replaces inst p.1 ip p.2
            · rw [augmGreedyStep_some_replace mode inst hhalt hne hp hj hfit hrep] at h
              exact absurd h Bool.false_ne_true
            · rw [augmGreedyStep_some_reject mode inst hhalt hne hp hj hfit hrep] at h
              exact absurd (hhalt.symm.trans h) Bool.false_ne_true
          · rw [augmGreedyStep_some_fail_stop mode inst hhalt hne hp hj hfit
              (goodMode_stopOnFail hmode)]
            exact Or.inr ⟨p, rfl, minPair_mem inst st.active hne,
              fun q hq ↦ minPair_le inst st.active hne hq,
              goodMode_remCap_lt_of_not_fits hmode (hsize ip) hfit⟩
      · rw [augmGreedyStep_of_empty mode inst hhalt hne]
        exact Or.inl ⟨augmGreedyTrace_stopPair_none_of_not_halted inst t hhalt,
          Finset.not_nonempty_iff_eq_empty.1 hne⟩

/-- Every pair `(i, j)` in `examined` at step `t` was popped as the minimum of `active` at some
earlier step `t₀ < t`. -/
theorem exists_pop_step_of_mem_examined {n k : ℕ} (mode : AugmGreedyMode)
    (inst : MatchingInstance n k) {t : ℕ} {p : Fin n × Fin k}
    (hp : p ∈ (augmGreedyTrace mode inst t).examined) :
    ∃ t₀ < t,
      let st := augmGreedyTrace mode inst t₀
      st.halted = false ∧
      ∃ hne : st.active.Nonempty, minPair inst st.active hne = p ∧
        (∀ q ∈ st.active, q = p ∨ pairLt inst p q) := by
  induction t with
  | zero => simp [augmGreedyTrace_zero] at hp
  | succ t ih =>
    by_cases hprev : p ∈ (augmGreedyTrace mode inst t).examined
    · obtain ⟨t₀, ht₀, hrest⟩ := ih hprev
      exact ⟨t₀, Nat.lt_succ_of_lt ht₀, hrest⟩
    · refine ⟨t, Nat.lt_succ_self t, ?_⟩
      rw [augmGreedyTrace_succ] at hp
      set st := augmGreedyTrace mode inst t
      have hfrom : ∀ (hh : st.halted = false) (hne : st.active.Nonempty) (p' : Fin n × Fin k),
          minPair inst st.active hne = p' → p ∈ insert p' st.examined →
          st.halted = false ∧ ∃ hne : st.active.Nonempty, minPair inst st.active hne = p ∧
            (∀ q ∈ st.active, q = p ∨ pairLt inst p q) := by
        intro hh hne p' hp' hmem
        rcases Finset.mem_insert.1 hmem with rfl | hmem'
        · exact ⟨hh, hne, hp', fun q hq ↦ hp' ▸ minPair_le inst st.active hne hq⟩
        · exact absurd hmem' hprev
      exact augmGreedyStep_cases mode inst st
        (fun s ↦ p ∈ s.examined → st.halted = false ∧
          ∃ hne : st.active.Nonempty, minPair inst st.active hne = p ∧
            (∀ q ∈ st.active, q = p ∨ pairLt inst p q))
        (fun _ h ↦ absurd h hprev) (fun _ _ h ↦ absurd h hprev)
        (fun hh hne p' hp' _ _ h ↦ hfrom hh hne p' hp' h)
        (fun _ _ _ _ _ h ↦ absurd h hprev)
        (fun hh hne p' hp' h ↦ hfrom hh hne p' hp' h)
        (fun hh hne p' hp' _ _ _ _ h ↦ hfrom hh hne p' hp' h) hp

/-- If agent `i` occupies position `j'` at step `t` and `pairLt inst (i, j) (i, j')`, then
`(i, j)` was already examined by step `t`. -/
theorem mem_examined_of_occ_of_pairLt {n k : ℕ} (mode : AugmGreedyMode)
    (inst : MatchingInstance n k) {t : ℕ} {i : Fin n} {j j' : Fin k}
    (hocc : (augmGreedyTrace mode inst t).occ j' = some i)
    (hlt : pairLt inst (i, j) (i, j')) :
    (i, j) ∈ (augmGreedyTrace mode inst t).examined := by
  have hex : (i, j') ∈ (augmGreedyTrace mode inst t).examined :=
    (augmGreedyTrace_active_and_matching mode inst t).2.2 j' i hocc
  obtain ⟨t₀, ht₀, _, hne, hmin_eq, hmin_le⟩ := exists_pop_step_of_mem_examined mode inst hex
  have hact₀ := (augmGreedyTrace_active_and_matching mode inst t₀).2.1
  have hp_mem : (i, j') ∈ (augmGreedyTrace mode inst t₀).active := by
    rw [← hmin_eq]; exact minPair_mem inst _ hne
  have hunass : ∀ j'', (augmGreedyTrace mode inst t₀).occ j'' ≠ some i :=
    (hact₀ (i, j')).1 hp_mem |>.2
  have hnot_act : (i, j) ∉ (augmGreedyTrace mode inst t₀).active := by
    intro hmem
    rcases hmin_le (i, j) hmem with heq | hlt'
    · rw [heq] at hlt
      exact pairLt_irrefl inst (i, j') hlt
    · exact pairLt_asymm inst hlt hlt'
  have hex₀ : (i, j) ∈ (augmGreedyTrace mode inst t₀).examined := by
    by_contra hnot
    exact hnot_act ((hact₀ (i, j)).2 ⟨hnot, hunass⟩)
  exact augmGreedyTrace_examined_mono mode inst ht₀.le hex₀

/-- **Unique-displaced-agent invariant (`C(t) ≤ 1`)**: for any pair `p₀` popped at step `t₀` and
any step `t ≥ t₀`, at most one agent `u` currently has an active pair strictly preceding `p₀`. -/
theorem active_lt_unique_agent {n k : ℕ} (mode : AugmGreedyMode)
    (inst : MatchingInstance n k) {t₀ t : ℕ} {p₀ : Fin n × Fin k}
    (hmin₀ : ∀ q ∈ (augmGreedyTrace mode inst t₀).active, q = p₀ ∨ pairLt inst p₀ q)
    (hle : t₀ ≤ t) :
    let st := augmGreedyTrace mode inst t
    ∀ u₁ j₁ u₂ j₂, (u₁, j₁) ∈ st.active → pairLt inst (u₁, j₁) p₀ →
      (u₂, j₂) ∈ st.active → pairLt inst (u₂, j₂) p₀ → u₁ = u₂ := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero =>
    dsimp only
    rw [Nat.add_zero]
    intro u₁ j₁ _ _ h1 hlt1 _ _
    rcases hmin₀ (u₁, j₁) h1 with heq | hgt
    · rw [heq] at hlt1; exact absurd hlt1 (pairLt_irrefl inst p₀)
    · exact absurd hgt (pairLt_asymm inst hlt1)
  | succ d ih =>
    dsimp only at ih ⊢
    rw [Nat.add_succ, augmGreedyTrace_succ]
    set st := augmGreedyTrace mode inst (t₀ + d)
    have hno_other : ∀ (hne : st.active.Nonempty) (p : Fin n × Fin k),
        minPair inst st.active hne = p →
        ∀ u j, (u, j) ∈ (st.active.erase p).filter (fun q ↦ q.1 ≠ p.1) →
          ¬ pairLt inst (u, j) p₀ := by
      intro hne p hp u j hm hlt
      have ⟨hact, hne_u⟩ := Finset.mem_filter.1 hm
      have hmem := Finset.mem_of_mem_erase hact
      by_cases hplt : pairLt inst p p₀
      · exact hne_u (ih u j p.1 p.2 hmem hlt (hp ▸ minPair_mem inst st.active hne) hplt)
      · rcases minPair_le inst st.active hne hmem with heq | hpq
        · rw [heq, hp] at hlt; exact hplt hlt
        · rw [hp] at hpq; exact hplt (pairLt_trans inst hpq hlt)
    exact augmGreedyStep_cases mode inst st
      (fun s ↦ ∀ u₁ j₁ u₂ j₂, (u₁, j₁) ∈ s.active → pairLt inst (u₁, j₁) p₀ →
        (u₂, j₂) ∈ s.active → pairLt inst (u₂, j₂) p₀ → u₁ = u₂)
      (fun _ ↦ ih) (fun _ _ ↦ ih)
      (fun _ hne p hp _ _ u₁ j₁ _ _ h1 hlt1 _ _ ↦ absurd hlt1 (hno_other hne p hp u₁ j₁ h1))
      (fun _ _ _ _ _ ↦ ih)
      (fun _ _ _ _ u₁ j₁ u₂ j₂ h1 hlt1 h2 hlt2 ↦
        ih u₁ j₁ u₂ j₂ (Finset.mem_of_mem_erase h1) hlt1 (Finset.mem_of_mem_erase h2) hlt2)
      (fun _ hne p hp ip _ _ _ u₁ j₁ u₂ j₂ h1 hlt1 h2 hlt2 ↦ by
        have hu1 : u₁ = ip := by
          rcases Finset.mem_union.1 h1 with ha | hb
          · exact absurd hlt1 (hno_other hne p hp u₁ j₁ ha)
          · exact (Finset.mem_filter.1 hb).2.1
        have hu2 : u₂ = ip := by
          rcases Finset.mem_union.1 h2 with ha | hb
          · exact absurd hlt2 (hno_other hne p hp u₂ j₂ ha)
          · exact (Finset.mem_filter.1 hb).2.1
        exact hu1.trans hu2.symm)

/-- At termination of a good mode, if `i` is unassigned in `M^G`, `i` is not the stopping agent,
and `(i, j)` precedes some pair `(a, b)` in `M^G`, then `(i, j)` was examined before halting. -/
theorem mem_examined_of_unassigned_of_pairLt_final {n k : ℕ} {mode : AugmGreedyMode}
    (hmode : IsGoodApproxMode mode) (inst : MatchingInstance n k)
    (hsize : ∀ i, 0 < inst.size i) {i a : Fin n} {j b : Fin k}
    (hunass : ∀ j', (augmGreedyFinal mode inst).occ j' ≠ some i)
    (hocc : (augmGreedyFinal mode inst).occ b = some a)
    (hlt : pairLt inst (i, j) (a, b))
    (hnotstop : ∀ p, (augmGreedyFinal mode inst).stopPair = some p → i ≠ p.1) :
    (i, j) ∈ (augmGreedyFinal mode inst).examined := by
  classical
  change (i, j) ∈ (augmGreedyTrace mode inst (n * k + 1)).examined
  set st := augmGreedyTrace mode inst (n * k + 1)
  have hact := (augmGreedyTrace_active_and_matching mode inst (n * k + 1)).2.1
  by_contra hnot
  have hij_act : (i, j) ∈ st.active := (hact (i, j)).2 ⟨hnot, hunass⟩
  have hspec := augmGreedyTrace_halted_spec hmode inst hsize (n * k + 1)
    (augmGreedyFinal_halted mode inst)
  rcases hspec with ⟨_, hempty⟩ | ⟨pe, hpe_stop, hpe_act, hpe_min, _⟩
  · rw [hempty] at hij_act
    exact Finset.notMem_empty _ hij_act
  · have hne_i : i ≠ pe.1 := hnotstop pe hpe_stop
    have hpe_lt_ij : pairLt inst pe (i, j) := by
      rcases hpe_min (i, j) hij_act with heq | hlt'
      · exact absurd (congrArg Prod.fst heq) hne_i
      · exact hlt'
    have hpe_lt_ab : pairLt inst pe (a, b) := pairLt_trans inst hpe_lt_ij hlt
    have hab_ex : (a, b) ∈ st.examined :=
      (augmGreedyTrace_active_and_matching mode inst (n * k + 1)).2.2 b a hocc
    obtain ⟨t₀, ht₀, _, _, _, hmin₀⟩ := exists_pop_step_of_mem_examined mode inst hab_ex
    exact hne_i (active_lt_unique_agent mode inst hmin₀ ht₀.le i j pe.1 pe.2
      hij_act hlt hpe_act hpe_lt_ab)

/-! ### Lemma 2 (`lem:main_apprx`): Unified Bounded-Capacity Approximation -/

/-- Helper: under any matching `occ`, summing a nonnegative function over occupied positions whose
agent is in a finset `U` equals summing over `U` via the matching. -/
private theorem sum_size_common_le {n k : ℕ} (inst : MatchingInstance n k)
    {M MG : Allocation n k} (hM : IsMatching M) (hMG : IsMatching MG) :
    let J_M_in := Finset.univ.filter (fun j : Fin k ↦
      ∃ i, M j = some i ∧ ∃ j', MG j' = some i)
    let J_G_in := Finset.univ.filter (fun j' : Fin k ↦
      ∃ i, MG j' = some i ∧ ∃ j, M j = some i)
    (∑ j ∈ J_M_in, match M j with | none => 0 | some i => inst.size i) =
    (∑ j' ∈ J_G_in, match MG j' with | none => 0 | some i => inst.size i) := by
  classical
  intro J_M_in J_G_in
  refine Finset.sum_nbij'
    (fun j ↦ if h : ∃ i, M j = some i ∧ ∃ j', MG j' = some i then
      Classical.choose (Classical.choose_spec h).2 else j)
    (fun j' ↦ if h : ∃ i, MG j' = some i ∧ ∃ j, M j = some i then
      Classical.choose (Classical.choose_spec h).2 else j')
    ?_ ?_ ?_ ?_ ?_
  · intro j hj
    have h := (Finset.mem_filter.1 hj).2
    simp only [h, ↓reduceDIte]
    set i := Classical.choose h
    have hi : M j = some i ∧ ∃ j', MG j' = some i := Classical.choose_spec h
    set j' := Classical.choose hi.2
    have hj' : MG j' = some i := Classical.choose_spec hi.2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hj', j, hi.1⟩
  · intro j' hj'
    have h := (Finset.mem_filter.1 hj').2
    simp only [h, ↓reduceDIte]
    set i := Classical.choose h
    have hi : MG j' = some i ∧ ∃ j, M j = some i := Classical.choose_spec h
    set j := Classical.choose hi.2
    have hj : M j = some i := Classical.choose_spec hi.2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hj, j', hi.1⟩
  · intro j hj
    have h := (Finset.mem_filter.1 hj).2
    simp only [h, ↓reduceDIte]
    set i := Classical.choose h
    have hi : M j = some i ∧ ∃ j', MG j' = some i := Classical.choose_spec h
    have hj' : MG (Classical.choose hi.2) = some i := Classical.choose_spec hi.2
    have h2 : ∃ i', MG (Classical.choose hi.2) = some i' ∧ ∃ j₁, M j₁ = some i' := ⟨i, hj', j, hi.1⟩
    split_ifs with h2'
    · set i' := Classical.choose h2'
      have hi' : MG (Classical.choose hi.2) = some i' ∧ ∃ j₁, M j₁ = some i' :=
        Classical.choose_spec h2'
      have heqi : i' = i := Option.some.inj (hi'.1.symm.trans hj')
      have hj₁ : M (Classical.choose hi'.2) = some i :=
        (Classical.choose_spec hi'.2).trans (congrArg some heqi)
      exact hM _ j i hj₁ hi.1
    · exact absurd h2 h2'
  · intro j' hj'
    have h := (Finset.mem_filter.1 hj').2
    simp only [h, ↓reduceDIte]
    set i := Classical.choose h
    have hi : MG j' = some i ∧ ∃ j, M j = some i := Classical.choose_spec h
    have hj : M (Classical.choose hi.2) = some i := Classical.choose_spec hi.2
    have h2 : ∃ i', M (Classical.choose hi.2) = some i' ∧ ∃ j₁', MG j₁' = some i' :=
      ⟨i, hj, j', hi.1⟩
    split_ifs with h2'
    · set i' := Classical.choose h2'
      have hi' : M (Classical.choose hi.2) = some i' ∧ ∃ j₁', MG j₁' = some i' :=
        Classical.choose_spec h2'
      have heqi : i' = i := Option.some.inj (hi'.1.symm.trans hj)
      have hj₁' : MG (Classical.choose hi'.2) = some i :=
        (Classical.choose_spec hi'.2).trans (congrArg some heqi)
      exact hMG _ j' i hj₁' hi.1
    · exact absurd h2 h2'
  · intro j hj
    have h := (Finset.mem_filter.1 hj).2
    simp only [h, ↓reduceDIte]
    set i := Classical.choose h
    have hi : M j = some i ∧ ∃ j', MG j' = some i := Classical.choose_spec h
    set j' := Classical.choose hi.2
    have hj' : MG j' = some i := Classical.choose_spec hi.2
    rw [hi.1, hj']

/-- **Unified Lemma 2 (`lem:main_apprx`, `main.tex:388-390`)**: for both repaired Mechanism 1 and
Mechanism 3, every feasible matching `M` whose total size is at most `W^G = usedCapacity M^G`
satisfies `v(M) ≤ 2 · v(M^G) + v(G(v_max))`. -/
theorem unified_approx_of_usedCap_le {n k : ℕ} {mode : AugmGreedyMode}
    (hmode : IsGoodApproxMode mode) {inst : MatchingInstance n k}
    (hvalid : ValidMatchingInstance inst) {M : Allocation n k}
    (hM : IsMatching M)
    (hcapM : usedCapacity inst M ≤ usedCapacity inst (augmGreedyAlloc mode inst)) :
    welfare inst M ≤
      2 * welfare inst (augmGreedyAlloc mode inst) + maxFeasibleSingleValue inst := by
  classical
  change welfare inst M ≤
    2 * welfare inst (augmGreedyTrace mode inst (n * k + 1)).occ + maxFeasibleSingleValue inst
  set st := augmGreedyTrace mode inst (n * k + 1)
  set MG := st.occ
  have hMG : IsMatching MG := (augmGreedyTrace_active_and_matching mode inst (n * k + 1)).1
  -- Partition positions `j : Fin k` according to `M j`:
  -- `J_stop`: `M j = some i`, `i ∉ S_G`, and `st.stopPair = some (i, _)`.
  -- `J_low`: `M j = some i`, `i ∉ S_G`, not stop agent, and `∀ (a,b) ∈ MG, (a,b) <ₚ (i,j)`.
  -- `J_pos`: `M j = some i`, and either (`i ∉ S_G`, not stop, `∃ (a,b) ∈ MG, (i,j) <ₚ (a,b)`)
  --          or (`i ∈ S_G` at `j'` with `v i j' < v i j`).
  -- `J_self`: `M j = some i`, `i ∈ S_G` at `j'` with `v i j ≤ v i j'`.
  let isStop (j : Fin k) : Prop :=
    ∃ i, M j = some i ∧ (∀ j', MG j' ≠ some i) ∧ ∃ p, st.stopPair = some p ∧ i = p.1
  let isLow (j : Fin k) : Prop :=
    ∃ i, M j = some i ∧ (∀ j', MG j' ≠ some i) ∧
      (∀ p, st.stopPair = some p → i ≠ p.1) ∧
      (∀ b a, MG b = some a → pairLt inst (a, b) (i, j))
  let isPos (j : Fin k) : Prop :=
    ∃ i, M j = some i ∧
      (((∀ j', MG j' ≠ some i) ∧ (∀ p, st.stopPair = some p → i ≠ p.1) ∧
          ∃ b a, MG b = some a ∧ pairLt inst (i, j) (a, b)) ∨
        (∃ j', MG j' = some i ∧ inst.val i j' < inst.val i j))
  let isSelf (j : Fin k) : Prop :=
    ∃ i, M j = some i ∧ ∃ j', MG j' = some i ∧ inst.val i j ≤ inst.val i j'
  let J_stop := Finset.univ.filter isStop
  let J_low := Finset.univ.filter isLow
  let J_pos := Finset.univ.filter isPos
  let J_self := Finset.univ.filter isSelf
  let valM (j : Fin k) : ℝ := match M j with | none => 0 | some i => inst.val i j
  let valG (j : Fin k) : ℝ := match MG j with | none => 0 | some i => inst.val i j
  -- Step 1: Every position `j` with `M j = some i` belongs to one of the 4 sets.
  have hcover : welfare inst M ≤
      (∑ j ∈ J_stop, valM j) + (∑ j ∈ J_low, valM j) +
      (∑ j ∈ J_pos, valM j) + (∑ j ∈ J_self, valM j) := by
    have hvalM_nn : ∀ j, 0 ≤ valM j := fun j ↦ by
      dsimp only [valM]; cases M j with
      | none => exact le_rfl
      | some i => exact hvalid.val_nonneg i j
    have hpt : ∀ j ∈ (Finset.univ : Finset (Fin k)),
        valM j ≤ (if j ∈ J_stop then valM j else 0) + (if j ∈ J_low then valM j else 0) +
          (if j ∈ J_pos then valM j else 0) + (if j ∈ J_self then valM j else 0) := by
      intro j _
      cases hMj : M j with
      | none =>
        have h0 : valM j = 0 := by simp [valM, hMj]
        simp [h0]
      | some i =>
        have hmem_one : j ∈ J_stop ∨ j ∈ J_low ∨ j ∈ J_pos ∨ j ∈ J_self := by
          by_cases hin : ∃ j', MG j' = some i
          · obtain ⟨j', hj'⟩ := hin
            by_cases hlt : inst.val i j' < inst.val i j
            · exact Or.inr (Or.inr (Or.inl
                (Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hMj, Or.inr ⟨j', hj', hlt⟩⟩)))
            · exact Or.inr (Or.inr (Or.inr
                (Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hMj, j', hj', le_of_not_gt hlt⟩)))
          · push Not at hin
            by_cases hst : ∃ p, st.stopPair = some p ∧ i = p.1
            · exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hMj, hin, hst⟩)
            · push Not at hst
              by_cases hex : ∃ b a, MG b = some a ∧ pairLt inst (i, j) (a, b)
              · exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.2
                  ⟨Finset.mem_univ _, i, hMj, Or.inl ⟨hin, hst, hex⟩⟩)))
              · refine Or.inr (Or.inl (Finset.mem_filter.2
                  ⟨Finset.mem_univ _, i, hMj, hin, hst, fun b a hab ↦ ?_⟩))
                rcases pairLt_trichotomy inst (a, b) (i, j) with hlt | heq | hgt
                · exact hlt
                · exfalso
                  have hai : a = i := congrArg Prod.fst heq
                  rw [hai] at hab
                  exact hin b hab
                · exact absurd ⟨b, a, hab, hgt⟩ hex
        have hnn := hvalM_nn j
        rcases hmem_one with h | h | h | h <;>
          simp only [h, ↓reduceIte] <;> split_ifs <;> linarith
    calc welfare inst M = ∑ j : Fin k, valM j := rfl
      _ ≤ ∑ j : Fin k, ((if j ∈ J_stop then valM j else 0) + (if j ∈ J_low then valM j else 0) +
            (if j ∈ J_pos then valM j else 0) + (if j ∈ J_self then valM j else 0)) :=
          Finset.sum_le_sum hpt
      _ = (∑ j ∈ J_stop, valM j) + (∑ j ∈ J_low, valM j) +
          (∑ j ∈ J_pos, valM j) + (∑ j ∈ J_self, valM j) := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
  -- Step 2: Bound `J_stop` by `maxFeasibleSingleValue inst` (at most 1 position!).
  have hstop_le : ∑ j ∈ J_stop, valM j ≤ maxFeasibleSingleValue inst := by
    by_cases hne : J_stop.Nonempty
    · obtain ⟨j₀, hj₀⟩ := hne
      obtain ⟨_, i₀, hMj₀, _, p₀, hp₀, rfl⟩ := Finset.mem_filter.1 hj₀
      have hsub : J_stop ⊆ {j₀} := by
        intro j hj
        rw [Finset.mem_singleton]
        obtain ⟨_, i, hMj, _, p, hp, rfl⟩ := Finset.mem_filter.1 hj
        have hpeq : p = p₀ := Option.some.inj (hp.symm.trans hp₀)
        rw [hpeq] at hMj
        exact hM j j₀ p₀.1 hMj hMj₀
      have hcard_le : ∑ j ∈ J_stop, valM j ≤ valM j₀ := by
        calc ∑ j ∈ J_stop, valM j ≤ ∑ j ∈ ({j₀} : Finset (Fin k)), valM j :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ by
                dsimp only [valM]; cases M j with
                | none => exact le_rfl
                | some u => exact hvalid.val_nonneg u j
          _ = valM j₀ := Finset.sum_singleton _ _
      calc ∑ j ∈ J_stop, valM j ≤ valM j₀ := hcard_le
        _ = inst.val p₀.1 j₀ := by simp [valM, hMj₀]
        _ ≤ maxFeasibleSingleValue inst := val_le_maxFeasibleSingleValue inst (hvalid.size_le_cap _)
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
      exact maxFeasibleSingleValue_nonneg inst
  -- Step 3: Bound `J_low` by `∑_{j' ∈ J_G_out} valG j'` via Lemma 1 (Rearrangement Inequality)!
  let J_G_in := Finset.univ.filter (fun j' : Fin k ↦
    ∃ i, MG j' = some i ∧ ∃ j, M j = some i)
  let J_G_out := Finset.univ.filter (fun j' : Fin k ↦
    ∃ i, MG j' = some i ∧ ∀ j, M j ≠ some i)
  have hlow_le : ∑ j ∈ J_low, valM j ≤ ∑ j' ∈ J_G_out, valG j' := by
    let sM (j : Fin k) : ℝ := match M j with | none => 1 | some i => inst.size i
    let sG (j' : Fin k) : ℝ := match MG j' with | none => 1 | some i => inst.size i
    -- Size dominance: `∑_{J_low} sM ≤ ∑_{J_G_out} sG`.
    have hsize_dom : ∑ j ∈ J_low, sM j ≤ ∑ j' ∈ J_G_out, sG j' := by
      let J_M_in := Finset.univ.filter (fun j : Fin k ↦
        ∃ i, M j = some i ∧ ∃ j', MG j' = some i)
      let J_M_out := Finset.univ.filter (fun j : Fin k ↦
        ∃ i, M j = some i ∧ ∀ j', MG j' ≠ some i)
      have hcomm := sum_size_common_le inst hM hMG
      have hM_split : usedCapacity inst M =
          (∑ j ∈ J_M_in, match M j with | none => 0 | some i => inst.size i) +
          (∑ j ∈ J_M_out, match M j with | none => 0 | some i => inst.size i) := by
        rw [usedCapacity_eq_sum]
        have hdisj : Disjoint J_M_in J_M_out := Finset.disjoint_filter.2 fun j _ h1 h2 ↦ by
          obtain ⟨i₁, hm1, j', hj'⟩ := h1
          obtain ⟨i₂, hm2, hno⟩ := h2
          have : i₁ = i₂ := Option.some.inj (hm1.symm.trans hm2)
          exact hno j' (this ▸ hj')
        rw [← Finset.sum_union hdisj]
        refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hjnot ↦ ?_).symm
        cases hMj : M j with
        | none => rfl
        | some i =>
          exfalso
          by_cases hin : ∃ j', MG j' = some i
          · exact hjnot (Finset.mem_union_left _
              (Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hMj, hin⟩))
          · push Not at hin
            exact hjnot (Finset.mem_union_right _
              (Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hMj, hin⟩))
      have hG_split : usedCapacity inst MG =
          (∑ j' ∈ J_G_in, match MG j' with | none => 0 | some i => inst.size i) +
          (∑ j' ∈ J_G_out, match MG j' with | none => 0 | some i => inst.size i) := by
        rw [usedCapacity_eq_sum]
        have hdisj : Disjoint J_G_in J_G_out := Finset.disjoint_filter.2 fun j' _ h1 h2 ↦ by
          obtain ⟨i₁, hm1, j, hj⟩ := h1
          obtain ⟨i₂, hm2, hno⟩ := h2
          have : i₁ = i₂ := Option.some.inj (hm1.symm.trans hm2)
          exact hno j (this ▸ hj)
        rw [← Finset.sum_union hdisj]
        refine (Finset.sum_subset (Finset.subset_univ _) fun j' _ hjnot ↦ ?_).symm
        cases hGj : MG j' with
        | none => rfl
        | some i =>
          exfalso
          by_cases hin : ∃ j, M j = some i
          · exact hjnot (Finset.mem_union_left _
              (Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hGj, hin⟩))
          · push Not at hin
            exact hjnot (Finset.mem_union_right _
              (Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hGj, hin⟩))
      have hsub_low : J_low ⊆ J_M_out := by
        intro j hj
        obtain ⟨_, i, hMj, hin, _, _⟩ := Finset.mem_filter.1 hj
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hMj, hin⟩
      have hlow_eq : ∑ j ∈ J_low, sM j =
          ∑ j ∈ J_low, match M j with | none => 0 | some i => inst.size i := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        obtain ⟨_, i, hMj, _, _, _⟩ := Finset.mem_filter.1 hj
        simp [sM, hMj]
      have hGout_eq : ∑ j' ∈ J_G_out, sG j' =
          ∑ j' ∈ J_G_out, match MG j' with | none => 0 | some i => inst.size i := by
        refine Finset.sum_congr rfl fun j' hj' ↦ ?_
        obtain ⟨_, i, hGj', _⟩ := Finset.mem_filter.1 hj'
        simp [sG, hGj']
      have hlow_le_out :
          (∑ j ∈ J_low, match M j with | none => 0 | some i => inst.size i) ≤
          (∑ j ∈ J_M_out, match M j with | none => 0 | some i => inst.size i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_low fun j _ _ ↦ by
          cases M j with
          | none => exact le_rfl
          | some i => exact (hvalid.size_pos i).le
      rw [hlow_eq, hGout_eq]
      have hcap' : usedCapacity inst M ≤ usedCapacity inst MG := hcapM
      linarith
    refine rearrangement_inequality_le J_G_out J_low valG sG valM sM ?_ ?_ ?_ ?_ ?_ hsize_dom
    · intro j' hj'
      obtain ⟨_, i, hGj', _⟩ := Finset.mem_filter.1 hj'
      simp [sG, hGj', hvalid.size_pos i]
    · intro j hj
      obtain ⟨_, i, hMj, _, _, _⟩ := Finset.mem_filter.1 hj
      simp [sM, hMj, hvalid.size_pos i]
    · intro j hj
      obtain ⟨_, i, hMj, _, _, _⟩ := Finset.mem_filter.1 hj
      simp [valM, hMj, hvalid.val_nonneg i j]
    · intro j' hj'
      obtain ⟨_, i, hGj', _⟩ := Finset.mem_filter.1 hj'
      simp [valG, hGj', hvalid.val_nonneg i j']
    · intro j' hj' j hj
      obtain ⟨_, a, hGj', _⟩ := Finset.mem_filter.1 hj'
      obtain ⟨_, i, hMj, _, _, hdom⟩ := Finset.mem_filter.1 hj
      have hlt := hdom j' a hGj'
      have hd := pairLt_density_le hlt
      simpa [valM, sM, valG, sG, hMj, hGj', MatchingInstance.density_eq] using hd
  -- Step 4: Bound `J_pos` pointwise by `valG` (each position `j` charged at most once!).
  have hpos_le : ∑ j ∈ J_pos, valM j ≤ welfare inst MG := by
    calc ∑ j ∈ J_pos, valM j ≤ ∑ j ∈ J_pos, valG j := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          obtain ⟨_, i, hMj, hcases⟩ := Finset.mem_filter.1 hj
          have hex : (i, j) ∈ st.examined := by
            rcases hcases with ⟨hunass, hnotstop, b, a, hab, hlt⟩ | ⟨j', hj', hvlt⟩
            · exact mem_examined_of_unassigned_of_pairLt_final hmode inst hvalid.size_pos
                hunass hab hlt hnotstop
            · have hdlt : inst.density i j' < inst.density i j :=
                div_lt_div_of_pos_right hvlt (hvalid.size_pos i)
              exact mem_examined_of_occ_of_pairLt mode inst hj' (Or.inl hdlt)
          obtain ⟨a, ha, hle⟩ := augmGreedyTrace_examined_val_le hmode inst (n * k + 1) (i, j) hex
          have ha' : MG j = some a := ha
          dsimp only [valM, valG]
          rw [hMj, ha']
          exact hle
      _ ≤ ∑ j : Fin k, valG j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun j _ _ ↦ by
            dsimp only [valG]; cases MG j with
            | none => exact le_rfl
            | some u => exact hvalid.val_nonneg u j
      _ = welfare inst MG := rfl
  -- Step 5: Bound `J_self` by `∑_{j' ∈ J_G_in} valG j'` (each common agent charged at most once!).
  have hself_le : ∑ j ∈ J_self, valM j ≤ ∑ j' ∈ J_G_in, valG j' := by
    let f : Fin k → Fin k := fun j ↦
      if h : ∃ i, M j = some i ∧ ∃ j', MG j' = some i then
        Classical.choose (Classical.choose_spec h).2
      else j
    have hf_maps : ∀ j ∈ J_self, f j ∈ J_G_in := by
      intro j hj
      obtain ⟨_, i, hMj, j', hj', _⟩ := Finset.mem_filter.1 hj
      have hex : ∃ i', M j = some i' ∧ ∃ j'', MG j'' = some i' := ⟨i, hMj, j', hj'⟩
      simp only [f, hex, ↓reduceDIte]
      set i' := Classical.choose hex
      have hi' := Classical.choose_spec hex
      set j'' := Classical.choose hi'.2
      have hj'' := Classical.choose_spec hi'.2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, i', hj'', j, hi'.1⟩
    have hf_inj : Set.InjOn f J_self := by
      intro j₁ hj₁ j₂ hj₂ hfeq
      obtain ⟨_, i₁, hMj₁, j₁', hj₁', _⟩ := Finset.mem_filter.1 hj₁
      obtain ⟨_, i₂, hMj₂, j₂', hj₂', _⟩ := Finset.mem_filter.1 hj₂
      have hex₁ : ∃ i', M j₁ = some i' ∧ ∃ j'', MG j'' = some i' := ⟨i₁, hMj₁, j₁', hj₁'⟩
      have hex₂ : ∃ i', M j₂ = some i' ∧ ∃ j'', MG j'' = some i' := ⟨i₂, hMj₂, j₂', hj₂'⟩
      simp only [f, hex₁, hex₂, ↓reduceDIte] at hfeq
      have h1 := Classical.choose_spec (Classical.choose_spec hex₁).2
      have h2 := Classical.choose_spec (Classical.choose_spec hex₂).2
      rw [hfeq] at h1
      have heqi : Classical.choose hex₁ = Classical.choose hex₂ :=
        Option.some.inj (h1.symm.trans h2)
      have hm1 := (Classical.choose_spec hex₁).1
      have hm2 := (Classical.choose_spec hex₂).1
      rw [heqi] at hm1
      exact hM j₁ j₂ _ hm1 hm2
    calc ∑ j ∈ J_self, valM j ≤ ∑ j ∈ J_self, valG (f j) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          obtain ⟨_, i, hMj, j', hj', hle⟩ := Finset.mem_filter.1 hj
          have hex : ∃ i', M j = some i' ∧ ∃ j'', MG j'' = some i' := ⟨i, hMj, j', hj'⟩
          simp only [f, hex, ↓reduceDIte]
          set i' := Classical.choose hex
          have hi' := Classical.choose_spec hex
          have heqi : i' = i := Option.some.inj (hi'.1.symm.trans hMj)
          have hj'' : MG (Classical.choose (Classical.choose_spec hex).2) = some i :=
            (Classical.choose_spec (Classical.choose_spec hex).2).trans (congrArg some heqi)
          have heqj : Classical.choose (Classical.choose_spec hex).2 = j' := hMG _ j' i hj'' hj'
          have h1 : valM j = inst.val i j := by simp [valM, hMj]
          have h2 : valG (Classical.choose (Classical.choose_spec hex).2) = inst.val i j' := by
            rw [heqj]; simp [valG, hj']
          rw [h1, h2]
          exact hle
      _ = ∑ j' ∈ J_self.image f, valG j' :=
          (Finset.sum_image (fun a ha b hb hab ↦ hf_inj ha hb hab)).symm
      _ ≤ ∑ j' ∈ J_G_in, valG j' := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 hf_maps) ?_
          intro j' _ _
          dsimp only [valG]; cases MG j' with
          | none => exact le_rfl
          | some u => exact hvalid.val_nonneg u j'
  -- Step 6: Combine `J_G_out` + `J_G_in` = `welfare inst MG`!
  have hG_sum : (∑ j' ∈ J_G_out, valG j') + (∑ j' ∈ J_G_in, valG j') = welfare inst MG := by
    have hdisj : Disjoint J_G_out J_G_in := Finset.disjoint_filter.2 fun j' _ h1 h2 ↦ by
      obtain ⟨i₁, hm1, hno⟩ := h1
      obtain ⟨i₂, hm2, j, hj⟩ := h2
      have : i₁ = i₂ := Option.some.inj (hm1.symm.trans hm2)
      exact hno j (this ▸ hj)
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_subset (Finset.subset_univ _) fun j' _ hjnot ↦ ?_
    cases hGj' : MG j' with
    | none => simp [valG, hGj']
    | some i =>
      exfalso
      by_cases hin : ∃ j, M j = some i
      · exact hjnot (Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hGj', hin⟩))
      · push Not at hin
        exact hjnot (Finset.mem_union_left _
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hGj', hin⟩))
  linarith

/-- **Lemma 2 (`lem:main_apprx`, `main.tex:388-390`)** for repaired Mechanism 1:
for every valid matching instance and every feasible matching `M` with used capacity at most
`W^G = usedCapacity inst (augmGreedy inst)`, `v(M) ≤ 2 · v(M^G) + v(G(v_max))`. -/
theorem lemma_main_approx {n k : ℕ} {inst : MatchingInstance n k}
    (hvalid : ValidMatchingInstance inst) {M : Allocation n k}
    (hM : IsMatching M)
    (hcapM : usedCapacity inst M ≤ usedCapacity inst (augmGreedy inst)) :
    welfare inst M ≤ 2 * welfare inst (augmGreedy inst) + welfare inst (gVMax inst) := by
  rw [welfare_gVMax inst hvalid.val_nonneg]
  exact unified_approx_of_usedCap_le (Or.inl rfl) hvalid hM hcapM

/-! ### Theorem 1 & Proposition 3 Upper Bounds -/

/-- **Unified 6-approximation core inequality (`main.tex:432-433`)**: for both repaired Mechanism 1
and Mechanism 3, every feasible matching `M` satisfies
`v(M) ≤ 3 · v(M^G) + 3 · v(G(v_max))`. -/
theorem unified_three_plus_three_bound {n k : ℕ} {mode : AugmGreedyMode}
    (hmode : IsGoodApproxMode mode) {inst : MatchingInstance n k}
    (hvalid : ValidMatchingInstance inst) {M : Allocation n k} (hM : IsFeasible inst M) :
    welfare inst M ≤ 3 * welfare inst (augmGreedyAlloc mode inst) +
      3 * maxFeasibleSingleValue inst := by
  classical
  change welfare inst M ≤
    3 * welfare inst (augmGreedyTrace mode inst (n * k + 1)).occ +
      3 * maxFeasibleSingleValue inst
  set st := augmGreedyTrace mode inst (n * k + 1)
  set MG := st.occ
  have hMG : IsMatching MG := (augmGreedyTrace_active_and_matching mode inst (n * k + 1)).1
  have hMG_nn : 0 ≤ welfare inst MG :=
    Finset.sum_nonneg fun j _ ↦ by
      cases MG j with
      | none => exact le_rfl
      | some i => exact hvalid.val_nonneg i j
  have hvmax_nn : 0 ≤ maxFeasibleSingleValue inst := maxFeasibleSingleValue_nonneg inst
  -- Case 1: `usedCapacity inst M ≤ usedCapacity inst MG`.
  by_cases hcap : usedCapacity inst M ≤ usedCapacity inst MG
  · have h2 : welfare inst M ≤ 2 * welfare inst MG + maxFeasibleSingleValue inst :=
      unified_approx_of_usedCap_le hmode hvalid hM.1 hcap
    linarith
  -- Case 2: `usedCapacity inst MG < usedCapacity inst M`.
  push Not at hcap
  -- Check whether the algorithm halted via capacity stop or emptied `active`.
  have hspec := augmGreedyTrace_halted_spec hmode inst hvalid.size_pos (n * k + 1)
    (augmGreedyFinal_halted mode inst)
  rcases hspec with ⟨_, hempty⟩ | ⟨pe, hpe_stop, hpe_act, hpe_min, hrem_lt⟩
  · -- Subcase 2a: `active = ∅`, so every unassigned pair was examined, hence `v(M) ≤ 2 v(MG)`.
    have hact := (augmGreedyTrace_active_and_matching mode inst (n * k + 1)).2.1
    let valM (j : Fin k) : ℝ := match M j with | none => 0 | some i => inst.val i j
    let valG (j : Fin k) : ℝ := match MG j with | none => 0 | some i => inst.val i j
    let J_self := Finset.univ.filter (fun j : Fin k ↦
      ∃ i, M j = some i ∧ ∃ j', MG j' = some i ∧ inst.val i j ≤ inst.val i j')
    let J_ex := Finset.univ.filter (fun j : Fin k ↦
      ∃ i, M j = some i ∧ (i, j) ∈ st.examined)
    have hcov : welfare inst M ≤ (∑ j ∈ J_ex, valM j) + (∑ j ∈ J_self, valM j) := by
      have hpt : ∀ j ∈ (Finset.univ : Finset (Fin k)),
          valM j ≤ (if j ∈ J_ex then valM j else 0) + (if j ∈ J_self then valM j else 0) := by
        intro j _
        cases hMj : M j with
        | none => simp [valM, hMj]
        | some i =>
          have hnn : 0 ≤ valM j := by simp [valM, hMj, hvalid.val_nonneg i j]
          by_cases hin : ∃ j', MG j' = some i
          · obtain ⟨j', hj'⟩ := hin
            by_cases hlt : inst.val i j' < inst.val i j
            · have hex : (i, j) ∈ st.examined :=
                mem_examined_of_occ_of_pairLt mode inst hj'
                  (Or.inl (div_lt_div_of_pos_right hlt (hvalid.size_pos i)))
              have hmem : j ∈ J_ex := Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hMj, hex⟩
              simp only [hmem, ↓reduceIte]; split_ifs <;> linarith
            · have hmem : j ∈ J_self :=
                Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hMj, j', hj', le_of_not_gt hlt⟩
              simp only [hmem, ↓reduceIte]; split_ifs <;> linarith
          · push Not at hin
            have hex : (i, j) ∈ st.examined := by
              by_contra hnot
              have hmem_act : (i, j) ∈ st.active := (hact (i, j)).2 ⟨hnot, hin⟩
              rw [hempty] at hmem_act
              exact Finset.notMem_empty _ hmem_act
            have hmem : j ∈ J_ex := Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hMj, hex⟩
            simp only [hmem, ↓reduceIte]; split_ifs <;> linarith
      calc welfare inst M = ∑ j : Fin k, valM j := rfl
        _ ≤ ∑ j : Fin k, ((if j ∈ J_ex then valM j else 0) + (if j ∈ J_self then valM j else 0)) :=
            Finset.sum_le_sum hpt
        _ = (∑ j ∈ J_ex, valM j) + (∑ j ∈ J_self, valM j) := by
            simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
    have hex_le : ∑ j ∈ J_ex, valM j ≤ welfare inst MG := by
      calc ∑ j ∈ J_ex, valM j ≤ ∑ j ∈ J_ex, valG j := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            obtain ⟨_, i, hMj, hex⟩ := Finset.mem_filter.1 hj
            obtain ⟨a, ha, hle⟩ := augmGreedyTrace_examined_val_le hmode inst (n * k + 1) (i, j) hex
            have ha' : MG j = some a := ha
            dsimp only [valM, valG]
            rw [hMj, ha']
            exact hle
        _ ≤ welfare inst MG := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun j _ _ ↦ by
              dsimp only [valG]; cases MG j with
              | none => exact le_rfl
              | some u => exact hvalid.val_nonneg u j
    have hself_le : ∑ j ∈ J_self, valM j ≤ welfare inst MG := by
      let f : Fin k → Fin k := fun j ↦
        if h : ∃ i, M j = some i ∧ ∃ j', MG j' = some i then
          Classical.choose (Classical.choose_spec h).2
        else j
      have hf_inj : Set.InjOn f J_self := by
        intro j₁ hj₁ j₂ hj₂ hfeq
        obtain ⟨_, i₁, hMj₁, j₁', hj₁', _⟩ := Finset.mem_filter.1 hj₁
        obtain ⟨_, i₂, hMj₂, j₂', hj₂', _⟩ := Finset.mem_filter.1 hj₂
        have hex₁ : ∃ i', M j₁ = some i' ∧ ∃ j'', MG j'' = some i' := ⟨i₁, hMj₁, j₁', hj₁'⟩
        have hex₂ : ∃ i', M j₂ = some i' ∧ ∃ j'', MG j'' = some i' := ⟨i₂, hMj₂, j₂', hj₂'⟩
        simp only [f, hex₁, hex₂, ↓reduceDIte] at hfeq
        have h1 := Classical.choose_spec (Classical.choose_spec hex₁).2
        have h2 := Classical.choose_spec (Classical.choose_spec hex₂).2
        rw [hfeq] at h1
        have heqi : Classical.choose hex₁ = Classical.choose hex₂ :=
          Option.some.inj (h1.symm.trans h2)
        have hm1 := (Classical.choose_spec hex₁).1
        rw [heqi] at hm1
        exact hM.1 j₁ j₂ _ hm1 (Classical.choose_spec hex₂).1
      calc ∑ j ∈ J_self, valM j ≤ ∑ j ∈ J_self, valG (f j) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            obtain ⟨_, i, hMj, j', hj', hle⟩ := Finset.mem_filter.1 hj
            have hex : ∃ i', M j = some i' ∧ ∃ j'', MG j'' = some i' := ⟨i, hMj, j', hj'⟩
            simp only [f, hex, ↓reduceDIte]
            set i' := Classical.choose hex
            have hi' := Classical.choose_spec hex
            have heqi : i' = i := Option.some.inj (hi'.1.symm.trans hMj)
            have hj'' : MG (Classical.choose (Classical.choose_spec hex).2) = some i :=
              (Classical.choose_spec (Classical.choose_spec hex).2).trans (congrArg some heqi)
            have heqj : Classical.choose (Classical.choose_spec hex).2 = j' := hMG _ j' i hj'' hj'
            have h1 : valM j = inst.val i j := by simp [valM, hMj]
            have h2 : valG (Classical.choose (Classical.choose_spec hex).2) = inst.val i j' := by
              rw [heqj]; simp [valG, hj']
            rw [h1, h2]
            exact hle
        _ = ∑ j' ∈ J_self.image f, valG j' :=
            (Finset.sum_image (fun a ha b hb hab ↦ hf_inj ha hb hab)).symm
        _ ≤ welfare inst MG := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun j' _ _ ↦ by
              dsimp only [valG]; cases MG j' with
              | none => exact le_rfl
              | some u => exact hvalid.val_nonneg u j'
    linarith
  · -- Subcase 2b: Capacity stop at `pe = (i_e, j_e)` with `W - W^G < s_{i_e}`.
    have hrem_eq := augmGreedyTrace_remCap_add_usedCapacity mode inst (n * k + 1)
    have hW_sub_lt : inst.cap - usedCapacity inst MG < inst.size pe.1 := by
      have : st.remCap = inst.cap - usedCapacity inst MG := by linarith
      linarith
    -- Construct maximal subset `T ⊆ Finset.univ` containing all common-agent positions with
    -- total size `≤ usedCapacity inst MG` (`M^t` in `main.tex:416-417`).
    let J_common := Finset.univ.filter (fun j : Fin k ↦
      ∃ i, M j = some i ∧ ∃ j', MG j' = some i)
    let sizeM (j : Fin k) : ℝ := match M j with | none => 0 | some i => inst.size i
    let valM (j : Fin k) : ℝ := match M j with | none => 0 | some i => inst.val i j
    let valG (j : Fin k) : ℝ := match MG j with | none => 0 | some i => inst.val i j
    let goodSets : Finset (Finset (Fin k)) :=
      (Finset.univ : Finset (Fin k)).powerset.filter (fun S ↦
        J_common ⊆ S ∧ (∑ j ∈ S, sizeM j) ≤ usedCapacity inst MG)
    have hJcommon_mem : J_common ∈ goodSets := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _),
        Finset.Subset.refl _, ?_⟩
      have hcomm := sum_size_common_le inst hM.1 hMG
      calc ∑ j ∈ J_common, sizeM j
          = ∑ j' ∈ Finset.univ.filter (fun j' : Fin k ↦
              ∃ i, MG j' = some i ∧ ∃ j, M j = some i),
              match MG j' with | none => 0 | some i => inst.size i := hcomm
        _ ≤ usedCapacity inst MG := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun j' _ _ ↦ by
              cases MG j' with
              | none => exact le_rfl
              | some u => exact (hvalid.size_pos u).le
    obtain ⟨T, hT_mem, hT_max⟩ := goodSets.exists_max_image Finset.card ⟨J_common, hJcommon_mem⟩
    have hT_sub : J_common ⊆ T := (Finset.mem_filter.1 hT_mem).2.1
    have hT_cap : (∑ j ∈ T, sizeM j) ≤ usedCapacity inst MG := (Finset.mem_filter.1 hT_mem).2.2
    -- Define `Mt` supported on `T`.
    let Mt : Allocation n k := fun j ↦ if j ∈ T then M j else none
    have hMt_match : IsMatching Mt := by
      intro j₁ j₂ i h₁ h₂
      simp only [Mt] at h₁ h₂
      split_ifs at h₁ h₂
      exact hM.1 j₁ j₂ i h₁ h₂
    have hMt_cap : usedCapacity inst Mt ≤ usedCapacity inst MG := by
      have heq : usedCapacity inst Mt = ∑ j ∈ T, sizeM j := by
        calc usedCapacity inst Mt
            = ∑ j : Fin k, if j ∈ T then sizeM j else 0 := Finset.sum_congr rfl fun j _ ↦ by
                by_cases hj : j ∈ T <;> simp [Mt, hj, sizeM]; rfl
          _ = ∑ j ∈ T, sizeM j := by rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [heq]; exact hT_cap
    have hMt_val : welfare inst Mt = ∑ j ∈ T, valM j := by
      calc welfare inst Mt
          = ∑ j : Fin k, if j ∈ T then valM j else 0 := Finset.sum_congr rfl fun j _ ↦ by
              by_cases hj : j ∈ T <;> simp [Mt, hj, valM]; rfl
        _ = ∑ j ∈ T, valM j := by rw [Finset.sum_ite_mem, Finset.univ_inter]
    -- Apply Lemma 2 to `Mt`:
    have hMt_bound : ∑ j ∈ T, valM j ≤ 2 * welfare inst MG + maxFeasibleSingleValue inst := by
      rw [← hMt_val]
      exact unified_approx_of_usedCap_le hmode hvalid hMt_match hMt_cap
    -- Partition remaining positions `R = Tᶜ` into `R_hi` (`<ₚ pe`) and `R_lo` (`≥ₚ pe`).
    let R := Finset.univ.filter (fun j : Fin k ↦ j ∉ T ∧ (M j).isSome)
    let R_hi := R.filter (fun j ↦ ∃ i, M j = some i ∧ pairLt inst (i, j) pe)
    let R_lo := R.filter (fun j ↦ ∃ i, M j = some i ∧ ¬ pairLt inst (i, j) pe)
    have hsplit_M :
        welfare inst M = (∑ j ∈ T, valM j) + (∑ j ∈ R_hi, valM j) + (∑ j ∈ R_lo, valM j) := by
      have hdisj_hl : Disjoint R_hi R_lo := Finset.disjoint_filter.2 fun j _ h1 h2 ↦ by
        obtain ⟨i₁, hm1, hlt1⟩ := h1
        obtain ⟨i₂, hm2, hnot2⟩ := h2
        have : i₁ = i₂ := Option.some.inj (hm1.symm.trans hm2)
        exact hnot2 (this ▸ hlt1)
      have hR_eq : R_hi ∪ R_lo = R := by
        ext j
        simp only [R_hi, R_lo, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hjR, _⟩ | ⟨hjR, _⟩) <;> exact hjR
        · intro hjR
          have hsome := (Finset.mem_filter.1 hjR).2.2
          cases hMj : M j with
          | none => simp [hMj] at hsome
          | some i =>
            by_cases hlt : pairLt inst (i, j) pe
            · exact Or.inl ⟨hjR, i, rfl, hlt⟩
            · exact Or.inr ⟨hjR, i, rfl, hlt⟩
      have hdisj_TR : Disjoint T R :=
        Finset.disjoint_left.2 fun j hjT hjR ↦ (Finset.mem_filter.1 hjR).2.1 hjT
      rw [add_assoc, ← Finset.sum_union hdisj_hl, hR_eq, ← Finset.sum_union hdisj_TR]
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hjnot ↦ ?_).symm
      cases hMj : M j with
      | none => rfl
      | some i =>
        exfalso
        by_cases hjT : j ∈ T
        · exact hjnot (Finset.mem_union_left _ hjT)
        · exact hjnot (Finset.mem_union_right _
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, hjT, by simp [hMj]⟩))
    -- Bound `R_hi` by `welfare inst MG`!
    have hRhi_le : ∑ j ∈ R_hi, valM j ≤ welfare inst MG := by
      have hact := (augmGreedyTrace_active_and_matching mode inst (n * k + 1)).2.1
      calc ∑ j ∈ R_hi, valM j ≤ ∑ j ∈ R_hi, valG j := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            obtain ⟨hjR, i, hMj, hlt⟩ := Finset.mem_filter.1 hj
            have hjnotT : j ∉ T := (Finset.mem_filter.1 hjR).2.1
            have hunass : ∀ j', MG j' ≠ some i := fun j' hj' ↦
              hjnotT (hT_sub (Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hMj, j', hj'⟩))
            have hnot_act : (i, j) ∉ st.active := by
              intro hmem
              rcases hpe_min (i, j) hmem with heq | hgt
              · rw [heq] at hlt; exact pairLt_irrefl inst pe hlt
              · exact pairLt_asymm inst hlt hgt
            have hex : (i, j) ∈ st.examined := by
              by_contra hnot
              exact hnot_act ((hact (i, j)).2 ⟨hnot, hunass⟩)
            obtain ⟨a, ha, hle⟩ := augmGreedyTrace_examined_val_le hmode inst (n * k + 1) (i, j) hex
            have ha' : MG j = some a := ha
            dsimp only [valM, valG]
            rw [hMj, ha']
            exact hle
        _ ≤ welfare inst MG := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun j _ _ ↦ by
              dsimp only [valG]; cases MG j with
              | none => exact le_rfl
              | some u => exact hvalid.val_nonneg u j
    -- Bound `R_lo` by `2 * maxFeasibleSingleValue inst`!
    have hRlo_le : ∑ j ∈ R_lo, valM j ≤ 2 * maxFeasibleSingleValue inst := by
      by_cases hcard1 : R_lo.card ≤ 1
      · by_cases hne : R_lo.Nonempty
        · obtain ⟨j₀, hj₀⟩ := hne
          have hsub : R_lo ⊆ {j₀} := by
            intro j hj
            rw [Finset.mem_singleton]
            by_contra hne_j
            have h2 : 2 ≤ R_lo.card := by
              have hsub2 : ({j, j₀} : Finset (Fin k)) ⊆ R_lo := by
                intro x hx
                rcases Finset.mem_insert.1 hx with rfl | hx'
                · exact hj
                · rw [Finset.mem_singleton.1 hx']; exact hj₀
              rw [← Finset.card_pair hne_j]
              exact Finset.card_le_card hsub2
            omega
          obtain ⟨_, i₀, hMj₀, _⟩ := Finset.mem_filter.1 hj₀
          have hle1 : ∑ j ∈ R_lo, valM j ≤ valM j₀ := by
            calc ∑ j ∈ R_lo, valM j ≤ ∑ j ∈ ({j₀} : Finset (Fin k)), valM j :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ by
                    dsimp only [valM]; cases M j with
                    | none => exact le_rfl
                    | some u => exact hvalid.val_nonneg u j
              _ = valM j₀ := Finset.sum_singleton _ _
          have hle2 : valM j₀ ≤ maxFeasibleSingleValue inst := by
            simp only [valM, hMj₀]
            exact val_le_maxFeasibleSingleValue inst (hvalid.size_le_cap i₀)
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
          linarith
      · -- `R_lo.card ≥ 2`: prove `∑_{j ∈ R_lo} sizeM j < 2 * inst.size pe.1`!
        have h2 : 2 ≤ R_lo.card := by omega
        obtain ⟨j₁, hj₁, j₂, hj₂, hne12⟩ := Finset.one_lt_card.1 (by omega : 1 < R_lo.card)
        -- Every `j ∈ R_lo` exceeds `usedCapacity inst MG` when added to `T` by maximality of `T`.
        have hexceed : ∀ j ∈ R_lo, usedCapacity inst MG < (∑ j' ∈ T, sizeM j') + sizeM j := by
          intro j hj
          have hjnotT : j ∉ T := (Finset.mem_filter.1 (Finset.mem_filter.1 hj).1).2.1
          by_contra hle_sum
          push Not at hle_sum
          have hins_mem : insert j T ∈ goodSets := by
            refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _),
              Finset.Subset.trans hT_sub (Finset.subset_insert j T), ?_⟩
            rw [Finset.sum_insert hjnotT]
            linarith
          have hle_card := hT_max (insert j T) hins_mem
          rw [Finset.card_insert_of_notMem hjnotT] at hle_card
          omega
        have hdisj_TRlo : Disjoint T R_lo := Finset.disjoint_left.2 fun j hjT hjR ↦
          (Finset.mem_filter.1 (Finset.mem_filter.1 hjR).1).2.1 hjT
        have hsum_TRlo_le : (∑ j ∈ T, sizeM j) + (∑ j ∈ R_lo, sizeM j) ≤ inst.cap := by
          rw [← Finset.sum_union hdisj_TRlo]
          calc ∑ j ∈ T ∪ R_lo, sizeM j ≤ usedCapacity inst M :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ by
                  dsimp only [sizeM]; cases M j with
                  | none => exact le_rfl
                  | some u => exact (hvalid.size_pos u).le
            _ ≤ inst.cap := hM.2
        have hpair_le : sizeM j₁ + sizeM j₂ ≤ ∑ j ∈ R_lo, sizeM j := by
          have hsub2 : ({j₁, j₂} : Finset (Fin k)) ⊆ R_lo := by
            intro x hx
            rcases Finset.mem_insert.1 hx with rfl | hx'
            · exact hj₁
            · rw [Finset.mem_singleton.1 hx']; exact hj₂
          calc sizeM j₁ + sizeM j₂ = ∑ j ∈ ({j₁, j₂} : Finset (Fin k)), sizeM j :=
                (Finset.sum_pair hne12).symm
            _ ≤ ∑ j ∈ R_lo, sizeM j :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun j _ _ ↦ by
                  dsimp only [sizeM]; cases M j with
                  | none => exact le_rfl
                  | some u => exact (hvalid.size_pos u).le
        have h1 := hexceed j₁ hj₁
        have h2' := hexceed j₂ hj₂
        have hsize_Rlo_lt : ∑ j ∈ R_lo, sizeM j < 2 * inst.size pe.1 := by linarith
        -- Now multiply by `inst.density pe.1 pe.2`!
        have hd_nn : 0 ≤ inst.density pe.1 pe.2 :=
          div_nonneg (hvalid.val_nonneg pe.1 pe.2) (hvalid.size_pos pe.1).le
        have hval_Rlo_le : ∑ j ∈ R_lo, valM j ≤ inst.density pe.1 pe.2 * ∑ j ∈ R_lo, sizeM j := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          obtain ⟨_, i, hMj, hnotlt⟩ := Finset.mem_filter.1 hj
          have hd_le : inst.density i j ≤ inst.density pe.1 pe.2 := by
            rcases pairLt_trichotomy inst (i, j) pe with hlt | heq | hgt
            · exact absurd hlt hnotlt
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              exact le_rfl
            · exact pairLt_density_le hgt
          have hsi : 0 < inst.size i := hvalid.size_pos i
          simp only [valM, sizeM, hMj]
          calc inst.val i j = inst.density i j * inst.size i := by
                rw [MatchingInstance.density_eq]; field_simp
            _ ≤ inst.density pe.1 pe.2 * inst.size i := mul_le_mul_of_nonneg_right hd_le hsi.le
        have hpe_val : inst.density pe.1 pe.2 * (2 * inst.size pe.1) = 2 * inst.val pe.1 pe.2 := by
          rw [MatchingInstance.density_eq]
          have hspe : inst.size pe.1 ≠ 0 := (hvalid.size_pos pe.1).ne'
          field_simp
        have hpe_le_vmax : inst.val pe.1 pe.2 ≤ maxFeasibleSingleValue inst :=
          val_le_maxFeasibleSingleValue inst (hvalid.size_le_cap pe.1)
        calc ∑ j ∈ R_lo, valM j
            ≤ inst.density pe.1 pe.2 * ∑ j ∈ R_lo, sizeM j := hval_Rlo_le
          _ ≤ inst.density pe.1 pe.2 * (2 * inst.size pe.1) :=
              mul_le_mul_of_nonneg_left hsize_Rlo_lt.le hd_nn
          _ = 2 * inst.val pe.1 pe.2 := hpe_val
          _ ≤ 2 * maxFeasibleSingleValue inst := by linarith
    linarith

/-- **Theorem 1 (`thm:main_approx`, `main.tex:412-414`, upper bound)** for Mechanism 2 using
repaired Mechanism 1: for every valid matching instance and every feasible matching `M`,
`v(M) ≤ 6 · SW^R`. -/
theorem theorem_main_approx_upper {n k : ℕ} {inst : MatchingInstance n k}
    (hvalid : ValidMatchingInstance inst) {M : Allocation n k} (hM : IsFeasible inst M) :
    welfare inst M ≤ 6 * expectedWelfareFinalMech inst := by
  rw [expectedWelfareFinalMech_eq, welfare_gVMax inst hvalid.val_nonneg, augmGreedy_eq]
  have h := unified_three_plus_three_bound (Or.inl rfl) hvalid hM
  linarith

/-- **Proposition 3 (`prop:ubfix`, `main.tex:576-578`, 12-approximation upper bound)**: Mechanism 4
(`alg:final_mech_fix`, running Mechanism 3 with probability `1/4` and `G(v_max)` with probability
`3/4`) achieves an expected 12-approximation to optimal social welfare on every valid
capacity-constrained matching instance. -/
theorem prop_ubfix_approx_upper {n k : ℕ} {inst : MatchingInstance n k}
    (hvalid : ValidMatchingInstance inst) {M : Allocation n k} (hM : IsFeasible inst M) :
    welfare inst M ≤ 12 * expectedWelfareFinalMechFix inst := by
  rw [expectedWelfareFinalMechFix_eq, welfare_gVMax inst hvalid.val_nonneg, augmGreedyFix_eq]
  have h := unified_three_plus_three_bound (Or.inr rfl) hvalid hM
  have hvmax_nn : 0 ≤ maxFeasibleSingleValue inst := maxFeasibleSingleValue_nonneg inst
  linarith

end Papers.arxiv_2605_12040
