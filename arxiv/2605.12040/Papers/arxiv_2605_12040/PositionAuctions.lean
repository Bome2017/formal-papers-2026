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
import Papers.arxiv_2605_12040.Approximation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Structural Theory of Mechanism 3 for Position Auctions

Formalizes all sound structural results of Section 4.1 (`sec:mon`) from *Position Auctions with a
Capacity Constraint* (`arXiv:2605.12040`):

## Main definitions

* `agentBetter`: the strict agent-priority order induced by Mechanism 3's tie-breaking rule
  (`main.tex:481,489`).
* `IsQuiescent`: frontier quiescence predicate (`∀ p ∈ examined, ∀ q ∈ active, pairLt p q`).
* `canonMatch`: position-by-position canonical greedy matching (`main.tex:508`) on a pair set `S`.

## Main results

* `mech3Fix_examined_pos_prefix`, `mech3Fix_occ_better_mono`, `mech3Fix_examined_dominated`,
  `mech3Fix_occ_prefix_and_better`: structural position-auction invariants (`main.tex:491-493`).
* `corollary_reenter`: **Corollary 1 (`cor: re-enter`, `main.tex:494-499`)** — a displaced agent
  whose next-position pair was skipped immediately re-enters at position `j + 1`.
* `lemma_structure` and `lemma_structure_argmax`: **Lemma 3 (`lem:structure`, `main.tex:506-509`)**
  — the output of Mechanism 3 equals `canonMatch` on the examined frontier (both on capacity-stop
  and empty-queue termination; see `PositionAuctionsRefutation.lean` for the counterexample
  showing why the frontier threshold rather than literal `lastPopped` is needed on empty-queue
  termination).
* `observation_pigeon`: **Observation 1 (`obs:pigeon`, `main.tex:534-536`)** — any quiescent-popped
  pair `(x, y)` preceding `(i*, j*)` under an increased bid for `i*` is also examined under the
  original bid profile.
See `PositionAuctionsLemma4.lean` for **Lemma 4 (`lem:not-unassigned`, `main.tex:525-529`)** and
`PositionAuctionsRefutation.lean` for the refutations of Lemma 5, Theorem 2, and universal
truthfulness in Proposition 3.
-/

public section

namespace Papers.arxiv_2605_12040

/-! ### Agent Priority Order and Position-Auction Order Lemmas -/

/-- Strict agent priority order in Mechanism 3 (`main.tex:481,489`): `i₁` beats `i₂` if
`b i₁ > b i₂`, or `b i₁ = b i₂` and `s_{i₁} < s_{i₂}`, or both are equal and `i₁ < i₂`. -/
@[expose] def agentBetter {n k : ℕ} (P : PositionAuction n k) (b : Fin n → ℝ)
    (i₁ i₂ : Fin n) : Prop :=
  b i₂ < b i₁ ∨
    (b i₁ = b i₂ ∧ P.size i₁ < P.size i₂) ∨
    (b i₁ = b i₂ ∧ P.size i₁ = P.size i₂ ∧ i₁ < i₂)

/-- `agentBetter` is irreflexive. -/
theorem agentBetter_irrefl {n k : ℕ} (P : PositionAuction n k) (b : Fin n → ℝ) (i : Fin n) :
    ¬ agentBetter P b i i := by
  rintro (h | ⟨_, h⟩ | ⟨_, _, h⟩) <;> exact lt_irrefl _ h

/-- `agentBetter` is transitive. -/
theorem agentBetter_trans {n k : ℕ} (P : PositionAuction n k) (b : Fin n → ℝ) {i₁ i₂ i₃ : Fin n}
    (h₁₂ : agentBetter P b i₁ i₂) (h₂₃ : agentBetter P b i₂ i₃) : agentBetter P b i₁ i₃ := by
  rcases h₁₂ with h₁ | ⟨hb₁, hs₁⟩ | ⟨hb₁, hs₁, hi₁⟩ <;>
    rcases h₂₃ with h₂ | ⟨hb₂, hs₂⟩ | ⟨hb₂, hs₂, hi₂⟩
  · exact Or.inl (lt_trans h₂ h₁)
  · exact Or.inl (hb₂ ▸ h₁)
  · exact Or.inl (hb₂ ▸ h₁)
  · exact Or.inl (hb₁.symm ▸ h₂)
  · exact Or.inr (Or.inl ⟨hb₁.trans hb₂, lt_trans hs₁ hs₂⟩)
  · exact Or.inr (Or.inl ⟨hb₁.trans hb₂, hs₂ ▸ hs₁⟩)
  · exact Or.inl (hb₁.symm ▸ h₂)
  · exact Or.inr (Or.inl ⟨hb₁.trans hb₂, hs₁.symm ▸ hs₂⟩)
  · exact Or.inr (Or.inr ⟨hb₁.trans hb₂, hs₁.trans hs₂, lt_trans hi₁ hi₂⟩)

/-- `agentBetter` is asymmetric. -/
theorem agentBetter_asymm {n k : ℕ} (P : PositionAuction n k) (b : Fin n → ℝ) {i₁ i₂ : Fin n}
    (h : agentBetter P b i₁ i₂) : ¬ agentBetter P b i₂ i₁ :=
  fun h' ↦ agentBetter_irrefl P b i₁ (agentBetter_trans P b h h')

/-- `agentBetter` satisfies trichotomy. -/
theorem agentBetter_trichotomy {n k : ℕ} (P : PositionAuction n k) (b : Fin n → ℝ) (i₁ i₂ : Fin n) :
    agentBetter P b i₁ i₂ ∨ i₁ = i₂ ∨ agentBetter P b i₂ i₁ := by
  rcases lt_trichotomy (b i₂) (b i₁) with hb | hb | hb
  · exact Or.inl (Or.inl hb)
  · rcases lt_trichotomy (P.size i₁) (P.size i₂) with hs | hs | hs
    · exact Or.inl (Or.inr (Or.inl ⟨hb.symm, hs⟩))
    · rcases lt_trichotomy i₁ i₂ with hi | hi | hi
      · exact Or.inl (Or.inr (Or.inr ⟨hb.symm, hs, hi⟩))
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hb, hs.symm, hi⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, hs⟩)))
  · exact Or.inr (Or.inr (Or.inl hb))

/-- `agentBetter P b i₁ i₂` implies `b i₂ ≤ b i₁`. -/
theorem agentBetter_bid_le {n k : ℕ} {P : PositionAuction n k} {b : Fin n → ℝ} {i₁ i₂ : Fin n}
    (h : agentBetter P b i₁ i₂) : b i₂ ≤ b i₁ := by
  rcases h with hlt | ⟨heq, _⟩ | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.ge
  · exact heq.ge

/-- In a position auction with positive CTR `a_j > 0`, Mechanism 3's replacement predicate is
equivalent to `agentBetter P b i ip`. -/
theorem mech3Fix_replaces_iff_agentBetter {n k : ℕ} (P : PositionAuction n k) (b : Fin n → ℝ)
    {i ip : Fin n} {j : Fin k} (hctr : 0 < P.ctr j) :
    AugmGreedyMode.mech3Fix.replaces (P.toMatchingInstance b) i ip j ↔ agentBetter P b i ip := by
  simp only [AugmGreedyMode.replaces_mech3Fix, PositionAuction.toMatchingInstance_val,
    PositionAuction.toMatchingInstance_size, agentBetter,
    mul_lt_mul_iff_left₀ hctr, mul_eq_mul_right_iff, hctr.ne', or_false]

/-- For a fixed agent `i` with `0 ≤ b i` in a strict position auction, earlier positions strictly
precede later positions in `pairLt`. -/
theorem pairLt_pos_mono {n k : ℕ} {P : PositionAuction n k} (hP : StrictPositionAuction P)
    {b : Fin n → ℝ} (hb : ∀ i, 0 ≤ b i) (i : Fin n) {j₁ j₂ : Fin k} (hj : j₁ < j₂) :
    pairLt (P.toMatchingInstance b) (i, j₁) (i, j₂) := by
  rcases eq_or_lt_of_le (hb i) with hb0 | hbpos
  · right
    refine ⟨?_, Or.inr ⟨rfl, hj⟩⟩
    simp [PositionAuction.toMatchingInstance_density, ← hb0]
  · left
    simp only [PositionAuction.toMatchingInstance_density]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (hP.ctr_strictAnti hj) hbpos)
      (hP.size_pos i)

/-- Updating agent `iStar` does not affect `agentBetter` between agents `u, w ≠ iStar`. -/
theorem agentBetter_update_ne {n k : ℕ} (P : PositionAuction n k) (b : Fin n → ℝ)
    (iStar : Fin n) (v' : ℝ) {u w : Fin n} (hu : u ≠ iStar) (hw : w ≠ iStar) :
    agentBetter P (Function.update b iStar v') u w ↔ agentBetter P b u w := by
  simp only [agentBetter, Function.update_of_ne hu, Function.update_of_ne hw]

/-- Increasing agent `iStar`'s bid preserves `agentBetter` when `iStar` is on the left. -/
theorem agentBetter_of_update_left {n k : ℕ} (P : PositionAuction n k) (b : Fin n → ℝ)
    {iStar u : Fin n} {v' : ℝ} (hinc : b iStar < v') (hu : u ≠ iStar)
    (h : agentBetter P b iStar u) : agentBetter P (Function.update b iStar v') iStar u := by
  left
  rw [Function.update_self, Function.update_of_ne hu]
  exact lt_of_le_of_lt (agentBetter_bid_le h) hinc

/-- If `u ≠ iStar` beats `iStar` after increasing `iStar`'s bid, it beat `iStar` before. -/
theorem agentBetter_of_update_right {n k : ℕ} (P : PositionAuction n k) (b : Fin n → ℝ)
    {iStar u : Fin n} {v' : ℝ} (hinc : b iStar < v') (hu : u ≠ iStar)
    (h : agentBetter P (Function.update b iStar v') u iStar) : agentBetter P b u iStar := by
  left
  have hle := agentBetter_bid_le h
  rw [Function.update_self, Function.update_of_ne hu] at hle
  exact lt_of_lt_of_le hinc hle

/-- Updating `iStar`'s bid does not change `pairLt` between pairs with agents `≠ iStar`. -/
theorem pairLt_update_ne {n k : ℕ} (P : PositionAuction n k) (b : Fin n → ℝ)
    (iStar : Fin n) (v' : ℝ) {p q : Fin n × Fin k} (hp : p.1 ≠ iStar) (hq : q.1 ≠ iStar) :
    pairLt (P.toMatchingInstance (Function.update b iStar v')) p q ↔
      pairLt (P.toMatchingInstance b) p q := by
  simp only [pairLt_iff, PositionAuction.toMatchingInstance_density,
    Function.update_of_ne hp, Function.update_of_ne hq]

/-- Increasing `iStar`'s bid preserves `pairLt (iStar, j) q` when `q.1 ≠ iStar`. -/
theorem pairLt_update_of_left_eq {n k : ℕ} {P : PositionAuction n k}
    (hP : StrictPositionAuction P) (b : Fin n → ℝ) {iStar : Fin n} {v' : ℝ} (hinc : b iStar < v')
    {j : Fin k} {q : Fin n × Fin k} (hq : q.1 ≠ iStar)
    (h : pairLt (P.toMatchingInstance b) (iStar, j) q) :
    pairLt (P.toMatchingInstance (Function.update b iStar v')) (iStar, j) q := by
  left
  have hle := pairLt_density_le h
  have hstrict : (P.toMatchingInstance b).density iStar j <
      (P.toMatchingInstance (Function.update b iStar v')).density iStar j := by
    simp only [PositionAuction.toMatchingInstance_density, Function.update_self]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hinc (hP.ctr_pos j)) (hP.size_pos iStar)
  have hqeq : (P.toMatchingInstance (Function.update b iStar v')).density q.1 q.2 =
      (P.toMatchingInstance b).density q.1 q.2 := by
    simp only [PositionAuction.toMatchingInstance_density, Function.update_of_ne hq]
  rw [hqeq]
  exact lt_of_le_of_lt hle hstrict

/-- If `q` (`q.1 ≠ iStar`) precedes `(iStar, j)` after increasing `iStar`'s bid, it did before. -/
theorem pairLt_of_update_right_eq {n k : ℕ} {P : PositionAuction n k}
    (hP : StrictPositionAuction P) (b : Fin n → ℝ) {iStar : Fin n} {v' : ℝ} (hinc : b iStar < v')
    {j : Fin k} {q : Fin n × Fin k} (hq : q.1 ≠ iStar)
    (h : pairLt (P.toMatchingInstance (Function.update b iStar v')) q (iStar, j)) :
    pairLt (P.toMatchingInstance b) q (iStar, j) := by
  left
  have hle := pairLt_density_le h
  have hstrict : (P.toMatchingInstance b).density iStar j <
      (P.toMatchingInstance (Function.update b iStar v')).density iStar j := by
    simp only [PositionAuction.toMatchingInstance_density, Function.update_self]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hinc (hP.ctr_pos j)) (hP.size_pos iStar)
  have hqeq : (P.toMatchingInstance (Function.update b iStar v')).density q.1 q.2 =
      (P.toMatchingInstance b).density q.1 q.2 := by
    simp only [PositionAuction.toMatchingInstance_density, Function.update_of_ne hq]
  rw [hqeq] at hle
  exact lt_of_lt_of_le hstrict hle

/-! ### Core Position-Auction Invariants (P1–P4) -/

/-- Position-prefix invariant (P1, `main.tex:491`): for every agent `i`, examined positions form a
prefix of `Fin k`, and while `i` occupies position `j₁`, no later position `j₂ > j₁` has been
examined for `i`. -/
theorem mech3Fix_examined_pos_prefix {n k : ℕ} {P : PositionAuction n k}
    (hP : StrictPositionAuction P) {b : Fin n → ℝ} (hb : ∀ i, 0 ≤ b i) (t : ℕ) :
    let st := augmGreedyTrace .mech3Fix (P.toMatchingInstance b) t
    (∀ i (j₁ j₂ : Fin k), j₁ < j₂ → (i, j₂) ∈ st.examined → (i, j₁) ∈ st.examined) ∧
    (∀ i (j₁ j₂ : Fin k), st.occ j₁ = some i → j₁ < j₂ → (i, j₂) ∉ st.examined) := by
  set inst := P.toMatchingInstance b
  induction t with
  | zero =>
    refine ⟨fun i j₁ j₂ _ h ↦ ?_, fun i j₁ j₂ h _ ↦ ?_⟩
    · simp [augmGreedyTrace_zero] at h
    · simp [augmGreedyTrace_zero, emptyAllocation_eq_none] at h
  | succ t ih =>
    rcases ih with ⟨hpref, hgt⟩
    dsimp only
    rw [augmGreedyTrace_succ]
    set st := augmGreedyTrace .mech3Fix inst t
    have hact := (augmGreedyTrace_active_and_matching .mech3Fix inst t).2.1
    cases hhalt : st.halted with
    | true => rw [augmGreedyStep_of_halted .mech3Fix inst hhalt]; exact ⟨hpref, hgt⟩
    | false =>
      by_cases hne : st.active.Nonempty
      · set p := minPair inst st.active hne
        have hp_def : minPair inst st.active hne = p := rfl
        have hp_mem : p ∈ st.active := minPair_mem inst st.active hne
        have hp_not_ex : p ∉ st.examined := (hact p).1 hp_mem |>.1
        have hp_unass : ∀ j', st.occ j' ≠ some p.1 := (hact p).1 hp_mem |>.2
        have hp_prev : ∀ j₁ : Fin k, j₁ < p.2 → (p.1, j₁) ∈ st.examined := by
          intro j₁ hj₁
          by_contra hnot
          have hmem : (p.1, j₁) ∈ st.active := (hact (p.1, j₁)).2 ⟨hnot, hp_unass⟩
          rcases minPair_le inst st.active hne hmem with heq | hlt
          · have hj_eq : j₁ = p.2 := congrArg Prod.snd heq
            exact lt_irrefl p.2 (hj_eq ▸ hj₁)
          · exact pairLt_asymm inst (pairLt_pos_mono hP hb p.1 hj₁) hlt
        have hins_pref : ∀ i (j₁ j₂ : Fin k), j₁ < j₂ →
            (i, j₂) ∈ insert p st.examined → (i, j₁) ∈ insert p st.examined := by
          intro i j₁ j₂ hj hmem
          rcases Finset.mem_insert.1 hmem with heq | hmem'
          · have hi : i = p.1 := congrArg Prod.fst heq
            have hj2 : j₂ = p.2 := congrArg Prod.snd heq
            rw [hi]
            exact Finset.mem_insert_of_mem (hp_prev j₁ (hj2 ▸ hj))
          · exact Finset.mem_insert_of_mem (hpref i j₁ j₂ hj hmem')
        have hins_gt_upd : ∀ i (j₁ j₂ : Fin k),
            Function.update st.occ p.2 (some p.1) j₁ = some i → j₁ < j₂ →
            (i, j₂) ∉ insert p st.examined := by
          intro i j₁ j₂ hocc hj hmem
          by_cases hj1 : j₁ = p.2
          · subst hj1
            rw [Function.update_self] at hocc
            cases hocc
            rcases Finset.mem_insert.1 hmem with heq | hmem'
            · exact lt_irrefl p.2 (congrArg Prod.snd heq ▸ hj)
            · exact hp_not_ex (hpref p.1 p.2 j₂ hj hmem')
          · rw [Function.update_of_ne hj1] at hocc
            rcases Finset.mem_insert.1 hmem with heq | hmem'
            · exact hp_unass j₁ (hocc.trans (congrArg some (congrArg Prod.fst heq)))
            · exact hgt i j₁ j₂ hocc hj hmem'
        have hins_gt_same : ∀ i (j₁ j₂ : Fin k), st.occ j₁ = some i → j₁ < j₂ →
            (i, j₂) ∉ insert p st.examined := by
          intro i j₁ j₂ hocc hj hmem
          rcases Finset.mem_insert.1 hmem with heq | hmem'
          · exact hp_unass j₁ (hocc.trans (congrArg some (congrArg Prod.fst heq)))
          · exact hgt i j₁ j₂ hocc hj hmem'
        cases hj : st.occ p.2 with
        | none =>
          by_cases hfit : inst.size p.1 ≤ st.remCap
          · rw [augmGreedyStep_none_fit .mech3Fix inst hhalt hne hp_def hj hfit]
            exact ⟨hins_pref, hins_gt_upd⟩
          · rw [augmGreedyStep_none_fail_stop .mech3Fix inst hhalt hne hp_def hj hfit rfl]
            exact ⟨hpref, hgt⟩
        | some ip =>
          by_cases hfit : AugmGreedyMode.mech3Fix.fitsOccupied st.remCap (inst.size p.1)
              (inst.size ip)
          · by_cases hrep : AugmGreedyMode.mech3Fix.replaces inst p.1 ip p.2
            · rw [augmGreedyStep_some_replace .mech3Fix inst hhalt hne hp_def hj hfit hrep]
              exact ⟨hins_pref, hins_gt_upd⟩
            · rw [augmGreedyStep_some_reject .mech3Fix inst hhalt hne hp_def hj hfit hrep]
              exact ⟨hins_pref, hins_gt_same⟩
          · rw [augmGreedyStep_some_fail_stop .mech3Fix inst hhalt hne hp_def hj hfit rfl]
            exact ⟨hpref, hgt⟩
      · rw [augmGreedyStep_of_empty .mech3Fix inst hhalt hne]
        exact ⟨hpref, hgt⟩

/-- Occupants at any fixed position only improve under `agentBetter` along a trace of Mechanism 3
(`main.tex:493`). -/
theorem mech3Fix_occ_better_mono {n k : ℕ} {P : PositionAuction n k}
    (hP : StrictPositionAuction P) (b : Fin n → ℝ) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    {j : Fin k} {i₁ : Fin n}
    (h₁ : (augmGreedyTrace .mech3Fix (P.toMatchingInstance b) t₁).occ j = some i₁) :
    ∃ i₂, (augmGreedyTrace .mech3Fix (P.toMatchingInstance b) t₂).occ j = some i₂ ∧
      (i₂ = i₁ ∨ agentBetter P b i₂ i₁) := by
  set inst := P.toMatchingInstance b
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => exact ⟨i₁, h₁, Or.inl rfl⟩
  | succ d ih =>
    obtain ⟨a, ha, hba⟩ := ih
    rw [Nat.add_succ, augmGreedyTrace_succ]
    set st := augmGreedyTrace .mech3Fix inst (t₁ + d)
    exact augmGreedyStep_cases .mech3Fix inst st
      (fun s ↦ ∃ i₂, s.occ j = some i₂ ∧ (i₂ = i₁ ∨ agentBetter P b i₂ i₁))
      (fun _ ↦ ⟨a, ha, hba⟩) (fun _ _ ↦ ⟨a, ha, hba⟩)
      (fun _ _ p _ hj _ ↦ by
        have hjne : j ≠ p.2 := fun heq ↦ by rw [heq, hj] at ha; cases ha
        exact ⟨a, by dsimp only; rw [Function.update_of_ne hjne]; exact ha, hba⟩)
      (fun _ _ _ _ _ ↦ ⟨a, ha, hba⟩) (fun _ _ _ _ ↦ ⟨a, ha, hba⟩)
      (fun _ _ p _ ip hj _ hrep ↦ by
        by_cases hjeq : j = p.2
        · subst hjeq; rw [hj] at ha; cases ha
          have hbet : agentBetter P b p.1 a :=
            (mech3Fix_replaces_iff_agentBetter P b (hP.ctr_pos p.2)).1 hrep
          refine ⟨p.1, by dsimp only; rw [Function.update_self], Or.inr ?_⟩
          rcases hba with rfl | hba'
          · exact hbet
          · exact agentBetter_trans P b hbet hba'
        · exact ⟨a, by dsimp only; rw [Function.update_of_ne hjeq]; exact ha, hba⟩)

/-- Examined-pair domination invariant (P4, `main.tex:492`): for every examined pair `(i, j)`,
position `j` is occupied by `i` or by an agent strictly beating `i` in `agentBetter`. -/
theorem mech3Fix_examined_dominated {n k : ℕ} {P : PositionAuction n k}
    (hP : StrictPositionAuction P) (b : Fin n → ℝ) (t : ℕ) :
    let st := augmGreedyTrace .mech3Fix (P.toMatchingInstance b) t
    ∀ p ∈ st.examined, ∃ u, st.occ p.2 = some u ∧ (u = p.1 ∨ agentBetter P b u p.1) := by
  dsimp only
  set inst := P.toMatchingInstance b
  induction t with
  | zero => intro p hp; simp [augmGreedyTrace_zero] at hp
  | succ t ih =>
    rw [augmGreedyTrace_succ]
    set st := augmGreedyTrace .mech3Fix inst t
    have hact := (augmGreedyTrace_active_and_matching .mech3Fix inst t).2.1
    cases hhalt : st.halted with
    | true => rw [augmGreedyStep_of_halted .mech3Fix inst hhalt]; exact ih
    | false =>
      by_cases hne : st.active.Nonempty
      · set p := minPair inst st.active hne
        have hp_def : minPair inst st.active hne = p := rfl
        have hp_unass : ∀ j', st.occ j' ≠ some p.1 :=
          (hact p).1 (minPair_mem inst st.active hne) |>.2
        cases hj : st.occ p.2 with
        | none =>
          by_cases hfit : inst.size p.1 ≤ st.remCap
          · rw [augmGreedyStep_none_fit .mech3Fix inst hhalt hne hp_def hj hfit]; dsimp only
            intro q hq
            rcases Finset.mem_insert.1 hq with rfl | hq'
            · exact ⟨p.1, by rw [Function.update_self], Or.inl rfl⟩
            · obtain ⟨u, hu, hbu⟩ := ih q hq'
              have hjne : q.2 ≠ p.2 := fun heq ↦ by rw [heq, hj] at hu; cases hu
              exact ⟨u, by rw [Function.update_of_ne hjne]; exact hu, hbu⟩
          · rw [augmGreedyStep_none_fail_stop .mech3Fix inst hhalt hne hp_def hj hfit rfl]
            exact ih
        | some ip =>
          by_cases hfit : AugmGreedyMode.mech3Fix.fitsOccupied st.remCap (inst.size p.1)
              (inst.size ip)
          · by_cases hrep : AugmGreedyMode.mech3Fix.replaces inst p.1 ip p.2
            · rw [augmGreedyStep_some_replace .mech3Fix inst hhalt hne hp_def hj hfit hrep]
              dsimp only
              have hbet : agentBetter P b p.1 ip :=
                (mech3Fix_replaces_iff_agentBetter P b (hP.ctr_pos p.2)).1 hrep
              intro q hq
              rcases Finset.mem_insert.1 hq with rfl | hq'
              · exact ⟨p.1, by rw [Function.update_self], Or.inl rfl⟩
              · obtain ⟨u, hu, hbu⟩ := ih q hq'
                by_cases hjeq : q.2 = p.2
                · rw [hjeq, hj] at hu; cases hu
                  refine ⟨p.1, by rw [hjeq, Function.update_self], Or.inr ?_⟩
                  rcases hbu with rfl | hbu'
                  · exact hbet
                  · exact agentBetter_trans P b hbet hbu'
                · exact ⟨u, by rw [Function.update_of_ne hjeq]; exact hu, hbu⟩
            · rw [augmGreedyStep_some_reject .mech3Fix inst hhalt hne hp_def hj hfit hrep]
              dsimp only
              intro q hq
              rcases Finset.mem_insert.1 hq with rfl | hq'
              · have hne_ip : p.1 ≠ ip := fun h ↦ hp_unass p.2 (hj.trans (congrArg some h.symm))
                have hbet : agentBetter P b ip p.1 := by
                  rcases agentBetter_trichotomy P b p.1 ip with h1 | h1 | h1
                  · exact absurd ((mech3Fix_replaces_iff_agentBetter P b
                      (hP.ctr_pos p.2)).2 h1) hrep
                  · exact absurd h1 hne_ip
                  · exact h1
                exact ⟨ip, hj, Or.inr hbet⟩
              · exact ih q hq'
          · rw [augmGreedyStep_some_fail_stop .mech3Fix inst hhalt hne hp_def hj hfit rfl]
            exact ih
      · rw [augmGreedyStep_of_empty .mech3Fix inst hhalt hne]; exact ih

/-- Prefix-occupancy and monotone-priority invariants (P2 & P3, `main.tex:491-492`): if position
`j₂` is occupied by `i₂` and `j₁ < j₂`, then position `j₁` is occupied by some agent `i₁` strictly
beating `i₂` in `agentBetter`. -/
theorem mech3Fix_occ_prefix_and_better {n k : ℕ} {P : PositionAuction n k}
    (hP : StrictPositionAuction P) {b : Fin n → ℝ} (hb : ∀ i, 0 ≤ b i) (t : ℕ)
    {j₁ j₂ : Fin k} (hj : j₁ < j₂) {i₂ : Fin n}
    (hocc : (augmGreedyTrace .mech3Fix (P.toMatchingInstance b) t).occ j₂ = some i₂) :
    ∃ i₁, (augmGreedyTrace .mech3Fix (P.toMatchingInstance b) t).occ j₁ = some i₁ ∧
      agentBetter P b i₁ i₂ := by
  have hm := (augmGreedyTrace_active_and_matching .mech3Fix (P.toMatchingInstance b) t).1
  have hex2 : (i₂, j₂) ∈ (augmGreedyTrace .mech3Fix (P.toMatchingInstance b) t).examined :=
    (augmGreedyTrace_active_and_matching .mech3Fix (P.toMatchingInstance b) t).2.2 j₂ i₂ hocc
  have hex1 : (i₂, j₁) ∈ (augmGreedyTrace .mech3Fix (P.toMatchingInstance b) t).examined :=
    (mech3Fix_examined_pos_prefix hP hb t).1 i₂ j₁ j₂ hj hex2
  obtain ⟨i₁, hi₁, hbet⟩ := mech3Fix_examined_dominated hP b t (i₂, j₁) hex1
  rcases hbet with rfl | hbet'
  · exact absurd (hm j₁ j₂ i₁ hi₁ hocc) (ne_of_lt hj)
  · exact ⟨i₁, hi₁, hbet'⟩

/-! ### Frontier Quiescence, Cascade Conservation, and Corollary 1 -/

/-- A state of Mechanism 3 is *quiescent* if every examined pair strictly precedes every currently
active pair in `pairLt`. -/
@[expose] def IsQuiescent {n k : ℕ} (inst : MatchingInstance n k)
    (st : AugmGreedyState n k) : Prop :=
  ∀ p ∈ st.examined, ∀ q ∈ st.active, pairLt inst p q

/-- Displacement-cascade state starting from a quiescent state with remaining capacity `w₀`. -/
private def IsCascadeFrom {n k : ℕ} (P : PositionAuction n k) (b : Fin n → ℝ)
    (w₀ : ℝ) (st : AugmGreedyState n k) : Prop :=
  ∃ (d : Fin n) (j_d : Fin k) (x : Fin n) (y : Fin k),
    (d, j_d) ∈ st.examined ∧
    (∀ j', st.occ j' ≠ some d) ∧
    (∀ r ∈ st.examined, ∀ q ∈ st.active, q.1 ≠ d → pairLt (P.toMatchingInstance b) r q) ∧
    P.size d ≤ st.remCap ∧
    (∀ j' : Fin k, j_d < j' → ∀ ip, st.occ j' = some ip → agentBetter P b d ip) ∧
    (x, y) ∈ st.examined ∧
    (∀ r ∈ st.examined, r = (x, y) ∨ pairLt (P.toMatchingInstance b) r (x, y)) ∧
    agentBetter P b x d ∧
    y ≤ j_d ∧
    ((∀ i, 0 < b i) → st.remCap ≤ w₀ + P.size d - P.size x)

private theorem size_le_of_cascade_bound {n k : ℕ} {P : PositionAuction n k}
    (hP : StrictPositionAuction P) {b : Fin n → ℝ} (hbpos : ∀ i, 0 < b i)
    {x d : Fin n} {y j_d : Fin k} (hbet : agentBetter P b x d) (hy : y ≤ j_d)
    (hdens : (P.toMatchingInstance b).density x y ≤ (P.toMatchingInstance b).density d j_d) :
    P.size d ≤ P.size x := by
  have hbx : b d ≤ b x := agentBetter_bid_le hbet
  have hay : P.ctr j_d ≤ P.ctr y := by
    rcases eq_or_lt_of_le hy with rfl | hlt
    · exact le_rfl
    · exact (hP.ctr_strictAnti hlt).le
  have hbd_pos : 0 < b d * P.ctr j_d := mul_pos (hbpos d) (hP.ctr_pos j_d)
  have hprod : b d * P.ctr j_d ≤ b x * P.ctr y :=
    mul_le_mul hbx hay (hP.ctr_pos j_d).le (le_trans (hbpos d).le hbx)
  simp only [PositionAuction.toMatchingInstance_density] at hdens
  rw [div_le_div_iff₀ (hP.size_pos x) (hP.size_pos d)] at hdens
  have h1 : (b d * P.ctr j_d) * P.size d ≤ (b d * P.ctr j_d) * P.size x :=
    le_trans (mul_le_mul_of_nonneg_right hprod (hP.size_pos d).le) hdens
  exact le_of_mul_le_mul_left h1 hbd_pos

private theorem cascade_remCap_le {n k : ℕ} {P : PositionAuction n k}
    (hP : StrictPositionAuction P) {b : Fin n → ℝ} (hbpos : ∀ i, 0 < b i)
    {w₀ : ℝ} {st : AugmGreedyState n k} (hc : IsCascadeFrom P b w₀ st) :
    st.remCap ≤ w₀ := by
  rcases hc with ⟨d, j_d, x, y, hd_ex, _, _, _, _, _, hmax, hbet, hy, hcap⟩
  have hdens : (P.toMatchingInstance b).density x y ≤ (P.toMatchingInstance b).density d j_d := by
    rcases hmax (d, j_d) hd_ex with heq | hlt
    · have h1 : d = x := congrArg Prod.fst heq
      have h2 : j_d = y := congrArg Prod.snd heq
      rw [h1, h2]
    · exact pairLt_density_le hlt
  have hsle := size_le_of_cascade_bound hP hbpos hbet hy hdens
  linarith [hcap hbpos]

/-- General 2-case frontier invariant (`IsQuiescent ∨ IsCascadeFrom`) starting from any quiescent
step `t₀`. -/
private theorem mech3Fix_cascade_from_quiescent {n k : ℕ} {P : PositionAuction n k}
    (hP : StrictPositionAuction P) {b : Fin n → ℝ} (hb : ∀ i, 0 ≤ b i)
    {t₀ : ℕ} (hq₀ : IsQuiescent (P.toMatchingInstance b)
      (augmGreedyTrace .mech3Fix (P.toMatchingInstance b) t₀)) (m : ℕ) :
    let inst := P.toMatchingInstance b
    let st := augmGreedyTrace .mech3Fix inst (t₀ + m)
    let w₀ := (augmGreedyTrace .mech3Fix inst t₀).remCap
    (IsQuiescent inst st ∧ ((∀ i, 0 < b i) → st.remCap ≤ w₀)) ∨ IsCascadeFrom P b w₀ st := by
  set inst := P.toMatchingInstance b
  set w₀ := (augmGreedyTrace .mech3Fix inst t₀).remCap
  induction m with
  | zero => exact Or.inl ⟨hq₀, fun _ ↦ le_rfl⟩
  | succ m ih =>
    dsimp only
    set st := augmGreedyTrace .mech3Fix inst (t₀ + m)
    change (IsQuiescent inst (augmGreedyStep .mech3Fix inst st) ∧
        ((∀ i, 0 < b i) → (augmGreedyStep .mech3Fix inst st).remCap ≤ w₀)) ∨
      IsCascadeFrom P b w₀ (augmGreedyStep .mech3Fix inst st)
    have hact := (augmGreedyTrace_active_and_matching .mech3Fix inst (t₀ + m)).2.1
    have hm := (augmGreedyTrace_active_and_matching .mech3Fix inst (t₀ + m)).1
    have hocc_ex := (augmGreedyTrace_active_and_matching .mech3Fix inst (t₀ + m)).2.2
    have hstep_quiesc : IsQuiescent inst st → ((∀ i, 0 < b i) → st.remCap ≤ w₀) →
        (IsQuiescent inst (augmGreedyStep .mech3Fix inst st) ∧
          ((∀ i, 0 < b i) → (augmGreedyStep .mech3Fix inst st).remCap ≤ w₀)) ∨
        IsCascadeFrom P b w₀ (augmGreedyStep .mech3Fix inst st) := by
      intro hq hwle
      cases hhalt : st.halted with
      | true => rw [augmGreedyStep_of_halted .mech3Fix inst hhalt]; exact Or.inl ⟨hq, hwle⟩
      | false =>
        by_cases hne : st.active.Nonempty
        · set p := minPair inst st.active hne
          have hp_def : minPair inst st.active hne = p := rfl
          have hp_mem : p ∈ st.active := minPair_mem inst st.active hne
          have hp_unass : ∀ j', st.occ j' ≠ some p.1 := (hact p).1 hp_mem |>.2
          have hall_lt : ∀ r ∈ insert p st.examined, ∀ q ∈ st.active.erase p, pairLt inst r q := by
            intro r hr q hq'
            have hq_mem : q ∈ st.active := Finset.mem_of_mem_erase hq'
            have hq_ne : q ≠ p := Finset.ne_of_mem_erase hq'
            rcases Finset.mem_insert.1 hr with rfl | hr'
            · rcases minPair_le inst st.active hne hq_mem with heq | hlt
              · exact absurd heq hq_ne
              · exact hlt
            · exact hq r hr' q hq_mem
          cases hj : st.occ p.2 with
          | none =>
            by_cases hfit : inst.size p.1 ≤ st.remCap
            · rw [augmGreedyStep_none_fit .mech3Fix inst hhalt hne hp_def hj hfit]
              refine Or.inl ⟨fun r hr q hq' ↦ hall_lt r hr q (Finset.mem_filter.1 hq').1, ?_⟩
              intro hbpos
              have := hP.size_pos p.1
              have := hwle hbpos
              change st.remCap - P.size p.1 ≤ w₀
              linarith
            · rw [augmGreedyStep_none_fail_stop .mech3Fix inst hhalt hne hp_def hj hfit rfl]
              exact Or.inl ⟨hq, hwle⟩
          | some ip =>
            by_cases hfit : AugmGreedyMode.mech3Fix.fitsOccupied st.remCap (inst.size p.1)
                (inst.size ip)
            · by_cases hrep : AugmGreedyMode.mech3Fix.replaces inst p.1 ip p.2
              · rw [augmGreedyStep_some_replace .mech3Fix inst hhalt hne hp_def hj hfit hrep]
                have hfit' : P.size p.1 ≤ st.remCap := hfit
                have hbet : agentBetter P b p.1 ip :=
                  (mech3Fix_replaces_iff_agentBetter P b (hP.ctr_pos p.2)).1 hrep
                have hip_ne : ip ≠ p.1 := fun h ↦ hp_unass p.2 (hj.trans (congrArg some h))
                refine Or.inr ⟨ip, p.2, p.1, p.2,
                  Finset.mem_insert_of_mem (hocc_ex p.2 ip hj), ?_, ?_, ?_, ?_,
                  Finset.mem_insert_self p st.examined, ?_, hbet, le_rfl, ?_⟩
                · intro j' h'
                  dsimp only at h'
                  by_cases hj' : j' = p.2
                  · subst hj'; rw [Function.update_self] at h'
                    exact hip_ne (Option.some.inj h').symm
                  · rw [Function.update_of_ne hj'] at h'
                    exact hj' (hm j' p.2 ip h' hj)
                · intro r hr q hq' hqne
                  rcases Finset.mem_union.1 hq' with h1 | h2
                  · exact hall_lt r hr q (Finset.mem_filter.1 h1).1
                  · exact absurd (Finset.mem_filter.1 h2).2.1 hqne
                · change P.size ip ≤ st.remCap + P.size ip - P.size p.1
                  linarith
                · intro j' hlt u hu
                  dsimp only at hu
                  rw [Function.update_of_ne (ne_of_gt hlt)] at hu
                  obtain ⟨i₁, hi₁, hbi⟩ := mech3Fix_occ_prefix_and_better hP hb (t₀ + m) hlt hu
                  have : i₁ = ip := Option.some.inj (hi₁.symm.trans hj)
                  exact this ▸ hbi
                · intro r hr
                  rcases Finset.mem_insert.1 hr with rfl | hr'
                  · exact Or.inl rfl
                  · exact Or.inr (hq r hr' p hp_mem)
                · intro hbpos
                  have := hwle hbpos
                  change st.remCap + P.size ip - P.size p.1 ≤ w₀ + P.size ip - P.size p.1
                  linarith
              · rw [augmGreedyStep_some_reject .mech3Fix inst hhalt hne hp_def hj hfit hrep]
                exact Or.inl ⟨hall_lt, hwle⟩
            · rw [augmGreedyStep_some_fail_stop .mech3Fix inst hhalt hne hp_def hj hfit rfl]
              exact Or.inl ⟨hq, hwle⟩
        · rw [augmGreedyStep_of_empty .mech3Fix inst hhalt hne]; exact Or.inl ⟨hq, hwle⟩
    rcases ih with ⟨hq, hwle⟩ | hc
    · exact hstep_quiesc hq hwle
    · -- `st` is in `IsCascadeFrom`: if `st` is already quiescent, delegate to `hstep_quiesc`!
      by_cases hq : IsQuiescent inst st
      · exact hstep_quiesc hq (fun hbpos ↦ cascade_remCap_le hP hbpos hc)
      · rcases hc with ⟨d, j_d, x, y, hd_ex, hd_un, hother, hdfit, hbetter, hxy_ex, hmax,
          hbet_xd, hy_le, hrc_le⟩
        cases hhalt : st.halted with
        | true =>
          rw [augmGreedyStep_of_halted .mech3Fix inst hhalt]
          exact Or.inr ⟨d, j_d, x, y, hd_ex, hd_un, hother, hdfit, hbetter, hxy_ex, hmax,
            hbet_xd, hy_le, hrc_le⟩
        | false =>
          by_cases hne : st.active.Nonempty
          · set p := minPair inst st.active hne
            have hp_def : minPair inst st.active hne = p := rfl
            have hp_mem : p ∈ st.active := minPair_mem inst st.active hne
            have hp_not_ex : p ∉ st.examined := (hact p).1 hp_mem |>.1
            have hp1_eq : p.1 = d := by
              by_contra hpne
              apply hq
              intro r hr q hq'
              have hrp : pairLt inst r p := hother r hr p hp_mem hpne
              rcases minPair_le inst st.active hne hq' with rfl | hlt
              · exact hrp
              · exact pairLt_trans inst hrp hlt
            have hp_lt_xy : pairLt inst p (x, y) := by
              rcases pairLt_trichotomy inst p (x, y) with hlt | heq | hgt
              · exact hlt
              · exact absurd (heq ▸ hxy_ex) hp_not_ex
              · exfalso
                apply hq
                intro r hr q hq'
                have hrp : pairLt inst r p := by
                  rcases hmax r hr with rfl | hlt
                  · exact hgt
                  · exact pairLt_trans inst hlt hgt
                rcases minPair_le inst st.active hne hq' with rfl | hlt
                · exact hrp
                · exact pairLt_trans inst hrp hlt
            have hjd_lt : j_d < p.2 := by
              rcases lt_trichotomy j_d p.2 with hlt | heq | hgt
              · exact hlt
              · exfalso
                have hp_eq : p = (d, j_d) := Prod.ext hp1_eq heq.symm
                exact hp_not_ex (hp_eq ▸ hd_ex)
              · exact absurd ((mech3Fix_examined_pos_prefix hP hb (t₀ + m)).1 d p.2 j_d hgt
                  hd_ex) (hp1_eq ▸ hp_not_ex)
            have hp_fit : inst.size p.1 ≤ st.remCap := by
              change P.size p.1 ≤ st.remCap; rw [hp1_eq]; exact hdfit
            cases hj : st.occ p.2 with
            | none =>
              rw [augmGreedyStep_none_fit .mech3Fix inst hhalt hne hp_def hj hp_fit]
              left
              refine ⟨?_, ?_⟩
              · intro r hr q hq'
                have hq_er : q ∈ st.active.erase p := (Finset.mem_filter.1 hq').1
                have hq_ne_d : q.1 ≠ d := hp1_eq ▸ (Finset.mem_filter.1 hq').2
                have hq_act : q ∈ st.active := Finset.mem_of_mem_erase hq_er
                rcases Finset.mem_insert.1 hr with rfl | hr'
                · rcases minPair_le inst st.active hne hq_act with heq | hlt
                  · exact absurd heq (Finset.ne_of_mem_erase hq_er)
                  · exact hlt
                · exact hother r hr' q hq_act hq_ne_d
              · intro hbpos
                have h1 := hrc_le hbpos
                have hpx := hP.size_pos x
                change st.remCap - P.size p.1 ≤ w₀
                rw [hp1_eq]; linarith
            | some ip =>
              have hfit_occ : AugmGreedyMode.mech3Fix.fitsOccupied st.remCap (inst.size p.1)
                  (inst.size ip) := hp_fit
              have hbet_dip : agentBetter P b d ip := hbetter p.2 hjd_lt ip hj
              have hrep : AugmGreedyMode.mech3Fix.replaces inst p.1 ip p.2 :=
                (mech3Fix_replaces_iff_agentBetter P b (hP.ctr_pos p.2)).2 (hp1_eq ▸ hbet_dip)
              rw [augmGreedyStep_some_replace .mech3Fix inst hhalt hne hp_def hj hfit_occ hrep]
              have hip_ne : ip ≠ p.1 := fun h ↦
                hd_un p.2 (hj.trans (congrArg some (h.trans hp1_eq)))
              refine Or.inr ⟨ip, p.2, x, y,
                Finset.mem_insert_of_mem (hocc_ex p.2 ip hj), ?_, ?_, ?_, ?_,
                Finset.mem_insert_of_mem hxy_ex, ?_,
                agentBetter_trans P b hbet_xd hbet_dip, le_trans hy_le hjd_lt.le, ?_⟩
              · intro j' h'
                dsimp only at h'
                by_cases hj' : j' = p.2
                · subst hj'; rw [Function.update_self] at h'
                  exact hip_ne (Option.some.inj h').symm
                · rw [Function.update_of_ne hj'] at h'
                  exact hj' (hm j' p.2 ip h' hj)
              · intro r hr q hq' hqne
                rcases Finset.mem_union.1 hq' with h1 | h2
                · have hq_er : q ∈ st.active.erase p := (Finset.mem_filter.1 h1).1
                  have hq_ne_d : q.1 ≠ d := hp1_eq ▸ (Finset.mem_filter.1 h1).2
                  have hq_act : q ∈ st.active := Finset.mem_of_mem_erase hq_er
                  rcases Finset.mem_insert.1 hr with rfl | hr'
                  · rcases minPair_le inst st.active hne hq_act with heq | hlt
                    · exact absurd heq (Finset.ne_of_mem_erase hq_er)
                    · exact hlt
                  · exact hother r hr' q hq_act hq_ne_d
                · exact absurd (Finset.mem_filter.1 h2).2.1 hqne
              · change P.size ip ≤ st.remCap + P.size ip - P.size p.1
                rw [hp1_eq]; linarith
              · intro j' hlt u hu
                dsimp only at hu
                rw [Function.update_of_ne (ne_of_gt hlt)] at hu
                obtain ⟨i₁, hi₁, hbi⟩ := mech3Fix_occ_prefix_and_better hP hb (t₀ + m) hlt hu
                have : i₁ = ip := Option.some.inj (hi₁.symm.trans hj)
                exact this ▸ hbi
              · intro r hr
                rcases Finset.mem_insert.1 hr with rfl | hr'
                · exact Or.inr hp_lt_xy
                · exact hmax r hr'
              · intro hbpos
                have h1 := hrc_le hbpos
                change st.remCap + P.size ip - P.size p.1 ≤ w₀ + P.size ip - P.size x
                rw [hp1_eq]; linarith
          · rw [augmGreedyStep_of_empty .mech3Fix inst hhalt hne]
            exact Or.inl ⟨fun _ _ q hq' ↦ absurd ⟨q, hq'⟩ hne,
              fun hbpos ↦ cascade_remCap_le hP hbpos
                ⟨d, j_d, x, y, hd_ex, hd_un, hother, hdfit, hbetter, hxy_ex, hmax,
                  hbet_xd, hy_le, hrc_le⟩⟩

/-- Remaining capacity monotonicity for strictly positive bids: from any quiescent step `t₁`,
every later step `t₂ ≥ t₁` satisfies `remCap_{t₂} ≤ remCap_{t₁}`. -/
theorem mech3Fix_remCap_le_of_quiescent {n k : ℕ} {P : PositionAuction n k}
    (hP : StrictPositionAuction P) {b : Fin n → ℝ} (hbpos : ∀ i, 0 < b i)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (hq₁ : IsQuiescent (P.toMatchingInstance b)
      (augmGreedyTrace .mech3Fix (P.toMatchingInstance b) t₁)) :
    (augmGreedyTrace .mech3Fix (P.toMatchingInstance b) t₂).remCap ≤
      (augmGreedyTrace .mech3Fix (P.toMatchingInstance b) t₁).remCap := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
  rcases mech3Fix_cascade_from_quiescent hP (fun i ↦ (hbpos i).le) hq₁ m with ⟨_, h⟩ | hc
  · exact h hbpos
  · exact cascade_remCap_le hP hbpos hc

/-- Every halted state of Mechanism 3 on a strict position auction is quiescent (both on capacity
overflow and on empty-queue termination). -/
theorem mech3Fix_quiescent_of_halted {n k : ℕ} {P : PositionAuction n k}
    (hP : StrictPositionAuction P) {b : Fin n → ℝ} (hb : ∀ i, 0 ≤ b i)
    {t : ℕ} (hh : (augmGreedyTrace .mech3Fix (P.toMatchingInstance b) t).halted = true) :
    IsQuiescent (P.toMatchingInstance b)
      (augmGreedyTrace .mech3Fix (P.toMatchingInstance b) t) := by
  set inst := P.toMatchingInstance b
  have hq0 : IsQuiescent inst (augmGreedyTrace .mech3Fix inst 0) := by
    intro p hp; simp [augmGreedyTrace_zero] at hp
  have hinv := mech3Fix_cascade_from_quiescent hP hb hq0 t
  rw [Nat.zero_add] at hinv
  rcases hinv with ⟨hq, _⟩ | ⟨d, _, _, _, _, _, hother, hdfit, _, _, _, _, _, _⟩
  · exact hq
  · rcases augmGreedyTrace_halted_spec (Or.inr rfl) inst hP.size_pos t hh with
      ⟨_, hemp⟩ | ⟨stop, _, hstop_act, hstop_min, hstop_lt⟩
    · intro p _ q hq; rw [hemp] at hq; exact absurd hq (Finset.notMem_empty _)
    · have hstop_ne : stop.1 ≠ d := by
        intro heq
        have : P.size d < P.size d := lt_of_le_of_lt hdfit (heq ▸ hstop_lt)
        exact lt_irrefl _ this
      intro r hr q hq
      have hrs : pairLt inst r stop := hother r hr stop hstop_act hstop_ne
      rcases hstop_min q hq with rfl | hlt
      · exact hrs
      · exact pairLt_trans inst hrs hlt

/-- **Corollary 1 (`cor: re-enter`, `main.tex:494-499`)**: if agent `ip` is displaced from position
`j` at step `t`, `j + 1 < k`, and some examined pair `r` at step `t + 1` has lower priority than
`(ip, j + 1)` (i.e. `(ip, j + 1)` was skipped while `ip` occupied `j`), then at step `t + 2`
agent `ip` is immediately assigned to position `j + 1`. -/
theorem corollary_reenter {n k : ℕ} {P : PositionAuction n k}
    (hP : StrictPositionAuction P) {b : Fin n → ℝ} (hb : ∀ i, 0 ≤ b i)
    (t : ℕ) (ip : Fin n) (j : Fin k) (hj_next : j.val + 1 < k)
    (hnot_halted : (augmGreedyTrace .mech3Fix (P.toMatchingInstance b) t).halted = false)
    (hne : (augmGreedyTrace .mech3Fix (P.toMatchingInstance b) t).active.Nonempty)
    (hpos : (minPair (P.toMatchingInstance b)
      (augmGreedyTrace .mech3Fix (P.toMatchingInstance b) t).active hne).2 = j)
    (hocc : (augmGreedyTrace .mech3Fix (P.toMatchingInstance b) t).occ j = some ip)
    (hfit : P.size (minPair (P.toMatchingInstance b)
      (augmGreedyTrace .mech3Fix (P.toMatchingInstance b) t).active hne).1 ≤
      (augmGreedyTrace .mech3Fix (P.toMatchingInstance b) t).remCap)
    (hrep : agentBetter P b (minPair (P.toMatchingInstance b)
      (augmGreedyTrace .mech3Fix (P.toMatchingInstance b) t).active hne).1 ip)
    (hskipped : ∃ r ∈ (augmGreedyTrace .mech3Fix (P.toMatchingInstance b) (t + 1)).examined,
      pairLt (P.toMatchingInstance b) (ip, ⟨j.val + 1, hj_next⟩) r) :
    (augmGreedyTrace .mech3Fix (P.toMatchingInstance b) (t + 2)).occ ⟨j.val + 1, hj_next⟩ =
      some ip := by
  set inst := P.toMatchingInstance b
  set st := augmGreedyTrace .mech3Fix inst t
  set st1 := augmGreedyTrace .mech3Fix inst (t + 1)
  set p := minPair inst st.active hne
  set j₁ : Fin k := ⟨j.val + 1, hj_next⟩
  have hj_lt : j < j₁ := by exact Fin.mk_lt_mk.2 (Nat.lt_succ_self j.val)
  have hact_t := (augmGreedyTrace_active_and_matching .mech3Fix inst t).2.1
  have hm_t := (augmGreedyTrace_active_and_matching .mech3Fix inst t).1
  have hp_unass : ∀ j', st.occ j' ≠ some p.1 := (hact_t p).1 (minPair_mem inst st.active hne) |>.2
  have hip_ne : ip ≠ p.1 := fun h ↦ hp_unass j (hocc.trans (congrArg some h))
  -- Unfold `st1 = augmGreedyStep .mech3Fix inst st`:
  have hst1_eq : st1 =
      { occ := Function.update st.occ j (some p.1)
        examined := insert p st.examined
        active := ((st.active.erase p).filter (fun q ↦ q.1 ≠ p.1)) ∪
          Finset.univ.filter (fun q : Fin n × Fin k ↦ q.1 = ip ∧ q ∉ insert p st.examined)
        remCap := st.remCap + P.size ip - P.size p.1
        stopPair := none
        lastPopped := some p
        halted := false } := by
    change augmGreedyStep .mech3Fix inst st = _
    have hocc' : st.occ p.2 = some ip := hpos ▸ hocc
    have hfit' : AugmGreedyMode.mech3Fix.fitsOccupied st.remCap (inst.size p.1) (inst.size ip) :=
      hfit
    have hrep' : AugmGreedyMode.mech3Fix.replaces inst p.1 ip p.2 :=
      (mech3Fix_replaces_iff_agentBetter P b (hP.ctr_pos p.2)).2 hrep
    rw [augmGreedyStep_some_replace .mech3Fix inst hnot_halted hne rfl hocc' hfit' hrep', hpos]
    rfl
  -- Show `(ip, j₁) ∈ st1.active`:
  have hip_j1_not_ex : (ip, j₁) ∉ st1.examined := by
    rw [hst1_eq]; dsimp only
    intro hmem
    rcases Finset.mem_insert.1 hmem with heq | hmem'
    · exact hip_ne (congrArg Prod.fst heq)
    · exact (mech3Fix_examined_pos_prefix hP hb t).2 ip j j₁ hocc hj_lt hmem'
  have hip_j1_act : (ip, j₁) ∈ st1.active := by
    rw [hst1_eq]; dsimp only
    refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, ?_⟩)
    rwa [hst1_eq] at hip_j1_not_ex
  have hne1 : st1.active.Nonempty := ⟨(ip, j₁), hip_j1_act⟩
  -- Show `st1` has `∀ r ∈ st1.examined, ∀ q ∈ st1.active, q.1 ≠ ip → pairLt inst r q`:
  have hq0 : IsQuiescent inst (augmGreedyTrace .mech3Fix inst 0) := by
    intro a ha; simp [augmGreedyTrace_zero] at ha
  have hinv1 := mech3Fix_cascade_from_quiescent hP hb hq0 (t + 1)
  rw [Nat.zero_add] at hinv1
  have hother1 : ∀ r ∈ st1.examined, ∀ q ∈ st1.active, q.1 ≠ ip → pairLt inst r q := by
    rcases hinv1 with ⟨hq1, _⟩ | ⟨d, _, _, _, _, hd_un, hoth, _, _, _, _, _, _, _⟩
    · intro r hr q hq _; exact hq1 r hr q hq
    · -- Notice `d` MUST be `ip` because `r ∈ st1.examined` has `pairLt (ip, j₁) r`!
      obtain ⟨r₀, hr₀_ex, hr₀_lt⟩ := hskipped
      have hd_eq_ip : d = ip := by
        by_contra hne_d
        exact pairLt_asymm inst hr₀_lt (hoth r₀ hr₀_ex (ip, j₁) hip_j1_act (Ne.symm hne_d))
      subst hd_eq_ip
      exact hoth
  -- Therefore `(ip, j₁)` is `minPair inst st1.active hne1`!
  have hmin1 : minPair inst st1.active hne1 = (ip, j₁) := by
    refine minPair_eq_of_mem_of_le inst st1.active hne1 hip_j1_act fun q hq ↦ ?_
    by_cases hq1 : q.1 = ip
    · have hq_not_ex : q ∉ st1.examined :=
        ((augmGreedyTrace_active_and_matching .mech3Fix inst (t + 1)).2.1 q).1 hq |>.1
      have hip_j_ex : (ip, j) ∈ st1.examined := by
        rw [hst1_eq]; dsimp only
        exact Finset.mem_insert_of_mem
          ((augmGreedyTrace_active_and_matching .mech3Fix inst t).2.2 j ip hocc)
      have hj_lt_q2 : j < q.2 := by
        rcases lt_trichotomy j q.2 with hlt | heq | hgt
        · exact hlt
        · exfalso
          have hq_eq : q = (ip, j) := Prod.ext hq1 heq.symm
          exact hq_not_ex (hq_eq ▸ hip_j_ex)
        · exact absurd ((mech3Fix_examined_pos_prefix hP hb (t + 1)).1 ip q.2 j hgt
            hip_j_ex) (hq1 ▸ hq_not_ex)
      have hj1_le : j₁ ≤ q.2 := by
        change j.val + 1 ≤ q.2.val
        exact Nat.succ_le_of_lt hj_lt_q2
      rcases eq_or_lt_of_le hj1_le with heq | hlt
      · exact Or.inl (Prod.ext hq1 heq.symm)
      · exact Or.inr (hq1 ▸ pairLt_pos_mono hP hb ip hlt)
    · obtain ⟨r₀, hr₀_ex, hr₀_lt⟩ := hskipped
      exact Or.inr (pairLt_trans inst hr₀_lt (hother1 r₀ hr₀_ex q hq hq1))
  -- Now execute step `t + 1 → t + 2`: `ip` fits and beats any occupant of `j₁`!
  change (augmGreedyStep .mech3Fix inst st1).occ j₁ = some ip
  have hh1 : st1.halted = false := by rw [hst1_eq]
  have hfit1 : inst.size ip ≤ st1.remCap := by
    rw [hst1_eq]; dsimp only; change P.size ip ≤ st.remCap + P.size ip - P.size p.1; linarith
  cases hj1 : st1.occ j₁ with
  | none =>
    rw [augmGreedyStep_none_fit .mech3Fix inst hh1 hne1 hmin1 hj1 hfit1]
    exact Function.update_self j₁ (some ip) st1.occ
  | some u =>
    have hst_j1 : st.occ j₁ = some u := by
      rw [hst1_eq] at hj1; dsimp only at hj1
      rwa [Function.update_of_ne (ne_of_gt hj_lt)] at hj1
    obtain ⟨i₁, hi₁, hbet⟩ := mech3Fix_occ_prefix_and_better hP hb t hj_lt hst_j1
    have hip_eq : i₁ = ip := Option.some.inj (hi₁.symm.trans hocc)
    have hrep1 : AugmGreedyMode.mech3Fix.replaces inst ip u j₁ :=
      (mech3Fix_replaces_iff_agentBetter P b (hP.ctr_pos j₁)).2 (hip_eq ▸ hbet)
    have hfit1' : AugmGreedyMode.mech3Fix.fitsOccupied st1.remCap (inst.size ip) (inst.size u) :=
      hfit1
    rw [augmGreedyStep_some_replace .mech3Fix inst hh1 hne1 hmin1 hj1 hfit1' hrep1]
    exact Function.update_self j₁ (some ip) st1.occ

/-! ### Canonical Matching and Lemma 3 (`lem:structure`) -/

private noncomputable def canonMatchAux {n k : ℕ} (P : PositionAuction n k) (b : Fin n → ℝ)
    (S : Finset (Fin n × Fin k)) : ℕ → Option (Fin n) :=
  WellFounded.fix Nat.lt_wfRel.wf fun m rec ↦ by
    classical
    exact if hm : m < k then
      let avail : Finset (Fin n) :=
        Finset.univ.filter fun i ↦
          (i, ⟨m, hm⟩) ∈ S ∧ ∀ (m' : ℕ) (hlt : m' < m), rec m' hlt ≠ some i
      if hav : avail.Nonempty then
        some (Classical.choose (exists_min_of_strictLinear (agentBetter P b)
          (fun a c ↦ agentBetter_trans P b a c) (agentBetter_trichotomy P b) avail hav))
      else
        none
    else
      none

/-- Canonical position-by-position greedy matching (`main.tex:508`) on a pair set `S`:
each position `j` receives the `agentBetter`-best agent `i` with `(i, j) ∈ S` that was not
assigned to any earlier position `j' < j`, or `none` if no such agent exists. -/
noncomputable def canonMatch {n k : ℕ} (P : PositionAuction n k) (b : Fin n → ℝ)
    (S : Finset (Fin n × Fin k)) : Allocation n k :=
  fun j ↦ canonMatchAux P b S j.val

/-- Specification of `canonMatch`: at every position `j`, either `canonMatch` picks the unique
`agentBetter`-best available agent in `S`, or no available agent in `S` exists. -/
theorem canonMatch_spec {n k : ℕ} (P : PositionAuction n k) (b : Fin n → ℝ)
    (S : Finset (Fin n × Fin k)) (j : Fin k) :
    (∀ i, canonMatch P b S j = some i →
      (i, j) ∈ S ∧ (∀ j' < j, canonMatch P b S j' ≠ some i) ∧
      ∀ u, (u, j) ∈ S → (∀ j' < j, canonMatch P b S j' ≠ some u) →
        u = i ∨ agentBetter P b i u) ∧
    (canonMatch P b S j = none → ∀ u, (u, j) ∈ S → ∃ j' < j, canonMatch P b S j' = some u) := by
  classical
  have hunf : canonMatch P b S j =
      let avail : Finset (Fin n) :=
        Finset.univ.filter fun i ↦
          (i, j) ∈ S ∧ ∀ (m' : ℕ) (hlt : m' < j.val), canonMatchAux P b S m' ≠ some i
      if hav : avail.Nonempty then
        some (Classical.choose (exists_min_of_strictLinear (agentBetter P b)
          (fun a c ↦ agentBetter_trans P b a c) (agentBetter_trichotomy P b) avail hav))
      else
        none := by
    unfold canonMatch canonMatchAux
    rw [WellFounded.fix_eq]
    simp only [j.isLt, ↓reduceDIte]
  set avail : Finset (Fin n) :=
    Finset.univ.filter fun i ↦
      (i, j) ∈ S ∧ ∀ (m' : ℕ) (hlt : m' < j.val), canonMatchAux P b S m' ≠ some i
  have hav_iff : ∀ u, u ∈ avail ↔ (u, j) ∈ S ∧ ∀ j' < j, canonMatch P b S j' ≠ some u := by
    intro u
    simp only [avail, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun j' hj' ↦ h2 j'.val hj'⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun m' hm' ↦ h2 ⟨m', lt_trans hm' j.isLt⟩ hm'⟩
  constructor
  · intro i hi
    rw [hunf] at hi
    by_cases hav : avail.Nonempty
    · simp only [hav, ↓reduceDIte] at hi
      have hi_eq := Option.some.inj hi
      have hspec := Classical.choose_spec (exists_min_of_strictLinear (agentBetter P b)
        (fun a c ↦ agentBetter_trans P b a c) (agentBetter_trichotomy P b) avail hav)
      rw [hi_eq] at hspec
      obtain ⟨h1, h2⟩ := (hav_iff i).1 hspec.1
      refine ⟨h1, h2, fun u hu hun ↦ ?_⟩
      exact hspec.2 u ((hav_iff u).2 ⟨hu, hun⟩)
    · simp only [hav, ↓reduceDIte] at hi; cases hi
  · intro hnone u hu
    rw [hunf] at hnone
    by_cases hav : avail.Nonempty
    · simp only [hav, ↓reduceDIte] at hnone; cases hnone
    · by_contra hno
      push Not at hno
      exact hav ⟨u, (hav_iff u).2 ⟨hu, hno⟩⟩

/-- `canonMatch P b S` is always a valid matching. -/
theorem canonMatch_isMatching {n k : ℕ} (P : PositionAuction n k) (b : Fin n → ℝ)
    (S : Finset (Fin n × Fin k)) : IsMatching (canonMatch P b S) := by
  intro j₁ j₂ i h₁ h₂
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · exact absurd h₁ (((canonMatch_spec P b S j₂).1 i h₂).2.1 j₁ hlt)
  · rfl
  · exact absurd h₂ (((canonMatch_spec P b S j₁).1 i h₁).2.1 j₂ hgt)

/-- Uniqueness characterization of `canonMatch`: any allocation satisfying the greedy argmax
specification at every position equals `canonMatch P b S`. -/
theorem eq_canonMatch_of_spec {n k : ℕ} (P : PositionAuction n k) (b : Fin n → ℝ)
    (S : Finset (Fin n × Fin k)) (M : Allocation n k)
    (hspec : ∀ j : Fin k,
      (∀ i, M j = some i →
        (i, j) ∈ S ∧ (∀ j' < j, M j' ≠ some i) ∧
        ∀ u, (u, j) ∈ S → (∀ j' < j, M j' ≠ some u) → u = i ∨ agentBetter P b i u) ∧
      (M j = none → ∀ u, (u, j) ∈ S → ∃ j' < j, M j' = some u)) :
    M = canonMatch P b S := by
  funext j
  have hstrong : ∀ m : ℕ, ∀ hm : m < k, M ⟨m, hm⟩ = canonMatch P b S ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      set pos : Fin k := ⟨m, hm⟩
      have hprev : ∀ j' < pos, M j' = canonMatch P b S j' := fun j' hj' ↦ ih j'.val hj' j'.isLt
      cases hM : M pos with
      | none =>
        cases hC : canonMatch P b S pos with
        | none => rfl
        | some i =>
          obtain ⟨hiS, hi_un, _⟩ := (canonMatch_spec P b S pos).1 i hC
          obtain ⟨j', hj', hMj'⟩ := (hspec pos).2 hM i hiS
          exact absurd (hprev j' hj' ▸ hMj') (hi_un j' hj')
      | some i =>
        cases hC : canonMatch P b S pos with
        | none =>
          obtain ⟨hiS, hi_un, _⟩ := (hspec pos).1 i hM
          obtain ⟨j', hj', hCj'⟩ := (canonMatch_spec P b S pos).2 hC i hiS
          exact absurd (hprev j' hj' ▸ hCj') (hi_un j' hj')
        | some c =>
          obtain ⟨hiS, hi_un, hi_max⟩ := (hspec pos).1 i hM
          obtain ⟨hcS, hc_un, hc_max⟩ := (canonMatch_spec P b S pos).1 c hC
          have hc_unM : ∀ j' < pos, M j' ≠ some c := fun j' hj' ↦ hprev j' hj' ▸ hc_un j' hj'
          have hi_unC : ∀ j' < pos, canonMatch P b S j' ≠ some i :=
            fun j' hj' ↦ hprev j' hj' ▸ hi_un j' hj'
          rcases hi_max c hcS hc_unM with rfl | h1
          · rfl
          · rcases hc_max i hiS hi_unC with rfl | h2
            · rfl
            · exact absurd h2 (agentBetter_asymm P b h1)
  exact hstrong j.val j.isLt

/-- At any quiescent step `t` of Mechanism 3, if `S` contains `examined` and is disjoint from
`active`, then `(st t).occ = canonMatch P b S`. -/
theorem mech3Fix_occ_eq_canonMatch_of_quiescent {n k : ℕ} {P : PositionAuction n k}
    (hP : StrictPositionAuction P) {b : Fin n → ℝ} (hb : ∀ i, 0 ≤ b i)
    (t : ℕ) (S : Finset (Fin n × Fin k))
    (hsub : (augmGreedyTrace .mech3Fix (P.toMatchingInstance b) t).examined ⊆ S)
    (hdisj : Disjoint S (augmGreedyTrace .mech3Fix (P.toMatchingInstance b) t).active) :
    (augmGreedyTrace .mech3Fix (P.toMatchingInstance b) t).occ = canonMatch P b S := by
  set inst := P.toMatchingInstance b
  set st := augmGreedyTrace .mech3Fix inst t
  have hm := (augmGreedyTrace_active_and_matching .mech3Fix inst t).1
  have hact := (augmGreedyTrace_active_and_matching .mech3Fix inst t).2.1
  have hocc_ex := (augmGreedyTrace_active_and_matching .mech3Fix inst t).2.2
  refine eq_canonMatch_of_spec P b S st.occ fun j ↦ ⟨fun i hi ↦ ?_, fun hnone u huS ↦ ?_⟩
  · refine ⟨hsub (hocc_ex j i hi), fun j' hj' h' ↦ ne_of_lt hj' (hm j' j i h' hi),
      fun u huS hun ↦ ?_⟩
    have hu_not_act : (u, j) ∉ st.active := Finset.disjoint_left.1 hdisj huS
    by_cases hu_ex : (u, j) ∈ st.examined
    · obtain ⟨a, ha, hba⟩ := mech3Fix_examined_dominated hP b t (u, j) hu_ex
      have haeq : a = i := Option.some.inj (ha.symm.trans hi)
      subst haeq
      rcases hba with rfl | hbet
      · exact Or.inl rfl
      · exact Or.inr hbet
    · have hex_j : ∃ j', st.occ j' = some u := by
        by_contra hall
        push Not at hall
        exact hu_not_act ((hact (u, j)).2 ⟨hu_ex, hall⟩)
      obtain ⟨j', hj'⟩ := hex_j
      rcases lt_trichotomy j' j with hlt | rfl | hgt
      · exact absurd hj' (hun j' hlt)
      · exact Or.inl (Option.some.inj (hj'.symm.trans hi))
      · have hex' : (u, j) ∈ st.examined :=
          (mech3Fix_examined_pos_prefix hP hb t).1 u j j' hgt (hocc_ex j' u hj')
        exact absurd hex' hu_ex
  · have hu_not_act : (u, j) ∉ st.active := Finset.disjoint_left.1 hdisj huS
    have hu_not_ex : (u, j) ∉ st.examined := by
      intro hex
      obtain ⟨a, ha, _⟩ := mech3Fix_examined_dominated hP b t (u, j) hex
      rw [hnone] at ha; cases ha
    have hex_j : ∃ j', st.occ j' = some u := by
      by_contra hall
      push Not at hall
      exact hu_not_act ((hact (u, j)).2 ⟨hu_not_ex, hall⟩)
    obtain ⟨j', hj'⟩ := hex_j
    rcases lt_trichotomy j' j with hlt | rfl | hgt
    · exact ⟨j', hlt, hj'⟩
    · rw [hnone] at hj'; cases hj'
    · obtain ⟨a, ha, _⟩ := mech3Fix_occ_prefix_and_better hP hb t hgt hj'
      rw [hnone] at ha; cases ha

/-- The finset of all agent-position pairs strictly preceding `stop` in `pairLt inst`. -/
noncomputable def pairLtFinset {n k : ℕ} (inst : MatchingInstance n k)
    (stop : Fin n × Fin k) : Finset (Fin n × Fin k) := by
  classical
  exact Finset.univ.filter fun p ↦ pairLt inst p stop

/-- Membership characterization for `pairLtFinset`. -/
@[simp] theorem mem_pairLtFinset {n k : ℕ} (inst : MatchingInstance n k)
    (stop p : Fin n × Fin k) :
    p ∈ pairLtFinset inst stop ↔ pairLt inst p stop := by
  classical
  simp [pairLtFinset]

/-- **Lemma 3 (`lem:structure`, `main.tex:506-509`)**: at termination of Mechanism 3 on a strict
position auction, the final state is quiescent and its allocation equals `canonMatch P b S` where:
- on capacity-overflow termination (`stopPair = some stop`), `S = pairLtFinset inst stop`;
- on empty-queue termination (`stopPair = none`), `S = Finset.univ`. -/
theorem lemma_structure {n k : ℕ} {P : PositionAuction n k}
    (hP : StrictPositionAuction P) {b : Fin n → ℝ} (hb : ∀ i, 0 ≤ b i) :
    let inst := P.toMatchingInstance b
    let st := augmGreedyFinal .mech3Fix inst
    IsQuiescent inst st ∧
    (∀ stop : Fin n × Fin k, st.stopPair = some stop →
      st.occ = canonMatch P b (pairLtFinset inst stop)) ∧
    (st.stopPair = none → st.occ = canonMatch P b Finset.univ) := by
  classical
  set inst := P.toMatchingInstance b
  set st := augmGreedyFinal .mech3Fix inst
  have hhalted : st.halted = true := augmGreedyFinal_halted .mech3Fix inst
  have hq : IsQuiescent inst st := mech3Fix_quiescent_of_halted hP hb hhalted
  have hspec : (st.stopPair = none ∧ st.active = ∅) ∨
      (∃ p : Fin n × Fin k, st.stopPair = some p ∧ p ∈ st.active ∧
        (∀ q ∈ st.active, q = p ∨ pairLt inst p q) ∧ st.remCap < inst.size p.1) :=
    augmGreedyTrace_halted_spec (Or.inr rfl) inst hP.size_pos (n * k + 1) hhalted
  refine ⟨hq, ?_, ?_⟩
  · intro stop hstop
    rcases hspec with ⟨hnone, _⟩ | ⟨p, hp_eq, hp_act, hp_min, _⟩
    · rw [hnone] at hstop; cases hstop
    · have hp : p = stop := Option.some.inj (hp_eq.symm.trans hstop)
      subst hp
      refine mech3Fix_occ_eq_canonMatch_of_quiescent hP hb (n * k + 1) _ ?_ ?_
      · intro r hr
        exact (mem_pairLtFinset inst p r).2 (hq r hr p hp_act)
      · refine Finset.disjoint_left.2 fun r hr hr_act ↦ ?_
        have hlt := (mem_pairLtFinset inst p r).1 hr
        rcases hp_min r hr_act with rfl | hgt
        · exact pairLt_irrefl inst r hlt
        · exact pairLt_asymm inst hlt hgt
  · intro hnone
    rcases hspec with ⟨_, hemp⟩ | ⟨p, hp_eq, _, _, _⟩
    · refine mech3Fix_occ_eq_canonMatch_of_quiescent hP hb (n * k + 1) Finset.univ
        (Finset.subset_univ _) ?_
      change Disjoint Finset.univ st.active
      rw [hemp]; exact Finset.disjoint_empty_right _
    · rw [hp_eq] at hnone; cases hnone

/-- Direct argmax characterization of **Lemma 3 (`lem:structure`, `main.tex:508`)**: for every
position `j` occupied by agent `i` in `augmGreedyFix (P.toMatchingInstance b)`, `i` is the
`agentBetter`-best eligible agent in the final frontier set `S` not assigned to any earlier
position `j' < j`. -/
theorem lemma_structure_argmax {n k : ℕ} {P : PositionAuction n k}
    (hP : StrictPositionAuction P) {b : Fin n → ℝ} (hb : ∀ i, 0 ≤ b i) :
    let inst := P.toMatchingInstance b
    let st := augmGreedyFinal .mech3Fix inst
    let S : Finset (Fin n × Fin k) :=
      match st.stopPair with
      | some stop => pairLtFinset inst stop
      | none => Finset.univ
    ∀ j i, augmGreedyFix inst j = some i →
      (i, j) ∈ S ∧ (∀ j' < j, augmGreedyFix inst j' ≠ some i) ∧
      ∀ u, (u, j) ∈ S → (∀ j' < j, augmGreedyFix inst j' ≠ some u) →
        u = i ∨ agentBetter P b i u := by
  classical
  obtain ⟨_, hstop, hnone⟩ := lemma_structure hP hb
  dsimp only
  set inst := P.toMatchingInstance b
  set st := augmGreedyFinal .mech3Fix inst
  have hocc_eq : augmGreedyFix inst = canonMatch P b
      (match st.stopPair with
        | some stop => pairLtFinset inst stop
        | none => Finset.univ) := by
    cases hs : st.stopPair with
    | some stop => exact hstop stop hs
    | none => exact hnone hs
  intro j i hi
  rw [hocc_eq] at hi ⊢
  exact (canonMatch_spec P b _ j).1 i hi

/-! ### Pigeonhole Comparison and Observation 1 (`obs:pigeon`) -/

/-- Pigeonhole comparison between two canonical matchings under `b` and
`b' = Function.update b iStar v'` (`main.tex:534-536`). -/
theorem canonMatch_pigeonhole {n k : ℕ} (P : PositionAuction n k) (b : Fin n → ℝ)
    (iStar : Fin n) (v' : ℝ) (S S' : Finset (Fin n × Fin k))
    (hsub : ∀ u : Fin n, u ≠ iStar → ∀ r : Fin k, (u, r) ∈ S' → (u, r) ∈ S)
    (hpref : ∀ u : Fin n, ∀ r₁ r₂ : Fin k, r₁ < r₂ → (u, r₂) ∈ S' → (u, r₁) ∈ S')
    (y : Fin k)
    (hiStar : ∀ r : Fin k, r < y → canonMatch P (Function.update b iStar v') S' r ≠ some iStar)
    {y' : Fin k} (hy' : y' < y) {x : Fin n} (hx : x ≠ iStar)
    (hxS' : (x, y') ∈ S')
    (hx_b : canonMatch P b S y' = some x)
    (hx_unass : ∀ r : Fin k, r ≤ y' →
      canonMatch P (Function.update b iStar v') S' r ≠ some x) :
    False := by
  set b' := Function.update b iStar v'
  have hind : ∀ m : ℕ, ∀ (hm : m < k), (⟨m, hm⟩ : Fin k) < y →
      ∀ x : Fin n, x ≠ iStar → (x, ⟨m, hm⟩) ∈ S' →
      canonMatch P b S ⟨m, hm⟩ = some x →
      (∀ r : Fin k, r ≤ ⟨m, hm⟩ → canonMatch P b' S' r ≠ some x) → False := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm hmy u hu huS' hub hu_un
      set pos : Fin k := ⟨m, hm⟩
      cases hM' : canonMatch P b' S' pos with
      | none =>
        obtain ⟨r, hr, hMr⟩ := (canonMatch_spec P b' S' pos).2 hM' u huS'
        exact hu_un r hr.le hMr
      | some w =>
        obtain ⟨hwS', _, hw_max⟩ := (canonMatch_spec P b' S' pos).1 w hM'
        have hwu : w ≠ u := fun h ↦ hu_un pos le_rfl (h ▸ hM')
        have hbet_wu' : agentBetter P b' w u := by
          rcases hw_max u huS' (fun r hr ↦ hu_un r hr.le) with heq | hbet
          · exact absurd heq.symm hwu
          · exact hbet
        have hw_ne : w ≠ iStar := fun h ↦ hiStar pos hmy (h ▸ hM')
        have hbet_wu : agentBetter P b w u :=
          (agentBetter_update_ne P b iStar v' hw_ne hu).1 hbet_wu'
        have hwS : (w, pos) ∈ S := hsub w hw_ne pos hwS'
        have hw_prev : ∃ y'' < pos, canonMatch P b S y'' = some w := by
          by_contra hall
          push Not at hall
          have := ((canonMatch_spec P b S pos).1 u hub).2.2 w hwS hall
          rcases this with heq | hbet_uw
          · exact hwu heq
          · exact agentBetter_asymm P b hbet_wu hbet_uw
        obtain ⟨y'', hy''_lt, hMy''⟩ := hw_prev
        have hw_un' : ∀ r : Fin k, r ≤ y'' → canonMatch P b' S' r ≠ some w := by
          intro r hr hMr
          have hrpos : r = pos := canonMatch_isMatching P b' S' r pos w hMr hM'
          exact lt_irrefl pos (lt_of_le_of_lt (hrpos ▸ hr) hy''_lt)
        exact ih y''.val hy''_lt y''.isLt (lt_trans hy''_lt hmy) w hw_ne
          (hpref w y'' pos hy''_lt hwS') hMy'' hw_un'
  exact hind y'.val y'.isLt hy' x hx hxS' hx_b hx_unass

/-- **Observation 1 (`obs:pigeon`, `main.tex:534-536`)**: suppose agent `iStar` occupies `jStar`
under profile `b`, `b' = Function.update b iStar v'` (`b iStar < v'`), and at some quiescent step
`t_a` under `b'` a pair `(x, y)` with `x ≠ iStar` is popped while `iStar` occupies no position
`< y`. If `pairLt (P.toMatchingInstance b) (x, y) (iStar, jStar)`, then `(x, y)` is also examined
under profile `b`. -/
theorem observation_pigeon {n k : ℕ} {P : PositionAuction n k}
    (hP : StrictPositionAuction P) {b : Fin n → ℝ} (hb : ∀ i, 0 ≤ b i)
    {iStar : Fin n} {v' : ℝ} (hinc : b iStar < v')
    {jStar : Fin k} (hocc_b : augmGreedyFix (P.toMatchingInstance b) jStar = some iStar)
    {t_a : ℕ} (hq_a : IsQuiescent (P.toMatchingInstance (Function.update b iStar v'))
      (augmGreedyTrace .mech3Fix (P.toMatchingInstance (Function.update b iStar v')) t_a))
    (hne_a : (augmGreedyTrace .mech3Fix (P.toMatchingInstance (Function.update b iStar v'))
      t_a).active.Nonempty)
    {x : Fin n} {y : Fin k}
    (hmin_a : minPair (P.toMatchingInstance (Function.update b iStar v'))
      (augmGreedyTrace .mech3Fix (P.toMatchingInstance (Function.update b iStar v')) t_a).active
      hne_a = (x, y))
    (hx : x ≠ iStar)
    (hiStar_a : ∀ r : Fin k, r < y →
      (augmGreedyTrace .mech3Fix (P.toMatchingInstance (Function.update b iStar v')) t_a).occ r ≠
        some iStar)
    (hprec : pairLt (P.toMatchingInstance b) (x, y) (iStar, jStar)) :
    (x, y) ∈ (augmGreedyFinal .mech3Fix (P.toMatchingInstance b)).examined := by
  classical
  set inst := P.toMatchingInstance b
  set b' := Function.update b iStar v'
  set inst' := P.toMatchingInstance b'
  have hb' : ∀ i, 0 ≤ b' i := fun i ↦ by
    dsimp only [b']
    by_cases hi : i = iStar
    · subst hi; rw [Function.update_self]; linarith [hb i]
    · rw [Function.update_of_ne hi]; exact hb i
  set st_a := augmGreedyTrace .mech3Fix inst' t_a
  set st_b := augmGreedyFinal .mech3Fix inst
  -- Express `st_a.occ` and `st_b.occ` as canonical matchings!
  set S' : Finset (Fin n × Fin k) := pairLtFinset inst' (x, y)
  have hst_a_canon : st_a.occ = canonMatch P b' S' := by
    refine mech3Fix_occ_eq_canonMatch_of_quiescent hP hb' t_a S' ?_ ?_
    · intro r hr
      exact (mem_pairLtFinset inst' (x, y) r).2
        (hq_a r hr (x, y) (hmin_a ▸ minPair_mem inst' st_a.active hne_a))
    · refine Finset.disjoint_left.2 fun r hr hr_act ↦ ?_
      have hlt := (mem_pairLtFinset inst' (x, y) r).1 hr
      rcases minPair_le inst' st_a.active hne_a hr_act with rfl | hgt
      · rw [hmin_a] at hlt; exact pairLt_irrefl inst' _ hlt
      · rw [hmin_a] at hgt; exact pairLt_asymm inst' hlt hgt
  obtain ⟨hq_b, hstop_b, hnone_b⟩ := lemma_structure hP hb
  set S : Finset (Fin n × Fin k) :=
    match st_b.stopPair with
    | some stop => pairLtFinset inst stop
    | none => Finset.univ
  have hst_b_canon : st_b.occ = canonMatch P b S := by
    cases hs : st_b.stopPair with
    | some stop => simpa [S, hs] using hstop_b stop hs
    | none => simpa [S, hs] using hnone_b hs
  have hij_ex : (iStar, jStar) ∈ st_b.examined :=
    (augmGreedyTrace_active_and_matching .mech3Fix inst (n * k + 1)).2.2 jStar iStar hocc_b
  have hspec_b : (st_b.stopPair = none ∧ st_b.active = ∅) ∨
      (∃ q : Fin n × Fin k, st_b.stopPair = some q ∧ q ∈ st_b.active ∧
        (∀ r ∈ st_b.active, r = q ∨ pairLt inst q r) ∧ st_b.remCap < inst.size q.1) :=
    augmGreedyTrace_halted_spec (Or.inr rfl) inst hP.size_pos (n * k + 1)
      (augmGreedyFinal_halted .mech3Fix inst)
  have hxy_in_S : ∀ p : Fin n × Fin k, (p = (x, y) ∨ pairLt inst p (x, y)) → p ∈ S := by
    intro p hp
    have hp_lt_ij : pairLt inst p (iStar, jStar) := by
      rcases hp with rfl | hlt
      · exact hprec
      · exact pairLt_trans inst hlt hprec
    cases hs : st_b.stopPair with
    | none => simp [S, hs]
    | some stop =>
      simp only [S, hs, mem_pairLtFinset]
      rcases hspec_b with ⟨hno, _⟩ | ⟨q, hqeq, hqact, _, _⟩
      · rw [hno] at hs; cases hs
      · have hqstop : q = stop := Option.some.inj (hqeq.symm.trans hs)
        subst hqstop
        exact pairLt_trans inst hp_lt_ij (hq_b (iStar, jStar) hij_ex q hqact)
  -- Suppose for contradiction `(x, y) ∉ st_b.examined`:
  by_contra hnot_ex
  have hxy_not_act : (x, y) ∉ st_b.active := by
    intro hact
    cases hs : st_b.stopPair with
    | none =>
      rcases hspec_b with ⟨_, hemp⟩ | ⟨q, hqeq, _, _, _⟩
      · rw [hemp] at hact; exact Finset.notMem_empty _ hact
      · rw [hqeq] at hs; cases hs
    | some stop =>
      have hlt_stop : pairLt inst (x, y) stop := by
        have hmem := hxy_in_S (x, y) (Or.inl rfl)
        simpa [S, hs] using hmem
      rcases hspec_b with ⟨hno, _⟩ | ⟨q, hqeq, _, hqmin, _⟩
      · rw [hno] at hs; cases hs
      · have hqstop : q = stop := Option.some.inj (hqeq.symm.trans hs)
        subst hqstop
        rcases hqmin (x, y) hact with rfl | hgt
        · exact pairLt_irrefl inst _ hlt_stop
        · exact pairLt_asymm inst hlt_stop hgt
  -- Hence `x` is assigned to some `y' < y` in `st_b.occ`!
  have hx_ass : ∃ y' : Fin k, st_b.occ y' = some x := by
    by_contra hall; push Not at hall
    exact hxy_not_act
      (((augmGreedyTrace_active_and_matching .mech3Fix inst (n * k + 1)).2.1 (x, y)).2
        ⟨hnot_ex, hall⟩)
  obtain ⟨y', hy'⟩ := hx_ass
  have hy'_lt : y' < y := by
    have hex' : (x, y') ∈ st_b.examined :=
      (augmGreedyTrace_active_and_matching .mech3Fix inst (n * k + 1)).2.2 y' x hy'
    rcases lt_trichotomy y' y with hlt | rfl | hgt
    · exact hlt
    · exact absurd hex' hnot_ex
    · exact absurd ((mech3Fix_examined_pos_prefix hP hb (n * k + 1)).1 x y y' hgt hex') hnot_ex
  have hx_unass_a : ∀ r : Fin k, st_a.occ r ≠ some x :=
    ((augmGreedyTrace_active_and_matching .mech3Fix inst' t_a).2.1 (x, y)).1
      (hmin_a ▸ minPair_mem inst' st_a.active hne_a) |>.2
  exact canonMatch_pigeonhole P b iStar v' S S'
    (fun u hu r hur ↦ hxy_in_S (u, r) (Or.inr
      ((pairLt_update_ne P b iStar v' hu hx).1 ((mem_pairLtFinset inst' (x, y) (u, r)).1 hur))))
    (fun u r₁ r₂ hr hr₂ ↦ (mem_pairLtFinset inst' (x, y) (u, r₁)).2
      (pairLt_trans inst' (pairLt_pos_mono hP hb' u hr)
        ((mem_pairLtFinset inst' (x, y) (u, r₂)).1 hr₂)))
    y (fun r hr ↦ hst_a_canon ▸ hiStar_a r hr) hy'_lt hx
    ((mem_pairLtFinset inst' (x, y) (x, y')).2 (pairLt_pos_mono hP hb' x hy'_lt))
    (hst_b_canon ▸ hy') (fun r _ ↦ hst_a_canon ▸ hx_unass_a r)

end Papers.arxiv_2605_12040
