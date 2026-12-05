module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhong Nie, Wei Zi, "Nearly optimal
   quantum circuits for Boolean oracles", arXiv:2607.28402, https://arxiv.org/abs/2607.28402.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28402.Primitives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Barenco Dirty-Ancilla Toffoli & Pipelined Staircase (`arXiv:2607.28402`, §2.2)

This module builds two internal low-depth gadgets over `nctGateSet` used to prove `thm_toffoli`:

* `barencoDirtyToffoli`: Barenco's `k`-controlled Toffoli (`k ≥ 3`) with `k - 2` dirty ancillas
  in `4k - 8` Toffolis and `0` clean ancilla.
* `pipelinedStaircase`: conditionally-clean pipelined staircase with `L` clean ancillas and
  `2^(L + 1) - 2` controls in `≤ 6 * 2^L` size and `≤ 6 * L` depth.
-/

public section

namespace Papers.arxiv_2607_28402

open Cslib.Quantum Finset

/-! ### Barenco dirty-ancilla `k`-controlled Toffoli (`k ≥ 3`) -/

/-- Wire embedding for one recursive step of `halfBarenco`: fixes controls `0 .. k - 1` and
shifts dirty/target wires `k .. 2k - 2` up by `1`. -/
private def halfBarencoEmb (k : ℕ) (hk : 3 ≤ k) : Fin (2 * k - 1) ↪ Fin (2 * (k + 1) - 1) :=
  ⟨fun i => if i.val < k then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩, by
    intro a b hab
    dsimp only at hab
    split_ifs at hab <;>
      (have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega))⟩

private theorem halfBarencoEmb_lt {k : ℕ} (hk : 3 ≤ k) (i : Fin (2 * k - 1)) (hi : i.val < k) :
    halfBarencoEmb k hk i = ⟨i.val, by omega⟩ := by
  ext
  change (if i.val < k then (⟨i.val, by omega⟩ : Fin (2 * (k + 1) - 1)) else _).val = i.val
  simp only [hi, ↓reduceIte]

private theorem halfBarencoEmb_ge {k : ℕ} (hk : 3 ≤ k) (i : Fin (2 * k - 1)) (hi : ¬ i.val < k) :
    halfBarencoEmb k hk i = ⟨i.val + 1, by omega⟩ := by
  ext
  change (if i.val < k then _ else (⟨i.val + 1, by omega⟩ : Fin (2 * (k + 1) - 1))).val = i.val + 1
  simp only [hi, ↓reduceIte]

/-- Half of Barenco's Lemma 7.2 circuit on `k + (k - 2) + 1 = 2k - 1` qubits (`k ≥ 3`):
wires `0 .. k - 1` are controls `x`, wires `k .. 2k - 3` are dirty ancillas `d`, wire `2k - 2`
is target `t`. -/
noncomputable def halfBarenco : (k : ℕ) → (hk : 3 ≤ k) → Circuit (2 * k - 1)
  | 0, hk => absurd hk (by omega)
  | 1, hk => absurd hk (by omega)
  | 2, hk => absurd hk (by omega)
  | 3, _ =>
    [toffoliGate ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩ (by decide) (by decide) (by decide),
     toffoliGate ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ (by decide) (by decide) (by decide)]
  | k' + 4, _ =>
    let k := k' + 3
    let eSub := halfBarencoEmb k (by omega)
    let topGate := toffoliGate (N := 2 * (k + 1) - 1)
      ⟨k, by omega⟩ ⟨2 * k - 1, by omega⟩ ⟨2 * k, by omega⟩
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
    let botGate := toffoliGate (N := 2 * (k + 1) - 1)
      ⟨k - 1, by omega⟩ ⟨2 * k - 2, by omega⟩ ⟨2 * k - 1, by omega⟩
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
    [topGate] ++ Circuit.mapWires eSub (halfBarenco k (by omega)) ++ [botGate]

/-- `halfBarenco k hk` uses only gates from `nctGateSet`. -/
theorem isOver_halfBarenco (k : ℕ) (hk : 3 ≤ k) :
    Circuit.IsOver nctGateSet (halfBarenco k hk) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h3 : 3 ≤ k
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
      unfold halfBarenco
      exact isOver_append
        (isOver_append (isOver_toffoliGate _ _ _ _ _ _) (isOver_mapWires _ (ih (by omega))))
        (isOver_toffoliGate _ _ _ _ _ _)
    · have hk2 : k = 2 := by omega
      subst hk2
      unfold halfBarenco
      exact isOver_append (isOver_toffoliGate _ _ _ _ _ _) (isOver_toffoliGate _ _ _ _ _ _)

/-- Size and depth of `halfBarenco k hk`: `2k - 4` gates and depth `≤ 2k - 4`. -/
theorem halfBarenco_resources (k : ℕ) (hk : 3 ≤ k) :
    (halfBarenco k hk).length ≤ 2 * k - 4 ∧ circuitDepth (halfBarenco k hk) ≤ 2 * k - 4 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h3 : 3 ≤ k
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
      have hih := ih (by omega)
      unfold halfBarenco
      constructor
      · simp only [List.length_append, List.length_singleton, Circuit.mapWires, List.length_map]
        omega
      · refine (circuitDepth_append_le _ _).trans ?_
        have hd2 := circuitDepth_append_le (N := 2 * (k' + 4) - 1)
        refine (Nat.add_le_add_right (hd2 _ _) _).trans ?_
        rw [circuitDepth_mapWires, circuitDepth_singleton _ (by simp),
          circuitDepth_singleton _ (by simp)]
        omega
    · have hk2 : k = 2 := by omega
      subst hk2
      refine ⟨by simp [halfBarenco], ?_⟩
      change circuitDepth ([toffoliGate (N := 5) ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩
          (by decide) (by decide) (by decide)] ++
        [toffoliGate (N := 5) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩
          (by decide) (by decide) (by decide)]) ≤ 2
      have h1 := circuitDepth_append_le
        [toffoliGate (N := 5) ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩
          (by decide) (by decide) (by decide)]
        [toffoliGate (N := 5) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩
          (by decide) (by decide) (by decide)]
      rw [circuitDepth_singleton _ (by simp),
        circuitDepth_singleton _ (by simp)] at h1
      exact h1

/-- Prefix conjunction of the first `r` bits of `w`. -/
def prefixAnd {N : ℕ} (w : Fin N → Bool) (r : ℕ) (hr : r ≤ N) : Bool :=
  finAll (fun i : Fin r => w ⟨i.val, by omega⟩)

/-- `prefixAnd w r hr = true` iff every bit in `0 .. r - 1` is `true`. -/
theorem prefixAnd_eq_true_iff {N : ℕ} (w : Fin N → Bool) (r : ℕ) (hr : r ≤ N) :
    prefixAnd w r hr = true ↔ ∀ i : Fin r, w ⟨i.val, by omega⟩ = true := by
  unfold prefixAnd
  exact finAll_eq_true_iff _

/-- Congruence for `prefixAnd` across different wire-count vectors agreeing on `0 .. r - 1`. -/
theorem prefixAnd_congr {N₁ N₂ : ℕ} {w₁ : Fin N₁ → Bool} {w₂ : Fin N₂ → Bool} {r : ℕ}
    (h1 : r ≤ N₁) (h2 : r ≤ N₂)
    (h : ∀ i : Fin r, w₁ ⟨i.val, by omega⟩ = w₂ ⟨i.val, by omega⟩) :
    prefixAnd w₁ r h1 = prefixAnd w₂ r h2 := by
  apply Bool.eq_iff_iff.mpr
  rw [prefixAnd_eq_true_iff, prefixAnd_eq_true_iff]
  exact forall_congr' fun i => by rw [h i]

/-- `prefixAnd` on `0` bits is `true`. -/
@[simp] theorem prefixAnd_zero {N : ℕ} (w : Fin N → Bool) (hr : 0 ≤ N) :
    prefixAnd w 0 hr = true :=
  (prefixAnd_eq_true_iff w 0 hr).mpr fun i => Fin.elim0 i

/-- `prefixAnd w (r + 1)` splits as `prefixAnd w r && w r`. -/
theorem prefixAnd_succ {N : ℕ} (w : Fin N → Bool) (r : ℕ) (hr : r + 1 ≤ N) :
    prefixAnd w (r + 1) hr = (prefixAnd w r (by omega) && w ⟨r, by omega⟩) := by
  apply Bool.eq_iff_iff.mpr
  simp only [prefixAnd, Bool.and_eq_true, finAll_eq_true_iff]
  constructor
  · intro h
    exact ⟨fun i => h ⟨i.val, by omega⟩, h ⟨r, by omega⟩⟩
  · rintro ⟨h1, h2⟩ i
    by_cases hi : i.val < r
    · exact h1 ⟨i.val, hi⟩
    · have heq : i.val = r := by omega
      simpa [heq] using h2

/-- Classical action of `halfBarenco k hk`:
leaves controls `0..k-1` fixed, toggles dirty ancilla `k + j` by `prefixAnd w (j + 2)`, and
toggles target `2k - 2` by `w (k - 1) && w (2k - 3)`. -/
theorem computesClassical_halfBarenco (k : ℕ) (hk : 3 ≤ k) :
    ComputesClassical (halfBarenco k hk)
      (fun w q =>
        if h1 : q.val < k then w q
        else if h2 : q.val < 2 * k - 2 then
          xor (w q) (prefixAnd w (q.val - k + 2) (by omega))
        else xor (w q) (w ⟨k - 1, by omega⟩ && w ⟨2 * k - 3, by omega⟩)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h3 : 3 ≤ k
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
      let k := k' + 3
      have hk3 : 3 ≤ k := by omega
      have hih := ih hk3
      let eSub : Fin (2 * k - 1) ↪ Fin (2 * (k + 1) - 1) := halfBarencoEmb k hk3
      have htop := computesClassical_toffoliGate (N := 2 * (k + 1) - 1)
        ⟨k, by omega⟩ ⟨2 * k - 1, by omega⟩ ⟨2 * k, by omega⟩
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      have hmid := computesClassical_mapWires eSub hih
      have hbot := computesClassical_toffoliGate (N := 2 * (k + 1) - 1)
        ⟨k - 1, by omega⟩ ⟨2 * k - 2, by omega⟩ ⟨2 * k - 1, by omega⟩
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      have hAll := computesClassical_append (computesClassical_append htop hmid) hbot
      rw [computesClassical_iff]
      intro w
      change Circuit.eval (halfBarenco (k + 1) hk) (ket w) = _
      have heq : halfBarenco (k + 1) hk =
          [toffoliGate ⟨k, by omega⟩ ⟨2 * k - 1, by omega⟩ ⟨2 * k, by omega⟩
            (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
            (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
            (by intro h; have := congrArg Fin.val h; dsimp at this; omega)] ++
          Circuit.mapWires eSub (halfBarenco k hk3) ++
          [toffoliGate ⟨k - 1, by omega⟩ ⟨2 * k - 2, by omega⟩ ⟨2 * k - 1, by omega⟩
            (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
            (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
            (by intro h; have := congrArg Fin.val h; dsimp at this; omega)] := rfl
      rw [heq, hAll.eval w]
      congr 1
      set w1 := Function.update w ⟨2 * k, by omega⟩
        (xor (w ⟨2 * k, by omega⟩) (w ⟨k, by omega⟩ && w ⟨2 * k - 1, by omega⟩))
      set w2 := glue eSub (fun q =>
        if h1 : q.val < k then (w1 ∘ eSub) q
        else if h2 : q.val < 2 * k - 2 then
          xor ((w1 ∘ eSub) q) (prefixAnd (w1 ∘ eSub) (q.val - k + 2) (by omega))
        else xor ((w1 ∘ eSub) q)
          ((w1 ∘ eSub) ⟨k - 1, by omega⟩ && (w1 ∘ eSub) ⟨2 * k - 3, by omega⟩)) w1
      have hw1_lt : ∀ i : Fin (2 * k - 1), (w1 ∘ eSub) i = w (eSub i) := fun i => by
        have hne : eSub i ≠ ⟨2 * k, by omega⟩ := by
          intro h
          by_cases hi : i.val < k
          · rw [halfBarencoEmb_lt hk3 i hi] at h
            have hv := congrArg Fin.val h; dsimp at hv; omega
          · rw [halfBarencoEmb_ge hk3 i hi] at h
            have hv := congrArg Fin.val h; dsimp at hv; have := i.isLt; omega
        exact Function.update_of_ne hne _ _
      have hnot_k : ∀ i : Fin (2 * k - 1), eSub i ≠ ⟨k, by omega⟩ := fun i h => by
        by_cases hi : i.val < k
        · rw [halfBarencoEmb_lt hk3 i hi] at h
          have hv := congrArg Fin.val h; dsimp at hv; omega
        · rw [halfBarencoEmb_ge hk3 i hi] at h
          have hv := congrArg Fin.val h; dsimp at hv; omega
      have hnot_2k : ∀ i : Fin (2 * k - 1), eSub i ≠ ⟨2 * k, by omega⟩ := fun i h => by
        by_cases hi : i.val < k
        · rw [halfBarencoEmb_lt hk3 i hi] at h
          have hv := congrArg Fin.val h; dsimp at hv; omega
        · rw [halfBarencoEmb_ge hk3 i hi] at h
          have hv := congrArg Fin.val h; dsimp at hv; have := i.isLt; omega
      have hpref_sub : ∀ (r : ℕ) (hr : r ≤ k),
          prefixAnd (w1 ∘ eSub) r (by omega) = prefixAnd w r (by omega) := fun r hr => by
        simp only [prefixAnd]; congr 1; funext i
        rw [hw1_lt, halfBarencoEmb_lt hk3 _ (by dsimp; omega)]
      have hw2_k1 : w2 ⟨k - 1, by omega⟩ = w ⟨k - 1, by omega⟩ := by
        have he : eSub ⟨k - 1, by omega⟩ = ⟨k - 1, by omega⟩ :=
          halfBarencoEmb_lt hk3 _ (by dsimp; omega)
        dsimp only [w2]
        rw [← he, glue_apply_emb]
        simp only [show k - 1 < k by omega, ↓reduceDIte, hw1_lt, he]
      have hw2_2k2 : w2 ⟨2 * k - 2, by omega⟩ =
          xor (w ⟨2 * k - 2, by omega⟩) (prefixAnd w (k - 1) (by omega)) := by
        have he : eSub ⟨2 * k - 3, by omega⟩ = ⟨2 * k - 2, by omega⟩ := by
          rw [halfBarencoEmb_ge hk3 _ (by dsimp; omega)]; exact Fin.ext (by dsimp; omega)
        dsimp only [w2]
        rw [← he, glue_apply_emb]
        simp only [show ¬ (2 * k - 3 < k) by omega, show 2 * k - 3 < 2 * k - 2 by omega,
          ↓reduceDIte, hw1_lt, he]
        have hr : 2 * k - 3 - k + 2 = k - 1 := by omega
        rw [hpref_sub _ (by omega)]
        congr 1; simp only [prefixAnd]; rw [← finAll_cast hr]; rfl
      have hw2_2k1 : w2 ⟨2 * k - 1, by omega⟩ =
          xor (w ⟨2 * k - 1, by omega⟩) (w ⟨k - 1, by omega⟩ && w ⟨2 * k - 2, by omega⟩) := by
        have he : eSub ⟨2 * k - 2, by omega⟩ = ⟨2 * k - 1, by omega⟩ := by
          rw [halfBarencoEmb_ge hk3 _ (by dsimp; omega)]; exact Fin.ext (by dsimp; omega)
        dsimp only [w2]
        rw [← he, glue_apply_emb]
        simp only [show ¬ (2 * k - 2 < k) by omega, show ¬ (2 * k - 2 < 2 * k - 2) by omega,
          ↓reduceDIte, hw1_lt, he]
        have he1 : eSub ⟨k - 1, by omega⟩ = ⟨k - 1, by omega⟩ :=
          halfBarencoEmb_lt hk3 _ (by dsimp; omega)
        have he2 : eSub ⟨2 * k - 3, by omega⟩ = ⟨2 * k - 2, by omega⟩ := by
          rw [halfBarencoEmb_ge hk3 _ (by dsimp; omega)]; exact Fin.ext (by dsimp; omega)
        rw [he1, he2]
      have hk_bd0 : k < 2 * (k + 1) - 1 := by omega
      have hk_bd1 : 2 * k - 1 < 2 * (k + 1) - 1 := by omega
      have hk_bd2 : 2 * k < 2 * (k + 1) - 1 := by omega
      funext q
      change Function.update w2 ⟨2 * k - 1, hk_bd1⟩
          (xor (w2 ⟨2 * k - 1, hk_bd1⟩) (w2 ⟨k - 1, by omega⟩ && w2 ⟨2 * k - 2, by omega⟩)) q =
        if h1 : q.val < k + 1 then w q
        else if h2 : q.val < 2 * (k + 1) - 2 then
          xor (w q) (prefixAnd w (q.val - (k + 1) + 2) (by omega))
        else xor (w q) (w ⟨k + 1 - 1, by omega⟩ && w ⟨2 * (k + 1) - 3, by omega⟩)
      by_cases hq1 : q.val < k + 1
      · have hne_bot : q ≠ ⟨2 * k - 1, hk_bd1⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [Function.update_of_ne hne_bot]
        simp only [hq1, ↓reduceDIte]
        by_cases hqk : q.val < k
        · have he : eSub ⟨q.val, by omega⟩ = q := by
            rw [halfBarencoEmb_lt hk3 _ (by dsimp; omega)]
          dsimp only [w2]
          rw [← he, glue_apply_emb]
          simp only [hqk, ↓reduceDIte, hw1_lt, he]
        · have hqe : q = ⟨k, hk_bd0⟩ := Fin.ext (by dsimp; omega)
          subst hqe
          dsimp only [w2]
          rw [glue_of_not eSub _ _ hnot_k]
          exact Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
            _ _
      · by_cases hq2 : q.val < 2 * (k + 1) - 2
        · simp only [hq1, hq2, ↓reduceDIte]
          by_cases hqlast : q = ⟨2 * k - 1, hk_bd1⟩
          · subst hqlast
            rw [Function.update_self, hw2_2k1, hw2_k1, hw2_2k2]
            have hps : prefixAnd w (2 * k - 1 - (k + 1) + 2) (by omega) =
                (prefixAnd w (k - 1) (by omega) && w ⟨k - 1, by omega⟩) := by
              have h1 := prefixAnd_succ w (k - 1) (by omega)
              have h2 : prefixAnd w (2 * k - 1 - (k + 1) + 2) (by omega) =
                  prefixAnd w (k - 1 + 1) (by omega) := by
                simp only [prefixAnd]
                have hk_eq : 2 * k - 1 - (k + 1) + 2 = k - 1 + 1 := by omega
                rw [← finAll_cast hk_eq]; rfl
              rw [h2, h1]
            change xor (xor (w ⟨2 * k - 1, _⟩) (w ⟨k - 1, _⟩ && w ⟨2 * k - 2, _⟩))
              (w ⟨k - 1, _⟩ && xor (w ⟨2 * k - 2, _⟩) (prefixAnd w (k - 1) _)) =
              xor (w ⟨2 * k - 1, _⟩) (prefixAnd w (2 * k - 1 - (k + 1) + 2) _)
            rw [hps]
            cases w ⟨2 * k - 1, by omega⟩ <;> cases w ⟨k - 1, by omega⟩ <;>
              cases w ⟨2 * k - 2, by omega⟩ <;> cases prefixAnd w (k - 1) (by omega) <;> rfl
          · rw [Function.update_of_ne hqlast]
            have hne_val : q.val ≠ 2 * k - 1 := fun h => hqlast (Fin.ext h)
            have he : eSub ⟨q.val - 1, by omega⟩ = q := by
              rw [halfBarencoEmb_ge hk3 _ (by dsimp; omega)]; exact Fin.ext (by dsimp; omega)
            dsimp only [w2]
            conv_lhs => rw [← he]
            rw [glue_apply_emb]
            simp only [show ¬ (q.val - 1 < k) by omega,
              show q.val - 1 < 2 * k - 2 by omega, ↓reduceDIte, hw1_lt, he]
            have hr_eq : q.val - 1 - k + 2 = q.val - (k + 1) + 2 := by omega
            rw [hpref_sub _ (by omega)]
            congr 1; simp only [prefixAnd]; rw [← finAll_cast hr_eq]; rfl
        · have hqt : q = ⟨2 * k, hk_bd2⟩ := Fin.ext (by have := q.isLt; dsimp; omega)
          subst hqt
          simp only [show ¬ (2 * k < k + 1) by omega,
            show ¬ (2 * k < 2 * (k + 1) - 2) by omega, ↓reduceDIte]
          rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
          dsimp only [w2]
          rw [glue_of_not eSub _ _ hnot_2k]
          simp only [w1, Function.update_self]
          have h1 : (⟨k + 1 - 1, by omega⟩ : Fin (2 * (k + 1) - 1)) = ⟨k, by omega⟩ :=
            Fin.ext (by change k + 1 - 1 = k; omega)
          have h2 : (⟨2 * (k + 1) - 3, by omega⟩ : Fin (2 * (k + 1) - 1)) =
              ⟨2 * k - 1, by omega⟩ :=
            Fin.ext (by change 2 * (k + 1) - 3 = 2 * k - 1; omega)
          rw [h1, h2]
    · have hk2 : k = 2 := by omega
      subst hk2
      have h1 := computesClassical_toffoliGate (N := 5) ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩
        (by decide) (by decide) (by decide)
      have h2 := computesClassical_toffoliGate (N := 5) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩
        (by decide) (by decide) (by decide)
      have h12 := computesClassical_append h1 h2
      rw [computesClassical_iff]
      intro w
      rw [show halfBarenco 3 hk =
          [toffoliGate ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩
            (by decide) (by decide) (by decide)] ++
          [toffoliGate ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩
            (by decide) (by decide) (by decide)]
          from rfl]
      rw [h12.eval w]
      congr 1; funext q
      have hpa2 : prefixAnd w 2 (by omega) = (w 0 && w 1) := by
        apply Bool.eq_iff_iff.mpr
        simp only [prefixAnd, finAll_eq_true_iff, Fin.forall_fin_two, Bool.and_eq_true]
        rfl
      fin_cases q <;> simp [Function.update, hpa2]

/-- Barenco's Lemma 7.2 circuit: `k`-controlled Toffoli with `k - 2` dirty ancillas (`k ≥ 3`),
implemented in `4k - 8` Toffolis, depth `≤ 4k - 8`, and `0` clean ancilla. -/
noncomputable def barencoDirtyToffoli (k : ℕ) (hk : 3 ≤ k) : Circuit (2 * k - 1) :=
  halfBarenco k hk ++ halfBarenco k hk

/-- `barencoDirtyToffoli k hk` uses only gates from `nctGateSet`. -/
theorem isOver_barencoDirtyToffoli (k : ℕ) (hk : 3 ≤ k) :
    Circuit.IsOver nctGateSet (barencoDirtyToffoli k hk) :=
  isOver_append (isOver_halfBarenco k hk) (isOver_halfBarenco k hk)

/-- Size and depth of `barencoDirtyToffoli k hk`: `≤ 4k - 8` gates and `≤ 4k - 8` depth. -/
theorem barencoDirtyToffoli_resources (k : ℕ) (hk : 3 ≤ k) :
    (barencoDirtyToffoli k hk).length ≤ 4 * k - 8 ∧
    circuitDepth (barencoDirtyToffoli k hk) ≤ 4 * k - 8 := by
  have h := halfBarenco_resources k hk
  refine ⟨by simp only [barencoDirtyToffoli, List.length_append]; omega, ?_⟩
  have hd := circuitDepth_append_le (halfBarenco k hk) (halfBarenco k hk)
  change circuitDepth (halfBarenco k hk ++ halfBarenco k hk) ≤ 4 * k - 8
  omega

/-- Classical action of `barencoDirtyToffoli k hk`:
leaves controls and all `k - 2` dirty ancillas untouched, and flips target `2k - 2` by
`prefixAnd w k`. -/
theorem computesClassical_barencoDirtyToffoli (k : ℕ) (hk : 3 ≤ k) :
    ComputesClassical (barencoDirtyToffoli k hk)
      (fun w => Function.update w ⟨2 * k - 2, by omega⟩
        (xor (w ⟨2 * k - 2, by omega⟩) (prefixAnd w k (by omega)))) := by
  have h := computesClassical_halfBarenco k hk
  have h2 := computesClassical_append h h
  rw [computesClassical_iff]
  intro w
  rw [barencoDirtyToffoli, h2.eval w]
  congr 1
  let w1 : Fin (2 * k - 1) → Bool := fun q =>
    if h1 : q.val < k then w q
    else if h2 : q.val < 2 * k - 2 then xor (w q) (prefixAnd w (q.val - k + 2) (by omega))
    else xor (w q) (w ⟨k - 1, by omega⟩ && w ⟨2 * k - 3, by omega⟩)
  have hpref1 : ∀ (r : ℕ) (hr : r ≤ k),
      prefixAnd w1 r (by omega) = prefixAnd w r (by omega) := fun r hr => by
    simp only [prefixAnd]; congr 1; funext i
    simp [w1, show i.val < k by omega]
  funext q
  change (if h1 : q.val < k then w1 q
      else if h2 : q.val < 2 * k - 2 then xor (w1 q) (prefixAnd w1 (q.val - k + 2) (by omega))
      else xor (w1 q) (w1 ⟨k - 1, by omega⟩ && w1 ⟨2 * k - 3, by omega⟩)) =
    Function.update w ⟨2 * k - 2, by omega⟩
      (xor (w ⟨2 * k - 2, by omega⟩) (prefixAnd w k (by omega))) q
  by_cases hq1 : q.val < k
  · have hne : q ≠ ⟨2 * k - 2, by omega⟩ := by
      intro he; have := congrArg Fin.val he; dsimp at this; omega
    simp only [hq1, ↓reduceDIte, Function.update_of_ne hne, w1]
  · by_cases hq2 : q.val < 2 * k - 2
    · have hne : q ≠ ⟨2 * k - 2, by omega⟩ := by
        intro he; have := congrArg Fin.val he; dsimp at this; omega
      simp only [hq1, hq2, ↓reduceDIte, Function.update_of_ne hne]
      have hw1q : w1 q = xor (w q) (prefixAnd w (q.val - k + 2) (by omega)) := by
        simp [w1, hq1, hq2]
      rw [hw1q, hpref1 _ (by omega)]
      cases w q <;> cases prefixAnd w (q.val - k + 2) (by omega) <;> rfl
    · have hqt : q = ⟨2 * k - 2, by omega⟩ := Fin.ext (by have := q.isLt; dsimp; omega)
      rw [hqt]
      simp only [show ¬ (2 * k - 2 < k) by omega, show ¬ (2 * k - 2 < 2 * k - 2) by omega,
        ↓reduceDIte, Function.update_self]
      have hw1t : w1 ⟨2 * k - 2, by omega⟩ =
          xor (w ⟨2 * k - 2, by omega⟩) (w ⟨k - 1, by omega⟩ && w ⟨2 * k - 3, by omega⟩) := by
        simp [w1, show ¬ (2 * k - 2 < k) by omega]
      have hw1k1 : w1 ⟨k - 1, by omega⟩ = w ⟨k - 1, by omega⟩ := by
        simp [w1, show k - 1 < k by omega]
      have hw1d : w1 ⟨2 * k - 3, by omega⟩ =
          xor (w ⟨2 * k - 3, by omega⟩) (prefixAnd w (k - 1) (by omega)) := by
        have h1 : ¬ (2 * k - 3 < k) := by omega
        have h2 : 2 * k - 3 < 2 * k - 2 := by omega
        simp only [w1, h1, h2, ↓reduceDIte]
        have hr : 2 * k - 3 - k + 2 = k - 1 := by omega
        congr 1; simp only [prefixAnd]; rw [← finAll_cast hr]; rfl
      rw [hw1t, hw1k1, hw1d]
      have hps : prefixAnd w k (by omega) =
          (prefixAnd w (k - 1) (by omega) && w ⟨k - 1, by omega⟩) := by
        have h1 := prefixAnd_succ w (k - 1) (by omega)
        have h2 : prefixAnd w k (by omega) = prefixAnd w (k - 1 + 1) (by omega) := by
          simp only [prefixAnd]; rw [← finAll_cast (show k = k - 1 + 1 by omega)]; rfl
        rw [h2, h1]
      rw [hps]
      cases w ⟨2 * k - 2, by omega⟩ <;> cases w ⟨k - 1, by omega⟩ <;>
        cases w ⟨2 * k - 3, by omega⟩ <;> cases prefixAnd w (k - 1) (by omega) <;> rfl

/-! ### Pipelined conditionally-clean staircase (`L` clean ancillas, `2^(L+1) - 2` controls) -/

/-- Total wires in the pipelined staircase of height `L`:
`L` clean ancillas `0 .. L - 1`, followed by layers `S_0` (2 wires), `S_1` (4 wires), ...,
`S_{L-1}` (`2^L` wires), total `L + (2^(L+1) - 2)`. -/
abbrev stairWidth (L : ℕ) : ℕ := L + (2 ^ (L + 1) - 2)

/-- Closed-form characterization of `stairWidth`. -/
theorem stairWidth_eq (L : ℕ) : stairWidth L = L + (2 ^ (L + 1) - 2) := rfl

/-- Any ancilla index `< L` is strictly below `stairWidth L`. -/
theorem lt_stairWidth_of_lt {L i : ℕ} (hi : i < L) : i < stairWidth L := by
  dsimp only [stairWidth]; omega

/-- Wire index of element `r < 2^(j+1)` in layer `S_j` (`j < L`) of the staircase. -/
def stairWire (L j r : ℕ) (hj : j < L) (hr : r < 2 ^ (j + 1)) : Fin (stairWidth L) :=
  ⟨L + (2 ^ (j + 1) - 2) + r, by
    have hpow : 2 ^ (j + 1) + 2 ^ (j + 1) ≤ 2 ^ (L + 1) := by
      have : j + 2 ≤ L + 1 := by omega
      calc 2 ^ (j + 1) + 2 ^ (j + 1) = 2 ^ (j + 2) := by ring
        _ ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by omega) this
    have h2 : 2 ≤ 2 ^ (j + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    dsimp only [stairWidth]; omega⟩

/-- Numeric index of `stairWire L j r hj hr`. -/
theorem stairWire_val (L j r : ℕ) (hj : j < L) (hr : r < 2 ^ (j + 1)) :
    (stairWire L j r hj hr).val = L + (2 ^ (j + 1) - 2) + r := by
  unfold stairWire; rfl

/-- One 3-gate reduction gadget on wires `(p, u, v)`:
`Toffoli(u, v, p)`, `CNOT(p, u)`, `CNOT(p, v)`. -/
noncomputable def stairGadget {N : ℕ} (p u v : Fin N) (hpu : p ≠ u) (hpv : p ≠ v) (huv : u ≠ v) :
    Circuit N :=
  [toffoliGate u v p huv hpu.symm hpv.symm, cnotGate p u hpu, cnotGate p v hpv]

/-- Classical action of `stairGadget p u v`:
if `p` starts `false`, sets `p ← u && v`, and whenever `p` becomes `true`, zeroes `u` and `v`. -/
theorem computesClassical_stairGadget {N : ℕ} (p u v : Fin N) (hpu : p ≠ u) (hpv : p ≠ v)
    (huv : u ≠ v) :
    ComputesClassical (stairGadget p u v hpu hpv huv)
      (fun x =>
        let p' := xor (x p) (x u && x v)
        Function.update (Function.update (Function.update x p p') u (xor (x u) p'))
          v (xor (x v) p')) := by
  have h1 := computesClassical_toffoliGate u v p huv hpu.symm hpv.symm
  have h2 := computesClassical_cnotGate p u hpu
  have h3 := computesClassical_cnotGate p v hpv
  have h123 := computesClassical_append (computesClassical_append h1 h2) h3
  rw [computesClassical_iff]
  intro x
  change Circuit.eval ([toffoliGate u v p huv hpu.symm hpv.symm] ++
    [cnotGate p u hpu] ++ [cnotGate p v hpv]) (ket x) = _
  rw [h123.eval x]
  congr 1; funext q
  simp only [Function.comp_apply]
  by_cases hqv : q = v
  · subst hqv
    simp [Function.update_self, Function.update_of_ne hpv.symm, Function.update_of_ne huv.symm,
      Function.update_of_ne hpu.symm, Function.update_of_ne hpu]
  · by_cases hqu : q = u
    · subst hqu
      simp [Function.update_of_ne hqv, Function.update_self, Function.update_of_ne hpu.symm]
    · by_cases hqp : q = p
      · subst hqp
        simp [Function.update_of_ne hqv, Function.update_of_ne hqu, Function.update_self]
      · simp [Function.update_of_ne hqv, Function.update_of_ne hqu, Function.update_of_ne hqp]

/-- Layer `j` of staircase `s` (`s + j < L`), consisting of `2^j` disjoint `stairGadget` blocks. -/
noncomputable def stairLayer (L s j : ℕ) (h : s + j < L) : Circuit (stairWidth L) :=
  match j with
  | 0 =>
    let p : Fin (stairWidth L) := ⟨s, by dsimp [stairWidth]; omega⟩
    let u := stairWire L 0 0 (by omega) (by norm_num)
    let v := stairWire L 0 1 (by omega) (by norm_num)
    stairGadget p u v
      (by intro he; have := congrArg Fin.val he; simp [p, u, stairWire] at this; omega)
      (by intro he; have := congrArg Fin.val he; simp [p, v, stairWire] at this; omega)
      (by intro he; have := congrArg Fin.val he; simp [u, v, stairWire] at this)
  | j' + 1 =>
    (List.finRange (2 ^ (j' + 1))).flatMap fun r =>
      let p := stairWire L j' r.val (by omega) r.isLt
      let u := stairWire L (j' + 1) (2 * r.val) (by omega) (by
        have := r.isLt; have : 2 ^ (j' + 2) = 2 * 2 ^ (j' + 1) := by ring
        omega)
      let v := stairWire L (j' + 1) (2 * r.val + 1) (by omega) (by
        have := r.isLt; have : 2 ^ (j' + 2) = 2 * 2 ^ (j' + 1) := by ring
        omega)
      stairGadget p u v
        (by
          intro he; have hv := congrArg Fin.val he
          simp only [p, u, stairWire] at hv
          have := r.isLt
          have h2 : 2 ≤ 2 ^ (j' + 1) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (j' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have hpow : 2 ^ (j' + 2) = 2 * 2 ^ (j' + 1) := by ring
          omega)
        (by
          intro he; have hv := congrArg Fin.val he
          simp only [p, v, stairWire] at hv
          have := r.isLt
          have h2 : 2 ≤ 2 ^ (j' + 1) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (j' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have hpow : 2 ^ (j' + 2) = 2 * 2 ^ (j' + 1) := by ring
          omega)
        (by intro he; have hv := congrArg Fin.val he; simp only [u, v, stairWire] at hv; omega)

/-- Staircase `s` (`s < L`): runs `stairLayer L s j` for `j = 0, 1, ..., L - 1 - s`. -/
noncomputable def singleStaircase (L s : ℕ) (hs : s < L) : Circuit (stairWidth L) :=
  (List.finRange (L - s)).flatMap fun j => stairLayer L s j.val (by omega)

/-- Full pipelined staircase of height `L`: concatenates `singleStaircase L s` for
`s = 0, ..., L - 1` (depth `≤ 6L`, size `≤ 6 * 2^L`). -/
noncomputable def pipelinedStaircase (L : ℕ) : Circuit (stairWidth L) :=
  (List.finRange L).flatMap fun s => singleStaircase L s.val s.isLt

/-- `stairLayer` uses only gates in `nctGateSet`. -/
theorem isOver_stairLayer (L s j : ℕ) (h : s + j < L) :
    Circuit.IsOver nctGateSet (stairLayer L s j h) := by
  have hG : ∀ {N} (p u v : Fin N) hpu hpv huv,
      Circuit.IsOver nctGateSet (stairGadget p u v hpu hpv huv) := fun p u v hpu hpv huv =>
    isOver_append (isOver_toffoliGate _ _ _ _ _ _)
      (isOver_append (isOver_cnotGate _ _ _) (isOver_cnotGate _ _ _))
  cases j with
  | zero => exact hG _ _ _ _ _ _
  | succ j' => exact isOver_flatMap _ _ fun _ _ => hG _ _ _ _ _ _

/-- `pipelinedStaircase L` uses only gates in `nctGateSet`. -/
theorem isOver_pipelinedStaircase (L : ℕ) :
    Circuit.IsOver nctGateSet (pipelinedStaircase L) :=
  isOver_flatMap _ _ fun s _ => isOver_flatMap _ _ fun j _ => isOver_stairLayer L s.val j.val _

/-- Size of `stairLayer L s j h` is `3 * 2^j`. -/
theorem length_stairLayer (L s j : ℕ) (h : s + j < L) :
    (stairLayer L s j h).length = 3 * 2 ^ j := by
  cases j with
  | zero => rfl
  | succ j' =>
    unfold stairLayer
    rw [List.length_flatMap]
    simp [stairGadget, List.map_const', List.sum_replicate, Nat.mul_comm]

/-- Size of `pipelinedStaircase L` is at most `6 * 2^L`. -/
theorem length_pipelinedStaircase (L : ℕ) :
    (pipelinedStaircase L).length ≤ 6 * 2 ^ L := by
  unfold pipelinedStaircase singleStaircase
  rw [List.length_flatMap]
  have hsingle : ∀ (s : Fin L),
      ((List.finRange (L - s.val)).flatMap fun j => stairLayer L s.val j.val (by omega)).length ≤
        3 * 2 ^ (L - s.val) := by
    intro s
    rw [List.length_flatMap]
    have hsum : (List.map (fun j : Fin (L - s.val) => (stairLayer L s.val j.val (by omega)).length)
        (List.finRange (L - s.val))).sum = ∑ j : Fin (L - s.val), 3 * 2 ^ j.val := by
      rw [← Fin.sum_univ_def]
      congr 1; funext j; exact length_stairLayer L s.val j.val _
    rw [hsum, ← Finset.mul_sum]
    have hgeom : ∀ k : ℕ, ∑ j : Fin k, 2 ^ j.val ≤ 2 ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
        omega
    exact Nat.mul_le_mul_left 3 (hgeom (L - s.val))
  have htot : (List.map (fun s : Fin L =>
      ((List.finRange (L - s.val)).flatMap fun j => stairLayer L s.val j.val (by omega)).length)
      (List.finRange L)).sum ≤ ∑ s : Fin L, 3 * 2 ^ (L - s.val) := by
    rw [← Fin.sum_univ_def]
    refine Finset.sum_le_sum fun s _ => hsingle s
  have hgeom2 : ∀ k : ℕ, ∑ s : Fin k, 2 ^ (k - s.val) ≤ 2 * 2 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
  calc (List.map _ (List.finRange L)).sum
      ≤ ∑ s : Fin L, 3 * 2 ^ (L - s.val) := htot
    _ = 3 * ∑ s : Fin L, 2 ^ (L - s.val) := (Finset.mul_sum ..).symm
    _ ≤ 3 * (2 * 2 ^ L) := Nat.mul_le_mul_left 3 (hgeom2 L)
    _ = 6 * 2 ^ L := by ring

/-- Every gate in `stairLayer L s j h` only touches wires in `{a_s} ∪ S_0` (for `j = 0`)
or `S_{j-1} ∪ S_j` (for `j ≥ 1`). -/
private theorem stairLayer_wire_band (L s j : ℕ) (h : s + j < L) (g : PlacedGate (stairWidth L))
    (hg : g ∈ stairLayer L s j h) (q : Fin (stairWidth L)) (hq : q ∈ wireSet g) :
    (j = 0 ∧ (q.val = s ∨ (L ≤ q.val ∧ q.val < L + 2))) ∨
    (1 ≤ j ∧ L + (2 ^ j - 2) ≤ q.val ∧ q.val < L + (2 ^ (j + 2) - 2)) := by
  have hG : ∀ (p u v : Fin (stairWidth L)) hpu hpv huv,
      g ∈ stairGadget p u v hpu hpv huv → q ∈ wireSet g → q = p ∨ q = u ∨ q = v := by
    intro p u v hpu hpv huv hmg hmq
    simp only [stairGadget, List.mem_cons, List.not_mem_nil, or_false] at hmg
    rcases hmg with rfl | rfl | rfl
    · rw [wireSet_toffoliGate] at hmq; simp only [Finset.mem_insert, Finset.mem_singleton] at hmq
      tauto
    · rw [wireSet_cnotGate] at hmq; simp only [Finset.mem_insert, Finset.mem_singleton] at hmq
      tauto
    · rw [wireSet_cnotGate] at hmq; simp only [Finset.mem_insert, Finset.mem_singleton] at hmq
      tauto
  cases j with
  | zero =>
    left
    refine ⟨rfl, ?_⟩
    rcases hG _ _ _ _ _ _ hg hq with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by simp [stairWire])
    · exact Or.inr (by simp [stairWire])
  | succ j' =>
    right
    unfold stairLayer at hg
    rcases List.mem_flatMap.mp hg with ⟨r, _, hgr⟩
    have hr := r.isLt
    have h2 : 2 ≤ 2 ^ (j' + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (j' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow1 : 2 ^ (j' + 1) = 2 * 2 ^ j' := by ring
    have hpow2 : 2 ^ (j' + 2) = 2 * 2 ^ (j' + 1) := by ring
    have hpow3 : 2 ^ (j' + 1 + 2) = 4 * 2 ^ (j' + 1) := by ring
    rcases hG _ _ _ _ _ _ hgr hq with rfl | rfl | rfl <;>
      (simp only [stairWire]; refine ⟨by omega, by omega, by omega⟩)

/-- Depth of `pipelinedStaircase L` is at most `6 * L`. -/
theorem circuitDepth_pipelinedStaircase (L : ℕ) :
    circuitDepth (pipelinedStaircase L) ≤ 6 * L := by
  -- Assign explicit schedule time `3 * (2 * s + j) + sub` to every gate!
  -- Rather than indexing into `flatMap`, define the timed list directly and erase times.
  let timedLayer : (s j : ℕ) → (s + j < L) → List (PlacedGate (stairWidth L) × ℕ) :=
    fun s j h =>
      let base := 3 * (2 * s + j)
      match j with
      | 0 =>
        let p : Fin (stairWidth L) := ⟨s, by dsimp [stairWidth]; omega⟩
        let u := stairWire L 0 0 (by omega) (by norm_num)
        let v := stairWire L 0 1 (by omega) (by norm_num)
        have hpu : p ≠ u := by
          intro he; have := congrArg Fin.val he; simp [p, u, stairWire] at this; omega
        have hpv : p ≠ v := by
          intro he; have := congrArg Fin.val he; simp [p, v, stairWire] at this; omega
        have huv : u ≠ v := by intro he; have := congrArg Fin.val he; simp [u, v, stairWire] at this
        [(toffoliGate u v p huv hpu.symm hpv.symm, base),
         (cnotGate p u hpu, base + 1),
         (cnotGate p v hpv, base + 2)]
      | j' + 1 =>
        (List.finRange (2 ^ (j' + 1))).flatMap fun r =>
          let p := stairWire L j' r.val (by omega) r.isLt
          let u := stairWire L (j' + 1) (2 * r.val) (by omega) (by
            have := r.isLt; have : 2 ^ (j' + 1 + 1) = 2 * 2 ^ (j' + 1) := by ring
            omega)
          let v := stairWire L (j' + 1) (2 * r.val + 1) (by omega) (by
            have := r.isLt; have : 2 ^ (j' + 1 + 1) = 2 * 2 ^ (j' + 1) := by ring
            omega)
          have hpu : p ≠ u := by
            intro he; have hv := congrArg Fin.val he; simp only [p, u, stairWire] at hv
            have := r.isLt
            have h2 : 2 ≤ 2 ^ (j' + 1) := by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ (j' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            have hpow : 2 ^ (j' + 2) = 2 * 2 ^ (j' + 1) := by ring
            omega
          have hpv : p ≠ v := by
            intro he; have hv := congrArg Fin.val he; simp only [p, v, stairWire] at hv
            have := r.isLt
            have h2 : 2 ≤ 2 ^ (j' + 1) := by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ (j' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            have hpow : 2 ^ (j' + 2) = 2 * 2 ^ (j' + 1) := by ring
            omega
          have huv : u ≠ v := by
            intro he; have hv := congrArg Fin.val he; simp only [u, v, stairWire] at hv; omega
          [(toffoliGate u v p huv hpu.symm hpv.symm, base),
           (cnotGate p u hpu, base + 1),
           (cnotGate p v hpv, base + 2)]
  let timedAll : List (PlacedGate (stairWidth L) × ℕ) :=
    (List.finRange L).flatMap fun s =>
      (List.finRange (L - s.val)).flatMap fun j => timedLayer s.val j.val (by omega)
  have hmap_layer : ∀ s j (h : s + j < L),
      (timedLayer s j h).map Prod.fst = stairLayer L s j h := by
    intro s j h
    cases j with
    | zero => rfl
    | succ j' =>
      simp [timedLayer, stairLayer, stairGadget, List.map_flatMap]
  have hmap_all : timedAll.map Prod.fst = pipelinedStaircase L := by
    simp [timedAll, pipelinedStaircase, singleStaircase, List.map_flatMap, hmap_layer]
  -- Pairwise schedule validity on `timedAll`:
  have hpw_layer : ∀ s j (h : s + j < L), (timedLayer s j h).Pairwise
      (fun x y => ¬ Disjoint (wireSet x.1) (wireSet y.1) → x.2 < y.2) := by
    intro s j h
    cases j with
    | zero =>
      simp only [timedLayer, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.Pairwise.nil, and_true]
      refine ⟨fun y hy _ => ?_, fun y hy _ => ?_, fun _ hy => by cases hy⟩
      · rcases hy with rfl | rfl <;> omega
      · subst hy; omega
    | succ j' =>
      simp only [timedLayer]
      rw [List.pairwise_flatMap]
      refine ⟨fun r _ => ?_, ?_⟩
      · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.Pairwise.nil, and_true]
        refine ⟨fun y hy _ => ?_, fun y hy _ => ?_, fun _ hy => by cases hy⟩
        · rcases hy with rfl | rfl <;> omega
        · subst hy; omega
      · refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange (2 ^ (j' + 1)))
        intro r₁ r₂ _ _ hne x hx y hy hnd
        exfalso; apply hnd
        rw [Finset.disjoint_left]
        intro q hqx hqy
        have h3 : ∀ (p u v : Fin (stairWidth L)) (huv : u ≠ v) (hup : u ≠ p) (hvp : v ≠ p)
            (t₀ t₁ t₂ : ℕ) (z : PlacedGate (stairWidth L) × ℕ),
            z ∈ [(toffoliGate u v p huv hup hvp, t₀),
                 (cnotGate p u hup.symm, t₁), (cnotGate p v hvp.symm, t₂)] →
            q ∈ wireSet z.1 → q = p ∨ q = u ∨ q = v := by
          intro p u v huv hup hvp t₀ t₁ t₂ z hz hqz
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl
          · rw [wireSet_toffoliGate] at hqz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hqz; tauto
          · rw [wireSet_cnotGate] at hqz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hqz; tauto
          · rw [wireSet_cnotGate] at hqz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hqz; tauto
        have hq1 := h3 _ _ _ _ _ _ _ _ _ x hx hqx
        have hq2 := h3 _ _ _ _ _ _ _ _ _ y hy hqy
        have hr1 := r₁.isLt; have hr2 := r₂.isLt
        have h2 : 2 ≤ 2 ^ (j' + 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (j' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hpow : 2 ^ (j' + 1 + 1) = 2 * 2 ^ (j' + 1) := by ring
        rcases hq1 with h1 | h1 | h1 <;> rcases hq2 with h2' | h2' | h2' <;>
          (have hv := congrArg Fin.val (h1.symm.trans h2'); simp only [stairWire] at hv
           exact hne (Fin.ext (by omega)))
  have hmem_time : ∀ s j (h : s + j < L) x, x ∈ timedLayer s j h →
      3 * (2 * s + j) ≤ x.2 ∧ x.2 ≤ 3 * (2 * s + j) + 2 ∧ x.1 ∈ stairLayer L s j h := by
    intro s j h x hx
    have hx_in : x.1 ∈ stairLayer L s j h := by
      rw [← hmap_layer s j h]
      exact List.mem_map.mpr ⟨x, hx, rfl⟩
    cases j with
    | zero =>
      simp only [timedLayer, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> exact ⟨by omega, by omega, hx_in⟩
    | succ j' =>
      simp only [timedLayer, List.mem_flatMap] at hx
      rcases hx with ⟨_, _, hxr⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxr
      rcases hxr with rfl | rfl | rfl <;> exact ⟨by omega, by omega, hx_in⟩
  have hpw_all : timedAll.Pairwise fun x y =>
      ¬ Disjoint (wireSet x.1) (wireSet y.1) → x.2 < y.2 := by
    simp only [timedAll]
    rw [List.pairwise_flatMap]
    refine ⟨fun s _ => ?_, ?_⟩
    · rw [List.pairwise_flatMap]
      refine ⟨fun j _ => hpw_layer s.val j.val _, ?_⟩
      refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_finRange (L - s.val))
      intro j₁ j₂ _ _ hj x hx y hy _
      have h1 := hmem_time s.val j₁.val _ x hx
      have h2 := hmem_time s.val j₂.val _ y hy
      have : j₁.val < j₂.val := hj
      omega
    · refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_finRange L)
      intro s₁ s₂ _ _ hs x hx y hy hnd
      rcases List.mem_flatMap.mp hx with ⟨j₁, _, hxj₁⟩
      rcases List.mem_flatMap.mp hy with ⟨j₂, _, hyj₂⟩
      have h1 := hmem_time s₁.val j₁.val _ x hxj₁
      have h2 := hmem_time s₂.val j₂.val _ y hyj₂
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨q, hqx, hqy⟩
      have hb1 := stairLayer_wire_band L s₁.val j₁.val _ x.1 h1.2.2 q hqx
      have hb2 := stairLayer_wire_band L s₂.val j₂.val _ y.1 h2.2.2 q hqy
      have hs_lt : s₁.val < s₂.val := hs
      -- Sharing a wire implies `j₁.val ≤ j₂.val + 1`, so `2 s₁ + j₁ < 2 s₂ + j₂`.
      have hstep_lt : 2 * s₁.val + j₁.val < 2 * s₂.val + j₂.val := by
        rcases hb1 with ⟨hj1, hq1 | hq1⟩ | ⟨hj1, hq1lo, hq1hi⟩ <;>
        rcases hb2 with ⟨hj2, hq2 | hq2⟩ | ⟨hj2, hq2lo, hq2hi⟩
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · have : j₁.val < 2 := by
            by_contra hge; push Not at hge
            have h4 : 4 ≤ 2 ^ j₁.val := by
              calc 4 = 2 ^ 2 := by norm_num
                _ ≤ 2 ^ j₁.val := Nat.pow_le_pow_right (by omega) hge
            omega
          omega
        · have : j₁.val ≤ j₂.val + 1 := by
            by_contra hgt; push Not at hgt
            have hpow : 2 ^ (j₂.val + 2) ≤ 2 ^ j₁.val :=
              Nat.pow_le_pow_right (by omega) (by omega)
            omega
          omega
      omega
  have hbound_all : ∀ x ∈ timedAll, x.2 < 6 * L := by
    intro x hx
    rcases List.mem_flatMap.mp hx with ⟨s, _, hxs⟩
    rcases List.mem_flatMap.mp hxs with ⟨j, _, hxj⟩
    have h1 := hmem_time s.val j.val _ x hxj
    have := s.isLt; have := j.isLt
    omega
  have hlen : (pipelinedStaircase L).length = timedAll.length := by
    rw [← hmap_all, List.length_map]
  let sched : Fin (pipelinedStaircase L).length → ℕ :=
    fun i => (timedAll.get ⟨i.val, by omega⟩).2
  refine circuitDepth_le_of_validSchedule (pipelinedStaircase L) sched ?_ ?_
  · rw [isValidSchedule_iff]
    intro i j hij hnd
    have hget : ∀ k : Fin (pipelinedStaircase L).length,
        (pipelinedStaircase L).get k = (timedAll.get ⟨k.val, by omega⟩).1 := fun k => by
      have hk : k.val < (timedAll.map Prod.fst).length := by rw [hmap_all]; exact k.isLt
      have h1 : (pipelinedStaircase L).get k = (timedAll.map Prod.fst)[k.val]'hk := by
        simp [List.get_eq_getElem, hmap_all]
      rw [h1, List.getElem_map]; rfl
    rw [hget i, hget j] at hnd
    exact List.pairwise_iff_get.mp hpw_all ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij hnd
  · intro i
    exact hbound_all _ (List.get_mem timedAll ⟨i.val, by omega⟩)

/-- Predicate: all `2^(j+1)` wires in layer `S_j` hold bit `b`. -/
def layerAllEq (L j : ℕ) (hj : j < L) (x : Fin (stairWidth L) → Bool) (b : Bool) : Prop :=
  ∀ (r : ℕ) (hr : r < 2 ^ (j + 1)), x (stairWire L j r hj hr) = b

/-- Characterization of `layerAllEq`. -/
theorem layerAllEq_iff (L j : ℕ) (hj : j < L) (x : Fin (stairWidth L) → Bool) (b : Bool) :
    layerAllEq L j hj x b ↔ ∀ (r : ℕ) (hr : r < 2 ^ (j + 1)), x (stairWire L j r hj hr) = b := by
  unfold layerAllEq; exact Iff.rfl

/-- Action of `stairLayer L s j h` on computational basis states. -/
private theorem computesClassical_stairLayer_spec (L s j : ℕ) (h : s + j < L) :
    ∃ φ : (Fin (stairWidth L) → Bool) → Fin (stairWidth L) → Bool,
      ComputesClassical (stairLayer L s j h) φ ∧
      (∀ x q, q ∉ circuitWires (stairLayer L s j h) → φ x q = x q) ∧
      (j = 0 → ∀ x, x ⟨s, by dsimp [stairWidth]; omega⟩ = false →
        (φ x ⟨s, by dsimp [stairWidth]; omega⟩ = true ↔ layerAllEq L 0 (by omega) x true) ∧
        (φ x ⟨s, by dsimp [stairWidth]; omega⟩ = true → layerAllEq L 0 (by omega) (φ x) false)) ∧
      (∀ (j' : ℕ) (hj' : j = j' + 1) x, layerAllEq L j' (by omega) x false →
        (layerAllEq L j' (by omega) (φ x) true ↔ layerAllEq L (j' + 1) (by omega) x true) ∧
        (layerAllEq L j' (by omega) (φ x) true →
          layerAllEq L (j' + 1) (by omega) (φ x) false)) := by
  cases j with
  | zero =>
    let p : Fin (stairWidth L) := ⟨s, by dsimp [stairWidth]; omega⟩
    let u := stairWire L 0 0 (by omega) (by norm_num)
    let v := stairWire L 0 1 (by omega) (by norm_num)
    have hpu : p ≠ u := by
      intro he; have := congrArg Fin.val he; simp [p, u, stairWire] at this; omega
    have hpv : p ≠ v := by
      intro he; have := congrArg Fin.val he; simp [p, v, stairWire] at this; omega
    have huv : u ≠ v := by intro he; have := congrArg Fin.val he; simp [u, v, stairWire] at this
    have hC := computesClassical_stairGadget p u v hpu hpv huv
    refine ⟨_, hC, ?_, ?_, fun _ h0 => by omega⟩
    · intro x q hq
      have hmem0 : toffoliGate u v p huv hpu.symm hpv.symm ∈ stairLayer L s 0 h := by
        unfold stairLayer stairGadget; exact List.mem_cons_self
      have hqp : q ≠ p := fun he => hq (mem_circuitWires.mpr ⟨_, hmem0, by
        rw [wireSet_toffoliGate]; simp [he]⟩)
      have hqu : q ≠ u := fun he => hq (mem_circuitWires.mpr ⟨_, hmem0, by
        rw [wireSet_toffoliGate]; simp [he]⟩)
      have hqv : q ≠ v := fun he => hq (mem_circuitWires.mpr ⟨_, hmem0, by
        rw [wireSet_toffoliGate]; simp [he]⟩)
      simp [Function.update_of_ne hqv, Function.update_of_ne hqu, Function.update_of_ne hqp]
    · intro _ x hx0
      have hxp : x p = false := hx0
      have hp_val : (let p' := xor (x p) (x u && x v)
          Function.update (Function.update (Function.update x p p') u (xor (x u) p'))
            v (xor (x v) p')) p = (x u && x v) := by
        simp [Function.update_of_ne hpv, Function.update_of_ne hpu, Function.update_self, hxp]
      constructor
      · rw [hp_val, Bool.and_eq_true]
        constructor
        · rintro ⟨hu, hv⟩ r hr
          have : r = 0 ∨ r = 1 := by omega
          rcases this with rfl | rfl
          · exact hu
          · exact hv
        · intro hall
          exact ⟨hall 0 (by norm_num), hall 1 (by norm_num)⟩
      · intro hpt r hr
        rw [hp_val, Bool.and_eq_true] at hpt
        have : r = 0 ∨ r = 1 := by omega
        rcases this with rfl | rfl
        · change (let p' := xor (x p) (x u && x v)
            Function.update (Function.update (Function.update x p p') u (xor (x u) p'))
              v (xor (x v) p')) u = false
          simp [Function.update_of_ne huv, Function.update_self, hxp, hpt.1, hpt.2]
        · change (let p' := xor (x p) (x u && x v)
            Function.update (Function.update (Function.update x p p') u (xor (x u) p'))
              v (xor (x v) p')) v = false
          simp [Function.update_self, hxp, hpt.1, hpt.2]
  | succ j' =>
    have hpow : 2 ^ (j' + 1 + 1) = 2 * 2 ^ (j' + 1) := by ring
    let mkG : Fin (2 ^ (j' + 1)) → Circuit (stairWidth L) := fun r =>
      let p := stairWire L j' r.val (by omega) r.isLt
      let u := stairWire L (j' + 1) (2 * r.val) (by omega) (by have := r.isLt; omega)
      let v := stairWire L (j' + 1) (2 * r.val + 1) (by omega) (by have := r.isLt; omega)
      stairGadget p u v
        (by
          intro he; have hv := congrArg Fin.val he; simp only [p, u, stairWire] at hv
          have := r.isLt
          have h2 : 2 ≤ 2 ^ (j' + 1) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (j' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega)
        (by
          intro he; have hv := congrArg Fin.val he; simp only [p, v, stairWire] at hv
          have := r.isLt
          have h2 : 2 ≤ 2 ^ (j' + 1) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (j' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega)
        (by intro he; have hv := congrArg Fin.val he; simp only [u, v, stairWire] at hv; omega)
    let φStep : Fin (2 ^ (j' + 1)) → (Fin (stairWidth L) → Bool) → Fin (stairWidth L) → Bool :=
      fun r x =>
        let p := stairWire L j' r.val (by omega) r.isLt
        let u := stairWire L (j' + 1) (2 * r.val) (by omega) (by have := r.isLt; omega)
        let v := stairWire L (j' + 1) (2 * r.val + 1) (by omega) (by have := r.isLt; omega)
        let p' := xor (x p) (x u && x v)
        Function.update (Function.update (Function.update x p p') u (xor (x u) p'))
          v (xor (x v) p')
    -- Compose disjoint blocks over `l : List (Fin (2^(j'+1)))`:
    have hlist : ∀ (l : List (Fin (2 ^ (j' + 1)))), l.Nodup →
        ∃ φ : (Fin (stairWidth L) → Bool) → Fin (stairWidth L) → Bool,
          ComputesClassical (l.flatMap mkG) φ ∧
          (∀ x q, q ∉ circuitWires (l.flatMap mkG) → φ x q = x q) ∧
          (∀ r ∈ l, ∀ x,
            let p := stairWire L j' r.val (by omega) r.isLt
            let u := stairWire L (j' + 1) (2 * r.val) (by omega) (by have := r.isLt; omega)
            let v := stairWire L (j' + 1) (2 * r.val + 1) (by omega) (by have := r.isLt; omega)
            φ x p = xor (x p) (x u && x v) ∧
            φ x u = xor (x u) (xor (x p) (x u && x v)) ∧
            φ x v = xor (x v) (xor (x p) (x u && x v))) := by
      intro l hl
      induction l with
      | nil => exact ⟨id, computesClassical_nil, fun _ _ _ => rfl, fun _ hr => by cases hr⟩
      | cons a l ih =>
        obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
        obtain ⟨φl, hCl, hfixl, hactl⟩ := ih hl'
        have hCa : ComputesClassical (mkG a) (φStep a) := computesClassical_stairGadget _ _ _ _ _ _
        have hdisj : ∀ (r : Fin (2 ^ (j' + 1))), r ∈ l →
            CircuitsDisjoint (mkG a) (mkG r) := by
          intro r hr
          have hne : a ≠ r := fun he => ha (he ▸ hr)
          rw [circuitsDisjoint_iff, Finset.disjoint_left]
          intro q hqa hqr
          rw [mem_circuitWires] at hqa hqr
          rcases hqa with ⟨g₁, hg₁, hq1⟩
          rcases hqr with ⟨g₂, hg₂, hq2⟩
          have h3 : ∀ (b : Fin (2 ^ (j' + 1))) g, g ∈ mkG b → q ∈ wireSet g →
              q.val = L + (2 ^ (j' + 1) - 2) + b.val ∨
              q.val = L + (2 ^ (j' + 1 + 1) - 2) + 2 * b.val ∨
              q.val = L + (2 ^ (j' + 1 + 1) - 2) + (2 * b.val + 1) := by
            intro b g hg hqg
            simp only [mkG, stairGadget, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl
            · rw [wireSet_toffoliGate] at hqg
              simp only [Finset.mem_insert, Finset.mem_singleton] at hqg
              rcases hqg with rfl | rfl | rfl <;> simp [stairWire]
            · rw [wireSet_cnotGate] at hqg
              simp only [Finset.mem_insert, Finset.mem_singleton] at hqg
              rcases hqg with rfl | rfl <;> simp [stairWire]
            · rw [wireSet_cnotGate] at hqg
              simp only [Finset.mem_insert, Finset.mem_singleton] at hqg
              rcases hqg with rfl | rfl <;> simp [stairWire]
          have hqa3 := h3 a g₁ hg₁ hq1
          have hqr3 := h3 r g₂ hg₂ hq2
          have ha' := a.isLt; have hr' := r.isLt
          have h2 : 2 ≤ 2 ^ (j' + 1) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (j' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          rcases hqa3 with h1 | h1 | h1 <;> rcases hqr3 with h2' | h2' | h2' <;>
            exact hne (Fin.ext (by omega))
        have hdisj_all : CircuitsDisjoint (mkG a) (l.flatMap mkG) := by
          rw [circuitsDisjoint_iff, Finset.disjoint_left]
          intro q hqa hql
          rcases mem_circuitWires.mp hql with ⟨g, hg, hqg⟩
          rcases List.mem_flatMap.mp hg with ⟨r, hr, hgr⟩
          exact Finset.disjoint_left.mp ((circuitsDisjoint_iff _ _).mp (hdisj r hr)) hqa
            (mem_circuitWires.mpr ⟨g, hgr, hqg⟩)
        have hmkG_head : ∀ (b : Fin (2 ^ (j' + 1))) (q : Fin (stairWidth L)),
            (q = stairWire L j' b.val (by omega) b.isLt ∨
             q = stairWire L (j' + 1) (2 * b.val) (by omega) (by have := b.isLt; omega) ∨
             q = stairWire L (j' + 1) (2 * b.val + 1) (by omega) (by have := b.isLt; omega)) →
            q ∈ circuitWires (mkG b) := by
          intro b q hq
          refine mem_circuitWires.mpr
            ⟨_, by dsimp only [mkG, stairGadget]; exact List.mem_cons_self, ?_⟩
          rw [wireSet_toffoliGate]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          tauto
        have hfixa : ∀ x q, q ∉ circuitWires (mkG a) → φStep a x q = x q := by
          intro x q hq
          have hqp : q ≠ stairWire L j' a.val (by omega) a.isLt := fun he =>
            hq (hmkG_head a q (Or.inl he))
          have hqu : q ≠ stairWire L (j' + 1) (2 * a.val) (by omega)
              (by have := a.isLt; omega) := fun he =>
            hq (hmkG_head a q (Or.inr (Or.inl he)))
          have hqv : q ≠ stairWire L (j' + 1) (2 * a.val + 1) (by omega)
              (by have := a.isLt; omega) := fun he =>
            hq (hmkG_head a q (Or.inr (Or.inr he)))
          simp [φStep, Function.update_of_ne hqv, Function.update_of_ne hqu,
            Function.update_of_ne hqp]
        refine ⟨φl ∘ φStep a, by rw [List.flatMap_cons]; exact computesClassical_append hCa hCl,
          ?_, ?_⟩
        · intro x q hq
          rw [List.flatMap_cons, circuitWires_append, Finset.mem_union, not_or] at hq
          simp only [Function.comp_apply, hfixl _ q hq.2, hfixa x q hq.1]
        · intro r hr x
          rcases List.mem_cons.mp hr with rfl | hrl
          · have hmem_a : ∀ q, q ∈ ({stairWire L j' r.val (by omega) r.isLt,
                stairWire L (j' + 1) (2 * r.val) (by omega) (by have := r.isLt; omega),
                stairWire L (j' + 1) (2 * r.val + 1) (by omega)
                  (by have := r.isLt; omega)} : Finset (Fin (stairWidth L))) →
                q ∉ circuitWires (l.flatMap mkG) := fun q hq => by
              refine Finset.disjoint_left.mp ((circuitsDisjoint_iff _ _).mp hdisj_all) ?_
              simp only [Finset.mem_insert, Finset.mem_singleton] at hq
              exact hmkG_head r q hq
            have hp_not := hmem_a (stairWire L j' r.val (by omega) r.isLt) (by simp)
            have hu_not :=
              hmem_a (stairWire L (j' + 1) (2 * r.val) (by omega) (by have := r.isLt; omega))
                (by simp)
            have hv_not :=
              hmem_a (stairWire L (j' + 1) (2 * r.val + 1) (by omega) (by have := r.isLt; omega))
                (by simp)
            simp only [Function.comp_apply, hfixl _ _ hp_not, hfixl _ _ hu_not, hfixl _ _ hv_not]
            have hr_lt := r.isLt
            have h2 : 2 ≤ 2 ^ (j' + 1) := by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ (j' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            have hpu : stairWire L j' r.val (by omega) r.isLt ≠
                stairWire L (j' + 1) (2 * r.val) (by omega) (by omega) := by
              intro he; have := congrArg Fin.val he; simp [stairWire] at this; omega
            have hpv : stairWire L j' r.val (by omega) r.isLt ≠
                stairWire L (j' + 1) (2 * r.val + 1) (by omega) (by omega) := by
              intro he; have := congrArg Fin.val he; simp [stairWire] at this; omega
            have huv : stairWire L (j' + 1) (2 * r.val) (by omega) (by omega) ≠
                stairWire L (j' + 1) (2 * r.val + 1) (by omega) (by omega) := by
              intro he; have := congrArg Fin.val he; simp [stairWire] at this
            refine ⟨?_, ?_, ?_⟩
            · simp [φStep, Function.update_of_ne hpv, Function.update_of_ne hpu]
            · simp [φStep, Function.update_of_ne huv]
            · simp [φStep]
          · have hmem_r : ∀ q, q ∈ ({stairWire L j' r.val (by omega) r.isLt,
                stairWire L (j' + 1) (2 * r.val) (by omega) (by have := r.isLt; omega),
                stairWire L (j' + 1) (2 * r.val + 1) (by omega)
                  (by have := r.isLt; omega)} : Finset (Fin (stairWidth L))) →
                q ∉ circuitWires (mkG a) := fun q hq => by
              refine Finset.disjoint_right.mp ((circuitsDisjoint_iff _ _).mp (hdisj r hrl)) ?_
              simp only [Finset.mem_insert, Finset.mem_singleton] at hq
              exact hmkG_head r q hq
            have hp_not := hmem_r (stairWire L j' r.val (by omega) r.isLt) (by simp)
            have hu_not :=
              hmem_r (stairWire L (j' + 1) (2 * r.val) (by omega) (by have := r.isLt; omega))
                (by simp)
            have hv_not :=
              hmem_r (stairWire L (j' + 1) (2 * r.val + 1) (by omega) (by have := r.isLt; omega))
                (by simp)
            simpa only [Function.comp_apply, hfixa x _ hp_not, hfixa x _ hu_not, hfixa x _ hv_not]
              using hactl r hrl (φStep a x)
    obtain ⟨φ, hCφ, hfix, hact⟩ := hlist (List.finRange (2 ^ (j' + 1))) (List.nodup_finRange _)
    refine ⟨φ, hCφ, hfix, fun h0 => by omega, ?_⟩
    intro j'' hj'' x hall_false
    have hj_eq : j'' = j' := by omega
    subst j''
    constructor
    · constructor
      · intro hall_t r hr
        have hq_lt : r / 2 < 2 ^ (j' + 1) := by omega
        have ha := hact ⟨r / 2, hq_lt⟩ (List.mem_finRange _) x
        have hfalse := hall_false (r / 2) hq_lt
        have htrue := hall_t (r / 2) hq_lt
        rw [ha.1, hfalse, Bool.false_xor, Bool.and_eq_true] at htrue
        have hmod : r = 2 * (r / 2) ∨ r = 2 * (r / 2) + 1 := by omega
        rcases hmod with hr0 | hr1
        · convert htrue.1 using 2; exact Fin.ext (by simp [stairWire]; omega)
        · convert htrue.2 using 2; exact Fin.ext (by simp [stairWire]; omega)
      · intro hall_in r hr
        have ha := hact ⟨r, hr⟩ (List.mem_finRange _) x
        have hfalse := hall_false r hr
        have hu := hall_in (2 * r) (by omega)
        have hv := hall_in (2 * r + 1) (by omega)
        simp [ha.1, hfalse, hu, hv]
    · intro hall_t r hr
      have hq_lt : r / 2 < 2 ^ (j' + 1) := by omega
      have ha := hact ⟨r / 2, hq_lt⟩ (List.mem_finRange _) x
      have hfalse := hall_false (r / 2) hq_lt
      have htrue := hall_t (r / 2) hq_lt
      rw [ha.1, hfalse, Bool.false_xor, Bool.and_eq_true] at htrue
      have hmod : r = 2 * (r / 2) ∨ r = 2 * (r / 2) + 1 := by omega
      rcases hmod with hr0 | hr1
      · have heq : stairWire L (j' + 1) r (by omega) hr =
            stairWire L (j' + 1) (2 * (r / 2)) (by omega) (by omega) :=
          Fin.ext (by simp [stairWire]; omega)
        rw [heq, ha.2.1, hfalse, htrue.1, htrue.2]; rfl
      · have heq : stairWire L (j' + 1) r (by omega) hr =
            stairWire L (j' + 1) (2 * (r / 2) + 1) (by omega) (by omega) :=
          Fin.ext (by simp [stairWire]; omega)
        rw [heq, ha.2.2, hfalse, htrue.1, htrue.2]; rfl

/-- Correctness of `pipelinedStaircase L`: when ancillas `0 .. L - 1` start `false`,
all final ancillas `0 .. L - 1` are `true` iff all `2^(L+1) - 2` controls started `true`. -/
theorem computesClassical_pipelinedStaircase (L : ℕ) :
    ∃ φ : (Fin (stairWidth L) → Bool) → Fin (stairWidth L) → Bool,
      ComputesClassical (pipelinedStaircase L) φ ∧
      ∀ x : Fin (stairWidth L) → Bool,
        (∀ s : Fin L, x ⟨s.val, by dsimp [stairWidth]; omega⟩ = false) →
        ((∀ s : Fin L, φ x ⟨s.val, by dsimp [stairWidth]; omega⟩ = true) ↔
          ∀ (j : ℕ) (hj : j < L), layerAllEq L j hj x true) := by
  -- First characterize a single staircase `s` (height `M = L - s`):
  have hsingle : ∀ (s : ℕ) (hs : s < L),
      ∃ ψ : (Fin (stairWidth L) → Bool) → Fin (stairWidth L) → Bool,
        ComputesClassical (singleStaircase L s hs) ψ ∧
        (∀ x (a : ℕ) (ha : a < L), a ≠ s →
          ψ x ⟨a, by dsimp [stairWidth]; omega⟩ = x ⟨a, by dsimp [stairWidth]; omega⟩) ∧
        (∀ x, x ⟨s, by dsimp [stairWidth]; omega⟩ = false →
          ((ψ x ⟨s, by dsimp [stairWidth]; omega⟩ = true ∧
            ∀ (j : ℕ) (hj : j < L - s - 1), layerAllEq L j (by omega) (ψ x) true) ↔
            ∀ (j : ℕ) (hj : j < L - s), layerAllEq L j (by omega) x true)) := by
    intro s hs
    -- Induct on prefix length `m ≤ L - s` of `List.finRange (L - s)`:
    suffices hpref : ∀ (m : ℕ) (hm : 1 ≤ m) (hmL : m ≤ L - s),
        ∃ ψ : (Fin (stairWidth L) → Bool) → Fin (stairWidth L) → Bool,
          ComputesClassical
            ((List.finRange m).flatMap fun j => stairLayer L s j.val (by omega)) ψ ∧
          (∀ x (a : ℕ) (ha : a < L), a ≠ s →
            ψ x ⟨a, by dsimp [stairWidth]; omega⟩ = x ⟨a, by dsimp [stairWidth]; omega⟩) ∧
          (∀ x (j : ℕ) (hj : j < L), m ≤ j →
            ∀ r hr, ψ x (stairWire L j r hj hr) = x (stairWire L j r hj hr)) ∧
          (∀ x, x ⟨s, by dsimp [stairWidth]; omega⟩ = false →
            ((ψ x ⟨s, by dsimp [stairWidth]; omega⟩ = true ∧
              ∀ (j : ℕ) (hj : j < m - 1), layerAllEq L j (by omega) (ψ x) true) ↔
              ∀ (j : ℕ) (hj : j < m), layerAllEq L j (by omega) x true) ∧
            ((ψ x ⟨s, by dsimp [stairWidth]; omega⟩ = true ∧
              ∀ (j : ℕ) (hj : j < m - 1), layerAllEq L j (by omega) (ψ x) true) →
              layerAllEq L (m - 1) (by omega) (ψ x) false)) by
      obtain ⟨ψ, hCψ, hanc, _, hiff⟩ := hpref (L - s) (by omega) le_rfl
      exact ⟨ψ, hCψ, hanc, fun x hx0 => (hiff x hx0).1⟩
    intro m hm hmL
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        obtain ⟨φ0, hC0, hfix0, h0spec, _⟩ := computesClassical_stairLayer_spec L s 0 (by omega)
        have hflat1 : ((List.finRange 1).flatMap fun j => stairLayer L s j.val (by omega)) =
            stairLayer L s 0 (by omega) := by
          simp [List.finRange]
        refine ⟨φ0, by rwa [hflat1], ?_, ?_, ?_⟩
        · intro x a ha hne
          refine hfix0 x _ fun hmem => ?_
          rcases mem_circuitWires.mp hmem with ⟨g, hg, hqg⟩
          rcases stairLayer_wire_band L s 0 _ g hg _ hqg with ⟨_, h1 | h1⟩ | ⟨hge, _⟩
          · exact hne h1
          · dsimp at h1; omega
          · omega
        · intro x j hj hj1 r hr
          refine hfix0 x _ fun hmem => ?_
          rcases mem_circuitWires.mp hmem with ⟨g, hg, hqg⟩
          rcases stairLayer_wire_band L s 0 _ g hg _ hqg with ⟨_, h1 | h1⟩ | ⟨hge, _⟩
          · simp [stairWire] at h1
            have h2 : 2 ≤ 2 ^ (j + 1) := by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          · simp [stairWire] at h1
            have h4 : 4 ≤ 2 ^ (j + 1) := by
              calc 4 = 2 ^ 2 := by norm_num
                _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          · omega
        · intro x hx0
          obtain ⟨hiff0, hzero0⟩ := h0spec rfl x hx0
          refine ⟨?_, ?_⟩
          · constructor
            · rintro ⟨ht, _⟩ j hj
              have : j = 0 := by omega
              subst this; exact hiff0.mp ht
            · intro hall
              exact ⟨hiff0.mpr (hall 0 (by omega)), fun _ hj => by omega⟩
          · rintro ⟨ht, _⟩
            exact hzero0 ht
      · obtain ⟨ψm, hCm, hancm, hhighm, hspecm⟩ := ih (by omega) (by omega)
        obtain ⟨φm, hCφ, hfixφ, _, hsuccφ⟩ := computesClassical_stairLayer_spec L s m (by omega)
        have hflat_succ : ((List.finRange (m + 1)).flatMap fun j =>
            stairLayer L s j.val (by omega)) =
            ((List.finRange m).flatMap fun j => stairLayer L s j.val (by omega)) ++
            stairLayer L s m (by omega) := by
          rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil]
          congr 1
          rw [List.flatMap_map]
          rfl
        have hfix_anc : ∀ x (a : ℕ) (ha : a < L),
            φm x ⟨a, by dsimp [stairWidth]; omega⟩ = x ⟨a, by dsimp [stairWidth]; omega⟩ := by
          intro x a ha
          refine hfixφ x _ fun hmem => ?_
          rcases mem_circuitWires.mp hmem with ⟨g, hg, hqg⟩
          rcases stairLayer_wire_band L s m _ g hg _ hqg with ⟨h0, _⟩ | ⟨_, hlo, _⟩
          · omega
          · have h2 : 2 ≤ 2 ^ m := by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
            dsimp at hlo; omega
        have hfix_low : ∀ x (j : ℕ) (hj : j < m - 1) r hr,
            φm x (stairWire L j r (by omega) hr) = x (stairWire L j r (by omega) hr) := by
          intro x j hj r hr
          refine hfixφ x _ fun hmem => ?_
          rcases mem_circuitWires.mp hmem with ⟨g, hg, hqg⟩
          rcases stairLayer_wire_band L s m _ g hg _ hqg with ⟨h0, _⟩ | ⟨_, hlo, _⟩
          · omega
          · simp only [stairWire] at hlo
            have hpow : 2 ^ (j + 2) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
            have h2 : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
            have hge2 : 2 ≤ 2 ^ (j + 1) := by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
        have hfix_high : ∀ x (j : ℕ) (hj : j < L), m + 1 ≤ j →
            ∀ r hr, φm x (stairWire L j r hj hr) = x (stairWire L j r hj hr) := by
          intro x j hj hjm r hr
          refine hfixφ x _ fun hmem => ?_
          rcases mem_circuitWires.mp hmem with ⟨g, hg, hqg⟩
          rcases stairLayer_wire_band L s m _ g hg _ hqg with ⟨h0, _⟩ | ⟨_, _, hhi⟩
          · omega
          · simp only [stairWire] at hhi
            have hpow : 2 ^ (m + 2) ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
        refine ⟨φm ∘ ψm, by rw [hflat_succ]; exact computesClassical_append hCm hCφ,
          fun x a ha hne => by simp only [Function.comp_apply, hfix_anc _ a ha, hancm x a ha hne],
          fun x j hj hjm r hr => by
            simp only [Function.comp_apply, hfix_high _ j hj hjm r hr,
              hhighm x j hj (by omega) r hr],
          fun x hx0 => ?_⟩
        obtain ⟨hiffm, hzerom⟩ := hspecm x hx0
        have hlow_eq : ((φm (ψm x)) ⟨s, by dsimp [stairWidth]; omega⟩ = true ∧
            ∀ (j : ℕ) (hj : j < m - 1), layerAllEq L j (by omega) (φm (ψm x)) true) ↔
            (ψm x ⟨s, by dsimp [stairWidth]; omega⟩ = true ∧
            ∀ (j : ℕ) (hj : j < m - 1), layerAllEq L j (by omega) (ψm x) true) := by
          simp only [hfix_anc _ s hs, layerAllEq]
          constructor
          · rintro ⟨hs1, hrest⟩; refine ⟨hs1, fun j hj r hr => ?_⟩
            have := hrest j hj r hr; rwa [hfix_low _ j hj r hr] at this
          · rintro ⟨hs1, hrest⟩; refine ⟨hs1, fun j hj r hr => ?_⟩
            rw [hfix_low _ j hj r hr]; exact hrest j hj r hr
        have htop_x : layerAllEq L m (by omega) (ψm x) true ↔ layerAllEq L m (by omega) x true := by
          simp only [layerAllEq]
          exact forall₂_congr fun r hr => by rw [hhighm x m (by omega) le_rfl r hr]
        refine ⟨?_, ?_⟩
        · constructor
          · rintro ⟨hs1, hall⟩
            have hprev : ψm x ⟨s, by dsimp [stairWidth]; omega⟩ = true ∧
                ∀ (j : ℕ) (hj : j < m - 1), layerAllEq L j (by omega) (ψm x) true :=
              hlow_eq.mp ⟨hs1, fun j hj => hall j (by omega)⟩
            have hm_true : layerAllEq L (m - 1) (by omega) (φm (ψm x)) true :=
              hall (m - 1) (by omega)
            have hm_false := hzerom hprev
            obtain ⟨hiff_step, _⟩ := hsuccφ (m - 1) (by omega) (ψm x) hm_false
            have htop : layerAllEq L m (by omega) x true := by
              rw [← htop_x]
              convert hiff_step.mp hm_true using 2; omega
            have hrest_x := hiffm.mp hprev
            intro j hj
            by_cases hjm : j < m
            · exact hrest_x j hjm
            · have : j = m := by omega
              subst this; exact htop
          · intro hall_x
            have hprev := hiffm.mpr (fun j hj => hall_x j (by omega))
            have hlow_φ := hlow_eq.mpr hprev
            have hm_false := hzerom hprev
            obtain ⟨hiff_step, _⟩ := hsuccφ (m - 1) (by omega) (ψm x) hm_false
            have htop_ψ : layerAllEq L (m - 1 + 1) (by omega) (ψm x) true := by
              convert htop_x.mpr (hall_x m (by omega)) using 2; omega
            have hm_true := hiff_step.mpr htop_ψ
            refine ⟨hlow_φ.1, fun j hj => ?_⟩
            by_cases hjm : j < m - 1
            · exact hlow_φ.2 j hjm
            · have : j = m - 1 := by omega
              subst this; exact hm_true
        · rintro ⟨hs1, hall⟩
          have hprev := hlow_eq.mp ⟨hs1, fun j hj => hall j (by omega)⟩
          have hm_false := hzerom hprev
          obtain ⟨_, hzero_step⟩ := hsuccφ (m - 1) (by omega) (ψm x) hm_false
          have hm_true : layerAllEq L (m - 1) (by omega) (φm (ψm x)) true := hall (m - 1) (by omega)
          simp only [Function.comp_apply]
          convert hzero_step hm_true using 2; omega
  -- Now compose staircases `s = 0, 1, ..., k - 1` by induction on `k ≤ L`!
  suffices hcomp : ∀ (k : ℕ) (hk : k ≤ L),
      ∃ Φ : (Fin (stairWidth L) → Bool) → Fin (stairWidth L) → Bool,
        ComputesClassical
          ((List.finRange k).flatMap fun s => singleStaircase L s.val (by omega)) Φ ∧
        (∀ x (a : ℕ) (ha : a < L), k ≤ a →
          Φ x ⟨a, by dsimp [stairWidth]; omega⟩ = x ⟨a, by dsimp [stairWidth]; omega⟩) ∧
        (∀ x, (∀ s : Fin L, x ⟨s.val, by dsimp [stairWidth]; omega⟩ = false) →
          (((∀ (s : ℕ) (hs : s < k), Φ x ⟨s, by dsimp [stairWidth]; omega⟩ = true) ∧
            ∀ (j : ℕ) (hj : j < L - k), layerAllEq L j (by omega) (Φ x) true) ↔
            ∀ (j : ℕ) (hj : j < L), layerAllEq L j hj x true)) by
    obtain ⟨Φ, hCΦ, _, hiff⟩ := hcomp L le_rfl
    refine ⟨Φ, hCΦ, fun x hx0 => ?_⟩
    have h1 := hiff x hx0
    simp only [Nat.sub_self, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, and_true] at h1
    constructor
    · intro h; exact h1.mp (fun s hs => h ⟨s, hs⟩)
    · intro h s; exact h1.mpr h s.val s.isLt
  intro k hk
  induction k with
  | zero =>
    refine ⟨id, computesClassical_nil, fun _ _ _ _ => rfl, fun x _ => ?_⟩
    simp
  | succ k ih =>
    obtain ⟨Φk, hCk, hrestk, hiffk⟩ := ih (by omega)
    obtain ⟨ψk, hCψ, hanck, hiffψ⟩ := hsingle k (by omega)
    have hflat_succ : ((List.finRange (k + 1)).flatMap fun s =>
        singleStaircase L s.val (by omega)) =
        ((List.finRange k).flatMap fun s => singleStaircase L s.val (by omega)) ++
        singleStaircase L k (by omega) := by
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      congr 1; rw [List.flatMap_map]; rfl
    refine ⟨ψk ∘ Φk, by rw [hflat_succ]; exact computesClassical_append hCk hCψ,
      fun x a ha hge => by simp [hanck _ a ha (by omega), hrestk x a ha (by omega)],
      fun x hx0 => ?_⟩
    have hfk : Φk x ⟨k, by dsimp [stairWidth]; omega⟩ = false := by
      rw [hrestk x k (by omega) le_rfl]
      exact hx0 ⟨k, by omega⟩
    have hstep := hiffψ (Φk x) hfk
    rw [← hiffk x hx0]
    simp only [Function.comp_apply]
    constructor
    · rintro ⟨hanc, hlay⟩
      have hprev_anc : ∀ (s : ℕ) (hs : s < k),
          Φk x ⟨s, by dsimp [stairWidth]; omega⟩ = true := fun s hs => by
        have := hanc s (by omega)
        rwa [hanck _ s (by omega) (by omega)] at this
      have hk_true : ψk (Φk x) ⟨k, by dsimp [stairWidth]; omega⟩ = true := hanc k (by omega)
      have hlay_prev := hstep.mp ⟨hk_true, fun j hj => hlay j (by omega)⟩
      exact ⟨hprev_anc, hlay_prev⟩
    · rintro ⟨hprev_anc, hlay_prev⟩
      obtain ⟨hk_true, hlay_next⟩ := hstep.mpr hlay_prev
      refine ⟨fun s hs => ?_, fun j hj => hlay_next j (by omega)⟩
      by_cases hsk : s < k
      · rw [hanck _ s (by omega) (by omega)]; exact hprev_anc s hsk
      · have : s = k := by omega
        subst this; exact hk_true


end Papers.arxiv_2607_28402
