module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Malavolta, Harold Nieuwboer, Akshay
   Ramachandran, Michael Walter, "Robustness of Hidden-Variable Theories and Matrix Scaling",
   arXiv:2609.14519 (v1), https://arxiv.org/abs/2609.14519v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14519.CappedFeasibility
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Transportation Polytope Rounding and Elementary Entropy Continuity

This module formalizes the transportation rounding bound and elementary relative-entropy continuity
estimates from Section 4 of Malavolta, Nieuwboer, Ramachandran, and Walter, *Robustness of
Hidden-Variable Theories and Matrix Scaling* (`arXiv:2609.14519v1`):

1. **Transportation correction (`exists_mem_cappedTransportPolytope_l1Norm_le`)**: Rounding a
   matrix $X \in [0, A]$ into a nonempty capacity-constrained transportation polytope
   $\mathcal{T}(r, s \mid A)$ with $\ell^1$-error controlled by $N$ times the row and column
   marginal discrepancies, proved via $\ell^2$-closest projection, cycle elimination, and
   topological ordering of the induced residual bipartite digraph.
2. **Elementary entropy continuity estimates**: Hölder continuity of $x \mapsto -x \ln x$ on
   $[0, 1]$ (`abs_negMulLog_sub_le`), continuity of $\eta_c(x) = x \ln(x / c)$ in both $x$ and the
   capacity $c$ (`abs_eta_sub_eta_of_same_cap`, `abs_eta_sub_eta_le`), and entrywise relative
   entropy stability (`abs_relEntropy_sub_relEntropy_le`).

## Main declarations

- `Papers.arxiv_2609_14519.exists_mem_cappedTransportPolytope_l1Norm_le`
- `Papers.arxiv_2609_14519.abs_negMulLog_sub_le`
- `Papers.arxiv_2609_14519.eta`, `Papers.arxiv_2609_14519.eta_def`,
  `Papers.arxiv_2609_14519.eta_zero_right`, `Papers.arxiv_2609_14519.eta_self`
- `Papers.arxiv_2609_14519.abs_eta_sub_eta_of_same_cap`,
  `Papers.arxiv_2609_14519.abs_eta_sub_eta_le`,
  `Papers.arxiv_2609_14519.abs_relEntropy_sub_relEntropy_le`

## Source correspondence

- `draft.tex` (`arXiv:2609.14519v1`):
  - `\label{thm:transportation correction}`: `exists_mem_cappedTransportPolytope_l1Norm_le`
  - `\label{lem:elementary estimates}`: `abs_negMulLog_sub_le`, `eta`,
    `abs_eta_sub_eta_of_same_cap`, `abs_eta_sub_eta_le`, `abs_relEntropy_sub_relEntropy_le`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_14519

open Finset Matrix
open scoped BigOperators ComplexOrder

/-! ### Cycle-canceling flow rounding for capped transportation polytopes -/

section TransportationCorrection

private lemma cappedTransportPolytope_eq_inter {N : ℕ} (r s : Fin N → ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) :
    cappedTransportPolytope r s A =
      {P | (∀ j i : Fin N, 0 ≤ P j i) ∧ Matrix.HasMarginals P s r} ∩
        ⋂ j : Fin N, ⋂ i : Fin N, {P | P j i ≤ A j i} := by
  ext P; simp only [mem_cappedTransportPolytope, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Set.mem_iInter]; tauto

private lemma isCompact_cappedTransportPolytope {N : ℕ} (r s : Fin N → ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) : IsCompact (cappedTransportPolytope r s A) := by
  rw [cappedTransportPolytope_eq_inter]
  exact (Matrix.isCompact_setOf_nonneg_hasMarginals s r).inter_right
    (isClosed_iInter fun j ↦ isClosed_iInter fun i ↦ isClosed_le
      (f := fun P : Matrix (Fin N) (Fin N) ℝ ↦ P j i) (g := fun _ ↦ A j i)
      (by fun_prop) continuous_const)

private def corrAdj {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℝ) :
    (Fin N ⊕ Fin N) → (Fin N ⊕ Fin N) → Prop
  | .inl j, .inr i => Z j i < 0
  | .inr i, .inl j => 0 < Z j i
  | _, _ => False

private structure ClosedWalk {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℝ) (m : ℕ) where
  val : Fin (m + 1) → (Fin N ⊕ Fin N)
  closed : val 0 = val (Fin.last m)
  step : ∀ k : Fin m, corrAdj Z (val k.castSucc) (val k.succ)

private lemma exists_min_closedWalk {N : ℕ} {Z : Matrix (Fin N) (Fin N) ℝ}
    (hcyc : ∃ v : Fin N ⊕ Fin N, Relation.TransGen (corrAdj Z) v v) :
    ∃ (m : ℕ) (_ : ClosedWalk Z m),
      1 ≤ m ∧ ∀ (m' : ℕ), 1 ≤ m' → ClosedWalk Z m' → m ≤ m' := by
  classical
  have hex : ∃ m : ℕ, 1 ≤ m ∧ Nonempty (ClosedWalk Z m) := by
    obtain ⟨v, hv⟩ := hcyc
    have hwalk : ∀ {a b : Fin N ⊕ Fin N}, Relation.TransGen (corrAdj Z) a b →
        ∃ (m : ℕ) (w : Fin (m + 1) → (Fin N ⊕ Fin N)),
          1 ≤ m ∧ w 0 = a ∧ w (Fin.last m) = b ∧
          ∀ k : Fin m, corrAdj Z (w k.castSucc) (w k.succ) := by
      intro a b hab
      induction hab with
      | @single b' h =>
        refine ⟨1, ![a, b'], le_rfl, rfl, by simp [Fin.last], fun k ↦ ?_⟩; fin_cases k; exact h
      | @tail b' c' _ hbc ih =>
        obtain ⟨m, w, hm, hw0, hwm, hadj⟩ := ih
        refine ⟨m + 1, Fin.snoc w c', by omega, ?_, by rw [Fin.snoc_last], fun k ↦ ?_⟩
        · simpa [Fin.snoc] using hw0
        · refine Fin.lastCases ?_ ?_ k
          · simpa [Fin.snoc, hwm] using hbc
          · intro j
            rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact hadj j
    obtain ⟨m, w, hm, hw0, hwm, hadj⟩ := hwalk hv
    exact ⟨m, hm, ⟨⟨w, hw0.trans hwm.symm, hadj⟩⟩⟩
  let m₀ := Nat.find hex
  have hm₀ : 1 ≤ m₀ ∧ Nonempty (ClosedWalk Z m₀) := Nat.find_spec hex
  obtain ⟨w₀⟩ := hm₀.2
  exact ⟨m₀, w₀, hm₀.1, fun m' hm' w' ↦ Nat.find_min' hex ⟨hm', ⟨w'⟩⟩⟩

private lemma min_closedWalk_injective {N : ℕ} {Z : Matrix (Fin N) (Fin N) ℝ}
    {m : ℕ} (w : ClosedWalk Z m)
    (hmin : ∀ (m' : ℕ), 1 ≤ m' → ClosedWalk Z m' → m ≤ m')
    {a b : Fin (m + 1)} (hab : a < b) (hba : b.val - a.val < m) :
    w.val a ≠ w.val b := by
  intro heq
  let d := b.val - a.val
  have hd1 : 1 ≤ d := by omega
  let w' : Fin (d + 1) → (Fin N ⊕ Fin N) := fun k ↦ w.val ⟨a.val + k.val, by omega⟩
  have hw'0 : w' 0 = w' (Fin.last d) := by
    have ha : (⟨a.val + (0 : Fin (d + 1)).val, by omega⟩ : Fin (m + 1)) = a := by ext; simp
    have hb : (⟨a.val + (Fin.last d).val, by omega⟩ : Fin (m + 1)) = b := by
      ext; simp [d, Fin.last]; omega
    change w.val ⟨a.val + (0 : Fin (d + 1)).val, _⟩ = w.val ⟨a.val + (Fin.last d).val, _⟩
    rw [ha, hb, heq]
  have hw'adj : ∀ k : Fin d, corrAdj Z (w' k.castSucc) (w' k.succ) := by
    intro k
    have h1 : (⟨a.val + k.castSucc.val, by omega⟩ : Fin (m + 1)) =
        (⟨a.val + k.val, by omega⟩ : Fin m).castSucc := by ext; simp
    have h2 : (⟨a.val + k.succ.val, by omega⟩ : Fin (m + 1)) =
        (⟨a.val + k.val, by omega⟩ : Fin m).succ := by ext; simp; omega
    change corrAdj Z (w.val ⟨a.val + k.castSucc.val, _⟩) (w.val ⟨a.val + k.succ.val, _⟩)
    rw [h1, h2]; exact w.step ⟨a.val + k.val, by omega⟩
  have hle := hmin d hd1 ⟨w', hw'0, hw'adj⟩
  dsimp [d] at hle; omega

private lemma closedWalk_isLeft_iff {N m : ℕ} {Z : Matrix (Fin N) (Fin N) ℝ} (w : ClosedWalk Z m)
    (k : ℕ) (hk : k ≤ m) :
    (w.val ⟨k, Nat.lt_succ_of_le hk⟩).isLeft = true ↔ (Even k ↔ (w.val 0).isLeft = true) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < m := hk
    have hstep : (w.val (⟨k, hk_lt⟩ : Fin m).castSucc).isLeft ≠
        (w.val (⟨k, hk_lt⟩ : Fin m).succ).isLeft := by
      have h := w.step ⟨k, hk_lt⟩
      cases h1 : w.val (⟨k, hk_lt⟩ : Fin m).castSucc <;>
        cases h2 : w.val (⟨k, hk_lt⟩ : Fin m).succ <;> simp_all [corrAdj]
    have hih := ih (le_of_lt hk_lt)
    change (w.val (⟨k, hk_lt⟩ : Fin m).castSucc).isLeft = true ↔ _ at hih
    change (w.val (⟨k, hk_lt⟩ : Fin m).succ).isLeft = true ↔ _
    rw [Nat.even_add_one]
    cases hL : (w.val (⟨k, hk_lt⟩ : Fin m).castSucc).isLeft <;>
      cases hR : (w.val (⟨k, hk_lt⟩ : Fin m).succ).isLeft
    · exact absurd (hL.trans hR.symm) hstep
    · rw [hL] at hih; simp only [Bool.false_eq_true] at hih; tauto
    · rw [hL] at hih; simp only [Bool.false_eq_true]; tauto
    · exact absurd (hL.trans hR.symm) hstep

private lemma exists_simple_cycle_of_transGen {N : ℕ} {Z : Matrix (Fin N) (Fin N) ℝ}
    (hcyc : ∃ v : Fin N ⊕ Fin N, Relation.TransGen (corrAdj Z) v v) :
    ∃ (ℓ : ℕ) (hℓ : 0 < ℓ) (iSeq jSeq : Fin ℓ → Fin N),
      Function.Injective iSeq ∧ Function.Injective jSeq ∧
      (∀ t : Fin ℓ, 0 < Z (jSeq t) (iSeq t)) ∧
      (∀ t : Fin ℓ, Z (jSeq t) (iSeq ⟨(t.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩) < 0) := by
  obtain ⟨m, w, hm1, hmin⟩ := exists_min_closedWalk hcyc
  have hm_even : Even m := by
    have hlast := closedWalk_isLeft_iff w m le_rfl
    change (w.val (Fin.last m)).isLeft = true ↔ _ at hlast
    rw [← w.closed] at hlast; tauto
  obtain ⟨ℓ, hm_eq⟩ := hm_even
  have hm2 : m = 2 * ℓ := by omega
  have hℓ : 0 < ℓ := by omega
  subst hm2
  have hex_right : ∃ w₀ : ClosedWalk Z (2 * ℓ), (w₀.val 0).isLeft = false := by
    cases h0 : (w.val 0).isLeft
    · exact ⟨w, h0⟩
    · let idx : Fin (2 * ℓ + 1) → Fin (2 * ℓ + 1) := fun k ↦
        if hk : k.val < 2 * ℓ then ⟨k.val + 1, by omega⟩ else ⟨1, by omega⟩
      have hidx0 : idx 0 = ⟨1, by omega⟩ := by simp [idx]
      have hidx_last : idx (Fin.last (2 * ℓ)) = ⟨1, by omega⟩ := by simp [idx, Fin.last]
      refine ⟨⟨fun k ↦ w.val (idx k), by rw [hidx0, hidx_last], fun k ↦ ?_⟩, ?_⟩
      · by_cases hk1 : k.val + 1 < 2 * ℓ
        · have ha : idx k.castSucc = ⟨k.val + 1, by omega⟩ := by simp [idx]
          have hb : idx k.succ = ⟨k.val + 2, by omega⟩ := by simp [idx, hk1]
          rw [ha, hb]; exact w.step ⟨k.val + 1, hk1⟩
        · have ha : idx k.castSucc = Fin.last (2 * ℓ) := by
            have hlt : (k.castSucc).val < 2 * ℓ := k.isLt
            simp only [idx, hlt, ↓reduceDIte]; ext; simp [Fin.last]; omega
          have hb : idx k.succ = (⟨0, by omega⟩ : Fin (2 * ℓ)).succ := by
            have hnlt : ¬ (k.succ).val < 2 * ℓ := by simp; omega
            simp only [idx, hnlt, ↓reduceDIte]; rfl
          rw [ha, hb, ← w.closed]; exact w.step ⟨0, by omega⟩
      · change (w.val (idx 0)).isLeft = false
        rw [hidx0]
        have hstep : corrAdj Z (w.val 0) (w.val ⟨1, by omega⟩) := w.step ⟨0, by omega⟩
        cases hw0 : w.val 0 with
        | inl _ =>
          cases hw1 : w.val ⟨1, by omega⟩ with
          | inl _ => rw [hw0, hw1] at hstep; exact False.elim hstep
          | inr _ => rfl
        | inr _ => rw [hw0] at h0; cases h0
  obtain ⟨w₀, hw₀_right⟩ := hex_right
  have hw₀_par : ∀ (k : ℕ) (hk : k ≤ 2 * ℓ),
      (w₀.val ⟨k, Nat.lt_succ_of_le hk⟩).isLeft = true ↔ Odd k := by
    intro k hk
    have h := closedWalk_isLeft_iff w₀ k hk
    rw [hw₀_right, ← Nat.not_odd_iff_even] at h
    simpa using h
  have hN : 0 < N := by
    obtain ⟨j | i, _⟩ := hcyc
    · exact j.pos
    · exact i.pos
  let iSeq : Fin ℓ → Fin N := fun t ↦ match w₀.val ⟨2 * t.val, by omega⟩ with
    | .inr i => i | .inl _ => ⟨0, hN⟩
  let jSeq : Fin ℓ → Fin N := fun t ↦ match w₀.val ⟨2 * t.val + 1, by omega⟩ with
    | .inl j => j | .inr _ => ⟨0, hN⟩
  have hi_eq : ∀ t : Fin ℓ, w₀.val ⟨2 * t.val, by omega⟩ = .inr (iSeq t) := by
    intro t; have hp := (hw₀_par (2 * t.val) (by omega)).not.mpr
      (Nat.not_odd_iff_even.mpr (even_two_mul t.val))
    cases hv : w₀.val ⟨2 * t.val, by omega⟩ with
    | inl _ => simp [hv] at hp
    | inr i => simp [iSeq, hv]
  have hj_eq : ∀ t : Fin ℓ, w₀.val ⟨2 * t.val + 1, by omega⟩ = .inl (jSeq t) := by
    intro t; have hp := (hw₀_par (2 * t.val + 1) (by omega)).mpr ⟨t.val, rfl⟩
    cases hv : w₀.val ⟨2 * t.val + 1, by omega⟩ with
    | inl j => simp [jSeq, hv]
    | inr _ => simp [hv] at hp
  refine ⟨ℓ, hℓ, iSeq, jSeq, ?_, ?_, ?_, ?_⟩
  · intro t₁ t₂ h; by_contra hne
    have hval : t₁.val ≠ t₂.val := Fin.val_ne_of_ne hne
    have hw_eq : w₀.val ⟨2 * t₁.val, by omega⟩ = w₀.val ⟨2 * t₂.val, by omega⟩ := by
      rw [hi_eq, hi_eq, h]
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · exact min_closedWalk_injective w₀ hmin (a := ⟨2 * t₁.val, by omega⟩)
        (b := ⟨2 * t₂.val, by omega⟩) (Fin.mk_lt_mk.mpr (by omega)) (by dsimp; omega) hw_eq
    · exact min_closedWalk_injective w₀ hmin (a := ⟨2 * t₂.val, by omega⟩)
        (b := ⟨2 * t₁.val, by omega⟩) (Fin.mk_lt_mk.mpr (by omega)) (by dsimp; omega) hw_eq.symm
  · intro t₁ t₂ h; by_contra hne
    have hval : t₁.val ≠ t₂.val := Fin.val_ne_of_ne hne
    have hw_eq : w₀.val ⟨2 * t₁.val + 1, by omega⟩ = w₀.val ⟨2 * t₂.val + 1, by omega⟩ := by
      rw [hj_eq, hj_eq, h]
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · exact min_closedWalk_injective w₀ hmin (a := ⟨2 * t₁.val + 1, by omega⟩)
        (b := ⟨2 * t₂.val + 1, by omega⟩) (Fin.mk_lt_mk.mpr (by omega)) (by dsimp; omega) hw_eq
    · exact min_closedWalk_injective w₀ hmin (a := ⟨2 * t₂.val + 1, by omega⟩)
        (b := ⟨2 * t₁.val + 1, by omega⟩) (Fin.mk_lt_mk.mpr (by omega)) (by dsimp; omega)
        hw_eq.symm
  · intro t; have hadj := w₀.step ⟨2 * t.val, by omega⟩
    change corrAdj Z (w₀.val ⟨2 * t.val, _⟩) (w₀.val ⟨2 * t.val + 1, _⟩) at hadj
    rw [hi_eq, hj_eq] at hadj; exact hadj
  · intro t; have hadj := w₀.step ⟨2 * t.val + 1, by omega⟩
    have hb : w₀.val (⟨2 * t.val + 1, by omega⟩ : Fin (2 * ℓ)).succ =
        .inr (iSeq ⟨(t.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩) := by
      by_cases ht : t.val + 1 < ℓ
      · have heq : (⟨2 * t.val + 1, by omega⟩ : Fin (2 * ℓ)).succ =
            ⟨2 * ((⟨(t.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩ : Fin ℓ).val), by omega⟩ := by
          ext; simp [Nat.mod_eq_of_lt ht]; omega
        rw [heq, hi_eq]
      · have hmod : (t.val + 1) % ℓ = 0 := by
          rw [show t.val + 1 = ℓ by omega, Nat.mod_self]
        have heq : (⟨2 * t.val + 1, by omega⟩ : Fin (2 * ℓ)).succ = Fin.last (2 * ℓ) := by
          ext; simp [Fin.last]; omega
        rw [heq, ← w₀.closed]
        have hz : (0 : Fin (2 * ℓ + 1)) =
            ⟨2 * ((⟨(t.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩ : Fin ℓ).val), by omega⟩ := by
          ext; simp [hmod]
        rw [hz, hi_eq]
    change corrAdj Z (w₀.val ⟨2 * t.val + 1, _⟩) _ at hadj
    rw [hj_eq, hb] at hadj; exact hadj

private lemma corrAdj_acyclic_of_isMinOn {N : ℕ} {r s : Fin N → ℝ}
    {A X Y : Matrix (Fin N) (Fin N) ℝ} (hY : Y ∈ cappedTransportPolytope r s A)
    (hX0 : ∀ j i : Fin N, 0 ≤ X j i) (hXA : ∀ j i : Fin N, X j i ≤ A j i)
    (hmin : IsMinOn (fun M ↦ ∑ j : Fin N, ∑ i : Fin N, (M j i - X j i) ^ 2)
      (cappedTransportPolytope r s A) Y) :
    ∀ v : Fin N ⊕ Fin N, ¬ Relation.TransGen (corrAdj (Y - X)) v v := by
  classical
  intro v hv
  obtain ⟨ℓ, hℓ, iSeq, jSeq, _, hj_inj, hpos, hneg⟩ := exists_simple_cycle_of_transGen ⟨v, hv⟩
  let iNext : Fin ℓ → Fin N := fun t ↦ iSeq ⟨(t.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩
  let Δ : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun j i ↦
    ∑ t : Fin ℓ, ((if j = jSeq t ∧ i = iSeq t then (1 : ℝ) else 0) -
      (if j = jSeq t ∧ i = iNext t then (1 : ℝ) else 0))
  have hΔ_row : ∀ j : Fin N, ∑ i : Fin N, Δ j i = 0 := by
    intro j; simp only [Δ, Matrix.of_apply]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [Finset.sum_sub_distrib]
    have hs1 : ∑ i : Fin N, (if j = jSeq t ∧ i = iSeq t then (1 : ℝ) else 0) =
        if j = jSeq t then 1 else 0 := by by_cases hj : j = jSeq t <;> simp [hj]
    have hs2 : ∑ i : Fin N, (if j = jSeq t ∧ i = iNext t then (1 : ℝ) else 0) =
        if j = jSeq t then 1 else 0 := by by_cases hj : j = jSeq t <;> simp [hj]
    rw [hs1, hs2, sub_self]
  have hΔ_col : ∀ i : Fin N, ∑ j : Fin N, Δ j i = 0 := by
    intro i; simp only [Δ, Matrix.of_apply]; rw [Finset.sum_comm]
    simp_rw [Finset.sum_sub_distrib]
    have hs1 : ∑ t : Fin ℓ, ∑ j : Fin N, (if j = jSeq t ∧ i = iSeq t then (1 : ℝ) else 0) =
        ∑ t : Fin ℓ, (if i = iSeq t then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun t _ ↦ by by_cases hi : i = iSeq t <;> simp [hi]
    have hs2 : ∑ t : Fin ℓ, ∑ j : Fin N, (if j = jSeq t ∧ i = iNext t then (1 : ℝ) else 0) =
        ∑ t : Fin ℓ, (if i = iNext t then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun t _ ↦ by by_cases hi : i = iNext t <;> simp [hi]
    rw [hs1, hs2, sub_eq_zero]
    let succMod : Fin ℓ → Fin ℓ := fun t ↦
      if ht : t.val + 1 < ℓ then ⟨t.val + 1, ht⟩ else ⟨0, hℓ⟩
    have hnext_eq : ∀ t : Fin ℓ, iNext t = iSeq (succMod t) := by
      intro t; dsimp [iNext, succMod]; congr 1; ext
      by_cases ht : t.val + 1 < ℓ
      · simp [ht, Nat.mod_eq_of_lt ht]
      · simp [show t.val + 1 = ℓ by omega]
    simp_rw [hnext_eq]
    refine (Finset.sum_bij (fun t _ ↦ succMod t) (fun _ _ ↦ Finset.mem_univ _)
      ?_ ?_ (fun _ _ ↦ rfl)).symm
    · intro t₁ _ t₂ _ h
      dsimp [succMod] at h; split_ifs at h <;> simp only [Fin.mk.injEq] at h <;> ext <;> omega
    · intro s _; by_cases hs0 : s.val = 0
      · refine ⟨⟨ℓ - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        ext; dsimp [succMod]; split_ifs <;> simp [hs0]; omega
      · refine ⟨⟨s.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        ext; dsimp [succMod]; split_ifs <;> simp <;> omega
  have hΔ_cases : ∀ j i : Fin N,
      (Δ j i = 1 ∧ 0 < (Y - X) j i) ∨ (Δ j i = -1 ∧ (Y - X) j i < 0) ∨ Δ j i = 0 := by
    intro j i
    by_cases h1 : ∃ t : Fin ℓ, j = jSeq t ∧ i = iSeq t
    · obtain ⟨t₀, rfl, rfl⟩ := h1; left; refine ⟨?_, hpos t₀⟩
      simp only [Δ, Matrix.of_apply]
      have hnone : ∀ t : Fin ℓ, ¬ (jSeq t₀ = jSeq t ∧ iSeq t₀ = iNext t) := by
        rintro t ⟨hj, hi⟩; have hZ1 := hpos t₀; have hZ2 := hneg t
        change 0 < (Y - X) (jSeq t₀) (iSeq t₀) at hZ1
        change (Y - X) (jSeq t) (iNext t) < 0 at hZ2
        rw [← hj, ← hi] at hZ2; linarith
      simp only [hnone, ↓reduceIte, sub_zero]
      rw [Finset.sum_eq_single t₀]
      · simp
      · intro t _ hne
        simp [show ¬ (jSeq t₀ = jSeq t ∧ iSeq t₀ = iSeq t) from
          fun ⟨hj, _⟩ ↦ hne (hj_inj hj).symm]
      · intro hmem; exact absurd (Finset.mem_univ t₀) hmem
    · by_cases h2 : ∃ t : Fin ℓ, j = jSeq t ∧ i = iNext t
      · obtain ⟨t₀, rfl, rfl⟩ := h2; right; left; refine ⟨?_, hneg t₀⟩
        simp only [Δ, Matrix.of_apply]
        have hnone1 : ∀ t : Fin ℓ, ¬ (jSeq t₀ = jSeq t ∧ iNext t₀ = iSeq t) :=
          fun t h ↦ h1 ⟨t, h⟩
        simp only [hnone1, ↓reduceIte, zero_sub]
        rw [Finset.sum_eq_single t₀]
        · simp
        · intro t _ hne
          simp [show ¬ (jSeq t₀ = jSeq t ∧ iNext t₀ = iNext t) from
            fun ⟨hj, _⟩ ↦ hne (hj_inj hj).symm]
        · intro hmem; exact absurd (Finset.mem_univ t₀) hmem
      · right; right; simp only [Δ, Matrix.of_apply]
        have hnone1 : ∀ t : Fin ℓ, ¬ (j = jSeq t ∧ i = iSeq t) := fun t h ↦ h1 ⟨t, h⟩
        have hnone2 : ∀ t : Fin ℓ, ¬ (j = jSeq t ∧ i = iNext t) := fun t h ↦ h2 ⟨t, h⟩
        simp [hnone1, hnone2]
  let S : Finset ℝ :=
    (Finset.univ.image fun t : Fin ℓ ↦ (Y - X) (jSeq t) (iSeq t)) ∪
    (Finset.univ.image fun t : Fin ℓ ↦ -(Y - X) (jSeq t) (iNext t))
  have hS_ne : S.Nonempty := ⟨(Y - X) (jSeq ⟨0, hℓ⟩) (iSeq ⟨0, hℓ⟩),
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  have hS_pos : ∀ x ∈ S, 0 < x := by
    intro x hx; rcases Finset.mem_union.mp hx with hx1 | hx2
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx1; exact hpos t
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx2; linarith [hneg t]
  have hmin_pos : 0 < S.min' hS_ne := hS_pos _ (Finset.min'_mem S hS_ne)
  let ε : ℝ := (1 / 2 : ℝ) * S.min' hS_ne
  have hε_pos : 0 < ε := mul_pos (by norm_num) hmin_pos
  have hε_lt_pos : ∀ t : Fin ℓ, ε < (Y - X) (jSeq t) (iSeq t) := by
    intro t
    have hle : S.min' hS_ne ≤ (Y - X) (jSeq t) (iSeq t) := Finset.min'_le S _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ t)))
    dsimp only [ε]; linarith
  have hε_lt_neg : ∀ t : Fin ℓ, ε < -(Y - X) (jSeq t) (iNext t) := by
    intro t
    have hle : S.min' hS_ne ≤ -(Y - X) (jSeq t) (iNext t) := Finset.min'_le S _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ t)))
    dsimp only [ε]; linarith
  have hΔ1_lt : ∀ j i : Fin N, Δ j i = 1 → ε < (Y - X) j i := by
    intro j i hΔ1
    by_cases h1 : ∃ t : Fin ℓ, j = jSeq t ∧ i = iSeq t
    · obtain ⟨t, rfl, rfl⟩ := h1; exact hε_lt_pos t
    · exfalso; have hnone1 : ∀ t : Fin ℓ, ¬ (j = jSeq t ∧ i = iSeq t) := fun t h ↦ h1 ⟨t, h⟩
      have hΔ_le : Δ j i ≤ 0 := by
        simp only [Δ, Matrix.of_apply, hnone1, ↓reduceIte, zero_sub]
        exact Finset.sum_nonpos fun t _ ↦ by split_ifs <;> norm_num
      linarith
  have hΔm1_lt : ∀ j i : Fin N, Δ j i = -1 → ε < -(Y - X) j i := by
    intro j i hΔm1
    by_cases h2 : ∃ t : Fin ℓ, j = jSeq t ∧ i = iNext t
    · obtain ⟨t, rfl, rfl⟩ := h2; exact hε_lt_neg t
    · exfalso; have hnone2 : ∀ t : Fin ℓ, ¬ (j = jSeq t ∧ i = iNext t) := fun t h ↦ h2 ⟨t, h⟩
      have hΔ_ge : 0 ≤ Δ j i := by
        simp only [Δ, Matrix.of_apply, hnone2, ↓reduceIte, sub_zero]
        exact Finset.sum_nonneg fun t _ ↦ by split_ifs <;> norm_num
      linarith
  let Y' : Matrix (Fin N) (Fin N) ℝ := Y - ε • Δ
  have hY'_mem : Y' ∈ cappedTransportPolytope r s A := by
    rw [mem_cappedTransportPolytope, Matrix.hasMarginals_def] at hY ⊢
    refine ⟨fun j i ↦ ?_, ⟨fun j ↦ ?_, fun i ↦ ?_⟩, fun j i ↦ ?_⟩
    · simp only [Y', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      rcases hΔ_cases j i with ⟨hΔ1, _⟩ | ⟨hΔm1, _⟩ | hΔ0
      · have hlt := hΔ1_lt j i hΔ1; simp only [Matrix.sub_apply] at hlt
        rw [hΔ1]; linarith [hX0 j i]
      · rw [hΔm1]; linarith [hY.1 j i]
      · rw [hΔ0]; linarith [hY.1 j i]
    · simp only [Y', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hΔ_row j, mul_zero, sub_zero]; exact hY.2.1.1 j
    · simp only [Y', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hΔ_col i, mul_zero, sub_zero]; exact hY.2.1.2 i
    · simp only [Y', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      rcases hΔ_cases j i with ⟨hΔ1, _⟩ | ⟨hΔm1, _⟩ | hΔ0
      · rw [hΔ1]; linarith [hY.2.2 j i]
      · have hlt := hΔm1_lt j i hΔm1; simp only [Matrix.sub_apply] at hlt
        rw [hΔm1]; linarith [hXA j i]
      · rw [hΔ0]; linarith [hY.2.2 j i]
  have hsq_le : ∀ j i : Fin N, (Y' j i - X j i) ^ 2 ≤ (Y j i - X j i) ^ 2 := by
    intro j i; simp only [Y', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rcases hΔ_cases j i with ⟨hΔ1, _⟩ | ⟨hΔm1, _⟩ | hΔ0
    · have hlt := hΔ1_lt j i hΔ1; simp only [Matrix.sub_apply] at hlt
      rw [hΔ1, mul_one]
      have hid : (Y j i - X j i) ^ 2 - (Y j i - ε - X j i) ^ 2 =
          ε * (2 * (Y j i - X j i) - ε) := by ring
      have hpos_prod := mul_pos hε_pos (show 0 < 2 * (Y j i - X j i) - ε by linarith)
      linarith
    · have hlt := hΔm1_lt j i hΔm1; simp only [Matrix.sub_apply] at hlt
      rw [hΔm1, mul_neg_one]
      have hid : (Y j i - X j i) ^ 2 - (Y j i - -ε - X j i) ^ 2 =
          ε * (-2 * (Y j i - X j i) - ε) := by ring
      have hpos_prod := mul_pos hε_pos (show 0 < -2 * (Y j i - X j i) - ε by linarith)
      linarith
    · rw [hΔ0]; simp
  let t₀ : Fin ℓ := ⟨0, hℓ⟩
  have hsq_lt : (Y' (jSeq t₀) (iSeq t₀) - X (jSeq t₀) (iSeq t₀)) ^ 2 <
      (Y (jSeq t₀) (iSeq t₀) - X (jSeq t₀) (iSeq t₀)) ^ 2 := by
    have hΔ1 : Δ (jSeq t₀) (iSeq t₀) = 1 := by
      rcases hΔ_cases (jSeq t₀) (iSeq t₀) with ⟨h, _⟩ | ⟨_, hZ⟩ | h0
      · exact h
      · linarith [hpos t₀]
      · exfalso
        have hnone : ∀ t : Fin ℓ, ¬ (jSeq t₀ = jSeq t ∧ iSeq t₀ = iNext t) := by
          rintro t ⟨hj, hi⟩; have h1 := hpos t₀; have h2 := hneg t
          change (Y - X) (jSeq t) (iNext t) < 0 at h2; rw [← hj, ← hi] at h2; linarith
        simp only [Δ, Matrix.of_apply, hnone, ↓reduceIte, sub_zero] at h0
        have hpos_sum : 0 < ∑ t : Fin ℓ,
            (if jSeq t₀ = jSeq t ∧ iSeq t₀ = iSeq t then (1 : ℝ) else 0) :=
          lt_of_lt_of_le (by simp) (Finset.single_le_sum (f := fun t : Fin ℓ ↦
            if jSeq t₀ = jSeq t ∧ iSeq t₀ = iSeq t then (1 : ℝ) else 0)
            (fun _ _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ t₀))
        linarith
    have hlt := hε_lt_pos t₀
    simp only [Y', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hΔ1, mul_one]
    simp only [Matrix.sub_apply] at hlt
    have hid : (Y (jSeq t₀) (iSeq t₀) - X (jSeq t₀) (iSeq t₀)) ^ 2 -
        (Y (jSeq t₀) (iSeq t₀) - ε - X (jSeq t₀) (iSeq t₀)) ^ 2 =
        ε * (2 * (Y (jSeq t₀) (iSeq t₀) - X (jSeq t₀) (iSeq t₀)) - ε) := by ring
    have hpos_prod := mul_pos hε_pos
      (show 0 < 2 * (Y (jSeq t₀) (iSeq t₀) - X (jSeq t₀) (iSeq t₀)) - ε by linarith)
    linarith
  have hdist_lt : (∑ j : Fin N, ∑ i : Fin N, (Y' j i - X j i) ^ 2) <
      ∑ j : Fin N, ∑ i : Fin N, (Y j i - X j i) ^ 2 :=
    Finset.sum_lt_sum (fun j _ ↦ Finset.sum_le_sum fun i _ ↦ hsq_le j i)
      ⟨jSeq t₀, Finset.mem_univ _, Finset.sum_lt_sum (fun i _ ↦ hsq_le (jSeq t₀) i)
        ⟨iSeq t₀, Finset.mem_univ _, hsq_lt⟩⟩
  exact not_lt_of_ge (isMinOn_iff.mp hmin Y' hY'_mem) hdist_lt

private noncomputable def corrFlow {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℝ) :
    (Fin N ⊕ Fin N) → (Fin N ⊕ Fin N) → ℝ
  | .inl j, .inr i => if Z j i < 0 then |Z j i| else 0
  | .inr i, .inl j => if 0 < Z j i then |Z j i| else 0
  | _, _ => 0

private lemma corrFlow_nonneg {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℝ)
    (u w : Fin N ⊕ Fin N) : 0 ≤ corrFlow Z u w := by
  cases u <;> cases w <;> simp only [corrFlow]
  · exact le_rfl
  · split_ifs <;> positivity
  · split_ifs <;> positivity
  · exact le_rfl

private lemma corrAdj_of_corrFlow_ne_zero {N : ℕ} {Z : Matrix (Fin N) (Fin N) ℝ}
    {u w : Fin N ⊕ Fin N} (h : corrFlow Z u w ≠ 0) : corrAdj Z u w := by
  cases u <;> cases w <;> simp_all [corrFlow, corrAdj]

/-- Rounding bound for a nonempty capacity-constrained transportation polytope $\mathcal{T}(r, s
\mid A)$: every matrix $X \in [0, A]$ admits $Y \in \mathcal{T}(r, s \mid A)$ whose entrywise
$\ell^1$-distance to $X$ is at most $N$ times the sum of row and column marginal errors. -/
theorem exists_mem_cappedTransportPolytope_l1Norm_le {N : ℕ}
    {r s : Fin N → ℝ} {A X : Matrix (Fin N) (Fin N) ℝ}
    (hne : (cappedTransportPolytope r s A).Nonempty)
    (hX0 : ∀ j i : Fin N, 0 ≤ X j i)
    (hXA : ∀ j i : Fin N, X j i ≤ A j i) :
    ∃ Y ∈ cappedTransportPolytope r s A,
      l1Norm (Y - X) ≤ (N : ℝ) *
        ((∑ i : Fin N, |∑ j : Fin N, X j i - r i|) +
         (∑ j : Fin N, |∑ i : Fin N, X j i - s j|)) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain ⟨Y, hY⟩ := hne; exact ⟨Y, hY, by simp [l1Norm_def]⟩
  have hcont : Continuous (fun M : Matrix (Fin N) (Fin N) ℝ ↦
      ∑ j : Fin N, ∑ i : Fin N, (M j i - X j i) ^ 2) := by fun_prop
  obtain ⟨Y, hY, hmin⟩ := (isCompact_cappedTransportPolytope r s A).exists_isMinOn hne
    hcont.continuousOn
  refine ⟨Y, hY, ?_⟩
  let Z : Matrix (Fin N) (Fin N) ℝ := Y - X
  have hacyc : ∀ v : Fin N ⊕ Fin N, ¬ Relation.TransGen (corrAdj Z) v v :=
    corrAdj_acyclic_of_isMinOn hY hX0 hXA hmin
  let ord : (Fin N ⊕ Fin N) → ℕ := fun v ↦
    (Finset.univ.filter fun u : Fin N ⊕ Fin N ↦ Relation.TransGen (corrAdj Z) u v).card
  have hord_lt : ∀ {u w : Fin N ⊕ Fin N}, corrAdj Z u w → ord u < ord w := by
    intro u w hadj
    refine Finset.card_lt_card ⟨fun x hx ↦ ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact Relation.TransGen.tail hx hadj
    · intro hsub
      have hu_mem : u ∈ Finset.univ.filter fun x ↦ Relation.TransGen (corrAdj Z) x w := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Relation.TransGen.single hadj
      have hu_self := hsub hu_mem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu_self
      exact hacyc u hu_self
  have hord_le : ∀ v : Fin N ⊕ Fin N, ord v ≤ 2 * N - 1 := by
    intro v
    have hsub : (Finset.univ.filter fun u : Fin N ⊕ Fin N ↦
        Relation.TransGen (corrAdj Z) u v) ⊆ Finset.univ.erase v := by
      intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ u⟩; rintro rfl; exact hacyc u hu
    have hcard : (Finset.univ.filter fun u : Fin N ⊕ Fin N ↦
        Relation.TransGen (corrAdj Z) u v).card ≤ (Finset.univ.erase v).card :=
      Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
      Fintype.card_sum, Fintype.card_fin] at hcard
    dsimp [ord]; omega
  have hl1_eq : l1Norm Z = ∑ u : Fin N ⊕ Fin N, ∑ w : Fin N ⊕ Fin N, corrFlow Z u w := by
    simp only [l1Norm_def, Fintype.sum_sum_type, corrFlow, Finset.sum_const_zero,
      add_zero, zero_add]
    rw [Finset.sum_comm (f := fun i j ↦ if 0 < Z j i then |Z j i| else 0),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases lt_trichotomy (Z j i) 0 with hlt | heq | hgt
    · simp [hlt, not_lt.mpr hlt.le]
    · simp [heq]
    · simp [hgt, not_lt.mpr hgt.le]
  let δ : (Fin N ⊕ Fin N) → ℝ := fun v ↦
    (∑ u : Fin N ⊕ Fin N, corrFlow Z u v) - (∑ w : Fin N ⊕ Fin N, corrFlow Z v w)
  have hsum_δ : ∑ v : Fin N ⊕ Fin N, δ v = 0 := by
    simp only [δ, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun v u ↦ corrFlow Z u v), sub_self]
  have hl1_le_ord : l1Norm Z ≤ ∑ v : Fin N ⊕ Fin N, (ord v : ℝ) * δ v := by
    rw [hl1_eq]
    have hstep : ∑ u : Fin N ⊕ Fin N, ∑ w : Fin N ⊕ Fin N, corrFlow Z u w ≤
        ∑ u : Fin N ⊕ Fin N, ∑ w : Fin N ⊕ Fin N,
          ((ord w : ℝ) - (ord u : ℝ)) * corrFlow Z u w := by
      refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun w _ ↦ ?_
      by_cases hf : corrFlow Z u w = 0
      · simp [hf]
      · have hord1 : (1 : ℝ) ≤ (ord w : ℝ) - (ord u : ℝ) := by
          have hcast : ((ord u + 1 : ℕ) : ℝ) ≤ (ord w : ℝ) :=
            Nat.cast_le.mpr (hord_lt (corrAdj_of_corrFlow_ne_zero hf))
          push_cast at hcast; linarith
        nlinarith [corrFlow_nonneg Z u w]
    refine hstep.trans_eq ?_
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun u w ↦ (ord w : ℝ) * corrFlow Z u w)]
    simp_rw [← Finset.mul_sum, δ, mul_sub, Finset.sum_sub_distrib]
  let c : ℝ := (N : ℝ) - 1 / 2
  have hord_shift : ∑ v : Fin N ⊕ Fin N, (ord v : ℝ) * δ v =
      ∑ v : Fin N ⊕ Fin N, ((ord v : ℝ) - c) * δ v := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_δ, mul_zero, sub_zero]
  have hcoeff_le : ∀ v : Fin N ⊕ Fin N, |(ord v : ℝ) - c| ≤ (N : ℝ) := by
    intro v
    have hle : (ord v : ℝ) ≤ 2 * (N : ℝ) - 1 := by
      have hcast : (ord v : ℝ) ≤ ((2 * N - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (hord_le v)
      have hsub : ((2 * N - 1 : ℕ) : ℝ) = 2 * (N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      linarith
    have h0 : (0 : ℝ) ≤ (ord v : ℝ) := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> dsimp [c] <;> linarith
  have hsign (x : ℝ) : (if 0 < x then |x| else 0) - (if x < 0 then |x| else 0) = x := by
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · simp [hlt, not_lt.mpr hlt.le, abs_of_neg hlt]
    · simp
    · simp [hgt, not_lt.mpr hgt.le, abs_of_pos hgt]
  have hsum_abs_δ : ∑ v : Fin N ⊕ Fin N, |δ v| =
      (∑ i : Fin N, |∑ j : Fin N, X j i - r i|) +
      (∑ j : Fin N, |∑ i : Fin N, X j i - s j|) := by
    obtain ⟨_, hmarg, _⟩ := mem_cappedTransportPolytope.mp hY
    obtain ⟨hrow, hcol⟩ := (Matrix.hasMarginals_def _ _ _).mp hmarg
    rw [Fintype.sum_sum_type, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hδi : δ (.inr i) = -(∑ j : Fin N, Z j i) := by
        simp only [δ, Fintype.sum_sum_type, corrFlow, Finset.sum_const_zero, add_zero,
          ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by linarith [hsign (Z j i)]
      rw [hδi, abs_neg]
      have hsumZ : ∑ j : Fin N, Z j i = -(∑ j : Fin N, X j i - r i) := by
        simp only [Z, Matrix.sub_apply, Finset.sum_sub_distrib, hcol i]; ring
      rw [hsumZ, abs_neg]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hδj : δ (.inl j) = ∑ i : Fin N, Z j i := by
        simp only [δ, Fintype.sum_sum_type, corrFlow, Finset.sum_const_zero, zero_add,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ hsign (Z j i)
      rw [hδj]
      have hsumZ : ∑ i : Fin N, Z j i = -(∑ i : Fin N, X j i - s j) := by
        simp only [Z, Matrix.sub_apply, Finset.sum_sub_distrib, hrow j]; ring
      rw [hsumZ, abs_neg]
  calc l1Norm (Y - X)
      ≤ ∑ v : Fin N ⊕ Fin N, ((ord v : ℝ) - c) * δ v := hord_shift ▸ hl1_le_ord
    _ ≤ ∑ v : Fin N ⊕ Fin N, |((ord v : ℝ) - c) * δ v| :=
        Finset.sum_le_sum fun v _ ↦ le_abs_self _
    _ ≤ ∑ v : Fin N ⊕ Fin N, (N : ℝ) * |δ v| :=
        Finset.sum_le_sum fun v _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hcoeff_le v) (abs_nonneg _)
    _ = (N : ℝ) * ∑ v : Fin N ⊕ Fin N, |δ v| := by rw [← Finset.mul_sum]
    _ = (N : ℝ) *
          ((∑ i : Fin N, |∑ j : Fin N, X j i - r i|) +
           (∑ j : Fin N, |∑ i : Fin N, X j i - s j|)) := by rw [hsum_abs_δ]

end TransportationCorrection

/-! ### Elementary entropy and relative-entropy continuity estimates -/

section ElementaryEstimates

private lemma negMulLog_le_two_div_exp_mul_sqrt {t : ℝ} (ht0 : 0 ≤ t) :
    Real.negMulLog t ≤ (2 / Real.exp 1) * Real.sqrt t := by
  rcases ht0.eq_or_lt with rfl | ht_pos
  · simp
  let s : ℝ := Real.sqrt t
  have hs_pos : 0 < s := Real.sqrt_pos.mpr ht_pos
  have hts : t = s ^ 2 := (Real.sq_sqrt ht0).symm
  have hlog : Real.log ((s * Real.exp 1)⁻¹) ≤ (s * Real.exp 1)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos hs_pos (Real.exp_pos 1)))
  rw [Real.log_inv, Real.log_mul hs_pos.ne' (Real.exp_ne_zero 1), Real.log_exp] at hlog
  have hneglog : -Real.log s ≤ (Real.exp 1)⁻¹ * s⁻¹ := by rw [mul_inv, mul_comm] at hlog; linarith
  have hmul := mul_le_mul_of_nonneg_left hneglog (show 0 ≤ 2 * s ^ 2 by positivity)
  have hsimp1 : 2 * s ^ 2 * -Real.log s = Real.negMulLog t := by
    simp only [hts, Real.negMulLog_def, Real.log_pow]; push_cast; ring
  have hsimp2 : 2 * s ^ 2 * ((Real.exp 1)⁻¹ * s⁻¹) = (2 / Real.exp 1) * s := by
    field_simp [hs_pos.ne', Real.exp_ne_zero 1]
  linarith

private lemma negMulLog_le_inv_exp {y : ℝ} (hy0 : 0 ≤ y) :
    Real.negMulLog y ≤ (Real.exp 1)⁻¹ := by
  rcases hy0.eq_or_lt with rfl | hy_pos
  · simp only [Real.negMulLog_zero]; positivity
  have hlog : Real.log ((y * Real.exp 1)⁻¹) ≤ (y * Real.exp 1)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos hy_pos (Real.exp_pos 1)))
  rw [Real.log_inv, Real.log_mul hy_pos.ne' (Real.exp_ne_zero 1), Real.log_exp] at hlog
  have hneglog : -Real.log y ≤ (Real.exp 1)⁻¹ * y⁻¹ := by rw [mul_inv, mul_comm] at hlog; linarith
  have hmul := mul_le_mul_of_nonneg_left hneglog hy0
  rw [show y * -Real.log y = Real.negMulLog y by simp [Real.negMulLog_def],
    show y * ((Real.exp 1)⁻¹ * y⁻¹) = (Real.exp 1)⁻¹ by field_simp [hy_pos.ne']] at hmul
  exact hmul

/-- Hölder continuity of $x \mapsto -x \ln x$ on $[0, 1]$ with exponent $1/2$ and constant
$2 / e$. -/
theorem abs_negMulLog_sub_le {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |Real.negMulLog x - Real.negMulLog y| ≤ (2 / Real.exp 1) * Real.sqrt |x - y| := by
  wlog hyx : y ≤ x generalizing x y
  · rw [abs_sub_comm (Real.negMulLog x), abs_sub_comm x y]
    exact this hy0 hy1 hx0 hx1 (le_of_not_ge hyx)
  rcases hyx.eq_or_lt with rfl | hyx_lt
  · simp
  have hx_pos : 0 < x := lt_of_le_of_lt hy0 hyx_lt
  have hd_pos : 0 < x - y := sub_pos.mpr hyx_lt
  rw [abs_of_pos hd_pos, abs_le]
  refine ⟨?_, ?_⟩
  · have h1 : Real.negMulLog y - Real.negMulLog x ≤ x - y := by
      have htan := Real.mul_log_sub_mul_log_ge hx_pos hy0
      have hlogx : Real.log x + 1 ≤ 1 := by linarith [Real.log_nonpos hx0 hx1]
      have hmul : (y - x) * 1 ≤ (y - x) * (Real.log x + 1) :=
        mul_le_mul_of_nonpos_left hlogx (by linarith)
      simp only [Real.negMulLog_def]; linarith
    have h2 : Real.negMulLog y - Real.negMulLog x ≤ (Real.exp 1)⁻¹ := by
      linarith [negMulLog_le_inv_exp hy0, Real.negMulLog_nonneg hx0 hx1]
    have hmin_sq : min (x - y) ((Real.exp 1)⁻¹) ^ 2 ≤ (x - y) * (Real.exp 1)⁻¹ := by
      have ha : 0 ≤ min (x - y) ((Real.exp 1)⁻¹) := le_min hd_pos.le (by positivity)
      exact (sq (min (x - y) ((Real.exp 1)⁻¹))).le.trans
        (mul_le_mul (min_le_left _ _) (min_le_right _ _) ha hd_pos.le)
    have hmin_le : min (x - y) ((Real.exp 1)⁻¹) ≤
        Real.sqrt (x - y) * Real.sqrt ((Real.exp 1)⁻¹) := by
      rw [← Real.sqrt_mul hd_pos.le]
      exact (Real.sqrt_sq (le_min hd_pos.le (by positivity))).symm.trans_le
        (Real.sqrt_le_sqrt hmin_sq)
    have hexp_le : Real.sqrt ((Real.exp 1)⁻¹) ≤ 2 / Real.exp 1 := by
      have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
      have hexp4 : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
      have hsq : (Real.exp 1)⁻¹ ≤ (2 / Real.exp 1) ^ 2 := by
        rw [div_pow, inv_le_iff_one_le_mul₀ hexp_pos,
          show 2 ^ 2 / Real.exp 1 ^ 2 * Real.exp 1 = 4 / Real.exp 1 by
            field_simp [hexp_pos.ne']; norm_num]
        exact (one_le_div hexp_pos).mpr hexp4
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    have hprod : Real.sqrt (x - y) * Real.sqrt ((Real.exp 1)⁻¹) ≤
        (2 / Real.exp 1) * Real.sqrt (x - y) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hexp_le (Real.sqrt_nonneg _)
    linarith [le_min h1 h2]
  · have hy_comb : (y / x) * Real.negMulLog x ≤ Real.negMulLog y := by
      have h := Real.concaveOn_negMulLog.2 hx0 (le_rfl : (0 : ℝ) ≤ 0)
        (div_nonneg hy0 hx_pos.le) (sub_nonneg.mpr ((div_le_one hx_pos).mpr hyx))
        (add_sub_cancel _ _)
      simp only [smul_eq_mul, Real.negMulLog_zero, mul_zero, add_zero,
        div_mul_cancel₀ y hx_pos.ne'] at h; exact h
    have hd_comb : ((x - y) / x) * Real.negMulLog x ≤ Real.negMulLog (x - y) := by
      have h := Real.concaveOn_negMulLog.2 hx0 (le_rfl : (0 : ℝ) ≤ 0)
        (div_nonneg hd_pos.le hx_pos.le)
        (sub_nonneg.mpr ((div_le_one hx_pos).mpr (by linarith))) (add_sub_cancel _ _)
      simp only [smul_eq_mul, Real.negMulLog_zero, mul_zero, add_zero,
        div_mul_cancel₀ (x - y) hx_pos.ne'] at h; exact h
    have hsub_le : Real.negMulLog x - Real.negMulLog y ≤ ((x - y) / x) * Real.negMulLog x := by
      have : (1 - y / x) * Real.negMulLog x = ((x - y) / x) * Real.negMulLog x := by
        field_simp [hx_pos.ne']
      linarith
    exact hsub_le.trans (hd_comb.trans (negMulLog_le_two_div_exp_mul_sqrt hd_pos.le))

/-- The relative-entropy integrand $\eta_c(x) = x \ln(x / c)$ (with $\eta_0(0) = 0$). -/
noncomputable def eta (c x : ℝ) : ℝ := x * Real.log (x / c)

/-- Definitional expansion of `eta`. -/
theorem eta_def (c x : ℝ) : eta c x = x * Real.log (x / c) := by rfl

@[simp]
theorem eta_zero_right (c : ℝ) : eta c 0 = 0 := by
  simp [eta]

@[simp]
theorem eta_self (c : ℝ) : eta c c = 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [eta]
  · simp [eta, div_self hc]

/-- Continuity of $\eta_c(x) = x \ln(x / c)$ on $[0, c]$ with fixed capacity $c \ge 0$. -/
theorem abs_eta_sub_eta_of_same_cap {c x y : ℝ} (hc : 0 ≤ c)
    (hx0 : 0 ≤ x) (hxc : x ≤ c) (hy0 : 0 ≤ y) (hyc : y ≤ c) :
    |eta c x - eta c y| ≤ (2 / Real.exp 1) * Real.sqrt (c * |x - y|) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · obtain rfl : x = 0 := le_antisymm hxc hx0
    obtain rfl : y = 0 := le_antisymm hyc hy0
    simp
  have hrel (u : ℝ) : eta c u = -c * Real.negMulLog (u / c) := by
    simp only [eta, Real.negMulLog_def]; field_simp [hc_pos.ne']
  rw [hrel x, hrel y, ← mul_sub, abs_mul, abs_neg, abs_of_pos hc_pos]
  have hbase := abs_negMulLog_sub_le
    (div_nonneg hx0 hc_pos.le) ((div_le_one hc_pos).mpr hxc)
    (div_nonneg hy0 hc_pos.le) ((div_le_one hc_pos).mpr hyc)
  have hdiv : |x / c - y / c| = |x - y| / c := by rw [← sub_div, abs_div, abs_of_pos hc_pos]
  rw [hdiv] at hbase
  calc c * |Real.negMulLog (x / c) - Real.negMulLog (y / c)|
      ≤ c * ((2 / Real.exp 1) * Real.sqrt (|x - y| / c)) :=
        mul_le_mul_of_nonneg_left hbase hc_pos.le
    _ = (2 / Real.exp 1) * (Real.sqrt (c ^ 2) * Real.sqrt (|x - y| / c)) := by
        rw [Real.sqrt_sq hc_pos.le]; ring
    _ = (2 / Real.exp 1) * Real.sqrt (c * |x - y|) := by
        rw [← Real.sqrt_mul (sq_nonneg c)]; congr 2; field_simp [hc_pos.ne']

/-- Joint continuity of $\eta_c(x)$ in both the argument $x \in [0, c]$ and the capacity $c$. -/
theorem abs_eta_sub_eta_le {c c' x y : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c')
    (hx0 : 0 ≤ x) (hxc : x ≤ c) (hy0 : 0 ≤ y) (hyc' : y ≤ c') :
    |eta c x - eta c' y| ≤ (2 / Real.exp 1) * Real.sqrt (c * |x - y|) + |c - c'| := by
  let z : ℝ := min y c
  have hxz_le : |x - z| ≤ |x - y| := by
    rcases le_total y c with hyc | hcy
    · simp [z, min_eq_left hyc]
    · simp only [z, min_eq_right hcy]
      rw [abs_of_nonpos (sub_nonpos.mpr hxc), abs_of_nonpos (sub_nonpos.mpr (hxc.trans hcy))]
      linarith
  have h1 : |eta c x - eta c z| ≤ (2 / Real.exp 1) * Real.sqrt (c * |x - y|) :=
    (abs_eta_sub_eta_of_same_cap hc hx0 hxc (le_min hy0 hc) (min_le_right y c)).trans
      (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hxz_le hc)) (by positivity))
  have h2 : |eta c z - eta c' y| ≤ |c - c'| := by
    rcases lt_or_ge c y with hcy | hyc
    · have hy_pos : 0 < y := lt_of_le_of_lt hc hcy
      have hc'_pos : 0 < c' := lt_of_lt_of_le hy_pos hyc'
      rw [show z = c from min_eq_right hcy.le, eta_self, zero_sub, abs_neg]
      dsimp only [eta]
      rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hy0 (Real.log_nonpos (div_nonneg hy0 hc')
          ((div_le_one hc'_pos).mpr hyc'))),
        show -(y * Real.log (y / c')) = y * Real.log (c' / y) by
          rw [← mul_neg, ← Real.log_inv (y / c'), inv_div]]
      have hmul := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hc'_pos hy_pos)) hy0
      rw [show y * (c' / y - 1) = c' - y by field_simp [hy_pos.ne']] at hmul
      linarith [le_abs_self (c' - c), abs_sub_comm c c']
    · rw [show z = y from min_eq_left hyc]
      rcases hy0.eq_or_lt with rfl | hy_pos
      · simp
      have hc_pos : 0 < c := lt_of_lt_of_le hy_pos hyc
      have hc'_pos : 0 < c' := lt_of_lt_of_le hy_pos hyc'
      have hdiff : eta c y - eta c' y = y * Real.log (c' / c) := by
        simp only [eta]
        rw [Real.log_div hy_pos.ne' hc_pos.ne', Real.log_div hy_pos.ne' hc'_pos.ne',
          Real.log_div hc'_pos.ne' hc_pos.ne']; ring
      rw [hdiff, abs_mul, abs_of_pos hy_pos]
      rcases le_total c c' with hcc' | hc'c
      · have hlog_nonneg : 0 ≤ Real.log (c' / c) := Real.log_nonneg ((one_le_div hc_pos).mpr hcc')
        have hlog_le : Real.log (c' / c) ≤ (c' - c) / c := by
          linarith [Real.log_le_sub_one_of_pos (div_pos hc'_pos hc_pos),
            show c' / c - 1 = (c' - c) / c by field_simp [hc_pos.ne']]
        rw [abs_of_nonneg hlog_nonneg]
        calc y * Real.log (c' / c) ≤ c * ((c' - c) / c) :=
              mul_le_mul hyc hlog_le hlog_nonneg hc_pos.le
          _ = c' - c := mul_div_cancel₀ _ hc_pos.ne'
          _ ≤ |c - c'| := by rw [abs_sub_comm]; exact le_abs_self _
      · have hlog_nonpos : Real.log (c' / c) ≤ 0 :=
          Real.log_nonpos (div_nonneg hc'_pos.le hc_pos.le) ((div_le_one hc_pos).mpr hc'c)
        have hlog_nonneg : 0 ≤ Real.log (c / c') :=
          Real.log_nonneg ((one_le_div hc'_pos).mpr hc'c)
        have hlog_le : Real.log (c / c') ≤ (c - c') / c' := by
          linarith [Real.log_le_sub_one_of_pos (div_pos hc_pos hc'_pos),
            show c / c' - 1 = (c - c') / c' by field_simp [hc'_pos.ne']]
        rw [abs_of_nonpos hlog_nonpos, show -Real.log (c' / c) = Real.log (c / c') by
          rw [← Real.log_inv (c' / c), inv_div]]
        calc y * Real.log (c / c') ≤ c' * ((c - c') / c') :=
              mul_le_mul hyc' hlog_le hlog_nonneg hc'_pos.le
          _ = c - c' := mul_div_cancel₀ _ hc'_pos.ne'
          _ ≤ |c - c'| := le_abs_self _
  exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)

private lemma relEntropy_eq_sum_eta_of_mem_cstPolytope {N : ℕ}
    {ρ U : Matrix (Fin N) (Fin N) ℂ} {Q : Matrix (Fin N) (Fin N) ℝ}
    (hQ : Q ∈ cstPolytope ρ U) :
    Matrix.relEntropy Q (capacityMatrix ρ U) =
      ∑ j : Fin N, ∑ i : Fin N, eta (capacityMatrix ρ U j i) (Q j i) := by
  obtain ⟨hQ0, _, hQcap⟩ := mem_cstPolytope.mp hQ
  simp only [Matrix.relEntropy_def]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rcases (hQ0 j i).eq_or_lt with h0 | hpos
  · simp [← h0, eta]
  · have hcap_pos : 0 < capacityMatrix ρ U j i := lt_of_lt_of_le hpos (hQcap j i)
    simp only [eta]; rw [Real.log_div hpos.ne' hcap_pos.ne']; ring

private lemma re_mul_conjTranspose_self {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (j k : Fin N) :
    (A j k * Aᴴ k j).re = ‖A j k‖ ^ 2 := by
  have h := congrArg Complex.re (Complex.mul_conj (A j k))
  rw [Complex.ofReal_re, Complex.normSq_eq_norm_sq] at h; exact h

private lemma unitary_col_sq_sum {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (i : Fin N) :
    ∑ k : Fin N, ‖U k i‖ ^ 2 = 1 := by
  have hre := congrArg Complex.re
    (congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hU) i) i)
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq,
    Complex.re_sum, Complex.one_re] at hre
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hre
  rw [← re_mul_conjTranspose_self U k i]; simp [Matrix.conjTranspose_apply, mul_comm]

private lemma sum_capacityMatrix_le {N : ℕ} {ρ U : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsDensityMatrix) (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    ∑ j : Fin N, ∑ i : Fin N, capacityMatrix ρ U j i ≤ 2 * Real.sqrt (N : ℝ) := by
  have hUρ := isDensityMatrix_conj_unitary hρ hU
  let p := bornMarginal ρ; let q := bornMarginal (U * ρ * Uᴴ)
  simp only [capacityMatrix_apply]; simp_rw [mul_assoc, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N × Fin N))
    (fun k ↦ ‖U k.1 k.2‖) (fun k ↦ Real.sqrt (q k.1 * p k.2))
  rw [Fintype.sum_prod_type] at hcs
  have hU_sq : ∑ x : Fin N × Fin N, ‖U x.1 x.2‖ ^ 2 = (N : ℝ) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]; simp [unitary_col_sq_sum hU]
  have hqp_sq : ∑ x : Fin N × Fin N, Real.sqrt (q x.1 * p x.2) ^ 2 = 1 := by
    rw [Fintype.sum_prod_type]
    have hsq : ∀ j i : Fin N, Real.sqrt (q j * p i) ^ 2 = q j * p i := fun j i ↦
      Real.sq_sqrt (mul_nonneg (bornMarginal_nonneg hUρ.posSemidef j)
        (bornMarginal_nonneg hρ.posSemidef i))
    simp_rw [hsq, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [sum_bornMarginal hUρ, sum_bornMarginal hρ, mul_one]
  rw [hU_sq, hqp_sq, mul_one] at hcs; simp only [p, q, Matrix.mul_assoc] at hcs
  exact (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    by positivity)).symm.trans_le (Real.sqrt_le_sqrt hcs)

/-- Quantitative stability of $\mathrm{KL}(Q \Vert C)$ across feasible plans
$Q \in \mathcal{C}(\rho, U)$ and $Q' \in \mathcal{C}(\rho', U')$ in terms of $\|Q - Q'\|_1$ and
$\|C - C'\|_1$. -/
theorem abs_relEntropy_sub_relEntropy_le {N : ℕ}
    {ρ ρ' U U' : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsDensityMatrix) (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {Q Q' : Matrix (Fin N) (Fin N) ℝ}
    (hQ : Q ∈ cstPolytope ρ U) (hQ' : Q' ∈ cstPolytope ρ' U') :
    |Matrix.relEntropy Q (capacityMatrix ρ U) -
      Matrix.relEntropy Q' (capacityMatrix ρ' U')| ≤
      (2 * Real.sqrt 2 / Real.exp 1) * (N : ℝ) ^ ((1 : ℝ) / 4) *
        Real.sqrt (l1Norm (Q - Q')) +
      l1Norm (capacityMatrix ρ U - capacityMatrix ρ' U') := by
  let C := capacityMatrix ρ U; let C' := capacityMatrix ρ' U'
  obtain ⟨hQ0, _, hQcap⟩ := mem_cstPolytope.mp hQ
  obtain ⟨hQ'0, _, hQ'cap⟩ := mem_cstPolytope.mp hQ'
  rw [relEntropy_eq_sum_eta_of_mem_cstPolytope hQ, relEntropy_eq_sum_eta_of_mem_cstPolytope hQ']
  have htri : |∑ j : Fin N, ∑ i : Fin N, eta (C j i) (Q j i) -
      ∑ j : Fin N, ∑ i : Fin N, eta (C' j i) (Q' j i)| ≤
      ∑ j : Fin N, ∑ i : Fin N,
        ((2 / Real.exp 1) * Real.sqrt (C j i * |Q j i - Q' j i|) + |C j i - C' j i|) := by
    simp_rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
        abs_eta_sub_eta_le (capacityMatrix_nonneg ρ U j i) (capacityMatrix_nonneg ρ' U' j i)
          (hQ0 j i) (hQcap j i) (hQ'0 j i) (hQ'cap j i)))
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at htri
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N × Fin N))
    (fun k ↦ Real.sqrt (C k.1 k.2)) (fun k ↦ Real.sqrt |Q k.1 k.2 - Q' k.1 k.2|)
  have hcs_lhs : (∑ k : Fin N × Fin N, Real.sqrt (C k.1 k.2) * Real.sqrt |Q k.1 k.2 - Q' k.1 k.2|) =
      ∑ j : Fin N, ∑ i : Fin N, Real.sqrt (C j i * |Q j i - Q' j i|) := by
    rw [Finset.sum_congr rfl fun k _ ↦ (Real.sqrt_mul (capacityMatrix_nonneg ρ U k.1 k.2) _).symm,
      Fintype.sum_prod_type]
  have hcs_r1 : (∑ k : Fin N × Fin N, Real.sqrt (C k.1 k.2) ^ 2) =
      ∑ j : Fin N, ∑ i : Fin N, C j i := by
    rw [Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (capacityMatrix_nonneg ρ U k.1 k.2),
      Fintype.sum_prod_type]
  have hcs_r2 : (∑ k : Fin N × Fin N, Real.sqrt |Q k.1 k.2 - Q' k.1 k.2| ^ 2) =
      l1Norm (Q - Q') := by
    rw [Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (abs_nonneg _), Fintype.sum_prod_type]
    rfl
  rw [hcs_lhs, hcs_r1, hcs_r2] at hcs
  have hsqrt_prod : ∑ j : Fin N, ∑ i : Fin N, Real.sqrt (C j i * |Q j i - Q' j i|) ≤
      Real.sqrt (∑ j : Fin N, ∑ i : Fin N, C j i) * Real.sqrt (l1Norm (Q - Q')) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      capacityMatrix_nonneg ρ U _ _)]
    exact (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Real.sqrt_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hcs)
  have hC_bound : Real.sqrt (∑ j : Fin N, ∑ i : Fin N, C j i) ≤
      Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
    calc Real.sqrt (∑ j : Fin N, ∑ i : Fin N, C j i)
        ≤ Real.sqrt (2 * Real.sqrt (N : ℝ)) := Real.sqrt_le_sqrt (sum_capacityMatrix_le hρ hU)
      _ = Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
          rw [Real.sqrt_mul (by norm_num)]; congr 1
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg N)]; norm_num
  have hmain :
      (2 / Real.exp 1) * ∑ j : Fin N, ∑ i : Fin N, Real.sqrt (C j i * |Q j i - Q' j i|) ≤
      (2 * Real.sqrt 2 / Real.exp 1) * (N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (l1Norm (Q - Q')) := by
    calc (2 / Real.exp 1) * ∑ j : Fin N, ∑ i : Fin N, Real.sqrt (C j i * |Q j i - Q' j i|)
        ≤ (2 / Real.exp 1) *
            ((Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 4)) * Real.sqrt (l1Norm (Q - Q'))) :=
          mul_le_mul_of_nonneg_left
            (hsqrt_prod.trans (mul_le_mul_of_nonneg_right hC_bound (Real.sqrt_nonneg _)))
            (by positivity)
      _ = (2 * Real.sqrt 2 / Real.exp 1) * (N : ℝ) ^ ((1 : ℝ) / 4) *
            Real.sqrt (l1Norm (Q - Q')) := by ring
  have hC_l1 : ∑ j : Fin N, ∑ i : Fin N, |C j i - C' j i| = l1Norm (C - C') := rfl
  linarith

end ElementaryEstimates

end Papers.arxiv_2609_14519
