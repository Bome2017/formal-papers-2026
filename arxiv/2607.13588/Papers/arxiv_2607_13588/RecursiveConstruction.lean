module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuvi Etzion, "Optimal Non-Binary
   Single-Track Gray Code", arXiv:2607.13588 (v1), https://arxiv.org/abs/2607.13588v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13588.RecursiveSlice

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Recursive Construction of Optimal Non-Binary Single-Track Gray Codes

This module formalizes the general odd-prime recursive seed-lifting theorem for Tuvi Etzion,
*"Optimal Non-Binary Single-Track Gray Code"* (`arXiv:2607.13588v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_13588.exists_recursiveSeedArrangement_succ`:
  for every odd prime `p ≥ 3` and level `t ≥ 2` with `4 ≤ p ^ (t - 1)`, any
  `IsRecursiveSeedArrangement p t X` lifts via polynomial-difference cycle splicing across all
  `(p ^ (t - 1) - 1) + (p - 2) * p ^ (t - 1)` Newton difference dimensions to an
  `IsRecursiveSeedArrangement p (t + 1) X'` satisfying Properties `(P1)` and `(P2)`.

## Source correspondence

* `\label{sec:recursive}` (`STGC_NoBin.tex:829–1065`) — `exists_recursiveSeedArrangement_succ`.
-/

public section

namespace Papers.arxiv_2607_13588

open InformationTheory.Coding

section RecursiveStep

private lemma grid_add_fst {p L : ℕ} (u v : Grid p L) (c : Fin L) :
    (u + v).1 c = u.1 c + v.1 c := rfl

private lemma grid_add_snd {p L : ℕ} (u v : Grid p L) (s : Fin (p - 2)) (c : Fin L) :
    (u + v).2 s c = u.2 s c + v.2 s c := rfl

private lemma grid_smul_snd {p L : ℕ} (a : ZMod p) (u : Grid p L) (s : Fin (p - 2)) (c : Fin L) :
    (a • u).2 s c = a * u.2 s c := rfl

private lemma grid_smul_fst {p L : ℕ} (a : ZMod p) (u : Grid p L) (c : Fin L) :
    (a • u).1 c = a * u.1 c := rfl

private lemma list_infix_pair_of_triple {α : Type*} {x y z : α} {l : List α}
    (h : [x, y, z] <:+: l) : [x, y] <:+: l := by
  obtain ⟨l₁, l₂, hl⟩ := h
  exact ⟨l₁, z :: l₂, by simpa [List.append_assoc] using hl⟩

private lemma list_infix_map {α β : Type*} (f : α → β) {xs l : List α} (h : xs <:+: l) :
    xs.map f <:+: l.map f := by
  obtain ⟨l₁, l₂, hl⟩ := h
  refine ⟨l₁.map f, l₂.map f, ?_⟩
  have hl' := congrArg (List.map f) hl
  simpa [List.map_append] using hl'

private lemma map_shiftState_baseCycle_perm {p L r : ℕ} {H : List (LiftState p L r)}
    {vecs : List (Grid p L)} (dg : Grid p L)
    (hp : H.Perm (vecs.map baseCycle).flatten) :
    (H.map (shiftState dg)).Perm
      ((vecs.map (fun v ↦ baseCycle (v + dg))).flatten) := by
  have h1 := hp.map (shiftState dg)
  have heq : (((vecs.map (baseCycle (r := r))).flatten).map (shiftState dg)) =
      (vecs.map (fun v ↦ baseCycle (v + dg))).flatten := by
    rw [List.map_flatten, List.map_map]
    congr 1
    exact List.map_congr_left fun v _ ↦ baseCycle_map_shiftState v dg
  rwa [← heq]

private lemma flatten_map_shiftState_perm {p L r : ℕ} {H : List (LiftState p L r)}
    {vecs : List (Grid p L)} (hp : H.Perm (vecs.map baseCycle).flatten)
    (shifts : List (Grid p L)) :
    ((shifts.map (fun dg ↦ H.map (shiftState dg))).flatten).Perm
      ((shifts.map (fun dg ↦ (vecs.map (fun v ↦ baseCycle (v + dg))).flatten)).flatten) :=
  List.Perm.flatten_congr <| by
    induction shifts with
    | nil => simp
    | cons dg tl ih =>
      simp only [List.map_cons, List.forall₂_cons]
      exact ⟨map_shiftState_baseCycle_perm dg hp, ih⟩

private lemma mergeStepSlices {p L r a : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hL : 0 < L)
    (hr_pos : 0 < r) (ha : a + 2 < r) {X : Fin r → Fin L → ZMod p}
    (hstep : ∀ i : Fin r, hammingDist (X i) (X ⟨(i.1 + 1) % r, Nat.mod_lt _ hr_pos⟩) = 1)
    {step : ZMod p} (hstep_ne : step ≠ 0)
    (ha1 : ∀ c : Fin L, X ⟨a + 1, by omega⟩ c =
      X ⟨a, by omega⟩ c + if c.1 = L - 1 then step else 0)
    (ha2 : ∀ c : Fin L, X ⟨a + 2, ha⟩ c =
      X ⟨a + 1, by omega⟩ c + if c.1 = L - 1 then step else 0)
    (lastC : Fin L) (hlastC : lastC = ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩)
    (W_vecs : List (Grid p L)) (H : List (LiftState p L r))
    (hH_val : IsValidCycle (liftAdj X) H)
    (hH_pairs : ∀ u ∈ W_vecs,
      [(u, ⟨a, by omega⟩), (u, ⟨a + 1, by omega⟩), (u, ⟨a + 2, ha⟩)] <:+: H)
    (g₁ w₁ : Grid p L) (hg1_W : g₁ ∈ W_vecs) (hw1_W : w₁ ∈ W_vecs) (hw1_ne_g1 : w₁ ≠ g₁) :
    let stepE : Grid p L := newtonVec p L 1 lastC step
    let curCut : ℕ → Grid p L := fun k ↦ if k % 2 = 0 then g₁ else w₁
    ∀ d : ℕ, d ≤ p - 3 →
      ∃ M : List (LiftState p L r),
        IsValidCycle (liftAdj X) M ∧
        M.Perm (((List.range (d + 1)).map fun q ↦
          H.map (shiftState (((p - 2 - d + q : ℕ) : ZMod p) • stepE))).flatten) ∧
        (∀ v ∈ W_vecs, (d ≠ 0 → v ≠ curCut (p - 2 - d + 1)) →
          [(v + ((p - 2 - d : ℕ) : ZMod p) • stepE, ⟨a, by omega⟩),
            (v + ((p - 2 - d : ℕ) : ZMod p) • stepE, ⟨a + 1, by omega⟩),
            (v + ((p - 2 - d : ℕ) : ZMod p) • stepE, ⟨a + 2, ha⟩)] <:+: M) := by
  intro stepE curCut d
  induction d with
  | zero =>
    intro _
    refine ⟨H.map (shiftState (((p - 2 : ℕ) : ZMod p) • stepE)),
      isValidCycle_map_shiftState _ hH_val, ?_, ?_⟩
    · rw [Nat.zero_add, List.range_one, List.map_singleton, List.flatten_singleton,
        Nat.sub_zero, Nat.add_zero]
    · intro v hv _
      simpa only [Nat.sub_zero, List.map_cons, List.map_nil, shiftState_apply] using
        list_infix_map (shiftState (((p - 2 : ℕ) : ZMod p) • stepE)) (hH_pairs v hv)
  | succ d ih =>
    intro hd
    obtain ⟨M_prev, hM_val, hM_perm, hM_trip⟩ := ih (by omega)
    let m : ℕ := p - 2 - (d + 1)
    have hm_succ : p - 2 - d = m + 1 := by dsimp [m]; omega
    let cutV : Grid p L := curCut (m + 1)
    have hcutV_W : cutV ∈ W_vecs := by
      dsimp [cutV, curCut]; split_ifs <;> assumption
    have hcut_ne_prev : d ≠ 0 → cutV ≠ curCut (p - 2 - d + 1) := fun _ heq ↦ by
      dsimp [cutV, curCut] at heq
      rw [hm_succ] at heq
      have hmod : (m + 1) % 2 ≠ (m + 1 + 1) % 2 := by omega
      by_cases hpar : (m + 1) % 2 = 0
      · have hpar2 : (m + 1 + 1) % 2 ≠ 0 := by omega
        simp only [hpar, ↓reduceIte, hpar2] at heq
        exact hw1_ne_g1 heq.symm
      · have hpar2 : (m + 1 + 1) % 2 = 0 := by omega
        simp only [hpar, ↓reduceIte, hpar2] at heq
        exact hw1_ne_g1 heq
    have htrip_prev :
        [(cutV + ((m + 1 : ℕ) : ZMod p) • stepE, ⟨a, by omega⟩),
          (cutV + ((m + 1 : ℕ) : ZMod p) • stepE, ⟨a + 1, by omega⟩),
          (cutV + ((m + 1 : ℕ) : ZMod p) • stepE, ⟨a + 2, ha⟩)] <:+: M_prev := by
      simpa [hm_succ] using hM_trip cutV hcutV_W hcut_ne_prev
    let H_m : List (LiftState p L r) := H.map (shiftState ((m : ZMod p) • stepE))
    have hH_m_val : IsValidCycle (liftAdj X) H_m := isValidCycle_map_shiftState _ hH_val
    have hedg_m :
        [(cutV + (m : ZMod p) • stepE, ⟨a, by omega⟩),
          (cutV + (m : ZMod p) • stepE, ⟨a + 1, by omega⟩)] <:+: H_m := by
      simpa only [List.map_cons, List.map_nil, shiftState_apply] using
        list_infix_map (shiftState ((m : ZMod p) • stepE))
          (list_infix_pair_of_triple (hH_pairs cutV hcutV_W))
    have hdist_a : hammingDist (X ⟨a, by omega⟩) (X ⟨a + 1, by omega⟩) = 1 := by
      have h := hstep ⟨a, by omega⟩
      have hnext : (⟨(a + 1) % r, Nat.mod_lt _ hr_pos⟩ : Fin r) = ⟨a + 1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      rwa [hnext] at h
    have hvc : lastC.1 = L - 1 := congrArg Fin.val hlastC
    have hdiff_a : X ⟨a, by omega⟩ lastC ≠ X ⟨a + 1, by omega⟩ lastC := by
      intro heq; have h1 := ha1 lastC; simp only [hvc, ↓reduceIte] at h1
      rw [heq] at h1; exact hstep_ne (by simpa using h1.symm)
    have hα_a : X ⟨a + 1, by omega⟩ lastC - X ⟨a, by omega⟩ lastC = step := by
      have h1 := ha1 lastC; simp only [hvc, ↓reduceIte] at h1
      linear_combination h1
    have hjmp1 : liftAdj X (cutV + (m : ZMod p) • stepE, ⟨a, by omega⟩)
        (cutV + ((m + 1 : ℕ) : ZMod p) • stepE, ⟨a + 1, by omega⟩) := by
      have hj := (liftAdj_newton_jump hp hp3 hL (by omega : 1 < p - 1)
        hdist_a hdiff_a (cutV + (m : ZMod p) • stepE)).1
      have hgrid : (cutV + (m : ZMod p) • stepE) +
          newtonVec p L 1 lastC (X ⟨a + 1, by omega⟩ lastC - X ⟨a, by omega⟩ lastC) =
          cutV + ((m + 1 : ℕ) : ZMod p) • stepE := by
        rw [hα_a]; change (cutV + (m : ZMod p) • stepE) + stepE = _
        rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_assoc]
      rwa [hgrid] at hj
    have hdist_a1 : hammingDist (X ⟨a + 2, ha⟩) (X ⟨a + 1, by omega⟩) = 1 := by
      rw [hammingDist_comm]
      have h := hstep ⟨a + 1, by omega⟩
      have hnext : (⟨(a + 1 + 1) % r, Nat.mod_lt _ hr_pos⟩ : Fin r) = ⟨a + 2, ha⟩ :=
        Fin.ext (Nat.mod_eq_of_lt ha)
      rwa [hnext] at h
    have hdiff_a1 : X ⟨a + 2, ha⟩ lastC ≠ X ⟨a + 1, by omega⟩ lastC := by
      intro heq; have h2 := ha2 lastC; simp only [hvc, ↓reduceIte] at h2
      rw [heq] at h2; exact hstep_ne (by simpa using h2.symm)
    have hα_a1 : X ⟨a + 1, by omega⟩ lastC - X ⟨a + 2, ha⟩ lastC = -step := by
      have h2 := ha2 lastC; simp only [hvc, ↓reduceIte] at h2
      linear_combination -h2
    have hjmp2 : liftAdj X (cutV + ((m + 1 : ℕ) : ZMod p) • stepE, ⟨a + 2, ha⟩)
        (cutV + (m : ZMod p) • stepE, ⟨a + 1, by omega⟩) := by
      have hj := (liftAdj_newton_jump hp hp3 hL (by omega : 1 < p - 1)
        hdist_a1 hdiff_a1 (cutV + ((m + 1 : ℕ) : ZMod p) • stepE)).1
      have hgrid : (cutV + ((m + 1 : ℕ) : ZMod p) • stepE) +
          newtonVec p L 1 lastC (X ⟨a + 1, by omega⟩ lastC - X ⟨a + 2, ha⟩ lastC) =
          cutV + (m : ZMod p) • stepE := by
        rw [hα_a1, newtonVec_neg]; change (cutV + ((m + 1 : ℕ) : ZMod p) • stepE) + (-stepE) = _
        rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        abel
      rwa [hgrid] at hj
    obtain ⟨M', -, hM'_val, hM'_perm, -, -, hpres_trip', -⟩ :=
      exists_twoWay_cycle_merge (fun h ↦ liftAdj_symm h) hH_m_val hM_val hedg_m htrip_prev
        hjmp1 hjmp2
    refine ⟨M', hM'_val, ?_, ?_⟩
    · have hrng : List.range (d + 1 + 1) = 0 :: (List.range (d + 1)).map (· + 1) :=
        List.range_succ_eq_map
      have hflat :
          ((List.range (d + 1 + 1)).map fun q ↦
            H.map (shiftState (((m + q : ℕ) : ZMod p) • stepE))).flatten =
          H_m ++ ((List.range (d + 1)).map fun q ↦
            H.map (shiftState (((p - 2 - d + q : ℕ) : ZMod p) • stepE))).flatten := by
        rw [hrng, List.map_cons, List.flatten_cons, Nat.add_zero, List.map_map]
        refine congrArg₂ (· ++ ·) rfl (congrArg List.flatten (List.map_congr_left fun q _ ↦ ?_))
        dsimp only [Function.comp_def]
        have hidx : m + (q + 1) = p - 2 - d + q := by rw [hm_succ]; omega
        rw [hidx]
      change M'.Perm (((List.range (d + 1 + 1)).map fun q ↦
        H.map (shiftState (((m + q : ℕ) : ZMod p) • stepE))).flatten)
      rw [hflat]
      exact hM'_perm.trans (List.Perm.append_left H_m hM_perm)
    · intro v hv hne_cut
      have hne_v : v ≠ cutV := hne_cut (Nat.succ_ne_zero d)
      have ht_Hm :
          [(v + (m : ZMod p) • stepE, ⟨a, by omega⟩),
            (v + (m : ZMod p) • stepE, ⟨a + 1, by omega⟩),
            (v + (m : ZMod p) • stepE, ⟨a + 2, ha⟩)] <:+: H_m := by
        simpa only [List.map_cons, List.map_nil, shiftState_apply] using
          list_infix_map (shiftState ((m : ZMod p) • stepE)) (hH_pairs v hv)
      refine hpres_trip' ht_Hm (fun heq ↦ hne_v ?_) (fun heq ↦ hne_v ?_)
      · exact (add_right_cancel (congrArg Prod.fst heq)).symm
      · exact (add_right_cancel (congrArg Prod.fst heq)).symm

private lemma isRecursiveSeedArrangement_of_cast {p t' L' r' : ℕ}
    (ht' : 2 ≤ t') (hp3 : 3 ≤ p) (hr'_pos : 0 < r')
    (hL_eq : L' = p ^ (t' - 1)) (hr_eq : r' = p ^ (p ^ (t' - 1) - t'))
    (X' : Fin r' → Fin L' → ZMod p)
    (hineq' :
      Pairwise (fun i j ↦ Necklace.mk (sdsExtend p (X' i)) ≠ Necklace.mk (sdsExtend p (X' j))))
    (hstep' : ∀ i : Fin r',
      hammingDist (X' i) (X' ⟨(i.1 + 1) % r', Nat.mod_lt _ hr'_pos⟩) = 1)
    (hX0' : X' ⟨0, hr'_pos⟩ = 0)
    (hXlast' : ∀ c : Fin L', X' ⟨r' - 1, Nat.sub_lt hr'_pos Nat.one_pos⟩ c =
      if c.1 = L' - 1 then ((p - 1 : ℕ) : ZMod p) else 0)
    (hrun' : ∃ (a : ℕ) (ha : a + 2 < r'),
      (∃ step : ZMod p, step ≠ 0 ∧
        (∀ c : Fin L',
          X' ⟨a + 1, Nat.lt_of_succ_lt ha⟩ c =
            X' ⟨a, Nat.lt_trans (Nat.lt_succ_self a) (Nat.lt_of_succ_lt ha)⟩ c +
              if c.1 = L' - 1 then step else 0) ∧
        (∀ c : Fin L',
          X' ⟨a + 2, ha⟩ c = X' ⟨a + 1, Nat.lt_of_succ_lt ha⟩ c +
            if c.1 = L' - 1 then step else 0)) ∧
      ∀ c : Fin L', ∃ (m : ℕ) (hm : m + 1 < r'),
        m ≠ a ∧ m ≠ a + 1 ∧
        X' ⟨m, Nat.lt_of_succ_lt hm⟩ c ≠ X' ⟨m + 1, hm⟩ c) :
    ∃ X'' : Fin (p ^ (p ^ (t' - 1) - t')) → Fin (p ^ (t' - 1)) → ZMod p,
      IsRecursiveSeedArrangement p t' X'' := by
  subst hL_eq hr_eq
  exact ⟨X', isRecursiveSeedArrangement_iff.mpr
    ⟨ht', hp3, hineq', hstep', hX0', hXlast', hrun'⟩⟩

/-- **Recursive seed-lifting theorem** (Section 3.4): for every odd prime `p ≥ 3` and level
`t ≥ 2` satisfying `4 ≤ p ^ (t - 1)`, any recursive seed arrangement
`IsRecursiveSeedArrangement p t X` lifts via polynomial-difference cycle splicing across all
`(p ^ (t - 1) - 1) + (p - 2) * p ^ (t - 1)` Newton difference dimensions to a recursive seed
arrangement `IsRecursiveSeedArrangement p (t + 1) X'`. -/
theorem exists_recursiveSeedArrangement_succ {p t : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hL4 : 4 ≤ p ^ (t - 1))
    {X : Fin (p ^ (p ^ (t - 1) - t)) → Fin (p ^ (t - 1)) → ZMod p}
    (hX : IsRecursiveSeedArrangement p t X) :
    ∃ X' : Fin (p ^ (p ^ (t + 1 - 1) - (t + 1))) → Fin (p ^ (t + 1 - 1)) → ZMod p,
      IsRecursiveSeedArrangement p (t + 1) X' := by
  have : Fact p.Prime := ⟨hp⟩
  let L : ℕ := p ^ (t - 1)
  let r : ℕ := p ^ (L - t)
  rcases isRecursiveSeedArrangement_iff.mp hX with
    ⟨ht, _hp, hineq, hstep, hX0, hXlast, a, ha, ⟨step, hstep_ne, ha1, ha2⟩, hcov⟩
  have hL : 0 < L := by dsimp [L]; omega
  have hr_pos : 0 < r := pow_pos hp.pos _
  have ha_r : a + 2 < r := ha
  have hstep_r : ∀ i : Fin r,
      hammingDist (X i) (X ⟨(i.1 + 1) % r, Nat.mod_lt _ hr_pos⟩) = 1 := hstep
  have hX0_r : X ⟨0, hr_pos⟩ = 0 := hX0
  have hXlast_r : ∀ c : Fin L, X ⟨r - 1, Nat.sub_lt hr_pos Nat.one_pos⟩ c =
      if c.1 = L - 1 then ((p - 1 : ℕ) : ZMod p) else 0 := hXlast
  have ha1_r : ∀ c : Fin L, X ⟨a + 1, by omega⟩ c =
      X ⟨a, by omega⟩ c + if c.1 = L - 1 then step else 0 := ha1
  have ha2_r : ∀ c : Fin L, X ⟨a + 2, ha_r⟩ c =
      X ⟨a + 1, by omega⟩ c + if c.1 = L - 1 then step else 0 := ha2
  have hcov_r : ∀ c : Fin L, ∃ (m : ℕ) (hm : m + 1 < r),
      m ≠ a ∧ m ≠ a + 1 ∧ X ⟨m, Nat.lt_of_succ_lt hm⟩ c ≠ X ⟨m + 1, hm⟩ c := hcov
  have htL : t < L := lt_pow_pred_of_three_le hp3 ht hL4
  let lastC : Fin L := ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
  let c0 : Fin L := ⟨0, hL⟩
  let c1 : Fin L := ⟨1, by omega⟩
  have hc0_ne_c1 : c0 ≠ c1 := fun h ↦ by
    have := congrArg Fin.val h; dsimp [c0, c1] at this; omega
  have hc0_ne_last : c0 ≠ lastC := fun h ↦ by
    have := congrArg Fin.val h; dsimp [c0, lastC] at this; omega
  have hc1_ne_last : c1 ≠ lastC := fun h ↦ by
    have := congrArg Fin.val h; dsimp [c1, lastC] at this; omega
  have hL4_L : 4 ≤ L := hL4
  obtain ⟨_m_last, _hm_last, _hma, _hma1, _hβ, _u1, W_vecs, H, _hu1_W, _hu1_c0,
      hW_nd, hW_len, hW_slice, hH_he, hH_val, hH_perm, hH_trip, hH_pairs, _hH_mlast,
      hcov_all, hlast_block⟩ :=
    exists_zeroSlice_cycle hp hp3 hL4_L ha_r hstep_r hX0_r hXlast_r ha1_r ha2_r hcov_r
  have h0_W : (0 : Grid p L) ∈ W_vecs :=
    zeroSlice_mem_of_nodup_length hp3 hL hW_nd hW_slice hW_len rfl rfl
  let g₁ : Grid p L := (Pi.single c0 1, 0)
  let w₁ : Grid p L := (Pi.single c1 1, 0)
  have hg1_W : g₁ ∈ W_vecs := by
    refine zeroSlice_mem_of_nodup_length hp3 hL hW_nd hW_slice hW_len ?_ rfl
    dsimp [g₁]; exact Pi.single_eq_of_ne hc0_ne_last.symm 1
  have hw1_W : w₁ ∈ W_vecs := by
    refine zeroSlice_mem_of_nodup_length hp3 hL hW_nd hW_slice hW_len ?_ rfl
    dsimp [w₁]; exact Pi.single_eq_of_ne hc1_ne_last.symm 1
  have h1_ne_0 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have hg1_ne0 : g₁ ≠ 0 := fun h ↦ by
    have hc := congrFun (congrArg Prod.fst h) c0
    dsimp [g₁] at hc; simp only [Pi.single_eq_same] at hc
    exact h1_ne_0 hc
  have hw1_ne0 : w₁ ≠ 0 := fun h ↦ by
    have hc := congrFun (congrArg Prod.fst h) c1
    dsimp [w₁] at hc; simp only [Pi.single_eq_same] at hc
    exact h1_ne_0 hc
  have hw1_ne_g1 : w₁ ≠ g₁ := fun h ↦ by
    have hc := congrFun (congrArg Prod.fst h) c0
    dsimp [w₁, g₁] at hc
    rw [Pi.single_eq_of_ne hc0_ne_c1, Pi.single_eq_same] at hc
    exact h1_ne_0 hc.symm
  let stepE : Grid p L := newtonVec p L 1 lastC step
  obtain ⟨M₁, hM₁_val, hM₁_perm, hM₁_trip⟩ :=
    mergeStepSlices hp hp3 hL hr_pos ha_r hstep_r hstep_ne ha1_r ha2_r lastC rfl
      W_vecs H hH_val hH_pairs g₁ w₁ hg1_W hw1_W hw1_ne_g1 (p - 3) le_rfl
  have hm1_eq : p - 2 - (p - 3) = 1 := by omega
  have hw1_M₁_trip :
      [(w₁ + stepE, ⟨a, by omega⟩),
        (w₁ + stepE, ⟨a + 1, by omega⟩),
        (w₁ + stepE, ⟨a + 2, ha_r⟩)] <:+: M₁ := by
    have htr := hM₁_trip w₁ hw1_W fun hne ↦ by
      have hm12 : p - 2 - (p - 3) + 1 = 2 := by omega
      rw [hm12]
      exact hw1_ne_g1
    simpa [hm1_eq, one_smul] using htr
  have hdist_a : hammingDist (X ⟨a, by omega⟩) (X ⟨a + 1, by omega⟩) = 1 := by
    have h := hstep_r ⟨a, by omega⟩
    have hnext : (⟨(a + 1) % r, Nat.mod_lt _ hr_pos⟩ : Fin r) = ⟨a + 1, by omega⟩ :=
      Fin.ext (Nat.mod_eq_of_lt (by omega))
    rwa [hnext] at h
  have hvc_last : lastC.1 = L - 1 := rfl
  have hdiff_a : X ⟨a, by omega⟩ lastC ≠ X ⟨a + 1, by omega⟩ lastC := by
    intro heq; have h1 := ha1_r lastC; simp only [hvc_last, ↓reduceIte] at h1
    rw [heq] at h1; exact hstep_ne (by simpa using h1.symm)
  have hα_a : X ⟨a + 1, by omega⟩ lastC - X ⟨a, by omega⟩ lastC = step := by
    have h1 := ha1_r lastC; simp only [hvc_last, ↓reduceIte] at h1
    linear_combination h1
  have hdist_a1 : hammingDist (X ⟨a + 2, ha_r⟩) (X ⟨a + 1, by omega⟩) = 1 := by
    rw [hammingDist_comm]
    have h := hstep_r ⟨a + 1, by omega⟩
    have hnext : (⟨(a + 1 + 1) % r, Nat.mod_lt _ hr_pos⟩ : Fin r) = ⟨a + 2, ha_r⟩ :=
      Fin.ext (Nat.mod_eq_of_lt ha_r)
    rwa [hnext] at h
  have hdiff_a1 : X ⟨a + 2, ha_r⟩ lastC ≠ X ⟨a + 1, by omega⟩ lastC := by
    intro heq; have h2 := ha2_r lastC; simp only [hvc_last, ↓reduceIte] at h2
    rw [heq] at h2; exact hstep_ne (by simpa using h2.symm)
  have hα_a1 : X ⟨a + 1, by omega⟩ lastC - X ⟨a + 2, ha_r⟩ lastC = -step := by
    have h2 := ha2_r lastC; simp only [hvc_last, ↓reduceIte] at h2
    linear_combination -h2
  have hj_1last : 1 * L + lastC.1 < p * L := by
    calc 1 * L + lastC.1 < 2 * L := by dsimp [lastC]; omega
      _ ≤ p * L := Nat.mul_le_mul_right L (by omega)
  have hB_jmp1 : liftAdj X (w₁, ⟨a, by omega⟩) (w₁ + stepE, ⟨a + 1, by omega⟩) ∧
      evalLiftState X (w₁, ⟨a, by omega⟩) ⟨1 * L + lastC.1, hj_1last⟩ ≠
        evalLiftState X (w₁ + stepE, ⟨a + 1, by omega⟩) ⟨1 * L + lastC.1, hj_1last⟩ := by
    have hj := liftAdj_newton_jump hp hp3 hL (by omega : 1 < p - 1) hdist_a hdiff_a w₁
    rwa [hα_a] at hj
  have hB_jmp2 : liftAdj X (w₁ + stepE, ⟨a + 2, ha_r⟩) (w₁, ⟨a + 1, by omega⟩) := by
    have hj := (liftAdj_newton_jump hp hp3 hL (by omega : 1 < p - 1)
      hdist_a1 hdiff_a1 (w₁ + stepE)).1
    have hgrid : (w₁ + stepE) +
        newtonVec p L 1 lastC (X ⟨a + 1, by omega⟩ lastC - X ⟨a + 2, ha_r⟩ lastC) = w₁ := by
      rw [hα_a1, newtonVec_neg]; dsimp [stepE]; abel
    rwa [hgrid] at hj
  obtain ⟨C_B, hCB_he, hCB_val, hCB_perm, ⟨hCB_edge1, _⟩, hCB_pair, hCB_trip, -⟩ :=
    exists_twoWay_cycle_merge (fun h ↦ liftAdj_symm h) hH_val hM₁_val
      (list_infix_pair_of_triple (hH_pairs w₁ hw1_W)) hw1_M₁_trip hB_jmp1.1 hB_jmp2
  have hCB_0_trip :
      [(0, ⟨a, by omega⟩), (0, ⟨a + 1, by omega⟩), (0, ⟨a + 2, ha_r⟩)] <:+: C_B :=
    hCB_trip hH_trip (fun heq ↦ hw1_ne0 (congrArg Prod.fst heq))
      (fun heq ↦ hw1_ne0 (congrArg Prod.fst heq))
  have hCB_g1_edge : [(g₁, ⟨a, by omega⟩), (g₁, ⟨a + 1, by omega⟩)] <:+: C_B :=
    hCB_pair (list_infix_pair_of_triple (hH_pairs g₁ hg1_W))
      (fun heq ↦ hw1_ne_g1 (congrArg Prod.fst heq).symm)
  let v₀ : Grid p L := newtonVec p L 0 lastC step
  let H_last : List (LiftState p L r) := H.map (shiftState v₀)
  have hH_last_val : IsValidCycle (liftAdj X) H_last := isValidCycle_map_shiftState v₀ hH_val
  have hg1_last_trip :
      [(g₁ + v₀, ⟨a, by omega⟩),
        (g₁ + v₀, ⟨a + 1, by omega⟩),
        (g₁ + v₀, ⟨a + 2, ha_r⟩)] <:+: H_last := by
    simpa only [List.map_cons, List.map_nil, shiftState_apply] using
      list_infix_map (shiftState v₀) (hH_pairs g₁ hg1_W)
  have hj_0last : 0 * L + lastC.1 < p * L := by
    calc 0 * L + lastC.1 < 1 * L := by dsimp [lastC]; omega
      _ ≤ p * L := Nat.mul_le_mul_right L (by omega)
  have hC_jmp1 : liftAdj X (g₁, ⟨a, by omega⟩) (g₁ + v₀, ⟨a + 1, by omega⟩) ∧
      evalLiftState X (g₁, ⟨a, by omega⟩) ⟨0 * L + lastC.1, hj_0last⟩ ≠
        evalLiftState X (g₁ + v₀, ⟨a + 1, by omega⟩) ⟨0 * L + lastC.1, hj_0last⟩ := by
    have hj := liftAdj_newton_jump hp hp3 hL (by omega : 0 < p - 1) hdist_a hdiff_a g₁
    rwa [hα_a] at hj
  have hC_jmp2 : liftAdj X (g₁ + v₀, ⟨a + 2, ha_r⟩) (g₁, ⟨a + 1, by omega⟩) := by
    have hj := (liftAdj_newton_jump hp hp3 hL (by omega : 0 < p - 1)
      hdist_a1 hdiff_a1 (g₁ + v₀)).1
    have hgrid : (g₁ + v₀) +
        newtonVec p L 0 lastC (X ⟨a + 1, by omega⟩ lastC - X ⟨a + 2, ha_r⟩ lastC) = g₁ := by
      rw [hα_a1, newtonVec_neg]; dsimp [v₀]; abel
    rwa [hgrid] at hj
  obtain ⟨C_final, hCF_he, hCF_val, hCF_perm, ⟨hCF_edge0, _⟩, hCF_pair, hCF_trip, -⟩ :=
    exists_twoWay_cycle_merge (fun h ↦ liftAdj_symm h) hCB_val hH_last_val
      hCB_g1_edge hg1_last_trip hC_jmp1.1 hC_jmp2
  have hCF_edge1 : [(w₁, ⟨a, by omega⟩), (w₁ + stepE, ⟨a + 1, by omega⟩)] <:+: C_final :=
    hCF_pair hCB_edge1 (fun heq ↦ hw1_ne_g1 (congrArg Prod.fst heq))
  have hCF_0_trip :
      [(0, ⟨a, by omega⟩), (0, ⟨a + 1, by omega⟩), (0, ⟨a + 2, ha_r⟩)] <:+: C_final :=
    hCF_trip hCB_0_trip (fun heq ↦ hg1_ne0 (congrArg Prod.fst heq))
      (fun heq ↦ hg1_ne0 (congrArg Prod.fst heq))
  have hCF_H_pres : ∀ {p1 p2 : LiftState p L r},
      [p1, p2] <:+: H → p1.2.1 ≠ a → [p1, p2] <:+: C_final := by
    intro p1 p2 hin hp1_ne
    exact hCF_pair (hCB_pair hin fun heq ↦ hp1_ne (congrArg Fin.val (congrArg Prod.snd heq)))
      fun heq ↦ hp1_ne (congrArg Fin.val (congrArg Prod.snd heq))
  have hCF_he_full : ∃ hne : C_final ≠ [],
      C_final.head hne = (0, ⟨0, hr_pos⟩) ∧
      C_final.getLast hne = (0, ⟨r - 1, Nat.sub_lt hr_pos Nat.one_pos⟩) := by
    rcases hH_he with ⟨hneH, hhdH, hlstH⟩
    rcases hCB_he with ⟨hneB, _, hhdB, hlstB⟩
    rcases hCF_he with ⟨hneF, _, hhdF, hlstF⟩
    exact ⟨hneF, hhdF.trans (hhdB.trans hhdH), hlstF.trans (hlstB.trans hlstH)⟩
  let S : ℕ → List (LiftState p L r) := fun q ↦
    if q < p - 1 then (W_vecs.map (fun w ↦ baseCycle (w + (q : ZMod p) • stepE))).flatten
    else (W_vecs.map (fun w ↦ baseCycle (w + v₀))).flatten
  let allList : List (LiftState p L r) := ((List.range p).map S).flatten
  have hCF_perm_all : C_final.Perm allList := by
    have hM1_base :
        M₁.Perm (((List.range (p - 2)).map fun q ↦
          (W_vecs.map (fun w ↦
            baseCycle (w + ((q + 1 : ℕ) : ZMod p) • stepE))).flatten).flatten) := by
      have h1 : M₁.Perm (((List.range (p - 2)).map fun q ↦
          H.map (shiftState (((q + 1 : ℕ) : ZMod p) • stepE))).flatten) := by
        have hrng_eq : p - 3 + 1 = p - 2 := by omega
        have hmap_eq : ((List.range (p - 3 + 1)).map fun q ↦
            H.map (shiftState (((p - 2 - (p - 3) + q : ℕ) : ZMod p) • stepE))) =
          ((List.range (p - 2)).map fun q ↦
            H.map (shiftState (((q + 1 : ℕ) : ZMod p) • stepE))) := by
          rw [hrng_eq]; refine List.map_congr_left fun q _ ↦ ?_
          have hq1 : p - 2 - (p - 3) + q = q + 1 := by omega
          rw [hq1]
        rwa [← hmap_eq]
      refine h1.trans (List.Perm.flatten_congr ?_)
      induction (List.range (p - 2)) with
      | nil => simp
      | cons q tl ih =>
        simp only [List.map_cons, List.forall₂_cons]
        exact ⟨map_shiftState_baseCycle_perm _ hH_perm, ih⟩
    have hCB_base :
        C_B.Perm (((List.range (p - 1)).map S).flatten) := by
      have hrng : List.range (p - 1) = 0 :: (List.range (p - 2)).map (· + 1) := by
        rw [show p - 1 = (p - 2) + 1 by omega, List.range_succ_eq_map]
      rw [hrng, List.map_cons, List.flatten_cons, List.map_map]
      have hS0 : S 0 = (W_vecs.map baseCycle).flatten := by
        have h0lt : 0 < p - 1 := by omega
        simp [S, h0lt]
      have hStl : (List.range (p - 2)).map (S ∘ (· + 1)) =
          (List.range (p - 2)).map fun q ↦
            (W_vecs.map (fun w ↦ baseCycle (w + ((q + 1 : ℕ) : ZMod p) • stepE))).flatten := by
        refine List.map_congr_left fun q hq ↦ ?_
        rw [List.mem_range] at hq
        have hlt : q + 1 < p - 1 := by omega
        simp [S, hlt]
      rw [hS0, hStl]
      exact hCB_perm.trans (hH_perm.append hM1_base)
    have hHlast_base : H_last.Perm (S (p - 1)) := by
      have hnlt : ¬ (p - 1 < p - 1) := lt_irrefl _
      simpa [S, hnlt, H_last] using map_shiftState_baseCycle_perm v₀ hH_perm
    have hrng_p : List.range p = List.range (p - 1) ++ [p - 1] := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, List.range_succ]
    change C_final.Perm ((List.range p).map S |>.flatten)
    rw [hrng_p, List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton]
    exact hCF_perm.trans (hCB_base.append hHlast_base)
  let r' : ℕ := p ^ (p * L - (t + 1))
  have hr'_pos : 0 < r' := pow_pos hp.pos _
  have hS_len : ∀ q : ℕ, (S q).length = W_vecs.length * r := fun q ↦ by
    have hflat_len : ∀ dg : Grid p L,
        ((W_vecs.map (fun w ↦ baseCycle (r := r) (w + dg))).flatten).length =
          W_vecs.length * r := fun dg ↦ by
      rw [List.length_flatten, List.map_map]
      have hconst : W_vecs.map (List.length ∘ fun w ↦ baseCycle (r := r) (w + dg)) =
          List.replicate W_vecs.length r := by
        apply List.ext_getElem <;> simp
      rw [hconst, List.sum_replicate, smul_eq_mul]
    dsimp [S]; split_ifs <;> exact hflat_len _
  have hCF_len : C_final.length = r' := by
    rw [hCF_perm_all.length_eq]
    dsimp [allList]
    rw [List.length_flatten, List.map_map]
    have hconst : (List.range p).map (List.length ∘ S) =
        List.replicate p (W_vecs.length * r) := by
      apply List.ext_getElem <;> simp [hS_len]
    rw [hconst, List.sum_replicate, smul_eq_mul, hW_len]
    dsimp [r, r']
    have hexp : ((L - 1) + ((p - 2) * L - 1)) + (L - t) + 1 = p * L - (t + 1) := by
      have h1L : 1 ≤ L := by omega
      have h1p2L : 1 ≤ (p - 2) * L := Nat.mul_pos (by omega) hL
      have hmul : (p - 2) * L + L + L = p * L := by
        have hp_eq : p = (p - 2) + 2 := by omega
        conv_rhs => rw [hp_eq, add_mul]
        ring
      omega
    calc p * (p ^ ((L - 1) + ((p - 2) * L - 1)) * p ^ (L - t))
        = p ^ (((L - 1) + ((p - 2) * L - 1)) + (L - t)) * p := by
            rw [← pow_add, mul_comm]
      _ = p ^ (((L - 1) + ((p - 2) * L - 1)) + (L - t) + 1) := by rw [← pow_succ]
      _ = p ^ (p * L - (t + 1)) := by rw [hexp]
  have hall_proj_nodup : (allList.map stateProj).Nodup := by
    dsimp [allList]
    rw [List.map_flatten, List.map_map]
    refine nodup_flatten_of_nodup_and_disjoint ?_ ?_
    · intro b hb
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
      rw [List.mem_range] at hq
      have hblk_nd : ∀ dg : Grid p L,
          (∀ w₁ ∈ W_vecs, ∀ w₂ ∈ W_vecs,
            normLastZ (w₁ + dg).1 = normLastZ (w₂ + dg).1 → (w₁ + dg).2 = (w₂ + dg).2 →
            w₁ = w₂) →
          (((W_vecs.map (fun w ↦ baseCycle (r := r) (w + dg))).flatten).map stateProj).Nodup := by
        intro dg hinj
        rw [List.map_flatten, List.map_map]
        refine nodup_flatten_of_nodup_and_disjoint ?_ ?_
        · intro sub hsub
          obtain ⟨w, _, rfl⟩ := List.mem_map.mp hsub
          dsimp only [Function.comp_def]
          rw [baseCycle_def, List.map_map]
          exact (List.nodup_finRange r).map fun i₁ i₂ heq ↦ by
            dsimp only [Function.comp_def] at heq
            rw [stateProj_apply, stateProj_apply] at heq
            exact congrArg Prod.snd heq
        · rw [List.pairwise_iff_getElem]
          intro i j hi hj hij
          rw [List.length_map] at hi hj
          rw [List.getElem_map, List.getElem_map]
          intro x hx₁ hx₂
          obtain ⟨s₁, hs₁, rfl⟩ := List.mem_map.mp hx₁
          obtain ⟨s₂, hs₂, heq⟩ := List.mem_map.mp hx₂
          dsimp only at hs₁ hs₂; rw [baseCycle_def] at hs₁ hs₂
          obtain ⟨i₁, _, rfl⟩ := List.mem_map.mp hs₁
          obtain ⟨i₂, _, rfl⟩ := List.mem_map.mp hs₂
          rw [stateProj_apply, stateProj_apply] at heq
          have hp1 := congrArg (Prod.fst ∘ Prod.fst) heq
          have hp2 := congrArg (Prod.snd ∘ Prod.fst) heq
          dsimp only [Function.comp_def] at hp1 hp2
          have hweq := (hinj W_vecs[j] (List.getElem_mem hj)
            W_vecs[i] (List.getElem_mem hi) hp1 hp2).symm
          have hW_inj := List.nodup_iff_injective_getElem.mp hW_nd
          exact hij.ne (congrArg Fin.val (@hW_inj ⟨i, hi⟩ ⟨j, hj⟩ hweq))
      dsimp [S]
      split_ifs with hql
      · refine hblk_nd ((q : ZMod p) • stepE) fun w₁ hw₁ w₂ hw₂ hZ hY ↦ ?_
        have hstepE_fst : stepE.1 = 0 := by
          ext c; dsimp [stepE]; rw [newtonVec_fst, newtonBlockZ_succ]; simp
        have hlast1 : (w₁ + (q : ZMod p) • stepE).1 lastC = 0 := by
          rw [grid_add_fst, (hW_slice w₁ hw₁).1, grid_smul_fst, hstepE_fst,
            Pi.zero_apply, mul_zero, add_zero]
        have hlast2 : (w₂ + (q : ZMod p) • stepE).1 lastC = 0 := by
          rw [grid_add_fst, (hW_slice w₂ hw₂).1, grid_smul_fst, hstepE_fst,
            Pi.zero_apply, mul_zero, add_zero]
        rw [normLastZ_eq_self_of_last_zero hL hlast1,
          normLastZ_eq_self_of_last_zero hL hlast2] at hZ
        have hZ' : w₁.1 = w₂.1 := by
          ext c
          have hc := congrFun hZ c
          simpa only [grid_add_fst, grid_smul_fst, hstepE_fst, Pi.zero_apply,
            mul_zero, add_zero] using hc
        exact Prod.ext hZ' (add_right_cancel hY)
      · refine hblk_nd v₀ fun w₁ hw₁ w₂ hw₂ hZ hY ↦ ?_
        have hlast1 : (w₁ + v₀).1 lastC = step := by
          rw [grid_add_fst, (hW_slice w₁ hw₁).1, zero_add]
          dsimp [v₀]; rw [newtonVec_fst, newtonBlockZ_zero, Pi.single_eq_same]
        have hlast2 : (w₂ + v₀).1 lastC = step := by
          rw [grid_add_fst, (hW_slice w₂ hw₂).1, zero_add]
          dsimp [v₀]; rw [newtonVec_fst, newtonBlockZ_zero, Pi.single_eq_same]
        have hZ' : w₁.1 = w₂.1 := by
          ext c
          have hc := congrFun hZ c
          rw [normLastZ_apply_of_pos hL, normLastZ_apply_of_pos hL] at hc
          change (w₁ + v₀).1 c - (w₁ + v₀).1 lastC = (w₂ + v₀).1 c - (w₂ + v₀).1 lastC at hc
          rw [hlast1, hlast2, grid_add_fst, grid_add_fst] at hc
          linear_combination hc
        exact Prod.ext hZ' (add_right_cancel hY)
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.length_map, List.length_range] at hi hj
      simp only [Function.comp_def, List.getElem_map, List.getElem_range]
      intro x hx₁ hx₂
      have hcoord : ∀ q < p, ∀ y ∈ (S q).map stateProj,
          y.1.2 ⟨0, by omega⟩ lastC = (q : ZMod p) * step := by
        intro q hq y hy
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy
        dsimp [S] at hs
        split_ifs at hs with hql
        · rw [List.mem_flatten] at hs
          obtain ⟨blk, hblk, hs_blk⟩ := hs
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hblk
          rw [baseCycle_def] at hs_blk
          obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hs_blk
          rw [stateProj_apply, grid_add_snd, grid_smul_snd, (hW_slice w hw).2, zero_add]
          dsimp [stepE]; rw [newtonVec_snd]; dsimp only
          rw [Pi.single_eq_same, newtonBlockY_def]; simp
        · have hqp : q = p - 1 := by omega
          subst hqp
          rw [List.mem_flatten] at hs
          obtain ⟨blk, hblk, hs_blk⟩ := hs
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hblk
          rw [baseCycle_def] at hs_blk
          obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hs_blk
          rw [stateProj_apply, grid_add_snd, (hW_slice w hw).2, zero_add]
          dsimp [v₀]; rw [newtonVec_snd]; dsimp only
          rw [Pi.single_eq_same, newtonBlockY_zero_of_val_zero step rfl]
          have hneg1 : (-1 : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
            rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, ZMod.natCast_self, zero_sub]
          rw [← hneg1]; ring
      have h1 := hcoord i hi x hx₁
      have h2 := hcoord j hj x hx₂
      have hcast_eq : (i : ZMod p) = (j : ZMod p) := mul_right_cancel₀ hstep_ne (h1.symm.trans h2)
      have hval := congrArg ZMod.val hcast_eq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval
      exact hij.ne hval
  have hCF_proj_nodup : (C_final.map stateProj).Nodup :=
    (hCF_perm_all.map stateProj).nodup_iff.mpr hall_proj_nodup
  let X' : Fin r' → Fin (p * L) → ZMod p :=
    fun i ↦ evalLiftState X (C_final[i.1]'(by omega))
  have hineq' :
      Pairwise (fun i j ↦ Necklace.mk (sdsExtend p (X' i)) ≠ Necklace.mk (sdsExtend p (X' j))) := by
    intro i j hij hneck
    have hneck' :
        Necklace.mk (sdsPolyDiffLift p L
          (C_final[i.1]'(by omega)).1.1 (C_final[i.1]'(by omega)).1.2
          (X (C_final[i.1]'(by omega)).2)) =
        Necklace.mk (sdsPolyDiffLift p L
          (C_final[j.1]'(by omega)).1.1 (C_final[j.1]'(by omega)).1.2
          (X (C_final[j.1]'(by omega)).2)) := by
      simpa only [X', evalLiftState_def, sdsPolyDiffLift_def] using hneck
    obtain ⟨hZ, hY, hidx⟩ :=
      eq_of_necklace_sdsPolyDiffLift_eq (p := p) (t := t) (by omega : 1 ≤ t) hineq hneck'
    have hproj_eq :
        stateProj (C_final[i.1]'(by omega)) = stateProj (C_final[j.1]'(by omega)) := by
      rw [stateProj_def, stateProj_def]; exact Prod.ext (Prod.ext hZ hY) hidx
    have hinj := List.nodup_iff_injective_getElem.mp hCF_proj_nodup
    have hi_len : i.1 < (C_final.map stateProj).length := by simp [hCF_len, i.2]
    have hj_len : j.1 < (C_final.map stateProj).length := by simp [hCF_len, j.2]
    have hget : (C_final.map stateProj)[i.1]'hi_len =
        (C_final.map stateProj)[j.1]'hj_len := by
      simpa only [List.getElem_map] using hproj_eq
    have heq_idx : (⟨i.1, hi_len⟩ : Fin (C_final.map stateProj).length) = ⟨j.1, hj_len⟩ :=
      @hinj ⟨i.1, hi_len⟩ ⟨j.1, hj_len⟩ hget
    have hi_eq := congrArg (Fin.val : Fin (C_final.map stateProj).length → ℕ) heq_idx
    exact hij (Fin.ext hi_eq)
  have hstep' : ∀ i : Fin r',
      hammingDist (X' i) (X' ⟨(i.1 + 1) % r', Nat.mod_lt _ hr'_pos⟩) = 1 := by
    intro i
    obtain ⟨hneF, hchF, hwrapF⟩ := isValidCycle_iff.mp hCF_val
    have hm_lt : (i.1 + 1) % r' < C_final.length := by rw [hCF_len]; exact Nat.mod_lt _ hr'_pos
    by_cases hi1 : i.1 + 1 < r'
    · have hmod : (i.1 + 1) % r' = i.1 + 1 := Nat.mod_eq_of_lt hi1
      have hrel := List.isChain_iff_getElem.mp hchF i.1 (by omega : i.1 + 1 < C_final.length)
      rw [liftAdj_def] at hrel
      change hammingDist (evalLiftState X (C_final[i.1]'(by omega)))
        (evalLiftState X (C_final[(i.1 + 1) % r']'hm_lt)) = 1
      simpa only [hmod] using hrel
    · have hilast : i.1 = r' - 1 := by omega
      have hmod : (i.1 + 1) % r' = 0 := by rw [hilast, Nat.sub_add_cancel hr'_pos, Nat.mod_self]
      have hlast_eq : C_final[i.1]'(by omega) = C_final.getLast hneF := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      have hhd_eq : C_final[(i.1 + 1) % r']'hm_lt = C_final.head hneF := by
        rw [List.head_eq_getElem]; congr 1
      rw [liftAdj_def] at hwrapF
      change hammingDist (evalLiftState X (C_final[i.1]'(by omega)))
        (evalLiftState X (C_final[(i.1 + 1) % r']'hm_lt)) = 1
      rw [hlast_eq, hhd_eq]
      exact hwrapF
  have hX0' : X' ⟨0, hr'_pos⟩ = 0 := by
    rcases hCF_he_full with ⟨hneF, hhdF, -⟩
    have h0eq : C_final[0]'(by omega) = (0, ⟨0, hr_pos⟩) := by
      rw [← List.head_eq_getElem hneF]; exact hhdF
    change evalLiftState X (C_final[0]'(by omega)) = 0
    rw [h0eq]
    exact evalLiftState_zero_zero hr_pos (fun c ↦ congrFun hX0_r c)
  have hXlast' : ∀ c : Fin (p * L), X' ⟨r' - 1, Nat.sub_lt hr'_pos Nat.one_pos⟩ c =
      if c.1 = p * L - 1 then ((p - 1 : ℕ) : ZMod p) else 0 := by
    intro c
    rcases hCF_he_full with ⟨hneF, -, hlstF⟩
    have hlast_eq : C_final[r' - 1]'(by omega : r' - 1 < C_final.length) =
        (0, ⟨r - 1, Nat.sub_lt hr_pos Nat.one_pos⟩) := by
      have hget := (List.getLast_eq_getElem hneF).symm.trans hlstF
      rw [← hget]; congr 1; omega
    have hL_pow : 0 < p ^ (t - 1) := hL
    change evalLiftState X (C_final[r' - 1]'(by omega : r' - 1 < C_final.length)) c = _
    rw [hlast_eq, evalLiftState_apply, polyDiffLift_apply]
    simp only [hL_pow, ↓reduceDIte, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero, zero_add]
    have hiff : (c.1 / L = p - 1 ∧ c.1 % L = L - 1) ↔ c.1 = p * L - 1 := by
      have hdiv := Nat.div_add_mod c.1 L
      have hclt : c.1 < p * L := c.2
      have hmodlt : c.1 % L < L := Nat.mod_lt c.1 hL
      have hpL : (p - 1) * L + (L - 1) = p * L - 1 := by
        have hp_eq : p = (p - 1) + 1 := by omega
        calc (p - 1) * L + (L - 1) = (p - 1) * L + L - 1 := by omega
          _ = ((p - 1) + 1) * L - 1 := by rw [add_mul, one_mul]
          _ = p * L - 1 := by rw [← hp_eq]
      constructor
      · rintro ⟨hd, hm⟩
        rw [hd, hm] at hdiv
        linarith [hpL]
      · intro heq
        have hlt_sub : p * L - 1 < p * L := Nat.sub_lt (Nat.mul_pos hp.pos hL) Nat.one_pos
        rw [heq, ← hpL, mul_comm (p - 1) L]
        exact ⟨by rw [Nat.mul_add_div hL, Nat.div_eq_of_lt (by omega : L - 1 < L), add_zero],
          by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : L - 1 < L)]⟩
    by_cases hcp : c.1 = p * L - 1
    · have hpair : c.1 / p ^ (t - 1) = p - 1 ∧ c.1 % p ^ (t - 1) = L - 1 := hiff.mpr hcp
      have hdiv : c.1 / p ^ (t - 1) = p - 1 := hpair.1
      have hmod : c.1 % p ^ (t - 1) = L - 1 := hpair.2
      simp only [hdiv, ↓reduceIte]
      rw [hXlast_r]
      simp only [hmod, ↓reduceIte]
      simp only [hcp, ↓reduceIte]
    · simp only [hcp, ↓reduceIte]
      by_cases hk : c.1 / p ^ (t - 1) = p - 1
      · simp only [hk, ↓reduceIte]
        rw [hXlast_r]
        have hne : c.1 % p ^ (t - 1) ≠ L - 1 := fun hm ↦ hcp (hiff.mp ⟨hk, hm⟩)
        simp [hne]
      · simp [hk]
  obtain ⟨a', ha', hCF_a0, hCF_a1, hCF_a2⟩ := getElem_of_infix_triple hCF_0_trip
  have ha'_r' : a' + 2 < r' := hCF_len ▸ ha'
  have hdiff_run : ∀ (i₁ i₂ : Fin r),
      (∀ c : Fin L, X i₂ c = X i₁ c + if c.1 = L - 1 then step else 0) →
      ∀ c : Fin (p * L), evalLiftState X (0, i₂) c =
        evalLiftState X (0, i₁) c + if c.1 = p * L - 1 then step else 0 := by
    intro i₁ i₂ hstep_i c
    have hsubX : X i₂ - X i₁ = Pi.single lastC step := by
      ext d; rw [Pi.sub_apply, hstep_i d]; by_cases hd : d = lastC
      · subst hd; simp [lastC]
      · have hne : d.1 ≠ L - 1 := fun h ↦ hd (Fin.ext h)
        simp [hd, hne]
    have hdiff := polyDiffLift_fixed_step hp3 hL lastC step
    have hsub : evalLiftState X (0, i₂) - evalLiftState X (0, i₁) =
        polyDiffLift p L 0 0 (X i₂ - X i₁) := by
      rw [evalLiftState_apply, evalLiftState_apply, polyDiffLift_sub, sub_self, sub_self]
    rw [hsubX, hdiff] at hsub
    have hc := congrFun hsub c
    rw [Pi.sub_apply] at hc
    have hidx_eq : (p - 1) * L + lastC.1 = p * L - 1 := by
      have hp_eq : p = (p - 1) + 1 := by omega
      dsimp [lastC]
      calc (p - 1) * L + (L - 1) = (p - 1) * L + L - 1 := by omega
        _ = ((p - 1) + 1) * L - 1 := by rw [add_mul, one_mul]
        _ = p * L - 1 := by rw [← hp_eq]
    have hlt_sub : (p - 1) * L + lastC.1 < p * L := by
      rw [hidx_eq]; exact Nat.sub_lt (Nat.mul_pos hp.pos hL) Nat.one_pos
    by_cases hcp : c.1 = p * L - 1
    · have hc_eq : c = ⟨(p - 1) * L + lastC.1, hlt_sub⟩ := Fin.ext (by rw [hcp, ← hidx_eq])
      have hc_pi :
          (Pi.single ⟨(p - 1) * L + lastC.1, hlt_sub⟩ step :
            Fin (p * L) → ZMod p) c = step := by
        rw [hc_eq, Pi.single_eq_same]
      rw [hc_pi] at hc
      simp only [hcp, ↓reduceIte]
      linear_combination hc
    · have hc_ne : c ≠ ⟨(p - 1) * L + lastC.1, hlt_sub⟩ :=
        fun h ↦ hcp ((congrArg Fin.val h).trans hidx_eq)
      simp only [Pi.single_eq_of_ne hc_ne] at hc
      simp only [hcp, ↓reduceIte, add_zero]
      exact (sub_eq_zero.mp hc)
  have ha1' : ∀ c : Fin (p * L),
      X' ⟨a' + 1, Nat.lt_of_succ_lt ha'_r'⟩ c =
        X' ⟨a', Nat.lt_trans (Nat.lt_succ_self a') (Nat.lt_of_succ_lt ha'_r')⟩ c +
          if c.1 = p * L - 1 then step else 0 := by
    change ∀ c : Fin (p * L), evalLiftState X (C_final[a' + 1]'(by omega)) c =
      evalLiftState X (C_final[a']'(by omega)) c + if c.1 = p * L - 1 then step else 0
    rw [hCF_a0, hCF_a1]
    exact hdiff_run ⟨a, by omega⟩ ⟨a + 1, by omega⟩ ha1_r
  have ha2' : ∀ c : Fin (p * L),
      X' ⟨a' + 2, ha'_r'⟩ c =
        X' ⟨a' + 1, Nat.lt_of_succ_lt ha'_r'⟩ c +
          if c.1 = p * L - 1 then step else 0 := by
    change ∀ c : Fin (p * L), evalLiftState X (C_final[a' + 2]'(by omega)) c =
      evalLiftState X (C_final[a' + 1]'(by omega)) c + if c.1 = p * L - 1 then step else 0
    rw [hCF_a1, hCF_a2]
    exact hdiff_run ⟨a + 1, by omega⟩ ⟨a + 2, ha_r⟩ ha2_r
  have hcov' : ∀ c : Fin (p * L), ∃ (m' : ℕ) (hm' : m' + 1 < r'),
      m' ≠ a' ∧ m' ≠ a' + 1 ∧
      X' ⟨m', Nat.lt_of_succ_lt hm'⟩ c ≠ X' ⟨m' + 1, hm'⟩ c := by
    intro j
    let k₀ : ℕ := j.1 / L
    let c : Fin L := ⟨j.1 % L, Nat.mod_lt _ hL⟩
    have hk₀_lt : k₀ < p := (Nat.div_lt_iff_lt_mul hL).mpr j.2
    have hj_val : k₀ * L + c.1 = j.1 := by
      have h := Nat.div_add_mod j.1 L; dsimp [k₀, c]; linarith [mul_comm L (j.1 / L)]
    have hj_fin : j = ⟨k₀ * L + c.1, hj_val.symm ▸ j.2⟩ := Fin.ext hj_val.symm
    by_cases hk_last : k₀ = p - 1
    · obtain ⟨m, hm, δ, _hδW, _hδne0, hma, hma1, hedg, hX_diff⟩ := hlast_block c
      have hedg_CF := hCF_H_pres hedg hma
      obtain ⟨m', hm', hm0, hm1⟩ := getElem_of_infix_pair hedg_CF
      have hm'_r' : m' + 1 < r' := hCF_len ▸ hm'
      have hm'_nea : m' ≠ a' := fun heq ↦ hma (by
        subst heq; exact congrArg Fin.val (congrArg Prod.snd (hm0.symm.trans hCF_a0)))
      have hm'_nea1 : m' ≠ a' + 1 := fun heq ↦ hma1 (by
        subst heq; exact congrArg Fin.val (congrArg Prod.snd (hm0.symm.trans hCF_a1)))
      refine ⟨m', hm'_r', hm'_nea, hm'_nea1, ?_⟩
      change evalLiftState X (C_final[m']'(by omega)) j ≠
        evalLiftState X (C_final[m' + 1]'(by omega)) j
      rw [hm0, hm1, evalLiftState_apply, evalLiftState_apply,
        polyDiffLift_apply, polyDiffLift_apply]
      intro heq
      have hL_pow : 0 < p ^ (t - 1) := hL
      have hkdiv : j.1 / p ^ (t - 1) = p - 1 := hk_last
      simp only [hL_pow, ↓reduceDIte, hkdiv, ↓reduceIte] at heq
      exact hX_diff (by simpa [c] using add_left_cancel heq)
    · by_cases h1last : (k₀, c) = (1, lastC)
      · have hk1 : k₀ = 1 := congrArg Prod.fst h1last
        have hcl : c = lastC := congrArg Prod.snd h1last
        obtain ⟨m', hm', hm0, hm1⟩ := getElem_of_infix_pair hCF_edge1
        have hm'_r' : m' + 1 < r' := hCF_len ▸ hm'
        have hm'_nea : m' ≠ a' := fun heq ↦ hw1_ne0 (by
          subst heq; exact congrArg Prod.fst (hm0.symm.trans hCF_a0))
        have hm'_nea1 : m' ≠ a' + 1 := fun heq ↦ hw1_ne0 (by
          subst heq; exact congrArg Prod.fst (hm0.symm.trans hCF_a1))
        refine ⟨m', hm'_r', hm'_nea, hm'_nea1, ?_⟩
        change evalLiftState X (C_final[m']'(by omega)) j ≠
          evalLiftState X (C_final[m' + 1]'(by omega)) j
        rw [hm0, hm1]
        have hj_eq : j = ⟨1 * L + lastC.1, hj_1last⟩ :=
          Fin.ext (by dsimp only; rw [← hk1, ← hcl]; exact hj_val.symm)
        rw [hj_eq]
        exact hB_jmp1.2
      · by_cases h0last : (k₀, c) = (0, lastC)
        · have hk0 : k₀ = 0 := congrArg Prod.fst h0last
          have hcl : c = lastC := congrArg Prod.snd h0last
          obtain ⟨m', hm', hm0, hm1⟩ := getElem_of_infix_pair hCF_edge0
          have hm'_r' : m' + 1 < r' := hCF_len ▸ hm'
          have hm'_nea : m' ≠ a' := fun heq ↦ hg1_ne0 (by
            subst heq; exact congrArg Prod.fst (hm0.symm.trans hCF_a0))
          have hm'_nea1 : m' ≠ a' + 1 := fun heq ↦ hg1_ne0 (by
            subst heq; exact congrArg Prod.fst (hm0.symm.trans hCF_a1))
          refine ⟨m', hm'_r', hm'_nea, hm'_nea1, ?_⟩
          change evalLiftState X (C_final[m']'(by omega)) j ≠
            evalLiftState X (C_final[m' + 1]'(by omega)) j
          rw [hm0, hm1]
          have hj_eq : j = ⟨0 * L + lastC.1, hj_0last⟩ :=
            Fin.ext (by dsimp only; rw [← hk0, ← hcl]; exact hj_val.symm)
          rw [hj_eq]
          exact hC_jmp1.2
        · have hax_val : isValidAxis p L (k₀, c) := by
            rw [isValidAxis_def]
            by_cases hk0 : k₀ = 0
            · left
              change k₀ = 0 ∧ c.1 < L - 1
              refine ⟨hk0, ?_⟩
              have hc_ne_last : c ≠ lastC := fun hc ↦ h0last (Prod.ext hk0 hc)
              have hc_val : c.1 ≠ L - 1 := fun hv ↦ hc_ne_last (Fin.ext hv)
              have hc_lt : c.1 < L := c.2
              exact Nat.lt_of_le_of_ne (Nat.le_pred_of_lt hc_lt) hc_val
            · right
              change 1 ≤ k₀ ∧ k₀ < p - 1
              exact ⟨Nat.pos_of_ne_zero hk0,
                Nat.lt_of_le_of_ne (Nat.le_pred_of_lt hk₀_lt) hk_last⟩
          obtain ⟨p1, p2, hedg, _hp1W, _hp1u, hp1a, hp1a1, _hj_cov, _hadj, hp_diff⟩ :=
            hcov_all k₀ c hax_val h1last
          have hedg_CF := hCF_H_pres hedg hp1a
          obtain ⟨m', hm', hm0, hm1⟩ := getElem_of_infix_pair hedg_CF
          have hm'_r' : m' + 1 < r' := hCF_len ▸ hm'
          have hm'_nea : m' ≠ a' := fun heq ↦ hp1a (by
            subst heq; exact congrArg Fin.val (congrArg Prod.snd (hm0.symm.trans hCF_a0)))
          have hm'_nea1 : m' ≠ a' + 1 := fun heq ↦ hp1a1 (by
            subst heq; exact congrArg Fin.val (congrArg Prod.snd (hm0.symm.trans hCF_a1)))
          refine ⟨m', hm'_r', hm'_nea, hm'_nea1, ?_⟩
          change evalLiftState X (C_final[m']'(by omega)) j ≠
            evalLiftState X (C_final[m' + 1]'(by omega)) j
          rw [hm0, hm1, hj_fin]
          exact hp_diff
  have hL_eq : p * L = p ^ (t + 1 - 1) := by
    dsimp [L]
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ t)]
  have hr_eq : r' = p ^ (p ^ (t + 1 - 1) - (t + 1)) := by
    dsimp [r']
    rw [show p * L = p ^ t from hL_eq]
  exact isRecursiveSeedArrangement_of_cast (by omega) hp3 hr'_pos hL_eq hr_eq X'
    hineq' hstep' hX0' hXlast' ⟨a', ha'_r', ⟨step, hstep_ne, ha1', ha2'⟩, hcov'⟩

end RecursiveStep

end Papers.arxiv_2607_13588
