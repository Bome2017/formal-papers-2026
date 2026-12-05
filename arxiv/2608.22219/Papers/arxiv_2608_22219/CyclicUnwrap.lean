module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolás Honorato-Droguett, "Linear-Time
   Transformations Between Connectivity Maintenance and Points Spreading on Linear and Cyclic
   Domains", arXiv:2608.22219, https://arxiv.org/abs/2608.22219. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22219.BasicLemmas

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cyclic Unwrapping and Claim 1

This module proves Claim 1 of `arXiv:2608.22219` (Section 3) and constructs aligned unwrapped
order-preserving optimal lifts on `AddCircle L`:

* `claim_not_crossing_origin_conn` / `claim_not_crossing_origin_spread`: for both objectives
  (`cost₁` and `cost∞`) and both cyclic problems, there exists an optimal solution `Q`, shortest
  displacements `d`, and a point `x ∈ AddCircle L` not crossed by any movement arc.
* `exists_unwrapped_optimal_cyclicConn` / `exists_unwrapped_optimal_cyclicSpread`: from Claim 1
  and the line rearrangement inequality, any sorted cyclic lift `P_lift` admits a sorted optimal
  lift `Q_lift` aligned with `P_lift` satisfying
  `dist (P_lift i) (Q_lift i) = |Q_lift i - P_lift i|`.
-/

public section

namespace Papers.arxiv_2608_22219

/-! ### Helper Lemmas on Cyclic Shifts and Monotone Lifts -/

/-- If every non-wrapping cyclic gap of `X : Fin n → ℝ` is nonnegative, then `X` is monotone. -/
theorem monotone_of_cyclicGap_nonneg {n : ℕ} {L : ℝ} {X : Fin n → ℝ}
    (hgap : ∀ i : Fin n, 0 ≤ cyclicGap L X i) : Monotone X := by
  intro a b hab
  suffices ∀ k : ℕ, ∀ (ha : a.1 + k < n), X a ≤ X ⟨a.1 + k, ha⟩ by
    have heq : b = ⟨a.1 + (b.1 - a.1), by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq]
    exact this (b.1 - a.1) (by omega)
  intro k
  induction k with
  | zero => intro _; exact le_rfl
  | succ k ih =>
    intro ha
    have ha' : a.1 + k < n := by omega
    have hstep := hgap ⟨a.1 + k, ha'⟩
    rw [cyclicGap_lt L X ⟨a.1 + k, ha'⟩ ha] at hstep
    have hidx : (⟨(⟨a.1 + k, ha'⟩ : Fin n).1 + 1, ha⟩ : Fin n) = ⟨a.1 + (k + 1), ha⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hidx] at hstep
    linarith [ih ha']

/-- Cyclic shift permutation `i ↦ (i + s) mod n` on `Fin n` (`0 < n`). -/
def rotPerm {n : ℕ} (hn : 0 < n) (s : ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨(i.1 + s) % n, Nat.mod_lt _ hn⟩
  invFun i := ⟨(i.1 + (n - s % n)) % n, Nat.mod_lt _ hn⟩
  left_inv i := by
    apply Fin.ext; dsimp only
    have hm : s % n < n := Nat.mod_lt s hn
    have hdiv := Nat.div_add_mod s n
    have h1 : ((i.1 + s) % n + (n - s % n)) % n = (i.1 + s + (n - s % n)) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : i.1 + s + (n - s % n) = i.1 + n * (s / n + 1) := by
      rw [mul_add, mul_one]
      omega
    rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]
  right_inv i := by
    apply Fin.ext; dsimp only
    have hm : s % n < n := Nat.mod_lt s hn
    have hdiv := Nat.div_add_mod s n
    have h1 : ((i.1 + (n - s % n)) % n + s) % n = (i.1 + (n - s % n) + s) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : i.1 + (n - s % n) + s = i.1 + n * (s / n + 1) := by
      rw [mul_add, mul_one]
      omega
    rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]

/-- Equation lemma for `rotPerm` application. -/
theorem rotPerm_apply {n : ℕ} (hn : 0 < n) (s : ℕ) (i : Fin n) :
    (rotPerm hn s i).1 = (i.1 + s) % n := by rfl

/-! ### Shortest Displacements and Open Movement Arcs -/

/-- Every pair of points `p, q ∈ AddCircle L` (`0 < L`) admits a signed shortest displacement
`d ∈ [-L/2, L/2]` with `p + d = q` and `|d| = dist p q`. -/
theorem exists_isShortestDisp {L : ℝ} (hL : 0 < L) (p q : AddCircle L) :
    ∃ d : ℝ, IsShortestDisp L p q d ∧ |d| = dist p q := by
  set t := cwArc L hL p q with ht_def
  have ht_mem : t ∈ Set.Ico 0 L := cwArc_mem_Ico hL p q
  by_cases hhalf : t ≤ L / 2
  · refine ⟨t, isShortestDisp_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [abs_of_nonneg ht_mem.1]
      exact hhalf
    · rw [ht_def, coe_cwArc hL p q]
      abel
    · have habs : |t| ≤ |L| / 2 := by
        rw [abs_of_nonneg ht_mem.1, abs_of_pos hL]
        exact hhalf
      rw [dist_comm, dist_eq_norm, ← coe_cwArc hL p q, ← ht_def,
        (AddCircle.norm_coe_eq_abs_iff L hL.ne').mpr habs]
  · push Not at hhalf
    refine ⟨t - L, isShortestDisp_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [abs_of_neg (by linarith [ht_mem.2])]
      linarith
    · rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero, ht_def, coe_cwArc hL p q]
      abel
    · have habs : |t - L| ≤ |L| / 2 := by
        rw [abs_of_neg (by linarith [ht_mem.2]), abs_of_pos hL]
        linarith
      rw [dist_comm, dist_eq_norm, ← coe_cwArc hL p q, ← ht_def]
      have hcoe : (t : AddCircle L) = ((t - L : ℝ) : AddCircle L) := by
        rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
      rw [hcoe, (AddCircle.norm_coe_eq_abs_iff L hL.ne').mpr habs]

/-- If `d` is a shortest displacement from `p` to `q` (`0 < L`), then `dist p q = |d|`. -/
theorem dist_eq_abs_of_isShortestDisp {L : ℝ} (hL : 0 < L) {p q : AddCircle L} {d : ℝ}
    (hd : IsShortestDisp L p q d) : dist p q = |d| := by
  obtain ⟨hle, hadd⟩ := isShortestDisp_iff.mp hd
  have hsub : q - p = (d : AddCircle L) := by rw [← hadd]; abel
  rw [dist_comm, dist_eq_norm, hsub,
    (AddCircle.norm_coe_eq_abs_iff L hL.ne').mpr (by rw [abs_of_pos hL]; exact hle)]

private theorem isOpen_cwOpenArc {L : ℝ} (hL : 0 < L) (p : AddCircle L) (d : ℝ) :
    IsOpen { x : AddCircle L | 0 < d ∧ ∃ t : ℝ, 0 < t ∧ t < d ∧ x = p + (t : AddCircle L) } := by
  rw [Metric.isOpen_iff]
  rintro x ⟨hd, t, ht0, htd, rfl⟩
  have hdt_pos : 0 < d - t := by linarith
  refine ⟨min (min t (d - t)) (L / 4), lt_min (lt_min ht0 hdt_pos) (by linarith), ?_⟩
  intro y hy
  rw [Metric.mem_ball] at hy
  obtain ⟨s, hs, hsabs⟩ := exists_isShortestDisp hL (p + (t : AddCircle L)) y
  obtain ⟨_, hsadd⟩ := isShortestDisp_iff.mp hs
  have hs_lt : |s| < min (min t (d - t)) (L / 4) := by
    rw [hsabs, dist_comm]
    exact hy
  have hs_t : |s| < t := lt_of_lt_of_le hs_lt (le_trans (min_le_left _ _) (min_le_left _ _))
  have hs_dt : |s| < d - t := lt_of_lt_of_le hs_lt (le_trans (min_le_left _ _) (min_le_right _ _))
  have hsb := abs_lt.mp hs_t
  have hsdt := abs_lt.mp hs_dt
  refine ⟨hd, t + s, by linarith, by linarith, ?_⟩
  rw [← hsadd, AddCircle.coe_add, add_assoc]

private theorem isOpen_ccwOpenArc {L : ℝ} (hL : 0 < L) (p : AddCircle L) (d : ℝ) :
    IsOpen { x : AddCircle L | d < 0 ∧ ∃ t : ℝ, d < t ∧ t < 0 ∧ x = p + (t : AddCircle L) } := by
  rw [Metric.isOpen_iff]
  rintro x ⟨hd, t, hdt, ht0, rfl⟩
  have hneg_t : 0 < -t := by linarith
  have htd_pos : 0 < t - d := by linarith
  refine ⟨min (min (-t) (t - d)) (L / 4), lt_min (lt_min hneg_t htd_pos) (by linarith), ?_⟩
  intro y hy
  rw [Metric.mem_ball] at hy
  obtain ⟨s, hs, hsabs⟩ := exists_isShortestDisp hL (p + (t : AddCircle L)) y
  obtain ⟨_, hsadd⟩ := isShortestDisp_iff.mp hs
  have hs_lt : |s| < min (min (-t) (t - d)) (L / 4) := by
    rw [hsabs, dist_comm]
    exact hy
  have hs_t : |s| < -t := lt_of_lt_of_le hs_lt (le_trans (min_le_left _ _) (min_le_left _ _))
  have hs_dt : |s| < t - d := lt_of_lt_of_le hs_lt (le_trans (min_le_left _ _) (min_le_right _ _))
  have hsb := abs_lt.mp hs_t
  have hsdt := abs_lt.mp hs_dt
  refine ⟨hd, t + s, by linarith, by linarith, ?_⟩
  rw [← hsadd, AddCircle.coe_add, add_assoc]

private theorem no_cycle_strict_improvement {n : ℕ} (hn : 0 < n) {L : ℝ} (obj : Objective)
    {P Q : Fin n → AddCircle L} {Feas : (Fin n → AddCircle L) → Prop}
    (hperm : ∀ σ : Equiv.Perm (Fin n), Feas Q → Feas (Q ∘ σ))
    (hFeas : Feas Q)
    (hopt : ∀ Q', Feas Q' → cyclicCost L obj P Q ≤ cyclicCost L obj P Q')
    (hmin1 : ∀ Q', Feas Q' → cyclicCost L obj P Q' = cyclicCost L obj P Q →
      cyclicCostOne L P Q ≤ cyclicCostOne L P Q')
    (f : Fin n → Fin n) (hf : ∀ i : Fin n, dist (P i) (Q (f i)) < dist (P (f i)) (Q (f i))) :
    False := by
  classical
  have hex_rep : ∃ k : ℕ, 0 < k ∧ ∃ s : ℕ, f^[s + k] ⟨0, hn⟩ = f^[s] ⟨0, hn⟩ := by
    have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
    obtain ⟨a, b, hab, heq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (n + 1) ↦ f^[i.1] ⟨0, hn⟩) hcard
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · refine ⟨b.1 - a.1, Nat.sub_pos_of_lt hlt, a.1, ?_⟩
      rw [Nat.add_sub_of_le hlt.le]
      exact heq.symm
    · refine ⟨a.1 - b.1, Nat.sub_pos_of_lt hgt, b.1, ?_⟩
      rw [Nat.add_sub_of_le hgt.le]
      exact heq
  let k : ℕ := Nat.find hex_rep
  have hk_spec : 0 < k ∧ ∃ s : ℕ, f^[s + k] ⟨0, hn⟩ = f^[s] ⟨0, hn⟩ := Nat.find_spec hex_rep
  have hk_pos : 0 < k := hk_spec.1
  obtain ⟨s, hs⟩ := hk_spec.2
  let v : Fin k → Fin n := fun m ↦ f^[s + m.1] ⟨0, hn⟩
  have hv_inj : Function.Injective v := by
    intro m₁ m₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hlt_k : m₂.1 - m₁.1 < k := by omega
      have hpos : 0 < m₂.1 - m₁.1 := Nat.sub_pos_of_lt hlt
      refine Nat.find_min hex_rep hlt_k ⟨hpos, s + m₁.1, ?_⟩
      rw [show s + m₁.1 + (m₂.1 - m₁.1) = s + m₂.1 by omega]
      exact heq.symm
    · have hlt_k : m₁.1 - m₂.1 < k := by omega
      have hpos : 0 < m₁.1 - m₂.1 := Nat.sub_pos_of_lt hgt
      refine Nat.find_min hex_rep hlt_k ⟨hpos, s + m₂.1, ?_⟩
      rw [show s + m₂.1 + (m₁.1 - m₂.1) = s + m₁.1 by omega]
      exact heq
  have hv_step : ∀ m : Fin k, f (v m) = v ⟨(m.1 + 1) % k, Nat.mod_lt _ hk_pos⟩ := by
    intro m
    dsimp only [v]
    rw [← Function.iterate_succ_apply' f (s + m.1) ⟨0, hn⟩]
    by_cases hlt : m.1 + 1 < k
    · rw [Nat.mod_eq_of_lt hlt]
      rfl
    · have hmk : m.1 + 1 = k := by omega
      rw [hmk, Nat.mod_self, add_zero]
      have heq : (s + m.1).succ = s + k := by omega
      rw [heq]
      exact hs
  let g : Fin n → Fin n := fun i ↦ if i ∈ Set.range v then f i else i
  have hg_mem_iff : ∀ i : Fin n, i ∈ Set.range v → g i ∈ Set.range v := by
    intro i ⟨m, hm⟩
    simp only [g, Set.mem_range, exists_apply_eq_apply, ↓reduceIte, ← hm]
    exact ⟨⟨(m.1 + 1) % k, Nat.mod_lt _ hk_pos⟩, (hv_step m).symm⟩
  have hg_inj : Function.Injective g := by
    intro a b hab
    by_cases ha : a ∈ Set.range v <;> by_cases hb : b ∈ Set.range v
    · obtain ⟨m₁, rfl⟩ := ha
      obtain ⟨m₂, rfl⟩ := hb
      simp only [g, Set.mem_range, exists_apply_eq_apply, ↓reduceIte, hv_step] at hab
      have hmod := Fin.mk.inj (hv_inj hab)
      have hm12 : m₁ = m₂ := by
        apply Fin.ext
        by_cases h1 : m₁.1 + 1 < k <;> by_cases h2 : m₂.1 + 1 < k
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
        · rw [Nat.mod_eq_of_lt h1, show m₂.1 + 1 = k by omega, Nat.mod_self] at hmod; omega
        · rw [show m₁.1 + 1 = k by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at hmod; omega
        · omega
      rw [hm12]
    · have hga : g a ∈ Set.range v := hg_mem_iff a ha
      rw [hab] at hga
      simp only [g, hb, ↓reduceIte] at hga
    · have hgb : g b ∈ Set.range v := hg_mem_iff b hb
      rw [← hab] at hgb
      simp only [g, ha, ↓reduceIte] at hgb
    · simp only [g, ha, hb, ↓reduceIte] at hab
      exact hab
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  let S : Fin n → AddCircle L := Q ∘ σ
  have hS_feas : Feas S := hperm σ hFeas
  have hpt_le : ∀ i : Fin n, dist (P i) (S i) ≤ dist (P (σ i)) (Q (σ i)) := by
    intro i
    change dist (P i) (Q (g i)) ≤ dist (P (g i)) (Q (g i))
    by_cases hi : i ∈ Set.range v
    · simp only [g, hi, ↓reduceIte]
      exact (hf i).le
    · simp only [g, hi, ↓reduceIte, le_rfl]
  have hv0_lt : dist (P (v ⟨0, hk_pos⟩)) (S (v ⟨0, hk_pos⟩)) <
      dist (P (σ (v ⟨0, hk_pos⟩))) (Q (σ (v ⟨0, hk_pos⟩))) := by
    change dist (P (v ⟨0, hk_pos⟩)) (Q (g (v ⟨0, hk_pos⟩))) <
      dist (P (g (v ⟨0, hk_pos⟩))) (Q (g (v ⟨0, hk_pos⟩)))
    have hmem : v ⟨0, hk_pos⟩ ∈ Set.range v := ⟨⟨0, hk_pos⟩, rfl⟩
    simp only [g, hmem, ↓reduceIte]
    exact hf (v ⟨0, hk_pos⟩)
  have hsum_lt : cyclicCostOne L P S < cyclicCostOne L P Q := by
    rw [cyclicCostOne_eq_sum_dist, cyclicCostOne_eq_sum_dist]
    have hperm_sum : ∑ i : Fin n, dist (P (σ i)) (Q (σ i)) = ∑ i : Fin n, dist (P i) (Q i) :=
      Equiv.sum_comp σ (fun i ↦ dist (P i) (Q i))
    rw [← hperm_sum]
    exact Finset.sum_lt_sum (fun i _ ↦ hpt_le i) ⟨v ⟨0, hk_pos⟩, Finset.mem_univ _, hv0_lt⟩
  have hinf_le : cyclicCostInf L P S ≤ cyclicCostInf L P Q := by
    rw [cyclicCostInf_le_iff hn]
    intro i
    exact le_trans (hpt_le i) (dist_le_cyclicCostInf L P Q (σ i))
  cases obj
  · have hle := hopt S hS_feas
    rw [cyclicCost_minSum, cyclicCost_minSum] at hle
    linarith
  · have hle := hopt S hS_feas
    rw [cyclicCost_minMax, cyclicCost_minMax] at hle
    have heq : cyclicCost L .minMax P S = cyclicCost L .minMax P Q := by
      rw [cyclicCost_minMax, cyclicCost_minMax]
      exact le_antisymm hinf_le hle
    have hle1 := hmin1 S hS_feas heq
    linarith

/-! ### Claim 1: Existence of an Uncrossed Point -/

/-- General form of Claim 1: for any permutation-invariant
cyclic feasibility predicate `Feas`, if `Q` minimizes `cyclicCost L obj P` and breaks ties by
minimizing `cyclicCostOne L P`, then there exist shortest displacements `d` and a point
`x ∈ AddCircle L` not crossed by any movement arc. -/
theorem exists_uncrossed_point_of_min_cost {n : ℕ} (hn : 0 < n) {L : ℝ} (hL : 0 < L)
    (obj : Objective) {P Q : Fin n → AddCircle L} {Feas : (Fin n → AddCircle L) → Prop}
    (hperm : ∀ σ : Equiv.Perm (Fin n), Feas Q → Feas (Q ∘ σ))
    (hFeas : Feas Q)
    (hopt : ∀ Q', Feas Q' → cyclicCost L obj P Q ≤ cyclicCost L obj P Q')
    (hmin1 : ∀ Q', Feas Q' → cyclicCost L obj P Q' = cyclicCost L obj P Q →
      cyclicCostOne L P Q ≤ cyclicCostOne L P Q') :
    ∃ (d : Fin n → ℝ) (x : AddCircle L),
      (∀ i : Fin n, IsShortestDisp L (P i) (Q i) (d i)) ∧
      (∀ i : Fin n, ¬ arcCrosses L (P i) (d i) x) := by
  classical
  choose d hd_short hd_abs using fun i : Fin n ↦ exists_isShortestDisp hL (P i) (Q i)
  refine ⟨d, ?_⟩
  suffices ∃ x : AddCircle L, ∀ i : Fin n, ¬ arcCrosses L (P i) (d i) x by
    obtain ⟨x, hx⟩ := this
    exact ⟨x, hd_short, hx⟩
  by_contra hcover
  push Not at hcover
  let Ucw : Set (AddCircle L) :=
    ⋃ i : Fin n, { x | 0 < d i ∧ ∃ t : ℝ, 0 < t ∧ t < d i ∧ x = P i + (t : AddCircle L) }
  let Uccw : Set (AddCircle L) :=
    ⋃ i : Fin n, { x | d i < 0 ∧ ∃ t : ℝ, d i < t ∧ t < 0 ∧ x = P i + (t : AddCircle L) }
  have hUcw_open : IsOpen Ucw := isOpen_iUnion fun i ↦ isOpen_cwOpenArc hL (P i) (d i)
  have hUccw_open : IsOpen Uccw := isOpen_iUnion fun i ↦ isOpen_ccwOpenArc hL (P i) (d i)
  have hdisj : Ucw ∩ Uccw = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro hx_cw hx_ccw
    obtain ⟨_, ⟨i, rfl⟩, hdi_pos, a, ha0, ha_lt, hx_i⟩ := hx_cw
    obtain ⟨_, ⟨j, rfl⟩, hdj_neg, tj, htj_gt, htj0, hx_j⟩ := hx_ccw
    set b : ℝ := d i - a
    set c : ℝ := -tj
    set e : ℝ := -d j - c
    have hb0 : 0 < b := by linarith
    have hc0 : 0 < c := by linarith
    have he0 : 0 < e := by linarith
    have hij : i ≠ j := by intro heq; subst heq; linarith
    have hQi : Q i = x + (b : AddCircle L) := by
      rw [hx_i, add_assoc, ← AddCircle.coe_add, show a + b = d i by dsimp only [b]; ring]
      exact (isShortestDisp_iff.mp (hd_short i)).2.symm
    have hQj : Q j = x + ((-e : ℝ) : AddCircle L) := by
      rw [hx_j, add_assoc, ← AddCircle.coe_add, show tj + -e = d j by dsimp only [e, c]; ring]
      exact (isShortestDisp_iff.mp (hd_short j)).2.symm
    have hPi : P i = x + ((-a : ℝ) : AddCircle L) := by
      rw [hx_i, add_assoc, ← AddCircle.coe_add, add_neg_cancel, AddCircle.coe_zero, add_zero]
    have hPj : P j = x + (c : AddCircle L) := by
      rw [hx_j, add_assoc, ← AddCircle.coe_add, show tj + c = 0 by dsimp only [c]; ring,
        AddCircle.coe_zero, add_zero]
    let S : Fin n → AddCircle L := Q ∘ Equiv.swap i j
    have hS_feas : Feas S := hperm (Equiv.swap i j) hFeas
    have hdist_i : dist (P i) (S i) ≤ |a - e| := by
      simp only [S, Function.comp_apply, Equiv.swap_apply_left]
      rw [hPi, hQj, dist_comm, dist_eq_norm]
      have hsub : x + ((-e : ℝ) : AddCircle L) - (x + ((-a : ℝ) : AddCircle L)) =
          ((a - e : ℝ) : AddCircle L) := by
        rw [AddCircle.coe_sub, AddCircle.coe_neg, AddCircle.coe_neg]
        abel
      rw [hsub]
      exact addCircle_norm_coe_le_abs L (a - e)
    have hdist_j : dist (P j) (S j) ≤ |b - c| := by
      simp only [S, Function.comp_apply, Equiv.swap_apply_right]
      rw [hPj, hQi, dist_comm, dist_eq_norm]
      have hsub : x + (b : AddCircle L) - (x + (c : AddCircle L)) =
          ((b - c : ℝ) : AddCircle L) := by
        rw [add_sub_add_left_eq_sub, ← AddCircle.coe_sub]
      rw [hsub]
      exact addCircle_norm_coe_le_abs L (b - c)
    have hdist_i0 : dist (P i) (Q i) = a + b := by
      rw [← hd_abs i, abs_of_pos hdi_pos]; dsimp only [b]; ring
    have hdist_j0 : dist (P j) (Q j) = c + e := by
      rw [← hd_abs j, abs_of_neg hdj_neg]; dsimp only [e, c]; ring
    have hlt_sum_pair : |a - e| + |b - c| < (a + b) + (c + e) := by
      rcases le_total a e with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
        simp only [abs_of_nonneg, abs_of_nonpos, sub_nonneg, sub_nonpos, h1, h2] <;> linarith
    have hle_max_pair : max |a - e| |b - c| ≤ max (a + b) (c + e) := by
      rw [max_le_iff]
      constructor
      · rw [abs_le]
        constructor <;> linarith [le_max_left (a + b) (c + e), le_max_right (a + b) (c + e)]
      · rw [abs_le]
        constructor <;> linarith [le_max_left (a + b) (c + e), le_max_right (a + b) (c + e)]
    have hsum_lt : cyclicCostOne L P S < cyclicCostOne L P Q := by
      rw [cyclicCostOne_eq_sum_dist, cyclicCostOne_eq_sum_dist]
      have hU : (Finset.univ : Finset (Fin n)) =
          insert i (insert j ((Finset.univ.erase i).erase j)) := by
        ext k
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, and_true, true_iff]
        by_cases hki : k = i
        · exact Or.inl hki
        · by_cases hkj : k = j
          · exact Or.inr (Or.inl hkj)
          · exact Or.inr (Or.inr ⟨hkj, hki⟩)
      have hi_not : i ∉ insert j ((Finset.univ.erase i).erase j) := by simp [hij]
      have hj_not : j ∉ (Finset.univ.erase i).erase j := by simp
      rw [hU, Finset.sum_insert hi_not, Finset.sum_insert hj_not,
        Finset.sum_insert hi_not, Finset.sum_insert hj_not]
      have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, dist (P k) (S k) =
          ∑ k ∈ (Finset.univ.erase i).erase j, dist (P k) (Q k) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        simp [S, Equiv.swap_apply_of_ne_of_ne hki hkj]
      rw [hrest]
      linarith
    have hinf_le : cyclicCostInf L P S ≤ cyclicCostInf L P Q := by
      rw [cyclicCostInf_le_iff hn]
      intro k
      by_cases hki : k = i
      · rw [hki]
        exact le_trans hdist_i (le_trans (le_max_left _ _) (le_trans hle_max_pair
          (by rw [← hdist_i0, ← hdist_j0]
              exact max_le (dist_le_cyclicCostInf L P Q i) (dist_le_cyclicCostInf L P Q j))))
      · by_cases hkj : k = j
        · rw [hkj]
          exact le_trans hdist_j (le_trans (le_max_right _ _) (le_trans hle_max_pair
            (by rw [← hdist_i0, ← hdist_j0]
                exact max_le (dist_le_cyclicCostInf L P Q i) (dist_le_cyclicCostInf L P Q j))))
        · simp only [S, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hki hkj]
          exact dist_le_cyclicCostInf L P Q k
    cases obj
    · have hle := hopt S hS_feas
      rw [cyclicCost_minSum, cyclicCost_minSum] at hle
      linarith
    · have hle := hopt S hS_feas
      rw [cyclicCost_minMax, cyclicCost_minMax] at hle
      have heq : cyclicCost L .minMax P S = cyclicCost L .minMax P Q := by
        rw [cyclicCost_minMax, cyclicCost_minMax]
        exact le_antisymm hinf_le hle
      have hle1 := hmin1 S hS_feas heq
      linarith
  have huniv : Set.univ ⊆ Ucw ∪ Uccw := by
    intro x _
    obtain ⟨i, hi⟩ := hcover x
    rcases arcCrosses_iff.mp hi with hcw | hccw
    · exact Or.inl (Set.mem_iUnion.mpr ⟨i, hcw⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i, hccw⟩)
  have hconn : (Set.univ : Set (AddCircle L)) ⊆ Ucw ∨ (Set.univ : Set (AddCircle L)) ⊆ Uccw := by
    have hpre := isPreconnected_univ (α := AddCircle L)
    by_contra hnot
    push Not at hnot
    obtain ⟨h1, h2⟩ := hnot
    have hne1 : (Set.univ ∩ Ucw).Nonempty := by
      obtain ⟨x, _, hnx⟩ := Set.not_subset.mp h2
      exact ⟨x, Set.mem_univ x, (huniv (Set.mem_univ x)).resolve_right hnx⟩
    have hne2 : (Set.univ ∩ Uccw).Nonempty := by
      obtain ⟨x, _, hnx⟩ := Set.not_subset.mp h1
      exact ⟨x, Set.mem_univ x, (huniv (Set.mem_univ x)).resolve_left hnx⟩
    obtain ⟨x, _, hx1, hx2⟩ := hpre Ucw Uccw hUcw_open hUccw_open huniv hne1 hne2
    have : x ∈ Ucw ∩ Uccw := ⟨hx1, hx2⟩
    rw [hdisj] at this
    exact this
  rcases hconn with hcw_univ | hccw_univ
  · have hstep : ∀ i : Fin n, ∃ j : Fin n, dist (P i) (Q j) < dist (P j) (Q j) := by
      intro i
      obtain ⟨_, ⟨j, rfl⟩, hdj_pos, t, ht0, htd, hPi⟩ := hcw_univ (Set.mem_univ (P i))
      refine ⟨j, ?_⟩
      have hsub : Q j - P i = ((d j - t : ℝ) : AddCircle L) := by
        rw [hPi, ← (isShortestDisp_iff.mp (hd_short j)).2, AddCircle.coe_sub]
        abel
      have hdist_le : dist (P i) (Q j) ≤ d j - t := by
        rw [dist_comm, dist_eq_norm, hsub]
        have := addCircle_norm_coe_le_abs L (d j - t)
        rwa [abs_of_pos (by linarith)] at this
      have hdist_j : dist (P j) (Q j) = d j := by
        rw [← hd_abs j, abs_of_pos hdj_pos]
      linarith
    choose f hf using hstep
    exact no_cycle_strict_improvement hn obj hperm hFeas hopt hmin1 f hf
  · have hstep : ∀ i : Fin n, ∃ j : Fin n, dist (P i) (Q j) < dist (P j) (Q j) := by
      intro i
      obtain ⟨_, ⟨j, rfl⟩, hdj_neg, t, htd, ht0, hPi⟩ := hccw_univ (Set.mem_univ (P i))
      refine ⟨j, ?_⟩
      have hsub : Q j - P i = ((d j - t : ℝ) : AddCircle L) := by
        rw [hPi, ← (isShortestDisp_iff.mp (hd_short j)).2, AddCircle.coe_sub]
        abel
      have hdist_le : dist (P i) (Q j) ≤ t - d j := by
        rw [dist_comm, dist_eq_norm, hsub]
        have := addCircle_norm_coe_le_abs L (d j - t)
        rw [abs_of_neg (by linarith)] at this
        linarith
      have hdist_j : dist (P j) (Q j) = -d j := by
        rw [← hd_abs j, abs_of_neg hdj_neg]
      linarith
    choose f hf using hstep
    exact no_cycle_strict_improvement hn obj hperm hFeas hopt hmin1 f hf

/-- **Claim 1** for cyclic Connectivity-Maintenance:
there exist an optimal solution `Q`, shortest displacements `d`, and a point `x ∈ AddCircle L`
not crossed by any movement arc. -/
theorem claim_not_crossing_origin_conn {n : ℕ} (hn : 0 < n) {L r : ℝ} (hL : 0 < L)
    (hlen : L ≤ n * r) (obj : Objective) (P : Fin n → AddCircle L) :
    ∃ (Q : Fin n → AddCircle L) (d : Fin n → ℝ) (x : AddCircle L),
      IsCyclicConnFeasible L r Q ∧
      cyclicCost L obj P Q = optCyclicConn L obj P r ∧
      (∀ i : Fin n, IsShortestDisp L (P i) (Q i) (d i)) ∧
      (∀ i : Fin n, ¬ arcCrosses L (P i) (d i) x) := by
  obtain ⟨Q, hQ, hopt_eq, hmin1⟩ := exists_optimal_cyclicConn hn hL hlen obj P
  have hopt : ∀ Q', IsCyclicConnFeasible L r Q' → cyclicCost L obj P Q ≤ cyclicCost L obj P Q' := by
    intro Q' hQ'
    rw [hopt_eq]
    exact optCyclicConn_le L obj hQ'
  obtain ⟨d, x, hd, hnocross⟩ := exists_uncrossed_point_of_min_cost hn hL obj
    (fun σ h ↦ isCyclicConnFeasible_perm σ h) hQ hopt hmin1
  exact ⟨Q, d, x, hQ, hopt_eq, hd, hnocross⟩

/-- **Claim 1** for cyclic Points-Spreading:
there exist an optimal solution `Q`, shortest displacements `d`, and a point `x ∈ AddCircle L`
not crossed by any movement arc. -/
theorem claim_not_crossing_origin_spread {n : ℕ} (hn : 0 < n) {L r : ℝ} (hL : 0 < L)
    (hlen : n * r ≤ L) (obj : Objective) (P : Fin n → AddCircle L) :
    ∃ (Q : Fin n → AddCircle L) (d : Fin n → ℝ) (x : AddCircle L),
      IsCyclicSpreadFeasible L r Q ∧
      cyclicCost L obj P Q = optCyclicSpread L obj P r ∧
      (∀ i : Fin n, IsShortestDisp L (P i) (Q i) (d i)) ∧
      (∀ i : Fin n, ¬ arcCrosses L (P i) (d i) x) := by
  obtain ⟨Q, hQ, hopt_eq, hmin1⟩ := exists_optimal_cyclicSpread hn hL hlen obj P
  have hopt : ∀ Q', IsCyclicSpreadFeasible L r Q' →
      cyclicCost L obj P Q ≤ cyclicCost L obj P Q' := by
    intro Q' hQ'
    rw [hopt_eq]
    exact optCyclicSpread_le L obj hQ'
  obtain ⟨d, x, hd, hnocross⟩ := exists_uncrossed_point_of_min_cost hn hL obj
    (fun σ h ↦ isCyclicSpreadFeasible_perm σ h) hQ hopt hmin1
  exact ⟨Q, d, x, hQ, hopt_eq, hd, hnocross⟩

/-! ### Unwrapping at an Uncrossed Point and Order Preservation on `AddCircle L` -/

private theorem mod_add_sub_of_ge {n a m : ℕ} (ha : a < n) (hm : m ≤ n) (hge : n - m ≤ a) :
    (a + m) % n = a + m - n := by
  have h1 : a + m = (a + m - n) + n := by omega
  conv_lhs => rw [h1]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Two monotone lifts of the same multiset on `AddCircle L` (one in a single revolution, one in
`[0, L]`) have cyclic gap sequences that differ by a cyclic rotation. -/
private theorem cyclic_shift_between_lifts {n : ℕ} (hn : 0 < n) {L : ℝ} (hL : 0 < L)
    {P₁ P₂ : Fin n → ℝ}
    (hP₁_mono : Monotone P₁) (hP₁_wrap : P₁ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ P₁ ⟨0, hn⟩ + L)
    (hP₂_mono : Monotone P₂) (hP₂_0 : 0 ≤ P₂ ⟨0, hn⟩)
    (hP₂_L : P₂ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ L)
    (x₀ : ℝ) (σ : Equiv.Perm (Fin n))
    (hcoe : ∀ i : Fin n, ((x₀ + P₂ i : ℝ) : AddCircle L) = (P₁ (σ i) : AddCircle L)) :
    ∃ shift : ℕ, ∀ i : Fin n,
      cyclicGap L P₂ i = cyclicGap L P₁ ⟨(i.1 + shift) % n, Nat.mod_lt _ hn⟩ := by
  classical
  have : Fact (0 < L) := ⟨hL⟩
  let A₀ : Fin n → ℝ := fun i ↦ P₁ i - x₀
  set k₀ : ℤ := toIcoDiv hL 0 (A₀ ⟨0, hn⟩)
  let A : Fin n → ℝ := fun i ↦ A₀ i - (k₀ : ℝ) * L
  have hA_mono : Monotone A := fun a b hab ↦ by dsimp only [A, A₀]; linarith [hP₁_mono hab]
  have hA_wrap : A ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ A ⟨0, hn⟩ + L := by
    dsimp only [A, A₀]; linarith [hP₁_wrap]
  have hA_0 : A ⟨0, hn⟩ ∈ Set.Ico 0 L := by
    have hmod : toIcoMod hL 0 (A₀ ⟨0, hn⟩) = A ⟨0, hn⟩ := by
      dsimp only [A, k₀]
      linarith [toIcoMod_add_toIcoDiv_mul hL 0 (A₀ ⟨0, hn⟩)]
    rw [← hmod]
    simpa only [zero_add] using toIcoMod_mem_Ico hL 0 (A₀ ⟨0, hn⟩)
  have hA_gap : ∀ i : Fin n, cyclicGap L A i = cyclicGap L P₁ i := by
    intro i
    have hAeq : A = fun j ↦ P₁ j + (-x₀ - (k₀ : ℝ) * L) := by
      ext j; dsimp only [A, A₀]; ring
    rw [hAeq]
    exact cyclicGap_add_const L (-x₀ - (k₀ : ℝ) * L) P₁ i
  have hA_coe : ∀ i : Fin n, (P₂ i : AddCircle L) = (A (σ i) : AddCircle L) := by
    intro i
    have h1 := hcoe i
    rw [AddCircle.coe_add] at h1
    dsimp only [A, A₀]
    rw [AddCircle.coe_sub, AddCircle.coe_sub, ← zsmul_eq_mul, AddCircle.coe_zsmul,
      AddCircle.coe_period, smul_zero, sub_zero]
    rw [← h1]
    abel
  let m : ℕ := (Finset.univ.filter (fun i : Fin n ↦ A i < L)).card
  have hm_le : m ≤ n := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i : Fin n ↦ A i < L)
  have hm_lt_iff : ∀ i : Fin n, i.1 < m ↔ A i < L :=
    fun i ↦ Tuple.lt_card_lt_iff_apply_lt_of_monotone hA_mono
  let B : Fin n → ℝ := fun i ↦
    let idx : Fin n := rotPerm hn m i
    if A idx < L then A idx else A idx - L
  have hB_mem : ∀ i : Fin n, B i ∈ Set.Ico 0 L := by
    intro i
    dsimp only [B]
    set idx : Fin n := rotPerm hn m i
    have h0le : A ⟨0, hn⟩ ≤ A idx := hA_mono (show (⟨0, hn⟩ : Fin n) ≤ idx from Nat.zero_le idx.1)
    have hle_end : A idx ≤ A ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ :=
      hA_mono (show idx ≤ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ from by
        simp only [Fin.le_def]; omega)
    split_ifs with hlt
    · exact ⟨le_trans hA_0.1 h0le, hlt⟩
    · push Not at hlt
      exact ⟨by linarith, by linarith [hA_wrap, hA_0.2]⟩
  have hB_idx_ge : ∀ i : Fin n, i.1 < n - m → ¬ A (rotPerm hn m i) < L := by
    intro i hi
    rw [← hm_lt_iff, rotPerm_apply, Nat.mod_eq_of_lt (by omega)]
    omega
  have hB_idx_lt : ∀ i : Fin n, n - m ≤ i.1 → A (rotPerm hn m i) < L := by
    intro i hi
    rw [← hm_lt_iff, rotPerm_apply, mod_add_sub_of_ge i.2 hm_le hi]
    omega
  have hB_eq_of_lt : ∀ i : Fin n, i.1 < n - m → B i = A (rotPerm hn m i) - L := by
    intro i hi
    dsimp only [B]
    simp only [hB_idx_ge i hi, ↓reduceIte]
  have hB_eq_of_ge : ∀ i : Fin n, n - m ≤ i.1 → B i = A (rotPerm hn m i) := by
    intro i hi
    dsimp only [B]
    simp only [hB_idx_lt i hi, ↓reduceIte]
  have hB_mono : Monotone B := by
    intro a b hab
    have hab_val : a.1 ≤ b.1 := hab
    by_cases ha : a.1 < n - m <;> by_cases hb : b.1 < n - m
    · rw [hB_eq_of_lt a ha, hB_eq_of_lt b hb]
      have hle : rotPerm hn m a ≤ rotPerm hn m b := by
        simp only [Fin.le_def, rotPerm_apply,
          Nat.mod_eq_of_lt (show a.1 + m < n by omega),
          Nat.mod_eq_of_lt (show b.1 + m < n by omega)]
        omega
      linarith [hA_mono hle]
    · rw [hB_eq_of_lt a ha, hB_eq_of_ge b (not_lt.mp hb)]
      have ha_le : A (rotPerm hn m a) ≤ A ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ :=
        hA_mono (show rotPerm hn m a ≤ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ from by
          have := (rotPerm hn m a).2
          simp only [Fin.le_def]; omega)
      have hb_ge : A ⟨0, hn⟩ ≤ A (rotPerm hn m b) :=
        hA_mono (show (⟨0, hn⟩ : Fin n) ≤ rotPerm hn m b from Nat.zero_le _)
      linarith [hA_wrap]
    · omega
    · rw [hB_eq_of_ge a (not_lt.mp ha), hB_eq_of_ge b (not_lt.mp hb)]
      have hle : rotPerm hn m a ≤ rotPerm hn m b := by
        simp only [Fin.le_def, rotPerm_apply,
          mod_add_sub_of_ge a.2 hm_le (not_lt.mp ha),
          mod_add_sub_of_ge b.2 hm_le (not_lt.mp hb)]
        omega
      exact hA_mono hle
  have hB_gap : ∀ i : Fin n, cyclicGap L B i = cyclicGap L A (rotPerm hn m i) := by
    intro i
    by_cases hlt : i.1 + 1 < n
    · rw [cyclicGap_lt L B i hlt]
      by_cases hi1 : i.1 + 1 < n - m
      · have hi0 : i.1 < n - m := by omega
        rw [hB_eq_of_lt ⟨i.1 + 1, hlt⟩ hi1, hB_eq_of_lt i hi0]
        have hidx_lt : (rotPerm hn m i).1 + 1 < n := by
          rw [rotPerm_apply, Nat.mod_eq_of_lt (by omega)]; omega
        rw [cyclicGap_lt L A (rotPerm hn m i) hidx_lt]
        have hnext : rotPerm hn m ⟨i.1 + 1, hlt⟩ = ⟨(rotPerm hn m i).1 + 1, hidx_lt⟩ := by
          apply Fin.ext
          dsimp only
          rw [rotPerm_apply, rotPerm_apply]
          dsimp only
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hnext]; ring
      · by_cases hi0 : i.1 < n - m
        · have heqm : i.1 + 1 = n - m := by omega
          rw [hB_eq_of_ge ⟨i.1 + 1, hlt⟩ (by dsimp only; omega), hB_eq_of_lt i hi0]
          have hidx_last : ¬ (rotPerm hn m i).1 + 1 < n := by
            rw [rotPerm_apply, Nat.mod_eq_of_lt (by omega)]; omega
          rw [cyclicGap_last L A (rotPerm hn m i) hidx_last]
          have hnext0 : rotPerm hn m ⟨i.1 + 1, hlt⟩ = ⟨0, hn⟩ := by
            apply Fin.ext
            rw [rotPerm_apply]
            dsimp only
            rw [show i.1 + 1 + m = n by omega, Nat.mod_self]
          rw [hnext0]; ring
        · rw [hB_eq_of_ge ⟨i.1 + 1, hlt⟩ (by dsimp only; omega), hB_eq_of_ge i (not_lt.mp hi0)]
          have hma : (rotPerm hn m i).1 = i.1 + m - n := by
            rw [rotPerm_apply, mod_add_sub_of_ge i.2 hm_le (not_lt.mp hi0)]
          have hidx_lt : (rotPerm hn m i).1 + 1 < n := by omega
          rw [cyclicGap_lt L A (rotPerm hn m i) hidx_lt]
          have hnext : rotPerm hn m ⟨i.1 + 1, hlt⟩ = ⟨(rotPerm hn m i).1 + 1, hidx_lt⟩ := by
            apply Fin.ext
            rw [rotPerm_apply, mod_add_sub_of_ge hlt hm_le (by omega)]
            dsimp only; omega
          rw [hnext]
    · rw [cyclicGap_last L B i hlt]
      have hi_eq : i.1 = n - 1 := by omega
      by_cases hm0 : m = 0
      · rw [hB_eq_of_lt ⟨0, hn⟩ (by dsimp only; omega), hB_eq_of_lt i (by omega)]
        have hidx_last : ¬ (rotPerm hn m i).1 + 1 < n := by
          rw [rotPerm_apply, hm0, add_zero, Nat.mod_eq_of_lt i.2]; omega
        rw [cyclicGap_last L A (rotPerm hn m i) hidx_last]
        have h0eq : rotPerm hn m ⟨0, hn⟩ = ⟨0, hn⟩ := by
          apply Fin.ext; simp [rotPerm, hm0]
        rw [h0eq]; ring
      · by_cases hmn : m = n
        · rw [hB_eq_of_ge ⟨0, hn⟩ (by dsimp only; omega), hB_eq_of_ge i (by omega)]
          have hidx_last : ¬ (rotPerm hn m i).1 + 1 < n := by
            rw [rotPerm_apply, hmn, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]; omega
          rw [cyclicGap_last L A (rotPerm hn m i) hidx_last]
          have h0eq : rotPerm hn m ⟨0, hn⟩ = ⟨0, hn⟩ := by
            apply Fin.ext; simp [rotPerm, hmn]
          rw [h0eq]
        · rw [hB_eq_of_lt ⟨0, hn⟩ (by dsimp only; omega), hB_eq_of_ge i (by omega)]
          have hmi : (rotPerm hn m i).1 = m - 1 := by
            rw [rotPerm_apply, mod_add_sub_of_ge i.2 hm_le (by omega)]; omega
          have hidx_lt : (rotPerm hn m i).1 + 1 < n := by omega
          rw [cyclicGap_lt L A (rotPerm hn m i) hidx_lt]
          have hnext : rotPerm hn m ⟨0, hn⟩ = ⟨(rotPerm hn m i).1 + 1, hidx_lt⟩ := by
            apply Fin.ext
            rw [rotPerm_apply, zero_add, Nat.mod_eq_of_lt (by omega)]
            dsimp only; omega
          rw [hnext]; ring
  have hB_coe : ∀ i : Fin n, (B i : AddCircle L) = (A (rotPerm hn m i) : AddCircle L) := by
    intro i
    dsimp only [B]
    split_ifs
    · rfl
    · rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
  let c : ℕ := (Finset.univ.filter (fun i : Fin n ↦ P₂ i = L)).card
  have hc_le : c ≤ n := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i : Fin n ↦ P₂ i = L)
  let P₂m : Fin n → ℝ := fun i ↦ if P₂ i = L then 0 else P₂ i
  have hP₂m_mem : ∀ i : Fin n, P₂m i ∈ Set.Ico 0 L := by
    intro i
    dsimp only [P₂m]
    have h0le : 0 ≤ P₂ i :=
      le_trans hP₂_0 (hP₂_mono (show (⟨0, hn⟩ : Fin n) ≤ i from Nat.zero_le _))
    have hleL : P₂ i ≤ L :=
      le_trans (hP₂_mono (show i ≤ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ from by
        simp only [Fin.le_def]; omega)) hP₂_L
    split_ifs with heq
    · exact ⟨le_rfl, hL⟩
    · exact ⟨h0le, lt_of_le_of_ne hleL heq⟩
  have hP₂m_coe : ∀ i : Fin n, (P₂m i : AddCircle L) = (P₂ i : AddCircle L) := by
    intro i
    dsimp only [P₂m]
    split_ifs with heq
    · rw [heq, AddCircle.coe_zero, AddCircle.coe_period]
    · rfl
  let τ : Equiv.Perm (Fin n) := (σ.trans (rotPerm hn m).symm).symm
  have hP₂m_eq_B_perm : ∀ i : Fin n, B i = P₂m (τ i) := by
    intro i
    have h0 : (B i : AddCircle L) = (P₂m (τ i) : AddCircle L) := by
      rw [hB_coe i, hP₂m_coe (τ i), hA_coe (τ i)]
      congr 1
      dsimp only [τ]
      simp
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)
      (by simpa only [zero_add] using hB_mem i)
      (by simpa only [zero_add] using hP₂m_mem (τ i))).mp h0
  have hP₂_eq_L_iff : ∀ i : Fin n, P₂ i = L ↔ n - c ≤ i.1 := by
    have hlt_c : ∀ i : Fin n, P₂ i < L ↔ i.1 < n - c := by
      intro i
      have hcard_lt : (Finset.univ.filter (fun j : Fin n ↦ P₂ j < L)).card = n - c := by
        have hdisj : Disjoint (Finset.univ.filter (fun j : Fin n ↦ P₂ j < L))
            (Finset.univ.filter (fun j : Fin n ↦ P₂ j = L)) := by
          rw [Finset.disjoint_filter]; intro j _ h1 h2; linarith
        have hunion : Finset.univ.filter (fun j : Fin n ↦ P₂ j < L) ∪
            Finset.univ.filter (fun j : Fin n ↦ P₂ j = L) = Finset.univ := by
          ext j
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          have hleL : P₂ j ≤ L := le_trans (hP₂_mono (show j ≤ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
            from by simp only [Fin.le_def]; omega)) hP₂_L
          exact lt_or_eq_of_le hleL
        have hsum := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_univ, Fintype.card_fin] at hsum
        dsimp only [c]; omega
      rw [← hcard_lt]
      exact (Tuple.lt_card_lt_iff_apply_lt_of_monotone hP₂_mono).symm
    intro i
    have hleL : P₂ i ≤ L := le_trans (hP₂_mono (show i ≤ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
      from by simp only [Fin.le_def]; omega)) hP₂_L
    constructor
    · intro h; by_contra hlt; have := (hlt_c i).mpr (not_le.mp hlt); linarith
    · intro hge; by_contra hne; have := (hlt_c i).mp (lt_of_le_of_ne hleL hne); omega
  let rot_c : Equiv.Perm (Fin n) := rotPerm hn (n - c)
  have hP₂m_rot_val : ∀ j : Fin n,
      (P₂m ∘ rot_c) j = if j.1 < c then 0 else P₂ ⟨j.1 - c, by omega⟩ := by
    intro j
    simp only [Function.comp_apply, P₂m, rot_c]
    by_cases hj : j.1 < c
    · have h1 : P₂ (rotPerm hn (n - c) j) = L := by
        rw [hP₂_eq_L_iff, rotPerm_apply, Nat.mod_eq_of_lt (by omega)]; omega
      simp only [h1, hj, ↓reduceIte]
    · have hmj : (rotPerm hn (n - c) j).1 = j.1 - c := by
        rw [rotPerm_apply, mod_add_sub_of_ge j.2 (by omega) (by omega)]; omega
      have h1 : ¬ P₂ (rotPerm hn (n - c) j) = L := by
        rw [hP₂_eq_L_iff, hmj]; omega
      simp only [h1, hj, ↓reduceIte]
      congr 1; apply Fin.ext; exact hmj
  have hP₂m_rot_mono : Monotone (P₂m ∘ rot_c) := by
    intro a b hab
    have hab_val : a.1 ≤ b.1 := hab
    rw [hP₂m_rot_val a, hP₂m_rot_val b]
    by_cases ha : a.1 < c <;> by_cases hb : b.1 < c
    · simp only [ha, hb, ↓reduceIte, le_rfl]
    · simp only [ha, hb, ↓reduceIte]
      exact le_trans hP₂_0 (hP₂_mono (show (⟨0, hn⟩ : Fin n) ≤ _ from Nat.zero_le _))
    · omega
    · simp only [ha, hb, ↓reduceIte]
      exact hP₂_mono (show (⟨a.1 - c, by omega⟩ : Fin n) ≤ ⟨b.1 - c, by omega⟩ from by
        simp only [Fin.le_def]; omega)
  have hB_eq_P₂m_rot : B = P₂m ∘ rot_c := by
    have hB_eq : B = P₂m ∘ τ := funext hP₂m_eq_B_perm
    rw [hB_eq]
    exact Tuple.unique_monotone (hB_eq ▸ hB_mono) hP₂m_rot_mono
  have hB_val : ∀ j : Fin n, B j = if j.1 < c then 0 else P₂ ⟨j.1 - c, by omega⟩ := by
    intro j; rw [hB_eq_P₂m_rot, hP₂m_rot_val]
  refine ⟨c + m, ?_⟩
  intro i
  have hgap_P₂_B : cyclicGap L P₂ i = cyclicGap L B (rotPerm hn c i) := by
    by_cases hlt : i.1 + 1 < n
    · rw [cyclicGap_lt L P₂ i hlt]
      by_cases hi1 : i.1 + 1 < n - c
      · have hi0 : i.1 < n - c := by omega
        have hmi : (rotPerm hn c i).1 = i.1 + c := by
          rw [rotPerm_apply, Nat.mod_eq_of_lt (by omega)]
        have hblt : (rotPerm hn c i).1 + 1 < n := by omega
        rw [cyclicGap_lt L B (rotPerm hn c i) hblt, hB_val, hB_val]
        simp only [show ¬ ((rotPerm hn c i).1 + 1 < c) by omega,
          show ¬ ((rotPerm hn c i).1 < c) by omega, ↓reduceIte]
        congr 1 <;> (congr 1; apply Fin.ext; dsimp only; omega)
      · by_cases hi0 : i.1 < n - c
        · have hP₂_next : P₂ ⟨i.1 + 1, hlt⟩ = L := (hP₂_eq_L_iff _).mpr (by dsimp only; omega)
          have hmi : (rotPerm hn c i).1 = n - 1 := by
            rw [rotPerm_apply, Nat.mod_eq_of_lt (by omega)]; omega
          have hblast : ¬ (rotPerm hn c i).1 + 1 < n := by omega
          rw [cyclicGap_last L B (rotPerm hn c i) hblast, hB_val, hB_val]
          simp only [show (0 : ℕ) < c by omega, show ¬ ((rotPerm hn c i).1 < c) by omega,
            ↓reduceIte, hP₂_next]
          have heqi : (⟨(rotPerm hn c i).1 - c, by omega⟩ : Fin n) = i :=
            Fin.ext (by dsimp only; omega)
          rw [heqi]; ring
        · have hP₂_i : P₂ i = L := (hP₂_eq_L_iff i).mpr (not_lt.mp hi0)
          have hP₂_next : P₂ ⟨i.1 + 1, hlt⟩ = L := (hP₂_eq_L_iff _).mpr (by dsimp only; omega)
          have hmi : (rotPerm hn c i).1 = i.1 + c - n := by
            rw [rotPerm_apply, mod_add_sub_of_ge i.2 hc_le (not_lt.mp hi0)]
          have hblt : (rotPerm hn c i).1 + 1 < n := by omega
          rw [cyclicGap_lt L B (rotPerm hn c i) hblt, hB_val, hB_val]
          simp only [show (rotPerm hn c i).1 + 1 < c by omega,
            show (rotPerm hn c i).1 < c by omega, ↓reduceIte, hP₂_i, hP₂_next]
          ring
    · rw [cyclicGap_last L P₂ i hlt]
      have hi_eq : i.1 = n - 1 := by omega
      by_cases hc0 : c = 0
      · have hmi : (rotPerm hn c i).1 = n - 1 := by
          rw [rotPerm_apply, hc0, add_zero, Nat.mod_eq_of_lt i.2]; omega
        have hblast : ¬ (rotPerm hn c i).1 + 1 < n := by omega
        rw [cyclicGap_last L B (rotPerm hn c i) hblast, hB_val, hB_val]
        simp only [show ¬ ((0 : ℕ) < c) by omega, show ¬ ((rotPerm hn c i).1 < c) by omega,
          ↓reduceIte]
        have heq0 : (⟨0 - c, by omega⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext (by dsimp only; omega)
        have heqi : (⟨(rotPerm hn c i).1 - c, by omega⟩ : Fin n) = i :=
          Fin.ext (by dsimp only; omega)
        rw [heq0, heqi]
      · by_cases hcn : c = n
        · have hP₂_0eq : P₂ ⟨0, hn⟩ = L := (hP₂_eq_L_iff _).mpr (by dsimp only; omega)
          have hP₂_ieq : P₂ i = L := (hP₂_eq_L_iff _).mpr (by omega)
          have hmi : (rotPerm hn c i).1 = n - 1 := by
            rw [rotPerm_apply, hcn, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]; omega
          have hblast : ¬ (rotPerm hn c i).1 + 1 < n := by omega
          rw [cyclicGap_last L B (rotPerm hn c i) hblast, hB_val, hB_val]
          simp only [show (0 : ℕ) < c by omega, show (rotPerm hn c i).1 < c by omega,
            ↓reduceIte, hP₂_0eq, hP₂_ieq]
          ring
        · have hP₂_ieq : P₂ i = L := (hP₂_eq_L_iff _).mpr (by omega)
          have hmi : (rotPerm hn c i).1 = c - 1 := by
            rw [rotPerm_apply, mod_add_sub_of_ge i.2 hc_le (by omega)]; omega
          have hblt : (rotPerm hn c i).1 + 1 < n := by omega
          rw [cyclicGap_lt L B (rotPerm hn c i) hblt, hB_val, hB_val]
          simp only [show ¬ ((rotPerm hn c i).1 + 1 < c) by omega,
            show (rotPerm hn c i).1 < c by omega, ↓reduceIte, hP₂_ieq]
          have heq0 : (⟨(rotPerm hn c i).1 + 1 - c, by omega⟩ : Fin n) = ⟨0, hn⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [heq0]; ring
  rw [hgap_P₂_B, hB_gap, hA_gap]
  congr 1
  apply Fin.ext
  dsimp only
  rw [rotPerm_apply, rotPerm_apply, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]

/-- Any two `IsCyclicLift`s of the same `Q : Fin n → AddCircle L` have the same cyclic gaps
up to cyclic rotation. -/
private theorem cyclicGap_eq_rot_of_same_lift {n : ℕ} (hn : 0 < n) {L : ℝ} (hL : 0 < L)
    {Q : Fin n → AddCircle L} {X₁ X₂ : Fin n → ℝ}
    (hX₁ : IsCyclicLift L Q X₁) (hX₂ : IsCyclicLift L Q X₂) (i : Fin n) :
    ∃ j : Fin n, cyclicGap L X₁ i = cyclicGap L X₂ j := by
  classical
  obtain ⟨Y₁, hY₁, _, hY₁gap⟩ := exists_normalized_cyclicLift hn hL hX₁
  obtain ⟨Y₂, hY₂, _, hY₂gap⟩ := exists_normalized_cyclicLift hn hL hX₂
  obtain ⟨hY₁m, hY₁w, σ₁, hσ₁⟩ := isCyclicLift_iff.mp hY₁
  obtain ⟨hY₂m, hY₂w, σ₂, hσ₂⟩ := isCyclicLift_iff.mp hY₂
  let U : Fin n → ℝ := fun j ↦ toIcoMod hL 0 (Y₁ j)
  let τu : Equiv.Perm (Fin n) := Tuple.sort U
  let Uhat : Fin n → ℝ := U ∘ τu
  have hU_mem : ∀ j, U j ∈ Set.Ico 0 L := fun j ↦ by
    simpa only [zero_add] using toIcoMod_mem_Ico hL 0 (Y₁ j)
  have hU_coe : ∀ j, ((U j : ℝ) : AddCircle L) = (Y₁ j : AddCircle L) := by
    intro j
    have hsub : U j = Y₁ j - (toIcoDiv hL 0 (Y₁ j) : ℝ) * L := by
      dsimp only [U]
      linarith [toIcoMod_add_toIcoDiv_mul hL 0 (Y₁ j)]
    rw [hsub, AddCircle.coe_sub, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period,
      smul_zero, sub_zero]
  obtain ⟨s₁, hs₁⟩ := cyclic_shift_between_lifts hn hL hY₁m (hY₁w hn) (Tuple.monotone_sort U)
    (hU_mem (τu ⟨0, hn⟩)).1 (hU_mem (τu ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)).2.le 0 τu (fun j ↦ by
      simp only [zero_add, Function.comp_apply]
      exact hU_coe (τu j))
  obtain ⟨s₂, hs₂⟩ := cyclic_shift_between_lifts hn hL hY₂m (hY₂w hn) (Tuple.monotone_sort U)
    (hU_mem (τu ⟨0, hn⟩)).1 (hU_mem (τu ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)).2.le
    0 (τu.trans (σ₁.trans σ₂.symm)) (fun j ↦ by
      simp only [zero_add, Function.comp_apply, Equiv.trans_apply]
      rw [hU_coe (τu j), hσ₁ (τu j), hσ₂, Equiv.apply_symm_apply])
  let k : Fin n := (rotPerm hn s₁).symm i
  have hks : rotPerm hn s₁ k = i := Equiv.apply_symm_apply (rotPerm hn s₁) i
  refine ⟨rotPerm hn s₂ k, ?_⟩
  rw [← hY₁gap i, ← hks, ← hY₂gap]
  change cyclicGap L Y₁ ⟨(k.1 + s₁) % n, Nat.mod_lt _ hn⟩ =
    cyclicGap L Y₂ ⟨(k.1 + s₂) % n, Nat.mod_lt _ hn⟩
  rw [← hs₁ k, hs₂ k]

/-- Given a sorted lift `P_lift` of `P` on `AddCircle L` and a solution `Q` with uncrossed point
`x` and shortest displacements `d`, there exists a sorted lift `Q_lift` aligned with `P_lift`
having the same cyclic gaps as `Q`, exact Euclidean distances `|Q_lift i - P_lift i| ≤ L / 2`,
and cost no greater than `Q`. -/
private theorem exists_aligned_unwrapped_lift {n : ℕ} (hn : 0 < n) {L : ℝ} (hL : 0 < L)
    (obj : Objective) {P_lift : Fin n → ℝ}
    (hP_mono : Monotone P_lift)
    (hP_wrap : P_lift ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ P_lift ⟨0, hn⟩ + L)
    {Q : Fin n → AddCircle L} {d : Fin n → ℝ} {x : AddCircle L}
    (hd : ∀ i : Fin n, IsShortestDisp L (P_lift i : AddCircle L) (Q i) (d i))
    (hnocross : ∀ i : Fin n, ¬ arcCrosses L (P_lift i : AddCircle L) (d i) x) :
    ∃ (Q_lift : Fin n → ℝ) (X_Q : Fin n → ℝ),
      Monotone Q_lift ∧
      Q_lift ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ Q_lift ⟨0, hn⟩ + L ∧
      IsCyclicLift L Q X_Q ∧
      (∀ i : Fin n, ∃ j : Fin n, cyclicGap L Q_lift i = cyclicGap L X_Q j) ∧
      (∀ i : Fin n, |Q_lift i - P_lift i| ≤ L / 2) ∧
      (∀ i : Fin n,
        dist (P_lift i : AddCircle L) (Q_lift i : AddCircle L) = |Q_lift i - P_lift i|) ∧
      cyclicCost L obj (fun i ↦ (P_lift i : AddCircle L)) (fun i ↦ (Q_lift i : AddCircle L)) ≤
        cyclicCost L obj (fun i ↦ (P_lift i : AddCircle L)) Q := by
  classical
  have : Fact (0 < L) := ⟨hL⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, (x₀ : AddCircle L) = x := Quot.exists_rep x
  let ptilde : Fin n → ℝ := fun i ↦
    let u := cwArc L hL x (P_lift i : AddCircle L)
    if u = 0 ∧ d i < 0 then L else u
  let qtilde : Fin n → ℝ := fun i ↦ ptilde i + d i
  have hptilde_mem : ∀ i : Fin n, ptilde i ∈ Set.Icc 0 L := by
    intro i
    dsimp only [ptilde]
    have hu := cwArc_mem_Ico hL x (P_lift i : AddCircle L)
    split_ifs
    · exact ⟨hL.le, le_rfl⟩
    · exact ⟨hu.1, hu.2.le⟩
  have hptilde_coe :
      ∀ i : Fin n, ((x₀ + ptilde i : ℝ) : AddCircle L) = (P_lift i : AddCircle L) := by
    intro i
    dsimp only [ptilde]
    rw [AddCircle.coe_add, hx₀]
    split_ifs with h
    · rw [AddCircle.coe_period, add_zero]
      have h0 : ((cwArc L hL x (P_lift i : AddCircle L) : ℝ) : AddCircle L) = 0 := by
        rw [h.1, AddCircle.coe_zero]
      rw [coe_cwArc] at h0
      exact (sub_eq_zero.mp h0).symm
    · rw [coe_cwArc]
      abel
  have hqtilde_coe : ∀ i : Fin n, ((x₀ + qtilde i : ℝ) : AddCircle L) = Q i := by
    intro i
    dsimp only [qtilde]
    rw [← add_assoc, AddCircle.coe_add, hptilde_coe i]
    exact (isShortestDisp_iff.mp (hd i)).2
  have hqtilde_mem : ∀ i : Fin n, qtilde i ∈ Set.Icc 0 L := by
    intro i
    have hdi_b := abs_le.mp (isShortestDisp_iff.mp (hd i)).1
    have hpi := hptilde_mem i
    constructor
    · by_contra hlt
      push Not at hlt
      dsimp only [qtilde] at hlt
      have hdi_neg : d i < 0 := by linarith [hpi.1]
      have hpi_pos : 0 < ptilde i := by
        by_contra hle0
        have hpi0 : ptilde i = 0 := le_antisymm (not_lt.mp hle0) hpi.1
        dsimp only [ptilde] at hpi0
        split_ifs at hpi0 with hcond
        · linarith
        · exact hcond ⟨hpi0, hdi_neg⟩
      apply hnocross i
      apply arcCrosses_iff.mpr
      refine Or.inr ⟨hdi_neg, -ptilde i, by linarith, by linarith, ?_⟩
      rw [← hptilde_coe i, AddCircle.coe_add, AddCircle.coe_neg, hx₀]
      abel
    · by_contra hgt
      push Not at hgt
      dsimp only [qtilde] at hgt
      have hdi_pos : 0 < d i := by linarith [hpi.2]
      have hpi_lt_L : ptilde i < L := by
        dsimp only [ptilde]
        split_ifs with hcond
        · linarith [hcond.2]
        · exact cwArc_lt hL x (P_lift i : AddCircle L)
      apply hnocross i
      apply arcCrosses_iff.mpr
      refine Or.inl ⟨hdi_pos, L - ptilde i, by linarith, by linarith, ?_⟩
      rw [← hptilde_coe i, AddCircle.coe_add, AddCircle.coe_sub, AddCircle.coe_period, hx₀]
      abel
  let σp : Equiv.Perm (Fin n) := Tuple.sort ptilde
  let σq : Equiv.Perm (Fin n) := Tuple.sort qtilde
  let Phat : Fin n → ℝ := ptilde ∘ σp
  let Qhat : Fin n → ℝ := qtilde ∘ σq
  have hPhat_mono : Monotone Phat := Tuple.monotone_sort ptilde
  have hQhat_mono : Monotone Qhat := Tuple.monotone_sort qtilde
  have hQhat_wrap : Qhat ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ Qhat ⟨0, hn⟩ + L := by
    have h1 := (hqtilde_mem (σq ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)).2
    have h2 := (hqtilde_mem (σq ⟨0, hn⟩)).1
    dsimp only [Qhat, Function.comp_apply]
    linarith
  let τ : Equiv.Perm (Fin n) := σq.trans σp.symm
  have hcomp_sort : (qtilde ∘ σp) ∘ τ = Qhat := by ext i; simp [τ, Qhat]
  have hrearr := line_rearrangement hPhat_mono (hcomp_sort.symm ▸ hQhat_mono)
  rw [hcomp_sort] at hrearr
  have hdist_ptilde :
      ∀ i : Fin n, dist (ptilde i) (qtilde i) = dist (P_lift i : AddCircle L) (Q i) := by
    intro i
    rw [dist_eq_abs_of_isShortestDisp hL (hd i), Real.dist_eq]
    dsimp only [qtilde]
    rw [show ptilde i - (ptilde i + d i) = -d i by ring, abs_neg]
  have hcost1_eq : lineCostOne Phat (qtilde ∘ σp) =
      cyclicCostOne L (fun i ↦ (P_lift i : AddCircle L)) Q := by
    rw [lineCostOne_eq_sum_dist, cyclicCostOne_eq_sum_dist]
    have hsum := Equiv.sum_comp σp (fun i ↦ dist (ptilde i) (qtilde i))
    have hcongr : ∑ i : Fin n, dist (ptilde i) (qtilde i) =
        ∑ i : Fin n, dist (P_lift i : AddCircle L) (Q i) :=
      Finset.sum_congr rfl fun i _ ↦ hdist_ptilde i
    exact hsum.trans hcongr
  have hcostInf_eq : lineCostInf Phat (qtilde ∘ σp) =
      cyclicCostInf L (fun i ↦ (P_lift i : AddCircle L)) Q := by
    apply le_antisymm
    · rw [lineCostInf_le_iff hn]
      intro i
      dsimp only [Phat, Function.comp_apply]
      rw [hdist_ptilde (σp i)]
      exact dist_le_cyclicCostInf L (fun j ↦ (P_lift j : AddCircle L)) Q (σp i)
    · rw [cyclicCostInf_le_iff hn]
      intro i
      rw [← hdist_ptilde i]
      simpa only [Phat, Function.comp_apply, Equiv.apply_symm_apply] using
        dist_le_lineCostInf Phat (qtilde ∘ σp) (σp.symm i)
  have hQhat_disp_le : ∀ i : Fin n, |Qhat i - Phat i| ≤ L / 2 := by
    intro i
    have h1 : |Qhat i - Phat i| = dist (Phat i) (Qhat i) := by rw [Real.dist_eq, abs_sub_comm]
    rw [h1]
    have h2 : dist (Phat i) (Qhat i) ≤ cyclicCostInf L (fun j ↦ (P_lift j : AddCircle L)) Q :=
      le_trans (dist_le_lineCostInf Phat Qhat i) (hcostInf_eq ▸ hrearr.2)
    have h3 : cyclicCostInf L (fun j ↦ (P_lift j : AddCircle L)) Q ≤ L / 2 := by
      rw [cyclicCostInf_le_iff hn]
      intro j
      rw [dist_eq_abs_of_isShortestDisp hL (hd j)]
      exact (isShortestDisp_iff.mp (hd j)).1
    exact le_trans h2 h3
  obtain ⟨shift, hshift⟩ := cyclic_shift_between_lifts hn hL hP_mono hP_wrap hPhat_mono
    (hptilde_mem (σp ⟨0, hn⟩)).1 (hptilde_mem (σp ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)).2
    x₀ σp (fun i ↦ hptilde_coe (σp i))
  let rot_s : Equiv.Perm (Fin n) := rotPerm hn shift
  let dhat : Fin n → ℝ := fun i ↦ Qhat i - Phat i
  let Q_lift : Fin n → ℝ := fun j ↦ P_lift j + dhat (rot_s.symm j)
  have hQ_lift_gap : ∀ i : Fin n, cyclicGap L Q_lift (rot_s i) = cyclicGap L Qhat i := by
    intro i
    have hsucc : ∀ k : Fin n,
        rot_s (if hi : k.1 + 1 < n then ⟨k.1 + 1, hi⟩ else ⟨0, hn⟩) =
        if hk : (rot_s k).1 + 1 < n then ⟨(rot_s k).1 + 1, hk⟩ else ⟨0, hn⟩ := by
      intro k
      have hadd1 : (k.1 + 1 + shift) % n = ((rot_s k).1 + 1) % n := by
        rw [rotPerm_apply, show k.1 + 1 + shift = (k.1 + shift) + 1 by omega, Nat.mod_add_mod]
      split_ifs with hi hk1 hk2
      · apply Fin.ext
        dsimp only [rot_s]
        rw [rotPerm_apply]
        dsimp only
        rw [hadd1, Nat.mod_eq_of_lt hk1]
      · apply Fin.ext
        dsimp only [rot_s]
        rw [rotPerm_apply]
        dsimp only
        have hklast : (rot_s k).1 + 1 = n := by omega
        rw [hadd1, hklast, Nat.mod_self]
      · apply Fin.ext
        dsimp only [rot_s]
        rw [rotPerm_apply]
        dsimp only
        have hkval : k.1 + 1 = n := by omega
        have h1 : (0 + shift) % n = (k.1 + 1 + shift) % n := by
          rw [zero_add, show k.1 + 1 + shift = shift + n by omega, Nat.add_mod_right]
        rw [h1, hadd1, Nat.mod_eq_of_lt hk2]
      · apply Fin.ext
        dsimp only [rot_s]
        rw [rotPerm_apply]
        dsimp only
        have hkval : k.1 + 1 = n := by omega
        have hrlast : (rot_s k).1 + 1 = n := by omega
        have h1 : (0 + shift) % n = (k.1 + 1 + shift) % n := by
          rw [zero_add, show k.1 + 1 + shift = shift + n by omega, Nat.add_mod_right]
        rw [h1, hadd1, hrlast, Nat.mod_self]
    have hgap_P : cyclicGap L P_lift (rot_s i) = cyclicGap L Phat i := (hshift i).symm
    have hstep := congrArg rot_s.symm (hsucc i)
    rw [Equiv.symm_apply_apply] at hstep
    by_cases hk : (rot_s i).1 + 1 < n <;> by_cases hi : i.1 + 1 < n
    · simp only [hk, hi, ↓reduceDIte] at hstep
      rw [cyclicGap_lt L Q_lift (rot_s i) hk, cyclicGap_lt L Qhat i hi]
      rw [cyclicGap_lt L P_lift (rot_s i) hk, cyclicGap_lt L Phat i hi] at hgap_P
      dsimp only [Q_lift, dhat]
      rw [← hstep, Equiv.symm_apply_apply]
      linarith
    · simp only [hk, hi, ↓reduceDIte] at hstep
      rw [cyclicGap_lt L Q_lift (rot_s i) hk, cyclicGap_last L Qhat i hi]
      rw [cyclicGap_lt L P_lift (rot_s i) hk, cyclicGap_last L Phat i hi] at hgap_P
      dsimp only [Q_lift, dhat]
      rw [← hstep, Equiv.symm_apply_apply]
      linarith
    · simp only [hk, hi, ↓reduceDIte] at hstep
      rw [cyclicGap_last L Q_lift (rot_s i) hk, cyclicGap_lt L Qhat i hi]
      rw [cyclicGap_last L P_lift (rot_s i) hk, cyclicGap_lt L Phat i hi] at hgap_P
      dsimp only [Q_lift, dhat]
      rw [← hstep, Equiv.symm_apply_apply]
      linarith
    · simp only [hk, hi, ↓reduceDIte] at hstep
      rw [cyclicGap_last L Q_lift (rot_s i) hk, cyclicGap_last L Qhat i hi]
      rw [cyclicGap_last L P_lift (rot_s i) hk, cyclicGap_last L Phat i hi] at hgap_P
      dsimp only [Q_lift, dhat]
      rw [← hstep, Equiv.symm_apply_apply]
      linarith
  let X_Q : Fin n → ℝ := fun i ↦ x₀ + Qhat i
  have hXQ_lift : IsCyclicLift L Q X_Q :=
    isCyclicLift_iff.mpr ⟨fun a b hab ↦ by dsimp only [X_Q]; linarith [hQhat_mono hab],
      fun _ ↦ by dsimp only [X_Q]; linarith [hQhat_wrap], σq, fun i ↦ hqtilde_coe (σq i)⟩
  have hXQ_gap : ∀ i : Fin n, cyclicGap L X_Q i = cyclicGap L Qhat i := by
    intro i
    have heq : X_Q = fun j ↦ Qhat j + x₀ := by ext j; dsimp only [X_Q]; ring
    rw [heq]
    exact cyclicGap_add_const L x₀ Qhat i
  have hQ_lift_gap_all : ∀ j : Fin n, cyclicGap L Q_lift j = cyclicGap L X_Q (rot_s.symm j) := by
    intro j
    rw [hXQ_gap, ← hQ_lift_gap (rot_s.symm j), Equiv.apply_symm_apply]
  have hQ_lift_gap_nonneg : ∀ j : Fin n, 0 ≤ cyclicGap L Q_lift j := by
    intro j
    rw [hQ_lift_gap_all j]
    exact cyclicGap_nonneg_of_lift hXQ_lift (rot_s.symm j)
  have hQ_lift_mono : Monotone Q_lift := monotone_of_cyclicGap_nonneg hQ_lift_gap_nonneg
  have hQ_lift_wrap : Q_lift ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ Q_lift ⟨0, hn⟩ + L := by
    have hlast := hQ_lift_gap_nonneg ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    rw [cyclicGap_last L Q_lift ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ (by dsimp only; omega)] at hlast
    linarith
  have hdisp_le : ∀ i : Fin n, |Q_lift i - P_lift i| ≤ L / 2 := by
    intro i
    dsimp only [Q_lift, dhat]
    rw [add_sub_cancel_left]
    exact hQhat_disp_le (rot_s.symm i)
  have hdist_eq : ∀ i : Fin n,
      dist (P_lift i : AddCircle L) (Q_lift i : AddCircle L) = |Q_lift i - P_lift i| := by
    intro i
    rw [dist_comm, dist_eq_norm, ← AddCircle.coe_sub,
      (AddCircle.norm_coe_eq_abs_iff L hL.ne').mpr (by rw [abs_of_pos hL]; exact hdisp_le i)]
  refine ⟨Q_lift, X_Q, hQ_lift_mono, hQ_lift_wrap, hXQ_lift,
    fun i ↦ ⟨rot_s.symm i, hQ_lift_gap_all i⟩, hdisp_le, hdist_eq, ?_⟩
  cases obj
  · rw [cyclicCost_minSum, cyclicCost_minSum, cyclicCostOne_eq_sum_dist]
    simp_rw [hdist_eq]
    have hsum_eq : ∑ i : Fin n, |Q_lift i - P_lift i| = lineCostOne Phat Qhat := by
      rw [lineCostOne_eq_sum_abs]
      have h1 := Equiv.sum_comp rot_s.symm (fun j ↦ |Phat j - Qhat j|)
      rw [← h1]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [Q_lift, dhat]
      rw [add_sub_cancel_left, abs_sub_comm]
    rw [hsum_eq, ← hcost1_eq]
    exact hrearr.1
  · rw [cyclicCost_minMax, cyclicCost_minMax, cyclicCostInf_le_iff hn]
    intro i
    rw [hdist_eq i]
    have h1 : |Q_lift i - P_lift i| = dist (Phat (rot_s.symm i)) (Qhat (rot_s.symm i)) := by
      dsimp only [Q_lift, dhat]
      rw [add_sub_cancel_left, Real.dist_eq, abs_sub_comm]
    rw [h1, ← hcostInf_eq]
    exact le_trans (dist_le_lineCostInf Phat Qhat (rot_s.symm i)) hrearr.2

/-- Unwrapped order-preserving optimal lift for cyclic Connectivity-Maintenance:
for any sorted lift `P_lift` of `P` on `AddCircle L` (`0 < n`, `0 < L ≤ n * r`), there exists a
sorted lift `Q_lift` aligned with `P_lift` that is feasible, satisfies
`dist (P_lift i) (Q_lift i) = |Q_lift i - P_lift i| ≤ L / 2`, and achieves `optCyclicConn`. -/
theorem exists_unwrapped_optimal_cyclicConn {n : ℕ} (hn : 0 < n) {L r : ℝ} (hL : 0 < L)
    (hlen : L ≤ n * r) (obj : Objective) {P_lift : Fin n → ℝ}
    (hP_mono : Monotone P_lift)
    (hP_wrap : P_lift ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ P_lift ⟨0, hn⟩ + L) :
    ∃ Q_lift : Fin n → ℝ,
      Monotone Q_lift ∧
      Q_lift ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ Q_lift ⟨0, hn⟩ + L ∧
      (∀ i : Fin n, cyclicGap L Q_lift i ≤ r) ∧
      (∀ i : Fin n, |Q_lift i - P_lift i| ≤ L / 2) ∧
      (∀ i : Fin n,
        dist (P_lift i : AddCircle L) (Q_lift i : AddCircle L) = |Q_lift i - P_lift i|) ∧
      cyclicCost L obj (fun i ↦ (P_lift i : AddCircle L)) (fun i ↦ (Q_lift i : AddCircle L)) =
        optCyclicConn L obj (fun i ↦ (P_lift i : AddCircle L)) r := by
  obtain ⟨Q, d, x, hQ, hopt_eq, hd, hnocross⟩ :=
    claim_not_crossing_origin_conn hn hL hlen obj (fun i ↦ (P_lift i : AddCircle L))
  obtain ⟨Q_lift, X_Q, hQ_mono, hQ_wrap, hXQ_lift, hgap_eq, hdisp, hdist, hcost_le⟩ :=
    exists_aligned_unwrapped_lift hn hL obj hP_mono hP_wrap hd hnocross
  obtain ⟨X_Q', hXQ'_lift, hXQ'_gap⟩ := isCyclicConnFeasible_iff.mp hQ
  have hQ_lift_gaps : ∀ i : Fin n, cyclicGap L Q_lift i ≤ r := by
    intro i
    obtain ⟨j, hj⟩ := hgap_eq i
    obtain ⟨k, hk⟩ := cyclicGap_eq_rot_of_same_lift hn hL hXQ_lift hXQ'_lift j
    rw [hj, hk]
    exact hXQ'_gap k
  have hQ_lift_feas : IsCyclicConnFeasible L r (fun i ↦ (Q_lift i : AddCircle L)) :=
    isCyclicConnFeasible_iff.mpr
      ⟨Q_lift, isCyclicLift_iff.mpr ⟨hQ_mono, fun _ ↦ hQ_wrap, Equiv.refl _, fun _ ↦ rfl⟩,
        hQ_lift_gaps⟩
  refine ⟨Q_lift, hQ_mono, hQ_wrap, hQ_lift_gaps, hdisp, hdist, ?_⟩
  exact le_antisymm (hopt_eq ▸ hcost_le) (optCyclicConn_le L obj hQ_lift_feas)

/-- Unwrapped order-preserving optimal lift for cyclic Points-Spreading:
for any sorted lift `P_lift` of `P` on `AddCircle L` (`0 < n`, `n * r ≤ L`, `0 < L`), there exists
a sorted lift `Q_lift` aligned with `P_lift` that is feasible, satisfies
`dist (P_lift i) (Q_lift i) = |Q_lift i - P_lift i| ≤ L / 2`, and achieves `optCyclicSpread`. -/
theorem exists_unwrapped_optimal_cyclicSpread {n : ℕ} (hn : 0 < n) {L r : ℝ} (hL : 0 < L)
    (hlen : n * r ≤ L) (obj : Objective) {P_lift : Fin n → ℝ}
    (hP_mono : Monotone P_lift)
    (hP_wrap : P_lift ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ P_lift ⟨0, hn⟩ + L) :
    ∃ Q_lift : Fin n → ℝ,
      Monotone Q_lift ∧
      Q_lift ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ Q_lift ⟨0, hn⟩ + L ∧
      (∀ i : Fin n, r ≤ cyclicGap L Q_lift i) ∧
      (∀ i : Fin n, |Q_lift i - P_lift i| ≤ L / 2) ∧
      (∀ i : Fin n,
        dist (P_lift i : AddCircle L) (Q_lift i : AddCircle L) = |Q_lift i - P_lift i|) ∧
      cyclicCost L obj (fun i ↦ (P_lift i : AddCircle L)) (fun i ↦ (Q_lift i : AddCircle L)) =
        optCyclicSpread L obj (fun i ↦ (P_lift i : AddCircle L)) r := by
  obtain ⟨Q, d, x, hQ, hopt_eq, hd, hnocross⟩ :=
    claim_not_crossing_origin_spread hn hL hlen obj (fun i ↦ (P_lift i : AddCircle L))
  obtain ⟨Q_lift, X_Q, hQ_mono, hQ_wrap, hXQ_lift, hgap_eq, hdisp, hdist, hcost_le⟩ :=
    exists_aligned_unwrapped_lift hn hL obj hP_mono hP_wrap hd hnocross
  obtain ⟨X_Q', hXQ'_lift, hXQ'_gap⟩ := isCyclicSpreadFeasible_iff.mp hQ
  have hQ_lift_gaps : ∀ i : Fin n, r ≤ cyclicGap L Q_lift i := by
    intro i
    obtain ⟨j, hj⟩ := hgap_eq i
    obtain ⟨k, hk⟩ := cyclicGap_eq_rot_of_same_lift hn hL hXQ_lift hXQ'_lift j
    rw [hj, hk]
    exact hXQ'_gap k
  have hQ_lift_feas : IsCyclicSpreadFeasible L r (fun i ↦ (Q_lift i : AddCircle L)) :=
    isCyclicSpreadFeasible_iff.mpr
      ⟨Q_lift, isCyclicLift_iff.mpr ⟨hQ_mono, fun _ ↦ hQ_wrap, Equiv.refl _, fun _ ↦ rfl⟩,
        hQ_lift_gaps⟩
  refine ⟨Q_lift, hQ_mono, hQ_wrap, hQ_lift_gaps, hdisp, hdist, ?_⟩
  exact le_antisymm (hopt_eq ▸ hcost_le) (optCyclicSpread_le L obj hQ_lift_feas)

end Papers.arxiv_2608_22219
