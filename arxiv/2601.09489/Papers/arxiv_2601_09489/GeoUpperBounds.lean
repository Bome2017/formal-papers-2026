module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peyman Afshani, Rezaul Chowdhury, Inge Li
   Gørtz, Mayank Goswami, Francesco Silvestri, Mariafiore Tognon, "How many users have been here
   for a long time? Efficient solutions for counting long aggregated visits", arXiv:2601.09489,
   https://arxiv.org/abs/2601.09489. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2601_09489.ColoredDominance
public import Papers.arxiv_2601_09489.GeoTabulation
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sections 4.4.2–4.4.3: 1D & Higher-Dimensional Upper Bounds for Geometric-CLAV

This module formalizes Sections 4.4.2–4.4.3 (`sec:geom1dim`, `sec:geomhigherdim`,
`main.tex:880-953`) of `arXiv:2601.09489` using genuine, instance-independent
`StaticCellProbeScheme` constructions on `Cslib.CellProbe` unconditionally under standard Lean
axioms:

## Main definitions
- `intervalAggTime`, `isMinimalInterval`, `userMinimalIntervals`, `allMinimalIntervals`,
  `liftMinimalIntervals`: minimal qualifying intervals `[a, b]` for 1D Geometric-CLAV and their
  2D lifting `(m - 1 - a, b, u)` (`main.tex:884-901`).
- `projCLAV`: slab projection of a rank-space `d`-dimensional `GeoCLAVInstance` onto coordinate 0.

## Main results
- `card_allMinimalIntervals_le_tripleCount` (Lemma, `main.tex:891-898`): the total number of
  minimal intervals across all users is at most `N = inst.tripleCount`.
- `liftMinimalIntervals_coloredDomCount_eq`: exact equivalence between 1D CLAV interval queries and
  2D colored dominance counting on `liftMinimalIntervals`.
- `thm_1d` (`\label{thm:1d}`, `main.tex:916-920`): 1D Geometric-CLAV in `O(min(N, m ^ 2) + 1)`
  words and `O(Nat.log w (n_{Q,k} + 2) + 1)` cell probes.
- `thm_geometric` (`\label{thm:geometric}`, `main.tex:926-940`): `d`-dimensional Geometric-CLAV
  in `O(min(N * m ^ (2 * d - 2), m ^ (2 * d)) + 1)` words and `O(Nat.log w (n_{Q,k} + 2) + 1)`
  cell probes via slab projection onto `thm_1d`.
- `thm_geometric_approx_threshold` (`main.tex:952`): factor-2 threshold approximation for arbitrary
  query thresholds `k ∈ [1, K]` using `Nat.log 2 K + 1` power-of-two copies.

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2601_09489

open Finset Cslib.CellProbe
open scoped BigOperators

/-! ### 3. Section 4.4.2: Minimal Intervals Lemma & 1D Geometric-CLAV (`thm:1d`) -/

/-- Aggregate stay time `τ_{u,[a,b]}` of user `u` in closed 1D index interval `[a, b]`. -/
def intervalAggTime {n m : ℕ} (inst : CLAVInstance n m) (u : Fin n) (a b : Fin m) : ℝ :=
  inst.aggTime u (univ.filter fun j : Fin m => a ≤ j ∧ j ≤ b)

/-- Aggregate stay time `τ_{u,(a,b]}` of user `u` in half-open 1D index interval `(a, b]`. -/
def intervalOpenLeftAggTime {n m : ℕ} (inst : CLAVInstance n m) (u : Fin n) (a b : Fin m) : ℝ :=
  inst.aggTime u (univ.filter fun j : Fin m => a < j ∧ j ≤ b)

/-- Aggregate stay time `τ_{u,[a,b)}` of user `u` in half-open 1D index interval `[a, b)`. -/
def intervalOpenRightAggTime {n m : ℕ} (inst : CLAVInstance n m) (u : Fin n)
    (a b : Fin m) : ℝ :=
  inst.aggTime u (univ.filter fun j : Fin m => a ≤ j ∧ j < b)

/-- A minimal interval `[a, b]` for user `u` and threshold `k` (`main.tex:885-887`):
`a ≤ b`, `τ_{u,[a,b]} ≥ k`, `τ_{u,(a,b]} < k`, and `τ_{u,[a,b)} < k`. -/
def isMinimalInterval {n m : ℕ} (inst : CLAVInstance n m) (k : ℝ) (u : Fin n)
    (a b : Fin m) : Prop :=
  a ≤ b ∧
  k ≤ intervalAggTime inst u a b ∧
  intervalOpenLeftAggTime inst u a b < k ∧
  intervalOpenRightAggTime inst u a b < k

/-- Set `M_u` of all minimal intervals for user `u` (`main.tex:889`). -/
noncomputable def userMinimalIntervals {n m : ℕ} (inst : CLAVInstance n m) (k : ℝ) (u : Fin n) :
    Finset (Fin m × Fin m) := by
  classical
  exact univ.filter fun ab => isMinimalInterval inst k u ab.1 ab.2

/-- Set of all `(a, b, u)` where `[a, b] ∈ M_u` is a minimal interval for user `u`. -/
noncomputable def allMinimalIntervals {n m : ℕ} (inst : CLAVInstance n m) (k : ℝ) :
    Finset (Fin m × Fin m × Fin n) := by
  classical
  exact univ.filter fun t => isMinimalInterval inst k t.2.2 t.1 t.2.1

/-- Every minimal interval `[a, b]` for user `u` has strictly positive stay time at its starting
point `a` (`main.tex:896`). -/
theorem minimalInterval_start_pos {n m : ℕ} (inst : CLAVInstance n m) {k : ℝ} {u : Fin n}
    {a b : Fin m} (hmin : isMinimalInterval inst k u a b) :
    0 < inst.time u a := by
  rcases hmin with ⟨hab, hge, hopenL, _⟩
  have hsplit : (univ.filter fun j : Fin m => a ≤ j ∧ j ≤ b) =
      insert a (univ.filter fun j : Fin m => a < j ∧ j ≤ b) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨haj, hjb⟩
      rcases eq_or_lt_of_le haj with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hlt, hjb⟩
    · rintro (rfl | ⟨hlt, hjb⟩)
      · exact ⟨le_rfl, hab⟩
      · exact ⟨hlt.le, hjb⟩
  have hnotmem : a ∉ univ.filter fun j : Fin m => a < j ∧ j ≤ b := by
    simp
  have hsum : intervalAggTime inst u a b = inst.time u a + intervalOpenLeftAggTime inst u a b := by
    unfold intervalAggTime intervalOpenLeftAggTime
    rw [inst.aggTime_eq_sum, inst.aggTime_eq_sum, hsplit, Finset.sum_insert hnotmem]
  linarith

/-- Minimal intervals for the same user have distinct starting points (`main.tex:895-896`). -/
theorem minimalInterval_unique_end {n m : ℕ} (inst : CLAVInstance n m) {k : ℝ} {u : Fin n}
    {a b₁ b₂ : Fin m} (h₁ : isMinimalInterval inst k u a b₁)
    (h₂ : isMinimalInterval inst k u a b₂) : b₁ = b₂ := by
  rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
  · exfalso
    have hsub : (univ.filter fun j : Fin m => a ≤ j ∧ j ≤ b₁) ⊆
        univ.filter fun j : Fin m => a ≤ j ∧ j < b₂ := fun j hj => by
      have hj' := (mem_filter.mp hj).2
      exact mem_filter.mpr ⟨mem_univ j, hj'.1, lt_of_le_of_lt hj'.2 hlt⟩
    have hmono : intervalAggTime inst u a b₁ ≤ intervalOpenRightAggTime inst u a b₂ :=
      inst.aggTime_mono u hsub
    linarith [h₁.2.1, h₂.2.2.2]
  · rfl
  · exfalso
    have hsub : (univ.filter fun j : Fin m => a ≤ j ∧ j ≤ b₂) ⊆
        univ.filter fun j : Fin m => a ≤ j ∧ j < b₁ := fun j hj => by
      have hj' := (mem_filter.mp hj).2
      exact mem_filter.mpr ⟨mem_univ j, hj'.1, lt_of_le_of_lt hj'.2 hgt⟩
    have hmono : intervalAggTime inst u a b₂ ≤ intervalOpenRightAggTime inst u a b₁ :=
      inst.aggTime_mono u hsub
    linarith [h₂.2.1, h₁.2.2.2]

/-- **Lemma (`main.tex:891-898`)**:
The total number of minimal intervals across all users is at most `N = inst.tripleCount`. -/
theorem card_allMinimalIntervals_le_tripleCount {n m : ℕ} (inst : CLAVInstance n m) (k : ℝ) :
    (allMinimalIntervals inst k).card ≤ inst.tripleCount := by
  classical
  rw [inst.tripleCount_eq_card_triples]
  refine Finset.card_le_card_of_injOn (fun t => (t.2.2, t.1))
    (fun t ht => by
      have hmin : isMinimalInterval inst k t.2.2 t.1 t.2.1 := by
        unfold allMinimalIntervals at ht; exact (mem_filter.mp ht).2
      exact (inst.mem_triples_iff (t.2.2, t.1)).mpr (minimalInterval_start_pos inst hmin))
    (fun t₁ ht₁ t₂ ht₂ heq => by
      have h1 : isMinimalInterval inst k t₁.2.2 t₁.1 t₁.2.1 := by
        unfold allMinimalIntervals at ht₁; exact (mem_filter.mp ht₁).2
      have h2 : isMinimalInterval inst k t₂.2.2 t₂.1 t₂.2.1 := by
        unfold allMinimalIntervals at ht₂; exact (mem_filter.mp ht₂).2
      rcases Prod.mk.inj heq with ⟨hu, ha⟩
      rcases t₁ with ⟨a₁, b₁, u₁⟩
      rcases t₂ with ⟨a₂, b₂, u₂⟩
      dsimp only at hu ha h1 h2
      subst hu; subst ha
      exact Prod.ext rfl (Prod.ext (minimalInterval_unique_end inst h1 h2) rfl))

/-- Every qualifying interval `[qa, qb]` (`qa ≤ qb`, `0 < k`) contains a minimal interval
`[a, b] ⊆ [qa, qb]` for user `u`. -/
theorem exists_minimalInterval_sub {n m : ℕ} (inst : CLAVInstance n m) {k : ℝ} (hk : 0 < k)
    {u : Fin n} {qa qb : Fin m} (hq : qa ≤ qb) (hqual : k ≤ intervalAggTime inst u qa qb) :
    ∃ a b : Fin m, qa ≤ a ∧ b ≤ qb ∧ isMinimalInterval inst k u a b := by
  classical
  let C : Finset (Fin m × Fin m) :=
    univ.filter fun p =>
      qa ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ qb ∧ k ≤ intervalAggTime inst u p.1 p.2
  have hne : C.Nonempty :=
    ⟨(qa, qb), mem_filter.mpr ⟨mem_univ _, le_rfl, hq, le_rfl, hqual⟩⟩
  obtain ⟨⟨a, b⟩, habC, hminLen⟩ :=
    Finset.exists_min_image C (fun p => p.2.val - p.1.val) hne
  have hab' := (mem_filter.mp habC).2
  dsimp only at hab'
  refine ⟨a, b, hab'.1, hab'.2.2.1, hab'.2.1, hab'.2.2.2, ?_, ?_⟩
  · -- `intervalOpenLeftAggTime inst u a b < k`
    by_cases hlt : a < b
    · let a' : Fin m := ⟨a.val + 1, by have := b.isLt; have := Fin.lt_def.mp hlt; omega⟩
      have hfilt : (univ.filter fun j : Fin m => a < j ∧ j ≤ b) =
          univ.filter fun j : Fin m => a' ≤ j ∧ j ≤ b := by
        ext j; simp only [mem_filter, mem_univ, true_and, Fin.lt_def, Fin.le_def, a']; omega
      have heq : intervalOpenLeftAggTime inst u a b = intervalAggTime inst u a' b := by
        unfold intervalOpenLeftAggTime intervalAggTime; rw [hfilt]
      rw [heq]
      by_contra hge
      have hmem' : (a', b) ∈ C := mem_filter.mpr ⟨mem_univ _,
        Fin.le_def.mpr (by have := Fin.le_def.mp hab'.1; dsimp only [a']; omega),
        Fin.le_def.mpr (by have := Fin.lt_def.mp hlt; dsimp only [a']; omega),
        hab'.2.2.1, not_lt.mp hge⟩
      have hle := hminLen (a', b) hmem'
      dsimp only [a'] at hle
      have := Fin.lt_def.mp hlt
      omega
    · have hemp : (univ.filter fun j : Fin m => a < j ∧ j ≤ b) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro j hj; have := (mem_filter.mp hj).2; exact hlt (lt_of_lt_of_le this.1 this.2)
      unfold intervalOpenLeftAggTime
      rw [hemp, inst.aggTime_empty]
      exact hk
  · -- `intervalOpenRightAggTime inst u a b < k`
    by_cases hlt : a < b
    · let b' : Fin m := ⟨b.val - 1, by have := b.isLt; omega⟩
      have hfilt : (univ.filter fun j : Fin m => a ≤ j ∧ j < b) =
          univ.filter fun j : Fin m => a ≤ j ∧ j ≤ b' := by
        ext j; simp only [mem_filter, mem_univ, true_and, Fin.lt_def, Fin.le_def, b']
        have := Fin.lt_def.mp hlt; omega
      have heq : intervalOpenRightAggTime inst u a b = intervalAggTime inst u a b' := by
        unfold intervalOpenRightAggTime intervalAggTime; rw [hfilt]
      rw [heq]
      by_contra hge
      have hmem' : (a, b') ∈ C := mem_filter.mpr ⟨mem_univ _, hab'.1,
        Fin.le_def.mpr (by have := Fin.lt_def.mp hlt; dsimp only [b']; omega),
        Fin.le_def.mpr (by have := Fin.le_def.mp hab'.2.2.1; dsimp only [b']; omega),
        not_lt.mp hge⟩
      have hle := hminLen (a, b') hmem'
      dsimp only [b'] at hle
      have := Fin.lt_def.mp hlt
      omega
    · have hemp : (univ.filter fun j : Fin m => a ≤ j ∧ j < b) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro j hj; have := (mem_filter.mp hj).2; exact hlt (lt_of_le_of_lt this.1 this.2)
      unfold intervalOpenRightAggTime
      rw [hemp, inst.aggTime_empty]
      exact hk

/-- 2D lifting of `allMinimalIntervals inst k` (`main.tex:900-901`): maps each minimal interval
`(a, b, u)` to the colored 2D point `(m - 1 - a, b, u) ∈ Fin m × Fin m × Fin n` (`(-a, b)`
shifted by `m - 1` into `Fin m × Fin m`). -/
noncomputable def liftMinimalIntervals {n m : ℕ} (inst : CLAVInstance n m) (k : ℝ) :
    Finset (Fin m × Fin m × Fin n) := by
  classical
  exact (allMinimalIntervals inst k).image fun t =>
    (⟨m - 1 - t.1.val, by have := t.1.isLt; omega⟩, t.2.1, t.2.2)

/-- The lifted 2D point set has cardinality at most `inst.tripleCount`. -/
theorem card_liftMinimalIntervals_le_tripleCount {n m : ℕ} (inst : CLAVInstance n m) (k : ℝ) :
    (liftMinimalIntervals inst k).card ≤ inst.tripleCount :=
  card_image_le.trans (card_allMinimalIntervals_le_tripleCount inst k)

/-- Exact lifting equivalence (`main.tex:900-915`): for any `0 < k` and `qa ≤ qb`, the 2D colored
dominance count of `liftMinimalIntervals inst k` at `(m - 1 - qa, qb)` equals the 1D CLAV count
on `[qa, qb]`. -/
theorem liftMinimalIntervals_coloredDomCount_eq {n m : ℕ} (inst : CLAVInstance n m) {k : ℝ}
    (hk : 0 < k) {qa qb : Fin m} (hq : qa ≤ qb) :
    coloredDomCount (liftMinimalIntervals inst k)
      (⟨m - 1 - qa.val, by have := qa.isLt; omega⟩, qb) =
    inst.clavCount (univ.filter fun j : Fin m => qa ≤ j ∧ j ≤ qb) k := by
  classical
  rw [inst.clavCount_eq_card_qualifyingUsers]
  have hq_eq : inst.qualifyingUsers (univ.filter fun j : Fin m => qa ≤ j ∧ j ≤ qb) k =
      univ.filter (fun u =>
        k ≤ inst.aggTime u (univ.filter fun j : Fin m => qa ≤ j ∧ j ≤ qb)) := by
    ext u; simp [inst.mem_qualifyingUsers_iff]
  rw [hq_eq]
  exact (coloredDomCount_eq_card_filter (liftMinimalIntervals inst k)
    (⟨m - 1 - qa.val, by have := qa.isLt; omega⟩, qb)
    (fun u => k ≤ inst.aggTime u (univ.filter fun j : Fin m => qa ≤ j ∧ j ≤ qb))
    (fun u => by
    constructor
    · intro hqual
      obtain ⟨a, b, ha, hb, hmin⟩ := exists_minimalInterval_sub inst hk hq hqual
      refine ⟨(⟨m - 1 - a.val, by have := a.isLt; omega⟩, b, u), ?_, ?_, hb, rfl⟩
      · unfold liftMinimalIntervals
        exact mem_image.mpr ⟨(a, b, u), by
          unfold allMinimalIntervals; exact mem_filter.mpr ⟨mem_univ _, hmin⟩, rfl⟩
      · refine Fin.le_def.mpr ?_
        have := Fin.le_def.mp ha
        have := a.isLt
        have := qa.isLt
        dsimp only; omega
    · rintro ⟨p, hp, hpx, hpy, hpu⟩
      unfold liftMinimalIntervals at hp
      obtain ⟨⟨a, b, u'⟩, hmem, hpEq⟩ := mem_image.mp hp
      have hmin : isMinimalInterval inst k u' a b := by
        unfold allMinimalIntervals at hmem; exact (mem_filter.mp hmem).2
      have huEq : u' = u := by
        have := congrArg (fun x => x.2.2) hpEq
        exact this.trans hpu
      subst huEq
      have ha : qa ≤ a := by
        have hx := Fin.le_def.mp hpx
        have h1 : p.1.val = m - 1 - a.val := congrArg (fun x => x.1.val) hpEq.symm
        rw [h1] at hx
        have := a.isLt; have := qa.isLt
        exact Fin.le_def.mpr (by dsimp only at hx; omega)
      have hb : b ≤ qb := by
        have h2 : p.2.1 = b := congrArg (fun x => x.2.1) hpEq.symm
        exact h2 ▸ hpy
      have hsub : (univ.filter fun j : Fin m => a ≤ j ∧ j ≤ b) ⊆
          univ.filter fun j : Fin m => qa ≤ j ∧ j ≤ qb := fun j hj => by
        have hj' := (mem_filter.mp hj).2
        exact mem_filter.mpr ⟨mem_univ j, ha.trans hj'.1, hj'.2.trans hb⟩
      exact hmin.2.1.trans (inst.aggTime_mono u' hsub))).symm

/-- Core 1D CLAV interval scheme via 2D colored dominance counting (`coloredDom2D_scheme_exists`):
for fixed universal constants `C_s, C_p` from a 2D colored dominance family, any 1D CLAV instance
with at most `N` positive-time triplets can be answered on closed index intervals `[qa, qb]` in
at most `C_s * (N + m + 1)` words and `C_p * (Nat.log w (ans + 2) + 1)` cell probes. -/
private theorem clav1D_dom_scheme {C_s C_p n m N w : ℕ} {k : ℝ} (hk : 0 < k)
    (hw : max 2 (Nat.log 2 (N + m + n + 2) + 2) ≤ w)
    (hdom : ∃ sch : StaticCellProbeScheme {S : Finset (Fin m × Fin m × Fin n) // S.card ≤ N}
        (Fin m × Fin m) ℕ,
      sch.wordBits = w ∧
      sch.space ≤ C_s * (N + m + 1) ∧
      (∀ q, IsReadOnly (sch.queryTree q)) ∧
      (∀ S q, sch.answer S q = coloredDomCount S.val q) ∧
      (∀ S q, sch.queryProbes S q ≤ C_p * (Nat.log w (coloredDomCount S.val q + 2) + 1))) :
    ∃ sch : StaticCellProbeScheme {inst : CLAVInstance n m // inst.tripleCount ≤ N}
        (Fin m × Fin m) ℕ,
      sch.wordBits = w ∧
      sch.space ≤ C_s * (N + m + 1) ∧
      (∀ q, IsReadOnly (sch.queryTree q)) ∧
      (∀ inst q, sch.answer inst q =
        inst.val.clavCount (univ.filter fun j : Fin m => q.1 ≤ j ∧ j ≤ q.2) k) ∧
      (∀ inst q, sch.queryProbes inst q ≤
        C_p * (Nat.log w
          (inst.val.clavCount (univ.filter fun j : Fin m => q.1 ≤ j ∧ j ≤ q.2) k + 2)
          + 1)) := by
  classical
  have _ := hw
  obtain ⟨sch0, hw0, hsp0, hro0, hans0, hpr0⟩ := hdom
  let liftInst : {inst : CLAVInstance n m // inst.tripleCount ≤ N} →
      {S : Finset (Fin m × Fin m × Fin n) // S.card ≤ N} := fun inst =>
    ⟨liftMinimalIntervals inst.val k,
      (card_liftMinimalIntervals_le_tripleCount inst.val k).trans inst.property⟩
  let qTree : (Fin m × Fin m) → ProbeTree sch0.space sch0.wordBits ℕ := fun q =>
    if q.1 ≤ q.2 then
      sch0.queryTree (⟨m - 1 - q.1.val, by have := q.1.isLt; omega⟩, q.2)
    else
      pure 0
  let sch : StaticCellProbeScheme {inst : CLAVInstance n m // inst.tripleCount ≤ N}
      (Fin m × Fin m) ℕ :=
    ⟨sch0.space, sch0.wordBits, fun inst => sch0.preprocess (liftInst inst), qTree⟩
  refine ⟨sch, hw0, hsp0, fun q => ?_, fun inst q => ?_, fun inst q => ?_⟩
  · dsimp only [sch, qTree]
    split_ifs
    · exact hro0 _
    · exact isReadOnly_pure 0
  · rw [sch.answer_eq]; dsimp only [sch, qTree]
    split_ifs with hq
    · have h1 := hans0 (liftInst inst) (⟨m - 1 - q.1.val, by have := q.1.isLt; omega⟩, q.2)
      rw [sch0.answer_eq] at h1
      exact h1.trans (liftMinimalIntervals_coloredDomCount_eq inst.val hk hq)
    · rw [ProbeTree.eval_pure]
      have hemp : (univ.filter fun j : Fin m => q.1 ≤ j ∧ j ≤ q.2) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro j hj; have := (mem_filter.mp hj).2; exact hq (this.1.trans this.2)
      rw [hemp, clavCount_empty_of_pos _ hk]
  · rw [sch.queryProbes_eq]; dsimp only [sch, qTree]
    split_ifs with hq
    · have h1 := hpr0 (liftInst inst) (⟨m - 1 - q.1.val, by have := q.1.isLt; omega⟩, q.2)
      rw [sch0.queryProbes_eq] at h1
      rwa [liftMinimalIntervals_coloredDomCount_eq inst.val hk hq] at h1
    · rw [ProbeTree.probes_pure]; exact Nat.zero_le _

/-! ### 4. Section 4.4.3: Higher Dimensions (`thm:geometric`) & Factor-2 Threshold Approximation -/

/-- Projection of a rank-space `d`-dimensional `GeoCLAVInstance` (`1 ≤ d`) onto its first
coordinate, restricted to points lying in the `(d - 1)`-dimensional slab `slab` on coordinates
`1, …, d - 1` (`main.tex:934-939`). -/
def projCLAV {d n m : ℕ} (hd : 1 ≤ d) (inst : GeoCLAVInstance d n m)
    (r : Fin m → Fin d → Fin m) (slab : Fin (d - 1) → Fin m × Fin m) : CLAVInstance n m where
  time := fun u x =>
    ∑ j ∈ univ.filter (fun j : Fin m =>
      r j ⟨0, hd⟩ = x ∧
      ∀ c : Fin (d - 1), (slab c).1 ≤ r j ⟨c.val + 1, by omega⟩ ∧
        r j ⟨c.val + 1, by omega⟩ ≤ (slab c).2),
      inst.time u j
  time_nonneg := fun u x => Finset.sum_nonneg fun j _ => inst.time_nonneg u j

/-- Projecting a `d`-dimensional instance onto a `(d - 1)`-dimensional slab does not increase the
number of positive-time `(user, location)` triplets. -/
theorem projCLAV_tripleCount_le {d n m : ℕ} (hd : 1 ≤ d) (inst : GeoCLAVInstance d n m)
    (r : Fin m → Fin d → Fin m) (slab : Fin (d - 1) → Fin m × Fin m) :
    (projCLAV hd inst r slab).tripleCount ≤ inst.tripleCount := by
  classical
  rw [(projCLAV hd inst r slab).tripleCount_eq_card_triples, inst.tripleCount_eq_card_triples]
  have hsub : (projCLAV hd inst r slab).triples ⊆
      inst.triples.image (fun p => (p.1, r p.2 ⟨0, hd⟩)) := by
    intro p hp
    have hpos : 0 < (projCLAV hd inst r slab).time p.1 p.2 :=
      ((projCLAV hd inst r slab).mem_triples_iff p).mp hp
    dsimp only [projCLAV] at hpos
    by_contra hnot
    have hzero : ∑ j ∈ univ.filter (fun j : Fin m =>
        r j ⟨0, hd⟩ = p.2 ∧
        ∀ c : Fin (d - 1), (slab c).1 ≤ r j ⟨c.val + 1, by omega⟩ ∧
          r j ⟨c.val + 1, by omega⟩ ≤ (slab c).2),
        inst.time p.1 j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hr0 : r j ⟨0, hd⟩ = p.2 := (mem_filter.mp hj).2.1
      have hge := inst.time_nonneg p.1 j
      by_contra hne
      have hlt : 0 < inst.time p.1 j := lt_of_le_of_ne hge (Ne.symm hne)
      exact hnot (mem_image.mpr ⟨(p.1, j), (inst.mem_triples_iff (p.1, j)).mpr hlt,
        Prod.ext rfl hr0⟩)
    linarith
  exact (card_le_card hsub).trans card_image_le

/-- Exact equivalence between the projected 1D CLAV count on coordinate `0` and the `d`-dimensional
`geoClavCount` on `rankHyperrect q` (`main.tex:934-939`). -/
theorem projCLAV_clavCount_eq {d n m : ℕ} (hd : 1 ≤ d) (inst : GeoCLAVInstance d n m)
    (r : Fin m → Fin d → Fin m) (hr : ∀ j c, inst.pts j c = ((r j c).val : ℝ))
    (q : Fin d → Fin m × Fin m) (k : ℝ) :
    (projCLAV hd inst r (fun c : Fin (d - 1) => q ⟨c.val + 1, by omega⟩)).clavCount
        (univ.filter fun x : Fin m => (q ⟨0, hd⟩).1 ≤ x ∧ x ≤ (q ⟨0, hd⟩).2) k =
      inst.geoClavCount (rankHyperrect q) k := by
  classical
  let slab : Fin (d - 1) → Fin m × Fin m := fun c => q ⟨c.val + 1, by omega⟩
  rw [(projCLAV hd inst r slab).clavCount_eq_card_qualifyingUsers, inst.geoClavCount_eq,
    inst.clavCount_eq_card_qualifyingUsers]
  congr 1
  ext u
  rw [CLAVInstance.mem_qualifyingUsers_iff, CLAVInstance.mem_qualifyingUsers_iff]
  suffices hagg :
      (projCLAV hd inst r slab).aggTime u
        (univ.filter fun x : Fin m => (q ⟨0, hd⟩).1 ≤ x ∧ x ≤ (q ⟨0, hd⟩).2) =
      inst.aggTime u (inst.queryRegions (rankHyperrect q)) by
    rw [hagg]
  rw [(projCLAV hd inst r slab).aggTime_eq_sum, inst.aggTime_eq_sum]
  dsimp only [projCLAV]
  have hbi :
      (univ.filter fun x : Fin m => (q ⟨0, hd⟩).1 ≤ x ∧ x ≤ (q ⟨0, hd⟩).2).biUnion
      (fun x => univ.filter fun j : Fin m =>
        r j ⟨0, hd⟩ = x ∧
        ∀ c : Fin (d - 1), (slab c).1 ≤ r j ⟨c.val + 1, by omega⟩ ∧
          r j ⟨c.val + 1, by omega⟩ ≤ (slab c).2) =
      inst.queryRegions (rankHyperrect q) := by
    ext j
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, inst.mem_queryRegions_iff,
      Hyperrectangle.mem_iff, rankHyperrect_lo, rankHyperrect_hi, hr, Nat.cast_le, Fin.le_def]
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, hrx, hslab⟩ c
      by_cases hc0 : c.val = 0
      · have hcEq : c = ⟨0, hd⟩ := Fin.ext hc0
        subst hcEq
        rw [hrx]; exact ⟨hx1, hx2⟩
      · let c' : Fin (d - 1) := ⟨c.val - 1, by have := c.isLt; omega⟩
        have hcEq : c = ⟨c'.val + 1, by omega⟩ := Fin.ext (by dsimp only [c']; omega)
        rw [hcEq]
        exact hslab c'
    · intro hq
      refine ⟨r j ⟨0, hd⟩, hq ⟨0, hd⟩, rfl, fun c => hq ⟨c.val + 1, by omega⟩⟩
  rw [← hbi, Finset.sum_biUnion]
  intro x₁ _ x₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  exact hne ((mem_filter.mp hj₁).2.1.symm.trans (mem_filter.mp hj₂).2.1)

/-- General `d`-dimensional rank-space Geometric-CLAV upper bound without assuming `m ≤ N`:
space `≤ C_s * (min ((N + m) * m ^ (2 * d - 2)) (m ^ (2 * d)) + 1)` words of `w` bits and
`≤ C_p * (Nat.log w (n_{Q,k} + 2) + 1)` cell probes (`main.tex:926-940`). -/
theorem thm_geometric_general :
    ∃ C_s C_p : ℕ, ∀ {d n m N w : ℕ} {k : ℝ},
      1 ≤ d → 0 < k → max 2 (Nat.log 2 (N + m + n + 2) + 2) ≤ w →
      ∃ sch : StaticCellProbeScheme
          {inst : GeoCLAVInstance d n m //
            inst.tripleCount ≤ N ∧ ∀ j c, ∃ r : Fin m, inst.pts j c = (r.val : ℝ)}
          (Fin d → Fin m × Fin m) ℕ,
        sch.wordBits = w ∧
        sch.space ≤ C_s * (min ((N + m) * m ^ (2 * d - 2)) (m ^ (2 * d)) + 1) ∧
        (∀ q, IsReadOnly (sch.queryTree q)) ∧
        (∀ inst q, sch.answer inst q = inst.val.geoClavCount (rankHyperrect q) k) ∧
        (∀ inst q, sch.queryProbes inst q ≤
          C_p * (Nat.log w (inst.val.geoClavCount (rankHyperrect q) k + 2) + 1)) := by
  classical
  obtain ⟨C_s, C_p, hdom⟩ := coloredDom2D_scheme_exists
  refine ⟨2 * C_s + 1, C_p + 1, fun {d n m N w k} hd hk hw => ?_⟩
  -- Handle `m = 0` directly (empty query domain)
  by_cases hm0 : m = 0
  · subst hm0
    let sch : StaticCellProbeScheme
        {inst : GeoCLAVInstance d n 0 //
          inst.tripleCount ≤ N ∧ ∀ j c, ∃ r : Fin 0, inst.pts j c = (r.val : ℝ)}
        (Fin d → Fin 0 × Fin 0) ℕ :=
      ⟨0, w, fun _ i => Fin.elim0 i, fun q => Fin.elim0 (q ⟨0, hd⟩).1⟩
    exact ⟨sch, rfl, Nat.zero_le _, fun q => Fin.elim0 (q ⟨0, hd⟩).1,
      fun _ q => Fin.elim0 (q ⟨0, hd⟩).1, fun _ q => Fin.elim0 (q ⟨0, hd⟩).1⟩
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
  have hlog : Nat.log 2 (N + m + n + 2) + 2 ≤ w := (le_max_right 2 _).trans hw
  have hnw : n < 2 ^ w := by
    have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (N + m + n + 2)
    have h2 : 2 ^ (Nat.log 2 (N + m + n + 2) + 1) ≤ 2 ^ w :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hpowEq : 2 * (d - 1) = 2 * d - 2 := by omega
  have hmulPow : m ^ 2 * m ^ (2 * d - 2) = m ^ (2 * d) := by
    rw [← pow_add]; congr 1; omega
  -- Choose slab-projected 1D dominance vs. full `m ^ (2 * d)` rank-space tabulation
  by_cases hcase : N + m ≤ m ^ 2
  · obtain ⟨sch1, hw1, hsp1, hro1, hans1, hpr1⟩ :=
      clav1D_dom_scheme hk hw (hdom m n N w hw)
    let K := m ^ (2 * (d - 1))
    let eSlab := rectIdxEquiv (d - 1) m
    let S_tot := K * sch1.space
    have hS1_le : sch1.space ≤ 2 * C_s * (N + m) := by
      have h1 : N + m + 1 ≤ 2 * (N + m) := by omega
      calc sch1.space ≤ C_s * (N + m + 1) := hsp1
        _ ≤ C_s * (2 * (N + m)) := Nat.mul_le_mul_left C_s h1
        _ = 2 * C_s * (N + m) := by ring
    have hmin_eq : min ((N + m) * m ^ (2 * d - 2)) (m ^ (2 * d)) =
        (N + m) * m ^ (2 * d - 2) := by
      apply min_eq_left
      calc (N + m) * m ^ (2 * d - 2) ≤ m ^ 2 * m ^ (2 * d - 2) := Nat.mul_le_mul_right _ hcase
        _ = m ^ (2 * d) := hmulPow
    have hStot_le :
        S_tot ≤ (2 * C_s + 1) * (min ((N + m) * m ^ (2 * d - 2)) (m ^ (2 * d)) + 1) := by
      rw [hmin_eq]
      dsimp only [S_tot, K]
      rw [hpowEq]
      calc m ^ (2 * d - 2) * sch1.space
          ≤ m ^ (2 * d - 2) * (2 * C_s * (N + m)) := Nat.mul_le_mul_left _ hS1_le
        _ = 2 * C_s * ((N + m) * m ^ (2 * d - 2)) := by ring
        _ ≤ (2 * C_s + 1) * ((N + m) * m ^ (2 * d - 2) + 1) := by
            have := Nat.zero_le ((N + m) * m ^ (2 * d - 2))
            nlinarith
    have hOff : ∀ idx : Fin K, idx.val * sch1.space + sch1.space ≤ S_tot := fun idx => by
      dsimp only [S_tot]
      have h1 : (idx.val + 1) * sch1.space ≤ K * sch1.space :=
        Nat.mul_le_mul_right sch1.space idx.isLt
      rw [Nat.add_mul, one_mul] at h1; exact h1
    let preprocess :
        {inst : GeoCLAVInstance d n m //
          inst.tripleCount ≤ N ∧ ∀ j c, ∃ r : Fin m, inst.pts j c = (r.val : ℝ)} →
        Mem S_tot sch1.wordBits := fun inst cell =>
      if hS0 : sch1.space = 0 then
        Fin.elim0 ⟨cell.val,
          Nat.lt_of_lt_of_eq cell.isLt (by dsimp only [S_tot]; rw [hS0, mul_zero])⟩
      else
        have hSpos : 0 < sch1.space := Nat.pos_of_ne_zero hS0
        let r : Fin m → Fin d → Fin m := fun j c => Classical.choose (inst.property.2 j c)
        let idx : Fin K := ⟨cell.val / sch1.space,
          Nat.div_lt_of_lt_mul (by
            have hc := cell.isLt; dsimp only [S_tot] at hc; rwa [mul_comm])⟩
        let off : Fin sch1.space := ⟨cell.val % sch1.space, Nat.mod_lt _ hSpos⟩
        let pInst : {p : CLAVInstance n m // p.tripleCount ≤ N} :=
          ⟨projCLAV hd inst.val r (eSlab.symm idx),
            (projCLAV_tripleCount_le hd inst.val r (eSlab.symm idx)).trans inst.property.1⟩
        sch1.preprocess pInst off
    let qTree : (Fin d → Fin m × Fin m) → ProbeTree S_tot sch1.wordBits ℕ := fun q =>
      let idx := eSlab (fun c : Fin (d - 1) => q ⟨c.val + 1, by omega⟩)
      shiftTree (idx.val * sch1.space) (hOff idx) (sch1.queryTree (q ⟨0, hd⟩))
    let sch : StaticCellProbeScheme
        {inst : GeoCLAVInstance d n m //
          inst.tripleCount ≤ N ∧ ∀ j c, ∃ r : Fin m, inst.pts j c = (r.val : ℝ)}
        (Fin d → Fin m × Fin m) ℕ :=
      ⟨S_tot, sch1.wordBits, preprocess, qTree⟩
    have hagree : ∀ (inst : {inst : GeoCLAVInstance d n m //
          inst.tripleCount ≤ N ∧ ∀ j c, ∃ r : Fin m, inst.pts j c = (r.val : ℝ)})
        (idx : Fin K) (i : Fin sch1.space),
        let r : Fin m → Fin d → Fin m := fun j c => Classical.choose (inst.property.2 j c)
        let pInst : {p : CLAVInstance n m // p.tripleCount ≤ N} :=
          ⟨projCLAV hd inst.val r (eSlab.symm idx),
            (projCLAV_tripleCount_le hd inst.val r (eSlab.symm idx)).trans inst.property.1⟩
        preprocess inst ⟨idx.val * sch1.space + i.val,
            by have := hOff idx; have := i.isLt; omega⟩ =
          sch1.preprocess pInst i := by
      intro inst idx i
      have hSpos : 0 < sch1.space := (Nat.zero_le i.val).trans_lt i.isLt
      dsimp only [preprocess]
      simp only [Nat.ne_of_gt hSpos, ↓reduceDIte]
      have hdiv : (idx.val * sch1.space + i.val) / sch1.space = idx.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hSpos,
          Nat.div_eq_of_lt i.isLt, Nat.zero_add]
      have hmod : (idx.val * sch1.space + i.val) % sch1.space = i.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
      have hidxEq : (⟨(idx.val * sch1.space + i.val) / sch1.space,
          by rw [hdiv]; exact idx.isLt⟩ : Fin K) = idx :=
        Fin.ext hdiv
      have hoffEq : (⟨(idx.val * sch1.space + i.val) % sch1.space,
          Nat.mod_lt _ hSpos⟩ : Fin sch1.space) = i :=
        Fin.ext hmod
      rw [hidxEq, hoffEq]
    refine ⟨sch, hw1, hStot_le, fun q => isReadOnly_shiftTree _ _ (hro1 _), fun inst q => ?_,
      fun inst q => ?_⟩
    · rw [sch.answer_eq]; dsimp only [sch, qTree]
      let slab : Fin (d - 1) → Fin m × Fin m := fun c => q ⟨c.val + 1, by omega⟩
      let idx := eSlab slab
      let r : Fin m → Fin d → Fin m := fun j c => Classical.choose (inst.property.2 j c)
      let pInst : {p : CLAVInstance n m // p.tripleCount ≤ N} :=
        ⟨projCLAV hd inst.val r (eSlab.symm idx),
          (projCLAV_tripleCount_le hd inst.val r (eSlab.symm idx)).trans inst.property.1⟩
      have hsh := shiftTree_eval_and_probes (idx.val * sch1.space) (hOff idx)
        (hro1 (q ⟨0, hd⟩)) (sch1.preprocess pInst) (preprocess inst) (hagree inst idx)
      have h1 := hans1 pInst (q ⟨0, hd⟩)
      rw [sch1.answer_eq] at h1
      have hsymm : eSlab.symm idx = slab := Equiv.symm_apply_apply eSlab slab
      rw [hsh.1, h1]
      dsimp only [pInst]
      rw [hsymm]
      exact projCLAV_clavCount_eq hd inst.val r
        (fun j c => Classical.choose_spec (inst.property.2 j c)) q k
    · rw [sch.queryProbes_eq]; dsimp only [sch, qTree]
      let slab : Fin (d - 1) → Fin m × Fin m := fun c => q ⟨c.val + 1, by omega⟩
      let idx := eSlab slab
      let r : Fin m → Fin d → Fin m := fun j c => Classical.choose (inst.property.2 j c)
      let pInst : {p : CLAVInstance n m // p.tripleCount ≤ N} :=
        ⟨projCLAV hd inst.val r (eSlab.symm idx),
          (projCLAV_tripleCount_le hd inst.val r (eSlab.symm idx)).trans inst.property.1⟩
      have hsh := shiftTree_eval_and_probes (idx.val * sch1.space) (hOff idx)
        (hro1 (q ⟨0, hd⟩)) (sch1.preprocess pInst) (preprocess inst) (hagree inst idx)
      have h1 := hpr1 pInst (q ⟨0, hd⟩)
      rw [sch1.queryProbes_eq] at h1
      have hsymm : eSlab.symm idx = slab := Equiv.symm_apply_apply eSlab slab
      rw [hsh.2]
      refine h1.trans ?_
      dsimp only [pInst]
      rw [hsymm, projCLAV_clavCount_eq hd inst.val r
        (fun j c => Classical.choose_spec (inst.property.2 j c)) q k]
      exact Nat.mul_le_mul_right _ (Nat.le_succ C_p)
  · -- Tabulation branch (`m ^ 2 < N + m`): `m ^ (2 * d)` words, `1` probe
    obtain ⟨schT, hwT, hspT, hroT, hansT, hprT⟩ :=
      thm_tabulation_rank (d := d) (n := n) (m := m) (k := k) hnw
    let sch : StaticCellProbeScheme
        {inst : GeoCLAVInstance d n m //
          inst.tripleCount ≤ N ∧ ∀ j c, ∃ r : Fin m, inst.pts j c = (r.val : ℝ)}
        (Fin d → Fin m × Fin m) ℕ :=
      ⟨schT.space, schT.wordBits, fun inst => schT.preprocess ⟨inst.val, inst.property.2⟩,
        schT.queryTree⟩
    have hmin_eq : min ((N + m) * m ^ (2 * d - 2)) (m ^ (2 * d)) = m ^ (2 * d) := by
      apply min_eq_right
      calc m ^ (2 * d) = m ^ 2 * m ^ (2 * d - 2) := hmulPow.symm
        _ ≤ (N + m) * m ^ (2 * d - 2) := Nat.mul_le_mul_right _ (le_of_lt (not_le.mp hcase))
    refine ⟨sch, hwT, ?_, hroT, fun inst q => ?_, fun inst q => ?_⟩
    · dsimp only [sch]; rw [hspT, hmin_eq]
      have : 1 ≤ 2 * C_s + 1 := by omega
      nlinarith
    · rw [sch.answer_eq]; dsimp only [sch]
      exact (schT.answer_eq ⟨inst.val, inst.property.2⟩ q).symm.trans
        (hansT ⟨inst.val, inst.property.2⟩ q)
    · rw [sch.queryProbes_eq]; dsimp only [sch]
      have h1 := (schT.queryProbes_eq ⟨inst.val, inst.property.2⟩ q).symm.trans_le
        (hprT ⟨inst.val, inst.property.2⟩ q)
      have h2 : 1 ≤ (C_p + 1) * (Nat.log w (inst.val.geoClavCount (rankHyperrect q) k + 2) + 1) :=
        Nat.mul_pos (Nat.succ_pos C_p) (Nat.succ_pos _)
      omega

/-- **Theorem (`\label{thm:geometric}`, `main.tex:926-940`)**:
For `d ≥ 1` and active rank-space instances (`m ≤ N`), `d`-dimensional Geometric-CLAV can be
solved with `O(min (N * m ^ (2 * d - 2)) (m ^ (2 * d)))` words of `w` bits and
`O(log_w (n_{Q,k} + 2))` cell probes. -/
theorem thm_geometric :
    ∃ C_s C_p : ℕ, ∀ {d n m N w : ℕ} {k : ℝ},
      1 ≤ d → m ≤ N → 0 < k → max 2 (Nat.log 2 (N + m + n + 2) + 2) ≤ w →
      ∃ sch : StaticCellProbeScheme
          {inst : GeoCLAVInstance d n m //
            inst.tripleCount ≤ N ∧ ∀ j c, ∃ r : Fin m, inst.pts j c = (r.val : ℝ)}
          (Fin d → Fin m × Fin m) ℕ,
        sch.wordBits = w ∧
        sch.space ≤ C_s * (min (N * m ^ (2 * d - 2)) (m ^ (2 * d)) + 1) ∧
        (∀ q, IsReadOnly (sch.queryTree q)) ∧
        (∀ inst q, sch.answer inst q = inst.val.geoClavCount (rankHyperrect q) k) ∧
        (∀ inst q, sch.queryProbes inst q ≤
          C_p * (Nat.log w (inst.val.geoClavCount (rankHyperrect q) k + 2) + 1)) := by
  obtain ⟨C_s, C_p, hgen⟩ := thm_geometric_general
  refine ⟨2 * C_s, C_p, fun {d n m N w k} hd hmN hk hw => ?_⟩
  obtain ⟨sch, hwS, hsp, hro, hans, hpr⟩ := hgen hd hk hw
  refine ⟨sch, hwS, ?_, hro, hans, hpr⟩
  have hmin : min ((N + m) * m ^ (2 * d - 2)) (m ^ (2 * d)) ≤
      2 * min (N * m ^ (2 * d - 2)) (m ^ (2 * d)) := by
    rcases le_total (N * m ^ (2 * d - 2)) (m ^ (2 * d)) with h | h
    · rw [min_eq_left h]
      have h1 : min ((N + m) * m ^ (2 * d - 2)) (m ^ (2 * d)) ≤ (N + m) * m ^ (2 * d - 2) :=
        min_le_left _ _
      have h2 : (N + m) * m ^ (2 * d - 2) ≤ 2 * (N * m ^ (2 * d - 2)) := by
        have : N + m ≤ 2 * N := by omega
        calc (N + m) * m ^ (2 * d - 2) ≤ (2 * N) * m ^ (2 * d - 2) := Nat.mul_le_mul_right _ this
          _ = 2 * (N * m ^ (2 * d - 2)) := by ring
      exact h1.trans h2
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (by omega)
  calc sch.space ≤ C_s * (min ((N + m) * m ^ (2 * d - 2)) (m ^ (2 * d)) + 1) := hsp
    _ ≤ C_s * (2 * min (N * m ^ (2 * d - 2)) (m ^ (2 * d)) + 2) :=
        Nat.mul_le_mul_left C_s (by omega)
    _ = 2 * C_s * (min (N * m ^ (2 * d - 2)) (m ^ (2 * d)) + 1) := by ring

/-- **Theorem (`\label{thm:1d}`, `main.tex:916-920`)**:
1D Geometric-CLAV on active rank-space instances (`m ≤ N`) can be solved with
`O(min N (m ^ 2))` words of `w` bits and `O(log_w (n_{Q,k} + 2))` cell probes. -/
theorem thm_1d :
    ∃ C_s C_p : ℕ, ∀ {n m N w : ℕ} {k : ℝ},
      m ≤ N → 0 < k → max 2 (Nat.log 2 (N + m + n + 2) + 2) ≤ w →
      ∃ sch : StaticCellProbeScheme
          {inst : GeoCLAVInstance 1 n m //
            inst.tripleCount ≤ N ∧ ∀ j c, ∃ r : Fin m, inst.pts j c = (r.val : ℝ)}
          (Fin 1 → Fin m × Fin m) ℕ,
        sch.wordBits = w ∧
        sch.space ≤ C_s * (min N (m ^ 2) + 1) ∧
        (∀ q, IsReadOnly (sch.queryTree q)) ∧
        (∀ inst q, sch.answer inst q = inst.val.geoClavCount (rankHyperrect q) k) ∧
        (∀ inst q, sch.queryProbes inst q ≤
          C_p * (Nat.log w (inst.val.geoClavCount (rankHyperrect q) k + 2) + 1)) := by
  obtain ⟨C_s, C_p, hgeo⟩ := thm_geometric
  refine ⟨C_s, C_p, fun {n m N w k} hmN hk hw => ?_⟩
  obtain ⟨sch, hwS, hsp, hro, hans, hpr⟩ := hgeo (d := 1) le_rfl hmN hk hw
  have h1 : N * m ^ (2 * 1 - 2) = N := by simp
  have h2 : m ^ (2 * 1) = m ^ 2 := rfl
  rw [h1, h2] at hsp
  exact ⟨sch, hwS, hsp, hro, hans, hpr⟩

private theorem isReadOnly_castWordBits {S w₁ w₂ : ℕ} {α : Type} (h : w₁ = w₂)
    {t : ProbeTree S w₁ α} (ht : IsReadOnly t) : IsReadOnly (h ▸ t) := by
  cases h; exact ht

/-- **Factor-2 threshold approximation for variable `k ∈ [1, K]` (`main.tex:952`)**:
Storing `Nat.log 2 K + 1` copies of the `thm_geometric` data structure for power-of-two thresholds
`k' = 2 ^ i` (`i = 0, …, Nat.log 2 K`) yields a data structure of size
`O(log K * min (N * m ^ (2 * d - 2)) (m ^ (2 * d)))` words that, for every query hyperrectangle `q`
and threshold `k ∈ [1, K]`, returns an exact count `ans` satisfying
`n_{Q,k} ≤ ans ≤ n_{Q,k/2}` in `O(log_w (ans + 2))` cell probes. -/
theorem thm_geometric_approx_threshold :
    ∃ C_s C_p : ℕ, ∀ {d n m N w K : ℕ},
      1 ≤ d → m ≤ N → 1 ≤ K → max 2 (Nat.log 2 (N + m + n + 2) + 2) ≤ w →
      ∃ sch : StaticCellProbeScheme
          {inst : GeoCLAVInstance d n m //
            inst.tripleCount ≤ N ∧ ∀ j c, ∃ r : Fin m, inst.pts j c = (r.val : ℝ)}
          ((Fin d → Fin m × Fin m) × {k : ℝ // 1 ≤ k ∧ k ≤ (K : ℝ)}) ℕ,
        sch.wordBits = w ∧
        sch.space ≤ C_s * (Nat.log 2 K + 1) * (min (N * m ^ (2 * d - 2)) (m ^ (2 * d)) + 1) ∧
        (∀ qk, IsReadOnly (sch.queryTree qk)) ∧
        (∀ inst qk,
          inst.val.geoClavCount (rankHyperrect qk.1) qk.2.val ≤ sch.answer inst qk ∧
          sch.answer inst qk ≤ inst.val.geoClavCount (rankHyperrect qk.1) (qk.2.val / 2)) ∧
        (∀ inst qk, sch.queryProbes inst qk ≤
          C_p * (Nat.log w (sch.answer inst qk + 2) + 1)) := by
  classical
  obtain ⟨C_s, C_p, hgeo⟩ := thm_geometric
  refine ⟨C_s, C_p, fun {d n m N w K} hd hmN hK hw => ?_⟩
  let L := Nat.log 2 K + 1
  let S_cap := C_s * (min (N * m ^ (2 * d - 2)) (m ^ (2 * d)) + 1)
  have hcopy : ∀ i : Fin L,
      ∃ sch : StaticCellProbeScheme
          {inst : GeoCLAVInstance d n m //
            inst.tripleCount ≤ N ∧ ∀ j c, ∃ r : Fin m, inst.pts j c = (r.val : ℝ)}
          (Fin d → Fin m × Fin m) ℕ,
        sch.wordBits = w ∧
        sch.space ≤ S_cap ∧
        (∀ q, IsReadOnly (sch.queryTree q)) ∧
        (∀ inst q, sch.answer inst q =
          inst.val.geoClavCount (rankHyperrect q) ((2 ^ i.val : ℕ) : ℝ)) ∧
        (∀ inst q, sch.queryProbes inst q ≤
          C_p * (Nat.log w
            (inst.val.geoClavCount (rankHyperrect q) ((2 ^ i.val : ℕ) : ℝ) + 2) + 1)) :=
    fun i => hgeo hd hmN (by positivity : (0 : ℝ) < ((2 ^ i.val : ℕ) : ℝ)) hw
  choose sch_i hw_i hsp_i hro_i hans_i hpr_i using hcopy
  let S_tot := L * S_cap
  have hOff : ∀ i : Fin L, i.val * S_cap + (sch_i i).space ≤ S_tot := fun i => by
    dsimp only [S_tot]
    have h1 : (i.val + 1) * S_cap ≤ L * S_cap := Nat.mul_le_mul_right S_cap i.isLt
    rw [Nat.add_mul, one_mul] at h1
    have := hsp_i i
    omega
  let idxOf : {k : ℝ // 1 ≤ k ∧ k ≤ (K : ℝ)} → Fin L := fun k =>
    ⟨Nat.log 2 (Nat.floor k.val), by
      have hfl : Nat.floor k.val ≤ K := Nat.floor_le_of_le k.property.2
      have hlog : Nat.log 2 (Nat.floor k.val) ≤ Nat.log 2 K := Nat.log_mono_right hfl
      dsimp only [L]; omega⟩
  have hidx_bounds : ∀ k : {k : ℝ // 1 ≤ k ∧ k ≤ (K : ℝ)},
      k.val / 2 < ((2 ^ (idxOf k).val : ℕ) : ℝ) ∧
      ((2 ^ (idxOf k).val : ℕ) : ℝ) ≤ k.val := by
    intro k
    have hk1 : ((1 : ℕ) : ℝ) ≤ k.val := by simpa using k.property.1
    have hfl_pos : 1 ≤ Nat.floor k.val := Nat.le_floor hk1
    have hpow_le : 2 ^ Nat.log 2 (Nat.floor k.val) ≤ Nat.floor k.val :=
      Nat.pow_log_le_self 2 (by omega)
    have hlt_pow : Nat.floor k.val < 2 ^ (Nat.log 2 (Nat.floor k.val) + 1) :=
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.floor k.val)
    have hle_k : ((2 ^ (idxOf k).val : ℕ) : ℝ) ≤ k.val := by
      dsimp only [idxOf]
      exact (Nat.cast_le.mpr hpow_le).trans (Nat.floor_le (by linarith))
    have hlt_2pow : k.val < 2 * ((2 ^ (idxOf k).val : ℕ) : ℝ) := by
      dsimp only [idxOf]
      have h1 : k.val < (Nat.floor k.val : ℝ) + 1 := Nat.lt_floor_add_one k.val
      have h2 : Nat.floor k.val + 1 ≤ 2 * 2 ^ Nat.log 2 (Nat.floor k.val) := by
        rw [pow_succ'] at hlt_pow; omega
      have h3 :
          (Nat.floor k.val : ℝ) + 1 ≤ 2 * ((2 ^ Nat.log 2 (Nat.floor k.val) : ℕ) : ℝ) := by
        exact_mod_cast h2
      linarith
    exact ⟨by linarith, hle_k⟩
  let preprocess :
      {inst : GeoCLAVInstance d n m //
        inst.tripleCount ≤ N ∧ ∀ j c, ∃ r : Fin m, inst.pts j c = (r.val : ℝ)} →
      Mem S_tot w := fun inst cell =>
    if hS0 : S_cap = 0 then
      Fin.elim0 ⟨cell.val,
        Nat.lt_of_lt_of_eq cell.isLt (by dsimp only [S_tot]; rw [hS0, mul_zero])⟩
    else
      have hSpos : 0 < S_cap := Nat.pos_of_ne_zero hS0
      let i : Fin L := ⟨cell.val / S_cap,
        Nat.div_lt_of_lt_mul (by have hc := cell.isLt; dsimp only [S_tot] at hc; rwa [mul_comm])⟩
      let off : ℕ := cell.val % S_cap
      if hoff : off < (sch_i i).space then
        ⟨((sch_i i).preprocess inst ⟨off, hoff⟩).val,
          (hw_i i) ▸ ((sch_i i).preprocess inst ⟨off, hoff⟩).isLt⟩
      else
        ⟨0, Nat.two_pow_pos w⟩
  let qTree : ((Fin d → Fin m × Fin m) × {k : ℝ // 1 ≤ k ∧ k ≤ (K : ℝ)}) →
      ProbeTree S_tot w ℕ := fun qk =>
    let i := idxOf qk.2
    let t : ProbeTree (sch_i i).space w ℕ := (hw_i i) ▸ (sch_i i).queryTree qk.1
    shiftTree (i.val * S_cap) (hOff i) t
  let sch : StaticCellProbeScheme
      {inst : GeoCLAVInstance d n m //
        inst.tripleCount ≤ N ∧ ∀ j c, ∃ r : Fin m, inst.pts j c = (r.val : ℝ)}
      ((Fin d → Fin m × Fin m) × {k : ℝ // 1 ≤ k ∧ k ≤ (K : ℝ)}) ℕ :=
    ⟨S_tot, w, preprocess, qTree⟩
  have hcopy_eval : ∀ (inst : {inst : GeoCLAVInstance d n m //
        inst.tripleCount ≤ N ∧ ∀ j c, ∃ r : Fin m, inst.pts j c = (r.val : ℝ)})
      (qk : (Fin d → Fin m × Fin m) × {k : ℝ // 1 ≤ k ∧ k ≤ (K : ℝ)}),
      let i := idxOf qk.2
      sch.answer inst qk = inst.val.geoClavCount (rankHyperrect qk.1) ((2 ^ i.val : ℕ) : ℝ) ∧
      sch.queryProbes inst qk ≤
        C_p * (Nat.log w
          (inst.val.geoClavCount (rankHyperrect qk.1) ((2 ^ i.val : ℕ) : ℝ) + 2) + 1) := by
    intro inst qk
    let i := idxOf qk.2
    have hroCast : IsReadOnly ((hw_i i) ▸ (sch_i i).queryTree qk.1 :
        ProbeTree (sch_i i).space w ℕ) :=
      isReadOnly_castWordBits (hw_i i) (hro_i i qk.1)
    let m1 : Mem (sch_i i).space w := fun p =>
      ⟨((sch_i i).preprocess inst p).val, (hw_i i) ▸ ((sch_i i).preprocess inst p).isLt⟩
    have hagree : ∀ p : Fin (sch_i i).space,
        preprocess inst ⟨i.val * S_cap + p.val, by have := hOff i; have := p.isLt; omega⟩ =
          m1 p := by
      intro p
      have hp_lt : p.val < S_cap := p.isLt.trans_le (hsp_i i)
      have hSpos : 0 < S_cap := (Nat.zero_le p.val).trans_lt hp_lt
      dsimp only [preprocess, m1]
      simp only [Nat.ne_of_gt hSpos, ↓reduceDIte]
      have hdiv : (i.val * S_cap + p.val) / S_cap = i.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hSpos,
          Nat.div_eq_of_lt hp_lt, Nat.zero_add]
      have hmod : (i.val * S_cap + p.val) % S_cap = p.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hp_lt]
      have hiEq : (⟨(i.val * S_cap + p.val) / S_cap,
          by rw [hdiv]; exact i.isLt⟩ : Fin L) = i := Fin.ext hdiv
      have hmod_lt : (i.val * S_cap + p.val) % S_cap < (sch_i i).space := by
        rw [hmod]; exact p.isLt
      have hbody : ∀ (i' : Fin L), i' = i →
          (if hoff : (i.val * S_cap + p.val) % S_cap < (sch_i i').space then
            (⟨((sch_i i').preprocess inst ⟨(i.val * S_cap + p.val) % S_cap, hoff⟩).val,
              (hw_i i') ▸ ((sch_i i').preprocess inst _).isLt⟩ : Fin (2 ^ w))
          else ⟨0, Nat.two_pow_pos w⟩) = m1 p := by
        rintro _ rfl
        simp only [hmod_lt, ↓reduceDIte]
        exact Fin.ext (by
          dsimp only [m1]
          have hpEq : (⟨(i.val * S_cap + p.val) % S_cap, hmod_lt⟩ : Fin (sch_i i).space) = p :=
            Fin.ext hmod
          rw [hpEq])
      exact hbody _ hiEq
    have hsh := shiftTree_eval_and_probes (i.val * S_cap) (hOff i) hroCast m1
      (preprocess inst) hagree
    have hEqCast :
        ((hw_i i) ▸ (sch_i i).queryTree qk.1 : ProbeTree (sch_i i).space w ℕ).eval m1 =
          (sch_i i).answer inst qk.1 ∧
        ((hw_i i) ▸ (sch_i i).queryTree qk.1 : ProbeTree (sch_i i).space w ℕ).probes m1 =
          (sch_i i).queryProbes inst qk.1 := by
      have hm1_eq : ∀ (w' : ℕ) (hw' : (sch_i i).wordBits = w'),
          let m' : Mem (sch_i i).space w' := fun p =>
            ⟨((sch_i i).preprocess inst p).val, hw' ▸ ((sch_i i).preprocess inst p).isLt⟩
          (hw' ▸ (sch_i i).queryTree qk.1 : ProbeTree (sch_i i).space w' ℕ).eval m' =
            (sch_i i).answer inst qk.1 ∧
          (hw' ▸ (sch_i i).queryTree qk.1 : ProbeTree (sch_i i).space w' ℕ).probes m' =
            (sch_i i).queryProbes inst qk.1 := by
        intro w' hw'; cases hw'
        exact ⟨((sch_i i).answer_eq inst qk.1).symm, ((sch_i i).queryProbes_eq inst qk.1).symm⟩
      exact hm1_eq w (hw_i i)
    rw [sch.answer_eq, sch.queryProbes_eq]
    dsimp only [sch, qTree]
    exact ⟨hsh.1.trans (hEqCast.1.trans (hans_i i inst qk.1)),
      (hsh.2.trans hEqCast.2).trans_le (hpr_i i inst qk.1)⟩
  refine ⟨sch, rfl, ?_, fun qk => ?_, fun inst qk => ?_, fun inst qk => ?_⟩
  · dsimp only [sch, S_tot, L, S_cap]
    ring_nf; exact le_rfl
  · dsimp only [sch, qTree]
    exact isReadOnly_shiftTree _ _ (isReadOnly_castWordBits (hw_i (idxOf qk.2)) (hro_i _ qk.1))
  · have hev := (hcopy_eval inst qk).1
    have hb := hidx_bounds qk.2
    rw [hev, inst.val.geoClavCount_eq, inst.val.geoClavCount_eq, inst.val.geoClavCount_eq]
    exact ⟨inst.val.clavCount_anti_threshold _ hb.2,
      inst.val.clavCount_anti_threshold _ hb.1.le⟩
  · have hcp := hcopy_eval inst qk
    rw [hcp.1]
    exact hcp.2

end Papers.arxiv_2601_09489
