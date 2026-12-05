module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, "Min-Sum Set Cover on
   Parallel Machines", arXiv:2604.11388, https://arxiv.org/abs/2604.11388. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11388.Defs
public import CslibFrontier.Algorithms.Lean.Scheduling.Precedence
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6: Precedence Constraints (`PCDST` and Precedence-Constrained `PMSSC`)

Formalizes Section 6 (`main.tex:389-420`) of Michał Szyfelbein, *Min-Sum Set Cover on Parallel
Machines* (`arXiv:2604.11388`), building directly on
`Cslib.Algorithms.Lean.Scheduling.Precedence` (`IsFeasible`, `IsGreedy`, `makespan`,
`exists_isGreedy`, `IsGreedy.exists_chain`, `IsFeasible.sum_le_mul_makespan`,
`IsFeasible.sum_chain_le_makespan`).

## Main definitions

* `PrecAssignment`: a precedence-closed parallel unit-cost schedule of a subset `subset ⊆ avail` on
  `m` machines backed by `Cslib.Algorithms.Lean.Scheduling.Precedence.IsFeasible`.
* `PrecAssignment.makespan`, `PrecAssignment.density`: makespan and density `Δ(F, R)`.
* `precCoveringTime`, `precScheduleCost`: covering time of an element and min-sum objective for
  unit-cost precedence-constrained `PMSSC`.

## Main results

* `counterexample_greedy_dag_not_optimal`: compiling counterexample (`m = 2`, 6-job predecessor
  closure `P(5)`) to the claim on `main.tex:399` that greedy DAG scheduling yields minimum makespan.
* `counterexample_layer_bound`: compiling counterexample (`m = 2, k = 3, h* = 1`) to the layer
  makespan bound `h* * k / m` on `main.tex:407`.
* `theorem_pcdst_approx`: **Theorem 6.1** (`main.tex:395-397`), exact `1 / k ^ (2 / 3)` density
  approximation for `PCDST` for every `m ≥ 1` and `k = |avail| ≥ 1`, proved via `m' = min m k` and
  a 4-case analysis (`m' = 1`, `h* = 1`, `h* = 2`, `h* ≥ 3`) using Graham's `IsGreedy.exists_chain`
  and exact layer-by-layer scheduling.
* `corollary_prec_pmssc_approx`: **Corollary 6.2** (`main.tex:418-420`),
  `4 * k ^ (2 / 3)`-approximation for unit-cost `PMSSC` with precedence constraints.
-/

public section

namespace Papers.arxiv_2604_11388

open Finset Cslib.Algorithms.Lean.Scheduling.Precedence

/-! ## Core Precedence-Constrained Scheduling Structures -/

/-- A precedence-closed parallel schedule of a subset `subset ⊆ avail` of unit-cost sets on `m`
machines under precedence DAG `prec`, backed by
`Cslib.Algorithms.Lean.Scheduling.Precedence.IsFeasible`. -/
structure PrecAssignment (S : Type*) (m : ℕ) (prec : S → S → Prop) (avail : Finset S) where
  /-- The subset of available sets scheduled. -/
  subset : Finset S
  /-- All scheduled sets come from `avail`. -/
  subset_avail : subset ⊆ avail
  /-- Downward-closedness in `avail`: every available predecessor of a scheduled set is also
  scheduled. -/
  prec_closed : ∀ s ∈ subset, ∀ t ∈ avail, prec t s → t ∈ subset
  /-- Integer start time of each scheduled unit-cost set. -/
  start : { s // s ∈ subset } → ℕ
  /-- Precedence and `m`-machine capacity feasibility (`CslibFrontier`). -/
  feasible : IsFeasible m (fun a b : { s // s ∈ subset } ↦ prec a.1 b.1) (fun _ ↦ 1) start

/-- Makespan `|F| = max_{s ∈ F.subset} (start s + 1)` of a precedence-closed assignment. -/
def PrecAssignment.makespan {S : Type*} {m : ℕ} {prec : S → S → Prop} {avail : Finset S}
    (F : PrecAssignment S m prec avail) : ℕ :=
  Cslib.Algorithms.Lean.Scheduling.Precedence.makespan (fun _ ↦ 1) F.start

/-- Density `Δ(F, R) = |cov(F.subset, R)| / |F|` of a precedence-closed assignment on `R`. -/
noncomputable def PrecAssignment.density {U S : Type*} [DecidableEq U] {m : ℕ}
    {prec : S → S → Prop} {avail : Finset S}
    (sets : S → Finset U) (F : PrecAssignment S m prec avail) (R : Finset U) : ℝ :=
  ((familyCoverage sets F.subset R).card : ℝ) / (F.makespan : ℝ)

theorem PrecAssignment.makespan_pos {S : Type*} {m : ℕ} {prec : S → S → Prop} {avail : Finset S}
    {F : PrecAssignment S m prec avail} (hne : F.subset.Nonempty) :
    0 < F.makespan := by
  obtain ⟨s, hs⟩ := hne
  have hle := le_makespan (fun _ : { x // x ∈ F.subset } ↦ 1) F.start ⟨s, hs⟩
  change F.start ⟨s, hs⟩ + 1 ≤ F.makespan at hle
  omega

theorem PrecAssignment.density_nonneg {U S : Type*} [DecidableEq U] {m : ℕ}
    {prec : S → S → Prop} {avail : Finset S}
    (sets : S → Finset U) (F : PrecAssignment S m prec avail) (R : Finset U) :
    0 ≤ F.density sets R :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Covering time of element `u` under a unit-cost precedence schedule `F`: minimum finish time
`F.start s + 1` among sets `s ∈ F.subset` containing `u` (or `0` if uncovered). -/
noncomputable def precCoveringTime {U S : Type*} [DecidableEq U] {m : ℕ}
    {prec : S → S → Prop} {avail : Finset S}
    (sets : S → Finset U) (F : PrecAssignment S m prec avail) (u : U) : ℕ := by
  classical
  let hits := (Finset.univ : Finset { s // s ∈ F.subset }).filter fun s ↦ u ∈ sets s.1
  exact if h : hits.Nonempty then (hits.image fun s ↦ F.start s + 1).min' (h.image _) else 0

/-- Min-sum covering cost `∑_{u ∈ elems} ct(F, u)` of a unit-cost precedence schedule `F`. -/
noncomputable def precScheduleCost {U S : Type*} [DecidableEq U] {m : ℕ}
    {prec : S → S → Prop} {avail : Finset S}
    (sets : S → Finset U) (elems : Finset U) (F : PrecAssignment S m prec avail) : ℝ :=
  ∑ u ∈ elems, (precCoveringTime sets F u : ℝ)

theorem PrecAssignment.makespan_eq {S : Type*} {m : ℕ} {prec : S → S → Prop} {avail : Finset S}
    (F : PrecAssignment S m prec avail) :
    F.makespan = Cslib.Algorithms.Lean.Scheduling.Precedence.makespan (fun _ ↦ 1) F.start := by
  rfl

theorem PrecAssignment.density_eq_div {U S : Type*} [DecidableEq U] {m : ℕ}
    {prec : S → S → Prop} {avail : Finset S}
    (sets : S → Finset U) (F : PrecAssignment S m prec avail) (R : Finset U) :
    F.density sets R = ((familyCoverage sets F.subset R).card : ℝ) / (F.makespan : ℝ) := by
  rfl

theorem precScheduleCost_eq_sum {U S : Type*} [DecidableEq U] {m : ℕ}
    {prec : S → S → Prop} {avail : Finset S}
    (sets : S → Finset U) (elems : Finset U) (F : PrecAssignment S m prec avail) :
    precScheduleCost sets elems F = ∑ u ∈ elems, (precCoveringTime sets F u : ℝ) := by
  rfl

theorem precCoveringTime_le_of_mem {U S : Type*} [DecidableEq U] {m : ℕ}
    {prec : S → S → Prop} {avail : Finset S} {sets : S → Finset U}
    {F : PrecAssignment S m prec avail} {u : U} (s : { x // x ∈ F.subset }) (hu : u ∈ sets s.1) :
    precCoveringTime sets F u ≤ F.start s + 1 := by
  classical
  unfold precCoveringTime
  let hits := (Finset.univ : Finset { x // x ∈ F.subset }).filter fun x ↦ u ∈ sets x.1
  have hs_hit : s ∈ hits := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
  have hne : hits.Nonempty := ⟨s, hs_hit⟩
  rw [dite_eq_left hne]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hs_hit)

theorem exists_mem_of_precCoveringTime {U S : Type*} [DecidableEq U] {m : ℕ}
    {prec : S → S → Prop} {avail : Finset S} {sets : S → Finset U}
    {F : PrecAssignment S m prec avail} {elems : Finset U} {u : U}
    (hu : u ∈ familyCoverage sets F.subset elems) :
    ∃ s : { x // x ∈ F.subset }, u ∈ sets s.1 ∧ F.start s + 1 = precCoveringTime sets F u := by
  classical
  obtain ⟨⟨s₀, hs₀, hu₀⟩, -⟩ := mem_familyCoverage.mp hu
  let hits := (Finset.univ : Finset { x // x ∈ F.subset }).filter fun x ↦ u ∈ sets x.1
  have hne : hits.Nonempty := ⟨⟨s₀, hs₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀⟩⟩
  have hct_eq : precCoveringTime sets F u =
      (hits.image fun x ↦ F.start x + 1).min' (hne.image _) := by
    unfold precCoveringTime; rw [dite_eq_left hne]
  have hmin_mem := Finset.min'_mem (hits.image fun x ↦ F.start x + 1) (hne.image _)
  obtain ⟨x, hx_hit, hx_fin⟩ := Finset.mem_image.mp hmin_mem
  exact ⟨x, (Finset.mem_filter.mp hx_hit).2, hx_fin.trans hct_eq.symm⟩

/-! ## Section 6 Proof-Gap Counterexamples (`main.tex:399, 407`) -/

section Section6Counterexamples

/-- **Counterexample 6A (`main.tex:399`)**:
On `m = 2` machines with the 6-job unit-cost DAG `0 → 1 → 2 → 5`, `3 → 5`, `4 → 5` (the exact
predecessor closure `P(5)` of a single set `5`), there exists a greedy list schedule `sBad`
(`IsGreedy`) of makespan `5`, whereas an optimal feasible schedule `sOpt` (`IsFeasible`) achieves
makespan `4`. Thus greedy scheduling of `P(S_i)` need not attain minimum makespan. -/
theorem counterexample_greedy_dag_not_optimal :
    ∃ (prec : Fin 6 → Fin 6 → Prop) (sOpt sBad : Fin 6 → ℕ),
      WellFounded prec ∧
      (∀ j : Fin 6, Relation.ReflTransGen prec j 5) ∧
      IsFeasible 2 prec (fun _ ↦ 1) sOpt ∧
      IsGreedy 2 prec (fun _ ↦ 1) sBad ∧
      makespan (fun _ ↦ 1) sOpt = 4 ∧
      makespan (fun _ ↦ 1) sBad = 5 := by
  let prec : Fin 6 → Fin 6 → Prop := fun a b ↦
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 5) ∨ (a = 3 ∧ b = 5) ∨ (a = 4 ∧ b = 5)
  let sOpt : Fin 6 → ℕ := ![0, 1, 2, 0, 1, 3]
  let sBad : Fin 6 → ℕ := ![1, 2, 3, 0, 0, 4]
  have hwf : WellFounded prec := by
    refine Subrelation.wf (r := InvImage (· < ·) Fin.val) ?_ (InvImage.wf Fin.val wellFounded_lt)
    intro a b hab
    change a.val < b.val
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hcl : ∀ j : Fin 6, Relation.ReflTransGen prec j 5 := by
    intro j
    fin_cases j
    · exact Relation.ReflTransGen.head (Or.inl ⟨rfl, rfl⟩)
        (Relation.ReflTransGen.head (Or.inr (Or.inl ⟨rfl, rfl⟩))
          (Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
    · exact Relation.ReflTransGen.head (Or.inr (Or.inl ⟨rfl, rfl⟩))
        (Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    · exact Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    · exact Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    · exact Relation.ReflTransGen.refl
  have hrun_le : ∀ (s : Fin 6 → ℕ) (B : ℕ), (∀ j, s j < B) →
      (∀ t < B, #(running (fun _ ↦ 1) s t) ≤ 2) → ∀ t, #(running (fun _ ↦ 1) s t) ≤ 2 := by
    intro s B hlt hsmall t
    by_cases ht : t < B
    · exact hsmall t ht
    · have hemp : running (fun _ ↦ 1) s t = ∅ := by
        ext j; rw [mem_running]; simp only [Finset.notMem_empty, iff_false]
        have := hlt j; omega
      simp [hemp]
  have hrun_eq : ∀ (s : Fin 6 → ℕ) (t : ℕ),
      running (fun _ ↦ 1) s t = Finset.univ.filter fun j : Fin 6 ↦ s j ≤ t ∧ t < s j + 1 := by
    intro s t; ext j; simp [mem_running]
  have hOpt_feas : IsFeasible 2 prec (fun _ ↦ 1) sOpt := by
    refine ⟨?_, hrun_le sOpt 4 (by intro j; fin_cases j <;> decide) ?_⟩
    · intro a b hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · intro t ht
      rw [hrun_eq]
      have hfin : ∀ k : Fin 4,
          #(Finset.univ.filter fun j : Fin 6 ↦ sOpt j ≤ k.val ∧ k.val < sOpt j + 1) ≤ 2 := by
        intro k; fin_cases k <;> decide
      exact hfin ⟨t, ht⟩
  have hBad_feas : IsFeasible 2 prec (fun _ ↦ 1) sBad := by
    refine ⟨?_, hrun_le sBad 5 (by intro j; fin_cases j <;> decide) ?_⟩
    · intro a b hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · intro t ht
      rw [hrun_eq]
      have hfin : ∀ k : Fin 5,
          #(Finset.univ.filter fun j : Fin 6 ↦ sBad j ≤ k.val ∧ k.val < sBad j + 1) ≤ 2 := by
        intro k; fin_cases k <;> decide
      exact hfin ⟨t, ht⟩
  have hBad_greedy : IsGreedy 2 prec (fun _ ↦ 1) sBad := by
    refine ⟨hBad_feas, fun t j hcard hlt ↦ ?_⟩
    have ht_ne0 : t ≠ 0 := by
      intro h0; subst h0
      have h2 : #(running (fun _ ↦ 1) sBad 0) = 2 := by
        rw [hrun_eq]; decide
      omega
    fin_cases j
    · change t < 1 at hlt; omega
    · change t < 2 at hlt; exact ⟨0, Or.inl ⟨rfl, rfl⟩, by change t < 1 + 1; omega⟩
    · change t < 3 at hlt; exact ⟨1, Or.inr (Or.inl ⟨rfl, rfl⟩), by change t < 2 + 1; omega⟩
    · change t < 0 at hlt; omega
    · change t < 0 at hlt; omega
    · change t < 4 at hlt
      exact ⟨2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), by change t < 3 + 1; omega⟩
  have hOpt_ms : makespan (fun _ ↦ 1) sOpt = 4 := by
    apply le_antisymm
    · rw [makespan_le_iff]; intro j; fin_cases j <;> decide
    · exact le_makespan (fun _ ↦ 1) sOpt 5
  have hBad_ms : makespan (fun _ ↦ 1) sBad = 5 := by
    apply le_antisymm
    · rw [makespan_le_iff]; intro j; fin_cases j <;> decide
    · exact le_makespan (fun _ ↦ 1) sBad 5
  exact ⟨prec, sOpt, sBad, hwf, hcl, hOpt_feas, hBad_greedy, hOpt_ms, hBad_ms⟩

/-- **Counterexample 6B (`main.tex:407`)**:
With `m = 2` machines and `k = 3` independent unit-cost sets (all at depth `h* = 1`), every
feasible schedule on `2` machines has makespan at least `2`, strictly exceeding `h* * k / m = 3/2`.
(Because integer slot counts per layer are `⌈n_ℓ / m⌉`, not `n_ℓ / m`.) -/
theorem counterexample_layer_bound :
    ∀ s : Fin 3 → ℕ, IsFeasible 2 (fun _ _ ↦ False) (fun _ ↦ 1) s →
      ((1 : ℝ) * 3 / 2) < (makespan (fun _ ↦ 1) s : ℝ) := by
  intro s hs
  have hsum := hs.sum_le_mul_makespan
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
  have hge2 : 2 ≤ makespan (fun _ ↦ 1) s := by omega
  have hge2_r : (2 : ℝ) ≤ (makespan (fun _ ↦ 1) s : ℝ) := by exact_mod_cast hge2
  linarith

end Section6Counterexamples

/-! ## DAG Depth, Predecessor Closures, and Candidate Schedules -/

section DAGHelpers

variable {S : Type*}

/-- Longest-chain depth `depth(s) ≥ 1` of a set `s` in the induced DAG on `avail`. -/
private noncomputable def dagDepth (avail : Finset S) (prec : S → S → Prop)
    (hwf : WellFounded prec) : S → ℕ := by
  classical
  exact hwf.fix fun s rec ↦
    1 + ((avail.filter fun t ↦ prec t s).attach.sup fun t ↦
      rec t.1 (Finset.mem_filter.mp t.2).2)

private theorem dagDepth_eq (avail : Finset S) (prec : S → S → Prop) (hwf : WellFounded prec)
    (s : S) :
    dagDepth avail prec hwf s =
      1 + (@Finset.filter _ (fun t ↦ prec t s) (Classical.decPred _) avail).sup
        (dagDepth avail prec hwf) := by
  classical
  conv_lhs => rw [dagDepth, WellFounded.fix_eq]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun t _ ↦ ?_
    exact Finset.le_sup (f := dagDepth avail prec hwf) t.2
  · refine Finset.sup_le fun t ht ↦ ?_
    exact Finset.le_sup (f := fun x : { x // x ∈ avail.filter fun t ↦ prec t s } ↦
      dagDepth avail prec hwf x.1) (Finset.mem_attach _ ⟨t, ht⟩)

private theorem one_le_dagDepth (avail : Finset S) (prec : S → S → Prop) (hwf : WellFounded prec)
    (s : S) : 1 ≤ dagDepth avail prec hwf s := by
  rw [dagDepth_eq]; omega

private theorem dagDepth_lt_of_prec {avail : Finset S} {prec : S → S → Prop}
    {hwf : WellFounded prec} {t s : S} (ht : t ∈ avail) (hprec : prec t s) :
    dagDepth avail prec hwf t + 1 ≤ dagDepth avail prec hwf s := by
  classical
  rw [dagDepth_eq avail prec hwf s]
  have hmem : t ∈ avail.filter fun x ↦ prec x s := Finset.mem_filter.mpr ⟨ht, hprec⟩
  have hle : dagDepth avail prec hwf t ≤
      (avail.filter fun x ↦ prec x s).sup (dagDepth avail prec hwf) :=
    Finset.le_sup hmem
  omega

/-- Helper: appending `s` to a nonempty `prec`-chain ending at `t` with `prec t s` yields a
`prec`-chain. -/
private theorem isChain_append_singleton {prec : S → S → Prop} :
    ∀ {c : List S} {t s : S}, c.IsChain prec → c.getLast? = some t → prec t s →
      (c ++ [s]).IsChain prec
  | [], _, _, _, hlast, _ => by simp at hlast
  | [a], t, s, _, hlast, hts => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hlast
    simp [hts]
  | a :: b :: rest, t, s, hch, hlast, hts => by
    rw [List.cons_append]
    have hcons : prec a b ∧ (b :: rest).IsChain prec := by
      simpa [List.isChain_cons_cons] using hch
    have hlast' : (b :: rest).getLast? = some t := by simpa using hlast
    have htail := isChain_append_singleton hcons.2 hlast' hts
    rw [List.cons_append] at htail
    exact List.isChain_cons_cons.mpr ⟨hcons.1, htail⟩

/-- Every `s ∈ avail` is the endpoint of a `prec`-chain inside `avail` of length `dagDepth s`. -/
private theorem exists_chain_of_dagDepth (avail : Finset S) (prec : S → S → Prop)
    (hwf : WellFounded prec) {s : S} (hs : s ∈ avail) :
    ∃ c : List S, c.IsChain prec ∧ c.length = dagDepth avail prec hwf s ∧
      (∀ x ∈ c, x ∈ avail) ∧ c.getLast? = some s := by
  classical
  induction s using hwf.induction with
  | h s ih =>
    let preds := avail.filter fun t ↦ prec t s
    by_cases hne : preds.Nonempty
    · obtain ⟨t, ht_mem, ht_max⟩ := Finset.exists_max_image preds (dagDepth avail prec hwf) hne
      have ht_av : t ∈ avail := (Finset.mem_filter.mp ht_mem).1
      have hts : prec t s := (Finset.mem_filter.mp ht_mem).2
      have hsup_eq : preds.sup (dagDepth avail prec hwf) = dagDepth avail prec hwf t := by
        apply le_antisymm
        · exact Finset.sup_le fun x hx ↦ ht_max x hx
        · exact Finset.le_sup ht_mem
      obtain ⟨ct, hct_ch, hct_len, hct_av, hct_last⟩ := ih t hts ht_av
      refine ⟨ct ++ [s], isChain_append_singleton hct_ch hct_last hts, ?_, ?_, by simp⟩
      · rw [List.length_append, List.length_singleton, hct_len, dagDepth_eq avail prec hwf s]
        change dagDepth avail prec hwf t + 1 = 1 + preds.sup (dagDepth avail prec hwf)
        rw [hsup_eq]; omega
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact hct_av x h1
        · rw [List.mem_singleton.mp h2]; exact hs
    · have hemp : preds = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      refine ⟨[s], by simp, ?_, fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact hs, by simp⟩
      rw [dagDepth_eq]
      change 1 = 1 + preds.sup (dagDepth avail prec hwf)
      simp [hemp]

/-- Every vertex of a `prec`-chain in `avail` ending inside a `prec_closed` subset `A` lies in
`A`. -/
private theorem chain_subset_of_prec_closed {avail A : Finset S} {prec : S → S → Prop}
    (hcl : ∀ s ∈ A, ∀ t ∈ avail, prec t s → t ∈ A) :
    ∀ {c : List S} {s : S}, c.IsChain prec → (∀ x ∈ c, x ∈ avail) →
      c.getLast? = some s → s ∈ A → ∀ x ∈ c, x ∈ A
  | [], _, _, _, hlast, _, _, hx => by simp at hx
  | [a], s, _, _, hlast, hsA, x, hx => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    rw [List.mem_singleton.mp hx, hlast]; exact hsA
  | a :: b :: rest, s, hch, hav, hlast, hsA, x, hx => by
    have hcons : prec a b ∧ (b :: rest).IsChain prec := by
      simpa [List.isChain_cons_cons] using hch
    have htailA : ∀ y ∈ b :: rest, y ∈ A :=
      chain_subset_of_prec_closed hcl hcons.2 (fun y hy ↦ hav y (List.mem_cons_of_mem a hy))
        (by simpa using hlast) hsA
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact hcl b (htailA b List.mem_cons_self) x (hav x List.mem_cons_self) hcons.1
    · exact htailA x hrest

/-- Along any `prec`-chain in `avail`, `dagDepth` strictly increases, so any chain has length at
most `avail.card`. -/
private theorem chain_length_le_card {avail : Finset S} {prec : S → S → Prop}
    {hwf : WellFounded prec} {c : List S} (hch : c.IsChain prec) (hav : ∀ x ∈ c, x ∈ avail) :
    c.length ≤ avail.card := by
  classical
  have hlt : ∀ {l : List S} {a b : S}, (a :: l).IsChain prec → (∀ x ∈ a :: l, x ∈ avail) →
      b ∈ l → dagDepth avail prec hwf a < dagDepth avail prec hwf b := by
    intro l
    induction l with
    | nil => intro _ _ _ _ hb; simp at hb
    | cons y rest ih =>
      intro a b hch' hav' hb
      have hcons : prec a y ∧ (y :: rest).IsChain prec := by
        simpa [List.isChain_cons_cons] using hch'
      have hay : dagDepth avail prec hwf a < dagDepth avail prec hwf y := by
        have := dagDepth_lt_of_prec (hwf := hwf) (hav' a List.mem_cons_self) hcons.1
        omega
      rcases List.mem_cons.mp hb with rfl | hbr
      · exact hay
      · exact lt_trans hay (ih hcons.2 (fun z hz ↦ hav' z (List.mem_cons_of_mem a hz)) hbr)
  have hnodup : c.Nodup := by
    induction c with
    | nil => exact List.nodup_nil
    | cons a l ih =>
      rw [List.nodup_cons]
      refine ⟨fun ha ↦ ?_,
        ih (List.IsChain.tail hch) (fun x hx ↦ hav x (List.mem_cons_of_mem a hx))⟩
      exact lt_irrefl _ (hlt hch hav ha)
  calc c.length = c.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ avail.card := Finset.card_le_card fun x hx ↦ hav x (List.mem_toFinset.mp hx)

/-- Every `s ∈ F.subset` satisfies `dagDepth s ≤ F.makespan` and `dagDepth s ≤ avail.card`. -/
private theorem dagDepth_le_makespan {m : ℕ} {prec : S → S → Prop} {hwf : WellFounded prec}
    {avail : Finset S} (F : PrecAssignment S m prec avail) {s : S} (hs : s ∈ F.subset) :
    dagDepth avail prec hwf s ≤ F.makespan ∧ dagDepth avail prec hwf s ≤ avail.card := by
  obtain ⟨c, hch, hlen, hav, hlast⟩ := exists_chain_of_dagDepth avail prec hwf (F.subset_avail hs)
  have hsub : ∀ x ∈ c, x ∈ F.subset :=
    chain_subset_of_prec_closed F.prec_closed hch hav hlast hs
  have hcard : dagDepth avail prec hwf s ≤ avail.card :=
    hlen ▸ chain_length_le_card (hwf := hwf) hch hav
  let c' : List { x // x ∈ F.subset } := c.pmap (fun x hx ↦ ⟨x, hx⟩) hsub
  have hc'_ch : c'.IsChain (fun a b : { x // x ∈ F.subset } ↦ prec a.1 b.1) := by
    clear hlast hlen hcard hav
    induction c with
    | nil => simp [c']
    | cons a l ih =>
      cases l with
      | nil => simp [c']
      | cons b rest =>
        have hcons : prec a b ∧ (b :: rest).IsChain prec := by
          simpa [List.isChain_cons_cons] using hch
        have htail := ih hcons.2 (fun x hx ↦ hsub x (List.mem_cons_of_mem a hx))
        simpa [c', List.isChain_cons_cons] using And.intro hcons.1 htail
  have hsum_le := F.feasible.sum_chain_le_makespan hc'_ch
  have hsum_eq : (c'.map (fun _ : { x // x ∈ F.subset } ↦ (1 : ℕ))).sum = c.length := by
    simp [c']
  rw [hsum_eq, hlen] at hsum_le
  exact ⟨hsum_le, hcard⟩

/-- Predecessor closure `P(s)` of `s` within `avail`. -/
private noncomputable def predClosure (avail : Finset S) (prec : S → S → Prop) (s : S) :
    Finset S := by
  classical
  exact avail.filter fun t ↦ Relation.ReflTransGen (fun a b ↦ a ∈ avail ∧ prec a b) t s

private theorem mem_predClosure_self {avail : Finset S} {prec : S → S → Prop} {s : S}
    (hs : s ∈ avail) : s ∈ predClosure avail prec s := by
  classical
  exact Finset.mem_filter.mpr ⟨hs, Relation.ReflTransGen.refl⟩

private theorem predClosure_subset_avail (avail : Finset S) (prec : S → S → Prop) (s : S) :
    predClosure avail prec s ⊆ avail := by
  classical
  exact Finset.filter_subset _ _

private theorem predClosure_prec_closed (avail : Finset S) (prec : S → S → Prop) (s : S) :
    ∀ x ∈ predClosure avail prec s, ∀ t ∈ avail, prec t x → t ∈ predClosure avail prec s := by
  classical
  intro x hx t ht htx
  exact Finset.mem_filter.mpr
    ⟨ht, Relation.ReflTransGen.head ⟨ht, htx⟩ (Finset.mem_filter.mp hx).2⟩

private theorem predClosure_subset_of_prec_closed {avail A : Finset S} {prec : S → S → Prop}
    (hcl : ∀ x ∈ A, ∀ t ∈ avail, prec t x → t ∈ A) {s : S} (hs : s ∈ A) :
    predClosure avail prec s ⊆ A := by
  classical
  intro t ht
  have hrt := (Finset.mem_filter.mp ht).2
  clear ht
  induction hrt using Relation.ReflTransGen.head_induction_on with
  | refl => exact hs
  | head hab _ ih => exact hcl _ ih _ hab.1 hab.2

private theorem predClosure_eq_singleton_of_depth_one {avail : Finset S} {prec : S → S → Prop}
    {hwf : WellFounded prec} {s : S} (hs : s ∈ avail) (h1 : dagDepth avail prec hwf s = 1) :
    predClosure avail prec s = {s} := by
  classical
  ext t
  simp only [predClosure, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hrt⟩
    rcases Relation.ReflTransGen.cases_tail hrt with rfl | ⟨c, -, hc_av, hcs⟩
    · rfl
    · have := dagDepth_lt_of_prec (hwf := hwf) hc_av hcs
      have := one_le_dagDepth avail prec hwf c
      omega
  · rintro rfl; exact ⟨hs, Relation.ReflTransGen.refl⟩

/-- `F_all`: schedule all sets of `avail` on `1` machine via `exists_isGreedy`, achieving makespan
`≤ avail.card`. -/
private theorem exists_all_precAssignment (m : ℕ) (hm : 0 < m) (prec : S → S → Prop)
    (hwf : WellFounded prec) (avail : Finset S) :
    ∃ F : PrecAssignment S m prec avail, F.subset = avail ∧ F.makespan ≤ avail.card := by
  classical
  let precSub : { s // s ∈ avail } → { s // s ∈ avail } → Prop := fun a b ↦ prec a.1 b.1
  have hwfSub : WellFounded precSub := InvImage.wf Subtype.val hwf
  obtain ⟨start, hgreedy⟩ := exists_isGreedy 1 one_pos precSub hwfSub (fun _ ↦ 1) (fun _ ↦ one_pos)
  have hfeasM : IsFeasible m precSub (fun _ ↦ 1) start :=
    ⟨hgreedy.prec_le, fun t ↦ (hgreedy.card_running_le t).trans hm⟩
  refine ⟨⟨avail, Subset.rfl, fun _ _ _ ht _ ↦ ht, start, hfeasM⟩, rfl, ?_⟩
  obtain ⟨c, -, hms⟩ := hgreedy.exists_chain hwfSub
  simp only [one_mul, Nat.sub_self, zero_mul, add_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, smul_eq_mul, mul_one] at hms
  exact hms

/-- `F_h`: layer-by-layer schedule of `L_h = { s ∈ avail | dagDepth s ≤ h }` on `m'` machines
(`1 ≤ m' ≤ m`), achieving `m' * F.makespan ≤ avail.card + h * (m' - 1)`. -/
private theorem exists_layer_precAssignment (m m' : ℕ) (hm' : 0 < m') (hm'm : m' ≤ m)
    (prec : S → S → Prop) (hwf : WellFounded prec) (avail : Finset S) (h : ℕ) :
    ∃ F : PrecAssignment S m prec avail,
      F.subset = (avail.filter fun s ↦ dagDepth avail prec hwf s ≤ h) ∧
      m' * F.makespan ≤ avail.card + h * (m' - 1) := by
  classical
  let Lh : Finset S := avail.filter fun s ↦ dagDepth avail prec hwf s ≤ h
  let layer : ℕ → Finset S := fun ℓ ↦ avail.filter fun s ↦ dagDepth avail prec hwf s = ℓ
  let slots : ℕ → ℕ := fun ℓ ↦ ((layer ℓ).card + m' - 1) / m'
  let eL : ∀ ℓ : ℕ, { s // s ∈ layer ℓ } ≃ Fin (layer ℓ).card := fun ℓ ↦
    Fintype.equivFinOfCardEq (Fintype.card_coe (layer ℓ))
  let offset : ℕ → ℕ := fun ℓ ↦ ∑ r ∈ Finset.Ico 1 ℓ, slots r
  let start : { s // s ∈ Lh } → ℕ := fun s ↦
    let ℓ := dagDepth avail prec hwf s.1
    have hsL : s.1 ∈ layer ℓ := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp s.2).1, rfl⟩
    offset ℓ + (eL ℓ ⟨s.1, hsL⟩).val / m'
  have hslot_lt : ∀ (ℓ : ℕ) (s : { s // s ∈ layer ℓ }), (eL ℓ s).val / m' + 1 ≤ slots ℓ := by
    intro ℓ s
    have hlt : (eL ℓ s).val < (layer ℓ).card := (eL ℓ s).2
    dsimp only [slots]
    rw [Nat.le_div_iff_mul_le hm']
    have hdm := Nat.div_mul_le_self (eL ℓ s).val m'
    rw [add_mul, one_mul]
    omega
  have hoff_step : ∀ ℓ : ℕ, 1 ≤ ℓ → offset ℓ + slots ℓ = offset (ℓ + 1) := by
    intro ℓ hℓ
    dsimp only [offset]
    rw [Finset.sum_Ico_succ_top hℓ]
  have hoff_mono : ∀ ℓ₁ ℓ₂ : ℕ, ℓ₁ ≤ ℓ₂ → offset ℓ₁ ≤ offset ℓ₂ := fun ℓ₁ ℓ₂ hle ↦
    Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right hle)
  have hrange : ∀ x : { s // s ∈ Lh },
      offset (dagDepth avail prec hwf x.1) ≤ start x ∧
      start x + 1 ≤ offset (dagDepth avail prec hwf x.1 + 1) := fun x ↦ by
    have hx_av : x.1 ∈ avail := (Finset.mem_filter.mp x.2).1
    have h1 := hslot_lt (dagDepth avail prec hwf x.1) ⟨x.1, Finset.mem_filter.mpr ⟨hx_av, rfl⟩⟩
    have h2 := hoff_step _ (one_le_dagDepth avail prec hwf x.1)
    have hst : start x = offset (dagDepth avail prec hwf x.1) +
        (eL (dagDepth avail prec hwf x.1) ⟨x.1, Finset.mem_filter.mpr ⟨hx_av, rfl⟩⟩).val / m' := rfl
    rw [hst]
    exact ⟨Nat.le_add_right _ _, by omega⟩
  have hfeasM' : IsFeasible m' (fun a b : { s // s ∈ Lh } ↦ prec a.1 b.1) (fun _ ↦ 1) start := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      have ha_av : a.1 ∈ avail := (Finset.mem_filter.mp a.2).1
      have hlt_d : dagDepth avail prec hwf a.1 + 1 ≤ dagDepth avail prec hwf b.1 :=
        dagDepth_lt_of_prec ha_av hab
      exact (hrange a).2.trans ((hoff_mono _ _ hlt_d).trans (hrange b).1)
    · intro t
      by_cases hne : (running (fun _ ↦ 1) start t).Nonempty
      · obtain ⟨a₀, ha₀⟩ := hne
        set ℓ₀ := dagDepth avail prec hwf a₀.1
        have ha₀_eq : start a₀ = t := by
          have := (mem_running (p := fun _ ↦ 1) (s := start)).mp ha₀
          omega
        have hsame_layer : ∀ a ∈ running (fun _ ↦ 1) start t,
            dagDepth avail prec hwf a.1 = ℓ₀ := by
          intro a ha
          have ha_eq : start a = t := by
            have := (mem_running (p := fun _ ↦ 1) (s := start)).mp ha
            omega
          by_contra hneq
          rcases lt_or_gt_of_ne hneq with hlt | hgt
          · have h1 := (hrange a).2
            have h2 := hoff_mono (dagDepth avail prec hwf a.1 + 1) ℓ₀ hlt
            have h3 : offset ℓ₀ ≤ start a₀ := (hrange a₀).1
            omega
          · have h1 : start a₀ + 1 ≤ offset (ℓ₀ + 1) := (hrange a₀).2
            have h2 := hoff_mono (ℓ₀ + 1) (dagDepth avail prec hwf a.1) hgt
            have h3 := (hrange a).1
            omega
        have hstart_at : ∀ (a : { s // s ∈ Lh }) (h : dagDepth avail prec hwf a.1 = ℓ₀),
            start a = offset ℓ₀ +
              (eL ℓ₀ ⟨a.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp a.2).1, h⟩⟩).val / m' := by
          intro a h
          dsimp only [start]
          generalize_proofs hp1
          revert hp1
          rw [h]
          intro _
          rfl
        let g : { s // s ∈ Lh } → Fin m' := fun a ↦
          if h : dagDepth avail prec hwf a.1 = ℓ₀ then
            ⟨(eL ℓ₀ ⟨a.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp a.2).1, h⟩⟩).val % m',
              Nat.mod_lt _ hm'⟩
          else ⟨0, hm'⟩
        have hinj : #(running (fun _ ↦ 1) start t) ≤ (Finset.univ : Finset (Fin m')).card := by
          refine Finset.card_le_card_of_injOn g (fun _ _ ↦ Finset.mem_univ _) ?_
          intro a ha b hb hab
          have haℓ : dagDepth avail prec hwf a.1 = ℓ₀ := hsame_layer a ha
          have hbℓ : dagDepth avail prec hwf b.1 = ℓ₀ := hsame_layer b hb
          have ha_t : start a = t := by
            have := (mem_running (p := fun _ ↦ 1) (s := start)).mp ha; omega
          have hb_t : start b = t := by
            have := (mem_running (p := fun _ ↦ 1) (s := start)).mp hb; omega
          let a' : { s // s ∈ layer ℓ₀ } :=
            ⟨a.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp a.2).1, haℓ⟩⟩
          let b' : { s // s ∈ layer ℓ₀ } :=
            ⟨b.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp b.2).1, hbℓ⟩⟩
          have hdiv : (eL ℓ₀ a').val / m' = (eL ℓ₀ b').val / m' := by
            have h1 := hstart_at a haℓ
            have h2 := hstart_at b hbℓ
            change start a = offset ℓ₀ + (eL ℓ₀ a').val / m' at h1
            change start b = offset ℓ₀ + (eL ℓ₀ b').val / m' at h2
            omega
          have hmod : (eL ℓ₀ a').val % m' = (eL ℓ₀ b').val % m' := by
            dsimp only [g] at hab
            rw [dite_eq_left haℓ, dite_eq_left hbℓ] at hab
            exact congrArg Fin.val hab
          have hval : (eL ℓ₀ a').val = (eL ℓ₀ b').val := by
            have h1 := Nat.div_add_mod (eL ℓ₀ a').val m'
            have h2 := Nat.div_add_mod (eL ℓ₀ b').val m'
            rw [← h1, ← h2, hdiv, hmod]
          have hsub_eq : a' = b' := (eL ℓ₀).injective (Fin.ext hval)
          exact Subtype.ext (congrArg (fun x : { s // s ∈ layer ℓ₀ } ↦ x.1) hsub_eq)
        simpa using hinj
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have hfeasM : IsFeasible m (fun a b : { s // s ∈ Lh } ↦ prec a.1 b.1) (fun _ ↦ 1) start :=
    ⟨hfeasM'.prec_le, fun t ↦ (hfeasM'.card_running_le t).trans hm'm⟩
  have hLh_closed : ∀ s ∈ Lh, ∀ t ∈ avail, prec t s → t ∈ Lh := by
    intro s hs t ht hts
    have hds : dagDepth avail prec hwf s ≤ h := (Finset.mem_filter.mp hs).2
    have hdt : dagDepth avail prec hwf t + 1 ≤ dagDepth avail prec hwf s :=
      dagDepth_lt_of_prec ht hts
    exact Finset.mem_filter.mpr ⟨ht, by omega⟩
  refine ⟨⟨Lh, Finset.filter_subset _ _, hLh_closed, start, hfeasM⟩, rfl, ?_⟩
  have hms_le : Cslib.Algorithms.Lean.Scheduling.Precedence.makespan (fun _ ↦ 1) start ≤
      offset (h + 1) := by
    rw [makespan_le_iff]
    intro s
    have hs_d : dagDepth avail prec hwf s.1 ≤ h := (Finset.mem_filter.mp s.2).2
    exact (hrange s).2.trans (hoff_mono (dagDepth avail prec hwf s.1 + 1) (h + 1) (by omega))
  calc m' * Cslib.Algorithms.Lean.Scheduling.Precedence.makespan (fun _ ↦ 1) start
      ≤ m' * offset (h + 1) := Nat.mul_le_mul_left m' hms_le
    _ = ∑ r ∈ Finset.Ico 1 (h + 1), m' * slots r := by
        dsimp only [offset]; rw [Finset.mul_sum]
    _ ≤ ∑ r ∈ Finset.Ico 1 (h + 1), ((layer r).card + (m' - 1)) := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        dsimp only [slots]
        have := Nat.mul_div_le ((layer r).card + m' - 1) m'
        omega
    _ = (∑ r ∈ Finset.Ico 1 (h + 1), (layer r).card) + h * (m' - 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
        simp
    _ ≤ avail.card + h * (m' - 1) := by
        refine Nat.add_le_add_right ?_ _
        have hdisj : Set.PairwiseDisjoint (↑(Finset.Ico 1 (h + 1)) : Set ℕ) layer := by
          intro r₁ _ r₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro s hs₁ hs₂
          have h1 := (Finset.mem_filter.mp hs₁).2
          have h2 := (Finset.mem_filter.mp hs₂).2
          exact hne (h1.symm.trans h2)
        rw [← Finset.card_biUnion hdisj]
        exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)

/-- Helper: any `prec`-chain in `avail` has length bounded by `dagDepth` of its last element
(and hence by `D` whenever every vertex in the chain has `dagDepth ≤ D`). -/
private theorem chain_length_le_of_dagDepth_le {avail : Finset S} {prec : S → S → Prop}
    {hwf : WellFounded prec} {D : ℕ} :
    ∀ {c : List S}, c.IsChain prec → (∀ x ∈ c, x ∈ avail ∧ dagDepth avail prec hwf x ≤ D) →
      c.length ≤ D := by
  have haux : ∀ (c : List S) (a : S), (a :: c).IsChain prec →
      (∀ x ∈ a :: c, x ∈ avail ∧ dagDepth avail prec hwf x ≤ D) →
      c.length + dagDepth avail prec hwf a ≤ D := by
    intro c
    induction c with
    | nil =>
      intro a _ hall
      simpa using (hall a List.mem_cons_self).2
    | cons b rest ih =>
      intro a hch hall
      have hcons : prec a b ∧ (b :: rest).IsChain prec := by
        simpa [List.isChain_cons_cons] using hch
      have htail := ih b hcons.2 (fun x hx ↦ hall x (List.mem_cons_of_mem a hx))
      have hstep : dagDepth avail prec hwf a + 1 ≤ dagDepth avail prec hwf b :=
        dagDepth_lt_of_prec (hall a List.mem_cons_self).1 hcons.1
      simp only [List.length_cons]
      omega
  intro c hch hall
  cases c with
  | nil => simp
  | cons a rest =>
    have h1 := haux rest a hch hall
    have h2 := one_le_dagDepth avail prec hwf a
    simp only [List.length_cons]
    omega

private theorem dagDepth_le_of_mem_predClosure {avail : Finset S} {prec : S → S → Prop}
    {hwf : WellFounded prec} {s t : S} (ht : t ∈ predClosure avail prec s) :
    dagDepth avail prec hwf t ≤ dagDepth avail prec hwf s := by
  classical
  have hrt := (Finset.mem_filter.mp ht).2
  clear ht
  induction hrt using Relation.ReflTransGen.head_induction_on with
  | refl => exact le_rfl
  | head hab _ ih =>
    have := dagDepth_lt_of_prec (hwf := hwf) hab.1 hab.2
    omega

/-- `F_s`: greedy `m'`-machine schedule of predecessor closure `P(s)` (`1 ≤ m' ≤ m`), satisfying
`m' * F.makespan ≤ |P(s)| + (m' - 1) * dagDepth s`. -/
private theorem exists_predClosure_precAssignment (m m' : ℕ) (hm' : 0 < m') (hm'm : m' ≤ m)
    (prec : S → S → Prop) (hwf : WellFounded prec) (avail : Finset S) (s : S) :
    ∃ F : PrecAssignment S m prec avail,
      F.subset = predClosure avail prec s ∧
      m' * F.makespan ≤ (predClosure avail prec s).card + (m' - 1) * dagDepth avail prec hwf s := by
  classical
  let Ps := predClosure avail prec s
  let precSub : { x // x ∈ Ps } → { x // x ∈ Ps } → Prop := fun a b ↦ prec a.1 b.1
  have hwfSub : WellFounded precSub := InvImage.wf Subtype.val hwf
  obtain ⟨start, hgreedy⟩ := exists_isGreedy m' hm' precSub hwfSub (fun _ ↦ 1) (fun _ ↦ one_pos)
  have hfeasM : IsFeasible m precSub (fun _ ↦ 1) start :=
    ⟨hgreedy.prec_le, fun t ↦ (hgreedy.card_running_le t).trans hm'm⟩
  refine ⟨⟨Ps, predClosure_subset_avail avail prec s, predClosure_prec_closed avail prec s,
    start, hfeasM⟩, rfl, ?_⟩
  obtain ⟨c, hc_ch, hms⟩ := hgreedy.exists_chain hwfSub
  have hc_sum : (c.map (fun _ : { x // x ∈ Ps } ↦ (1 : ℕ))).sum = c.length := by simp
  have hcard_sum : ∑ _j : { x // x ∈ Ps }, (1 : ℕ) = Ps.card := by
    simp [Finset.sum_const]
  rw [hc_sum, hcard_sum] at hms
  have hc_map_ch : (c.map Subtype.val).IsChain prec := by
    clear hms hc_sum hcard_sum
    induction c with
    | nil => simp
    | cons a l ih =>
      cases l with
      | nil => simp
      | cons b rest =>
        have hcons : prec a.1 b.1 ∧ (b :: rest).IsChain precSub := by
          simpa [List.isChain_cons_cons, precSub] using hc_ch
        have htail := ih hcons.2
        simpa [List.isChain_cons_cons] using And.intro hcons.1 htail
  have hc_len_le : c.length ≤ dagDepth avail prec hwf s := by
    have h1 := chain_length_le_of_dagDepth_le (avail := avail) (prec := prec) (hwf := hwf)
      (D := dagDepth avail prec hwf s) hc_map_ch fun x hx ↦ by
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
        exact ⟨predClosure_subset_avail avail prec s y.2, dagDepth_le_of_mem_predClosure y.2⟩
    simpa using h1
  exact hms.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (m' - 1) hc_len_le) Ps.card)

end DAGHelpers

/-! ## Theorem 6.1: `1 / k ^ (2 / 3)`-Approximation for `PCDST` (`main.tex:395-415`) -/

section Theorem61

variable {U S : Type*} [DecidableEq U]

/-- Pure real-algebra Case 1 (`m' = 1`) for Theorem 6.1. -/
private theorem pcdst_alg_case1 {δ D p x : ℝ} (hδ : 0 < δ) (hD : 0 < D) (hp : 0 < p)
    (hx1 : 1 ≤ x) (hD_le : D ≤ δ * p) (hR2 : p * D ≤ δ * x ^ 3) (hlt : x ^ 2 * δ < D) :
    False := by
  have hD2 : p * D ^ 2 ≤ p * (δ ^ 2 * x ^ 3) := by
    have h1 : p * D * D ≤ (δ * x ^ 3) * (δ * p) :=
      mul_le_mul hR2 hD_le hD.le (by positivity)
    linarith
  have hD2' : D ^ 2 ≤ δ ^ 2 * x ^ 3 := le_of_mul_le_mul_left hD2 hp
  have hlt2 : δ ^ 2 * x ^ 4 < D ^ 2 := by
    have h1 : (x ^ 2 * δ) ^ 2 < D ^ 2 := sq_lt_sq' (by nlinarith) hlt
    linarith
  have hx4_lt : x ^ 4 < x ^ 3 := by
    have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
    nlinarith
  have hx3_le : x ^ 3 ≤ x ^ 4 := by
    have h1 : 0 ≤ x ^ 3 := by positivity
    nlinarith
  linarith

/-- Pure real-algebra Case 2 (`h* = 1, 2 ≤ m' ≤ k`) for Theorem 6.1. -/
private theorem pcdst_alg_case2 {k m' : ℕ} {δ D x : ℝ} (hm'2 : 2 ≤ m') (hm'k : m' ≤ k)
    (hδ : 0 < δ) (hx1 : 1 ≤ x) (hx3 : x ^ 3 = (k : ℝ))
    (hD_le : D ≤ δ * (m' : ℝ)) (hR3 : (m' : ℝ) * D ≤ δ * ((k : ℝ) + (m' : ℝ) - 1))
    (hlt : x ^ 2 * δ < D) : False := by
  have hx2_lt_m' : x ^ 2 < (m' : ℝ) := by
    have h1 : x ^ 2 * δ < (m' : ℝ) * δ := by linarith
    exact lt_of_mul_lt_mul_right h1 hδ.le
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast (show 0 < m' by omega)
  have hm'_ineq : (m' : ℝ) * (x ^ 2 - 1) < x ^ 3 - 1 := by
    have h1 : (m' : ℝ) * (x ^ 2 * δ) < (m' : ℝ) * D := mul_lt_mul_of_pos_left hlt hm'_pos
    have h2 : δ * ((m' : ℝ) * x ^ 2) < δ * (x ^ 3 + (m' : ℝ) - 1) := by rw [hx3]; linarith
    have h3 : (m' : ℝ) * x ^ 2 < x ^ 3 + (m' : ℝ) - 1 := lt_of_mul_lt_mul_left h2 hδ.le
    linarith
  by_cases hk2 : k = 2
  · have hm'2_eq : m' = 2 := by omega
    have hx3_2 : x ^ 3 = 2 := by rw [hx3, hk2]; norm_num
    have hx2_lt : x ^ 2 < 3 / 2 := by
      rw [hm'2_eq] at hm'_ineq; norm_num at hm'_ineq; linarith
    have hpow3 : (x ^ 2) ^ 3 < (3 / 2 : ℝ) ^ 3 := by nlinarith [sq_nonneg x]
    have hleft : (x ^ 2) ^ 3 = 4 := by
      calc (x ^ 2) ^ 3 = (x ^ 3) ^ 2 := by ring
        _ = 4 := by rw [hx3_2]; norm_num
    linarith
  · by_cases hk3 : k = 3
    · have hx3_3 : x ^ 3 = 3 := by rw [hx3, hk3]; norm_num
      have hx2_gt2 : 2 < x ^ 2 := by
        by_contra hle; push Not at hle
        have h1 : (x ^ 2) ^ 3 ≤ 2 ^ 3 := by nlinarith [sq_nonneg x]
        have hleft : (x ^ 2) ^ 3 = 9 := by
          calc (x ^ 2) ^ 3 = (x ^ 3) ^ 2 := by ring
            _ = 9 := by rw [hx3_3]; norm_num
        linarith
      have hm'3 : m' = 3 := by
        have hm'_gt2 : (2 : ℝ) < (m' : ℝ) := lt_trans hx2_gt2 hx2_lt_m'
        have hm'_gt2_n : 2 < m' := by exact_mod_cast hm'_gt2
        omega
      have hx2_lt : x ^ 2 < 5 / 3 := by
        rw [hm'3] at hm'_ineq; norm_num at hm'_ineq; linarith
      linarith
    · have hk_ge4 : 4 ≤ k := by omega
      have hk_ge4_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge4
      have hx_gt1 : 1 < x := by
        by_contra hle; push Not at hle
        have : x ^ 3 ≤ 1 := by nlinarith
        linarith
      have hx2_sub_pos : 0 < x ^ 2 - 1 := by nlinarith
      have hpoly : x ^ 2 * (x ^ 2 - 1) < x ^ 3 - 1 :=
        lt_trans (mul_lt_mul_of_pos_right hx2_lt_m' hx2_sub_pos) hm'_ineq
      have hfact : (x - 1) * (x ^ 3 - x - 1) = x ^ 2 * (x ^ 2 - 1) - (x ^ 3 - 1) := by ring
      have hx3_lt : x ^ 3 - 1 < x := by nlinarith
      have hk1_lt : (k : ℝ) - 1 < x := by rw [← hx3]; exact hx3_lt
      have hcube_lt : ((k : ℝ) - 1) ^ 3 < (k : ℝ) := by
        have h1 : ((k : ℝ) - 1) ^ 3 < x ^ 3 := by nlinarith
        rwa [hx3] at h1
      have hdiff : ((k : ℝ) - 1) ^ 3 - (k : ℝ) =
          ((k : ℝ) - 4) * ((k : ℝ) ^ 2 + (k : ℝ) + 6) + 23 := by ring
      have : 0 < ((k : ℝ) - 4) * ((k : ℝ) ^ 2 + (k : ℝ) + 6) + 23 := by nlinarith
      linarith

/-- Pure real-algebra Case 3 (`h* = 2`) for Theorem 6.1. -/
private theorem pcdst_alg_case3 {δ D p m' x : ℝ} (hδ : 0 < δ) (hD : 0 < D) (hp : 0 < p)
    (hm' : 0 < m') (hx1 : 1 ≤ x)
    (hD_le : 2 * D ≤ 3 * δ * p) (hR2 : p * D ≤ δ * m' * x ^ 3)
    (hR3 : 2 * m' * D ≤ δ * (x ^ 3 + 2 * (m' - 1))) (hlt : x ^ 2 * δ < D) : False := by
  have hD2 : p * (2 * D ^ 2) ≤ p * (3 * δ ^ 2 * m' * x ^ 3) := by
    have h1 : (p * D) * (2 * D) ≤ (δ * m' * x ^ 3) * (3 * δ * p) :=
      mul_le_mul hR2 hD_le (by positivity) (by positivity)
    linarith
  have hD2' : 2 * D ^ 2 ≤ 3 * δ ^ 2 * m' * x ^ 3 := le_of_mul_le_mul_left hD2 hp
  have hlt2 : 2 * δ ^ 2 * x ^ 4 < 2 * D ^ 2 := by
    have h1 : (x ^ 2 * δ) ^ 2 < D ^ 2 := sq_lt_sq' (by nlinarith) hlt
    linarith
  have hm'_gt : 2 * x < 3 * m' := by
    have h1 : (δ ^ 2 * x ^ 3) * (2 * x) < (δ ^ 2 * x ^ 3) * (3 * m') := by linarith
    exact lt_of_mul_lt_mul_left h1 (by positivity)
  have hR3' : 2 * m' * (x ^ 2 - 1) < x ^ 3 - 2 := by
    have h1 : 2 * m' * (x ^ 2 * δ) < 2 * m' * D := mul_lt_mul_of_pos_left hlt (by positivity)
    have h2 : δ * (2 * m' * x ^ 2) < δ * (x ^ 3 + 2 * (m' - 1)) := by linarith
    have h3 : 2 * m' * x ^ 2 < x ^ 3 + 2 * (m' - 1) := lt_of_mul_lt_mul_left h2 hδ.le
    linarith
  have hx2_nn : 0 ≤ x ^ 2 - 1 := by nlinarith
  have hsub : 4 * x * (x ^ 2 - 1) ≤ 3 * (2 * m' * (x ^ 2 - 1)) := by nlinarith
  have hbad : x ^ 3 - 4 * x + 6 < 0 := by linarith
  by_cases hx2_le : x ≤ 2
  · have : x ^ 3 - 4 * x + 6 = (x - 1) ^ 2 * (x + 2) + (4 - x) := by ring
    nlinarith [sq_nonneg (x - 1)]
  · have : x ^ 3 - 4 * x + 6 = x * (x ^ 2 - 4) + 6 := by ring
    nlinarith

/-- Pure real-algebra Case 4 (`h* ≥ 3`) for Theorem 6.1. -/
private theorem pcdst_alg_case4 {δ D p m' hstar x : ℝ} (hδ : 0 < δ) (hD : 0 < D) (hp : 0 < p)
    (hm' : 0 < m') (hh3 : 3 ≤ hstar) (hx1 : 1 ≤ x)
    (hD_le : D ≤ 2 * δ * p) (hR2 : p * D ≤ δ * m' * x ^ 3)
    (hR3 : hstar * m' * D ≤ δ * (x ^ 3 + hstar * (m' - 1))) (hlt : x ^ 2 * δ < D) : False := by
  have hD2 : p * D ^ 2 ≤ p * (2 * δ ^ 2 * m' * x ^ 3) := by
    have h1 : (p * D) * D ≤ (δ * m' * x ^ 3) * (2 * δ * p) :=
      mul_le_mul hR2 hD_le hD.le (by positivity)
    linarith
  have hD2' : D ^ 2 ≤ 2 * δ ^ 2 * m' * x ^ 3 := le_of_mul_le_mul_left hD2 hp
  have hlt2 : δ ^ 2 * x ^ 4 < D ^ 2 := by
    have h1 : (x ^ 2 * δ) ^ 2 < D ^ 2 := sq_lt_sq' (by nlinarith) hlt
    linarith
  have hm'_gt : x < 2 * m' := by
    have h1 : (δ ^ 2 * x ^ 3) * x < (δ ^ 2 * x ^ 3) * (2 * m') := by linarith
    exact lt_of_mul_lt_mul_left h1 (by positivity)
  have hR3' : hstar * (m' * (x ^ 2 - 1) + 1) < x ^ 3 := by
    have h1 : hstar * m' * (x ^ 2 * δ) < hstar * m' * D :=
      mul_lt_mul_of_pos_left hlt (by positivity)
    have h2 : δ * (hstar * m' * x ^ 2) < δ * (x ^ 3 + hstar * (m' - 1)) := by linarith
    have h3 : hstar * m' * x ^ 2 < x ^ 3 + hstar * (m' - 1) := lt_of_mul_lt_mul_left h2 hδ.le
    linarith
  have hx2_nn : 0 ≤ x ^ 2 - 1 := by nlinarith
  have hterm_pos : 0 < m' * (x ^ 2 - 1) + 1 := by nlinarith
  have h3_lt : 3 * (m' * (x ^ 2 - 1) + 1) < x ^ 3 := by nlinarith
  have hsub : 3 * x * (x ^ 2 - 1) + 6 ≤ 2 * (3 * (m' * (x ^ 2 - 1) + 1)) := by nlinarith
  have hbad : x ^ 3 - 3 * x + 6 < 0 := by linarith
  have hpos : x ^ 3 - 3 * x + 6 = (x - 1) ^ 2 * (x + 2) + 4 := by ring
  nlinarith [sq_nonneg (x - 1)]

/-- **Theorem 6.1 (`main.tex:395-397`)**:
For every `m ≥ 1`, every DAG `prec` (`WellFounded prec`), every element subset `R`, and every
nonempty available set family `avail` of size `k = avail.card ≥ 1`, taking the densest among
`F_all`, layer schedules `F_h` (`1 ≤ h ≤ k`), and predecessor-closure schedules `F_s` (`s ∈ avail`)
on `m' = min m k` machines produces a nonempty precedence-closed assignment `F` satisfying
`Δ(F, R) ≥ (1 / k ^ (2 / 3)) * Δ(G, R)` for every nonempty precedence-closed assignment `G`. -/
theorem theorem_pcdst_approx (m : ℕ) (hm : 0 < m) (prec : S → S → Prop) (hwf : WellFounded prec)
    (sets : S → Finset U) (R : Finset U) (avail : Finset S) (havail : avail.Nonempty) :
    ∃ F : PrecAssignment S m prec avail, F.subset.Nonempty ∧
      ∀ G : PrecAssignment S m prec avail, G.subset.Nonempty →
        (1 / ((avail.card : ℝ) ^ ((2 : ℝ) / 3))) * G.density sets R ≤ F.density sets R := by
  classical
  set k : ℕ := avail.card
  have hk_pos : 0 < k := Finset.card_pos.mpr havail
  set m' : ℕ := min m k
  have hm'_pos : 0 < m' := lt_min hm hk_pos
  have hm'_le_m : m' ≤ m := min_le_left m k
  have hm'_le_k : m' ≤ k := min_le_right m k
  -- Candidate 1: `F_all` scheduling all of `avail` on 1 machine (`makespan ≤ k`).
  obtain ⟨Fall, hFall_sub, hFall_ms⟩ := exists_all_precAssignment m hm prec hwf avail
  have hFall_ne : Fall.subset.Nonempty := by rw [hFall_sub]; exact havail
  -- Candidate 2: `F_h` for each `h ∈ Icc 1 k` on `m'` machines.
  have hlayer_ex : ∀ h : ℕ, ∃ Fh : PrecAssignment S m prec avail,
      Fh.subset = (avail.filter fun s ↦ dagDepth avail prec hwf s ≤ h) ∧
      m' * Fh.makespan ≤ k + h * (m' - 1) :=
    fun h ↦ exists_layer_precAssignment m m' hm'_pos hm'_le_m prec hwf avail h
  choose Flayer hFlayer_sub hFlayer_ms using hlayer_ex
  -- Every `Flayer h` (`h ≥ 1`) is nonempty via a `hwf`-minimal element in `avail` of depth 1.
  have hex_depth1 : ∃ s₀ ∈ avail, dagDepth avail prec hwf s₀ = 1 := by
    have hmin_ex : ∃ s₀ ∈ avail, ∀ t ∈ avail, ¬prec t s₀ := by
      let Sset : Set S := { s | s ∈ avail }
      have hSne : Sset.Nonempty := havail
      obtain ⟨s₀, hs₀, hmin⟩ := hwf.has_min Sset hSne
      exact ⟨s₀, hs₀, fun t ht hts ↦ hmin t ht hts⟩
    obtain ⟨s₀, hs₀, hmin⟩ := hmin_ex
    refine ⟨s₀, hs₀, ?_⟩
    rw [dagDepth_eq]
    have hemp : avail.filter (fun t ↦ prec t s₀) = ∅ := by
      ext t; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      exact hmin t
    simp [hemp]
  have hFlayer_ne : ∀ h : ℕ, 1 ≤ h → (Flayer h).subset.Nonempty := by
    intro h hh
    obtain ⟨s₀, hs₀, hd1⟩ := hex_depth1
    refine ⟨s₀, ?_⟩
    rw [hFlayer_sub h]
    exact Finset.mem_filter.mpr ⟨hs₀, by omega⟩
  -- Candidate 3: `F_s` for each `s ∈ avail` on `m'` machines.
  have hpred_ex : ∀ s : S, ∃ Fs : PrecAssignment S m prec avail,
      Fs.subset = predClosure avail prec s ∧
      m' * Fs.makespan ≤ (predClosure avail prec s).card + (m' - 1) * dagDepth avail prec hwf s :=
    fun s ↦ exists_predClosure_precAssignment m m' hm'_pos hm'_le_m prec hwf avail s
  choose Fpred hFpred_sub hFpred_ms using hpred_ex
  have hFpred_ne : ∀ s ∈ avail, (Fpred s).subset.Nonempty := fun s hs ↦
    ⟨s, (hFpred_sub s).symm ▸ mem_predClosure_self hs⟩
  -- Pick the highest-density candidate across `Fall`, `Flayer h`, and `Fpred s`.
  have hIcc_ne : (Finset.Icc 1 k).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk_pos⟩⟩
  obtain ⟨hBest, hhBest_mem, hhBest_max⟩ :=
    Finset.exists_max_image (Finset.Icc 1 k) (fun h ↦ (Flayer h).density sets R) hIcc_ne
  obtain ⟨sBest, hsBest_mem, hsBest_max⟩ :=
    Finset.exists_max_image avail (fun s ↦ (Fpred s).density sets R) havail
  let Fbest : PrecAssignment S m prec avail :=
    if (Flayer hBest).density sets R ≤ Fall.density sets R ∧
        (Fpred sBest).density sets R ≤ Fall.density sets R then Fall
    else if (Fpred sBest).density sets R ≤ (Flayer hBest).density sets R then Flayer hBest
    else Fpred sBest
  have hFbest_ne : Fbest.subset.Nonempty := by
    dsimp only [Fbest]
    split_ifs
    · exact hFall_ne
    · exact hFlayer_ne hBest (Finset.mem_Icc.mp hhBest_mem).1
    · exact hFpred_ne sBest hsBest_mem
  have hFbest_ge_all : Fall.density sets R ≤ Fbest.density sets R := by
    dsimp only [Fbest]; split_ifs with h1 h2
    · exact le_rfl
    · by_contra hlt; push Not at hlt
      exact h1 ⟨hlt.le, h2.trans hlt.le⟩
    · push Not at h2
      by_contra hlt; push Not at hlt
      have hA : (Flayer hBest).density sets R ≤ Fall.density sets R :=
        (le_of_lt h2).trans hlt.le
      have hB : (Fpred sBest).density sets R ≤ Fall.density sets R := hlt.le
      exact h1 ⟨hA, hB⟩
  have hFbest_ge_layer : ∀ h ∈ Finset.Icc 1 k,
      (Flayer h).density sets R ≤ Fbest.density sets R := by
    intro h hh
    refine (hhBest_max h hh).trans ?_
    dsimp only [Fbest]; split_ifs with h1 h2
    · exact h1.1
    · exact le_rfl
    · push Not at h2; exact h2.le
  have hFbest_ge_pred : ∀ s ∈ avail, (Fpred s).density sets R ≤ Fbest.density sets R := by
    intro s hs
    refine (hsBest_max s hs).trans ?_
    dsimp only [Fbest]; split_ifs with h1 h2
    · exact h1.2
    · exact h2
    · exact le_rfl
  refine ⟨Fbest, hFbest_ne, fun G hGne ↦ ?_⟩
  set δ : ℝ := Fbest.density sets R
  set D : ℝ := G.density sets R
  have hδ_nn : 0 ≤ δ := Fbest.density_nonneg sets R
  have hk_rpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hk23_pos : 0 < (k : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hk_rpos _
  -- If `D = 0`, the bound holds trivially since `0 ≤ δ`.
  by_cases hD0 : D = 0
  · rw [hD0, mul_zero]; exact hδ_nn
  have hD_pos : 0 < D := lt_of_le_of_ne (G.density_nonneg sets R) (Ne.symm hD0)
  have hG_ms_pos : 0 < G.makespan := G.makespan_pos hGne
  have hG_cov_pos : 0 < (familyCoverage sets G.subset R).card := by
    by_contra h0
    have hcard0 : (familyCoverage sets G.subset R).card = 0 := by omega
    apply hD0
    dsimp only [D, PrecAssignment.density]
    rw [hcard0]; simp
  set p : ℕ := G.subset.card
  have hp_pos : 0 < p := Finset.card_pos.mpr hGne
  have hp_le_k : p ≤ k := Finset.card_le_card G.subset_avail
  have hp_le_m'ms : p ≤ m' * G.makespan := by
    by_cases hmk : m ≤ k
    · have hm'_eq : m' = m := min_eq_left hmk
      rw [hm'_eq, PrecAssignment.makespan_eq]
      have hsum := G.feasible.sum_le_mul_makespan
      simpa [p, Finset.sum_const, Fintype.card_coe] using hsum
    · have hm'_eq : m' = k := min_eq_right (le_of_not_ge hmk)
      rw [hm'_eq]
      calc p ≤ k := hp_le_k
        _ = k * 1 := (mul_one k).symm
        _ ≤ k * G.makespan := Nat.mul_le_mul_left k hG_ms_pos
  -- Maximum depth `h*` of sets in `G.subset`.
  obtain ⟨sMax, hsMax_mem, hsMax_max⟩ :=
    Finset.exists_max_image G.subset (dagDepth avail prec hwf) hGne
  set hstar : ℕ := dagDepth avail prec hwf sMax
  have hhstar_ge1 : 1 ≤ hstar := one_le_dagDepth avail prec hwf sMax
  have hhstar_le_ms : hstar ≤ G.makespan := (dagDepth_le_makespan G hsMax_mem).1
  have hhstar_le_k : hstar ≤ k := (dagDepth_le_makespan G hsMax_mem).2
  have hG_sub_layer : G.subset ⊆ (Flayer hstar).subset := by
    rw [hFlayer_sub hstar]
    intro s hs
    exact Finset.mem_filter.mpr ⟨G.subset_avail hs, hsMax_max s hs⟩
  -- Deduce `δ > 0` from `Fall` (which covers everything `G` covers).
  have hcov_sub_all : familyCoverage sets G.subset R ⊆ familyCoverage sets Fall.subset R := by
    rw [hFall_sub]
    intro u hu
    rw [mem_familyCoverage] at hu ⊢
    rcases hu with ⟨⟨s, hs, hus⟩, huR⟩
    exact ⟨⟨s, G.subset_avail hs, hus⟩, huR⟩
  have hFall_ms_pos : 0 < Fall.makespan := Fall.makespan_pos hFall_ne
  have hδ_pos : 0 < δ := by
    have h1 : 0 < Fall.density sets R := by
      dsimp only [PrecAssignment.density]
      exact div_pos
        (Nat.cast_pos.mpr (lt_of_lt_of_le hG_cov_pos (Finset.card_le_card hcov_sub_all)))
        (Nat.cast_pos.mpr hFall_ms_pos)
    exact lt_of_lt_of_le h1 hFbest_ge_all
  -- Bound R2 (from `Fall`): `p * D ≤ δ * m' * k`.
  have hR2 : (p : ℝ) * D ≤ δ * (m' : ℝ) * (k : ℝ) := by
    have hcov_le : ((familyCoverage sets G.subset R).card : ℝ) ≤
        ((familyCoverage sets Fall.subset R).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hcov_sub_all)
    have hFall_le : ((familyCoverage sets Fall.subset R).card : ℝ) ≤ δ * (Fall.makespan : ℝ) := by
      have h1 : Fall.density sets R ≤ δ := hFbest_ge_all
      dsimp only [PrecAssignment.density] at h1
      exact (div_le_iff₀ (Nat.cast_pos.mpr hFall_ms_pos)).mp h1
    have hFall_k : (Fall.makespan : ℝ) ≤ (k : ℝ) := by exact_mod_cast hFall_ms
    have hG_cov_eq : ((familyCoverage sets G.subset R).card : ℝ) = D * (G.makespan : ℝ) := by
      dsimp only [D, PrecAssignment.density]
      exact (div_mul_cancel₀ _ (Nat.cast_pos.mpr hG_ms_pos).ne').symm
    have h1 : D * (G.makespan : ℝ) ≤ δ * (k : ℝ) :=
      hG_cov_eq ▸ hcov_le.trans (hFall_le.trans (mul_le_mul_of_nonneg_left hFall_k hδ_nn))
    have hp_r : (p : ℝ) ≤ (m' : ℝ) * (G.makespan : ℝ) := by exact_mod_cast hp_le_m'ms
    calc (p : ℝ) * D ≤ ((m' : ℝ) * (G.makespan : ℝ)) * D :=
          mul_le_mul_of_nonneg_right hp_r hD_pos.le
      _ = (m' : ℝ) * (D * (G.makespan : ℝ)) := by ring
      _ ≤ (m' : ℝ) * (δ * (k : ℝ)) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = δ * (m' : ℝ) * (k : ℝ) := by ring
  -- Bound R3 (from `Flayer hstar`): `hstar * m' * D ≤ δ * (k + hstar * (m' - 1))`.
  have hR3 : (hstar : ℝ) * (m' : ℝ) * D ≤ δ * ((k : ℝ) + (hstar : ℝ) * ((m' : ℝ) - 1)) := by
    have hFh_ne : (Flayer hstar).subset.Nonempty := hFlayer_ne hstar hhstar_ge1
    have hFh_ms_pos : 0 < (Flayer hstar).makespan := (Flayer hstar).makespan_pos hFh_ne
    have hcov_sub : familyCoverage sets G.subset R ⊆
        familyCoverage sets (Flayer hstar).subset R := by
      intro u hu
      rw [mem_familyCoverage] at hu ⊢
      rcases hu with ⟨⟨s, hs, hus⟩, huR⟩
      exact ⟨⟨s, hG_sub_layer hs, hus⟩, huR⟩
    have hcov_le : ((familyCoverage sets G.subset R).card : ℝ) ≤
        ((familyCoverage sets (Flayer hstar).subset R).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hcov_sub)
    have hFh_le : ((familyCoverage sets (Flayer hstar).subset R).card : ℝ) ≤
        δ * ((Flayer hstar).makespan : ℝ) := by
      have h1 : (Flayer hstar).density sets R ≤ δ :=
        hFbest_ge_layer hstar (Finset.mem_Icc.mpr ⟨hhstar_ge1, hhstar_le_k⟩)
      dsimp only [PrecAssignment.density] at h1
      exact (div_le_iff₀ (Nat.cast_pos.mpr hFh_ms_pos)).mp h1
    have hG_cov_eq : ((familyCoverage sets G.subset R).card : ℝ) = D * (G.makespan : ℝ) := by
      dsimp only [D, PrecAssignment.density]
      exact (div_mul_cancel₀ _ (Nat.cast_pos.mpr hG_ms_pos).ne').symm
    have hms_r : (m' : ℝ) * ((Flayer hstar).makespan : ℝ) ≤
        (k : ℝ) + (hstar : ℝ) * ((m' : ℝ) - 1) := by
      have hnat := hFlayer_ms hstar
      have hcast : ((m' * (Flayer hstar).makespan : ℕ) : ℝ) ≤
          ((k + hstar * (m' - 1) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hm'_pos, Nat.cast_one] at hcast
      exact hcast
    have hhstar_r : (hstar : ℝ) ≤ (G.makespan : ℝ) := by exact_mod_cast hhstar_le_ms
    calc (hstar : ℝ) * (m' : ℝ) * D
        ≤ (G.makespan : ℝ) * (m' : ℝ) * D := by
          have : 0 ≤ (m' : ℝ) * D := by positivity
          nlinarith
      _ = (m' : ℝ) * (D * (G.makespan : ℝ)) := by ring
      _ ≤ (m' : ℝ) * (δ * ((Flayer hstar).makespan : ℝ)) :=
          mul_le_mul_of_nonneg_left (hG_cov_eq ▸ hcov_le.trans hFh_le) (Nat.cast_nonneg _)
      _ = δ * ((m' : ℝ) * ((Flayer hstar).makespan : ℝ)) := by ring
      _ ≤ δ * ((k : ℝ) + (hstar : ℝ) * ((m' : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hms_r hδ_nn
  -- Coverage subadditivity across `Fpred s` for `s ∈ G.subset`.
  have hcov_sum_pred : ((familyCoverage sets G.subset R).card : ℝ) ≤
      ∑ s ∈ G.subset, δ * ((Fpred s).makespan : ℝ) := by
    have hsub_bi : familyCoverage sets G.subset R ⊆
        G.subset.biUnion fun s ↦ familyCoverage sets (Fpred s).subset R := by
      intro u hu
      rw [mem_familyCoverage] at hu
      rcases hu with ⟨⟨s, hs, hus⟩, huR⟩
      refine Finset.mem_biUnion.mpr ⟨s, hs, ?_⟩
      rw [mem_familyCoverage, hFpred_sub s]
      exact ⟨⟨s, mem_predClosure_self (G.subset_avail hs), hus⟩, huR⟩
    have hcard_le : ((familyCoverage sets G.subset R).card : ℝ) ≤
        ∑ s ∈ G.subset, ((familyCoverage sets (Fpred s).subset R).card : ℝ) := by
      have h1 : (familyCoverage sets G.subset R).card ≤
          ∑ s ∈ G.subset, (familyCoverage sets (Fpred s).subset R).card :=
        (Finset.card_le_card hsub_bi).trans Finset.card_biUnion_le
      exact_mod_cast h1
    refine hcard_le.trans (Finset.sum_le_sum fun s hs ↦ ?_)
    have hFs_ms_pos : 0 < (Fpred s).makespan :=
      (Fpred s).makespan_pos (hFpred_ne s (G.subset_avail hs))
    have h1 : (Fpred s).density sets R ≤ δ := hFbest_ge_pred s (G.subset_avail hs)
    dsimp only [PrecAssignment.density] at h1
    exact (div_le_iff₀ (Nat.cast_pos.mpr hFs_ms_pos)).mp h1
  -- Introduce `x = k ^ (1/3) ≥ 1` with `x ^ 3 = k` and `x ^ 2 = k ^ (2/3)`.
  set x : ℝ := (k : ℝ) ^ ((1 : ℝ) / 3)
  have hx_ge1 : 1 ≤ x := Real.one_le_rpow (by exact_mod_cast hk_pos) (by norm_num)
  have hx3 : x ^ 3 = (k : ℝ) := by
    dsimp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk_rpos.le]
    norm_num
  have hx2 : x ^ 2 = (k : ℝ) ^ ((2 : ℝ) / 3) := by
    dsimp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk_rpos.le]
    norm_num
  -- Prove `(1 / x ^ 2) * D ≤ δ` by contradiction across the 4 cases (`m' = 1`, `h* = 1, 2, ≥ 3`).
  rw [← hx2, one_div, inv_mul_le_iff₀ (by positivity)]
  by_contra hlt
  push Not at hlt
  -- Now `hlt : δ * x ^ 2 < D`.
  have hP_card_le : ∀ s ∈ G.subset, (predClosure avail prec s).card ≤ p := fun s hs ↦
    Finset.card_le_card (predClosure_subset_of_prec_closed G.prec_closed hs)
  have hG_cov_eq : ((familyCoverage sets G.subset R).card : ℝ) = D * (G.makespan : ℝ) := by
    dsimp only [D, PrecAssignment.density]
    exact (div_mul_cancel₀ _ (Nat.cast_pos.mpr hG_ms_pos).ne').symm
  by_cases hm'1 : m' = 1
  · -- Case 1: `m' = 1`.
    have hFs_le : ∀ s ∈ G.subset, (Fpred s).makespan ≤ G.makespan := fun s hs ↦ by
      have h1 := hFpred_ms s
      rw [hm'1, one_mul, Nat.sub_self, zero_mul, add_zero] at h1
      have h2 : p ≤ G.makespan := by simpa [hm'1] using hp_le_m'ms
      exact h1.trans ((hP_card_le s hs).trans h2)
    have hD_le : D ≤ δ * (p : ℝ) := by
      have h1 : D * (G.makespan : ℝ) ≤ (δ * (p : ℝ)) * (G.makespan : ℝ) := by
        rw [← hG_cov_eq]
        refine hcov_sum_pred.trans ?_
        calc ∑ s ∈ G.subset, δ * ((Fpred s).makespan : ℝ)
            ≤ ∑ _s ∈ G.subset, δ * (G.makespan : ℝ) :=
              Finset.sum_le_sum fun s hs ↦
                mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hFs_le s hs)) hδ_nn
          _ = (δ * (p : ℝ)) * (G.makespan : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
      exact le_of_mul_le_mul_right h1 (Nat.cast_pos.mpr hG_ms_pos)
    have hR2' : (p : ℝ) * D ≤ δ * x ^ 3 := by rw [hx3]; simpa [hm'1] using hR2
    exact pcdst_alg_case1 hδ_pos hD_pos (Nat.cast_pos.mpr hp_pos) hx_ge1 hD_le hR2' hlt
  · -- Now `m' ≥ 2`.
    have hm'_ge2 : 2 ≤ m' := by omega
    by_cases hh1 : hstar = 1
    · -- Case 2: `hstar = 1`.
      have hFs_le1 : ∀ s ∈ G.subset, (Fpred s).makespan ≤ 1 := fun s hs ↦ by
        have hd1 : dagDepth avail prec hwf s = 1 := by
          have h1 := one_le_dagDepth avail prec hwf s
          have h2 := hsMax_max s hs
          omega
        have hsing : predClosure avail prec s = {s} :=
          predClosure_eq_singleton_of_depth_one (G.subset_avail hs) hd1
        have h1 := hFpred_ms s
        rw [hsing, Finset.card_singleton, hd1, mul_one] at h1
        have : m' * (Fpred s).makespan ≤ m' * 1 := by omega
        exact Nat.le_of_mul_le_mul_left this hm'_pos
      have hD_le : D ≤ δ * (m' : ℝ) := by
        have h1 : D * (G.makespan : ℝ) ≤ (δ * (m' : ℝ)) * (G.makespan : ℝ) := by
          rw [← hG_cov_eq]
          refine hcov_sum_pred.trans ?_
          have hp_r : (p : ℝ) ≤ (m' : ℝ) * (G.makespan : ℝ) := by exact_mod_cast hp_le_m'ms
          calc ∑ s ∈ G.subset, δ * ((Fpred s).makespan : ℝ)
              ≤ ∑ _s ∈ G.subset, δ * 1 :=
                Finset.sum_le_sum fun s hs ↦
                  mul_le_mul_of_nonneg_left (by exact_mod_cast hFs_le1 s hs) hδ_nn
            _ = (p : ℝ) * δ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            _ ≤ ((m' : ℝ) * (G.makespan : ℝ)) * δ := mul_le_mul_of_nonneg_right hp_r hδ_nn
            _ = (δ * (m' : ℝ)) * (G.makespan : ℝ) := by ring
        exact le_of_mul_le_mul_right h1 (Nat.cast_pos.mpr hG_ms_pos)
      have hR3' : (m' : ℝ) * D ≤ δ * ((k : ℝ) + (m' : ℝ) - 1) := by
        have h := hR3
        rw [hh1, Nat.cast_one, one_mul, one_mul] at h
        linarith
      exact pcdst_alg_case2 hm'_ge2 hm'_le_k hδ_pos hx_ge1 hx3 hD_le hR3' hlt
    · by_cases hh2 : hstar = 2
      · -- Case 3: `hstar = 2`.
        have hG_ms_ge2 : 2 ≤ G.makespan := by omega
        have hFs_le : ∀ s ∈ G.subset, 2 * (Fpred s).makespan ≤ 3 * G.makespan := fun s hs ↦ by
          have hd_le2 : dagDepth avail prec hwf s ≤ 2 := by
            have := hsMax_max s hs; omega
          have h1 := hFpred_ms s
          have h2 : (predClosure avail prec s).card ≤ m' * G.makespan :=
            (hP_card_le s hs).trans hp_le_m'ms
          have h3 : (m' - 1) * dagDepth avail prec hwf s ≤ (m' - 1) * 2 :=
            Nat.mul_le_mul_left (m' - 1) hd_le2
          have h4 : m' * (Fpred s).makespan < m' * (G.makespan + 2) := by
            have hlt : m' * G.makespan + (m' - 1) * 2 < m' * (G.makespan + 2) := by
              rw [Nat.mul_add]; omega
            exact lt_of_le_of_lt (h1.trans (Nat.add_le_add h2 h3)) hlt
          have h5 : (Fpred s).makespan < G.makespan + 2 := Nat.lt_of_mul_lt_mul_left h4
          omega
        have hD_le : 2 * D ≤ 3 * δ * (p : ℝ) := by
          have h1 : (2 * D) * (G.makespan : ℝ) ≤ (3 * δ * (p : ℝ)) * (G.makespan : ℝ) := by
            rw [mul_assoc, ← hG_cov_eq]
            have hsum2 : 2 * ((familyCoverage sets G.subset R).card : ℝ) ≤
                ∑ s ∈ G.subset, δ * (2 * ((Fpred s).makespan : ℝ)) := by
              have := mul_le_mul_of_nonneg_left hcov_sum_pred (show (0 : ℝ) ≤ 2 by norm_num)
              rw [Finset.mul_sum] at this
              refine this.trans_eq (Finset.sum_congr rfl fun _ _ ↦ by ring)
            refine hsum2.trans ?_
            calc ∑ s ∈ G.subset, δ * (2 * ((Fpred s).makespan : ℝ))
                ≤ ∑ _s ∈ G.subset, δ * (3 * (G.makespan : ℝ)) :=
                  Finset.sum_le_sum fun s hs ↦
                    mul_le_mul_of_nonneg_left (by exact_mod_cast hFs_le s hs) hδ_nn
              _ = (3 * δ * (p : ℝ)) * (G.makespan : ℝ) := by
                  rw [Finset.sum_const, nsmul_eq_mul]; ring
          exact le_of_mul_le_mul_right h1 (Nat.cast_pos.mpr hG_ms_pos)
        have hR2' : (p : ℝ) * D ≤ δ * (m' : ℝ) * x ^ 3 := by rw [hx3]; exact hR2
        have hR3' : 2 * (m' : ℝ) * D ≤ δ * (x ^ 3 + 2 * ((m' : ℝ) - 1)) := by
          rw [hx3]; simpa [hh2] using hR3
        exact pcdst_alg_case3 hδ_pos hD_pos (Nat.cast_pos.mpr hp_pos) (Nat.cast_pos.mpr hm'_pos)
          hx_ge1 hD_le hR2' hR3' hlt
      · -- Case 4: `hstar ≥ 3`.
        have hhstar_ge3 : 3 ≤ hstar := by omega
        have hFs_le : ∀ s ∈ G.subset, (Fpred s).makespan ≤ 2 * G.makespan := fun s hs ↦ by
          have hd_le : dagDepth avail prec hwf s ≤ G.makespan :=
            (hsMax_max s hs).trans hhstar_le_ms
          have h1 := hFpred_ms s
          have h2 : (predClosure avail prec s).card ≤ m' * G.makespan :=
            (hP_card_le s hs).trans hp_le_m'ms
          have h3 : (m' - 1) * dagDepth avail prec hwf s ≤ (m' - 1) * G.makespan :=
            Nat.mul_le_mul_left (m' - 1) hd_le
          have h4 : m' * (Fpred s).makespan ≤ m' * (2 * G.makespan) := by
            have : m' * G.makespan + (m' - 1) * G.makespan ≤ m' * (2 * G.makespan) := by
              rw [← Nat.add_mul]
              have : m' + (m' - 1) ≤ m' * 2 := by omega
              calc (m' + (m' - 1)) * G.makespan ≤ (m' * 2) * G.makespan :=
                    Nat.mul_le_mul_right G.makespan this
                _ = m' * (2 * G.makespan) := Nat.mul_assoc _ _ _
            exact h1.trans ((Nat.add_le_add h2 h3).trans this)
          exact Nat.le_of_mul_le_mul_left h4 hm'_pos
        have hD_le : D ≤ 2 * δ * (p : ℝ) := by
          have h1 : D * (G.makespan : ℝ) ≤ (2 * δ * (p : ℝ)) * (G.makespan : ℝ) := by
            rw [← hG_cov_eq]
            refine hcov_sum_pred.trans ?_
            calc ∑ s ∈ G.subset, δ * ((Fpred s).makespan : ℝ)
                ≤ ∑ _s ∈ G.subset, δ * (2 * (G.makespan : ℝ)) :=
                  Finset.sum_le_sum fun s hs ↦
                    mul_le_mul_of_nonneg_left (by exact_mod_cast hFs_le s hs) hδ_nn
              _ = (2 * δ * (p : ℝ)) * (G.makespan : ℝ) := by
                  rw [Finset.sum_const, nsmul_eq_mul]; ring
          exact le_of_mul_le_mul_right h1 (Nat.cast_pos.mpr hG_ms_pos)
        have hR2' : (p : ℝ) * D ≤ δ * (m' : ℝ) * x ^ 3 := by rw [hx3]; exact hR2
        have hR3' : (hstar : ℝ) * (m' : ℝ) * D ≤ δ * (x ^ 3 + (hstar : ℝ) * ((m' : ℝ) - 1)) := by
          rw [hx3]; exact hR3
        exact pcdst_alg_case4 hδ_pos hD_pos (Nat.cast_pos.mpr hp_pos) (Nat.cast_pos.mpr hm'_pos)
          (by exact_mod_cast hhstar_ge3) hx_ge1 hD_le hR2' hR3' hlt


/-- Helper: `F` chosen by `theorem_pcdst_approx` always covers at least one element of `rem`
whenever `rem` is nonempty and covered by `avail`. -/
theorem pcdst_chosen_covers_nonempty {m : ℕ} (hm : 0 < m) {prec : S → S → Prop}
    {hwf : WellFounded prec} {sets : S → Finset U} {rem : Finset U} {avail : Finset S}
    (hrem : rem.Nonempty) (hcov : ∀ u ∈ rem, ∃ s ∈ avail, u ∈ sets s)
    {F : PrecAssignment S m prec avail}
    (happrox : ∀ G : PrecAssignment S m prec avail, G.subset.Nonempty →
      (1 / ((avail.card : ℝ) ^ ((2 : ℝ) / 3))) * G.density sets rem ≤ F.density sets rem) :
    (familyCoverage sets F.subset rem).Nonempty := by
  classical
  obtain ⟨u₀, hu₀⟩ := hrem
  obtain ⟨s₀, hs₀, hu₀s⟩ := hcov u₀ hu₀
  obtain ⟨G, hG_sub, -⟩ := exists_predClosure_precAssignment m 1 one_pos hm prec hwf avail s₀
  have hG_ne : G.subset.Nonempty := ⟨s₀, hG_sub.symm ▸ mem_predClosure_self hs₀⟩
  have hG_cov : u₀ ∈ familyCoverage sets G.subset rem := by
    rw [mem_familyCoverage, hG_sub]
    exact ⟨⟨s₀, mem_predClosure_self hs₀, hu₀s⟩, hu₀⟩
  have hG_dens_pos : 0 < G.density sets rem := by
    dsimp only [PrecAssignment.density]
    exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨u₀, hG_cov⟩))
      (Nat.cast_pos.mpr (G.makespan_pos hG_ne))
  have hav_pos : 0 < avail.card := Finset.card_pos.mpr ⟨s₀, hs₀⟩
  have hF_dens_pos : 0 < F.density sets rem := by
    have h1 := happrox G hG_ne
    have hc : 0 < (1 / ((avail.card : ℝ) ^ ((2 : ℝ) / 3))) := by
      have : (0 : ℝ) < (avail.card : ℝ) := Nat.cast_pos.mpr hav_pos
      positivity
    exact lt_of_lt_of_le (mul_pos hc hG_dens_pos) h1
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  dsimp only [PrecAssignment.density] at hF_dens_pos
  rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div] at hF_dens_pos
  exact lt_irrefl 0 hF_dens_pos


end Theorem61

end Papers.arxiv_2604_11388
