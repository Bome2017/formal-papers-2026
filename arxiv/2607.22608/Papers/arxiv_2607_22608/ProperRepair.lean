module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yushan Li, "Learnable Predictions Need Not
   Be Actionable: Proper Repair Dimension for Online Buying", arXiv:2607.22608,
   https://arxiv.org/abs/2607.22608. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.Halving
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset

/-!
# Proper Repair Dimension (Section 2 of `arXiv:2607.22608`)

This module formalizes Section 2 (`sec:prd`) of Yushan Li, *Learnable Predictions Need Not Be
Actionable: Proper Repair Dimension for Online Buying* (`arXiv:2607.22608`).

## Main definitions

* `Papers.arxiv_2607_22608.restrict`: one-step version-space restriction `V_{x, b}`.
* `Papers.arxiv_2607_22608.legalEliminations`: the set `E(V, h)` of nonempty one-step
  restrictions eliminating `h`.
* `Papers.arxiv_2607_22608.repairDim`: the dynamic-programming state value `D(V)`.
* `Papers.arxiv_2607_22608.pairRepairDim`: the pair value `D(V, h)`.
* `Papers.arxiv_2607_22608.prd`: the proper repair dimension `PRD(H) = D(H)`.
* `Papers.arxiv_2607_22608.ProperRepairStrategy`: deterministic proper repair strategies
  maintaining a live hypothesis in the current version space along realizable prefixes.
* `Papers.arxiv_2607_22608.bellmanStrategy`: the optimal Bellman proper repair strategy.
* `Papers.arxiv_2607_22608.optimalRepairCount`: the optimal deterministic worst-case repair
  count over realizable labeled sequences.

## Main results

* `Papers.arxiv_2607_22608.consistent_subset`,
  `Papers.arxiv_2607_22608.consistent_nonempty_iff_realizable`: bridges between finite
  version spaces (`Cslib`'s `consistent`) and realizability (`Cslib`'s `Realizable`).
* `Papers.arxiv_2607_22608.repairDim_restrict_le`: Lemma 2.3 (`lem:restriction`), restriction
  monotonicity `D(V_{x, b}) ≤ D(V)`.
* `Papers.arxiv_2607_22608.pairRepairDim_restrict_self_le`: Lemma 2.4 (`lem:pair-monotone`),
  pair monotonicity `D(V_{x, h(x)}, h) ≤ D(V, h)`.
* `Papers.arxiv_2607_22608.exact_proper_repair_characterization`: Theorem 2.5 (`thm:exact-prd`),
  `optimalRepairCount H = prd H`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2607_22608

open Cslib.MachineLearning.OnlineLearning.MistakeBound
  (consistent consistent_nil consistent_append_singleton coe_consistent
   versionSpace Realizable realizable_iff)

universe u
variable {X : Type u}

/-! ### Version-space restrictions -/

/-- The one-step version-space restriction `V_{x, b} = {g ∈ V | g x = b}`. -/
def restrict (V : Finset (X → Bool)) (x : X) (b : Bool) : Finset (X → Bool) :=
  V.filter fun g => g x = b

/-- Membership in a one-step restriction `V_{x, b}`. -/
theorem mem_restrict {V : Finset (X → Bool)} {x : X} {b : Bool} {g : X → Bool} :
    g ∈ restrict V x b ↔ g ∈ V ∧ g x = b :=
  Finset.mem_filter

/-- Every one-step restriction is a subset of the original version space. -/
theorem restrict_subset (V : Finset (X → Bool)) (x : X) (b : Bool) :
    restrict V x b ⊆ V :=
  Finset.filter_subset _ V

/-- One-step restriction is monotone in the version space. -/
@[gcongr]
theorem restrict_mono {V W : Finset (X → Bool)} (hVW : V ⊆ W) (x : X) (b : Bool) :
    restrict V x b ⊆ restrict W x b :=
  Finset.filter_subset_filter _ hVW

/-- One-step restrictions commute. -/
theorem restrict_comm (V : Finset (X → Bool)) (x y : X) (b c : Bool) :
    restrict (restrict V x b) y c = restrict (restrict V y c) x b := by
  ext g
  simp only [mem_restrict]
  tauto

/-- Restricting the empty version space yields the empty version space. -/
@[simp]
theorem restrict_empty (x : X) (b : Bool) : restrict (∅ : Finset (X → Bool)) x b = ∅ :=
  Finset.filter_empty _

/-- One-step restriction agrees with `Cslib`'s `consistent` on a singleton list. -/
theorem restrict_eq_consistent_singleton (V : Finset (X → Bool)) (x : X) (b : Bool) :
    restrict V x b = consistent V [(x, b)] := by
  ext g
  simp [restrict, consistent]

/-- Coercion of `restrict V x b` to a `Set` matches `Cslib`'s `versionSpace`. -/
theorem coe_restrict (V : Finset (X → Bool)) (x : X) (b : Bool) :
    (restrict V x b : Set (X → Bool)) = versionSpace (V : Set (X → Bool)) [(x, b)] := by
  rw [restrict_eq_consistent_singleton, coe_consistent]

/-- Sequential restriction along a list equals `consistent V S`. -/
theorem consistent_cons_eq (V : Finset (X → Bool)) (p : X × Bool) (S : List (X × Bool)) :
    consistent V (p :: S) = consistent (restrict V p.1 p.2) S := by
  ext g
  simp only [consistent, restrict, Finset.mem_filter, List.mem_cons]
  exact ⟨fun ⟨hg, hall⟩ => ⟨⟨hg, hall p (.inl rfl)⟩, fun q hq => hall q (.inr hq)⟩,
    fun ⟨⟨hg, hp⟩, hall⟩ => ⟨hg, fun q hq => hq.elim (fun h => h ▸ hp) (hall q)⟩⟩

/-- Appending a list of examples composes `consistent`. -/
theorem consistent_append (V : Finset (X → Bool)) (S T : List (X × Bool)) :
    consistent V (S ++ T) = consistent (consistent V S) T := by
  ext g
  simp only [consistent, Finset.mem_filter, List.mem_append]
  exact ⟨fun ⟨hg, hall⟩ => ⟨⟨hg, fun p hp => hall p (.inl hp)⟩, fun p hp => hall p (.inr hp)⟩,
    fun ⟨⟨hg, hS⟩, hT⟩ => ⟨hg, fun p hp => hp.elim (hS p) (hT p)⟩⟩

/-- `consistent V S` is a subset of `V`. -/
theorem consistent_subset (V : Finset (X → Bool)) (S : List (X × Bool)) :
    consistent V S ⊆ V :=
  Finset.filter_subset _ V

/-- `consistent V (S ++ [(x, b)])` equals `restrict (consistent V S) x b`. -/
theorem consistent_append_singleton_eq_restrict (V : Finset (X → Bool)) (S : List (X × Bool))
    (x : X) (b : Bool) :
    consistent V (S ++ [(x, b)]) = restrict (consistent V S) x b :=
  consistent_append_singleton V S x b

/-- `consistent` commutes with a one-step restriction. -/
theorem consistent_restrict_comm (V : Finset (X → Bool)) (S : List (X × Bool))
    (x : X) (b : Bool) :
    restrict (consistent V S) x b = consistent (restrict V x b) S := by
  ext g
  simp only [restrict, consistent, Finset.mem_filter]
  tauto

/-- Nonemptiness of `consistent V S` is equivalent to `Cslib`'s `Realizable`. -/
theorem consistent_nonempty_iff_realizable (V : Finset (X → Bool)) (S : List (X × Bool)) :
    (consistent V S).Nonempty ↔ Realizable (V : Set (X → Bool)) S := by
  rw [Realizable, ← coe_consistent, Finset.coe_nonempty]

/-- If `S ++ T` is realizable from `V`, then its prefix `S` is realizable from `V`. -/
theorem consistent_nonempty_of_append {V : Finset (X → Bool)} {S T : List (X × Bool)}
    (h : (consistent V (S ++ T)).Nonempty) : (consistent V S).Nonempty := by
  rw [consistent_append] at h
  exact h.mono (consistent_subset _ _)

/-- Every prefix `S.take k` of a realizable sequence `S` has a nonempty version space. -/
theorem consistent_take_nonempty {V : Finset (X → Bool)} {S : List (X × Bool)}
    (h : (consistent V S).Nonempty) (k : ℕ) : (consistent V (S.take k)).Nonempty := by
  have hS : S.take k ++ S.drop k = S := List.take_append_drop k S
  rw [← hS] at h
  exact consistent_nonempty_of_append h

/-! ### Legal eliminations and proper repair dimension -/

/-- The finite set `E(V, h)` of legal eliminations of `h` from `V`: all nonempty proper
restrictions `V_{x, b}` with `h x ≠ b`. When `h ∈ V`, every nonempty `V_{x, b}` with `h x ≠ b`
is automatically a strict subset of `V`. -/
noncomputable def legalEliminations (V : Finset (X → Bool)) (h : X → Bool) :
    Finset (Finset (X → Bool)) := by
  classical
  exact V.ssubsets.filter fun W => W.Nonempty ∧ ∃ x b, h x ≠ b ∧ W = restrict V x b

/-- Every element of `legalEliminations V h` is a strict subset of `V`. -/
theorem ssubset_of_mem_legalEliminations {V W : Finset (X → Bool)} {h : X → Bool}
    (hW : W ∈ legalEliminations V h) : W ⊂ V := by
  classical
  simp only [legalEliminations, Finset.mem_filter, Finset.mem_ssubsets] at hW
  exact hW.1

/-- Every element of `legalEliminations V h` has strictly smaller cardinality than `V`. -/
theorem card_lt_of_mem_legalEliminations {V W : Finset (X → Bool)} {h : X → Bool}
    (hW : W ∈ legalEliminations V h) : W.card < V.card :=
  Finset.card_lt_card (ssubset_of_mem_legalEliminations hW)

/-- Every element of `legalEliminations V h` is nonempty. -/
theorem nonempty_of_mem_legalEliminations {V W : Finset (X → Bool)} {h : X → Bool}
    (hW : W ∈ legalEliminations V h) : W.Nonempty := by
  classical
  simp only [legalEliminations, Finset.mem_filter] at hW
  exact hW.2.1

/-- Characterization of `legalEliminations V h` for a live hypothesis `h ∈ V` (Definition 2.2). -/
theorem mem_legalEliminations_iff {V W : Finset (X → Bool)} {h : X → Bool} (hh : h ∈ V) :
    W ∈ legalEliminations V h ↔ W.Nonempty ∧ ∃ x b, h x ≠ b ∧ W = restrict V x b := by
  classical
  simp only [legalEliminations, Finset.mem_filter, Finset.mem_ssubsets, and_iff_right_iff_imp]
  rintro ⟨_, x, b, hne, rfl⟩
  refine Finset.ssubset_iff_subset_ne.mpr ⟨restrict_subset V x b, ?_⟩
  intro heq
  have hmem : h ∈ restrict V x b := heq.symm ▸ hh
  exact hne (mem_restrict.mp hmem).2

/-- A nonempty restriction `V_{x, b}` with `h x ≠ b` belongs to `legalEliminations V h` when
`h ∈ V`. -/
theorem restrict_mem_legalEliminations {V : Finset (X → Bool)} {h : X → Bool} {x : X} {b : Bool}
    (hh : h ∈ V) (hne : h x ≠ b) (hW : (restrict V x b).Nonempty) :
    restrict V x b ∈ legalEliminations V h :=
  (mem_legalEliminations_iff hh).mpr ⟨hW, x, b, hne, rfl⟩

/-- Every legal elimination of `h ∈ V` does not contain `h`. -/
theorem not_mem_of_mem_legalEliminations {V W : Finset (X → Bool)} {h : X → Bool}
    (hW : W ∈ legalEliminations V h) : h ∉ W := by
  classical
  simp only [legalEliminations, Finset.mem_filter] at hW
  obtain ⟨_, _, x, b, hne, rfl⟩ := hW
  intro hhW
  exact hne (mem_restrict.mp hhW).2

/-- For a singleton version space, `legalEliminations` is empty. -/
theorem legalEliminations_eq_empty_of_card_le_one {V : Finset (X → Bool)} {h : X → Bool}
    (hcard : V.card ≤ 1) : legalEliminations V h = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun W hW => ?_
  have hlt := card_lt_of_mem_legalEliminations hW
  have hpos := (nonempty_of_mem_legalEliminations hW).card_pos
  omega

/-- The dynamic-programming state value `D(V)` for a finite binary version space `V`
(Definition 2.2): `D(V) = min_{h ∈ V} D(V, h)`, where
`D(V, h) = max_{W ∈ E(V, h)} (1 + D(W))` (or `0` when `E(V, h) = ∅`). For empty `V`, `D(∅) = 0`. -/
noncomputable def repairDim (V : Finset (X → Bool)) : ℕ :=
  if hV : V.Nonempty then
    (V.attach.image fun h =>
      (legalEliminations V h.1).attach.sup fun W => 1 + repairDim W.1).min' (by
        obtain ⟨h, hh⟩ := hV
        exact ⟨_, Finset.mem_image.mpr ⟨⟨h, hh⟩, Finset.mem_attach _ _, rfl⟩⟩)
  else 0
termination_by V.card
decreasing_by
  all_goals exact card_lt_of_mem_legalEliminations W.2

/-- The pair-level proper repair value `D(V, h)` (Definition 2.2): `0` if `E(V, h) = ∅`, and
`max_{W ∈ E(V, h)} (1 + D(W))` otherwise. -/
noncomputable def pairRepairDim (V : Finset (X → Bool)) (h : X → Bool) : ℕ :=
  (legalEliminations V h).sup fun W => 1 + repairDim W

/-- The proper repair dimension `PRD(H) = D(H)` of a finite binary concept class `H`
(Definition 2.2). -/
noncomputable def prd (H : Finset (X → Bool)) : ℕ :=
  repairDim H

/-- `prd H` is definitionally `repairDim H`. -/
theorem prd_eq_repairDim (H : Finset (X → Bool)) : prd H = repairDim H := by
  rfl

/-- Unfolding equation for `repairDim V` on a nonempty version space: `D(V) = min_{h ∈ V} D(V, h)`.
-/
theorem repairDim_eq_min' {V : Finset (X → Bool)} (hV : V.Nonempty) :
    repairDim V = (V.image (pairRepairDim V)).min' (hV.image _) := by
  rw [repairDim, dite_eq_left hV]
  congr 1
  ext n
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, pairRepairDim]
  constructor
  · rintro ⟨h, hh, rfl⟩
    refine ⟨h, hh, ?_⟩
    exact (Finset.sup_attach (legalEliminations V h) (fun W => 1 + repairDim W)).symm
  · rintro ⟨h, hh, rfl⟩
    refine ⟨h, hh, ?_⟩
    exact Finset.sup_attach (legalEliminations V h) (fun W => 1 + repairDim W)

/-- `repairDim ∅ = 0`. -/
@[simp]
theorem repairDim_empty : repairDim (∅ : Finset (X → Bool)) = 0 := by
  rw [repairDim, dite_eq_right Finset.not_nonempty_empty]

/-- If `E(V, h) = ∅`, then `D(V, h) = 0`. -/
theorem pairRepairDim_eq_zero_of_empty {V : Finset (X → Bool)} {h : X → Bool}
    (hE : legalEliminations V h = ∅) : pairRepairDim V h = 0 := by
  simp [pairRepairDim, hE]

/-- For any legal elimination `W ∈ E(V, h)`, `1 + D(W) ≤ D(V, h)`. -/
theorem succ_repairDim_le_pairRepairDim {V W : Finset (X → Bool)} {h : X → Bool}
    (hW : W ∈ legalEliminations V h) : 1 + repairDim W ≤ pairRepairDim V h :=
  Finset.le_sup (f := fun U => 1 + repairDim U) hW

/-- Upper-bound characterization of `D(V, h)`. -/
theorem pairRepairDim_le_iff {V : Finset (X → Bool)} {h : X → Bool} {k : ℕ} :
    pairRepairDim V h ≤ k ↔ ∀ W ∈ legalEliminations V h, 1 + repairDim W ≤ k :=
  Finset.sup_le_iff

/-- When `E(V, h)` is nonempty, `D(V, h)` is attained by some `W ∈ E(V, h)`. -/
theorem exists_mem_legalEliminations_eq {V : Finset (X → Bool)} {h : X → Bool}
    (hE : (legalEliminations V h).Nonempty) :
    ∃ W ∈ legalEliminations V h, pairRepairDim V h = 1 + repairDim W := by
  obtain ⟨W, hW, hmax⟩ := Finset.exists_mem_eq_sup (legalEliminations V h) hE
    (fun U => 1 + repairDim U)
  exact ⟨W, hW, hmax⟩

/-- For every `h ∈ V`, `D(V) ≤ D(V, h)`. -/
theorem repairDim_le_pairRepairDim {V : Finset (X → Bool)} {h : X → Bool} (hh : h ∈ V) :
    repairDim V ≤ pairRepairDim V h := by
  rw [repairDim_eq_min' ⟨h, hh⟩]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hh)

/-- Lower-bound characterization of `D(V)` for nonempty `V`. -/
theorem le_repairDim_iff {V : Finset (X → Bool)} (hV : V.Nonempty) {k : ℕ} :
    k ≤ repairDim V ↔ ∀ h ∈ V, k ≤ pairRepairDim V h := by
  rw [repairDim_eq_min' hV, Finset.le_min'_iff]
  simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- On any nonempty version space `V`, there exists a Bellman minimizer `h ∈ V` attaining
`D(V) = D(V, h)`. -/
theorem exists_bellman_minimizer {V : Finset (X → Bool)} (hV : V.Nonempty) :
    ∃ h ∈ V, pairRepairDim V h = repairDim V := by
  have hmem : (V.image (pairRepairDim V)).min' (hV.image _) ∈ V.image (pairRepairDim V) :=
    Finset.min'_mem _ _
  obtain ⟨h, hh, heq⟩ := Finset.mem_image.mp hmem
  exact ⟨h, hh, heq.trans (repairDim_eq_min' hV).symm⟩

/-- On a version space of size at most `1`, `D(V) = 0`. -/
theorem repairDim_eq_zero_of_card_le_one {V : Finset (X → Bool)} (hcard : V.card ≤ 1) :
    repairDim V = 0 := by
  rcases V.eq_empty_or_nonempty with rfl | ⟨h, hh⟩
  · exact repairDim_empty
  · exact Nat.eq_zero_of_le_zero <|
      (repairDim_le_pairRepairDim hh).trans_eq
        (pairRepairDim_eq_zero_of_empty (legalEliminations_eq_empty_of_card_le_one hcard))

/-! ### Monotonicity lemmas (Lemmas 2.3 and 2.4) -/

/-- **Lemma 2.3 (Restriction monotonicity, `lem:restriction`)**: If `V` is nonempty and
`W = V_{x, b}` is a nonempty one-step restriction of `V`, then `D(W) ≤ D(V)`. -/
theorem repairDim_restrict_le {V : Finset (X → Bool)} {x : X} {b : Bool}
    (hW : (restrict V x b).Nonempty) :
    repairDim (restrict V x b) ≤ repairDim V := by
  -- Strong induction on `|V|`.
  induction hn : V.card using Nat.strong_induction_on generalizing V x b with
  | ind n ih =>
    have hV : V.Nonempty := hW.mono (restrict_subset V x b)
    obtain ⟨hstar, hhstar, hmin⟩ := exists_bellman_minimizer hV
    by_cases hxb : hstar x = b
    · -- Case 2: `hstar` survives in `W = V_{x, b}`.
      have hhstarW : hstar ∈ restrict V x b := mem_restrict.mpr ⟨hhstar, hxb⟩
      refine (repairDim_le_pairRepairDim hhstarW).trans ?_
      rw [← hmin, pairRepairDim_le_iff]
      intro Y hY
      obtain ⟨hYne, y, c, hne, rfl⟩ := (mem_legalEliminations_iff hhstarW).mp hY
      set U := restrict V y c
      have hYeq : restrict (restrict V x b) y c = restrict U x b :=
        restrict_comm V x y b c
      have hUne : U.Nonempty := by
        rw [hYeq] at hYne
        exact hYne.mono (restrict_subset U x b)
      have hUmem : U ∈ legalEliminations V hstar :=
        restrict_mem_legalEliminations hhstar hne hUne
      have hUcard : U.card < n := hn ▸ card_lt_of_mem_legalEliminations hUmem
      have hDY : repairDim (restrict U x b) ≤ repairDim U :=
        ih U.card hUcard (hYeq ▸ hYne) rfl
      rw [hYeq]
      exact (Nat.add_le_add_left hDY 1).trans (succ_repairDim_le_pairRepairDim hUmem)
    · -- Case 1: `hstar` is eliminated by `(x, b)`, so `W ∈ E(V, hstar)`.
      have hWmem : restrict V x b ∈ legalEliminations V hstar :=
        restrict_mem_legalEliminations hhstar hxb hW
      have hstep : 1 + repairDim (restrict V x b) ≤ pairRepairDim V hstar :=
        succ_repairDim_le_pairRepairDim hWmem
      omega

/-- Iterated restriction monotonicity along any realizable labeled list `S`. -/
theorem repairDim_consistent_le {V : Finset (X → Bool)} {S : List (X × Bool)}
    (hS : (consistent V S).Nonempty) :
    repairDim (consistent V S) ≤ repairDim V := by
  induction S generalizing V with
  | nil => rw [consistent_nil]
  | cons p S ih =>
    rw [consistent_cons_eq] at hS ⊢
    have hp : (restrict V p.1 p.2).Nonempty := hS.mono (consistent_subset _ _)
    exact (ih hS).trans (repairDim_restrict_le hp)

/-- **Lemma 2.4 (Pair monotonicity under surviving restrictions, `lem:pair-monotone`)**: If
`W = V_{x, h(x)}` keeps `h ∈ V` live, then `D(W, h) ≤ D(V, h)`. -/
theorem pairRepairDim_restrict_self_le {V : Finset (X → Bool)} {h : X → Bool}
    (hh : h ∈ V) (x : X) :
    pairRepairDim (restrict V x (h x)) h ≤ pairRepairDim V h := by
  have hhW : h ∈ restrict V x (h x) := mem_restrict.mpr ⟨hh, rfl⟩
  rw [pairRepairDim_le_iff]
  intro Y hY
  obtain ⟨hYne, y, c, hne, rfl⟩ := (mem_legalEliminations_iff hhW).mp hY
  set U := restrict V y c
  have hYeq : restrict (restrict V x (h x)) y c = restrict U x (h x) :=
    restrict_comm V x y (h x) c
  have hUne : U.Nonempty := by
    rw [hYeq] at hYne
    exact hYne.mono (restrict_subset U x (h x))
  have hUmem : U ∈ legalEliminations V h :=
    restrict_mem_legalEliminations hh hne hUne
  have hDY : repairDim (restrict U x (h x)) ≤ repairDim U :=
    repairDim_restrict_le (hYeq ▸ hYne)
  rw [hYeq]
  exact (Nat.add_le_add_left hDY 1).trans (succ_repairDim_le_pairRepairDim hUmem)

/-! ### Proper repair strategies and Bellman strategy (Definition 2.1 and Theorem 2.5) -/

/-- A deterministic proper repair strategy for a finite binary concept class `H` (Definition 2.1):
after every realizable prefix of labeled examples, it outputs a live hypothesis in the current
version space. -/
@[ext]
structure ProperRepairStrategy (H : Finset (X → Bool)) where
  /-- The live hypothesis maintained after observing labeled history `hist`. -/
  choose : List (X × Bool) → (X → Bool)
  /-- Properness: on every realizable history, `choose hist` lies in the current version space. -/
  mem_consistent : ∀ hist : List (X × Bool),
    (consistent H hist).Nonempty → choose hist ∈ consistent H hist

/-- Number of repairs made by `σ` along continuation `S` starting after history `hist`: a repair
occurs at step `p` when `σ.choose (hist ++ [p]) ≠ σ.choose hist`. -/
noncomputable def repairCountFrom {H : Finset (X → Bool)} (σ : ProperRepairStrategy H) :
    List (X × Bool) → List (X × Bool) → ℕ
  | _, [] => 0
  | hist, p :: rest =>
    (by classical exact if σ.choose (hist ++ [p]) = σ.choose hist then 0 else 1) +
      repairCountFrom σ (hist ++ [p]) rest

/-- Total number of repairs made by `σ` on a labeled sequence `S`, starting from `[]`. -/
noncomputable def repairCount {H : Finset (X → Bool)} (σ : ProperRepairStrategy H)
    (S : List (X × Bool)) : ℕ :=
  repairCountFrom σ [] S

/-- `repairCount` equals `repairCountFrom` starting from the empty history. -/
theorem repairCount_eq_repairCountFrom {H : Finset (X → Bool)} (σ : ProperRepairStrategy H)
    (S : List (X × Bool)) : repairCount σ S = repairCountFrom σ [] S := by
  rfl

/-- `repairCountFrom` on an empty continuation is `0`. -/
@[simp]
theorem repairCountFrom_nil {H : Finset (X → Bool)} (σ : ProperRepairStrategy H)
    (hist : List (X × Bool)) : repairCountFrom σ hist [] = 0 := by
  rfl

/-- `repairCount` on an empty sequence is `0`. -/
@[simp]
theorem repairCount_nil {H : Finset (X → Bool)} (σ : ProperRepairStrategy H) :
    repairCount σ [] = 0 := by
  rfl

/-- Additivity of `repairCountFrom` under list concatenation. -/
theorem repairCountFrom_append {H : Finset (X → Bool)} (σ : ProperRepairStrategy H)
    (hist S T : List (X × Bool)) :
    repairCountFrom σ hist (S ++ T) =
      repairCountFrom σ hist S + repairCountFrom σ (hist ++ S) T := by
  induction S generalizing hist with
  | nil => simp [repairCountFrom]
  | cons p S ih =>
    simp only [List.cons_append, repairCountFrom, ih, List.append_assoc, List.nil_append,
      Nat.add_assoc]

/-- One-step expansion of `repairCountFrom` when `σ` keeps its hypothesis. -/
theorem repairCountFrom_cons_of_eq {H : Finset (X → Bool)} (σ : ProperRepairStrategy H)
    (hist : List (X × Bool)) (p : X × Bool) (S : List (X × Bool))
    (heq : σ.choose (hist ++ [p]) = σ.choose hist) :
    repairCountFrom σ hist (p :: S) = repairCountFrom σ (hist ++ [p]) S := by
  classical
  simp [repairCountFrom, heq]

/-- One-step expansion of `repairCountFrom` when `σ` changes its hypothesis. -/
theorem repairCountFrom_cons_of_ne {H : Finset (X → Bool)} (σ : ProperRepairStrategy H)
    (hist : List (X × Bool)) (p : X × Bool) (S : List (X × Bool))
    (hne : σ.choose (hist ++ [p]) ≠ σ.choose hist) :
    repairCountFrom σ hist (p :: S) = 1 + repairCountFrom σ (hist ++ [p]) S := by
  classical
  simp [repairCountFrom, hne]

/-- The finite set of distinct live hypotheses activated by `σ` along continuation `S` starting
from `hist` (including the initial `σ.choose hist` at time `0`). -/
noncomputable def visitedHypothesesFrom {H : Finset (X → Bool)} (σ : ProperRepairStrategy H)
    (hist S : List (X × Bool)) : Finset (X → Bool) := by
  classical
  exact (Finset.range (S.length + 1)).image fun t => σ.choose (hist ++ S.take t)

/-- The finite set of distinct live hypotheses activated by `σ` along `S` from `[]`. -/
noncomputable def visitedHypotheses {H : Finset (X → Bool)} (σ : ProperRepairStrategy H)
    (S : List (X × Bool)) : Finset (X → Bool) :=
  visitedHypothesesFrom σ [] S

/-- `visitedHypotheses` equals `visitedHypothesesFrom` starting from the empty history. -/
theorem visitedHypotheses_eq_from {H : Finset (X → Bool)} (σ : ProperRepairStrategy H)
    (S : List (X × Bool)) : visitedHypotheses σ S = visitedHypothesesFrom σ [] S := by
  rfl

/-- Membership in `visitedHypothesesFrom`. -/
theorem mem_visitedHypothesesFrom {H : Finset (X → Bool)} (σ : ProperRepairStrategy H)
    (hist S : List (X × Bool)) {g : X → Bool} :
    g ∈ visitedHypothesesFrom σ hist S ↔
      ∃ t ≤ S.length, σ.choose (hist ++ S.take t) = g := by
  classical
  simp only [visitedHypothesesFrom, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]

/-- Every hypothesis visited along a realizable continuation from `hist` lies in
`consistent H hist`. -/
theorem visitedHypothesesFrom_subset_consistent {H : Finset (X → Bool)}
    (σ : ProperRepairStrategy H) {hist S : List (X × Bool)}
    (hS : (consistent H (hist ++ S)).Nonempty) :
    visitedHypothesesFrom σ hist S ⊆ consistent H hist := by
  intro g hg
  obtain ⟨t, _, rfl⟩ := (mem_visitedHypothesesFrom σ hist S).mp hg
  have hpref : (consistent H (hist ++ S.take t)).Nonempty := by
    have hsplit : hist ++ S = (hist ++ S.take t) ++ S.drop t := by
      rw [List.append_assoc, List.take_append_drop]
    rw [hsplit] at hS
    exact consistent_nonempty_of_append hS
  have hmem := σ.mem_consistent (hist ++ S.take t) hpref
  rw [consistent_append] at hmem
  exact consistent_subset _ _ hmem

/-- `visitedHypothesesFrom` on a cons list inserts `σ.choose hist` into the tail visited set. -/
theorem visitedHypothesesFrom_cons {H : Finset (X → Bool)} (σ : ProperRepairStrategy H)
    (hist : List (X × Bool)) (p : X × Bool) (S : List (X × Bool)) :
    visitedHypothesesFrom σ hist (p :: S) =
      by classical exact insert (σ.choose hist) (visitedHypothesesFrom σ (hist ++ [p]) S) := by
  classical
  ext g
  simp only [Finset.mem_insert, mem_visitedHypothesesFrom, List.length_cons]
  constructor
  · rintro ⟨t, ht, rfl⟩
    cases t with
    | zero => exact Or.inl (by simp)
    | succ t =>
      refine Or.inr ⟨t, by omega, ?_⟩
      simp [List.append_assoc]
  · rintro (rfl | ⟨t, ht, rfl⟩)
    · exact ⟨0, Nat.zero_le _, by simp⟩
    · refine ⟨t + 1, by omega, ?_⟩
      simp [List.append_assoc]

/-- The worst-case repair count of a strategy `σ` over all realizable sequences in `ℕ∞`. -/
noncomputable def worstCaseRepairs {H : Finset (X → Bool)} (σ : ProperRepairStrategy H) : ℕ∞ :=
  ⨆ (S : List (X × Bool)) (_ : (consistent H S).Nonempty), (repairCount σ S : ℕ∞)

/-- The optimal deterministic worst-case proper repair count of `H` in `ℕ∞`. -/
noncomputable def optimalRepairCount (H : Finset (X → Bool)) : ℕ∞ :=
  ⨅ σ : ProperRepairStrategy H, worstCaseRepairs σ

/-- Upper bound criterion for `worstCaseRepairs`. -/
theorem worstCaseRepairs_le_iff {H : Finset (X → Bool)} {σ : ProperRepairStrategy H} {m : ℕ∞} :
    worstCaseRepairs σ ≤ m ↔
      ∀ S : List (X × Bool), (consistent H S).Nonempty → (repairCount σ S : ℕ∞) ≤ m := by
  simp [worstCaseRepairs]

/-- Every realizable sequence bounds `worstCaseRepairs` from below. -/
theorem repairCount_le_worstCaseRepairs {H : Finset (X → Bool)} {σ : ProperRepairStrategy H}
    {S : List (X × Bool)} (hS : (consistent H S).Nonempty) :
    (repairCount σ S : ℕ∞) ≤ worstCaseRepairs σ :=
  le_iSup₂ (f := fun S (_ : (consistent H S).Nonempty) => (repairCount σ S : ℕ∞)) S hS

/-- Choosing a Bellman minimizer in a version space `V` (arbitrary default if `V` is empty). -/
noncomputable def bellmanMinimizer (V : Finset (X → Bool)) : X → Bool :=
  if hV : V.Nonempty then (exists_bellman_minimizer hV).choose else fun _ => false

/-- For nonempty `V`, `bellmanMinimizer V ∈ V`. -/
theorem bellmanMinimizer_mem {V : Finset (X → Bool)} (hV : V.Nonempty) :
    bellmanMinimizer V ∈ V := by
  rw [bellmanMinimizer, dite_eq_left hV]
  exact (exists_bellman_minimizer hV).choose_spec.1

/-- For nonempty `V`, `D(V, bellmanMinimizer V) = D(V)`. -/
theorem pairRepairDim_bellmanMinimizer {V : Finset (X → Bool)} (hV : V.Nonempty) :
    pairRepairDim V (bellmanMinimizer V) = repairDim V := by
  rw [bellmanMinimizer, dite_eq_left hV]
  exact (exists_bellman_minimizer hV).choose_spec.2

/-- One state transition of the Bellman proper repair strategy from `(V, h)` on example `p`:
keep `h` if it survives in `V_{p.1, p.2}`, otherwise switch to `bellmanMinimizer V_{p.1, p.2}`. -/
noncomputable def bellmanStep (state : Finset (X → Bool) × (X → Bool)) (p : X × Bool) :
    Finset (X → Bool) × (X → Bool) := by
  classical
  let W := restrict state.1 p.1 p.2
  exact if state.2 ∈ W then (W, state.2) else (W, bellmanMinimizer W)

/-- Running `bellmanStep` along a list `S` starting from `(V, h)`. -/
noncomputable def bellmanRun (V : Finset (X → Bool)) (h : X → Bool) (S : List (X × Bool)) :
    Finset (X → Bool) × (X → Bool) :=
  S.foldl bellmanStep (V, h)

/-- The first component of `bellmanRun V h S` is always `consistent V S`. -/
theorem bellmanRun_fst (V : Finset (X → Bool)) (h : X → Bool) (S : List (X × Bool)) :
    (bellmanRun V h S).1 = consistent V S := by
  classical
  induction S generalizing V h with
  | nil => simp [bellmanRun]
  | cons p S ih =>
    simp only [bellmanRun, List.foldl_cons, bellmanStep, consistent_cons_eq]
    split_ifs <;> exact ih _ _

/-- `bellmanRun` respects list concatenation. -/
theorem bellmanRun_append (V : Finset (X → Bool)) (h : X → Bool) (S T : List (X × Bool)) :
    bellmanRun V h (S ++ T) = bellmanRun (bellmanRun V h S).1 (bellmanRun V h S).2 T := by
  simp [bellmanRun, List.foldl_append]

/-- If `h ∈ V` and `consistent V S` is nonempty, then `(bellmanRun V h S).2 ∈ consistent V S`. -/
theorem bellmanRun_snd_mem {V : Finset (X → Bool)} {h : X → Bool} {S : List (X × Bool)}
    (hh : h ∈ V) (hS : (consistent V S).Nonempty) :
    (bellmanRun V h S).2 ∈ consistent V S := by
  classical
  induction S generalizing V h with
  | nil => simpa [bellmanRun] using hh
  | cons p S ih =>
    rw [consistent_cons_eq] at hS ⊢
    have hp : (restrict V p.1 p.2).Nonempty := hS.mono (consistent_subset _ _)
    simp only [bellmanRun, List.foldl_cons, bellmanStep]
    split_ifs with hmem
    · exact ih hmem hS
    · exact ih (bellmanMinimizer_mem hp) hS

/-- Repair count of `bellmanRun` along `S` starting from `(V, h)`. -/
noncomputable def bellmanRepairs : Finset (X → Bool) → (X → Bool) → List (X × Bool) → ℕ
  | _, _, [] => 0
  | V, h, p :: S => by
    classical
    let W := restrict V p.1 p.2
    exact if h ∈ W then bellmanRepairs W h S
      else 1 + bellmanRepairs W (bellmanMinimizer W) S

/-- If every example in `S` agrees with `h`, then `bellmanRepairs V h S = 0`. -/
private theorem bellmanRepairs_eq_zero_of_all_agree {V : Finset (X → Bool)} {h : X → Bool}
    {S : List (X × Bool)} (hh : h ∈ V) (hagree : ∀ p ∈ S, h p.1 = p.2) :
    bellmanRepairs V h S = 0 := by
  induction S generalizing V with
  | nil => rfl
  | cons p S ih =>
    have hp : h ∈ restrict V p.1 p.2 := mem_restrict.mpr ⟨hh, hagree p List.mem_cons_self⟩
    simp only [bellmanRepairs, hp, ↓reduceIte]
    exact ih hp fun q hq => hagree q (List.mem_cons_of_mem p hq)

/-- Splitting a list at the first example disagreeing with `h`. -/
private theorem exists_first_disagreement (h : X → Bool) (S : List (X × Bool))
    (hex : ∃ p ∈ S, h p.1 ≠ p.2) :
    ∃ (pref : List (X × Bool)) (p : X × Bool) (suf : List (X × Bool)),
      S = pref ++ p :: suf ∧ (∀ q ∈ pref, h q.1 = q.2) ∧ h p.1 ≠ p.2 := by
  induction S with
  | nil => obtain ⟨_, hmem, _⟩ := hex; cases hmem
  | cons p S ih =>
    by_cases hp : h p.1 = p.2
    · have hex' : ∃ q ∈ S, h q.1 ≠ q.2 := by
        obtain ⟨q, hq, hne⟩ := hex
        rcases List.mem_cons.mp hq with rfl | hqS
        · exact absurd hp hne
        · exact ⟨q, hqS, hne⟩
      obtain ⟨pref, q, suf, rfl, hpref, hq⟩ := ih hex'
      refine ⟨p :: pref, q, suf, rfl, ?_, hq⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact hp
      · exact hpref r hr'
    · exact ⟨[], p, S, rfl, by simp, hp⟩

/-- Additivity of `bellmanRepairs` when every example in `pref` keeps `h` alive. -/
private theorem bellmanRepairs_append_of_all_agree {V : Finset (X → Bool)} {h : X → Bool}
    {pref suf : List (X × Bool)} (hh : h ∈ V) (hagree : ∀ q ∈ pref, h q.1 = q.2) :
    bellmanRepairs V h (pref ++ suf) = bellmanRepairs (consistent V pref) h suf := by
  induction pref generalizing V with
  | nil => simp
  | cons q pref ih =>
    have hq : h ∈ restrict V q.1 q.2 := mem_restrict.mpr ⟨hh, hagree q List.mem_cons_self⟩
    simp only [List.cons_append, bellmanRepairs, hq, ↓reduceIte, consistent_cons_eq]
    exact ih hq fun r hr => hagree r (List.mem_cons_of_mem q hr)

/-- Pair-level upper bound for the Bellman strategy: from any `(V, h)` with `h ∈ V` and any
realizable continuation `S`, `bellmanRepairs V h S ≤ D(V, h)`. -/
theorem bellmanRepairs_le_pairRepairDim {V : Finset (X → Bool)} {h : X → Bool}
    {S : List (X × Bool)} (hh : h ∈ V) (hS : (consistent V S).Nonempty) :
    bellmanRepairs V h S ≤ pairRepairDim V h := by
  -- Strong induction on `|V|`.
  induction hn : V.card using Nat.strong_induction_on generalizing V h S with
  | ind n ih =>
    by_cases hex : ∃ p ∈ S, h p.1 ≠ p.2
    · obtain ⟨pref, p, suf, rfl, hpref, hne⟩ := exists_first_disagreement h S hex
      rw [bellmanRepairs_append_of_all_agree hh hpref]
      set V' := consistent V pref
      set W := restrict V' p.1 p.2
      have hS' : (consistent W suf).Nonempty := by
        simpa [V', W, consistent_append, consistent_cons_eq] using hS
      have hWne : W.Nonempty := hS'.mono (consistent_subset _ _)
      have hhW : h ∉ restrict V' p.1 p.2 := fun hmem => hne (mem_restrict.mp hmem).2
      simp only [bellmanRepairs, hhW, ↓reduceIte]
      set U := restrict V p.1 p.2
      have hWeq : W = consistent U pref := consistent_restrict_comm V pref p.1 p.2
      have hUne : U.Nonempty := by
        rw [hWeq] at hWne
        exact hWne.mono (consistent_subset _ _)
      have hUmem : U ∈ legalEliminations V h :=
        restrict_mem_legalEliminations hh hne hUne
      have hWcard : W.card < n := by
        have hWU : W.card ≤ U.card := by
          rw [hWeq]
          exact Finset.card_le_card (consistent_subset U pref)
        have hUV : U.card < n := hn ▸ card_lt_of_mem_legalEliminations hUmem
        omega
      have hDW : repairDim W ≤ repairDim U := by
        rw [hWeq]
        exact repairDim_consistent_le (hWeq ▸ hWne)
      have hrem :
          bellmanRepairs W (bellmanMinimizer W) suf ≤ pairRepairDim W (bellmanMinimizer W) :=
        ih W.card hWcard (bellmanMinimizer_mem hWne) hS' rfl
      rw [pairRepairDim_bellmanMinimizer hWne] at hrem
      calc 1 + bellmanRepairs W (bellmanMinimizer W) suf
          ≤ 1 + repairDim W := Nat.add_le_add_left hrem 1
        _ ≤ 1 + repairDim U := Nat.add_le_add_left hDW 1
        _ ≤ pairRepairDim V h := succ_repairDim_le_pairRepairDim hUmem
    · push Not at hex
      rw [bellmanRepairs_eq_zero_of_all_agree hh hex]
      exact Nat.zero_le _

/-- The Bellman proper repair strategy for a finite binary concept class `H` (Theorem 2.5). -/
noncomputable def bellmanStrategy (H : Finset (X → Bool)) : ProperRepairStrategy H where
  choose hist := (bellmanRun H (bellmanMinimizer H) hist).2
  mem_consistent hist hne :=
    bellmanRun_snd_mem (bellmanMinimizer_mem (hne.mono (consistent_subset H hist))) hne

/-- `repairCountFrom` of `bellmanStrategy H` along `S` after `hist` is at most `bellmanRepairs`
from the Bellman state after `hist`. -/
private theorem repairCountFrom_bellmanStrategy_le (H : Finset (X → Bool))
    (hist S : List (X × Bool)) :
    repairCountFrom (bellmanStrategy H) hist S ≤
      bellmanRepairs (consistent H hist) (bellmanRun H (bellmanMinimizer H) hist).2 S := by
  induction S generalizing hist with
  | nil => simp
  | cons p S ih =>
    set st := bellmanRun H (bellmanMinimizer H) hist
    have hfst : st.1 = consistent H hist := bellmanRun_fst H (bellmanMinimizer H) hist
    have hnext :
        bellmanRun H (bellmanMinimizer H) (hist ++ [p]) = bellmanStep st p := by
      simp [st, bellmanRun]
    have hnext_fst : consistent H (hist ++ [p]) = restrict (consistent H hist) p.1 p.2 :=
      consistent_append_singleton_eq_restrict H hist p.1 p.2
    simp only [bellmanRepairs]
    split_ifs with hmem
    · have hchoose :
          (bellmanStrategy H).choose (hist ++ [p]) = (bellmanStrategy H).choose hist := by
        simp only [bellmanStrategy, hnext, bellmanStep, hfst, hmem, ↓reduceIte, st]
      rw [repairCountFrom_cons_of_eq _ _ _ _ hchoose]
      have hih := ih (hist ++ [p])
      rw [hnext_fst, hnext] at hih
      simpa only [bellmanStep, hfst, hmem, ↓reduceIte] using hih
    · have hih := ih (hist ++ [p])
      rw [hnext_fst, hnext] at hih
      have hih' : repairCountFrom (bellmanStrategy H) (hist ++ [p]) S ≤
          bellmanRepairs (restrict (consistent H hist) p.1 p.2)
            (bellmanMinimizer (restrict (consistent H hist) p.1 p.2)) S := by
        simpa only [bellmanStep, hfst, hmem, ↓reduceIte] using hih
      by_cases hchoose :
          (bellmanStrategy H).choose (hist ++ [p]) = (bellmanStrategy H).choose hist
      · rw [repairCountFrom_cons_of_eq _ _ _ _ hchoose]
        omega
      · rw [repairCountFrom_cons_of_ne _ _ _ _ hchoose]
        omega

/-- Upper bound of Theorem 2.5: on every realizable sequence `S`, the Bellman proper repair
strategy makes at most `PRD(H)` repairs. -/
theorem repairCount_bellmanStrategy_le {H : Finset (X → Bool)} {S : List (X × Bool)}
    (hS : (consistent H S).Nonempty) :
    repairCount (bellmanStrategy H) S ≤ prd H := by
  have hH : H.Nonempty := hS.mono (consistent_subset H S)
  have h1 := repairCountFrom_bellmanStrategy_le H [] S
  simp only [consistent_nil, bellmanRun, List.foldl_nil] at h1
  have h2 := bellmanRepairs_le_pairRepairDim (bellmanMinimizer_mem hH) hS
  rw [pairRepairDim_bellmanMinimizer hH] at h2
  exact h1.trans h2

/-- Worst-case repair count of `bellmanStrategy H` is at most `PRD(H)`. -/
theorem worstCaseRepairs_bellmanStrategy_le (H : Finset (X → Bool)) :
    worstCaseRepairs (bellmanStrategy H) ≤ (prd H : ℕ∞) :=
  worstCaseRepairs_le_iff.mpr fun _ hS => by exact_mod_cast repairCount_bellmanStrategy_le hS

/-! ### Adversarial lower bound (pair-level and class-level) -/

/-- Strong pair-level adversarial lower bound: from any realizable history `hist` with version
space `V = consistent H hist` and live hypothesis `h = σ.choose hist`, an adversary forces a
realizable continuation `S` achieving simultaneously:
1. at least `D(V, h)` repairs, and
2. at least `1 + D(V, h)` pairwise distinct visited live hypotheses (which powers both Theorem 2.5
   and the online buying lower bound in Theorem 4.3). -/
theorem exists_adversarial_continuation {H : Finset (X → Bool)} (σ : ProperRepairStrategy H)
    {hist : List (X × Bool)} (hne : (consistent H hist).Nonempty) :
    ∃ S : List (X × Bool),
      (consistent H (hist ++ S)).Nonempty ∧
      pairRepairDim (consistent H hist) (σ.choose hist) ≤ repairCountFrom σ hist S ∧
      1 + pairRepairDim (consistent H hist) (σ.choose hist) ≤
        (visitedHypothesesFrom σ hist S).card := by
  -- Strong induction on `|consistent H hist|`.
  induction hn : (consistent H hist).card using Nat.strong_induction_on generalizing hist with
  | ind n ih =>
    set V := consistent H hist
    set h := σ.choose hist
    have hh : h ∈ V := σ.mem_consistent hist hne
    rcases (legalEliminations V h).eq_empty_or_nonempty with hE | hE
    · refine ⟨[], by simpa using hne, ?_, ?_⟩
      · simp [pairRepairDim_eq_zero_of_empty hE]
      · rw [pairRepairDim_eq_zero_of_empty hE]
        have hmem : h ∈ visitedHypothesesFrom σ hist [] :=
          (mem_visitedHypothesesFrom σ hist []).mpr ⟨0, le_rfl, by simp [h]⟩
        exact Finset.card_pos.mpr ⟨h, hmem⟩
    · obtain ⟨Ustar, hUmem, hUeq⟩ := exists_mem_legalEliminations_eq hE
      obtain ⟨hUne, x, b, hne_xb, hUdef⟩ := (mem_legalEliminations_iff hh).mp hUmem
      have hhist'_eq : consistent H (hist ++ [(x, b)]) = Ustar := by
        rw [consistent_append_singleton_eq_restrict, hUdef]
      have hhist'_ne : (consistent H (hist ++ [(x, b)])).Nonempty := hhist'_eq ▸ hUne
      have hUcard : (consistent H (hist ++ [(x, b)])).card < n := by
        rw [hhist'_eq, ← hn]
        exact card_lt_of_mem_legalEliminations hUmem
      obtain ⟨S', hS'ne, hrep', hvis'⟩ := ih _ hUcard hhist'_ne rfl
      set g := σ.choose (hist ++ [(x, b)])
      have hgU : g ∈ Ustar := hhist'_eq ▸ σ.mem_consistent (hist ++ [(x, b)]) hhist'_ne
      have hh_not_U : h ∉ Ustar := not_mem_of_mem_legalEliminations hUmem
      have hgh : g ≠ h := fun heq => hh_not_U (heq ▸ hgU)
      have hDg : repairDim Ustar ≤ pairRepairDim Ustar g := repairDim_le_pairRepairDim hgU
      refine ⟨(x, b) :: S', ?_, ?_, ?_⟩
      · simpa only [List.append_assoc, List.singleton_append] using hS'ne
      · rw [repairCountFrom_cons_of_ne σ hist (x, b) S' hgh, hUeq]
        rw [hhist'_eq] at hrep'
        omega
      · classical
        rw [visitedHypothesesFrom_cons]
        have hh_not_vis : h ∉ visitedHypothesesFrom σ (hist ++ [(x, b)]) S' := fun hmem =>
          hh_not_U (hhist'_eq ▸ visitedHypothesesFrom_subset_consistent σ hS'ne hmem)
        rw [Finset.card_insert_of_notMem hh_not_vis, hUeq]
        rw [hhist'_eq] at hvis'
        omega

/-- Lower bound of Theorem 2.5: every deterministic proper repair strategy suffers at least
`PRD(H)` repairs on some realizable sequence. -/
theorem exists_realizable_repairCount_ge {H : Finset (X → Bool)} (hH : H.Nonempty)
    (σ : ProperRepairStrategy H) :
    ∃ S : List (X × Bool), (consistent H S).Nonempty ∧ prd H ≤ repairCount σ S := by
  have hne : (consistent H []).Nonempty := by simpa using hH
  obtain ⟨S, hSne, hrep, _⟩ := exists_adversarial_continuation σ hne
  simp only [List.nil_append, consistent_nil] at hSne hrep
  have hle : prd H ≤ pairRepairDim H (σ.choose []) :=
    repairDim_le_pairRepairDim (by simpa using σ.mem_consistent [] hne)
  exact ⟨S, hSne, hle.trans hrep⟩

/-- Distinct visited-hypothesis lower bound for any deterministic proper repair strategy: some
realizable sequence forces at least `1 + PRD(H)` pairwise distinct live hypotheses. -/
theorem exists_realizable_visitedHypotheses_ge {H : Finset (X → Bool)} (hH : H.Nonempty)
    (σ : ProperRepairStrategy H) :
    ∃ S : List (X × Bool),
      (consistent H S).Nonempty ∧ 1 + prd H ≤ (visitedHypotheses σ S).card := by
  have hne : (consistent H []).Nonempty := by simpa using hH
  obtain ⟨S, hSne, _, hvis⟩ := exists_adversarial_continuation σ hne
  simp only [List.nil_append, consistent_nil] at hSne hvis
  have hle : prd H ≤ pairRepairDim H (σ.choose []) :=
    repairDim_le_pairRepairDim (by simpa using σ.mem_consistent [] hne)
  exact ⟨S, hSne, (Nat.add_le_add_left hle 1).trans hvis⟩

/-- **Theorem 2.5 (Exact proper repair characterization, `thm:exact-prd`)**: For every nonempty
finite binary concept class `H`, `PRD(H)` is exactly the optimal deterministic worst-case number
of repairs for a proper learner that must maintain a live hypothesis in the current version space.
-/
theorem exact_proper_repair_characterization {H : Finset (X → Bool)} (hH : H.Nonempty) :
    optimalRepairCount H = (prd H : ℕ∞) := by
  apply le_antisymm
  · exact (iInf_le _ (bellmanStrategy H)).trans (worstCaseRepairs_bellmanStrategy_le H)
  · refine le_iInf fun σ => ?_
    obtain ⟨S, hS, hge⟩ := exists_realizable_repairCount_ge hH σ
    exact le_trans (by exact_mod_cast hge) (repairCount_le_worstCaseRepairs hS)

/-- The Bellman strategy attains `optimalRepairCount H`. -/
theorem worstCaseRepairs_bellmanStrategy {H : Finset (X → Bool)} (hH : H.Nonempty) :
    worstCaseRepairs (bellmanStrategy H) = (prd H : ℕ∞) :=
  le_antisymm (worstCaseRepairs_bellmanStrategy_le H)
    (exact_proper_repair_characterization hH ▸ iInf_le _ (bellmanStrategy H))

end Papers.arxiv_2607_22608
