module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Fryzlewicz, "LABS: Extending the
   scope of binary segmentation via a look-ahead device", arXiv:2608.21122 (v1),
   https://arxiv.org/abs/2608.21122. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21122.ContinuumKernel
public import Papers.arxiv_2608_21122.GridProfile

import Mathlib.Tactic.Linarith

/-!
# Population LABS-Grid Recursion, Exactness, and Two-Point Equivalence

This module formalizes the population LABS-Grid recursion $\mathrm{POP}_{M,R}(\alpha, \beta)$,
its recursion tree $\mathcal{T}_{M,R}(g)$, exact population kink recovery, population re-test
windows and grid points $\mathcal{G}_{M,R}(g)$, tree invariants and endpoint classification, and the
exact reduction of the population grid recursion to standard population LABS at $M = R = 2$.

## Main declarations

- `gridPopRun`, `GridPopTerminates`, `gridPopTree`, `gridPop`, `gridPopRetestLeft`,
  `gridPopRetestRight`, `gridPopAllRetestWindows`, `gridPopRetestWindows`, `gridPopPoints`:
  population LABS-Grid recursion, tree $\mathcal{T}_{M,R}(g)$, re-test windows, and grid points.
- `gridPopTree_mem_root`, `gridPopTree_bounds`, `gridPopTree_closed`, `gridPopTree_induction`,
  `gridPopTree_endpoint_cases`, `gridPopRetest_liveKinks_iff`, `gridPopRetestWindows_singleton`,
  `gridPop_eq_liveKinks`, `gridPop_root_eq_image`: tree invariants, endpoint classification,
  re-test structure, and exact population recovery.
- `pooledProfile_two_eq`, `pooledAmplitude_two_eq`, `pooledArgmax_two_eq`,
  `GridPopTerminates_two_two_iff`, `gridPop_two_two_eq`, `gridPopTree_two_two_eq`: exact
  equivalence at $M = R = 2$ with standard population LABS.

## Source correspondence

Formalizes Supplement Section S4.1 (`\ref{sup:gridpop}`, Definition `\ref{def:gpop}`, Proposition
`\ref{prop:gpopexact}`), Assumption `\ref{ass:gterm}`, and Remark S4.4 (`\ref{rem:M2}`) of Piotr
Fryzlewicz, *"LABS: Extending the scope of binary segmentation via a look-ahead device"*,
`arXiv:2608.21122v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_21122

section GridPopulationRecursion

/-- Fuel-bounded execution of the population LABS-Grid recursion
$\mathrm{POP}_{M,R}(\alpha, \beta)$, returning `some (S, T)` where `S` is the set of detected
change-points and `T` is the set of visited windows. Proposal splits use `pooledArgmax q d M`
and re-tests use `pooledArgmax q d R`. -/
def gridPopRun {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) :
    ℕ → ℝ → ℝ → Option (Finset ℝ × Finset (ℝ × ℝ))
  | 0, _, _ => none
  | fuel + 1, α, β =>
    if (popLiveKinks q α β).Nonempty then
      let c := pooledArgmax q d M α β
      match gridPopRun q d M R fuel α c, gridPopRun q d M R fuel c β with
      | some (L, TL), some (Rset, TR) =>
        let T := insert (α, β) (TL ∪ TR)
        if L.Nonempty ∨ Rset.Nonempty then
          let α' := if hL : L.Nonempty then L.max' hL else α
          let β' := if hR : Rset.Nonempty then Rset.min' hR else β
          if (popLiveKinks q α' β').Nonempty then
            some (L ∪ {pooledArgmax q d R α' β'} ∪ Rset, T)
          else some (L ∪ Rset, T)
        else some ({c}, T)
      | _, _ => none
    else some (∅, {(α, β)})

/-- Grid termination assumption: the population LABS-Grid recursion $\mathrm{POP}_{M,R}$ started
at $(0, 1)$ terminates with a finite recursion tree. -/
def GridPopTerminates {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) : Prop :=
  ∃ fuel, (gridPopRun q d M R fuel 0 1).isSome

/-- Definitional unfolding lemma for `GridPopTerminates`. -/
theorem GridPopTerminates_def {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) :
    GridPopTerminates q d M R ↔ ∃ fuel, (gridPopRun q d M R fuel 0 1).isSome := by rfl

/-- The finite population LABS-Grid recursion tree $\mathcal{T}_{M,R}(g)$ of windows visited
starting from $(0, 1)$, or `∅` if `GridPopTerminates q d M R` fails. -/
def gridPopTree {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) : Finset (ℝ × ℝ) :=
  have := Classical.propDecidable
  if h : GridPopTerminates q d M R then (Option.get _ (Classical.choose_spec h)).2 else ∅

/-- The population LABS-Grid change-point set $\mathrm{POP}_{M,R}(\alpha, \beta)$, or `∅` if the
recursion from $(\alpha, \beta)$ does not terminate. -/
def gridPop {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) (α β : ℝ) : Finset ℝ :=
  have := Classical.propDecidable
  if h : ∃ fuel, (gridPopRun q d M R fuel α β).isSome then
    (Option.get _ (Classical.choose_spec h)).1
  else ∅

/-- Left endpoint $\alpha'$ of the population re-test window at node $(\alpha, \beta)$ with
proposal grid size $M$: the largest live kink strictly left of $c_M(\alpha, \beta)$, or $\alpha$
if none exists. -/
def gridPopRetestLeft {N : ℕ} (q d : Fin N → ℝ) (M : ℕ) (α β : ℝ) : ℝ :=
  let L := (popLiveKinks q α (pooledArgmax q d M α β)).image q
  if hL : L.Nonempty then L.max' hL else α

/-- Definitional unfolding lemma for `gridPopRetestLeft`. -/
theorem gridPopRetestLeft_def {N : ℕ} (q d : Fin N → ℝ) (M : ℕ) (α β : ℝ) :
    gridPopRetestLeft q d M α β =
      let L := (popLiveKinks q α (pooledArgmax q d M α β)).image q
      if hL : L.Nonempty then L.max' hL else α := by rfl

/-- Right endpoint $\beta'$ of the population re-test window at node $(\alpha, \beta)$ with
proposal grid size $M$: the smallest live kink strictly right of $c_M(\alpha, \beta)$, or $\beta$
if none exists. -/
def gridPopRetestRight {N : ℕ} (q d : Fin N → ℝ) (M : ℕ) (α β : ℝ) : ℝ :=
  let Rset := (popLiveKinks q (pooledArgmax q d M α β) β).image q
  if hR : Rset.Nonempty then Rset.min' hR else β

/-- Definitional unfolding lemma for `gridPopRetestRight`. -/
theorem gridPopRetestRight_def {N : ℕ} (q d : Fin N → ℝ) (M : ℕ) (α β : ℝ) :
    gridPopRetestRight q d M α β =
      let Rset := (popLiveKinks q (pooledArgmax q d M α β) β).image q
      if hR : Rset.Nonempty then Rset.min' hR else β := by rfl

/-- The finite set of all population re-test windows $(\alpha', \beta')$ generated at nodes
$(\alpha, \beta) \in \mathcal{T}_{M,R}(g)$ where the look-ahead branch is entered. -/
def gridPopAllRetestWindows {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) : Finset (ℝ × ℝ) :=
  ((gridPopTree q d M R).filter fun p ↦
    (popLiveKinks q p.1 p.2).Nonempty ∧
      ((popLiveKinks q p.1 (pooledArgmax q d M p.1 p.2)).Nonempty ∨
        (popLiveKinks q (pooledArgmax q d M p.1 p.2) p.2).Nonempty)).image
    fun p ↦ (gridPopRetestLeft q d M p.1 p.2, gridPopRetestRight q d M p.1 p.2)

/-- Definitional unfolding lemma for `gridPopAllRetestWindows`. -/
theorem gridPopAllRetestWindows_def {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) :
    gridPopAllRetestWindows q d M R =
      ((gridPopTree q d M R).filter fun p ↦
        (popLiveKinks q p.1 p.2).Nonempty ∧
          ((popLiveKinks q p.1 (pooledArgmax q d M p.1 p.2)).Nonempty ∨
            (popLiveKinks q (pooledArgmax q d M p.1 p.2) p.2).Nonempty)).image
        fun p ↦ (gridPopRetestLeft q d M p.1 p.2, gridPopRetestRight q d M p.1 p.2) := by rfl

/-- Membership characterization for `gridPopAllRetestWindows`. -/
theorem mem_gridPopAllRetestWindows {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ} {w : ℝ × ℝ} :
    w ∈ gridPopAllRetestWindows q d M R ↔
      ∃ p ∈ gridPopTree q d M R, (popLiveKinks q p.1 p.2).Nonempty ∧
        ((popLiveKinks q p.1 (pooledArgmax q d M p.1 p.2)).Nonempty ∨
          (popLiveKinks q (pooledArgmax q d M p.1 p.2) p.2).Nonempty) ∧
        (gridPopRetestLeft q d M p.1 p.2, gridPopRetestRight q d M p.1 p.2) = w := by
  simp [gridPopAllRetestWindows, and_assoc]

/-- The finite set of Case B one-kink re-test windows $(\alpha', \beta')$ generated by
$\mathrm{POP}_{M,R}$: look-ahead re-test windows with $V(\alpha', \beta') \ne \emptyset$. -/
def gridPopRetestWindows {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) : Finset (ℝ × ℝ) :=
  (gridPopAllRetestWindows q d M R).filter fun w ↦ (popLiveKinks q w.1 w.2).Nonempty

/-- Definitional unfolding lemma for `gridPopRetestWindows`. -/
theorem gridPopRetestWindows_def {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) :
    gridPopRetestWindows q d M R =
      (gridPopAllRetestWindows q d M R).filter fun w ↦ (popLiveKinks q w.1 w.2).Nonempty := by
  rfl

/-- Membership characterization for `gridPopRetestWindows`. -/
@[simp, grind =]
theorem mem_gridPopRetestWindows {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ} {w : ℝ × ℝ} :
    w ∈ gridPopRetestWindows q d M R ↔
      w ∈ gridPopAllRetestWindows q d M R ∧ (popLiveKinks q w.1 w.2).Nonempty := by
  simp [gridPopRetestWindows]

/-- The finite set $\mathcal{G}_{M,R}(g)$ of all $M$-grid points of windows in
$\mathcal{T}_{M,R}(g)$ together with all $R$-grid points of the associated re-test windows. -/
def gridPopPoints {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) : Finset ℝ :=
  ((gridPopTree q d M R).biUnion fun p ↦ Finset.univ.image (rescaledGridPoint p.1 p.2 M)) ∪
    ((gridPopAllRetestWindows q d M R).biUnion fun w ↦
      Finset.univ.image (rescaledGridPoint w.1 w.2 R))

/-- Definitional unfolding lemma for `gridPopPoints`. -/
theorem gridPopPoints_def {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) :
    gridPopPoints q d M R =
      ((gridPopTree q d M R).biUnion fun p ↦ Finset.univ.image (rescaledGridPoint p.1 p.2 M)) ∪
        ((gridPopAllRetestWindows q d M R).biUnion fun w ↦
          Finset.univ.image (rescaledGridPoint w.1 w.2 R)) := by rfl

/-- Monotonicity of `gridPopRun` in the fuel parameter. -/
theorem gridPopRun_mono {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) {fuel₁ fuel₂ : ℕ}
    (hle : fuel₁ ≤ fuel₂) {α β : ℝ} {res : Finset ℝ × Finset (ℝ × ℝ)}
    (hrun : gridPopRun q d M R fuel₁ α β = some res) :
    gridPopRun q d M R fuel₂ α β = some res := by
  induction fuel₁ generalizing fuel₂ α β res with
  | zero => simp [gridPopRun] at hrun
  | succ k ih =>
      obtain ⟨m, rfl⟩ : ∃ m, fuel₂ = m + 1 := ⟨fuel₂ - 1, by omega⟩
      have hkm : k ≤ m := by omega
      rw [gridPopRun] at hrun ⊢
      by_cases hV : (popLiveKinks q α β).Nonempty
      · rw [ite_eq_left hV] at hrun ⊢; dsimp only at hrun ⊢
        cases hL : gridPopRun q d M R k α (pooledArgmax q d M α β) with
        | none => rw [hL] at hrun; simp at hrun
        | some pL =>
            cases hR : gridPopRun q d M R k (pooledArgmax q d M α β) β with
            | none => rw [hL, hR] at hrun; simp at hrun
            | some pR => rw [hL, hR] at hrun; rw [ih hkm hL, ih hkm hR]; exact hrun
      · rw [ite_eq_right hV] at hrun ⊢; exact hrun

private lemma gridPopRun_mem_tree {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) {fuel : ℕ} {α β : ℝ}
    {S : Finset ℝ} {T : Finset (ℝ × ℝ)} (hrun : gridPopRun q d M R fuel α β = some (S, T)) :
    (α, β) ∈ T := by
  cases fuel with
  | zero => simp [gridPopRun] at hrun
  | succ k =>
      rw [gridPopRun] at hrun
      by_cases hV : (popLiveKinks q α β).Nonempty
      · rw [ite_eq_left hV] at hrun; dsimp only at hrun
        cases hL : gridPopRun q d M R k α (pooledArgmax q d M α β) with
        | none => rw [hL] at hrun; simp at hrun
        | some pL =>
            cases hR : gridPopRun q d M R k (pooledArgmax q d M α β) β with
            | none => rw [hL, hR] at hrun; simp at hrun
            | some pR =>
                rw [hL, hR] at hrun; dsimp only at hrun
                split_ifs at hrun <;> cases hrun <;> exact Finset.mem_insert_self _ _
      · rw [ite_eq_right hV] at hrun; cases hrun; exact Finset.mem_singleton_self _

/-- Witnessing `gridPopRun` execution producing `(gridPop q d M R 0 1, gridPopTree q d M R)`. -/
theorem gridPopRun_eq_of_gridPopTree {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ}
    (hterm : GridPopTerminates q d M R) :
    ∃ fuel, gridPopRun q d M R fuel 0 1 = some (gridPop q d M R 0 1, gridPopTree q d M R) := by
  have := Classical.propDecidable
  have hterm₀ : ∃ fuel, (gridPopRun q d M R fuel 0 1).isSome := hterm
  obtain ⟨res₂, hres₂⟩ := Option.isSome_iff_exists.mp (Classical.choose_spec hterm₀)
  have htree : gridPopTree q d M R = res₂.2 := by
    rw [gridPopTree, dite_eq_left hterm]
    obtain ⟨res₃, hres₃⟩ := Option.isSome_iff_exists.mp (Classical.choose_spec hterm)
    have heq23 : res₂ = res₃ := Option.some.inj
      ((gridPopRun_mono q d M R (le_max_left _ _) hres₂).symm.trans
        (gridPopRun_mono q d M R (le_max_right _ _) hres₃))
    simp only [hres₃, Option.get_some, heq23]
  have hpop : gridPop q d M R 0 1 = res₂.1 := by
    rw [gridPop, dite_eq_left hterm₀]; simp only [hres₂, Option.get_some]
  exact ⟨Classical.choose hterm₀, by rw [hres₂, hpop, htree]⟩

private lemma gridPop_eq_of_gridPopRun {N : ℕ} {q d : Fin N → ℝ} {M R fuel : ℕ} {α β : ℝ}
    {S : Finset ℝ} {T : Finset (ℝ × ℝ)} (hrun : gridPopRun q d M R fuel α β = some (S, T)) :
    gridPop q d M R α β = S := by
  have := Classical.propDecidable
  have hex : ∃ f, (gridPopRun q d M R f α β).isSome := ⟨fuel, by simp [hrun]⟩
  rw [gridPop, dite_eq_left hex]
  obtain ⟨res, hres⟩ := Option.isSome_iff_exists.mp (Classical.choose_spec hex)
  have heq : (S, T) = res := Option.some.inj
    ((gridPopRun_mono q d M R (le_max_left _ _) hrun).symm.trans
      (gridPopRun_mono q d M R (le_max_right _ _) hres))
  simp only [hres, Option.get_some, ← heq]

/-- The root window $(0, 1)$ belongs to $\mathcal{T}_{M,R}(g)$ under termination. -/
theorem gridPopTree_mem_root {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ}
    (hterm : GridPopTerminates q d M R) : (0, 1) ∈ gridPopTree q d M R := by
  obtain ⟨_, hrun⟩ := gridPopRun_eq_of_gridPopTree hterm; exact gridPopRun_mem_tree q d M R hrun

private lemma gridPopRun_succ_split {N : ℕ} {q d : Fin N → ℝ} {M R k : ℕ} {α₀ β₀ : ℝ}
    {S : Finset ℝ} {T : Finset (ℝ × ℝ)} (hV : (popLiveKinks q α₀ β₀).Nonempty)
    (hrun : gridPopRun q d M R (k + 1) α₀ β₀ = some (S, T)) :
    ∃ L TL Rset TR,
      gridPopRun q d M R k α₀ (pooledArgmax q d M α₀ β₀) = some (L, TL) ∧
      gridPopRun q d M R k (pooledArgmax q d M α₀ β₀) β₀ = some (Rset, TR) ∧
      T = insert (α₀, β₀) (TL ∪ TR) := by
  rw [gridPopRun] at hrun
  rw [ite_eq_left hV] at hrun; dsimp only at hrun
  cases hL : gridPopRun q d M R k α₀ (pooledArgmax q d M α₀ β₀) with
  | none => rw [hL] at hrun; simp at hrun
  | some pL =>
      cases hR : gridPopRun q d M R k (pooledArgmax q d M α₀ β₀) β₀ with
      | none => rw [hL, hR] at hrun; simp at hrun
      | some pR =>
          rcases pL with ⟨L, TL⟩; rcases pR with ⟨Rset, TR⟩
          rw [hL, hR] at hrun; dsimp only at hrun
          refine ⟨L, TL, Rset, TR, rfl, rfl, ?_⟩
          split_ifs at hrun <;> cases hrun <;> rfl

private lemma gridPopRun_bounds_and_closed {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ}
    (hM : 2 ≤ M) (hq : StrictMono q) (hd : ∀ j, d j ≠ 0) :
    ∀ {fuel : ℕ} {α₀ β₀ : ℝ} {S : Finset ℝ} {T : Finset (ℝ × ℝ)},
      0 ≤ α₀ → α₀ < β₀ → β₀ ≤ 1 → gridPopRun q d M R fuel α₀ β₀ = some (S, T) →
      (∀ p ∈ T, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1) ∧
        (∀ p ∈ T, (popLiveKinks q p.1 p.2).Nonempty →
          (p.1, pooledArgmax q d M p.1 p.2) ∈ T ∧ (pooledArgmax q d M p.1 p.2, p.2) ∈ T) := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ _ hrun; simp [gridPopRun] at hrun
  | succ k ih =>
      intro α₀ β₀ S T hα0 hαβ hβ1 hrun
      by_cases hV : (popLiveKinks q α₀ β₀).Nonempty
      · obtain ⟨L, TL, Rset, TR, hL, hR, hTeq⟩ := gridPopRun_succ_split hV hrun
        set c := pooledArgmax q d M α₀ β₀
        have hc_mem := (pooledArgmax_mem hM hαβ hq hd hV).1
        obtain ⟨hLb, hLc⟩ := ih hα0 hc_mem.1 (hc_mem.2.le.trans hβ1) hL
        obtain ⟨hRb, hRc⟩ := ih (hα0.trans hc_mem.1.le) hc_mem.2 hβ1 hR
        have hTL : TL ⊆ T := fun _ hx ↦
          hTeq ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
        have hTR : TR ⊆ T := fun _ hx ↦
          hTeq ▸ Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)
        refine ⟨fun p hp ↦ ?_, fun p hp hpV ↦ ?_⟩
        · rw [hTeq, Finset.mem_insert, Finset.mem_union] at hp
          rcases hp with rfl | (hmem | hmem)
          · exact ⟨hα0, hαβ, hβ1⟩
          · exact hLb p hmem
          · exact hRb p hmem
        · rw [hTeq, Finset.mem_insert, Finset.mem_union] at hp
          rcases hp with rfl | (hmem | hmem)
          · exact ⟨hTL (gridPopRun_mem_tree q d M R hL),
              hTR (gridPopRun_mem_tree q d M R hR)⟩
          · exact ⟨hTL (hLc p hmem hpV).1, hTL (hLc p hmem hpV).2⟩
          · exact ⟨hTR (hRc p hmem hpV).1, hTR (hRc p hmem hpV).2⟩
      · rw [gridPopRun, ite_eq_right hV] at hrun; cases hrun
        refine ⟨fun p hp ↦ ?_, fun p hp hpV ↦ ?_⟩ <;> rw [Finset.mem_singleton] at hp <;> subst hp
        · exact ⟨hα0, hαβ, hβ1⟩
        · exact absurd hpV hV

/-- Every node $(\alpha, \beta) \in \mathcal{T}_{M,R}(g)$ satisfies $0 \le \alpha < \beta \le 1$. -/
theorem gridPopTree_bounds {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ}
    (hM : 2 ≤ M) (hterm : GridPopTerminates q d M R) (hq : StrictMono q) (hd : ∀ j, d j ≠ 0) :
    ∀ p ∈ gridPopTree q d M R, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1 := by
  obtain ⟨_, hrun⟩ := gridPopRun_eq_of_gridPopTree hterm
  exact (gridPopRun_bounds_and_closed hM hq hd le_rfl (by norm_num) le_rfl hrun).1

/-- Closure of $\mathcal{T}_{M,R}(g)$ under population grid splits. -/
theorem gridPopTree_closed {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ}
    (hM : 2 ≤ M) (hterm : GridPopTerminates q d M R) (hq : StrictMono q) (hd : ∀ j, d j ≠ 0) :
    ∀ p ∈ gridPopTree q d M R, (popLiveKinks q p.1 p.2).Nonempty →
      (p.1, pooledArgmax q d M p.1 p.2) ∈ gridPopTree q d M R ∧
        (pooledArgmax q d M p.1 p.2, p.2) ∈ gridPopTree q d M R := by
  obtain ⟨_, hrun⟩ := gridPopRun_eq_of_gridPopTree hterm
  exact (gridPopRun_bounds_and_closed hM hq hd le_rfl (by norm_num) le_rfl hrun).2

private lemma gridPopRun_induction_aux {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ} (P : ℝ → ℝ → Prop) :
    ∀ {fuel : ℕ} {α₀ β₀ : ℝ} {S : Finset ℝ} {T T₀ : Finset (ℝ × ℝ)},
      gridPopRun q d M R fuel α₀ β₀ = some (S, T) → T ⊆ T₀ →
      (∀ α β, (α, β) ∈ T₀ → popLiveKinks q α β = ∅ → P α β) →
      (∀ α β, (α, β) ∈ T₀ → (popLiveKinks q α β).Nonempty →
        P α (pooledArgmax q d M α β) → P (pooledArgmax q d M α β) β → P α β) →
      ∀ α β, (α, β) ∈ T → P α β := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ hrun; simp [gridPopRun] at hrun
  | succ k ih =>
      intro α₀ β₀ S T T₀ hrun hsub hbase hstep
      by_cases hV : (popLiveKinks q α₀ β₀).Nonempty
      · obtain ⟨L, TL, Rset, TR, hL, hR, hTeq⟩ := gridPopRun_succ_split hV hrun
        set c := pooledArgmax q d M α₀ β₀
        have ihL := ih hL (fun _ hx ↦
          hsub (hTeq ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))) hbase hstep
        have ihR := ih hR (fun _ hx ↦
          hsub (hTeq ▸ Finset.mem_insert_of_mem (Finset.mem_union_right _ hx))) hbase hstep
        intro α β hmem; rw [hTeq, Finset.mem_insert, Finset.mem_union] at hmem
        rcases hmem with hroot | (hmemL | hmemR)
        · cases hroot
          exact hstep α₀ β₀ (hsub (hTeq ▸ Finset.mem_insert_self _ _)) hV
            (ihL α₀ c (gridPopRun_mem_tree q d M R hL))
            (ihR c β₀ (gridPopRun_mem_tree q d M R hR))
        · exact ihL α β hmemL
        · exact ihR α β hmemR
      · rw [gridPopRun, ite_eq_right hV] at hrun; cases hrun
        intro α β hmem; rw [Finset.mem_singleton] at hmem; cases hmem
        exact hbase α₀ β₀ (hsub (Finset.mem_singleton_self _))
          (Finset.not_nonempty_iff_eq_empty.mp hV)

/-- Bottom-up structural induction principle on nodes of the population LABS-Grid recursion tree
$\mathcal{T}_{M,R}(g)$. -/
theorem gridPopTree_induction {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ}
    (hterm : GridPopTerminates q d M R) (P : ℝ → ℝ → Prop)
    (hbase : ∀ α β, (α, β) ∈ gridPopTree q d M R → popLiveKinks q α β = ∅ → P α β)
    (hstep : ∀ α β, (α, β) ∈ gridPopTree q d M R → (popLiveKinks q α β).Nonempty →
      P α (pooledArgmax q d M α β) → P (pooledArgmax q d M α β) β → P α β) :
    ∀ α β, (α, β) ∈ gridPopTree q d M R → P α β := by
  obtain ⟨_, hrun⟩ := gridPopRun_eq_of_gridPopTree hterm
  exact gridPopRun_induction_aux P hrun Finset.Subset.rfl hbase hstep

private lemma gridPopRun_endpoint_aux {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ} :
    ∀ {fuel : ℕ} {α₀ β₀ : ℝ} {S : Finset ℝ} {T : Finset (ℝ × ℝ)},
      let E : ℝ → Prop := fun y ↦ y = 0 ∨ y = 1 ∨ (∃ l, y = q l) ∨
        ∃ p ∈ gridPopTree q d M R,
          (popLiveKinks q p.1 p.2).Nonempty ∧ y = pooledArgmax q d M p.1 p.2
      E α₀ → E β₀ → gridPopRun q d M R fuel α₀ β₀ = some (S, T) → T ⊆ gridPopTree q d M R →
      ∀ p ∈ T, E p.1 ∧ E p.2 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ E _ _ hrun; simp [gridPopRun] at hrun
  | succ k ih =>
      intro α₀ β₀ S T E hEα hEβ hrun hsub
      by_cases hV : (popLiveKinks q α₀ β₀).Nonempty
      · obtain ⟨L, TL, Rset, TR, hL, hR, hTeq⟩ := gridPopRun_succ_split hV hrun
        set c := pooledArgmax q d M α₀ β₀
        have hEc : E c :=
          Or.inr (Or.inr (Or.inr ⟨(α₀, β₀), hsub (hTeq ▸ Finset.mem_insert_self _ _), hV, rfl⟩))
        have hsubL : TL ⊆ gridPopTree q d M R := fun p hp ↦
          hsub (hTeq ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _ hp))
        have hsubR : TR ⊆ gridPopTree q d M R := fun p hp ↦
          hsub (hTeq ▸ Finset.mem_insert_of_mem (Finset.mem_union_right _ hp))
        intro p hp; rw [hTeq, Finset.mem_insert, Finset.mem_union] at hp
        rcases hp with rfl | (hpL | hpR)
        · exact ⟨hEα, hEβ⟩
        · exact ih hEα hEc hL hsubL p hpL
        · exact ih hEc hEβ hR hsubR p hpR
      · rw [gridPopRun, ite_eq_right hV] at hrun; cases hrun
        intro p hp; rw [Finset.mem_singleton.mp hp]; exact ⟨hEα, hEβ⟩

/-- Endpoint classification for $\mathcal{T}_{M,R}(g)$: every endpoint of a node in
$\mathcal{T}_{M,R}(g)$ is $0$, $1$, a kink $q_l$, or $c_M(p)$ at a non-empty node
$p \in \mathcal{T}_{M,R}(g)$. -/
theorem gridPopTree_endpoint_cases {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ}
    (hterm : GridPopTerminates q d M R) {α β : ℝ} (hmem : (α, β) ∈ gridPopTree q d M R)
    {x : ℝ} (hx : x ∈ ({α, β} : Set ℝ)) :
    x = 0 ∨ x = 1 ∨ (∃ l, x = q l) ∨
      ∃ p ∈ gridPopTree q d M R, (popLiveKinks q p.1 p.2).Nonempty ∧
        x = pooledArgmax q d M p.1 p.2 := by
  obtain ⟨_, hrun⟩ := gridPopRun_eq_of_gridPopTree hterm
  obtain ⟨hα, hβ⟩ := gridPopRun_endpoint_aux (Or.inl rfl) (Or.inr (Or.inl rfl))
    hrun Finset.Subset.rfl (α, β) hmem
  rcases Set.mem_insert_iff.mp hx with rfl | hxβ
  · exact hα
  · rw [Set.mem_singleton_iff.mp hxβ]; exact hβ

/-- Characterization of the re-test window $(\alpha', \beta')$ at a node $(\alpha, \beta)$ with
$c = c_M(\alpha, \beta) \in (\alpha, \beta)$: a kink $j$ lies in $V(\alpha', \beta')$ if and only
if $q_j = c$. In particular, Case A ($c \notin \mathrm{range}(q)$) gives
$V(\alpha', \beta') = \emptyset$, and Case B ($c = q_{j^*}$) gives
$V(\alpha', \beta') = \{j^*\}$. -/
theorem gridPopRetest_liveKinks_iff {N : ℕ} {q d : Fin N → ℝ} {M : ℕ} {α β : ℝ}
    (hc_mem : pooledArgmax q d M α β ∈ Set.Ioo α β) :
    let α' := gridPopRetestLeft q d M α β
    let β' := gridPopRetestRight q d M α β
    (α' < pooledArgmax q d M α β ∧ α ≤ α') ∧
      (pooledArgmax q d M α β < β' ∧ β' ≤ β) ∧
      (∀ j, j ∈ popLiveKinks q α' β' ↔ q j = pooledArgmax q d M α β) := by
  set c := pooledArgmax q d M α β
  set L := (popLiveKinks q α c).image q; set Rset := (popLiveKinks q c β).image q
  set α' := gridPopRetestLeft q d M α β; set β' := gridPopRetestRight q d M α β
  have hα' : α' < c ∧ α ≤ α' := by
    by_cases hL : L.Nonempty
    · have heq : α' = L.max' hL := by unfold α' gridPopRetestLeft; exact dite_eq_left hL
      rw [heq]; obtain ⟨jL, hjL, hjL_eq⟩ := Finset.mem_image.mp (Finset.max'_mem L hL)
      rw [← hjL_eq]; exact ⟨(mem_popLiveKinks.mp hjL).2, (mem_popLiveKinks.mp hjL).1.le⟩
    · have heq : α' = α := by unfold α' gridPopRetestLeft; exact dite_eq_right hL
      rw [heq]; exact ⟨hc_mem.1, le_rfl⟩
  have hβ' : c < β' ∧ β' ≤ β := by
    by_cases hR : Rset.Nonempty
    · have heq : β' = Rset.min' hR := by unfold β' gridPopRetestRight; exact dite_eq_left hR
      rw [heq]; obtain ⟨jR, hjR, hjR_eq⟩ := Finset.mem_image.mp (Finset.min'_mem Rset hR)
      rw [← hjR_eq]; exact ⟨(mem_popLiveKinks.mp hjR).1, (mem_popLiveKinks.mp hjR).2.le⟩
    · have heq : β' = β := by unfold β' gridPopRetestRight; exact dite_eq_right hR
      rw [heq]; exact ⟨hc_mem.2, le_rfl⟩
  refine ⟨hα', hβ', fun j ↦ ⟨fun h ↦ ?_, fun heq ↦ mem_popLiveKinks.mpr ⟨heq ▸ hα'.1, heq ▸ hβ'.1⟩⟩⟩
  obtain ⟨h1, h2⟩ := mem_popLiveKinks.mp h
  rcases lt_trichotomy (q j) c with hlt | heq | hgt
  · have hjL : q j ∈ L := Finset.mem_image_of_mem q (mem_popLiveKinks.mpr ⟨hα'.2.trans_lt h1, hlt⟩)
    have hα'_eq : α' = L.max' ⟨q j, hjL⟩ := by
      unfold α' gridPopRetestLeft; exact dite_eq_left ⟨q j, hjL⟩
    linarith [hα'_eq ▸ Finset.le_max' L _ hjL]
  · exact heq
  · have hjR : q j ∈ Rset :=
      Finset.mem_image_of_mem q (mem_popLiveKinks.mpr ⟨hgt, h2.trans_le hβ'.2⟩)
    have hβ'_eq : β' = Rset.min' ⟨q j, hjR⟩ := by
      unfold β' gridPopRetestRight; exact dite_eq_left ⟨q j, hjR⟩
    linarith [hβ'_eq ▸ Finset.min'_le Rset _ hjR]

/-- Every Case B re-test window $w \in \mathcal{R}_{M,R}(g)$ satisfies $0 \le w_1 < w_2 \le 1$
and contains a unique live kink $j^*$. -/
theorem gridPopRetestWindows_singleton {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ}
    (hM : 2 ≤ M) (hterm : GridPopTerminates q d M R) (hq : StrictMono q) (hd : ∀ j, d j ≠ 0)
    {w : ℝ × ℝ} (hw : w ∈ gridPopRetestWindows q d M R) :
    0 ≤ w.1 ∧ w.1 < w.2 ∧ w.2 ≤ 1 ∧ ∃ jstar : Fin N, popLiveKinks q w.1 w.2 = {jstar} := by
  obtain ⟨hwA, hwV⟩ := mem_gridPopRetestWindows.mp hw
  obtain ⟨p, hp_tree, hpV, _, rfl⟩ := mem_gridPopAllRetestWindows.mp hwA
  obtain ⟨hp0, hp_lt, hp1⟩ := gridPopTree_bounds hM hterm hq hd p hp_tree
  obtain ⟨hα', hβ', hiff⟩ := gridPopRetest_liveKinks_iff (q := q) (d := d) (M := M)
    (pooledArgmax_mem hM hp_lt hq hd hpV).1
  obtain ⟨jstar, hjstar⟩ := hwV
  have hqj : q jstar = pooledArgmax q d M p.1 p.2 := (hiff jstar).mp hjstar
  refine ⟨hp0.trans hα'.2, hα'.1.trans hβ'.1, hβ'.2.trans hp1, jstar, ?_⟩
  ext j; rw [hiff j, Finset.mem_singleton, ← hqj]; exact hq.injective.eq_iff

private lemma gridPopRun_eq_liveKinks_aux {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ}
    (hM : 2 ≤ M) (hR : 2 ≤ R) (hq : StrictMono q) (hd : ∀ j, d j ≠ 0) :
    ∀ {fuel : ℕ} {α₀ β₀ : ℝ} {S : Finset ℝ} {T : Finset (ℝ × ℝ)},
      α₀ < β₀ → gridPopRun q d M R fuel α₀ β₀ = some (S, T) →
      S = (popLiveKinks q α₀ β₀).image q ∧
        ∀ α β, (α, β) ∈ T → gridPop q d M R α β = (popLiveKinks q α β).image q := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ hrun; simp [gridPopRun] at hrun
  | succ k ih =>
      intro α₀ β₀ S T hαβ hrun; have hrun' := hrun; rw [gridPopRun] at hrun'
      by_cases hV : (popLiveKinks q α₀ β₀).Nonempty
      · rw [ite_eq_left hV] at hrun'; dsimp only at hrun'
        set c := pooledArgmax q d M α₀ β₀
        have hc_mem := (pooledArgmax_mem hM hαβ hq hd hV).1
        cases hL : gridPopRun q d M R k α₀ c with
        | none => rw [hL] at hrun'; simp at hrun'
        | some pL =>
            cases hRrun : gridPopRun q d M R k c β₀ with
            | none => rw [hL, hRrun] at hrun'; simp at hrun'
            | some pR =>
                rcases pL with ⟨L, TL⟩; rcases pR with ⟨Rset, TR⟩
                rw [hL, hRrun] at hrun'; dsimp only at hrun'
                obtain ⟨hL_eq, ihL⟩ := ih hc_mem.1 hL; obtain ⟨hR_eq, ihR⟩ := ih hc_mem.2 hRrun
                have hTeq : T = insert (α₀, β₀) (TL ∪ TR) := by
                  split_ifs at hrun' <;> cases hrun' <;> rfl
                have hroot_eq : S = (popLiveKinks q α₀ β₀).image q := by
                  by_cases hLR : L.Nonempty ∨ Rset.Nonempty
                  · rw [ite_eq_left hLR] at hrun'
                    set α' := if hLne : L.Nonempty then L.max' hLne else α₀
                    set β' := if hRne : Rset.Nonempty then Rset.min' hRne else β₀
                    have hα'_eq : α' = gridPopRetestLeft q d M α₀ β₀ := by
                      unfold gridPopRetestLeft; dsimp only [α']; simp only [hL_eq]
                    have hβ'_eq : β' = gridPopRetestRight q d M α₀ β₀ := by
                      unfold gridPopRetestRight; dsimp only [β']; simp only [hR_eq]
                    obtain ⟨hα'_b, hβ'_b, hretest⟩ :=
                      gridPopRetest_liveKinks_iff (q := q) (d := d) (M := M) hc_mem
                    rw [← hα'_eq] at hα'_b hretest; rw [← hβ'_eq] at hβ'_b hretest
                    by_cases hV' : (popLiveKinks q α' β').Nonempty
                    · rw [ite_eq_left hV'] at hrun'; cases hrun'
                      obtain ⟨jstar, hjstar⟩ := hV'
                      have hqj : q jstar = pooledArgmax q d M α₀ β₀ := (hretest jstar).mp hjstar
                      have hsing : popLiveKinks q α' β' = {jstar} := by
                        ext j; rw [hretest j, Finset.mem_singleton, ← hqj]
                        exact hq.injective.eq_iff
                      rw [(pooledArgmax_singleton hR (hα'_b.1.trans hβ'_b.1) hq hd hsing).1, hqj,
                        hL_eq, hR_eq]; ext x
                      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
                        mem_popLiveKinks]
                      refine ⟨?_, fun ⟨j, ⟨h1, h2⟩, hx⟩ ↦ ?_⟩
                      · rintro ((⟨j, ⟨h1, h2⟩, rfl⟩ | rfl) | ⟨j, ⟨h1, h2⟩, rfl⟩)
                        · exact ⟨j, ⟨h1, h2.trans hc_mem.2⟩, rfl⟩
                        · exact ⟨jstar, ⟨hα'_b.2.trans_lt (hqj ▸ hα'_b.1),
                            (hqj ▸ hβ'_b.1).trans_le hβ'_b.2⟩, hqj⟩
                        · exact ⟨j, ⟨hc_mem.1.trans h1, h2⟩, rfl⟩
                      · subst hx; rcases lt_trichotomy (q j) c with hlt | heq | hgt
                        · exact Or.inl (Or.inl ⟨j, ⟨h1, hlt⟩, rfl⟩)
                        · exact Or.inl (Or.inr heq)
                        · exact Or.inr ⟨j, ⟨hgt, h2⟩, rfl⟩
                    · rw [ite_eq_right hV'] at hrun'; cases hrun'
                      have hne_c : ∀ j, q j ≠ c := fun j heq ↦ hV' ⟨j, (hretest j).mpr heq⟩
                      rw [hL_eq, hR_eq]; ext x
                      simp only [Finset.mem_union, Finset.mem_image, mem_popLiveKinks]
                      refine ⟨?_, fun ⟨j, ⟨h1, h2⟩, hx⟩ ↦ ?_⟩
                      · rintro (⟨j, ⟨h1, h2⟩, rfl⟩ | ⟨j, ⟨h1, h2⟩, rfl⟩)
                        · exact ⟨j, ⟨h1, h2.trans hc_mem.2⟩, rfl⟩
                        · exact ⟨j, ⟨hc_mem.1.trans h1, h2⟩, rfl⟩
                      · subst hx; rcases lt_trichotomy (q j) c with hlt | heq | hgt
                        · exact Or.inl ⟨j, ⟨h1, hlt⟩, rfl⟩
                        · exact absurd heq (hne_c j)
                        · exact Or.inr ⟨j, ⟨hgt, h2⟩, rfl⟩
                  · rw [ite_eq_right hLR] at hrun'; cases hrun'
                    obtain ⟨hnL, hnR⟩ := not_or.mp hLR
                    have hVL : popLiveKinks q α₀ c = ∅ := Finset.not_nonempty_iff_eq_empty.mp
                      fun ⟨j, hj⟩ ↦ hnL ⟨q j, hL_eq ▸ Finset.mem_image_of_mem q hj⟩
                    have hVR : popLiveKinks q c β₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp
                      fun ⟨j, hj⟩ ↦ hnR ⟨q j, hR_eq ▸ Finset.mem_image_of_mem q hj⟩
                    obtain ⟨jstar, hjstar⟩ := hV
                    have hqj : q jstar = c := by
                      have hb := mem_popLiveKinks.mp hjstar
                      rcases lt_trichotomy (q jstar) c with hlt | heq | hgt
                      · exact absurd (mem_popLiveKinks.mpr ⟨hb.1, hlt⟩) (by rw [hVL]; simp)
                      · exact heq
                      · exact absurd (mem_popLiveKinks.mpr ⟨hgt, hb.2⟩) (by rw [hVR]; simp)
                    have hVsing : popLiveKinks q α₀ β₀ = {jstar} := by
                      ext j; rw [mem_popLiveKinks, Finset.mem_singleton]
                      refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun heq ↦ heq ▸ mem_popLiveKinks.mp hjstar⟩
                      rcases lt_trichotomy (q j) c with hlt | heq | hgt
                      · exact absurd (mem_popLiveKinks.mpr ⟨h1, hlt⟩) (by rw [hVL]; simp)
                      · exact hq.injective (heq.trans hqj.symm)
                      · exact absurd (mem_popLiveKinks.mpr ⟨hgt, h2⟩) (by rw [hVR]; simp)
                    rw [hVsing, Finset.image_singleton, hqj]
                refine ⟨hroot_eq, fun α β hmem ↦ ?_⟩
                rw [hTeq, Finset.mem_insert, Finset.mem_union] at hmem
                rcases hmem with hroot | (hTL | hTR)
                · cases hroot; rw [gridPop_eq_of_gridPopRun hrun, hroot_eq]
                · exact ihL α β hTL
                · exact ihR α β hTR
      · rw [ite_eq_right hV] at hrun'; cases hrun'
        have hroot_eq : (∅ : Finset ℝ) = (popLiveKinks q α₀ β₀).image q := by
          rw [Finset.not_nonempty_iff_eq_empty.mp hV, Finset.image_empty]
        refine ⟨hroot_eq, fun α β hmem ↦ ?_⟩
        rw [Finset.mem_singleton] at hmem; cases hmem
        rw [gridPop_eq_of_gridPopRun hrun, hroot_eq]

/-- Exact population recovery for LABS-Grid: under termination of $\mathrm{POP}_{M,R}$ with
$M, R \ge 2$, $\mathrm{POP}_{M,R}(\alpha, \beta) = \{q_j : j \in V(\alpha, \beta)\}$ at every
node $(\alpha, \beta) \in \mathcal{T}_{M,R}(g)$. -/
theorem gridPop_eq_liveKinks {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ}
    (hM : 2 ≤ M) (hR : 2 ≤ R) (hterm : GridPopTerminates q d M R) (hq : StrictMono q)
    (_hq01 : ∀ j, q j ∈ Set.Ioo 0 1) (hd : ∀ j, d j ≠ 0) :
    ∀ α β, (α, β) ∈ gridPopTree q d M R →
      gridPop q d M R α β = (popLiveKinks q α β).image q := by
  obtain ⟨_, hrun⟩ := gridPopRun_eq_of_gridPopTree hterm
  exact (gridPopRun_eq_liveKinks_aux hM hR hq hd (by norm_num : (0 : ℝ) < 1) hrun).2

/-- Root specialization of exact population recovery for LABS-Grid: when all kinks lie in $(0, 1)$,
$\mathrm{POP}_{M,R}(0, 1) = \{q_0, \ldots, q_{N-1}\}$. -/
theorem gridPop_root_eq_image {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ}
    (hM : 2 ≤ M) (hR : 2 ≤ R) (hterm : GridPopTerminates q d M R) (hq : StrictMono q)
    (hq01 : ∀ j, q j ∈ Set.Ioo 0 1) (hd : ∀ j, d j ≠ 0) :
    gridPop q d M R 0 1 = Finset.univ.image q := by
  obtain ⟨_, hrun⟩ := gridPopRun_eq_of_gridPopTree hterm
  rw [gridPop_eq_liveKinks hM hR hterm hq hq01 hd 0 1 (gridPopRun_mem_tree q d M R hrun)]
  congr 1; ext j; simp only [mem_popLiveKinks, Finset.mem_univ, iff_true]; exact hq01 j

end GridPopulationRecursion

section TwoPointEquivalence

/-- Characterization of `gridIndexPairs 2` as `{(0, 1)}`. -/
theorem gridIndexPairs_two : gridIndexPairs 2 = {(⟨0, by omega⟩, ⟨1, by omega⟩)} := by
  ext ⟨i, j⟩; rw [mem_gridIndexPairs, Finset.mem_singleton]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hlt : i.1 < j.1 := h; have hi : i.1 < 2 := i.2; have hj : j.1 < 2 := j.2
    exact Prod.ext (Fin.ext (show i.1 = 0 by omega)) (Fin.ext (show j.1 = 1 by omega))
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact Fin.mk_lt_mk.mpr (by omega)

/-- At $M = 2$, the pooled profile $\bar D^{(2)}_{\alpha\beta}(v)$ equals
$|\bar D_{\alpha\beta}(v)|$. -/
theorem pooledProfile_two_eq {N : ℕ} (q d : Fin N → ℝ) (α β v : ℝ) :
    pooledProfile q d 2 α β v = |popProfile q d α β v| := by
  rw [pooledProfile_def, dite_eq_left (gridIndexPairs_nonempty_iff.mpr le_rfl)]
  simp only [gridIndexPairs_two, Finset.sup'_singleton]
  rw [rescaledGridPoint_zero α β (by omega), rescaledGridPoint_last α β le_rfl]

/-- At $M = 2$, the pooled amplitude $\Lambda_2(\alpha, \beta)$ equals $\Lambda(\alpha, \beta)$. -/
theorem pooledAmplitude_two_eq {N : ℕ} (q d : Fin N → ℝ) (α β : ℝ) :
    pooledAmplitude q d 2 α β = popAmplitude q d α β := by
  rw [pooledAmplitude_def, popAmplitude_def]
  congr 1; ext y; simp only [Set.mem_image, pooledProfile_two_eq]

/-- At $M = 2$, the pooled maximizer $c_2(\alpha, \beta)$ equals $c(\alpha, \beta)$. -/
theorem pooledArgmax_two_eq {N : ℕ} (q d : Fin N → ℝ) (α β : ℝ) :
    pooledArgmax q d 2 α β = popArgmax q d α β := by
  rw [pooledArgmax_def, popArgmax_def]
  congr 1; ext v; simp only [Set.mem_ofPred_eq, pooledProfile_two_eq, pooledAmplitude_two_eq]

private lemma popRun_succ' {N : ℕ} (q d : Fin N → ℝ) (k : ℕ) (α β : ℝ) :
    popRun q d (k + 1) α β =
      if (popLiveKinks q α β).Nonempty then
        let c := popArgmax q d α β
        match popRun q d k α c, popRun q d k c β with
        | some (L, TL), some (R, TR) =>
          let T := insert (α, β) (TL ∪ TR)
          if L.Nonempty ∨ R.Nonempty then
            let α' := if hL : L.Nonempty then L.max' hL else α
            let β' := if hR : R.Nonempty then R.min' hR else β
            if (popLiveKinks q α' β').Nonempty then
              some (L ∪ {popArgmax q d α' β'} ∪ R, T)
            else
              some (L ∪ R, T)
          else
            some ({c}, T)
        | _, _ => none
      else
        some (∅, {(α, β)}) := rfl

private lemma gridPopRun_succ' {N : ℕ} (q d : Fin N → ℝ) (M R k : ℕ) (α β : ℝ) :
    gridPopRun q d M R (k + 1) α β =
      if (popLiveKinks q α β).Nonempty then
        let c := pooledArgmax q d M α β
        match gridPopRun q d M R k α c, gridPopRun q d M R k c β with
        | some (L, TL), some (Rset, TR) =>
          let T := insert (α, β) (TL ∪ TR)
          if L.Nonempty ∨ Rset.Nonempty then
            let α' := if hL : L.Nonempty then L.max' hL else α
            let β' := if hR : Rset.Nonempty then Rset.min' hR else β
            if (popLiveKinks q α' β').Nonempty then
              some (L ∪ {pooledArgmax q d R α' β'} ∪ Rset, T)
            else some (L ∪ Rset, T)
          else some ({c}, T)
        | _, _ => none
      else some (∅, {(α, β)}) := rfl

private lemma gridPopRun_two_two_eq_popRun {N : ℕ} (q d : Fin N → ℝ) (fuel : ℕ) (α β : ℝ) :
    gridPopRun q d 2 2 fuel α β = popRun q d fuel α β := by
  induction fuel generalizing α β with
  | zero => rfl
  | succ k ih =>
      rw [gridPopRun_succ', popRun_succ']
      by_cases hV : (popLiveKinks q α β).Nonempty
      · rw [ite_eq_left hV, ite_eq_left hV]; dsimp only; rw [pooledArgmax_two_eq, ih, ih]
        cases popRun q d k α (popArgmax q d α β) with
        | none => rfl
        | some pL =>
            cases popRun q d k (popArgmax q d α β) β with
            | none => rfl
            | some pR =>
                rcases pL with ⟨L, TL⟩; rcases pR with ⟨Rset, TR⟩; dsimp only
                split_ifs <;> simp only [pooledArgmax_two_eq]
      · rw [ite_eq_right hV, ite_eq_right hV]

/-- At $M = R = 2$, `GridPopTerminates` is equivalent to `PopTerminates`. -/
theorem GridPopTerminates_two_two_iff {N : ℕ} (q d : Fin N → ℝ) :
    GridPopTerminates q d 2 2 ↔ PopTerminates q d := by
  rw [GridPopTerminates_def, PopTerminates_def]; simp only [gridPopRun_two_two_eq_popRun]

/-- At $M = R = 2$, the population grid change-point set $\mathrm{POP}_{2,2}(\alpha, \beta)$ equals
$\mathrm{POP}(\alpha, \beta)$. -/
theorem gridPop_two_two_eq {N : ℕ} (q d : Fin N → ℝ) (α β : ℝ) :
    gridPop q d 2 2 α β = pop q d α β := by
  classical
  by_cases hex : ∃ fuel, (popRun q d fuel α β).isSome
  · have hexG : ∃ fuel, (gridPopRun q d 2 2 fuel α β).isSome := by
      simpa only [gridPopRun_two_two_eq_popRun] using hex
    obtain ⟨res, hres⟩ := Option.isSome_iff_exists.mp (Classical.choose_spec hex)
    obtain ⟨resG, hresG⟩ := Option.isSome_iff_exists.mp (Classical.choose_spec hexG)
    have hres' : gridPopRun q d 2 2 (Classical.choose hex) α β = some res :=
      (gridPopRun_two_two_eq_popRun q d _ α β).trans hres
    have heq : resG = res := Option.some.inj
      ((gridPopRun_mono q d 2 2 (le_max_left _ _) hresG).symm.trans
        (gridPopRun_mono q d 2 2 (le_max_right _ _) hres'))
    have hg_def : gridPop q d 2 2 α β = (Option.get _ (Classical.choose_spec hexG)).1 :=
      dite_eq_left hexG
    have hp_def : pop q d α β = (Option.get _ (Classical.choose_spec hex)).1 :=
      dite_eq_left hex
    rw [hg_def, hp_def]
    simp only [hresG, hres, Option.get_some, heq]
  · have hexG : ¬ ∃ fuel, (gridPopRun q d 2 2 fuel α β).isSome := by
      simpa only [gridPopRun_two_two_eq_popRun] using hex
    have hg_def : gridPop q d 2 2 α β = ∅ := dite_eq_right hexG
    have hp_def : pop q d α β = ∅ := dite_eq_right hex
    rw [hg_def, hp_def]

/-- At $M = R = 2$, the population grid recursion tree $\mathcal{T}_{2,2}(g)$ equals
$\mathcal{T}(g)$. -/
theorem gridPopTree_two_two_eq {N : ℕ} (q d : Fin N → ℝ) :
    gridPopTree q d 2 2 = popTree q d := by
  classical
  by_cases hterm : PopTerminates q d
  · have htermG := (GridPopTerminates_two_two_iff q d).mpr hterm
    obtain ⟨_, hrunG⟩ := gridPopRun_eq_of_gridPopTree htermG
    have hterm' : ∃ fuel, (popRun q d fuel 0 1).isSome := hterm
    obtain ⟨res, hres⟩ := Option.isSome_iff_exists.mp (Classical.choose_spec hterm')
    have hresG : gridPopRun q d 2 2 (Classical.choose hterm') 0 1 = some res :=
      (gridPopRun_two_two_eq_popRun q d _ 0 1).trans hres
    have heq : (gridPop q d 2 2 0 1, gridPopTree q d 2 2) = res := Option.some.inj
      ((gridPopRun_mono q d 2 2 (le_max_left _ _) hrunG).symm.trans
        (gridPopRun_mono q d 2 2 (le_max_right _ _) hresG))
    have hp_def : popTree q d = (Option.get _ (Classical.choose_spec hterm)).2 :=
      dite_eq_left hterm
    rw [hp_def]; simp only [hres, Option.get_some]; exact congrArg Prod.snd heq
  · have hgt_def : gridPopTree q d 2 2 = ∅ :=
      dite_eq_right (fun h ↦ hterm ((GridPopTerminates_two_two_iff q d).mp h))
    have hp_def : popTree q d = ∅ := dite_eq_right hterm
    rw [hgt_def, hp_def]

end TwoPointEquivalence

end Papers.arxiv_2608_21122

end

end
