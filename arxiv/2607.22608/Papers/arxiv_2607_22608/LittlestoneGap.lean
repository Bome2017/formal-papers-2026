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

public import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.VCDimension
public import Papers.arxiv_2607_22608.ProperRepair
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Littlestone Dimension and Tight Gaps (Section 3 of `arXiv:2607.22608`)

This module formalizes Section 3 (`sec:ldim`) of Yushan Li, *Learnable Predictions Need Not Be
Actionable: Proper Repair Dimension for Online Buying* (`arXiv:2607.22608`).

## Main definitions

* `Papers.arxiv_2607_22608.recursiveLdim`: the recursive Littlestone dimension `Ldim(V)` on
  finite binary version spaces (Definition 3.1), proved equal to the canonical `CslibFrontier`
  `littlestoneDim` (`natCast_recursiveLdim_eq_littlestoneDim`).
* `Papers.arxiv_2607_22608.fullClass`: the full Boolean class `C_d = {0, 1}^{[d]}`.
* `Papers.arxiv_2607_22608.universalClass`: the universal coordinate class
  `U_n ⊆ {0, 1}^{2^{[n]}}`.

## Main results

* `Papers.arxiv_2607_22608.natCast_recursiveLdim_eq_littlestoneDim`: equivalence between the
  paper's recursive `Ldim(V)` and `CslibFrontier`'s `littlestoneDim (V : Set (X → Bool))`.
* `Papers.arxiv_2607_22608.ldim_le_prd_le_card_sub_one`: Theorem 3.2 (`thm:ldim-prd`),
  `Ldim(H) ≤ PRD(H) ≤ |H| - 1`.
* `Papers.arxiv_2607_22608.full_class_equality`: Theorem 3.3 (`thm:full-class`),
  `Ldim(C_d) = PRD(C_d) = d`.
* `Papers.arxiv_2607_22608.universal_coordinate_class`: Theorem 3.4
  (`thm:universal-coordinate`), `PRD(U_n) = n - 1` and `Ldim(U_n) = ⌊log₂ n⌋` for `n ≥ 1`.
* `Papers.arxiv_2607_22608.exponential_gap`: Corollary 3.5 (`cor:exp-gap`),
  `Ldim(U_{2^d}) = d` and `PRD(U_{2^d}) = 2^d - 1`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2607_22608

open Cslib.MachineLearning.OnlineLearning.MistakeBound
  (HasMistakeTree hasMistakeTree_zero hasMistakeTree_succ_bool littlestoneDim
   littlestoneDim_empty littlestoneDim_le_iff le_littlestoneDim_of_hasMistakeTree
   littlestoneDim_le_log_card littlestoneDim_univ)

universe u
variable {X : Type u}

/-! ### Recursive Littlestone dimension (Definition 3.1) -/

/-- The finite set of nonempty binary split pairs `(V_{x, false}, V_{x, true})` of `V`. Both
components are strict subsets of `V`, making `splittingPairs V` finite even for infinite `X`. -/
noncomputable def splittingPairs (V : Finset (X → Bool)) :
    Finset (Finset (X → Bool) × Finset (X → Bool)) := by
  classical
  exact (V.ssubsets ×ˢ V.ssubsets).filter fun p =>
    p.1.Nonempty ∧ p.2.Nonempty ∧ ∃ x : X, p.1 = restrict V x false ∧ p.2 = restrict V x true

/-- Both halves of a pair in `splittingPairs V` have strictly smaller cardinality than `V`. -/
private theorem card_fst_lt_of_mem_splittingPairs {V : Finset (X → Bool)}
    {p : Finset (X → Bool) × Finset (X → Bool)} (hp : p ∈ splittingPairs V) :
    p.1.card < V.card := by
  classical
  simp only [splittingPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_ssubsets] at hp
  exact Finset.card_lt_card hp.1.1

private theorem card_snd_lt_of_mem_splittingPairs {V : Finset (X → Bool)}
    {p : Finset (X → Bool) × Finset (X → Bool)} (hp : p ∈ splittingPairs V) :
    p.2.card < V.card := by
  classical
  simp only [splittingPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_ssubsets] at hp
  exact Finset.card_lt_card hp.1.2

/-- Membership characterization for `splittingPairs V`. -/
theorem mem_splittingPairs_iff {V : Finset (X → Bool)}
    {p : Finset (X → Bool) × Finset (X → Bool)} :
    p ∈ splittingPairs V ↔
      p.1.Nonempty ∧ p.2.Nonempty ∧
        ∃ x : X, p.1 = restrict V x false ∧ p.2 = restrict V x true := by
  classical
  simp only [splittingPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_ssubsets,
    and_iff_right_iff_imp]
  rintro ⟨⟨g₀, hg₀⟩, ⟨g₁, hg₁⟩, x, hp1, hp2⟩
  rw [hp1] at hg₀ ⊢
  rw [hp2] at hg₁ ⊢
  constructor
  · refine Finset.ssubset_iff_subset_ne.mpr ⟨restrict_subset V x false, fun heq => ?_⟩
    have h1 : g₁ ∈ restrict V x false := heq.symm ▸ (mem_restrict.mp hg₁).1
    have hfalse : g₁ x = false := (mem_restrict.mp h1).2
    have htrue : g₁ x = true := (mem_restrict.mp hg₁).2
    exact Bool.false_ne_true (hfalse.symm.trans htrue)
  · refine Finset.ssubset_iff_subset_ne.mpr ⟨restrict_subset V x true, fun heq => ?_⟩
    have h0 : g₀ ∈ restrict V x true := heq.symm ▸ (mem_restrict.mp hg₀).1
    have htrue : g₀ x = true := (mem_restrict.mp h0).2
    have hfalse : g₀ x = false := (mem_restrict.mp hg₀).2
    exact Bool.false_ne_true (hfalse.symm.trans htrue)

/-- Any point `x` with both `V_{x, false}` and `V_{x, true}` nonempty produces a member of
`splittingPairs V`. -/
theorem restrict_pair_mem_splittingPairs {V : Finset (X → Bool)} {x : X}
    (h0 : (restrict V x false).Nonempty) (h1 : (restrict V x true).Nonempty) :
    (restrict V x false, restrict V x true) ∈ splittingPairs V :=
  mem_splittingPairs_iff.mpr ⟨h0, h1, x, rfl, rfl⟩

/-- **Definition 3.1 (Recursive Littlestone dimension)**: For a finite binary version space `V`,
`Ldim(V) = 0` if no point `x` makes both `V_{x, false}` and `V_{x, true}` nonempty; otherwise
`Ldim(V) = 1 + max_{x : V_{x, 0} ≠ ∅, V_{x, 1} ≠ ∅} min(Ldim(V_{x, 0}), Ldim(V_{x, 1}))`. -/
noncomputable def recursiveLdim (V : Finset (X → Bool)) : ℕ :=
  (splittingPairs V).attach.sup fun p =>
    1 + min (recursiveLdim p.1.1) (recursiveLdim p.1.2)
termination_by V.card
decreasing_by
  · exact card_fst_lt_of_mem_splittingPairs p.2
  · exact card_snd_lt_of_mem_splittingPairs p.2

/-- Unfolding equation for `recursiveLdim V`. -/
theorem recursiveLdim_eq_sup (V : Finset (X → Bool)) :
    recursiveLdim V =
      (splittingPairs V).sup fun p => 1 + min (recursiveLdim p.1) (recursiveLdim p.2) := by
  rw [recursiveLdim]
  exact Finset.sup_attach (splittingPairs V)
    (fun p => 1 + min (recursiveLdim p.1) (recursiveLdim p.2))

/-- `recursiveLdim ∅ = 0`. -/
@[simp]
theorem recursiveLdim_empty : recursiveLdim (∅ : Finset (X → Bool)) = 0 := by
  rw [recursiveLdim_eq_sup]
  have hempty : splittingPairs (∅ : Finset (X → Bool)) = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    obtain ⟨h1, _, _, hp1, _⟩ := mem_splittingPairs_iff.mp hp
    rw [restrict_empty] at hp1
    exact Finset.not_nonempty_empty (hp1 ▸ h1)
  simp [hempty]

/-- Lower bound from a splitting point `x`. -/
theorem succ_min_recursiveLdim_le {V : Finset (X → Bool)} {x : X}
    (h0 : (restrict V x false).Nonempty) (h1 : (restrict V x true).Nonempty) :
    1 + min (recursiveLdim (restrict V x false)) (recursiveLdim (restrict V x true)) ≤
      recursiveLdim V := by
  conv_rhs => rw [recursiveLdim_eq_sup]
  exact Finset.le_sup (f := fun p => 1 + min (recursiveLdim p.1) (recursiveLdim p.2))
    (restrict_pair_mem_splittingPairs h0 h1)

/-- If `recursiveLdim V > 0`, some splitting point `x` attains the recursion maximum. -/
theorem exists_split_recursiveLdim_eq {V : Finset (X → Bool)} (hpos : 0 < recursiveLdim V) :
    ∃ x : X, (restrict V x false).Nonempty ∧ (restrict V x true).Nonempty ∧
      recursiveLdim V =
        1 + min (recursiveLdim (restrict V x false)) (recursiveLdim (restrict V x true)) := by
  have hne : (splittingPairs V).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [recursiveLdim_eq_sup, hempty] at hpos
    simp at hpos
  obtain ⟨p, hp, hmax⟩ := Finset.exists_mem_eq_sup (splittingPairs V) hne
    (fun q => 1 + min (recursiveLdim q.1) (recursiveLdim q.2))
  obtain ⟨h0, h1, x, hp1, hp2⟩ := mem_splittingPairs_iff.mp hp
  refine ⟨x, hp1 ▸ h0, hp2 ▸ h1, ?_⟩
  rw [recursiveLdim_eq_sup, hmax, hp1, hp2]

/-- Characterization of `HasMistakeTree d V` via `recursiveLdim V` for nonempty `V`. -/
theorem le_recursiveLdim_iff_hasMistakeTree {V : Finset (X → Bool)} (hV : V.Nonempty) (d : ℕ) :
    d ≤ recursiveLdim V ↔ HasMistakeTree d (V : Set (X → Bool)) := by
  induction hn : V.card using Nat.strong_induction_on generalizing V d with
  | ind n ih =>
    cases d with
    | zero =>
      simp only [Nat.zero_le, hasMistakeTree_zero, Finset.coe_nonempty, hV]
    | succ d =>
      rw [hasMistakeTree_succ_bool]
      constructor
      · intro hd
        have hpos : 0 < recursiveLdim V := by omega
        obtain ⟨x, h0, h1, heq⟩ := exists_split_recursiveLdim_eq hpos
        refine ⟨x, fun b => ?_⟩
        rw [← coe_restrict]
        have hp := restrict_pair_mem_splittingPairs h0 h1
        cases b
        · have hlt : (restrict V x false).card < n := hn ▸ card_fst_lt_of_mem_splittingPairs hp
          exact (ih _ hlt h0 d rfl).mp (by omega)
        · have hlt : (restrict V x true).card < n := hn ▸ card_snd_lt_of_mem_splittingPairs hp
          exact (ih _ hlt h1 d rfl).mp (by omega)
      · rintro ⟨x, hx⟩
        have h0_tree : HasMistakeTree d (restrict V x false : Set (X → Bool)) := by
          rw [coe_restrict]; exact hx false
        have h1_tree : HasMistakeTree d (restrict V x true : Set (X → Bool)) := by
          rw [coe_restrict]; exact hx true
        have h0 : (restrict V x false).Nonempty := Finset.coe_nonempty.mp h0_tree.nonempty
        have h1 : (restrict V x true).Nonempty := Finset.coe_nonempty.mp h1_tree.nonempty
        have hp := restrict_pair_mem_splittingPairs h0 h1
        have h0le : d ≤ recursiveLdim (restrict V x false) :=
          (ih _ (hn ▸ card_fst_lt_of_mem_splittingPairs hp) h0 d rfl).mpr h0_tree
        have h1le : d ≤ recursiveLdim (restrict V x true) :=
          (ih _ (hn ▸ card_snd_lt_of_mem_splittingPairs hp) h1 d rfl).mpr h1_tree
        have hstep := succ_min_recursiveLdim_le h0 h1
        omega

/-- Exact bridge between the paper's recursive Littlestone dimension `recursiveLdim V` and
`CslibFrontier`'s canonical `littlestoneDim (V : Set (X → Bool))`. -/
theorem natCast_recursiveLdim_eq_littlestoneDim (V : Finset (X → Bool)) :
    (recursiveLdim V : ℕ∞) = littlestoneDim (V : Set (X → Bool)) := by
  rcases V.eq_empty_or_nonempty with rfl | hV
  · simp [littlestoneDim_empty]
  · apply le_antisymm
    · exact le_littlestoneDim_of_hasMistakeTree
        ((le_recursiveLdim_iff_hasMistakeTree hV _).mp le_rfl)
    · refine littlestoneDim_le_iff.mpr fun d hd => ?_
      exact_mod_cast (le_recursiveLdim_iff_hasMistakeTree hV d).mpr hd

/-! ### Comparison between PRD and Littlestone dimension (Theorem 3.2) -/

/-- Upper bound of Theorem 3.2: every finite version space satisfies `D(V) ≤ |V| - 1`. -/
theorem repairDim_le_card_sub_one (V : Finset (X → Bool)) :
    repairDim V ≤ V.card - 1 := by
  induction hn : V.card using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    rcases le_or_gt V.card 1 with hle | hgt
    · rw [repairDim_eq_zero_of_card_le_one hle]
      exact Nat.zero_le _
    · have hV : V.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨h, hh⟩ := hV
      refine (repairDim_le_pairRepairDim hh).trans ?_
      rw [pairRepairDim_le_iff]
      intro W hW
      have hWlt : W.card < n := hn ▸ card_lt_of_mem_legalEliminations hW
      have hWpos : 0 < W.card := (nonempty_of_mem_legalEliminations hW).card_pos
      have hih : repairDim W ≤ W.card - 1 := ih W.card hWlt W rfl
      omega

/-- Lower bound of Theorem 3.2: every finite version space satisfies `Ldim(V) ≤ D(V)`. -/
theorem recursiveLdim_le_repairDim (V : Finset (X → Bool)) :
    recursiveLdim V ≤ repairDim V := by
  induction hn : V.card using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos (recursiveLdim V) with hzero | hpos
    · rw [hzero]; exact Nat.zero_le _
    · obtain ⟨x, h0, h1, heq⟩ := exists_split_recursiveLdim_eq hpos
      have hV : V.Nonempty := h0.mono (restrict_subset V x false)
      rw [le_repairDim_iff hV]
      intro h hh
      set b := !(h x)
      have hne : h x ≠ b := by simp [b]
      have hWb_ne : (restrict V x b).Nonempty := by
        cases hx : h x <;> simp [b, hx, h0, h1]
      have hWmem : restrict V x b ∈ legalEliminations V h :=
        restrict_mem_legalEliminations hh hne hWb_ne
      have hWlt : (restrict V x b).card < n := hn ▸ card_lt_of_mem_legalEliminations hWmem
      have hih : recursiveLdim (restrict V x b) ≤ repairDim (restrict V x b) :=
        ih _ hWlt _ rfl
      have hmin_le :
          min (recursiveLdim (restrict V x false)) (recursiveLdim (restrict V x true)) ≤
            recursiveLdim (restrict V x b) := by
        cases hb : b
        · exact min_le_left _ _
        · exact min_le_right _ _
      have hstep : 1 + repairDim (restrict V x b) ≤ pairRepairDim V h :=
        succ_repairDim_le_pairRepairDim hWmem
      omega

/-- **Theorem 3.2 (Proper repair dimension versus Littlestone dimension, `thm:ldim-prd`)**:
Every finite binary concept class `H` satisfies `Ldim(H) ≤ PRD(H) ≤ |H| - 1`. -/
theorem ldim_le_prd_le_card_sub_one (H : Finset (X → Bool)) :
    recursiveLdim H ≤ prd H ∧ prd H ≤ H.card - 1 := by
  rw [prd_eq_repairDim]
  exact ⟨recursiveLdim_le_repairDim H, repairDim_le_card_sub_one H⟩

/-- Corollary in terms of `CslibFrontier`'s `littlestoneDim`: `littlestoneDim H ≤ PRD(H)`. -/
theorem littlestoneDim_le_prd (H : Finset (X → Bool)) :
    littlestoneDim (H : Set (X → Bool)) ≤ (prd H : ℕ∞) := by
  rw [← natCast_recursiveLdim_eq_littlestoneDim, prd_eq_repairDim]
  exact_mod_cast recursiveLdim_le_repairDim H

/-! ### Full Boolean class `C_d = {0, 1}^{[d]}` (Theorem 3.3) -/

/-- The full binary concept class `C_d = {0, 1}^{[d]}` on `Fin d` (Theorem 3.3). -/
def fullClass (d : ℕ) : Finset (Fin d → Bool) :=
  Finset.univ

/-- Every binary function on `Fin d` belongs to `fullClass d`. -/
@[simp]
theorem mem_fullClass {d : ℕ} (h : Fin d → Bool) : h ∈ fullClass d :=
  Finset.mem_univ h

/-- The partial-assignment subcube `C(σ) = {h ∈ C_d | h|_J = σ}` fixing coordinates `J`. -/
def partialCube {d : ℕ} (J : Finset (Fin d)) (σ : Fin d → Bool) : Finset (Fin d → Bool) :=
  Finset.univ.filter fun h => ∀ j ∈ J, h j = σ j

/-- `partialCube J σ` is always nonempty (witnessed by `σ`). -/
theorem partialCube_nonempty {d : ℕ} (J : Finset (Fin d)) (σ : Fin d → Bool) :
    (partialCube J σ).Nonempty :=
  ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩⟩

/-- When `J = Finset.univ`, `partialCube Finset.univ σ` is the singleton `{σ}`. -/
private theorem partialCube_univ_card {d : ℕ} (σ : Fin d → Bool) :
    (partialCube (Finset.univ : Finset (Fin d)) σ).card = 1 := by
  have heq : partialCube (Finset.univ : Finset (Fin d)) σ = {σ} := by
    ext h
    simp only [partialCube, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hall => funext fun j => hall j trivial, fun h => h ▸ fun _ _ => rfl⟩
  rw [heq, Finset.card_singleton]

/-- Restricting `partialCube J σ` on a free coordinate `j ∉ J` yields `partialCube (insert j J)`
with updated assignment. -/
private theorem restrict_partialCube_notMem {d : ℕ} (J : Finset (Fin d)) (σ : Fin d → Bool)
    {j : Fin d} (hj : j ∉ J) (b : Bool) :
    restrict (partialCube J σ) j b = partialCube (insert j J) (Function.update σ j b) := by
  ext h
  simp only [mem_restrict, partialCube, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert]
  constructor
  · rintro ⟨hall, hjb⟩ k (rfl | hk)
    · simpa using hjb
    · have hne : k ≠ j := fun heq => hj (heq ▸ hk)
      simpa [Function.update_of_ne hne] using hall k hk
  · intro hall
    refine ⟨fun k hk => ?_, ?_⟩
    · have hne : k ≠ j := fun heq => hj (heq ▸ hk)
      simpa [Function.update_of_ne hne] using hall k (.inr hk)
    · simpa using hall j (.inl rfl)

/-- Every partial subcube with `q = |Jᶜ|` free coordinates satisfies `D(C(σ)) = q`. -/
theorem repairDim_partialCube {d : ℕ} (J : Finset (Fin d)) (σ : Fin d → Bool) :
    repairDim (partialCube J σ) = Jᶜ.card := by
  induction hq : Jᶜ.card generalizing J σ with
  | zero =>
    have hJ : J = Finset.univ := by
      rw [← Finset.compl_eq_empty_iff]
      exact Finset.card_eq_zero.mp hq
    subst hJ
    exact repairDim_eq_zero_of_card_le_one (partialCube_univ_card σ).le
  | succ q ih =>
    have hne : Jᶜ.Nonempty := Finset.card_pos.mp (by omega)
    have hcube_ne : (partialCube J σ).Nonempty := partialCube_nonempty J σ
    -- First show `pairRepairDim (partialCube J σ) h = q + 1` for every `h ∈ partialCube J σ`.
    have hpair : ∀ h ∈ partialCube J σ, pairRepairDim (partialCube J σ) h = q + 1 := by
      intro h hh
      apply le_antisymm
      · rw [pairRepairDim_le_iff]
        intro W hW
        obtain ⟨_, j, b, hne_jb, rfl⟩ := (mem_legalEliminations_iff hh).mp hW
        have hj : j ∉ J := by
          intro hjJ
          have hhJ : h j = σ j := (Finset.mem_filter.mp hh).2 j hjJ
          obtain ⟨g, hg⟩ := nonempty_of_mem_legalEliminations hW
          have hgJ : g j = σ j := (Finset.mem_filter.mp (mem_restrict.mp hg).1).2 j hjJ
          have hgb : g j = b := (mem_restrict.mp hg).2
          exact hne_jb (hhJ.trans (hgJ.symm.trans hgb))
        rw [restrict_partialCube_notMem J σ hj b]
        have hcard : (insert j J)ᶜ.card = q := by
          have hcompl : (insert j J)ᶜ = Jᶜ.erase j := by
            ext k; simp
          rw [hcompl, Finset.card_erase_of_mem (Finset.mem_compl.mpr hj), hq]
          omega
        rw [ih (insert j J) (Function.update σ j b) hcard]
        omega
      · obtain ⟨j, hjc⟩ := hne
        have hj : j ∉ J := Finset.mem_compl.mp hjc
        set b := !(h j)
        have hne_jb : h j ≠ b := by simp [b]
        have hW_eq : restrict (partialCube J σ) j b =
            partialCube (insert j J) (Function.update σ j b) :=
          restrict_partialCube_notMem J σ hj b
        have hW_ne : (restrict (partialCube J σ) j b).Nonempty :=
          hW_eq ▸ partialCube_nonempty _ _
        have hWmem : restrict (partialCube J σ) j b ∈ legalEliminations (partialCube J σ) h :=
          restrict_mem_legalEliminations hh hne_jb hW_ne
        have hcard : (insert j J)ᶜ.card = q := by
          have hcompl : (insert j J)ᶜ = Jᶜ.erase j := by
            ext k; simp
          rw [hcompl, Finset.card_erase_of_mem hjc, hq]
          omega
        have hD : repairDim (restrict (partialCube J σ) j b) = q := by
          rw [hW_eq]
          exact ih (insert j J) (Function.update σ j b) hcard
        have hstep := succ_repairDim_le_pairRepairDim hWmem
        omega
    apply le_antisymm
    · obtain ⟨h, hh⟩ := hcube_ne
      exact (repairDim_le_pairRepairDim hh).trans_eq (hpair h hh)
    · rw [le_repairDim_iff hcube_ne]
      intro h hh
      exact (hpair h hh).ge

/-- `PRD(C_d) = d`. -/
theorem prd_fullClass (d : ℕ) : prd (fullClass d) = d := by
  have hfull : fullClass d = partialCube (∅ : Finset (Fin d)) (fun _ => false) := by
    ext h; simp [fullClass, partialCube]
  rw [prd_eq_repairDim, hfull, repairDim_partialCube]
  simp

/-- `Ldim(C_d) = d` (proved via `CslibFrontier`'s `littlestoneDim_univ`). -/
theorem recursiveLdim_fullClass (d : ℕ) : recursiveLdim (fullClass d) = d := by
  have hcast : (recursiveLdim (fullClass d) : ℕ∞) = (d : ℕ∞) := by
    rw [natCast_recursiveLdim_eq_littlestoneDim]
    have hcoe : (fullClass d : Set (Fin d → Bool)) = Set.univ := by
      simp [fullClass]
    rw [hcoe, littlestoneDim_univ]
    simp
  exact_mod_cast hcast

/-- **Theorem 3.3 (Full class equality, `thm:full-class`)**: The full binary concept class
`C_d = {0, 1}^{[d]}` satisfies `Ldim(C_d) = PRD(C_d) = d`. -/
theorem full_class_equality (d : ℕ) :
    recursiveLdim (fullClass d) = d ∧ prd (fullClass d) = d :=
  ⟨recursiveLdim_fullClass d, prd_fullClass d⟩

/-! ### Universal coordinate class `U_n` and exponential gap (Theorem 3.4 and Corollary 3.5) -/

/-- The `i`-th coordinate concept `h_i : 2^{[n]} → Bool` defined by `h_i(S) = true ↔ i ∈ S`
(Theorem 3.4). -/
def coordConcept (n : ℕ) (i : Fin n) : Finset (Fin n) → Bool :=
  fun S => decide (i ∈ S)

/-- Distinct indices yield distinct coordinate concepts. -/
theorem coordConcept_injective (n : ℕ) : Function.Injective (coordConcept n) := by
  intro i j hij
  have hval := congrFun hij {i}
  simp [coordConcept] at hval
  exact hval.symm

/-- Subclass `U_I = {h_i : i ∈ I}` of the universal coordinate class. -/
noncomputable def universalSubClass (n : ℕ) (I : Finset (Fin n)) :
    Finset (Finset (Fin n) → Bool) := by
  classical
  exact I.image (coordConcept n)

/-- The universal coordinate class `U_n = {h_1, ..., h_n} ⊆ {0, 1}^{2^{[n]}}` (Theorem 3.4). -/
noncomputable def universalClass (n : ℕ) : Finset (Finset (Fin n) → Bool) :=
  universalSubClass n Finset.univ

/-- Cardinality of `U_I` equals `|I|`. -/
theorem card_universalSubClass (n : ℕ) (I : Finset (Fin n)) :
    (universalSubClass n I).card = I.card := by
  classical
  exact Finset.card_image_of_injective I (coordConcept_injective n)

/-- Cardinality of `U_n` equals `n`. -/
theorem card_universalClass (n : ℕ) : (universalClass n).card = n := by
  rw [universalClass, card_universalSubClass, Finset.card_univ, Fintype.card_fin]

/-- `U_n` is nonempty whenever `1 ≤ n`. -/
theorem universalClass_nonempty {n : ℕ} (hn : 1 ≤ n) : (universalClass n).Nonempty :=
  Finset.card_pos.mp (by rw [card_universalClass]; omega)

/-- Restricting `U_I` on query `S` with label `true` yields `U_{I ∩ S}`. -/
private theorem restrict_universalSubClass_true (n : ℕ) (I S : Finset (Fin n)) :
    restrict (universalSubClass n I) S true = universalSubClass n (I ∩ S) := by
  classical
  ext h
  simp only [mem_restrict, universalSubClass, Finset.mem_image, Finset.mem_inter]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, htrue⟩
    refine ⟨i, ⟨hi, ?_⟩, rfl⟩
    simpa [coordConcept] using htrue
  · rintro ⟨i, ⟨hi, hiS⟩, rfl⟩
    exact ⟨⟨i, hi, rfl⟩, by simp [coordConcept, hiS]⟩

/-- Restricting `U_I` on query `S` with label `false` yields `U_{I \ S}`. -/
private theorem restrict_universalSubClass_false (n : ℕ) (I S : Finset (Fin n)) :
    restrict (universalSubClass n I) S false = universalSubClass n (I \ S) := by
  classical
  ext h
  simp only [mem_restrict, universalSubClass, Finset.mem_image, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hfalse⟩
    refine ⟨i, ⟨hi, ?_⟩, rfl⟩
    simpa [coordConcept] using hfalse
  · rintro ⟨i, ⟨hi, hiS⟩, rfl⟩
    exact ⟨⟨i, hi, rfl⟩, by simp [coordConcept, hiS]⟩

/-- Proper repair dimension of every subclass `U_I`: `D(U_I) = |I| - 1`. -/
theorem repairDim_universalSubClass (n : ℕ) (I : Finset (Fin n)) :
    repairDim (universalSubClass n I) = I.card - 1 := by
  classical
  induction hm : I.card using Nat.strong_induction_on generalizing I with
  | ind m ih =>
    apply le_antisymm
    · exact (repairDim_le_card_sub_one _).trans_eq (by rw [card_universalSubClass, hm])
    · rcases le_or_gt m 1 with hle | hgt
      · omega
      · have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
        have hUne : (universalSubClass n I).Nonempty := by
          simpa [universalSubClass] using hIne.image (coordConcept n)
        rw [le_repairDim_iff hUne]
        intro h hh
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hh
        set S := I.erase i
        have hSne : (universalSubClass n S).Nonempty := by
          have hcard : S.card = m - 1 := by
            rw [Finset.card_erase_of_mem hi, hm]
          exact Finset.card_pos.mp (by rw [card_universalSubClass, hcard]; omega)
        have hres : restrict (universalSubClass n I) S true = universalSubClass n S := by
          rw [restrict_universalSubClass_true]
          congr 1
          exact Finset.inter_eq_right.mpr (Finset.erase_subset i I)
        have hne_val : coordConcept n i S ≠ true := by
          simp [coordConcept, S]
        have hWmem :
            restrict (universalSubClass n I) S true ∈
              legalEliminations (universalSubClass n I) (coordConcept n i) :=
          restrict_mem_legalEliminations hh hne_val (hres ▸ hSne)
        have hScard : S.card < m := by
          rw [Finset.card_erase_of_mem hi, hm]; omega
        have hD : repairDim (universalSubClass n S) = S.card - 1 := ih S.card hScard S rfl
        have hstep := succ_repairDim_le_pairRepairDim hWmem
        rw [hres, hD, Finset.card_erase_of_mem hi, hm] at hstep
        omega

/-- Littlestone dimension lower bound on every nonempty subclass `U_I`: `⌊log₂ |I|⌋ ≤ Ldim(U_I)`.
-/
theorem log_card_le_recursiveLdim_universalSubClass (n : ℕ) {I : Finset (Fin n)} (hI : I.Nonempty) :
    Nat.log 2 I.card ≤ recursiveLdim (universalSubClass n I) := by
  classical
  induction hm : I.card using Nat.strong_induction_on generalizing I with
  | ind m ih =>
    rcases le_or_gt m 1 with hle | hgt
    · have hlog : Nat.log 2 m = 0 := by
        have : m = 1 := by have := hI.card_pos; omega
        subst this; simp
      rw [hlog]
      exact Nat.zero_le _
    · have hlog_pos : 1 ≤ Nat.log 2 m :=
        Nat.le_log_of_pow_le (by decide) (by omega)
      set k := 2 ^ (Nat.log 2 m - 1)
      have hpow_le : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
      have h2k : 2 * k = 2 ^ Nat.log 2 m := by
        dsimp only [k]
        rw [mul_comm, ← pow_succ]
        congr 1
        omega
      have hk_pos : 0 < k := Nat.two_pow_pos _
      have hk_le : k ≤ I.card := by omega
      obtain ⟨I₁, hI₁sub, hI₁card⟩ := Finset.exists_subset_card_eq hk_le
      set I₀ := I \ I₁
      have hI₀card : I₀.card = m - k := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hI₁sub, hm, hI₁card]
      have hI₀ge : k ≤ I₀.card := by omega
      have hI₀ne : I₀.Nonempty := Finset.card_pos.mp (by omega)
      have hI₁ne : I₁.Nonempty := Finset.card_pos.mp (by omega)
      have hI₀lt : I₀.card < m := by omega
      have hI₁lt : I₁.card < m := by omega
      have hres0 : restrict (universalSubClass n I) I₁ false = universalSubClass n I₀ :=
        restrict_universalSubClass_false n I I₁
      have hres1 : restrict (universalSubClass n I) I₁ true = universalSubClass n I₁ := by
        rw [restrict_universalSubClass_true, Finset.inter_eq_right.mpr hI₁sub]
      have hU0ne : (universalSubClass n I₀).Nonempty := by
        simpa [universalSubClass] using hI₀ne.image (coordConcept n)
      have hU1ne : (universalSubClass n I₁).Nonempty := by
        simpa [universalSubClass] using hI₁ne.image (coordConcept n)
      have hstep := succ_min_recursiveLdim_le (hres0 ▸ hU0ne) (hres1 ▸ hU1ne)
      rw [hres0, hres1] at hstep
      have hih0 : Nat.log 2 I₀.card ≤ recursiveLdim (universalSubClass n I₀) :=
        ih I₀.card hI₀lt hI₀ne rfl
      have hih1 : Nat.log 2 I₁.card ≤ recursiveLdim (universalSubClass n I₁) :=
        ih I₁.card hI₁lt hI₁ne rfl
      have hlogk : Nat.log 2 k = Nat.log 2 m - 1 := Nat.log_pow (by decide) _
      have hlog0 : Nat.log 2 m - 1 ≤ Nat.log 2 I₀.card := by
        rw [← hlogk]; exact Nat.log_mono_right hI₀ge
      have hlog1 : Nat.log 2 m - 1 ≤ Nat.log 2 I₁.card := by
        rw [hI₁card, hlogk]
      omega

/-- Exact Littlestone dimension of `U_n` for `n ≥ 1` (upper bound via `CslibFrontier`'s
`littlestoneDim_le_log_card`). -/
theorem recursiveLdim_universalClass {n : ℕ} (hn : 1 ≤ n) :
    recursiveLdim (universalClass n) = Nat.log 2 n := by
  apply le_antisymm
  · have hcast : (recursiveLdim (universalClass n) : ℕ∞) ≤ (Nat.log 2 n : ℕ∞) := by
      rw [natCast_recursiveLdim_eq_littlestoneDim]
      simpa [card_universalClass] using littlestoneDim_le_log_card (universalClass n)
    exact_mod_cast hcast
  · have huniv : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.card_pos.mp (by simp; omega)
    simpa [universalClass] using log_card_le_recursiveLdim_universalSubClass n huniv

/-- Exact proper repair dimension of `U_n`: `PRD(U_n) = n - 1`. -/
theorem prd_universalClass (n : ℕ) : prd (universalClass n) = n - 1 := by
  rw [prd_eq_repairDim, universalClass, repairDim_universalSubClass]
  simp

/-- **Theorem 3.4 (Universal coordinate class, `thm:universal-coordinate`)**: For every `n ≥ 1`,
`PRD(U_n) = n - 1` and `Ldim(U_n) = ⌊log₂ n⌋`. -/
theorem universal_coordinate_class {n : ℕ} (hn : 1 ≤ n) :
    prd (universalClass n) = n - 1 ∧ recursiveLdim (universalClass n) = Nat.log 2 n :=
  ⟨prd_universalClass n, recursiveLdim_universalClass hn⟩

/-- **Corollary 3.5 (Exponential gap, `cor:exp-gap`)**: For every `d : ℕ`, the class `U_{2^d}`
satisfies `Ldim(U_{2^d}) = d` and `PRD(U_{2^d}) = 2^d - 1`. -/
theorem exponential_gap (d : ℕ) :
    recursiveLdim (universalClass (2 ^ d)) = d ∧ prd (universalClass (2 ^ d)) = 2 ^ d - 1 := by
  have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  obtain ⟨hprd, hldim⟩ := universal_coordinate_class hpos
  rw [Nat.log_pow (by decide) d] at hldim
  exact ⟨hldim, hprd⟩

/-- `CslibFrontier` `littlestoneDim` companion of Corollary 3.5: `littlestoneDim U_{2^d} = d`. -/
theorem littlestoneDim_universalClass_pow (d : ℕ) :
    littlestoneDim (universalClass (2 ^ d) : Set (Finset (Fin (2 ^ d)) → Bool)) = (d : ℕ∞) := by
  rw [← natCast_recursiveLdim_eq_littlestoneDim, (exponential_gap d).1]

end Papers.arxiv_2607_22608
