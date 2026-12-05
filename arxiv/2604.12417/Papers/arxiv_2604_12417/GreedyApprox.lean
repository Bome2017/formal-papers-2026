module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimon Boehmer, "Submodular Max-Min
   Allocation under Identical Valuations", arXiv:2604.12417v1, https://arxiv.org/abs/2604.12417v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_12417.Greedy
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Items Reduction, Warm-Up `1/3`-Approximation, and Proposition 1

This module formalizes the remaining results of Section 3 (`main.tex:299-391`) of Kimon Boehmer,
*Submodular Max-Min Allocation under Identical Valuations* (`arXiv:2604.12417`):

- Observation 3.1 (`obs:small-items`): reduction from arbitrary instances to small-item instances
  (`∀ j, f {j} < τ`), proved uniformly for both global-cardinality (`obs_small_items_card`) and
  unconstrained (`obs_small_items`) settings.
- Warm-up `1/3`-approximation (`greedy_oneThird_approx`, `main.tex:366-367`).
- Proposition 1.2 (`prop:1-3-cardinality`, `main.tex:180-182` & Remark 3.5 `main.tex:369-391`):
  `1/3`-approximation under any global cardinality constraint `k`, together with
  `not_lem_help_card_erase_q` witnessing why Remark 3.5's sum in `main.tex:385` must range over
  all `p ∈ P` rather than `p ∈ P \ {q}`.
-/

public section

namespace Papers.arxiv_2604_12417

open Cslib.Algorithms.Lean.Submodular

/-! ### Observation 3.1 (`obs:small-items`): Reduction to Small Items -/

section SmallItemsReduction

/-- Observation 3.1 (`obs:small-items`, `main.tex:299-312`) for general budget `k` and
threshold `τ`: if every valid greedy trace on small-item instances (`∀ j, f {j} < τ`) achieves
whenever some `k'`-bounded allocation achieves `fMin ≥ V*`, then every valid greedy trace on an
arbitrary instance `(P, J, f)` also achieves `fMin ≥ τ` whenever some `k`-bounded allocation
achieves `fMin ≥ V*` (with `0 < V*`). -/
theorem obs_small_items_card.{u, v} {Vstar τ : ℝ} (hVpos : 0 < Vstar)
    {P : Type u} {J : Type v} [Fintype P] [Nonempty P] [DecidableEq P]
    [Fintype J] [DecidableEq J] {f : Finset J → ℝ} (hf : IsSubmodular f)
    (hmono : Monotone f) (h0 : f ∅ = 0) {k : ℕ} (hkJ : k ≤ Fintype.card J)
    {Astar : PartialAllocation P J} (hAcard : Astar.allocated.card ≤ k)
    (hAopt : Vstar ≤ Astar.fMin f) (T : GreedyTrace P J f τ k)
    (hsmall_thm : ∀ {P' : Type u} {J' : Type v} [Fintype P'] [Nonempty P'] [DecidableEq P']
      [Fintype J'] [DecidableEq J'] (f' : Finset J' → ℝ) (_hf' : IsSubmodular f')
      (_hmono' : Monotone f') (_h0' : f' ∅ = 0) (_hsm' : ∀ j' : J', f' {j'} < τ)
      (k' : ℕ) (_hk' : k' ≤ Fintype.card J')
      (_hgap : Fintype.card J' - k' = Fintype.card J - k)
      (Astar' : PartialAllocation P' J')
      (_hAcard' : Astar'.allocated.card ≤ k') (_hAopt' : Vstar ≤ Astar'.fMin f')
      (T' : GreedyTrace P' J' f' τ k'), τ ≤ T'.toAllocation.fMin f') :
    τ ≤ T.toAllocation.fMin f := by
  let bigJ : Finset J := Finset.univ.filter fun j ↦ τ ≤ f {j}
  by_cases hbig : Fintype.card P ≤ bigJ.card
  · -- Case 1: at least `|P|` big items exist, so every Phase-1 item has value `≥ τ`.
    rw [PartialAllocation.le_fMin_iff]
    intro p
    have hinit_ge : τ ≤ f {T.init p} := by
      by_contra hlt
      push Not at hlt
      have hnot_sub : ¬ (bigJ ⊆ Finset.univ.image T.init) := by
        intro hsub
        have hlt_card : (Finset.univ.image T.init).card ≤ bigJ.card := by
          rw [Finset.card_image_of_injective _ T.init.injective]
          exact hbig
        have heq : bigJ = Finset.univ.image T.init :=
          Finset.eq_of_subset_of_card_le hsub hlt_card
        have hmem : T.init p ∈ bigJ := heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ p)
        exact absurd (Finset.mem_filter.mp hmem).2 (not_le.mpr hlt)
      obtain ⟨j, hj_big, hj_not⟩ := Finset.not_subset.mp hnot_sub
      have hle := T.init_top p j hj_not
      have hj_ge : τ ≤ f {j} := (Finset.mem_filter.mp hj_big).2
      linarith
    exact hinit_ge.trans (hmono (Finset.singleton_subset_iff.mpr (T.init_mem_bundle p)))
  · -- Case 2: `r = bigJ.card < Fintype.card P`. All `r` big items are taken in Phase 1.
    push Not at hbig
    have hbig_sub : bigJ ⊆ Finset.univ.image T.init := by
      intro j hj
      by_contra hj_not
      have hall_ge : ∀ p : P, τ ≤ f {T.init p} := fun p ↦
        (Finset.mem_filter.mp hj).2.trans (T.init_top p j hj_not)
      have himg_sub : Finset.univ.image T.init ⊆ bigJ := by
        intro x hx
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall_ge p⟩
      have hle := Finset.card_le_card himg_sub
      rw [Finset.card_image_of_injective _ T.init.injective, Finset.card_univ] at hle
      omega
    let Pbig : Finset P := Finset.univ.filter fun p ↦ τ ≤ f {T.init p}
    have hPbig_card : Pbig.card = bigJ.card := by
      have himg_eq : Pbig.image T.init = bigJ := by
        ext j
        simp only [Finset.mem_image, Pbig, bigJ, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨p, hp, rfl⟩; exact hp
        · intro hj
          obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp (hbig_sub (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hj⟩))
          exact ⟨p, hj, rfl⟩
      rw [← himg_eq, Finset.card_image_of_injective _ T.init.injective]
    let Psmall := {p : P // p ∉ Pbig}
    let Jsmall := {j : J // j ∉ bigJ}
    have hPsmall_card : Fintype.card Psmall = Fintype.card P - bigJ.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hPbig_card]
    have hJsmall_card : Fintype.card Jsmall = Fintype.card J - bigJ.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    have hPsmall_ne : Nonempty Psmall := by
      rw [← Fintype.card_pos_iff]
      omega
    have hstep_Psmall : ∀ t : Fin T.steps.length, T.steps[t.1].2 ∉ Pbig := by
      intro t hmem
      have hge : τ ≤ f {T.init T.steps[t.1].2} := (Finset.mem_filter.mp hmem).2
      have hsub : {T.init T.steps[t.1].2} ⊆ bundleAt T.init T.steps t.1 T.steps[t.1].2 := by
        rw [← bundleAt_zero T.init T.steps]
        exact bundleAt_mono T.init T.steps (Nat.zero_le t.1) _
      have h1 : τ ≤ f (bundleAt T.init T.steps t.1 T.steps[t.1].2) := hge.trans (hmono hsub)
      linarith [T.step_elig t]
    have hstep_Jsmall : ∀ t : Fin T.steps.length, T.steps[t.1].1 ∉ bigJ := by
      intro t hmem
      exact T.step_fresh t (allocatedAt_mono T.init T.steps (Nat.zero_le t.1)
        (by simpa using hbig_sub hmem))
    let f' : Finset Jsmall → ℝ := fun S ↦ f (S.map (Function.Embedding.subtype _))
    have hf'_sub : IsSubmodular f' := by
      intro A B
      simp only [f', Finset.map_union, Finset.map_inter]
      exact hf _ _
    have hf'_mono : Monotone f' := fun _ _ hAB ↦ hmono (Finset.map_subset_map.mpr hAB)
    have hf'_0 : f' ∅ = 0 := by simp [f', h0]
    have hf'_small : ∀ j' : Jsmall, f' {j'} < τ := by
      intro j'
      have hnot : j'.1 ∉ bigJ := j'.2
      simp only [bigJ, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      simpa [f'] using hnot
    let init' : Psmall ↪ Jsmall :=
      ⟨fun p ↦ ⟨T.init p.1, fun hmem ↦ p.2 (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmem).2⟩)⟩,
        fun p₁ p₂ h ↦ Subtype.ext (T.init.injective (congrArg Subtype.val h))⟩
    let steps' : List (Jsmall × Psmall) :=
      (List.finRange T.steps.length).map fun t ↦
        (⟨T.steps[t.1].1, hstep_Jsmall t⟩, ⟨T.steps[t.1].2, hstep_Psmall t⟩)
    have hsteps'_len : steps'.length = T.steps.length := by simp [steps']
    have hsteps'_get : ∀ (t : ℕ) (ht : t < T.steps.length),
        steps'[t]'(by omega) =
          (⟨T.steps[t].1, hstep_Jsmall ⟨t, ht⟩⟩, ⟨T.steps[t].2, hstep_Psmall ⟨t, ht⟩⟩) := by
      intro t ht
      simp [steps']
    have hbundle'_map : ∀ t ≤ T.steps.length, ∀ p : Psmall,
        (bundleAt init' steps' t p).map (Function.Embedding.subtype _) =
          bundleAt T.init T.steps t p.1 := by
      intro t
      induction t with
      | zero =>
        intro _ p
        rw [bundleAt_zero, bundleAt_zero, Finset.map_singleton]
        rfl
      | succ t ih =>
        intro ht p
        have hlt : t < T.steps.length := Nat.lt_of_succ_le ht
        rw [bundleAt_succ init' steps' t (by omega) p, bundleAt_succ T.init T.steps t hlt p.1]
        have hg := hsteps'_get t hlt
        simp only [hg]
        by_cases hp : T.steps[t].2 = p.1
        · have hp' : (⟨T.steps[t].2, hstep_Psmall ⟨t, hlt⟩⟩ : Psmall) = p := Subtype.ext hp
          rw [ite_eq_left hp', ite_eq_left hp, Finset.map_insert, ih (Nat.le_of_lt hlt) p]
          rfl
        · have hp' : (⟨T.steps[t].2, hstep_Psmall ⟨t, hlt⟩⟩ : Psmall) ≠ p :=
            fun h ↦ hp (congrArg Subtype.val h)
          rw [ite_eq_right hp', ite_eq_right hp, ih (Nat.le_of_lt hlt) p]
    have halloc'_mem : ∀ t ≤ T.steps.length, ∀ j' : Jsmall,
        j' ∈ allocatedAt init' steps' t ↔ j'.1 ∈ allocatedAt T.init T.steps t := by
      intro t ht j'
      rw [mem_allocatedAt_iff, mem_allocatedAt_iff]
      constructor
      · rintro ⟨p, hp⟩
        refine ⟨p.1, ?_⟩
        rw [← hbundle'_map t ht p]
        exact Finset.mem_map.mpr ⟨j', hp, rfl⟩
      · rintro ⟨p, hp⟩
        by_cases hpbig : p ∈ Pbig
        · have honly : ∀ s ≤ T.steps.length, bundleAt T.init T.steps s p = {T.init p} := by
            intro s
            induction s with
            | zero => intro _; exact bundleAt_zero _ _ _
            | succ s ihs =>
              intro hs
              have hlt : s < T.steps.length := Nat.lt_of_succ_le hs
              have hne : T.steps[s].2 ≠ p := fun heq ↦ hstep_Psmall ⟨s, hlt⟩ (heq ▸ hpbig)
              rw [bundleAt_succ T.init T.steps s hlt p, ite_eq_right hne]
              exact ihs (Nat.le_of_lt hlt)
          rw [honly t ht, Finset.mem_singleton] at hp
          exact absurd (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hp ▸ (Finset.mem_filter.mp hpbig).2⟩) j'.2
        · refine ⟨⟨p, hpbig⟩, ?_⟩
          rw [← hbundle'_map t ht ⟨p, hpbig⟩, Finset.mem_map] at hp
          obtain ⟨x, hx, hxeq⟩ := hp
          exact Subtype.ext hxeq ▸ hx
    have hcard_big_le_k : bigJ.card ≤ k := by
      have h1 : Fintype.card P ≤ k := by linarith [T.card_le]
      omega
    let T' : GreedyTrace Psmall Jsmall f' τ (k - bigJ.card) :=
      { init := init'
        init_top := fun p j' hj' ↦ by
          have hj_not : j'.1 ∉ Finset.univ.image T.init := by
            intro hmem
            obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hmem
            have hr_not : r ∉ Pbig := fun hbig_r ↦
              j'.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr ▸ (Finset.mem_filter.mp hbig_r).2⟩)
            exact hj' (Finset.mem_image.mpr ⟨⟨r, hr_not⟩, Finset.mem_univ _, Subtype.ext hr⟩)
          change f {j'.1} ≤ f {T.init p.1}
          exact T.init_top p.1 j'.1 hj_not
        steps := steps'
        step_fresh := fun t ↦ by
          have hlt : t.1 < T.steps.length := by omega
          rw [halloc'_mem t.1 (Nat.le_of_lt hlt)]
          have hg := hsteps'_get t.1 hlt
          simpa [hg] using T.step_fresh ⟨t.1, hlt⟩
        step_elig := fun t ↦ by
          have hlt : t.1 < T.steps.length := by omega
          have hg := hsteps'_get t.1 hlt
          simp only [hg, f', hbundle'_map t.1 (Nat.le_of_lt hlt)]
          exact T.step_elig ⟨t.1, hlt⟩
        step_max := fun t j' p hj' hp ↦ by
          have hlt : t.1 < T.steps.length := by omega
          have hg := hsteps'_get t.1 hlt
          rw [halloc'_mem t.1 (Nat.le_of_lt hlt)] at hj'
          simp only [f', hbundle'_map t.1 (Nat.le_of_lt hlt)] at hp
          have hstep := T.step_max ⟨t.1, hlt⟩ j'.1 p.1 hj' hp
          have hm1 : marginalGain f' (bundleAt init' steps' t.1 p) j' =
              marginalGain f (bundleAt T.init T.steps t.1 p.1) j'.1 := by
            simp [marginalGain, f', Finset.map_insert, hbundle'_map t.1 (Nat.le_of_lt hlt)]
          have hm2 : marginalGain f' (bundleAt init' steps' t.1 steps'[t.1].2) steps'[t.1].1 =
              marginalGain f (bundleAt T.init T.steps t.1 T.steps[t.1].2) T.steps[t.1].1 := by
            simp [marginalGain, hg, f', Finset.map_insert,
              hbundle'_map t.1 (Nat.le_of_lt hlt)]
          rw [hm1, hm2]
          exact hstep
        card_le := by
          rw [hPsmall_card, hsteps'_len]
          have := T.card_le
          omega
        terminated := by
          rcases T.terminated with hterm1 | hterm2 | hterm3
          · exact Or.inl (by rw [hPsmall_card, hsteps'_len]; omega)
          · refine Or.inr (Or.inl fun j' ↦ ?_)
            rw [hsteps'_len, halloc'_mem T.steps.length le_rfl]
            exact hterm2 j'.1
          · refine Or.inr (Or.inr fun p ↦ ?_)
            simp only [hsteps'_len, f', hbundle'_map T.steps.length le_rfl]
            exact hterm3 p.1 }
    let Pclean : Finset P := Finset.univ.filter fun p ↦ Disjoint (Astar.bundle p) bigJ
    let Pdirty : Finset P := Finset.univ.filter fun p ↦ ¬ Disjoint (Astar.bundle p) bigJ
    have hclean_disj : Disjoint Pclean Pdirty := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hp1).2
    have hclean_union : Pclean ∪ Pdirty = Finset.univ := by
      ext p
      simp [Pclean, Pdirty, em]
    have hcard_cd : Pclean.card + Pdirty.card = Fintype.card P := by
      rw [← Finset.card_union_of_disjoint hclean_disj, hclean_union, Finset.card_univ]
    have hdirty_pick : ∀ p ∈ Pdirty, ∃ j ∈ Astar.bundle p, j ∈ bigJ := by
      intro p hp
      have hnd := (Finset.mem_filter.mp hp).2
      rw [Finset.not_disjoint_iff] at hnd
      exact hnd
    have hdirty_le_big : Pdirty.card ≤ bigJ.card := by
      have hchoose : ∀ p : {p // p ∈ Pdirty}, ∃ j : J, j ∈ Astar.bundle p.1 ∧ j ∈ bigJ :=
        fun p ↦ hdirty_pick p.1 p.2
      choose pickD hpickD_mem hpickD_big using hchoose
      have hinj : Function.Injective pickD := fun p₁ p₂ h ↦
        Subtype.ext (Astar.eq_of_mem_bundle (hpickD_mem p₁) (h ▸ hpickD_mem p₂))
      have hsub : Finset.univ.image pickD ⊆ bigJ := by
        intro j hj
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hj
        exact hpickD_big p
      calc Pdirty.card = Fintype.card {p // p ∈ Pdirty} := (Fintype.card_coe Pdirty).symm
        _ = (Finset.univ.image pickD).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ bigJ.card := Finset.card_le_card hsub
    have hPsmall_le_clean : Fintype.card Psmall ≤ Pclean.card := by omega
    obtain ⟨Psel, hPsel_sub, hPsel_card⟩ := Finset.exists_subset_card_eq hPsmall_le_clean
    have heP_card : Fintype.card Psmall = Fintype.card {p // p ∈ Psel} := by
      rw [Fintype.card_coe]
      exact hPsel_card.symm
    obtain ⟨eP⟩ := Fintype.card_eq.mp heP_card
    have hclean_mem : ∀ p : Psmall, ∀ j ∈ Astar.bundle (eP p).1, j ∉ bigJ := by
      intro p j hj
      have hdisj := (Finset.mem_filter.mp (hPsel_sub (eP p).2)).2
      exact Finset.disjoint_left.mp hdisj hj
    let Astar' : PartialAllocation Psmall Jsmall :=
      { bundle := fun p ↦
          (Astar.bundle (eP p).1).attach.map
            ⟨fun x ↦ ⟨x.1, hclean_mem p x.1 x.2⟩,
              fun x y h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
        pairwiseDisjoint := fun p₁ p₂ hne ↦ by
          dsimp only
          rw [Finset.disjoint_left]
          intro j' hj1 hj2
          simp only [Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists] at hj1 hj2
          obtain ⟨j₁, hj₁_mem, hj₁_eq⟩ := hj1
          obtain ⟨j₂, hj₂_mem, hj₂_eq⟩ := hj2
          have hj_eq : j₁ = j₂ :=
            (congrArg Subtype.val hj₁_eq).trans (congrArg Subtype.val hj₂_eq).symm
          have hp_eq : (eP p₁).1 = (eP p₂).1 := Astar.eq_of_mem_bundle hj₁_mem (hj_eq ▸ hj₂_mem)
          exact hne (eP.injective (Subtype.ext hp_eq)) }
    have hAstar'_map : ∀ p : Psmall,
        (Astar'.bundle p).map (Function.Embedding.subtype _) = Astar.bundle (eP p).1 := by
      intro p
      ext j
      simp only [Astar', Finset.mem_map, Finset.mem_attach, true_and,
        Function.Embedding.coe_subtype, Subtype.exists]
      constructor
      · rintro ⟨x, hx, ⟨y, hy, hyx⟩, rfl⟩
        have hyeq : y = x := congrArg Subtype.val hyx
        exact hyeq ▸ hy
      · intro hj
        exact ⟨j, hclean_mem p j hj, ⟨j, hj, rfl⟩, rfl⟩
    have hAstar'_opt : Vstar ≤ Astar'.fMin f' := by
      rw [PartialAllocation.le_fMin_iff]
      intro p
      simp only [f', hAstar'_map p]
      exact hAopt.trans (Astar.fMin_le f (eP p).1)
    have hAstar_pos_card : ∀ p : P, 1 ≤ (Astar.bundle p).card := by
      intro p
      by_contra hlt
      have hempty : Astar.bundle p = ∅ := Finset.card_eq_zero.mp (by omega)
      have hge : Vstar ≤ f ∅ := hempty ▸ hAopt.trans (Astar.fMin_le f p)
      linarith
    have hAstar'_card : Astar'.allocated.card ≤ k - bigJ.card := by
      rw [Astar'.card_allocated]
      have hsum_sel : ∑ p : Psmall, (Astar'.bundle p).card =
          ∑ p ∈ Psel, (Astar.bundle p).card := by
        have h1 : ∀ p : Psmall, (Astar'.bundle p).card = (Astar.bundle (eP p).1).card := fun p ↦ by
          have h2 := congrArg Finset.card (hAstar'_map p)
          rw [Finset.card_map] at h2
          exact h2
        simp_rw [h1]
        rw [← Finset.sum_coe_sort Psel]
        exact Fintype.sum_equiv eP _ (fun x : {p // p ∈ Psel} ↦ (Astar.bundle x.1).card)
          fun _ ↦ rfl
      rw [hsum_sel]
      have hsum_all : ∑ p ∈ Psel, (Astar.bundle p).card +
          ∑ p ∈ Finset.univ \ Psel, (Astar.bundle p).card = Astar.allocated.card := by
        rw [Astar.card_allocated, add_comm, Finset.sum_sdiff (Finset.subset_univ Psel)]
      have hdrop : bigJ.card ≤ ∑ p ∈ Finset.univ \ Psel, (Astar.bundle p).card := by
        have hcard_sdiff : (Finset.univ \ Psel).card = bigJ.card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hPsel_card, hPsmall_card]
          omega
        calc bigJ.card = ∑ _p ∈ Finset.univ \ Psel, 1 := by simp [hcard_sdiff]
          _ ≤ ∑ p ∈ Finset.univ \ Psel, (Astar.bundle p).card :=
              Finset.sum_le_sum fun p _ ↦ hAstar_pos_card p
      omega
    have hT'_ge : τ ≤ T'.toAllocation.fMin f' :=
      hsmall_thm f' hf'_sub hf'_mono hf'_0 hf'_small (k - bigJ.card)
        (by rw [hJsmall_card]; omega) (by rw [hJsmall_card]; omega)
        Astar' hAstar'_card hAstar'_opt T'
    rw [PartialAllocation.le_fMin_iff]
    intro p
    by_cases hpbig : p ∈ Pbig
    · exact (Finset.mem_filter.mp hpbig).2.trans
        (hmono (Finset.singleton_subset_iff.mpr (T.init_mem_bundle p)))
    · have hle := hT'_ge.trans (T'.toAllocation.fMin_le f' ⟨p, hpbig⟩)
      rw [GreedyTrace.toAllocation_bundle] at hle ⊢
      change τ ≤ f ((bundleAt init' steps' steps'.length ⟨p, hpbig⟩).map
        (Function.Embedding.subtype _)) at hle
      rwa [hsteps'_len, hbundle'_map T.steps.length le_rfl ⟨p, hpbig⟩] at hle

/-- Observation 3.1 (`obs:small-items`, `main.tex:299-312`), unconstrained version. -/
theorem obs_small_items.{u, v} {Vstar τ : ℝ} (hVpos : 0 < Vstar)
    {P : Type u} {J : Type v} [Fintype P] [Nonempty P] [DecidableEq P]
    [Fintype J] [DecidableEq J] {f : Finset J → ℝ} (hf : IsSubmodular f)
    (hmono : Monotone f) (h0 : f ∅ = 0)
    {Astar : PartialAllocation P J} (hAopt : Vstar ≤ Astar.fMin f)
    (T : GreedyTrace P J f τ (Fintype.card J))
    (hsmall_thm : ∀ {P' : Type u} {J' : Type v} [Fintype P'] [Nonempty P'] [DecidableEq P']
      [Fintype J'] [DecidableEq J'] (f' : Finset J' → ℝ) (_hf' : IsSubmodular f')
      (_hmono' : Monotone f') (_h0' : f' ∅ = 0) (_hsm' : ∀ j' : J', f' {j'} < τ)
      (Astar' : PartialAllocation P' J') (_hAopt' : Vstar ≤ Astar'.fMin f')
      (T' : GreedyTrace P' J' f' τ (Fintype.card J')), τ ≤ T'.toAllocation.fMin f') :
    τ ≤ T.toAllocation.fMin f := by
  refine obs_small_items_card (Vstar := Vstar) (τ := τ) hVpos hf hmono h0 le_rfl
    (Finset.card_le_univ _) hAopt T ?_
  intro P' J' _ _ _ _ _ f' hf' hmono' h0' hsm' k' hk' hgap Astar' _ hAopt' T'
  have hk'_eq : k' = Fintype.card J' := by omega
  subst hk'_eq
  exact hsmall_thm f' hf' hmono' h0' hsm' Astar' hAopt' T'

end SmallItemsReduction

/-! ### Warm-Up `1/3`-Approximation and Proposition 1.2 (`prop:1-3-cardinality`) -/

section OneThirdApprox

/-- Small-item `1/3`-approximation guarantee for global cardinality budget `k ≤ |J|`:
whenever every item has `f {j} < τ`, `3 * τ ≤ A*.fMin f`, and `A*.allocated.card ≤ k ≤ |J|`,
every valid `k`-budget greedy trace achieves `τ ≤ T.toAllocation.fMin f`. -/
theorem greedy_oneThird_card_small {P J : Type*} [Fintype P] [Nonempty P] [DecidableEq P]
    [Fintype J] [DecidableEq J] {f : Finset J → ℝ} (hf : IsSubmodular f)
    (hmono : Monotone f) (h0 : f ∅ = 0) {τ : ℝ} (hτ : 0 < τ)
    (hsmall : ∀ j : J, f {j} < τ) {k : ℕ} (hkJ : k ≤ Fintype.card J)
    {Astar : PartialAllocation P J} (hAcard : Astar.allocated.card ≤ k)
    (hAopt : 3 * τ ≤ Astar.fMin f) (T : GreedyTrace P J f τ k) :
    τ ≤ T.toAllocation.fMin f := by
  by_contra hlt
  push Not at hlt
  obtain ⟨q, hq_eq⟩ := T.toAllocation.exists_min_player f
  have hq : f (T.toAllocation.bundle q) < τ := hq_eq ▸ hlt
  obtain ⟨Bstar, hBcard, hBfMin⟩ := Astar.exists_card_eq_of_le hmono hAcard hkJ
  have hlem := T.lem_1_3_approx_card hf hmono h0 hkJ hq hBcard
  have hsum_lt : ∑ p : P, f (T.toAllocation.bundle p) < (Fintype.card P : ℝ) * (2 * τ) := by
    have hlt_all : ∀ p : P, f (T.toAllocation.bundle p) < 2 * τ :=
      T.val_bundle_lt_two_mul hf hmono h0 hsmall hτ
    have hsum := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset P))
      Finset.univ_nonempty fun p _ ↦ hlt_all p
    simpa using hsum
  have hm_pos : (0 : ℝ) < Fintype.card P := Nat.cast_pos.mpr Fintype.card_pos
  have havg_lt : (∑ p : P, f (T.toAllocation.bundle p)) / (Fintype.card P : ℝ) < 2 * τ := by
    rw [div_lt_iff₀ hm_pos]
    linarith
  linarith

/-- Every valid `k`-budget greedy trace with threshold `τ > 0` achieves `fMin ≥ τ` whenever
some `k`-bounded allocation achieves `3 * τ` (`main.tex:369-391`). -/
theorem greedy_oneThird_card_guarantee.{u, v} {P : Type u} {J : Type v}
    [Fintype P] [Nonempty P] [DecidableEq P] [Fintype J] [DecidableEq J]
    {f : Finset J → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) (h0 : f ∅ = 0)
    {τ : ℝ} (hτ : 0 < τ) {k : ℕ} (hkJ : k ≤ Fintype.card J)
    {Astar : PartialAllocation P J} (hAcard : Astar.allocated.card ≤ k)
    (hAopt : 3 * τ ≤ Astar.fMin f) (T : GreedyTrace P J f τ k) :
    τ ≤ T.toAllocation.fMin f := by
  refine obs_small_items_card (Vstar := 3 * τ) (τ := τ) (by linarith) hf hmono h0 hkJ
    hAcard hAopt T ?_
  intro P' J' _ _ _ _ _ f' hf' hmono' h0' hsm' k' hk' _ Astar' hAcard' hAopt' T'
  exact greedy_oneThird_card_small hf' hmono' h0' hτ hsm' hk' hAcard' hAopt' T'

/-- Warm-up `1/3`-approximation (`main.tex:366-367`): for every monotone submodular valuation `f`
with `f ∅ = 0`, there is a complete allocation (produced by Algorithm 1 when `OPT > 0`) achieving
`fMin ≥ (1 / 3) * optMin P J f`. -/
theorem greedy_oneThird_approx.{u, v} {P : Type u} {J : Type v}
    [Fintype P] [Nonempty P] [Finite J] [DecidableEq J]
    {f : Finset J → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) (h0 : f ∅ = 0) :
    ∃ A : PartialAllocation P J, A.IsComplete ∧
      (1 / 3 : ℝ) * optMin P J f ≤ A.fMin f := by
  classical
  have _ : Fintype J := Fintype.ofFinite J
  by_cases hopt : optMin P J f = 0
  · obtain ⟨p₀⟩ := ‹Nonempty P›
    refine ⟨PartialAllocation.empty.completeAt p₀, PartialAllocation.empty.completeAt_isComplete p₀,
      ?_⟩
    rw [hopt, mul_zero]
    exact (PartialAllocation.empty.completeAt p₀).fMin_nonneg hmono h0
  · have hopt_pos : 0 < optMin P J f := lt_of_le_of_ne (optMin_nonneg hmono h0) (Ne.symm hopt)
    have hPJ : Fintype.card P ≤ Fintype.card J := by
      by_contra hlt
      push Not at hlt
      exact hopt (optMin_eq_zero_of_card_lt hmono h0 hlt)
    obtain ⟨Astar, _, hAstar_eq⟩ := exists_optMin (P := P) (J := J) f
    let τ : ℝ := (1 / 3 : ℝ) * optMin P J f
    have hτ : 0 < τ := by positivity
    obtain ⟨T⟩ := exists_greedyTrace (P := P) (J := J) f τ (Fintype.card J) hPJ hPJ
    have hge : τ ≤ T.toAllocation.fMin f :=
      greedy_oneThird_card_guarantee hf hmono h0 hτ le_rfl (Finset.card_le_univ _)
        (by rw [hAstar_eq]; simp only [τ]; linarith) T
    obtain ⟨p₀⟩ := ‹Nonempty P›
    exact ⟨T.toAllocation.completeAt p₀, T.toAllocation.completeAt_isComplete p₀,
      hge.trans (T.toAllocation.fMin_le_completeAt hmono p₀)⟩

/-- Proposition 1.2 (`prop:1-3-cardinality`, `main.tex:180-182` & Remark 3.5 `main.tex:369-391`):
Truncated Max-Sum Greedy yields a `1/3`-approximation for submodular max-min allocation under
identical valuations with any global cardinality constraint `k`. -/
theorem prop_1_3_cardinality.{u, v} {P : Type u} {J : Type v}
    [Fintype P] [Nonempty P] [Finite J] [DecidableEq J]
    {f : Finset J → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) (h0 : f ∅ = 0) (k : ℕ) :
    ∃ A : PartialAllocation P J, A.allocated.card ≤ k ∧
      (1 / 3 : ℝ) * optMinCard P J f k ≤ A.fMin f := by
  classical
  have _ : Fintype J := Fintype.ofFinite J
  by_cases hopt : optMinCard P J f k = 0
  · refine ⟨PartialAllocation.empty, by simp, ?_⟩
    rw [hopt, mul_zero]
    exact PartialAllocation.empty.fMin_nonneg hmono h0
  · have hopt_pos : 0 < optMinCard P J f k :=
      lt_of_le_of_ne (optMinCard_nonneg hmono h0 k) (Ne.symm hopt)
    have hPk : Fintype.card P ≤ k := by
      by_contra hlt
      push Not at hlt
      exact hopt (optMinCard_eq_zero_of_lt hmono h0 hlt)
    have hPJ : Fintype.card P ≤ Fintype.card J := by
      by_contra hlt
      push Not at hlt
      obtain ⟨Astar, _, hAstar_eq⟩ := exists_optMinCard (P := P) (J := J) f k
      have hcard : Astar.allocated.card < Fintype.card P :=
        lt_of_le_of_lt (Finset.card_le_univ _) hlt
      obtain ⟨p, hp⟩ := exists_bundle_empty_of_card_lt Astar hcard
      have hle : optMinCard P J f k ≤ 0 := by
        rw [← hAstar_eq]
        exact (Astar.fMin_le f p).trans (by simp [hp, h0])
      linarith
    obtain ⟨Astar, hAcard, hAstar_eq⟩ := exists_optMinCard (P := P) (J := J) f k
    let k' : ℕ := min k (Fintype.card J)
    have hk'J : k' ≤ Fintype.card J := Nat.min_le_right _ _
    have hk'k : k' ≤ k := Nat.min_le_left _ _
    have hPk' : Fintype.card P ≤ k' := le_min hPk hPJ
    have hAcard' : Astar.allocated.card ≤ k' := le_min hAcard (Finset.card_le_univ _)
    let τ : ℝ := (1 / 3 : ℝ) * optMinCard P J f k
    have hτ : 0 < τ := by positivity
    obtain ⟨T⟩ := exists_greedyTrace (P := P) (J := J) f τ k' hPk' hPJ
    have hge : τ ≤ T.toAllocation.fMin f :=
      greedy_oneThird_card_guarantee hf hmono h0 hτ hk'J hAcard'
        (by rw [hAstar_eq]; simp only [τ]; linarith) T
    exact ⟨T.toAllocation, T.card_allocated_le.trans hk'k, hge⟩

/-- Counterexample showing why the global-cardinality Remark 3.5 (`main.tex:385`) requires
summing over
all `p ∈ P` rather than `p ∈ P \ {q}`: on 2 players, 3 additive unit-weight items, and budget
`k = 2`, `∑ j ∈ A*.allocated, Δ_f(j | A_q) = 2 > 1 = ∑ p ∈ P \ {q}, f (A_p)`. -/
theorem not_lem_help_card_erase_q :
    ∃ (f : Finset (Fin 3) → ℝ),
      IsSubmodular f ∧ Monotone f ∧ f ∅ = 0 ∧
      ∃ (T : GreedyTrace (Fin 2) (Fin 3) f 2 2) (Astar : PartialAllocation (Fin 2) (Fin 3))
        (q : Fin 2),
        Astar.allocated.card = 2 ∧
        f (T.toAllocation.bundle q) < 2 ∧
        ∑ p ∈ Finset.univ.erase q, f (T.toAllocation.bundle p) <
          ∑ j ∈ Astar.allocated, marginalGain f (T.toAllocation.bundle q) j := by
  let f : Finset (Fin 3) → ℝ := modularSum (fun _ : Fin 3 ↦ (1 : ℝ))
  have hf_sub : IsSubmodular f := isSubmodular_modularSum _
  have hf_mono : Monotone f := monotone_modularSum (fun _ ↦ by norm_num)
  have hf_0 : f ∅ = 0 := modularSum_empty _
  let init : Fin 2 ↪ Fin 3 :=
    ⟨fun i ↦ ⟨i.1, by omega⟩, fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  let T : GreedyTrace (Fin 2) (Fin 3) f 2 2 :=
    { init := init
      init_top := fun _ _ _ ↦ by simp [f, modularSum]
      steps := []
      step_fresh := fun t ↦ absurd t.2 (by simp)
      step_elig := fun t ↦ absurd t.2 (by simp)
      step_max := fun t ↦ absurd t.2 (by simp)
      card_le := by simp
      terminated := Or.inl (by simp) }
  let Astar : PartialAllocation (Fin 2) (Fin 3) :=
    { bundle := fun i ↦ if i = 0 then {0} else {2}
      pairwiseDisjoint := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all }
  have hA : Astar.allocated = ({0, 2} : Finset (Fin 3)) := by
    ext x
    rw [PartialAllocation.mem_allocated]
    fin_cases x <;> simp [Astar, Fin.exists_fin_two]
  have hb0 : T.toAllocation.bundle 0 = {0} := by
    rw [GreedyTrace.toAllocation_bundle]
    change bundleAt init [] 0 0 = {0}
    rw [bundleAt_zero]
    rfl
  have hb1 : T.toAllocation.bundle 1 = {1} := by
    rw [GreedyTrace.toAllocation_bundle]
    change bundleAt init [] 0 1 = {1}
    rw [bundleAt_zero]
    rfl
  refine ⟨f, hf_sub, hf_mono, hf_0, T, Astar, 1, ?_, ?_, ?_⟩
  · rw [hA]
    decide
  · rw [hb1]
    simp [f, modularSum]
  · have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [herase, Finset.sum_singleton, hA, hb0, hb1]
    simp [f, modularSum, marginalGain]

end OneThirdApprox

end Papers.arxiv_2604_12417
