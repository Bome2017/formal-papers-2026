module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: You-Chang Liu, "Bourbaki--Zorn Normal Forms
   for Maximality Arguments", arXiv:2605.08274, https://arxiv.org/abs/2605.08274. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.BourbakiWitt
public import Mathlib.Order.Zorn
public import Papers.arxiv_2605_08274.BourbakiTower

/-!
# The Bourbaki--Zorn Machine and Comparison with Zorn's Lemma

This module formalizes Sections 6 and 7 of You-Chang Liu's preprint
*Bourbaki--Zorn Normal Forms for Maximality Arguments* (`arXiv:2605.08274`), together with
intended-domain non-vacuity and separation witnesses.

## Main declarations

* `strictUpperCone`: the strict upper cone `{y ∈ Set.univ | x < y}` above `x` in a poset.
* `exists_isMax_of_wellOrdered_lub` and `exists_isMax_of_wellOrdered_lub_of_choice`:
  Bourbaki--Zorn fixed-point obstruction: if a nonempty poset admits least upper bounds for all
  nonempty well-ordered subsets, then it has a maximal element. Both a direct Lean version using
  classical choice and an explicit choice-selector version taking an arbitrary choice function
  parameter on indexed families are proved.
* `bourbakiWitt_of_chainComplete` and `bourbakiZorn_of_chainComplete`: specialization to
  chain-complete posets (`ChainCompletePartialOrder`).
* `exists_cofinal_isWellOrdered_of_isChain`: every chain in a poset contains a cofinal
  well-ordered subset (using choice, matching classical equivalence under standard Lean axioms).
* `chainComplete_iff_wellOrdered_lub`: equivalence between existence of least upper bounds for
  all nonempty chains and for all nonempty well-ordered subsets in Lean with `Classical.choice`
  (cf. Section 5 and Section 7, where completeness for well-ordered subsets is strictly weaker in
  Choice-free ZF).
* Intended-domain witnesses and separation examples on `ℕ`, `WithTop ℕ`, and
  `{A : Set ℕ // A.Subsingleton}`.

## Source correspondence

* Section 6 (*The Bourbaki--Zorn Machine*): `strictUpperCone`,
  `exists_isMax_of_wellOrdered_lub_of_choice`, `exists_isMax_of_wellOrdered_lub`.
* Section 7 (*Relation with Zorn's Lemma*): `bourbakiWitt_of_chainComplete`,
  `bourbakiZorn_of_chainComplete`, `exists_cofinal_isWellOrdered_of_isChain`,
  `chainComplete_iff_wellOrdered_lub`, and `exists_isMax_of_chains_bounded_via_choice`.
-/

@[expose] public section

namespace Papers.arxiv_2605_08274

section PartialOrder

variable {X : Type*} [PartialOrder X]

/-- The strict upper cone `{y : X | x < y}` above `x` in a poset `X`. -/
def strictUpperCone (x : X) : Set X :=
  {y : X | x < y}

lemma strictUpperCone_def (x : X) : strictUpperCone x = {y : X | x < y} :=
  rfl

@[simp, grind =]
lemma mem_strictUpperCone_iff {x y : X} : y ∈ strictUpperCone x ↔ x < y :=
  Iff.rfl

lemma strictUpperCone_nonempty_iff_not_isMax {x : X} :
    (strictUpperCone x).Nonempty ↔ ¬ IsMax x := by
  simp only [Set.Nonempty, mem_strictUpperCone_iff, IsMax, not_forall]
  constructor
  · rintro ⟨y, hxy⟩
    exact ⟨y, le_of_lt hxy, not_le_of_gt hxy⟩
  · rintro ⟨y, hxy, hyx⟩
    exact ⟨y, lt_of_le_not_ge hxy hyx⟩

/-- Explicit-choice Bourbaki--Zorn fixed-point obstruction: given a choice selector assigning an
element to every nonempty subset in the family of strict upper cones, if `X` is nonempty and every
nonempty well-ordered subset admits a least upper bound, then `X` has a maximal element. -/
theorem exists_isMax_of_wellOrdered_lub_of_choice [Nonempty X]
    (hchoice : ∀ f : X → Set X, (∀ x, (f x).Nonempty) → ∃ s : X → X, ∀ x, s x ∈ f x)
    (hlub : ∀ W : Set X, W.Nonempty → IsWellOrdered W → ∃ u, IsLUB W u) :
    ∃ m : X, IsMax m := by
  by_contra hnomax
  push Not at hnomax
  have hnonempty : ∀ x : X, (strictUpperCone x).Nonempty := fun x ↦
    strictUpperCone_nonempty_iff_not_isMax.2 (hnomax x)
  obtain ⟨s, hs⟩ := hchoice strictUpperCone hnonempty
  have hstrict : IsStrictlyProgressive s := IsStrictlyProgressive.mk fun x ↦ hs x
  exact no_strictlyProgressive hlub s hstrict

/-- Bourbaki--Zorn fixed-point obstruction: if `X` is a nonempty poset in which every nonempty
well-ordered subset admits a least upper bound, then `X` has a maximal element. -/
theorem exists_isMax_of_wellOrdered_lub [Nonempty X]
    (hlub : ∀ W : Set X, W.Nonempty → IsWellOrdered W → ∃ u, IsLUB W u) :
    ∃ m : X, IsMax m :=
  exists_isMax_of_wellOrdered_lub_of_choice
    (fun _ hne ↦ ⟨fun x ↦ (hne x).some, fun x ↦ (hne x).some_mem⟩) hlub

/-- Specialization of the well-ordered Bourbaki--Witt theorem to a chain-complete partial order
(`ChainCompletePartialOrder`). -/
theorem bourbakiWitt_of_chainComplete {Y : Type*} [ChainCompletePartialOrder Y] [Nonempty Y]
    {f : Y → Y} (hf : IsProgressive f) : ∃ ω : Y, f ω = ω := by
  refine exists_isFixedPt_of_isProgressive (fun W hWne hWwo ↦ ?_) hf
  let c : NonemptyChain Y := ⟨W, hWne, hWwo.isChain⟩
  refine ⟨ChainCompletePartialOrder.cSup c, ?_⟩
  exact ⟨fun y hy ↦ ChainCompletePartialOrder.le_cSup c y hy,
    fun y hy ↦ ChainCompletePartialOrder.cSup_le c y hy⟩

/-- Specialization of the Bourbaki--Zorn maximality theorem to a chain-complete partial order
(`ChainCompletePartialOrder`). -/
theorem bourbakiZorn_of_chainComplete {Y : Type*} [ChainCompletePartialOrder Y] [Nonempty Y] :
    ∃ m : Y, IsMax m :=
  exists_isMax_of_wellOrdered_lub fun W hWne hWwo ↦
    let c : NonemptyChain Y := ⟨W, hWne, hWwo.isChain⟩
    ⟨ChainCompletePartialOrder.cSup c,
      fun y hy ↦ ChainCompletePartialOrder.le_cSup c y hy,
      fun y hy ↦ ChainCompletePartialOrder.cSup_le c y hy⟩

/-- Classical Zorn's lemma (when every nonempty chain has an upper bound) derived cleanly in
`Mathlib` order terms for comparison with Section 7's LUB hypothesis. -/
theorem exists_isMax_of_chains_bounded_via_choice [Nonempty X]
    (hub : ∀ C : Set X, C.Nonempty → IsChain (· ≤ ·) C → BddAbove C) :
    ∃ m : X, IsMax m :=
  zorn_le_nonempty fun c hc hcne ↦ hub c hcne hc

/-- Every chain `C` in a poset contains a cofinal well-ordered subset (constructed via an
increasing Bourbaki-style well-ordered chain in `C` using classical choice). -/
theorem exists_cofinal_isWellOrdered_of_isChain {C : Set X} (hC : IsChain (· ≤ ·) C) :
    ∃ W ⊆ C, IsWellOrdered W ∧ ∀ c ∈ C, ∃ w ∈ W, c ≤ w := by
  by_cases hCne : C.Nonempty
  · obtain ⟨c₀, hc₀⟩ := hCne
    have hmax : ∃ W : Set X, W ⊆ C ∧ IsWellOrdered W ∧
        ∀ W' : Set X, W' ⊆ C → IsWellOrdered W' → IsInitialSegOf W W' → W = W' := by
      let R : {W : Set X // W ⊆ C ∧ IsWellOrdered W} →
          {W : Set X // W ⊆ C ∧ IsWellOrdered W} → Prop :=
        fun A B ↦ IsInitialSegOf A.1 B.1
      have htrans : ∀ {A B D : {W : Set X // W ⊆ C ∧ IsWellOrdered W}},
          R A B → R B D → R A D := by
        intro A B D hAB hBD
        refine IsInitialSegOf.mk hAB.isWellOrdered_left hBD.isWellOrdered_right
          (hAB.subset.trans hBD.subset) ?_
        intro a ha d hd hda
        exact hAB.mem_of_lt ha (hBD.mem_of_lt (hAB.subset ha) hd hda) hda
      have hch_rel : ∀ {ch : Set {W : Set X // W ⊆ C ∧ IsWellOrdered W}},
          IsChain R ch → ∀ {A B}, A ∈ ch → B ∈ ch → R A B ∨ R B A := by
        intro ch hch A B hAch hBch
        by_cases hABeq : A = B
        · subst hABeq
          exact Or.inl A.2.2.isInitialSegOf_self
        · exact hch hAch hBch hABeq
      have hzorn : ∃ M : {W : Set X // W ⊆ C ∧ IsWellOrdered W},
          ∀ A : {W : Set X // W ⊆ C ∧ IsWellOrdered W}, R M A → R A M := by
        refine exists_maximal_of_chains_bounded (r := R) (fun ch hch ↦ ?_) htrans
        by_cases hch_ne : ch.Nonempty
        · let U : Set X := ⋃ A ∈ ch, A.1
          have hUC : U ⊆ C := by
            intro x hx
            rcases Set.mem_iUnion₂.1 hx with ⟨A, _, hxA⟩
            exact A.2.1 hxA
          have hUwo : IsWellOrdered U := by
            refine IsWellOrdered.mk ?_ ?_
            · intro a ha b hb _
              rcases Set.mem_iUnion₂.1 ha with ⟨A, hAch, haA⟩
              rcases Set.mem_iUnion₂.1 hb with ⟨B, hBch, hbB⟩
              rcases hch_rel hch hAch hBch with hAB | hBA
              · exact B.2.2.total (hAB.subset haA) hbB
              · exact A.2.2.total haA (hBA.subset hbB)
            · intro T hTU ⟨a, haT⟩
              rcases Set.mem_iUnion₂.1 (hTU haT) with ⟨A, hAch, haA⟩
              obtain ⟨m, hm⟩ := A.2.2.exists_isLeast Set.inter_subset_right ⟨a, haT, haA⟩
              refine ⟨m, hm.1.1, fun b hbT ↦ ?_⟩
              by_cases hbA : b ∈ A.1
              · exact hm.2 ⟨hbT, hbA⟩
              · rcases Set.mem_iUnion₂.1 (hTU hbT) with ⟨B, hBch, hbB⟩
                rcases hch_rel hch hAch hBch with hAB | hBA
                · exact le_of_lt (hAB.lt_of_mem_of_not_mem hm.1.2 hbB hbA)
                · exact (hbA (hBA.subset hbB)).elim
          refine ⟨⟨U, hUC, hUwo⟩, fun A hAch ↦ ?_⟩
          refine IsInitialSegOf.mk A.2.2 hUwo (Set.subset_biUnion_of_mem (u := fun B ↦ B.1) hAch)
            ?_
          intro a haA b hbU hba
          rcases Set.mem_iUnion₂.1 hbU with ⟨B, hBch, hbB⟩
          rcases hch_rel hch hAch hBch with hAB | hBA
          · exact hAB.mem_of_lt haA hbB hba
          · exact hBA.subset hbB
        · rw [Set.not_nonempty_iff_eq_empty] at hch_ne
          subst hch_ne
          exact ⟨⟨{c₀}, Set.singleton_subset_iff.2 hc₀, isWellOrdered_singleton c₀⟩,
            fun _ hx ↦ hx.elim⟩
      obtain ⟨⟨M, hMC, hMwo⟩, hMmax⟩ := hzorn
      refine ⟨M, hMC, hMwo, fun W' hW'C hW'wo hMW' ↦ ?_⟩
      exact hMW'.antisymm (hMmax ⟨W', hW'C, hW'wo⟩ hMW')
    obtain ⟨W, hWC, hWwo, hWmax⟩ := hmax
    refine ⟨W, hWC, hWwo, fun c hc ↦ ?_⟩
    by_contra hnone
    push Not at hnone
    have hlt : ∀ w ∈ W, w < c := fun w hwW ↦
      hC.lt_of_not_ge hc (hWC hwW) (hnone w hwW)
    let W' := insert c W
    have hW'C : W' ⊆ C := Set.insert_subset hc hWC
    have hW'wo : IsWellOrdered W' := isWellOrdered_insert_top hWwo hlt
    have hWW' : IsInitialSegOf W W' := by
      refine IsInitialSegOf.mk hWwo hW'wo (Set.subset_insert c W) ?_
      intro a haW b hbW' hba
      rcases hbW' with rfl | hbW
      · exact (not_lt_of_gt (hlt a haW) hba).elim
      · exact hbW
    have heq : W = W' := hWmax W' hW'C hW'wo hWW'
    have hcW : c ∈ W := heq ▸ Set.mem_insert c W
    exact hnone c hcW le_rfl
  · rw [Set.not_nonempty_iff_eq_empty] at hCne
    subst hCne
    exact ⟨∅, Set.Subset.rfl, isWellOrdered_empty, fun _ hx ↦ hx.elim⟩

/-- In Lean (with `Classical.choice`), admitting least upper bounds for every nonempty
well-ordered subset is equivalent to admitting least upper bounds for every nonempty chain.
(In Choice-free ZF, chain completeness is strictly stronger, cf. Section 5.) -/
theorem chainComplete_iff_wellOrdered_lub :
    (∀ C : Set X, C.Nonempty → IsChain (· ≤ ·) C → ∃ u, IsLUB C u) ↔
      (∀ W : Set X, W.Nonempty → IsWellOrdered W → ∃ u, IsLUB W u) := by
  constructor
  · intro hchain W hWne hWwo
    exact hchain W hWne hWwo.isChain
  · intro hwo C ⟨c₀, hc₀⟩ hC
    obtain ⟨W, hWC, hWwo, hcof⟩ := exists_cofinal_isWellOrdered_of_isChain hC
    have hWne : W.Nonempty := by
      obtain ⟨w, hw, _⟩ := hcof c₀ hc₀
      exact ⟨w, hw⟩
    obtain ⟨u, hu⟩ := hwo W hWne hWwo
    refine ⟨u, ?_, ?_⟩
    · intro c hc
      obtain ⟨w, hw, hcw⟩ := hcof c hc
      exact le_trans hcw (hu.1 hw)
    · intro v hv
      exact hu.2 fun w hw ↦ hv (hWC hw)

end PartialOrder

section Witnesses

/-- Intended-domain witness 1 (`WithTop ℕ`): every nonempty well-ordered subset has a least upper
bound, the successor map `WithTop.map Nat.succ` is progressive with unique fixed point `⊤`, and
`⊤` is maximal. -/
example : ∃ ω : WithTop ℕ, WithTop.map Nat.succ ω = ω ∧ IsMax ω := by
  have hlub : ∀ W : Set (WithTop ℕ), W.Nonempty → IsWellOrdered W → ∃ u, IsLUB W u := by
    intro W hWne _
    classical
    by_cases hbdd : ∃ n : ℕ, ∀ w ∈ W, w ≤ (n : WithTop ℕ)
    · have hm_exists : ∃ m : ℕ, (∀ w ∈ W, w ≤ (m : WithTop ℕ)) ∧
          ∀ k < m, ¬ ∀ w ∈ W, w ≤ (k : WithTop ℕ) :=
        ⟨Nat.find hbdd, Nat.find_spec hbdd, fun k hk ↦ Nat.find_min hbdd hk⟩
      obtain ⟨m, hm, hmin⟩ := hm_exists
      have hmW : (m : WithTop ℕ) ∈ W := by
        cases m with
        | zero =>
          obtain ⟨w, hw⟩ := hWne
          have hw0 : w ≤ ((0 : ℕ) : WithTop ℕ) := hm w hw
          cases w with
          | top => simp at hw0
          | coe k =>
            have hk : k = 0 := Nat.le_zero.1 (WithTop.coe_le_coe.1 hw0)
            subst hk
            exact hw
        | succ k =>
          have hnot : ¬ ∀ w ∈ W, w ≤ (k : WithTop ℕ) :=
            hmin k (Nat.lt_succ_self k)
          push Not at hnot
          obtain ⟨w, hwW, hwk⟩ := hnot
          have hwm : w ≤ ((k + 1 : ℕ) : WithTop ℕ) := hm w hwW
          cases w with
          | top => simp at hwm
          | coe j =>
            have hj1 : j ≤ k + 1 := WithTop.coe_le_coe.1 hwm
            have hj2 : k < j := WithTop.coe_lt_coe.1 hwk
            have hjeq : j = k + 1 := Nat.le_antisymm hj1 hj2
            subst hjeq
            exact hwW
      exact ⟨(m : WithTop ℕ), hm, fun v hv ↦ hv hmW⟩
    · refine ⟨⊤, fun w _ ↦ le_top, fun v hv ↦ ?_⟩
      cases v with
      | top => exact le_rfl
      | coe n => exact (hbdd ⟨n, hv⟩).elim
  have hf : IsProgressive (WithTop.map Nat.succ) := by
    intro x
    cases x with
    | top => simp
    | coe n =>
      exact WithTop.coe_le_coe.2 (Nat.le_succ n)
  obtain ⟨ω, hfix⟩ := exists_isFixedPt_of_isProgressive hlub hf
  have hωtop : ω = ⊤ := by
    cases ω with
    | top => rfl
    | coe n =>
      exfalso
      have hsucc : Nat.succ n = n := WithTop.coe_injective hfix
      exact Nat.succ_ne_self n hsucc
  subst hωtop
  exact ⟨⊤, hfix, isMax_top⟩

/-- Intended-domain witness 2 (union-closed family `{A : Set ℕ | A.Subsingleton}`): satisfies the
well-ordered LUB completeness hypothesis via `⋃₀`, admits no strictly progressive self-map, and has
maximal elements `{n}` (as well as non-maximal element `∅`). -/
example :
    (∀ W : Set {A : Set ℕ // A.Subsingleton},
      W.Nonempty → IsWellOrdered W → ∃ u, IsLUB W u) ∧
    (∀ f : {A : Set ℕ // A.Subsingleton} → {A : Set ℕ // A.Subsingleton},
      ¬ IsStrictlyProgressive f) ∧
    (∃ m : {A : Set ℕ // A.Subsingleton}, IsMax m) := by
  let P := {A : Set ℕ // A.Subsingleton}
  have hneP : Nonempty P := ⟨⟨∅, Set.subsingleton_empty⟩⟩
  have hlub : ∀ W : Set P, W.Nonempty → IsWellOrdered W → ∃ u, IsLUB W u := by
    intro W _ hWwo
    have hsub : (⋃ A ∈ W, A.1).Subsingleton := by
      intro x hx y hy
      rcases Set.mem_iUnion₂.1 hx with ⟨A, hAW, hxA⟩
      rcases Set.mem_iUnion₂.1 hy with ⟨B, hBW, hyB⟩
      rcases hWwo.total hAW hBW with hAB | hBA
      · exact B.2 (hAB hxA) hyB
      · exact A.2 hxA (hBA hyB)
    refine ⟨⟨⋃ A ∈ W, A.1, hsub⟩, ?_, ?_⟩
    · intro A hAW x hxA
      exact Set.mem_biUnion hAW hxA
    · intro U hU x hx
      rcases Set.mem_iUnion₂.1 hx with ⟨A, hAW, hxA⟩
      exact hU hAW hxA
  exact ⟨hlub, @no_strictlyProgressive P _ hneP hlub,
    @exists_isMax_of_wellOrdered_lub P _ hneP hlub⟩

/-- Sharpness counterexample: without the well-ordered LUB hypothesis, `(ℕ, ≤)` admits the
strictly progressive map `Nat.succ`, has no fixed point for `Nat.succ`, and has no maximal element.
-/
example :
    IsStrictlyProgressive (Nat.succ : ℕ → ℕ) ∧
    (∀ n : ℕ, Nat.succ n ≠ n) ∧
    (∀ m : ℕ, ¬ IsMax m) :=
  ⟨fun n ↦ Nat.lt_succ_self n, fun n ↦ Nat.succ_ne_self n, fun m hm ↦
    not_lt_of_ge (hm (Nat.le_succ m)) (Nat.lt_succ_self m)⟩

end Witnesses

end Papers.arxiv_2605_08274
