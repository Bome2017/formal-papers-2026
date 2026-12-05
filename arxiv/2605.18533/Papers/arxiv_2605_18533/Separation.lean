module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Lucci, Diego Delle Donne, Mariana
   Escalante, "Capacitated power dominating set problem: a solution approach based on forbidden
   propagation sets", arXiv:2605.18533, https://arxiv.org/abs/2605.18533v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_18533.Formulations

/-!
# Dynamic Constraint Generation, Greedy Chord Trimming, and Lazy Separation for CPDS

Formalization under standard Lean axioms of the lazy-constraint separation routines for `FPS-IP`
and `EFPS-IP`, greedy chord trimming of directed cycles, initial degree-2 / 2-cycle cut pools, and
finite termination of dynamic cut generation:

1. **Greedy chord trimming**: `greedyChordTrim`, `greedyChordTrim_mem_cycles`,
   `isChordlessCycle_greedyChordTrim`, `cycleVerts_greedyChordTrim_subset`.
2. **FPS and EFPS lazy separation**: `separateFPS`, `separateFPS_eq_none_iff`,
   `separateFPS_eq_some_spec`, `separateEFPS`, `separateEFPS_eq_none_iff`,
   `separateEFPS_eq_some_spec`.
3. **Initial cut pools & finite termination**: `cycles2`, `cycles2_def`, `mem_cycles2`,
   `minFPS2_subset_minimalFPSFamily`, `cycles2_subset_cycles`, and `ncard_insert_sdiff_lt`.

## Source correspondence
- `main.tex`, Section 4.3 (`\label{sec.constraint.generation}`, lines 1348–1404):
  - `greedyChordTrim`, `greedyChordTrim_mem_cycles`, `isChordlessCycle_greedyChordTrim`,
    `cycleVerts_greedyChordTrim_subset`.
  - `separateFPS`, `separateFPS_eq_none_iff`, `separateFPS_eq_some_spec`.
  - `separateEFPS`, `separateEFPS_eq_none_iff`, `separateEFPS_eq_some_spec`.
  - `cycles2`, `minFPS2_subset_minimalFPSFamily`, `cycles2_subset_cycles`,
    `ncard_insert_sdiff_lt`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2605_18533

section LazyConstraintSeparation

variable {V : Type*}

/-- Greedily trims chords from a directed cycle `C` in a loopless digraph `D` until a chordless
cycle is reached, recursing on strictly decreasing `C.ncard`. -/
noncomputable def greedyChordTrim (D : Digraph V) (C : Set (V × V)) : Set (V × V) :=
  @dite _ (D.IsLoopless ∧ C ∈ cycles D ∧ ∃ e, IsChord D C e) (Classical.propDecidable _)
    (fun h ↦
      let C' := Classical.choose
        (exists_shorter_cycle_of_isChord h.1 h.2.1 (Classical.choose_spec h.2.2))
      greedyChordTrim D C')
    (fun _ ↦ C)
termination_by C.ncard
decreasing_by
  exact (Classical.choose_spec
    (exists_shorter_cycle_of_isChord h.1 h.2.1 (Classical.choose_spec h.2.2))).2.2.2.2

/-- `greedyChordTrim D C` always produces a cycle in `cycles D` when `D` is loopless and
`C ∈ cycles D`. -/
theorem greedyChordTrim_mem_cycles {D : Digraph V} (hloop : D.IsLoopless) {C : Set (V × V)}
    (hC : C ∈ cycles D) : greedyChordTrim D C ∈ cycles D := by
  classical
  rw [greedyChordTrim]
  split_ifs with hcond
  · exact greedyChordTrim_mem_cycles hloop (Classical.choose_spec
      (exists_shorter_cycle_of_isChord hloop hC (Classical.choose_spec hcond.2.2))).1
  · exact hC
termination_by C.ncard
decreasing_by
  exact (Classical.choose_spec
    (exists_shorter_cycle_of_isChord hloop hC (Classical.choose_spec hcond.2.2))).2.2.2.2

/-- `greedyChordTrim D C` produces a chordless cycle in `D` whenever `D` is loopless and
`C ∈ cycles D`. -/
theorem isChordlessCycle_greedyChordTrim {D : Digraph V} (hloop : D.IsLoopless) {C : Set (V × V)}
    (hC : C ∈ cycles D) : IsChordlessCycle D (greedyChordTrim D C) := by
  classical
  rw [greedyChordTrim]
  split_ifs with hcond
  · exact isChordlessCycle_greedyChordTrim hloop (Classical.choose_spec
      (exists_shorter_cycle_of_isChord hloop hC (Classical.choose_spec hcond.2.2))).1
  · exact ⟨hC, fun e he ↦ hcond ⟨hloop, hC, e, he⟩⟩
termination_by C.ncard
decreasing_by
  exact (Classical.choose_spec
    (exists_shorter_cycle_of_isChord hloop hC (Classical.choose_spec hcond.2.2))).2.2.2.2

/-- The trimmed cycle `greedyChordTrim D C` visits only vertices of `C`. -/
theorem cycleVerts_greedyChordTrim_subset {D : Digraph V} (hloop : D.IsLoopless)
    {C : Set (V × V)} (hC : C ∈ cycles D) :
    cycleVerts (greedyChordTrim D C) ⊆ cycleVerts C := by
  classical
  rw [greedyChordTrim]
  split_ifs with hcond
  · have hspec := Classical.choose_spec
      (exists_shorter_cycle_of_isChord hloop hC (Classical.choose_spec hcond.2.2))
    exact (cycleVerts_greedyChordTrim_subset hloop hspec.1).trans hspec.2.2.2.1
  · exact Set.Subset.rfl
termination_by C.ncard
decreasing_by
  exact (Classical.choose_spec
    (exists_shorter_cycle_of_isChord hloop hC (Classical.choose_spec hcond.2.2))).2.2.2.2

/-- Lazy-constraint separation procedure for `FPS-IP`: returns `none` when the decoded assignment
`decodeDomAssignment G k s w` already monitors all vertices, and otherwise trims a cycle of
`precDigraph G (activePropSet y)` in `(ρ.monitoredSet V_P)ᶜ` to a chordless cycle `C̃` and chooses
one active imposing propagation per arc of `C̃`. -/
noncomputable def separateFPS (G : SimpleGraph V) (V_P : Set V) (k : ℕ) (s : V → ℤ)
    (w : domArcSet G k → ℤ) (y : potProp G V_P → ℤ) : Option (Set (V × V)) :=
  let ρ := decodeDomAssignment G k s w
  let F := activePropSet y
  @dite _ ((ρ.monitoredSet V_P ≠ Set.univ) ∧
      (∃ C ∈ cycles (precDigraph G F), cycleVerts C ⊆ (ρ.monitoredSet V_P)ᶜ))
    (Classical.propDecidable _)
    (fun h ↦
      let C := Classical.choose h.2
      let Ctilde := greedyChordTrim (precDigraph G F) C
      some {p | ∃ (e : V × V) (he : e ∈ Ctilde), p = Classical.choose
        (nonempty_phi_inter_of_adj_precDigraph (activePropSet_subset_potProp y)
          (adj_of_mem_cycles (greedyChordTrim_mem_cycles (isLoopless_precDigraph G F)
            (Classical.choose_spec h.2).1) he))})
    (fun _ ↦ none)

/-- `separateFPS G V_P k s w y = none` iff `decodeDomAssignment G k s w` is a `k`-CPDF of `(G, V_P)`
under `(R1)`, `(R2)`, and binary integrality. -/
theorem separateFPS_eq_none_iff [Finite V] {G : SimpleGraph V} {V_P : Set V} {k : ℕ}
    {s : V → ℤ} {w : domArcSet G k → ℤ} {y : potProp G V_P → ℤ}
    (hs : IsBinaryVec s) (hw : IsBinaryVec w) (hy : IsBinaryVec y)
    (hR1 : SatisfiesCoverR1 G V_P k s w y) (hR2 : SatisfiesCapR2 G k s w) :
    separateFPS G V_P k s w y = none ↔ (decodeDomAssignment G k s w).IsKCapPowerDom V_P k := by
  classical
  let ρ := decodeDomAssignment G k s w
  let F := activePropSet y
  have hcap : ρ.IsKCapacitated k := isKCapacitated_decodeDomAssignment hw hR2
  refine ⟨fun hnone ↦ ?_, fun hpow ↦ ?_⟩
  · by_contra hnot
    obtain ⟨-, C, hC, hverts⟩ := fps_and_unmonitored_cycle_of_cover_and_cap hs hw hy hR1 hR2 hnot
    rw [separateFPS] at hnone
    split_ifs at hnone with hcond
    · exact absurd ⟨fun huniv ↦ hnot ⟨hcap, huniv⟩, C, hC, hverts⟩ hcond
  · rw [separateFPS]
    split_ifs with hcond
    · exact False.elim (hcond.1 hpow.2)
    · rfl

/-- Soundness and completeness of `separateFPS`: when `decodeDomAssignment G k s w` is not a
`k`-CPDF for an `F_sub`-feasible solution, `separateFPS` returns `some F̃` where
`F̃ ∈ minimalFPSFamily G V_P`, `F̃ ∉ F_sub`, and the FPS cut of `F̃` is strictly violated by `y`. -/
theorem separateFPS_eq_some_spec [Finite V] {G : SimpleGraph V} {V_P : Set V} {k : ℕ}
    {F_sub : Set (Set (V × V))} {s : V → ℤ} {w : domArcSet G k → ℤ} {y : potProp G V_P → ℤ}
    (hfeas : IsFPSIPSubFeasible G V_P k F_sub s w y)
    (hnot : ¬ (decodeDomAssignment G k s w).IsKCapPowerDom V_P k) :
    ∃ Ftilde : Set (V × V),
      separateFPS G V_P k s w y = some Ftilde ∧
      Ftilde ∈ minimalFPSFamily G V_P ∧
      Ftilde ∉ F_sub ∧
      (Ftilde.ncard : ℤ) - 1 <
        ∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1 ∈ Ftilde}).toFinset, y p := by
  classical
  let ρ := decodeDomAssignment G k s w
  let F := activePropSet y
  obtain ⟨-, C₀, hC₀, hverts₀⟩ :=
    fps_and_unmonitored_cycle_of_isFPSIPSubFeasible hfeas hnot
  have hcap : ρ.IsKCapacitated k :=
    isKCapacitated_decodeDomAssignment hfeas.2.1 hfeas.2.2.2.2.1
  have hcond : (ρ.monitoredSet V_P ≠ Set.univ) ∧
      (∃ C ∈ cycles (precDigraph G F), cycleVerts C ⊆ (ρ.monitoredSet V_P)ᶜ) :=
    ⟨fun huniv ↦ hnot ⟨hcap, huniv⟩, C₀, hC₀, hverts₀⟩
  let C := Classical.choose hcond.2
  have hC : C ∈ cycles (precDigraph G F) := (Classical.choose_spec hcond.2).1
  let Ctilde := greedyChordTrim (precDigraph G F) C
  have hCtilde_chord : IsChordlessCycle (precDigraph G F) Ctilde :=
    isChordlessCycle_greedyChordTrim (isLoopless_precDigraph G F) hC
  let f : Ctilde → V × V := fun e ↦ Classical.choose
    (nonempty_phi_inter_of_adj_precDigraph (activePropSet_subset_potProp y)
      (adj_of_mem_cycles (greedyChordTrim_mem_cycles (isLoopless_precDigraph G F) hC) e.2))
  let Ftilde : Set (V × V) := Set.range f
  have hf_phi : ∀ e : Ctilde, f e ∈ phi G V_P e.1 := fun e ↦
    (Classical.choose_spec (nonempty_phi_inter_of_adj_precDigraph (activePropSet_subset_potProp y)
      (adj_of_mem_cycles (greedyChordTrim_mem_cycles (isLoopless_precDigraph G F) hC) e.2))).1
  have hf_F : ∀ e : Ctilde, f e ∈ F := fun e ↦
    (Classical.choose_spec (nonempty_phi_inter_of_adj_precDigraph (activePropSet_subset_potProp y)
      (adj_of_mem_cycles (greedyChordTrim_mem_cycles (isLoopless_precDigraph G F) hC) e.2))).2
  have hF_fps : IsFPS G V_P F := ⟨activePropSet_subset_potProp y, ⟨C, hC⟩⟩
  have hFtilde_sub_F : Ftilde ⊆ F := by rintro _ ⟨e, rfl⟩; exact hf_F e
  have hMin : MinimallyImposes G V_P Ctilde Ftilde :=
    (minimallyImposes_iff_exists_choice hF_fps hCtilde_chord.1 hFtilde_sub_F).mpr ⟨f, hf_phi, rfl⟩
  have hFtilde_min : IsMinimalFPS G V_P Ftilde :=
    isMinimalFPS_of_isChordlessCycle_of_minimallyImposes hF_fps hCtilde_chord hFtilde_sub_F hMin
  have hsum := sum_filter_val_eq_ncard hFtilde_min.1.1 hfeas.2.2.1 fun p hp ↦ hFtilde_sub_F hp
  have hnot_mem : Ftilde ∉ F_sub := fun hmem ↦ by
    have hcut := hfeas.2.2.2.2.2 Ftilde hmem; omega
  have hsep : separateFPS G V_P k s w y = some Ftilde := by
    rw [separateFPS]
    split_ifs with hcond'
    · dsimp only
      congr 1
      apply Set.ext
      intro p
      exact ⟨fun ⟨e, he, hp⟩ ↦ ⟨⟨e, he⟩, hp.symm⟩, fun ⟨⟨e, he⟩, hp⟩ ↦ ⟨e, he, hp.symm⟩⟩
    · exact absurd hcond hcond'
  exact ⟨Ftilde, hsep, hFtilde_min, hnot_mem, by omega⟩

/-- Adapted lazy-constraint separation procedure for `EFPS-IP`: returns `none` when `ρ` monitors
every vertex, and otherwise returns the chordless cycle `C̃ ∈ cycles (fullPrecDigraph G V_P)`
obtained by trimming a cycle of `precDigraph G (activePropSet y)` in `(ρ.monitoredSet V_P)ᶜ`. -/
noncomputable def separateEFPS (G : SimpleGraph V) (V_P : Set V) (k : ℕ) (s : V → ℤ)
    (w : domArcSet G k → ℤ) (y : potProp G V_P → ℤ) : Option (Set (V × V)) :=
  let ρ := decodeDomAssignment G k s w
  let F := activePropSet y
  @dite _ ((ρ.monitoredSet V_P ≠ Set.univ) ∧
      (∃ C ∈ cycles (precDigraph G F), cycleVerts C ⊆ (ρ.monitoredSet V_P)ᶜ))
    (Classical.propDecidable _)
    (fun h ↦ some (greedyChordTrim (precDigraph G F) (Classical.choose h.2)))
    (fun _ ↦ none)

/-- `separateEFPS G V_P k s w y = none` iff `decodeDomAssignment G k s w` is a `k`-CPDF of
`(G, V_P)` under `(R1)`, `(R2)`, and binary integrality. -/
theorem separateEFPS_eq_none_iff [Finite V] {G : SimpleGraph V} {V_P : Set V} {k : ℕ}
    {s : V → ℤ} {w : domArcSet G k → ℤ} {y : potProp G V_P → ℤ}
    (hs : IsBinaryVec s) (hw : IsBinaryVec w) (hy : IsBinaryVec y)
    (hR1 : SatisfiesCoverR1 G V_P k s w y) (hR2 : SatisfiesCapR2 G k s w) :
    separateEFPS G V_P k s w y = none ↔ (decodeDomAssignment G k s w).IsKCapPowerDom V_P k := by
  classical
  let ρ := decodeDomAssignment G k s w
  let F := activePropSet y
  have hcap : ρ.IsKCapacitated k := isKCapacitated_decodeDomAssignment hw hR2
  refine ⟨fun hnone ↦ ?_, fun hpow ↦ ?_⟩
  · by_contra hnot
    obtain ⟨-, C, hC, hverts⟩ := fps_and_unmonitored_cycle_of_cover_and_cap hs hw hy hR1 hR2 hnot
    rw [separateEFPS] at hnone
    split_ifs at hnone with hcond
    · exact absurd ⟨fun huniv ↦ hnot ⟨hcap, huniv⟩, C, hC, hverts⟩ hcond
  · rw [separateEFPS]
    split_ifs with hcond
    · exact False.elim (hcond.1 hpow.2)
    · rfl

private lemma eq_of_mem_cycles_snd_local {D : Digraph V} {C : Set (V × V)} (hC : C ∈ cycles D)
    {e₁ e₂ : V × V} (h₁ : e₁ ∈ C) (h₂ : e₂ ∈ C) (hs : e₁.2 = e₂.2) : e₁ = e₂ := by
  rcases e₁ with ⟨u₁, v₁⟩; rcases e₂ with ⟨u₂, v₂⟩
  obtain rfl : v₁ = v₂ := hs
  exact Prod.ext (eq_of_mem_cycles_snd_eq hC h₁ h₂) rfl

/-- Soundness and completeness of `separateEFPS`: when `decodeDomAssignment G k s w` is not a
`k`-CPDF for a `C_sub`-feasible solution, `separateEFPS` returns `some C̃` where
`C̃ ∈ cycles (fullPrecDigraph G V_P)`, `C̃ ∉ C_sub`, and the EFPS cut for `phiCycle G V_P C̃` is
strictly violated by `y`. -/
theorem separateEFPS_eq_some_spec [Finite V] {G : SimpleGraph V} {V_P : Set V} {k : ℕ}
    {C_sub : Set (Set (V × V))} {s : V → ℤ} {w : domArcSet G k → ℤ} {y : potProp G V_P → ℤ}
    (hfeas : IsEFPSIPSubFeasible G V_P k C_sub s w y)
    (hnot : ¬ (decodeDomAssignment G k s w).IsKCapPowerDom V_P k) :
    ∃ Ctilde : Set (V × V),
      separateEFPS G V_P k s w y = some Ctilde ∧
      Ctilde ∈ cycles (fullPrecDigraph G V_P) ∧
      Ctilde ∉ C_sub ∧
      (Ctilde.ncard : ℤ) - 1 <
        ∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1 ∈ phiCycle G V_P Ctilde}).toFinset, y p := by
  classical
  let ρ := decodeDomAssignment G k s w
  let F := activePropSet y
  obtain ⟨-, C₀, hC₀, hverts₀⟩ :=
    fps_and_unmonitored_cycle_of_cover_and_cap hfeas.1 hfeas.2.1 hfeas.2.2.1 hfeas.2.2.2.1
      hfeas.2.2.2.2.1 hnot
  have hcap : ρ.IsKCapacitated k :=
    isKCapacitated_decodeDomAssignment hfeas.2.1 hfeas.2.2.2.2.1
  have hcond : (ρ.monitoredSet V_P ≠ Set.univ) ∧
      (∃ C ∈ cycles (precDigraph G F), cycleVerts C ⊆ (ρ.monitoredSet V_P)ᶜ) :=
    ⟨fun huniv ↦ hnot ⟨hcap, huniv⟩, C₀, hC₀, hverts₀⟩
  let C := Classical.choose hcond.2
  have hC : C ∈ cycles (precDigraph G F) := (Classical.choose_spec hcond.2).1
  let Ctilde := greedyChordTrim (precDigraph G F) C
  have hCtilde_F : Ctilde ∈ cycles (precDigraph G F) :=
    greedyChordTrim_mem_cycles (isLoopless_precDigraph G F) hC
  have hCtilde_full : Ctilde ∈ cycles (fullPrecDigraph G V_P) :=
    cycles_mono (precDigraph_mono (activePropSet_subset_potProp y)) hCtilde_F
  let f : Ctilde → potProp G V_P := fun e ↦
    let hne := nonempty_phi_inter_of_adj_precDigraph (activePropSet_subset_potProp y)
      (adj_of_mem_cycles hCtilde_F e.2)
    ⟨Classical.choose hne, (Classical.choose_spec hne).1.1⟩
  have hf_mem : ∀ e : Ctilde, f e ∈
      (Set.toFinite {p : potProp G V_P | p.1 ∈ phiCycle G V_P Ctilde}).toFinset := fun e ↦ by
    rw [Set.Finite.mem_toFinset]
    exact mem_phiCycle.mpr ⟨e.1, e.2, (Classical.choose_spec
      (nonempty_phi_inter_of_adj_precDigraph (activePropSet_subset_potProp y)
        (adj_of_mem_cycles hCtilde_F e.2))).1⟩
  have hf_inj : Function.Injective f := fun e₁ e₂ heq ↦ by
    have hval : (f e₁).1 = (f e₂).1 := congrArg Subtype.val heq
    have hp₁ := (Classical.choose_spec (nonempty_phi_inter_of_adj_precDigraph
      (activePropSet_subset_potProp y) (adj_of_mem_cycles hCtilde_F e₁.2))).1
    have hp₂ := (Classical.choose_spec (nonempty_phi_inter_of_adj_precDigraph
      (activePropSet_subset_potProp y) (adj_of_mem_cycles hCtilde_F e₂.2))).1
    have hsnd : e₁.1.2 = e₂.1.2 :=
      (snd_eq_of_mem_phi hp₁).symm.trans ((congrArg Prod.snd hval).trans (snd_eq_of_mem_phi hp₂))
    exact Subtype.ext (eq_of_mem_cycles_snd_local hCtilde_F e₁.2 e₂.2 hsnd)
  have hf_y1 : ∀ e : Ctilde, y (f e) = 1 := fun e ↦
    (Classical.choose_spec (nonempty_phi_inter_of_adj_precDigraph (activePropSet_subset_potProp y)
      (adj_of_mem_cycles hCtilde_F e.2))).2.2
  have himg_sub : (Set.toFinite Ctilde).toFinset.attach.image
      (fun e : (Set.toFinite Ctilde).toFinset ↦ f ⟨e.1, (Set.Finite.mem_toFinset _).mp e.2⟩) ⊆
      (Set.toFinite {p : potProp G V_P | p.1 ∈ phiCycle G V_P Ctilde}).toFinset := by
    intro p hp; obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hp; exact hf_mem _
  have hsum_ge : (Ctilde.ncard : ℤ) ≤
      ∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1 ∈ phiCycle G V_P Ctilde}).toFinset, y p := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg himg_sub
      (fun p _ _ ↦ nonneg_of_isBinaryVec hfeas.2.2.1 p)
    have hinj' : ∀ e₁ ∈ (Set.toFinite Ctilde).toFinset.attach,
        ∀ e₂ ∈ (Set.toFinite Ctilde).toFinset.attach,
          f ⟨e₁.1, (Set.Finite.mem_toFinset _).mp e₁.2⟩ =
            f ⟨e₂.1, (Set.Finite.mem_toFinset _).mp e₂.2⟩ → e₁ = e₂ := by
      intro ⟨v₁, hv₁⟩ _ ⟨v₂, hv₂⟩ _ heq
      have hsub := hf_inj heq
      have hveq : v₁ = v₂ := congrArg (fun x : Ctilde ↦ x.1) hsub
      subst hveq
      rfl
    rw [Finset.sum_image hinj'] at hle
    have hconst : ∑ e ∈ (Set.toFinite Ctilde).toFinset.attach,
        y (f ⟨e.1, (Set.Finite.mem_toFinset _).mp e.2⟩) = (Ctilde.ncard : ℤ) := by
      simp only [hf_y1, Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_one]
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    rw [hconst] at hle; exact hle
  have hnot_mem : Ctilde ∉ C_sub := fun hmem ↦ by
    have hcut := hfeas.2.2.2.2.2 Ctilde hmem; omega
  have hsep : separateEFPS G V_P k s w y = some Ctilde := by
    rw [separateEFPS]
    split_ifs with hcond'
    · rfl
    · exact absurd hcond hcond'
  exact ⟨Ctilde, hsep, hCtilde_full, hnot_mem, by omega⟩

/-- The family $\mathcal{C}_2(D)$ of all directed `2`-cycles of the full precedence digraph
`fullPrecDigraph G V_P`, used as the initial EFPS cut pool. -/
def cycles2 (G : SimpleGraph V) (V_P : Set V) : Set (Set (V × V)) :=
  {C ∈ cycles (fullPrecDigraph G V_P) | C.ncard = 2}

theorem cycles2_def (G : SimpleGraph V) (V_P : Set V) :
    cycles2 G V_P = {C ∈ cycles (fullPrecDigraph G V_P) | C.ncard = 2} := rfl

@[simp, grind =]
theorem mem_cycles2 {G : SimpleGraph V} {V_P : Set V} {C : Set (V × V)} :
    C ∈ cycles2 G V_P ↔ C ∈ cycles (fullPrecDigraph G V_P) ∧ C.ncard = 2 := .rfl

/-- Every minimum-cardinality FPS of size `2` belongs to `minimalFPSFamily G V_P`. -/
theorem minFPS2_subset_minimalFPSFamily (G : SimpleGraph V) (V_P : Set V) :
    minFPS2 G V_P ⊆ minimalFPSFamily G V_P := fun _ h ↦ h.1

/-- Every directed `2`-cycle in `cycles2 G V_P` belongs to `cycles (fullPrecDigraph G V_P)`. -/
theorem cycles2_subset_cycles (G : SimpleGraph V) (V_P : Set V) :
    cycles2 G V_P ⊆ cycles (fullPrecDigraph G V_P) := fun _ h ↦ h.1

/-- Finite-termination progress lemma for lazy cut generation: adding a separated cut `x ∈ U \ S`
into `S` strictly decreases `(U \ S).ncard` (applicable to both `U = minimalFPSFamily G V_P` and
`U = cycles (fullPrecDigraph G V_P)`). -/
theorem ncard_insert_sdiff_lt [Finite V] {U S : Set (Set (V × V))} {x : Set (V × V)}
    (hxU : x ∈ U) (hxS : x ∉ S) :
    (U \ insert x S).ncard < (U \ S).ncard := by
  have hfin : (U \ S).Finite := Set.toFinite _
  have hx_mem : x ∈ U \ S := ⟨hxU, hxS⟩
  have hdiff : U \ insert x S = (U \ S) \ {x} := by
    ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; tauto
  rw [hdiff]
  have hadd : ((U \ S) \ {x}).ncard + 1 = (U \ S).ncard :=
    Set.ncard_sdiff_singleton_add_one hx_mem hfin
  omega

end LazyConstraintSeparation

end Papers.arxiv_2605_18533
