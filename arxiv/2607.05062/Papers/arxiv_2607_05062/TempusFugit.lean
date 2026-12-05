module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bisping, Tobias Loch, Mustafa
   Mohsen, Alessio Nicolo Perna, Maximilian Lukas Stamm, "Tempus fugit: Anyone can understand
   temporal logic if they have to save the realm", arXiv:2607.05062,
   https://arxiv.org/abs/2607.05062. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05062.Semantics
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Insert

/-!
# *Tempus fugit* Runes, Example 3, Card Mechanics, and Quasi-Infinite Trace Stability

This module formalizes the concrete *Tempus fugit* domain from Benjamin Bisping, Tobias Loch,
Mustafa Mohsen, Alessio Nicolo Perna, and Maximilian Lukas Stamm, *"Tempus fugit: Anyone can
understand temporal logic if they have to save the realm"* (`arXiv:2607.05062`):

- The four-rune atomic proposition set `AP_TF = {L, T, N, S}` (`main.tex:244-251, 329`).
- Example 3 (`ex:pltl`, `main.tex:249-270`): the *Lightning rain* formula
  `φ_L = ○⁻¹○⁻¹N ∧ ◇⁻¹(L ∧ T) ∧ S` and the two concrete traces `σ_L` and `σ_R`, proving
  `σ_L, 3 ⊨ φ_L`, `σ_L, 2 ⊭ φ_L`, and `σ_R, 5 ⊨ φ_L` along with every intermediate step stated
  in the example.
- Section 3.2 (`subsec:repr-ltl`, `main.tex:336-353`): the universal follow-up theorem that
  playing *Lightning rain* (activating `L` from the current time onward) always enables
  *Dark beam* (`□(L ∨ N) ∧ ◇⁻¹S`), both immediately and at any subsequent time step, and
  persists under quasi-infinite trace extension with default future valuations containing `L`.
- Fragment classifications, non-triviality (Section 4.1, `main.tex:350, 406-410`), computable
  syntax-tree evaluation checks on `σ_L` and `σ_R`, and upstream `Cslib.Logic.Modal.BTL`
  instantiation for *Dark beam*.
-/

public section

namespace Papers.arxiv_2607_05062

open Cslib.Logic.Modal
open scoped Cslib.Logic.InferenceSystem Cslib.Logic.Modal.BTL

/-- The four runes forming the atomic proposition set `AP_TF = {L, T, N, S}` of *Tempus fugit*
(Example 3, `ex:pltl`, `main.tex:244-251, 329`). -/
inductive Rune : Type where
  /-- Light rune `L`. -/
  | light
  /-- Transform rune `T`. -/
  | transform
  /-- Nature rune `N`. -/
  | nature
  /-- Strength rune `S`. -/
  | strength
  deriving DecidableEq

/-- Canonical `Fintype` instance witnessing that `Rune` consists of four distinct runes. -/
instance instFintypeRune : Fintype Rune where
  elems := {.light, .transform, .nature, .strength}
  complete := by
    intro r
    cases r <;> simp

/-- `AP_TF` has cardinality `4` (`main.tex:251, 273, 329`). -/
theorem card_rune : Fintype.card Rune = 4 := by
  rfl

/-- The formula `φ_L := ○⁻¹○⁻¹N ∧ ◇⁻¹(L ∧ T) ∧ S` from Example 3 (`ex:pltl`, `main.tex:251`) and
the *Lightning rain* card in Figure 1 (`main.tex:330`). -/
def lightningRainFormula : Formula Rune :=
  Formula.conj
    (Formula.conj
      (Formula.previous (Formula.previous (Formula.atom .nature)))
      (Formula.once (Formula.conj (Formula.atom .light) (Formula.atom .transform))))
    (Formula.atom .strength)

/-- The activation condition `□(L ∨ N) ∧ ◇⁻¹S` of the *Dark beam* card
(Section 3.2, `main.tex:342`). -/
def darkBeamFormula : Formula Rune :=
  Formula.conj
    (Formula.globally (Formula.disj (Formula.atom .light) (Formula.atom .nature)))
    (Formula.once (Formula.atom .strength))

/-- The four-step trace `σ_L = ⟨{L, T}, {N}, {S}, {S}⟩` from Example 3
(`ex:pltl`, `main.tex:254`). -/
def sigmaL : FiniteTrace Rune :=
  ⟨[{.light, .transform}, {.nature}, {.strength}, {.strength}], List.cons_ne_nil _ _⟩

/-- The length of `σ_L` is `4`. -/
@[simp]
theorem length_sigmaL : sigmaL.length = 4 := by
  rfl

/-- Index into `σ_L` by `Fin 4`. -/
def sigmaLIdx (k : Fin 4) : Fin sigmaL.length :=
  k.cast length_sigmaL.symm

/-- The natural-number value of `sigmaLIdx k` is `k.val`. -/
@[simp]
theorem sigmaLIdx_val (k : Fin 4) : (sigmaLIdx k).val = k.val := by
  rfl

/-- State `σ_L[0] = {L, T}`. -/
@[simp]
theorem state_sigmaL_0 : sigmaL.state (sigmaLIdx 0) = {.light, .transform} := by
  have h := FiniteTrace.state_mk
    ([{.light, .transform}, {.nature}, {.strength}, {.strength}] : List (Set Rune))
    (List.cons_ne_nil _ _) ⟨0, by decide⟩
  exact h

/-- State `σ_L[1] = {N}`. -/
@[simp]
theorem state_sigmaL_1 : sigmaL.state (sigmaLIdx 1) = {.nature} := by
  have h := FiniteTrace.state_mk
    ([{.light, .transform}, {.nature}, {.strength}, {.strength}] : List (Set Rune))
    (List.cons_ne_nil _ _) ⟨1, by decide⟩
  exact h

/-- State `σ_L[2] = {S}`. -/
@[simp]
theorem state_sigmaL_2 : sigmaL.state (sigmaLIdx 2) = {.strength} := by
  have h := FiniteTrace.state_mk
    ([{.light, .transform}, {.nature}, {.strength}, {.strength}] : List (Set Rune))
    (List.cons_ne_nil _ _) ⟨2, by decide⟩
  exact h

/-- State `σ_L[3] = {S}`. -/
@[simp]
theorem state_sigmaL_3 : sigmaL.state (sigmaLIdx 3) = {.strength} := by
  have h := FiniteTrace.state_mk
    ([{.light, .transform}, {.nature}, {.strength}, {.strength}] : List (Set Rune))
    (List.cons_ne_nil _ _) ⟨3, by decide⟩
  exact h

/-- The eight-step trace `σ_R = ⟨{N, S}, {L}, {L}, {N}, {L, T}, {L, S}, ∅, ∅⟩` from Example 3
(`ex:pltl`, `main.tex:259-268`) and Figure 1 (`main.tex:333`). -/
def sigmaR : FiniteTrace Rune :=
  ⟨[{.nature, .strength}, {.light}, {.light}, {.nature},
    {.light, .transform}, {.light, .strength}, ∅, ∅], List.cons_ne_nil _ _⟩

/-- The length of `σ_R` is `8`. -/
@[simp]
theorem length_sigmaR : sigmaR.length = 8 := by
  rfl

/-- Index into `σ_R` by `Fin 8`. -/
def sigmaRIdx (k : Fin 8) : Fin sigmaR.length :=
  k.cast length_sigmaR.symm

/-- The natural-number value of `sigmaRIdx k` is `k.val`. -/
@[simp]
theorem sigmaRIdx_val (k : Fin 8) : (sigmaRIdx k).val = k.val := by
  rfl

/-- State `σ_R[0] = {N, S}`. -/
@[simp]
theorem state_sigmaR_0 : sigmaR.state (sigmaRIdx 0) = {.nature, .strength} := by
  have h := FiniteTrace.state_mk
    ([{.nature, .strength}, {.light}, {.light}, {.nature},
      {.light, .transform}, {.light, .strength}, ∅, ∅] : List (Set Rune))
    (List.cons_ne_nil _ _) ⟨0, by decide⟩
  exact h

/-- State `σ_R[1] = {L}`. -/
@[simp]
theorem state_sigmaR_1 : sigmaR.state (sigmaRIdx 1) = {.light} := by
  have h := FiniteTrace.state_mk
    ([{.nature, .strength}, {.light}, {.light}, {.nature},
      {.light, .transform}, {.light, .strength}, ∅, ∅] : List (Set Rune))
    (List.cons_ne_nil _ _) ⟨1, by decide⟩
  exact h

/-- State `σ_R[2] = {L}`. -/
@[simp]
theorem state_sigmaR_2 : sigmaR.state (sigmaRIdx 2) = {.light} := by
  have h := FiniteTrace.state_mk
    ([{.nature, .strength}, {.light}, {.light}, {.nature},
      {.light, .transform}, {.light, .strength}, ∅, ∅] : List (Set Rune))
    (List.cons_ne_nil _ _) ⟨2, by decide⟩
  exact h

/-- State `σ_R[3] = {N}`. -/
@[simp]
theorem state_sigmaR_3 : sigmaR.state (sigmaRIdx 3) = {.nature} := by
  have h := FiniteTrace.state_mk
    ([{.nature, .strength}, {.light}, {.light}, {.nature},
      {.light, .transform}, {.light, .strength}, ∅, ∅] : List (Set Rune))
    (List.cons_ne_nil _ _) ⟨3, by decide⟩
  exact h

/-- State `σ_R[4] = {L, T}`. -/
@[simp]
theorem state_sigmaR_4 : sigmaR.state (sigmaRIdx 4) = {.light, .transform} := by
  have h := FiniteTrace.state_mk
    ([{.nature, .strength}, {.light}, {.light}, {.nature},
      {.light, .transform}, {.light, .strength}, ∅, ∅] : List (Set Rune))
    (List.cons_ne_nil _ _) ⟨4, by decide⟩
  exact h

/-- State `σ_R[5] = {L, S}`. -/
@[simp]
theorem state_sigmaR_5 : sigmaR.state (sigmaRIdx 5) = {.light, .strength} := by
  have h := FiniteTrace.state_mk
    ([{.nature, .strength}, {.light}, {.light}, {.nature},
      {.light, .transform}, {.light, .strength}, ∅, ∅] : List (Set Rune))
    (List.cons_ne_nil _ _) ⟨5, by decide⟩
  exact h

/-- State `σ_R[6] = ∅`. -/
@[simp]
theorem state_sigmaR_6 : sigmaR.state (sigmaRIdx 6) = ∅ := by
  have h := FiniteTrace.state_mk
    ([{.nature, .strength}, {.light}, {.light}, {.nature},
      {.light, .transform}, {.light, .strength}, ∅, ∅] : List (Set Rune))
    (List.cons_ne_nil _ _) ⟨6, by decide⟩
  exact h

/-- State `σ_R[7] = ∅`. -/
@[simp]
theorem state_sigmaR_7 : sigmaR.state (sigmaRIdx 7) = ∅ := by
  have h := FiniteTrace.state_mk
    ([{.nature, .strength}, {.light}, {.light}, {.nature},
      {.light, .transform}, {.light, .strength}, ∅, ∅] : List (Set Rune))
    (List.cons_ne_nil _ _) ⟨7, by decide⟩
  exact h

section Example3

/-- Intermediate claim of Example 3 (`main.tex:255`): `σ_L, 1 ⊨ N`. -/
theorem sigmaL_satisfies_nature_at_1 :
    Satisfies sigmaL (sigmaLIdx 1) (Formula.atom .nature) := by
  rw [satisfies_atom, state_sigmaL_1]
  exact Set.mem_singleton Rune.nature

/-- Intermediate claim of Example 3 (`main.tex:255`): `σ_L, 0 ⊨ L ∧ T`. -/
theorem sigmaL_satisfies_light_transform_at_0 :
    Satisfies sigmaL (sigmaLIdx 0)
      (Formula.conj (Formula.atom .light) (Formula.atom .transform)) := by
  rw [satisfies_conj, satisfies_atom, satisfies_atom, state_sigmaL_0]
  exact ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩

/-- Intermediate claim of Example 3 (`main.tex:255`): `σ_L, 3 ⊨ S`. -/
theorem sigmaL_satisfies_strength_at_3 :
    Satisfies sigmaL (sigmaLIdx 3) (Formula.atom .strength) := by
  rw [satisfies_atom, state_sigmaL_3]
  exact Set.mem_singleton Rune.strength

/-- Example 3 (`ex:pltl`, `main.tex:255`): `σ_L, 3 ⊨ φ_L`. -/
theorem sigmaL_satisfies_lightningRain_at_3 :
    Satisfies sigmaL (sigmaLIdx 3) lightningRainFormula := by
  rw [lightningRainFormula, satisfies_conj, satisfies_conj]
  refine ⟨⟨?_, ?_⟩, sigmaL_satisfies_strength_at_3⟩
  · rw [satisfies_previous]
    refine ⟨by simp, ?_⟩
    rw [satisfies_previous]
    refine ⟨by simp, ?_⟩
    have hidx : (⟨(⟨(sigmaLIdx 3).val - 1, by simp⟩ : Fin sigmaL.length).val - 1, by simp⟩ :
        Fin sigmaL.length) = sigmaLIdx 1 := Fin.ext (by simp)
    rw [hidx]
    exact sigmaL_satisfies_nature_at_1
  · rw [satisfies_once]
    exact ⟨sigmaLIdx 0, by simp [Fin.le_def], sigmaL_satisfies_light_transform_at_0⟩

/-- Intermediate claim of Example 3 (`main.tex:256`): `σ_L, 2 ⊭ ○⁻¹○⁻¹N`. -/
theorem sigmaL_not_satisfies_prev_prev_nature_at_2 :
    ¬ Satisfies sigmaL (sigmaLIdx 2)
        (Formula.previous (Formula.previous (Formula.atom .nature))) := by
  rw [satisfies_previous]
  rintro ⟨_, hprev⟩
  rw [satisfies_previous] at hprev
  rcases hprev with ⟨_, hnat⟩
  have hidx : (⟨(⟨(sigmaLIdx 2).val - 1, by simp⟩ : Fin sigmaL.length).val - 1, by simp⟩ :
      Fin sigmaL.length) = sigmaLIdx 0 := Fin.ext (by simp)
  rw [hidx, satisfies_atom, state_sigmaL_0] at hnat
  simp at hnat

/-- Example 3 (`ex:pltl`, `main.tex:256`): `σ_L, 2 ⊭ φ_L`. -/
theorem sigmaL_not_satisfies_lightningRain_at_2 :
    ¬ Satisfies sigmaL (sigmaLIdx 2) lightningRainFormula := by
  rw [lightningRainFormula, satisfies_conj, satisfies_conj]
  rintro ⟨⟨hprev, _⟩, _⟩
  exact sigmaL_not_satisfies_prev_prev_nature_at_2 hprev

/-- Example 3 (`ex:pltl`, `main.tex:269`): `σ_R, 5 ⊨ φ_L`. -/
theorem sigmaR_satisfies_lightningRain_at_5 :
    Satisfies sigmaR (sigmaRIdx 5) lightningRainFormula := by
  rw [lightningRainFormula, satisfies_conj, satisfies_conj]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [satisfies_previous]
    refine ⟨by simp, ?_⟩
    rw [satisfies_previous]
    refine ⟨by simp, ?_⟩
    have hidx : (⟨(⟨(sigmaRIdx 5).val - 1, by simp⟩ : Fin sigmaR.length).val - 1, by simp⟩ :
        Fin sigmaR.length) = sigmaRIdx 3 := Fin.ext (by simp)
    rw [hidx, satisfies_atom, state_sigmaR_3]
    exact Set.mem_singleton Rune.nature
  · rw [satisfies_once]
    refine ⟨sigmaRIdx 4, by simp [Fin.le_def], ?_⟩
    rw [satisfies_conj, satisfies_atom, satisfies_atom, state_sigmaR_4]
    exact ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩
  · rw [satisfies_atom, state_sigmaR_5]
    exact Set.mem_insert_of_mem _ (Set.mem_singleton _)

/-- The two traces `σ_L` and `σ_R` of Example 3 are distinct (`main.tex:257`). -/
theorem sigmaL_ne_sigmaR : sigmaL ≠ sigmaR := by
  intro h
  have hlen : sigmaL.length = sigmaR.length := congrArg FiniteTrace.length h
  simp at hlen

/-- Example 3 (`ex:pltl`, `main.tex:257`): distinct finite traces can model the same `PLTL`
formula `φ_L`. -/
theorem distinct_models_of_lightningRain :
    ∃ (σ₁ σ₂ : FiniteTrace Rune) (i₁ : Fin σ₁.length) (i₂ : Fin σ₂.length),
      σ₁ ≠ σ₂ ∧ Satisfies σ₁ i₁ lightningRainFormula ∧ Satisfies σ₂ i₂ lightningRainFormula :=
  ⟨sigmaL, sigmaR, sigmaLIdx 3, sigmaRIdx 5,
    sigmaL_ne_sigmaR, sigmaL_satisfies_lightningRain_at_3, sigmaR_satisfies_lightningRain_at_5⟩

end Example3

section CardSynergyAndQuasiInfinite

/-- The side effect of casting *Lightning rain* at turn `i`: activate the light rune `L` at
position `i` and every later position in the finite trace (Section 3.2, `main.tex:337`). -/
def lightningRainEffect (σ : FiniteTrace Rune) (i : ℕ) : FiniteTrace Rune :=
  σ.activateFrom i .light

/-- `lightningRainEffect` preserves trace length. -/
@[simp]
theorem length_lightningRainEffect (σ : FiniteTrace Rune) (i : ℕ) :
    (lightningRainEffect σ i).length = σ.length := by
  exact FiniteTrace.length_activateFrom σ i .light

/-- Transport a time index across `lightningRainEffect`. -/
def lightningRainEffectIdx (σ : FiniteTrace Rune) (i : ℕ)
    (j : Fin σ.length) : Fin (lightningRainEffect σ i).length :=
  σ.activateFromIdx i .light j

/-- `lightningRainEffectIdx` preserves the underlying index value. -/
@[simp]
theorem lightningRainEffectIdx_val (σ : FiniteTrace Rune) (i : ℕ) (j : Fin σ.length) :
    (lightningRainEffectIdx σ i j).val = j.val :=
  FiniteTrace.activateFromIdx_val σ i .light j

/-- Section 3.2 (`subsec:repr-ltl`, `main.tex:337-342`): whenever *Lightning rain* is playable at
position `i` of a finite trace `σ`, applying its side effect makes *Dark beam*
(`□(L ∨ N) ∧ ◇⁻¹S`) playable at `i` and at every later position `k ≥ i`. -/
theorem lightningRain_followed_by_darkBeam_later (σ : FiniteTrace Rune) (i : Fin σ.length)
    (h : Satisfies σ i lightningRainFormula)
    (k : Fin (lightningRainEffect σ i.val).length) (hik : i.val ≤ k.val) :
    Satisfies (lightningRainEffect σ i.val) k darkBeamFormula := by
  rw [lightningRainFormula, satisfies_conj, satisfies_conj] at h
  have hS : Rune.strength ∈ σ.state i := (satisfies_atom Rune.strength).mp h.2
  rw [darkBeamFormula, satisfies_conj]
  constructor
  · rw [satisfies_globally]
    intro j hkj
    rw [satisfies_disj, satisfies_atom]
    refine Or.inl ?_
    have hij : i.val ≤ j.val := le_trans hik hkj
    exact FiniteTrace.mem_state_activateFrom_of_le σ i.val .light j hij
  · rw [satisfies_once]
    refine ⟨lightningRainEffectIdx σ i.val i, ?_, ?_⟩
    · simp [Fin.le_def, hik]
    · rw [satisfies_atom]
      exact FiniteTrace.subset_state_activateFrom σ i.val .light i hS

/-- Section 3.2 (`subsec:repr-ltl`, `main.tex:341-342`): *Lightning rain* can always be
immediately followed up by *Dark beam* at the same turn `i`. -/
theorem lightningRain_followed_by_darkBeam (σ : FiniteTrace Rune) (i : Fin σ.length)
    (h : Satisfies σ i lightningRainFormula) :
    Satisfies (lightningRainEffect σ i.val) (lightningRainEffectIdx σ i.val i) darkBeamFormula :=
  lightningRain_followed_by_darkBeam_later σ i h (lightningRainEffectIdx σ i.val i) (by simp)

/-- Section 3.2 (`subsec:repr-ltl`, `main.tex:351-352`): under quasi-infinite trace extension
where every newly appended state carries the default active rune `L`, *Dark beam* remains
satisfied at `i` and every subsequent position `k ≥ i` after casting *Lightning rain*. -/
theorem lightningRain_followed_by_darkBeam_quasiInfinite (σ : FiniteTrace Rune) (i : Fin σ.length)
    (h : Satisfies σ i lightningRainFormula) (ext : List (Set Rune))
    (hext : ∀ s ∈ ext, Rune.light ∈ s)
    (k : Fin ((lightningRainEffect σ i.val).extend ext).length) (hik : i.val ≤ k.val) :
    Satisfies ((lightningRainEffect σ i.val).extend ext) k darkBeamFormula := by
  rw [lightningRainFormula, satisfies_conj, satisfies_conj] at h
  have hS : Rune.strength ∈ σ.state i := (satisfies_atom Rune.strength).mp h.2
  rw [darkBeamFormula, satisfies_conj]
  constructor
  · rw [satisfies_globally]
    intro j hkj
    rw [satisfies_disj, satisfies_atom]
    refine Or.inl ?_
    by_cases hj : j.val < (lightningRainEffect σ i.val).length
    · let j' : Fin (lightningRainEffect σ i.val).length := ⟨j.val, hj⟩
      have hjeq : j = (lightningRainEffect σ i.val).embedLeft ext j' :=
        Fin.ext (FiniteTrace.embedLeft_val _ ext j').symm
      rw [hjeq, FiniteTrace.state_extend_embedLeft]
      have hij : i.val ≤ j'.val := le_trans hik hkj
      exact FiniteTrace.mem_state_activateFrom_of_le σ i.val .light j' hij
    · have hge : (lightningRainEffect σ i.val).length ≤ j.val := Nat.le_of_not_lt hj
      rw [FiniteTrace.state_extend_of_le _ ext j hge]
      exact hext _ (List.getElem_mem _)
  · rw [satisfies_once]
    let iExt : Fin ((lightningRainEffect σ i.val).extend ext).length :=
      (lightningRainEffect σ i.val).embedLeft ext (lightningRainEffectIdx σ i.val i)
    refine ⟨iExt, ?_, ?_⟩
    · change iExt.val ≤ k.val
      simp only [iExt, FiniteTrace.embedLeft_val, lightningRainEffectIdx_val]
      exact hik
    · rw [satisfies_atom]
      simp only [iExt, FiniteTrace.state_extend_embedLeft]
      exact FiniteTrace.subset_state_activateFrom σ i.val .light i hS

/-- Specialization of `lightningRain_followed_by_darkBeam_quasiInfinite` to extending the trace by
`m` copies of a default valuation `d` containing `L` (`main.tex:351-352`). -/
theorem lightningRain_followed_by_darkBeam_extendWithDefault (σ : FiniteTrace Rune)
    (i : Fin σ.length) (h : Satisfies σ i lightningRainFormula)
    (d : Set Rune) (hd : Rune.light ∈ d) (m : ℕ)
    (k : Fin ((lightningRainEffect σ i.val).extendWithDefault d m).length)
    (hik : i.val ≤ k.val) :
    Satisfies ((lightningRainEffect σ i.val).extendWithDefault d m) k darkBeamFormula := by
  refine lightningRain_followed_by_darkBeam_quasiInfinite σ i h (List.replicate m d) ?_ k hik
  intro s hs
  rw [(List.mem_replicate.mp hs).2]
  exact hd

/-- On the Figure 1 trace `σ_R` at step `5`, *Dark beam* is NOT playable before casting
*Lightning rain* because `σ_R[6] = ∅` violates `□(L ∨ N)`. -/
theorem sigmaR_not_satisfies_darkBeam_at_5 :
    ¬ Satisfies sigmaR (sigmaRIdx 5) darkBeamFormula := by
  rw [darkBeamFormula, satisfies_conj, satisfies_globally]
  rintro ⟨hglob, _⟩
  have h6 := hglob (sigmaRIdx 6) (by simp [Fin.le_def])
  rw [satisfies_disj, satisfies_atom, satisfies_atom, state_sigmaR_6] at h6
  exact h6.elim id id

/-- On the Figure 1 trace `σ_R` at step `5`, casting *Lightning rain* makes *Dark beam*
immediately playable. -/
theorem sigmaR_after_lightningRain_satisfies_darkBeam_at_5 :
    Satisfies (lightningRainEffect sigmaR 5)
      (lightningRainEffectIdx sigmaR 5 (sigmaRIdx 5)) darkBeamFormula :=
  lightningRain_followed_by_darkBeam sigmaR (sigmaRIdx 5) sigmaR_satisfies_lightningRain_at_5

end CardSynergyAndQuasiInfinite

section FragmentsEvaluatorAndBTL

/-- *Lightning rain* belongs to the past fragment (`main.tex:251, 407`). -/
theorem lightningRainFormula_isPast : lightningRainFormula.IsPast :=
  Formula.IsPast.conj
    (Formula.IsPast.conj
      (Formula.IsPast.previous (Formula.IsPast.previous (Formula.IsPast.atom Rune.nature)))
      (Formula.IsPast.once
        (Formula.IsPast.conj
          (Formula.IsPast.atom Rune.light)
          (Formula.IsPast.atom Rune.transform))))
    (Formula.IsPast.atom Rune.strength)

/-- *Lightning rain* belongs to the `until`/`since`-free game fragment (`main.tex:350`). -/
theorem lightningRainFormula_isGameFragment : lightningRainFormula.IsGameFragment :=
  Formula.IsGameFragment.conj
    (Formula.IsGameFragment.conj
      (Formula.IsGameFragment.previous
        (Formula.IsGameFragment.previous (Formula.IsGameFragment.atom Rune.nature)))
      (Formula.IsGameFragment.once
        (Formula.IsGameFragment.conj
          (Formula.IsGameFragment.atom Rune.light)
          (Formula.IsGameFragment.atom Rune.transform))))
    (Formula.IsGameFragment.atom Rune.strength)

/-- *Lightning rain* is strictly outside the propositional fragment. -/
theorem not_lightningRainFormula_isPropositional : ¬ lightningRainFormula.IsPropositional := by
  intro h
  cases h with
  | conj h1 _ =>
    cases h1 with
    | conj hprev _ => cases hprev

/-- *Dark beam* belongs to the BTL fragment `{□, ◇, □⁻¹, ◇⁻¹}`. -/
theorem darkBeamFormula_isBTL : darkBeamFormula.IsBTL :=
  Formula.IsBTL.conj
    (Formula.IsBTL.globally
      (Formula.IsBTL.disj (Formula.IsBTL.atom Rune.light) (Formula.IsBTL.atom Rune.nature)))
    (Formula.IsBTL.once (Formula.IsBTL.atom Rune.strength))

/-- *Dark beam* belongs to the `until`/`since`-free game fragment (`main.tex:350`). -/
theorem darkBeamFormula_isGameFragment : darkBeamFormula.IsGameFragment :=
  darkBeamFormula_isBTL.isGameFragment

/-- *Dark beam* is strictly outside the past fragment (due to `□(L ∨ N)`). -/
theorem not_darkBeamFormula_isPast : ¬ darkBeamFormula.IsPast := by
  intro h
  cases h with
  | conj hglob _ => cases hglob

/-- *Lightning rain* is non-trivially satisfiable and falsifiable (`main.tex:410`). -/
theorem lightningRainFormula_nontrivial :
    (∃ (σ : FiniteTrace Rune) (i : Fin σ.length), Satisfies σ i lightningRainFormula) ∧
      (∃ (σ : FiniteTrace Rune) (i : Fin σ.length), ¬ Satisfies σ i lightningRainFormula) :=
  ⟨⟨sigmaL, sigmaLIdx 3, sigmaL_satisfies_lightningRain_at_3⟩,
    ⟨sigmaL, sigmaLIdx 2, sigmaL_not_satisfies_lightningRain_at_2⟩⟩

/-- *Dark beam* is non-trivially satisfiable and falsifiable (`main.tex:410`). -/
theorem darkBeamFormula_nontrivial :
    (∃ (σ : FiniteTrace Rune) (i : Fin σ.length), Satisfies σ i darkBeamFormula) ∧
      (∃ (σ : FiniteTrace Rune) (i : Fin σ.length), ¬ Satisfies σ i darkBeamFormula) :=
  ⟨⟨lightningRainEffect sigmaR 5, lightningRainEffectIdx sigmaR 5 (sigmaRIdx 5),
      sigmaR_after_lightningRain_satisfies_darkBeam_at_5⟩,
    ⟨sigmaR, sigmaRIdx 5, sigmaR_not_satisfies_darkBeam_at_5⟩⟩

/-- Extending `σ_R` with any additional future valuations leaves `σ_R, 5 ⊨ φ_L` invariant
(instance of past-fragment extension invariance, Section 3.2). -/
theorem sigmaR_lightningRain_extend_invariant (ext : List (Set Rune)) :
    Satisfies (sigmaR.extend ext) (sigmaR.embedLeft ext (sigmaRIdx 5)) lightningRainFormula :=
  (satisfies_extend_iff_of_isPast lightningRainFormula_isPast sigmaR ext (sigmaRIdx 5)).mpr
    sigmaR_satisfies_lightningRain_at_5

/-- Upstream `Cslib.Logic.Modal.BTL` characterization of *Dark beam* on any finite rune trace. -/
theorem darkBeam_btl_iff (σ : FiniteTrace Rune) (i : Fin σ.length) :
    Satisfies σ i darkBeamFormula ↔
      ⇓BTL[σ.toBTLModel, i ⊨ darkBeamFormula.toBTL darkBeamFormula_isBTL] :=
  satisfies_iff_btl σ i darkBeamFormula darkBeamFormula_isBTL

/-- Boolean-valued encoding of `σ_L` for the computable syntax-tree evaluator `evalBool`. -/
def sigmaLBool : BoolTrace Rune :=
  ⟨[fun r ↦ r == .light || r == .transform,
    fun r ↦ r == .nature,
    fun r ↦ r == .strength,
    fun r ↦ r == .strength], List.cons_ne_nil _ _⟩

/-- `sigmaLBool` represents `σ_L`. -/
theorem sigmaLBool_toFiniteTrace : sigmaLBool.toFiniteTrace = sigmaL := by
  apply FiniteTrace.ext
  rw [BoolTrace.toFiniteTrace_states]
  simp only [sigmaLBool, sigmaL, List.map_cons, List.map_nil]
  refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_
    (congrArg₂ List.cons ?_ rfl))) <;>
  · ext r
    cases r <;> simp

/-- Boolean-valued encoding of `σ_R` for the computable syntax-tree evaluator `evalBool`. -/
def sigmaRBool : BoolTrace Rune :=
  ⟨[fun r ↦ r == .nature || r == .strength,
    fun r ↦ r == .light,
    fun r ↦ r == .light,
    fun r ↦ r == .nature,
    fun r ↦ r == .light || r == .transform,
    fun r ↦ r == .light || r == .strength,
    fun _ ↦ false,
    fun _ ↦ false], List.cons_ne_nil _ _⟩

/-- `sigmaRBool` represents `σ_R`. -/
theorem sigmaRBool_toFiniteTrace : sigmaRBool.toFiniteTrace = sigmaR := by
  apply FiniteTrace.ext
  rw [BoolTrace.toFiniteTrace_states]
  simp only [sigmaRBool, sigmaR, List.map_cons, List.map_nil]
  refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_
    (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_
      (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl))))))) <;>
  · ext r
    cases r <;> simp

/-- Computable AST evaluation confirms `evalBool σ_L 3 φ_L = true`. -/
theorem evalBool_sigmaL_lightningRain_3 :
    evalBool sigmaLBool ⟨3, by decide⟩ lightningRainFormula = true := by
  decide

/-- Computable AST evaluation confirms `evalBool σ_L 2 φ_L = false`. -/
theorem evalBool_sigmaL_lightningRain_2 :
    evalBool sigmaLBool ⟨2, by decide⟩ lightningRainFormula = false := by
  decide

/-- Computable AST evaluation confirms `evalBool σ_R 5 φ_L = true`. -/
theorem evalBool_sigmaR_lightningRain_5 :
    evalBool sigmaRBool ⟨5, by decide⟩ lightningRainFormula = true := by
  decide

/-- Unconditional non-degenerate joint-hypothesis non-vacuity witness on the 4-rune trace `σ_R`
(length 8) witnessing simultaneously:
1. `σ_R, 5 ⊨ φ_L` while `σ_R, 5 ⊭ φ_DB`;
2. after casting *Lightning rain* and extending by `2` default `{L}` turns, `φ_DB` holds at turn
   `9` (in the extended suffix) and matches upstream `Cslib.Logic.Modal.BTL`;
3. `evalBool` evaluates `φ_L` on `σ_R` at step `5` to `true`. -/
theorem nonvacuity_tempusFugit :
    let σ' := (lightningRainEffect sigmaR (sigmaRIdx 5).val).extendWithDefault {.light} 2
    have h9 : 9 < σ'.length := by simp [σ']
    Satisfies sigmaR (sigmaRIdx 5) lightningRainFormula ∧
      ¬ Satisfies sigmaR (sigmaRIdx 5) darkBeamFormula ∧
      Satisfies σ' ⟨9, h9⟩ darkBeamFormula ∧
      ⇓BTL[σ'.toBTLModel, ⟨9, h9⟩ ⊨ darkBeamFormula.toBTL darkBeamFormula_isBTL] ∧
      evalBool sigmaRBool ⟨5, by decide⟩ lightningRainFormula = true := by
  dsimp only
  have h9 : 9 < ((lightningRainEffect sigmaR (sigmaRIdx 5).val).extendWithDefault
      {.light} 2).length := by simp
  have hdb : Satisfies
      ((lightningRainEffect sigmaR (sigmaRIdx 5).val).extendWithDefault {.light} 2)
      ⟨9, h9⟩ darkBeamFormula :=
    lightningRain_followed_by_darkBeam_extendWithDefault sigmaR (sigmaRIdx 5)
      sigmaR_satisfies_lightningRain_at_5 {.light} (Set.mem_singleton Rune.light) 2 ⟨9, h9⟩
      (by simp)
  exact ⟨sigmaR_satisfies_lightningRain_at_5,
    sigmaR_not_satisfies_darkBeam_at_5,
    hdb,
    (darkBeam_btl_iff _ ⟨9, h9⟩).mp hdb,
    evalBool_sigmaR_lightningRain_5⟩

end FragmentsEvaluatorAndBTL

end Papers.arxiv_2607_05062
