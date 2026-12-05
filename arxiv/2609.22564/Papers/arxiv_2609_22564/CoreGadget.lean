module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebekah Herrman, "Generating Dicke State
   Graphs", arXiv:2609.22564 (v1), https://arxiv.org/abs/2609.22564. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22564.DoubledCore

/-!
# $\texttt{G}(a, b, \sigma)$ Gadget Construction and Canonical Form of a Coincidence

This module formalizes the $\texttt{G}(a, b, \sigma)$ experiment graph family and its canonical
coincidence decomposition:
1. Spectator coupling mode `GadgetMode` (`sink` vs `source`), target excitation weight
   `targetWeight a b σ`, crystal index type `GadgetEdge A B`, experiment graph
   `dickeGadgetGraph A B σ`, canonical vertex enumeration `gadgetVertexEquiv`, vertex and crystal
   counts, single-excitation property, excitation-balancedness in `source` mode, and coincidence
   mode-independence equivalence `gadgetCoincidenceModeEquiv`.
2. Canonical coincidence decomposition `gadgetCoincidenceEquiv` and `gadgetCanonicalEquiv`,
   showing every coincidence of `dickeGadgetGraph A B σ` arises uniquely as an injection
   `φ : B ↪ A` together with a coincidence of `doubledCoreGraph` on the remaining signal paths
   `{i : A // i ∉ Set.range φ}`, plus registered-set characterizations and `RegistersSignalSubset`.

## Main declarations

- `Papers.arxiv_2609_22564.GadgetMode`, `Papers.arxiv_2609_22564.targetWeight`,
  `Papers.arxiv_2609_22564.GadgetEdge`, `Papers.arxiv_2609_22564.dickeGadgetGraph`,
  `Papers.arxiv_2609_22564.gadgetVertexEquiv`, `Papers.arxiv_2609_22564.card_gadgetVertex`,
  `Papers.arxiv_2609_22564.card_gadgetEdge`,
  `Papers.arxiv_2609_22564.dickeGadgetGraph_isSingleExcitation`,
  `Papers.arxiv_2609_22564.dickeGadgetGraph_isExcitationBalanced_source`,
  `Papers.arxiv_2609_22564.dickeGadgetGraph_sink_eq_source_of_isEmpty`,
  `Papers.arxiv_2609_22564.gadgetCoincidenceModeEquiv`: $\texttt{G}(a, b, \sigma)$ setup,
  vertex/edge counts, excitation yields, and mode invariance.
- `Papers.arxiv_2609_22564.gadgetCoincidenceEquiv`,
  `Papers.arxiv_2609_22564.gadgetCanonicalEquiv`,
  `Papers.arxiv_2609_22564.dickeGadgetGraph_spectator_notMem_registeredSet`,
  `Papers.arxiv_2609_22564.mem_registeredSet_gadgetCanonicalEquiv_symm_inl`,
  `Papers.arxiv_2609_22564.registeredSet_gadgetCanonicalEquiv_symm`,
  `Papers.arxiv_2609_22564.RegistersSignalSubset`: canonical coincidence decomposition and
  registered excitation sets.

## Source correspondence

- `main.tex` (`arXiv:2609.22564v1`, Section 3,
  ):
  - : `GadgetMode`, `targetWeight`, `GadgetEdge`, `dickeGadgetGraph`,
    `gadgetVertexEquiv`, `card_gadgetVertex`, `card_gadgetEdge`,
    `dickeGadgetGraph_isSingleExcitation`, `dickeGadgetGraph_isExcitationBalanced_source`,
    `dickeGadgetGraph_sink_eq_source_of_isEmpty`
  - : `gadgetCoincidenceEquiv`, `gadgetCanonicalEquiv`,
    `dickeGadgetGraph_spectator_notMem_registeredSet`,
    `mem_registeredSet_gadgetCanonicalEquiv_symm_inl`,
    `registeredSet_gadgetCanonicalEquiv_symm`, `RegistersSignalSubset`

## Formalization Notes

None.
-/

public section

open scoped Graph

namespace Papers.arxiv_2609_22564

/-! ### $\texttt{G}(a, b, \sigma)$ Gadget Construction -/

/-- Spectator coupling mode of the $\texttt{G}(a, b, \sigma)$ gadget: `sink` crystals emit
$|0_i, 0_v\rangle$ (ground on both signal and spectator arms), whereas `source` crystals emit
$|1_i, 0_v\rangle$ (excited on the signal arm and ground on the spectator arm). -/
inductive GadgetMode : Type
  | /-- Sink mode: each spectator-signal crystal emits $|0_i, 0_v\rangle$. -/
    sink
  | /-- Source mode: each spectator-signal crystal emits $|1_i, 0_v\rangle$. -/
    source
  deriving DecidableEq

/-- Equivalence between `GadgetMode` and `Bool`. -/
@[expose]
def GadgetMode.equivBool : GadgetMode ≃ Bool where
  toFun
    | .sink => false
    | .source => true
  invFun b := if b then .source else .sink
  left_inv σ := by cases σ <;> rfl
  right_inv b := by cases b <;> rfl

instance : Fintype GadgetMode :=
  Fintype.ofEquiv Bool GadgetMode.equivBool.symm

/-- Target excitation weight $k$ of the $\texttt{G}(a, b, \sigma)$ gadget: $(a - b) / 2$ for
`GadgetMode.sink` and $(a + b) / 2$ for `GadgetMode.source`. -/
@[expose]
def targetWeight (a b : ℕ) : GadgetMode → ℕ
  | .sink => (a - b) / 2
  | .source => (a + b) / 2

/-- Definitional expansion of `targetWeight`. -/
theorem targetWeight_def (a b : ℕ) (σ : GadgetMode) :
    targetWeight a b σ = match σ with
      | .sink => (a - b) / 2
      | .source => (a + b) / 2 := by
  cases σ <;> rfl

/-- Target excitation weight in `sink` mode equals `(a - b) / 2`. -/
@[simp, grind =]
theorem targetWeight_sink (a b : ℕ) : targetWeight a b .sink = (a - b) / 2 := rfl

/-- Target excitation weight in `source` mode equals `(a + b) / 2`. -/
@[simp, grind =]
theorem targetWeight_source (a b : ℕ) : targetWeight a b .source = (a + b) / 2 := rfl

/-- Whenever `b ≤ a`, the target excitation weight `targetWeight a b σ` is at most `a`. -/
theorem targetWeight_le {a b : ℕ} (hb : b ≤ a) (σ : GadgetMode) :
    targetWeight a b σ ≤ a := by
  cases σ <;> simp <;> omega

/-- Crystal index type `CoreEdge A ⊕ (A × B)` of the $\texttt{G}(a, b, \sigma)$ gadget: either an
oriented core crystal `Sum.inl e` between two distinct signal paths in `A`, or a spectator crystal
`Sum.inr (i, v)` joining signal path `i : A` to spectator path `v : B`. -/
abbrev GadgetEdge (A B : Type*) : Type _ := CoreEdge A ⊕ (A × B)

/-- The $\texttt{G}(a, b, \sigma)$ experiment graph on `A ⊕ B` (signal paths `A` and spectator
paths `B`): carries the doubled complete core crystals on `A`, no edges within `B`, and one
crystal `Sum.inr (i, v)` joining `Sum.inl i` and `Sum.inr v` for each `(i, v) : A × B`, emitting
$|0_i, 0_v\rangle$ when `σ = .sink` and $|1_i, 0_v\rangle$ when `σ = .source`. -/
@[expose]
noncomputable def dickeGadgetGraph (A B : Type*) (σ : GadgetMode) :
    ExperimentGraph (A ⊕ B) (GadgetEdge A B) where
  graph := graphOfEndpoints fun e : GadgetEdge A B ↦
    match e with
    | .inl eA => (.inl eA.1.1, .inl eA.1.2)
    | .inr (i, v) => (.inl i, .inr v)
  loopless := (graphOfEndpoints_loopless_iff _).mpr fun e ↦ by
    rcases e with eA | ⟨i, v⟩
    · exact Sum.inl_injective.ne eA.2
    · exact Sum.inl_ne_inr
  armColor e w := by
    classical
    exact match e, w with
    | .inl eA, .inl i => if i = eA.1.1 then .excited else .ground
    | .inl _, .inr _ => .ground
    | .inr (i, _), .inl j =>
      match σ with
      | .sink => .ground
      | .source => if j = i then .excited else .ground
    | .inr _, .inr _ => .ground
  armColor_of_not_inc e w hinc := by
    classical
    rw [graphOfEndpoints_inc_iff] at hinc
    push Not at hinc
    rcases e with eA | ⟨i, v⟩ <;> rcases w with j | u
    · exact ite_eq_right fun h ↦ hinc.1 (congrArg Sum.inl h)
    · rfl
    · cases σ <;> [rfl; exact ite_eq_right fun h ↦ hinc.1 (congrArg Sum.inl h)]
    · rfl

/-- The vertex set of `dickeGadgetGraph A B σ` is `Set.univ`. -/
@[simp]
theorem dickeGadgetGraph_vertexSet (A B : Type*) (σ : GadgetMode) :
    V((dickeGadgetGraph A B σ).graph) = Set.univ := rfl

/-- The edge set of `dickeGadgetGraph A B σ` is `Set.univ`. -/
@[simp]
theorem dickeGadgetGraph_edgeSet (A B : Type*) (σ : GadgetMode) :
    E((dickeGadgetGraph A B σ).graph) = Set.univ := rfl

/-- Binary incidence in `dickeGadgetGraph A B σ`. -/
@[simp]
theorem dickeGadgetGraph_isLink_iff (A B : Type*) (σ : GadgetMode)
    (e : GadgetEdge A B) (x y : A ⊕ B) :
    (dickeGadgetGraph A B σ).graph.IsLink e x y ↔
      s(x, y) = match e with
        | .inl eA => s(.inl eA.1.1, .inl eA.1.2)
        | .inr (i, v) => s(.inl i, .inr v) := by
  rcases e with eA | ⟨i, v⟩ <;> rfl

/-- Unary incidence characterization in `dickeGadgetGraph A B σ`. -/
theorem dickeGadgetGraph_inc_iff (A B : Type*) (σ : GadgetMode)
    (e : GadgetEdge A B) (w : A ⊕ B) :
    (dickeGadgetGraph A B σ).graph.Inc e w ↔
      match e with
      | .inl eA => w = .inl eA.1.1 ∨ w = .inl eA.1.2
      | .inr (i, v) => w = .inl i ∨ w = .inr v := by
  rcases e with eA | ⟨i, v⟩ <;> exact graphOfEndpoints_inc_iff _ _ w

/-- Incidence of a core crystal `.inl e` at a signal path `.inl i` in `dickeGadgetGraph A B σ`.
-/
@[simp]
theorem dickeGadgetGraph_inc_inl_inl (A B : Type*) (σ : GadgetMode)
    (e : CoreEdge A) (i : A) :
    (dickeGadgetGraph A B σ).graph.Inc (.inl e) (.inl i) ↔ i = e.1.1 ∨ i = e.1.2 := by
  simp [dickeGadgetGraph_inc_iff]

/-- No core crystal `.inl e` is incident to a spectator path `.inr v` in `dickeGadgetGraph A B σ`.
-/
@[simp]
theorem dickeGadgetGraph_inc_inl_inr (A B : Type*) (σ : GadgetMode)
    (e : CoreEdge A) (v : B) :
    ¬(dickeGadgetGraph A B σ).graph.Inc (.inl e) (.inr v) := by
  simp [dickeGadgetGraph_inc_iff]

/-- Incidence of a spectator crystal `.inr p` at a signal path `.inl i` in
`dickeGadgetGraph A B σ`. -/
@[simp]
theorem dickeGadgetGraph_inc_inr_inl (A B : Type*) (σ : GadgetMode)
    (p : A × B) (i : A) :
    (dickeGadgetGraph A B σ).graph.Inc (.inr p) (.inl i) ↔ i = p.1 := by
  simp [dickeGadgetGraph_inc_iff]

/-- Incidence of a spectator crystal `.inr p` at a spectator path `.inr v` in
`dickeGadgetGraph A B σ`. -/
@[simp]
theorem dickeGadgetGraph_inc_inr_inr (A B : Type*) (σ : GadgetMode)
    (p : A × B) (v : B) :
    (dickeGadgetGraph A B σ).graph.Inc (.inr p) (.inr v) ↔ v = p.2 := by
  simp [dickeGadgetGraph_inc_iff]

/-- Half-edge photon mode emitted into signal path `.inl i` by crystal `e` in
`dickeGadgetGraph A B σ`. -/
@[simp, grind =]
theorem dickeGadgetGraph_armColor_inl (A B : Type*) [DecidableEq A] (σ : GadgetMode)
    (e : GadgetEdge A B) (i : A) :
    (dickeGadgetGraph A B σ).armColor e (.inl i) =
      match e with
      | .inl eA => if i = eA.1.1 then .excited else .ground
      | .inr (j, _) =>
        match σ with
        | .sink => .ground
        | .source => if i = j then .excited else .ground := by
  classical
  rcases e with eA | ⟨j, v⟩
  · dsimp only [dickeGadgetGraph]
    by_cases h : i = eA.1.1
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
  · cases σ
    · rfl
    · dsimp only [dickeGadgetGraph]
      by_cases h : i = j
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h]

/-- Every crystal in `dickeGadgetGraph A B σ` emits the ground mode `.ground` into every spectator
path `.inr v`. -/
@[simp, grind =]
theorem dickeGadgetGraph_armColor_inr (A B : Type*) (σ : GadgetMode)
    (e : GadgetEdge A B) (v : B) :
    (dickeGadgetGraph A B σ).armColor e (.inr v) = .ground := by
  rcases e with eA | ⟨i, u⟩ <;> rfl

/-- Canonical vertex enumeration `V((dickeGadgetGraph (Fin a) (Fin b) σ).graph) ≃ Fin (a + b)`
placing the `a` signal paths first (`Fin.castAdd b`) and the `b` spectator paths second
(`j.addNat a`). -/
@[expose]
def gadgetVertexEquiv (a b : ℕ) {σ : GadgetMode} :
    V((dickeGadgetGraph (Fin a) (Fin b) σ).graph) ≃ Fin (a + b) where
  toFun v := finSumFinEquiv v.1
  invFun x := ⟨finSumFinEquiv.symm x, Set.mem_univ _⟩
  left_inv v := Subtype.ext (finSumFinEquiv.symm_apply_apply v.1)
  right_inv x := finSumFinEquiv.apply_symm_apply x

/-- Inverse evaluation of `gadgetVertexEquiv a b` on the signal block `Fin.castAdd b i`. -/
theorem gadgetVertexEquiv_symm_castAdd (a b : ℕ) {σ : GadgetMode} (i : Fin a) :
    (gadgetVertexEquiv a b (σ := σ)).symm (Fin.castAdd b i) = ⟨Sum.inl i, Set.mem_univ _⟩ :=
  Subtype.ext (finSumFinEquiv_symm_apply_castAdd i)

/-- Inverse evaluation of `gadgetVertexEquiv a b` on the spectator block `Fin.natAdd a j`. -/
theorem gadgetVertexEquiv_symm_natAdd (a b : ℕ) {σ : GadgetMode} (j : Fin b) :
    (gadgetVertexEquiv a b (σ := σ)).symm (Fin.natAdd a j) = ⟨Sum.inr j, Set.mem_univ _⟩ :=
  Subtype.ext (finSumFinEquiv_symm_apply_natAdd j)

/-- Forward evaluation of `gadgetVertexEquiv a b` on a signal path `Sum.inl i`. -/
theorem gadgetVertexEquiv_inl (a b : ℕ) {σ : GadgetMode} (i : Fin a) :
    gadgetVertexEquiv a b (σ := σ) ⟨Sum.inl i, Set.mem_univ _⟩ = Fin.castAdd b i := rfl

/-- Forward evaluation of `gadgetVertexEquiv a b` on a spectator path `Sum.inr j`. -/
theorem gadgetVertexEquiv_inr (a b : ℕ) {σ : GadgetMode} (j : Fin b) :
    gadgetVertexEquiv a b (σ := σ) ⟨Sum.inr j, Set.mem_univ _⟩ = Fin.natAdd a j := rfl

/-- The number of optical paths in `dickeGadgetGraph A B σ` equals `|A| + |B|`. -/
theorem card_gadgetVertex (A B : Type*) [Fintype A] [Fintype B] (σ : GadgetMode) :
    V((dickeGadgetGraph A B σ).graph).ncard = Fintype.card A + Fintype.card B := by
  rw [dickeGadgetGraph_vertexSet, Set.ncard_univ, Nat.card_sum,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

/-- The number of crystals in `dickeGadgetGraph A B σ` equals `|A| * (|A| - 1) + |A| * |B|`. -/
theorem card_gadgetEdge (A B : Type*) [Fintype A] [Fintype B] [DecidableEq A] :
    Fintype.card (GadgetEdge A B) =
      Fintype.card A * (Fintype.card A - 1) + Fintype.card A * Fintype.card B := by
  rw [Fintype.card_sum, card_coreEdge, Fintype.card_prod]

/-- The excited arm set of crystal `e` in `dickeGadgetGraph A B σ`. -/
@[simp]
theorem dickeGadgetGraph_excitedArms (A B : Type*) (σ : GadgetMode) (e : GadgetEdge A B) :
    (dickeGadgetGraph A B σ).excitedArms e =
      match e with
      | .inl eA => {.inl eA.1.1}
      | .inr (i, _) =>
        match σ with
        | .sink => ∅
        | .source => {.inl i} := by
  classical
  ext (j | v)
  · simp only [ExperimentGraph.mem_excitedArms_iff, dickeGadgetGraph_armColor_inl]
    rcases e with eA | ⟨i, u⟩
    · simp only [dickeGadgetGraph_inc_inl_inl, Set.mem_singleton_iff, Sum.inl.injEq]
      refine ⟨fun ⟨_, h⟩ ↦ by
        by_contra hj
        rw [ite_eq_right hj] at h
        exact absurd h (by decide),
        fun h ↦ by subst h; simp⟩
    · cases σ
      · simp
      · simp only [dickeGadgetGraph_inc_inr_inl, Set.mem_singleton_iff, Sum.inl.injEq]
        exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ by subst h; simp⟩
  · simp only [ExperimentGraph.mem_excitedArms_iff, dickeGadgetGraph_armColor_inr]
    rcases e with eA | ⟨i, u⟩ <;> [simp; cases σ <;> simp]

/-- Excitation yield of crystal `e` in `dickeGadgetGraph A B σ`: `1` for core crystals, `0` for
spectator crystals in `sink` mode, and `1` for spectator crystals in `source` mode. -/
@[simp]
theorem dickeGadgetGraph_excitationYield (A B : Type*) (σ : GadgetMode)
    (e : GadgetEdge A B) :
    (dickeGadgetGraph A B σ).excitationYield e =
      match e with
      | .inl _ => 1
      | .inr _ =>
        match σ with
        | .sink => 0
        | .source => 1 := by
  rw [ExperimentGraph.excitationYield_def, dickeGadgetGraph_excitedArms]
  rcases e with eA | ⟨i, v⟩
  · exact Set.ncard_singleton _
  · cases σ <;> [exact Set.ncard_empty _; exact Set.ncard_singleton _]

/-- For every mode `σ`, `dickeGadgetGraph A B σ` is a single-excitation experiment graph. -/
theorem dickeGadgetGraph_isSingleExcitation (A B : Type*) (σ : GadgetMode) :
    (dickeGadgetGraph A B σ).IsSingleExcitation := by
  rw [ExperimentGraph.isSingleExcitation_def]
  intro e _
  rw [dickeGadgetGraph_excitationYield]
  rcases e with eA | ⟨i, v⟩ <;> [exact le_rfl; cases σ <;> [exact Nat.zero_le 1; exact le_rfl]]

/-- In `source` mode, `dickeGadgetGraph A B .source` is excitation-balanced. -/
theorem dickeGadgetGraph_isExcitationBalanced_source (A B : Type*) :
    (dickeGadgetGraph A B .source).IsExcitationBalanced :=
  (ExperimentGraph.isExcitationBalanced_def _).mpr fun e _ ↦ by
    rw [dickeGadgetGraph_excitationYield]; rcases e with eA | ⟨i, v⟩ <;> rfl

/-- When `B` is empty (zero spectators), `sink` and `source` gadgets coincide identically. -/
theorem dickeGadgetGraph_sink_eq_source_of_isEmpty (A B : Type*) [IsEmpty B] :
    dickeGadgetGraph A B .sink = dickeGadgetGraph A B .source := by
  refine ExperimentGraph.ext rfl (funext fun e ↦ funext fun w ↦ ?_)
  rcases e with eA | ⟨i, v⟩
  · rcases w with j | v <;> [rfl; exact isEmptyElim v]
  · exact isEmptyElim v

/-- Canonical equivalence identifying coincidences of `dickeGadgetGraph A B σ₁` and
`dickeGadgetGraph A B σ₂` for any two spectator modes `σ₁, σ₂` (since both gadgets share the exact
same underlying multigraph). -/
def gadgetCoincidenceModeEquiv (A B : Type*) (σ₁ σ₂ : GadgetMode) :
    (dickeGadgetGraph A B σ₁).Coincidence ≃ (dickeGadgetGraph A B σ₂).Coincidence :=
  Equiv.refl _

/-! ### Canonical Form of a Coincidence -/

private def liftCoreEdge {A : Type*} {P : A → Prop} (e : CoreEdge {i : A // P i}) : CoreEdge A :=
  ⟨(e.1.1.1, e.1.2.1), fun h ↦ e.2 (Subtype.ext h)⟩

private lemma liftCoreEdge_injective {A : Type*} {P : A → Prop} :
    Function.Injective (liftCoreEdge : CoreEdge {i : A // P i} → CoreEdge A) := by
  intro e₁ e₂ h
  apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
  · exact (Prod.ext_iff.mp (Subtype.ext_iff.mp h)).1
  · exact (Prod.ext_iff.mp (Subtype.ext_iff.mp h)).2

private lemma gadget_inc_inr_exists {A B : Type*} {σ : GadgetMode}
    (e : GadgetEdge A B) (v : B) (h : (dickeGadgetGraph A B σ).graph.Inc e (.inr v)) :
    ∃ i : A, e = .inr (i, v) := by
  rcases e with eA | ⟨i, v'⟩
  · exact False.elim ((dickeGadgetGraph_inc_inl_inr A B σ eA v) h)
  · rw [dickeGadgetGraph_inc_inr_inr] at h; exact ⟨i, by rw [h]⟩

private noncomputable def gadgetSpectatorEmbedding {A B : Type*} {σ : GadgetMode}
    (M : (dickeGadgetGraph A B σ).Coincidence) : B ↪ A where
  toFun v := Classical.choose (gadget_inc_inr_exists
    ((dickeGadgetGraph A B σ).feedingCrystal M ⟨.inr v, Set.mem_univ _⟩).1 v
    ((dickeGadgetGraph A B σ).inc_feedingCrystal M ⟨.inr v, Set.mem_univ _⟩))
  inj' v₁ v₂ h := by
    let e₁ := (dickeGadgetGraph A B σ).feedingCrystal M ⟨.inr v₁, Set.mem_univ _⟩
    let e₂ := (dickeGadgetGraph A B σ).feedingCrystal M ⟨.inr v₂, Set.mem_univ _⟩
    let i₁ := Classical.choose (gadget_inc_inr_exists e₁.1 v₁
      ((dickeGadgetGraph A B σ).inc_feedingCrystal M ⟨.inr v₁, Set.mem_univ _⟩))
    let i₂ := Classical.choose (gadget_inc_inr_exists e₂.1 v₂
      ((dickeGadgetGraph A B σ).inc_feedingCrystal M ⟨.inr v₂, Set.mem_univ _⟩))
    have he₁ : e₁.1 = .inr (i₁, v₁) := Classical.choose_spec (gadget_inc_inr_exists e₁.1 v₁
      ((dickeGadgetGraph A B σ).inc_feedingCrystal M ⟨.inr v₁, Set.mem_univ _⟩))
    have he₂ : e₂.1 = .inr (i₂, v₂) := Classical.choose_spec (gadget_inc_inr_exists e₂.1 v₂
      ((dickeGadgetGraph A B σ).inc_feedingCrystal M ⟨.inr v₂, Set.mem_univ _⟩))
    have hi₁₂ : i₁ = i₂ := h
    have hinc₁ : (dickeGadgetGraph A B σ).graph.Inc e₁.1 (.inl i₁) := by
      rw [he₁, dickeGadgetGraph_inc_inr_inl]
    have hinc₂ : (dickeGadgetGraph A B σ).graph.Inc e₂.1 (.inl i₁) := by
      rw [he₂, dickeGadgetGraph_inc_inr_inl, hi₁₂]
    have heq := M.isMatching.eq_of_inc
      ((dickeGadgetGraph A B σ).feedingCrystal_mem M ⟨.inr v₁, Set.mem_univ _⟩)
      ((dickeGadgetGraph A B σ).feedingCrystal_mem M ⟨.inr v₂, Set.mem_univ _⟩) hinc₁ hinc₂
    have heq1 := congrArg Subtype.val heq
    rw [he₁, he₂] at heq1
    exact (Prod.ext_iff.mp (Sum.inr.inj heq1)).2

private lemma gadgetSpectatorEmbedding_mem {A B : Type*} {σ : GadgetMode}
    (M : (dickeGadgetGraph A B σ).Coincidence) (v : B) :
    (⟨.inr (gadgetSpectatorEmbedding M v, v), Set.mem_univ _⟩ :
      E((dickeGadgetGraph A B σ).graph)) ∈ M.1 := by
  let e := (dickeGadgetGraph A B σ).feedingCrystal M ⟨.inr v, Set.mem_univ _⟩
  have he : e.1 = .inr (gadgetSpectatorEmbedding M v, v) := Classical.choose_spec
    (gadget_inc_inr_exists e.1 v
      ((dickeGadgetGraph A B σ).inc_feedingCrystal M ⟨.inr v, Set.mem_univ _⟩))
  exact (Subtype.ext he.symm :
    (⟨.inr (gadgetSpectatorEmbedding M v, v), Set.mem_univ _⟩ :
      E((dickeGadgetGraph A B σ).graph)) = e) ▸
    (dickeGadgetGraph A B σ).feedingCrystal_mem M ⟨.inr v, Set.mem_univ _⟩

private lemma gadget_coreEdge_notMem_range {A B : Type*} {σ : GadgetMode}
    (M : (dickeGadgetGraph A B σ).Coincidence)
    {e : E((dickeGadgetGraph A B σ).graph)} (he : e ∈ M.1) {eA : CoreEdge A} (he1 : e.1 = .inl eA) :
    eA.1.1 ∉ Set.range (gadgetSpectatorEmbedding M) ∧
      eA.1.2 ∉ Set.range (gadgetSpectatorEmbedding M) := by
  have hnotmem : ∀ z : A, (z = eA.1.1 ∨ z = eA.1.2) →
      z ∉ Set.range (gadgetSpectatorEmbedding M) := by
    rintro z hz ⟨v, rfl⟩
    have hEq := M.isMatching.eq_of_inc he (gadgetSpectatorEmbedding_mem M v)
      (by rw [he1, dickeGadgetGraph_inc_inl_inl]; exact hz)
      (by rw [dickeGadgetGraph_inc_inr_inl])
    have hEq1 := congrArg Subtype.val hEq
    rw [he1] at hEq1
    exact Sum.inl_ne_inr hEq1
  exact ⟨hnotmem eA.1.1 (Or.inl rfl), hnotmem eA.1.2 (Or.inr rfl)⟩

private lemma core_sub_inc_iff {A : Type*} {P : A → Prop}
    (e : CoreEdge {i : A // P i}) (x : {i : A // P i}) :
    (doubledCoreGraph {i : A // P i}).graph.Inc e x ↔ x.1 = e.1.1.1 ∨ x.1 = e.1.2.1 := by
  rw [doubledCoreGraph_inc_iff, Subtype.ext_iff, Subtype.ext_iff]

private lemma gadgetCoreCoincidence_isPerfectMatching {A B : Type*} {σ : GadgetMode}
    (M : (dickeGadgetGraph A B σ).Coincidence) :
    (doubledCoreGraph {i : A // i ∉ Set.range (gadgetSpectatorEmbedding M)}).graph.IsPerfectMatching
      {e : E((doubledCoreGraph {i : A // i ∉ Set.range (gadgetSpectatorEmbedding M)}).graph) |
        (⟨.inl (liftCoreEdge e.1), Set.mem_univ _⟩ : E((dickeGadgetGraph A B σ).graph)) ∈ M.1} := by
  let φ := gadgetSpectatorEmbedding M
  rw [Graph.isPerfectMatching_def, Graph.isMatching_def]
  refine ⟨⟨fun e _ x hloop ↦ (doubledCoreGraph _).loopless.not_isLoopAt e.1 x hloop, ?_⟩, ?_⟩
  · intro e₁ he₁ e₂ he₂ hee' x ⟨hx₁, hx₂⟩
    rw [core_sub_inc_iff] at hx₁ hx₂
    have hEq := M.isMatching.eq_of_inc he₁ he₂
      ((dickeGadgetGraph_inc_inl_inl A B σ _ _).mpr hx₁)
      ((dickeGadgetGraph_inc_inl_inl A B σ _ _).mpr hx₂)
    exact hee' (Subtype.ext (liftCoreEdge_injective (Sum.inl.inj (congrArg Subtype.val hEq))))
  · intro i
    let e := (dickeGadgetGraph A B σ).feedingCrystal M ⟨.inl i.1.1, Set.mem_univ _⟩
    have heM := (dickeGadgetGraph A B σ).feedingCrystal_mem M ⟨.inl i.1.1, Set.mem_univ _⟩
    have heInc := (dickeGadgetGraph A B σ).inc_feedingCrystal M ⟨.inl i.1.1, Set.mem_univ _⟩
    rcases he1 : e.1 with eA | ⟨i', v⟩
    · obtain ⟨h1, h2⟩ := gadget_coreEdge_notMem_range M heM he1
      let eSub : CoreEdge {i : A // i ∉ Set.range φ} :=
        ⟨(⟨eA.1.1, h1⟩, ⟨eA.1.2, h2⟩), fun h ↦ eA.2 (congrArg Subtype.val h)⟩
      have hLift : liftCoreEdge eSub = eA := Subtype.ext (Prod.ext rfl rfl)
      refine ⟨⟨eSub, Set.mem_univ _⟩, ?_, ?_⟩
      · change (⟨.inl (liftCoreEdge eSub), Set.mem_univ _⟩ :
          E((dickeGadgetGraph A B σ).graph)) ∈ M.1
        rw [hLift, ← he1]; exact heM
      · rw [core_sub_inc_iff, ← dickeGadgetGraph_inc_inl_inl A B σ, ← he1]; exact heInc
    · rw [he1, dickeGadgetGraph_inc_inr_inl] at heInc
      exfalso; apply i.1.2; refine ⟨v, ?_⟩
      have hEq := M.isMatching.eq_of_inc heM (gadgetSpectatorEmbedding_mem M v)
        (by rw [he1, dickeGadgetGraph_inc_inr_inr]) (by rw [dickeGadgetGraph_inc_inr_inr])
      have hEq1 := congrArg Subtype.val hEq
      rw [he1] at hEq1
      exact (Prod.ext_iff.mp (Sum.inr.inj hEq1)).1.symm.trans heInc.symm

private lemma gadget_spectator_disjoint_core {A B : Type*} {σ : GadgetMode}
    (φ : B ↪ A) (v : B) (e : CoreEdge {i : A // i ∉ Set.range φ}) (x : A ⊕ B) :
    ¬((dickeGadgetGraph A B σ).graph.Inc (.inr (φ v, v)) x ∧
      (dickeGadgetGraph A B σ).graph.Inc (.inl (liftCoreEdge e)) x) := by
  rintro ⟨hx₁, hx₂⟩
  rcases x with i | u
  · rw [dickeGadgetGraph_inc_inr_inl] at hx₁
    rw [dickeGadgetGraph_inc_inl_inl] at hx₂
    rcases hx₂ with h | h
    · exact e.1.1.2 ⟨v, hx₁.symm.trans h⟩
    · exact e.1.2.2 ⟨v, hx₁.symm.trans h⟩
  · exact (dickeGadgetGraph_inc_inl_inr A B σ _ u) hx₂

private def gadgetCoincidenceOfPair {A B : Type*} {σ : GadgetMode}
    (φ : B ↪ A) (M_core : (doubledCoreGraph {i : A // i ∉ Set.range φ}).Coincidence) :
    (dickeGadgetGraph A B σ).Coincidence := by
  classical
  refine ⟨{e | (∃ v : B, e.1 = .inr (φ v, v)) ∨
    (∃ e_rem ∈ M_core.1, e.1 = .inl (liftCoreEdge e_rem.1))}, ?_⟩
  rw [Graph.isPerfectMatching_def, Graph.isMatching_def]
  refine ⟨⟨fun e _ x hloop ↦ (dickeGadgetGraph A B σ).loopless.not_isLoopAt e.1 x hloop, ?_⟩, ?_⟩
  · intro e₁ he₁ e₂ he₂ hee' x ⟨hx₁, hx₂⟩
    rcases he₁ with ⟨v₁, hv₁⟩ | ⟨e₁', he₁', hle₁⟩ <;>
      rcases he₂ with ⟨v₂, hv₂⟩ | ⟨e₂', he₂', hle₂⟩
    · rcases x with i | v
      · rw [hv₁, dickeGadgetGraph_inc_inr_inl] at hx₁
        rw [hv₂, dickeGadgetGraph_inc_inr_inl] at hx₂
        dsimp only at hx₁ hx₂
        exact hee' (Subtype.ext (by rw [hv₁, hv₂, φ.injective (hx₁.symm.trans hx₂)]))
      · rw [hv₁, dickeGadgetGraph_inc_inr_inr] at hx₁
        rw [hv₂, dickeGadgetGraph_inc_inr_inr] at hx₂
        dsimp only at hx₁ hx₂
        exact hee' (Subtype.ext (by rw [hv₁, hv₂, hx₁.symm.trans hx₂]))
    · exact False.elim (gadget_spectator_disjoint_core φ v₁ e₂'.1 x ⟨hv₁ ▸ hx₁, hle₂ ▸ hx₂⟩)
    · exact False.elim (gadget_spectator_disjoint_core φ v₂ e₁'.1 x ⟨hv₂ ▸ hx₂, hle₁ ▸ hx₁⟩)
    · rcases x with i | v
      · rw [hle₁, dickeGadgetGraph_inc_inl_inl] at hx₁
        rw [hle₂, dickeGadgetGraph_inc_inl_inl] at hx₂
        have hi : i ∉ Set.range φ := by
          rcases hx₁ with rfl | rfl <;> [exact e₁'.1.1.1.2; exact e₁'.1.1.2.2]
        have hEq := M_core.isMatching.eq_of_inc he₁' he₂'
          ((core_sub_inc_iff e₁'.1 ⟨i, hi⟩).mpr hx₁) ((core_sub_inc_iff e₂'.1 ⟨i, hi⟩).mpr hx₂)
        exact hee' (Subtype.ext (by rw [hle₁, hle₂, hEq]))
      · exact False.elim ((dickeGadgetGraph_inc_inl_inr A B σ _ v) (hle₁ ▸ hx₁))
  · intro w
    rcases hw : w.1 with i | v
    · by_cases hi : i ∈ Set.range φ
      · obtain ⟨v, rfl⟩ := hi
        exact ⟨⟨.inr (φ v, v), Set.mem_univ _⟩, Or.inl ⟨v, rfl⟩,
          (dickeGadgetGraph_inc_inr_inl A B σ _ _).mpr rfl⟩
      · obtain ⟨e_rem, he_rem, hinc⟩ := M_core.exists_inc ⟨⟨i, hi⟩, Set.mem_univ _⟩
        exact ⟨⟨.inl (liftCoreEdge e_rem.1), Set.mem_univ _⟩, Or.inr ⟨e_rem, he_rem, rfl⟩,
          (dickeGadgetGraph_inc_inl_inl A B σ _ _).mpr ((core_sub_inc_iff e_rem.1 ⟨i, hi⟩).mp hinc)⟩
    · exact ⟨⟨.inr (φ v, v), Set.mem_univ _⟩, Or.inl ⟨v, rfl⟩,
        (dickeGadgetGraph_inc_inr_inr A B σ _ _).mpr rfl⟩

private def transportCoreEdge {A B : Type*} {φ₁ φ₂ : B ↪ A} (hφ : φ₁ = φ₂)
    (e : CoreEdge {i : A // i ∉ Set.range φ₁}) :
    CoreEdge {i : A // i ∉ Set.range φ₂} :=
  ⟨(⟨e.1.1.1, hφ ▸ e.1.1.2⟩, ⟨e.1.2.1, hφ ▸ e.1.2.2⟩),
    fun h ↦ e.2 (Subtype.ext (congrArg (fun x : {i : A // i ∉ Set.range φ₂} ↦ x.1) h))⟩

private lemma sigma_gadget_ext {A B : Type*} {φ₁ φ₂ : B ↪ A} (hφ : φ₁ = φ₂)
    (M₁ : (doubledCoreGraph {i : A // i ∉ Set.range φ₁}).Coincidence)
    (M₂ : (doubledCoreGraph {i : A // i ∉ Set.range φ₂}).Coincidence)
    (hM : ∀ e : CoreEdge {i : A // i ∉ Set.range φ₁},
      (⟨e, Set.mem_univ _⟩ : E((doubledCoreGraph _).graph)) ∈ M₁.1 ↔
      (⟨transportCoreEdge hφ e, Set.mem_univ _⟩ :
        E((doubledCoreGraph _).graph)) ∈ M₂.1) :
    (⟨φ₁, M₁⟩ : Σ φ : B ↪ A, (doubledCoreGraph {i : A // i ∉ Set.range φ}).Coincidence) =
      ⟨φ₂, M₂⟩ := by
  subst hφ; congr 1; ext e; exact hM e.1

/-- Canonical form of a coincidence: every coincidence of `dickeGadgetGraph A B σ` arises
uniquely as an injection `φ : B ↪ A` (assigning each spectator path to a distinct signal path)
together with a coincidence of the doubled complete core `doubledCoreGraph` on the remaining
signal paths `{i : A // i ∉ Set.range φ}`. -/
noncomputable def gadgetCoincidenceEquiv (A B : Type*) (σ : GadgetMode) :
    (dickeGadgetGraph A B σ).Coincidence ≃
      Σ φ : B ↪ A, (doubledCoreGraph {i : A // i ∉ Set.range φ}).Coincidence where
  toFun M := ⟨gadgetSpectatorEmbedding M, ⟨_, gadgetCoreCoincidence_isPerfectMatching M⟩⟩
  invFun p := gadgetCoincidenceOfPair p.1 p.2
  left_inv M := by
    ext e
    change (∃ v : B, e.1 = .inr (gadgetSpectatorEmbedding M v, v)) ∨
      (∃ e_rem : E((doubledCoreGraph _).graph),
        (⟨.inl (liftCoreEdge e_rem.1), Set.mem_univ _⟩ :
          E((dickeGadgetGraph A B σ).graph)) ∈ M.1 ∧
        e.1 = .inl (liftCoreEdge e_rem.1)) ↔ e ∈ M.1
    constructor
    · rintro (⟨v, hv⟩ | ⟨e_rem, he_rem, he⟩)
      · exact (Subtype.ext hv : e =
          ⟨.inr (gadgetSpectatorEmbedding M v, v), Set.mem_univ _⟩) ▸
          gadgetSpectatorEmbedding_mem M v
      · exact (Subtype.ext he : e =
          ⟨.inl (liftCoreEdge e_rem.1), Set.mem_univ _⟩) ▸ he_rem
    · intro he
      rcases he1 : e.1 with eA | ⟨i, v⟩
      · obtain ⟨h1, h2⟩ := gadget_coreEdge_notMem_range M he he1
        let e_rem : CoreEdge {i : A // i ∉ Set.range (gadgetSpectatorEmbedding M)} :=
          ⟨(⟨eA.1.1, h1⟩, ⟨eA.1.2, h2⟩), fun h ↦ eA.2 (congrArg Subtype.val h)⟩
        have hLift : liftCoreEdge e_rem = eA := Subtype.ext (Prod.ext rfl rfl)
        refine Or.inr ⟨⟨e_rem, Set.mem_univ _⟩, ?_, congrArg Sum.inl hLift.symm⟩
        exact (Subtype.ext (by rw [hLift, ← he1]) :
          (⟨.inl (liftCoreEdge e_rem), Set.mem_univ _⟩ :
            E((dickeGadgetGraph A B σ).graph)) = e) ▸ he
      · refine Or.inl ⟨v, ?_⟩
        have hEq := M.isMatching.eq_of_inc he (gadgetSpectatorEmbedding_mem M v)
          (by rw [he1, dickeGadgetGraph_inc_inr_inr]) (by rw [dickeGadgetGraph_inc_inr_inr])
        have hEq1 := congrArg Subtype.val hEq; rw [he1] at hEq1
        exact congrArg (fun x ↦ Sum.inr (x, v)) (Prod.ext_iff.mp (Sum.inr.inj hEq1)).1
  right_inv p := by
    rcases p with ⟨φ, M_core⟩; dsimp only
    set M := gadgetCoincidenceOfPair φ M_core
    have hφ : gadgetSpectatorEmbedding M = φ := by
      ext v
      have hEq := M.isMatching.eq_of_inc (gadgetSpectatorEmbedding_mem M v)
        (Or.inl ⟨v, rfl⟩ : (⟨.inr (φ v, v), Set.mem_univ _⟩ :
          E((dickeGadgetGraph A B σ).graph)) ∈ M.1)
        (by rw [dickeGadgetGraph_inc_inr_inr]) (by rw [dickeGadgetGraph_inc_inr_inr])
      exact (Prod.ext_iff.mp (Sum.inr.inj (congrArg Subtype.val hEq))).1
    refine sigma_gadget_ext hφ _ M_core fun e ↦ ?_
    dsimp only [M, gadgetCoincidenceOfPair] at hφ ⊢
    constructor
    · rintro (⟨v, hv⟩ | ⟨e_rem, he_rem, hle⟩)
      · exact False.elim (Sum.inl_ne_inr hv)
      · exact (Subtype.ext (liftCoreEdge_injective (Sum.inl.inj hle) :
          transportCoreEdge hφ e = e_rem.1) :
          (⟨transportCoreEdge hφ e, Set.mem_univ _⟩ :
            E((doubledCoreGraph _).graph)) = e_rem) ▸ he_rem
    · exact fun he ↦ Or.inr ⟨⟨transportCoreEdge hφ e, Set.mem_univ _⟩, he, rfl⟩

/-- Full canonical decomposition of coincidences of `dickeGadgetGraph A B σ` into a
spectator-to-signal injection `φ : B ↪ A`, an excited subset `S` of the remaining signal paths
`{i : A // i ∉ Set.range φ}`, and a pairing `S ≃ {x // x ∉ S}`. -/
noncomputable def gadgetCanonicalEquiv (A B : Type*) [Fintype A] [Fintype B] [DecidableEq A]
    (σ : GadgetMode) :
    (dickeGadgetGraph A B σ).Coincidence ≃
      Σ φ : B ↪ A, Σ S : Finset {i : A // i ∉ Set.range φ},
        (S ≃ {x : {i : A // i ∉ Set.range φ} // x ∉ S}) :=
  (gadgetCoincidenceEquiv A B σ).trans
    (Equiv.sigmaCongrRight fun φ ↦ coreCoincidenceEquiv {i : A // i ∉ Set.range φ})

/-- Every spectator path `Sum.inr v` is outside the registered excitation set of every coincidence
`M` of `dickeGadgetGraph A B σ`. -/
theorem dickeGadgetGraph_spectator_notMem_registeredSet (A B : Type*) (σ : GadgetMode)
    (M : (dickeGadgetGraph A B σ).Coincidence) (v : B) :
    Sum.inr v ∉ (dickeGadgetGraph A B σ).registeredSet M := by
  rw [ExperimentGraph.mem_registeredSet_iff]
  rintro ⟨e, -, hv⟩
  rw [ExperimentGraph.mem_excitedArms_iff, dickeGadgetGraph_armColor_inr] at hv
  exact absurd hv.2 (by decide)

private lemma mem_registeredSet_gadgetCoincidenceOfPair_inl {A B : Type*} {σ : GadgetMode}
    (φ : B ↪ A) (M_core : (doubledCoreGraph {i : A // i ∉ Set.range φ}).Coincidence) (i : A) :
    Sum.inl i ∈ (dickeGadgetGraph A B σ).registeredSet (gadgetCoincidenceOfPair φ M_core) ↔
      (σ = .source ∧ i ∈ Set.range φ) ∨
        ∃ hi : i ∉ Set.range φ,
          (⟨i, hi⟩ : {x : A // x ∉ Set.range φ}) ∈ (doubledCoreGraph _).registeredSet M_core := by
  rw [ExperimentGraph.mem_registeredSet_iff]
  constructor
  · rintro ⟨e, ⟨v, hv⟩ | ⟨e_rem, he_rem, hle⟩, hi⟩
    · rw [hv, dickeGadgetGraph_excitedArms] at hi
      cases σ
      · exact False.elim hi
      · rw [Set.mem_singleton_iff, Sum.inl.injEq] at hi; exact Or.inl ⟨rfl, ⟨v, hi.symm⟩⟩
    · rw [hle, dickeGadgetGraph_excitedArms, Set.mem_singleton_iff, Sum.inl.injEq] at hi
      change i = e_rem.1.1.1.1 at hi
      refine Or.inr ⟨hi ▸ e_rem.1.1.1.2, e_rem, he_rem, ?_⟩
      rw [doubledCoreGraph_excitedArms, Set.mem_singleton_iff]; exact Subtype.ext hi
  · rintro (⟨rfl, v, rfl⟩ | ⟨hi, e_rem, he_rem, hinc⟩)
    · exact ⟨⟨.inr (φ v, v), Set.mem_univ _⟩, Or.inl ⟨v, rfl⟩,
        by rw [dickeGadgetGraph_excitedArms, Set.mem_singleton_iff]⟩
    · rw [doubledCoreGraph_excitedArms, Set.mem_singleton_iff] at hinc
      refine ⟨⟨.inl (liftCoreEdge e_rem.1), Set.mem_univ _⟩, Or.inr ⟨e_rem, he_rem, rfl⟩, ?_⟩
      rw [dickeGadgetGraph_excitedArms, Set.mem_singleton_iff, Sum.inl.injEq]
      exact congrArg Subtype.val hinc

/-- Membership of a signal path `Sum.inl i` in the registered excitation set of
`(gadgetCanonicalEquiv A B σ).symm ⟨φ, S, f⟩`. -/
theorem mem_registeredSet_gadgetCanonicalEquiv_symm_inl (A B : Type*)
    [Fintype A] [Fintype B] [DecidableEq A] (σ : GadgetMode)
    (φ : B ↪ A) (S : Finset {i : A // i ∉ Set.range φ})
    (f : S ≃ {x : {i : A // i ∉ Set.range φ} // x ∉ S}) (i : A) :
    Sum.inl i ∈ (dickeGadgetGraph A B σ).registeredSet
        ((gadgetCanonicalEquiv A B σ).symm ⟨φ, S, f⟩) ↔
      match σ with
      | .sink => ∃ hi : i ∉ Set.range φ, ⟨i, hi⟩ ∈ S
      | .source => i ∈ Set.range φ ∨ ∃ hi : i ∉ Set.range φ, ⟨i, hi⟩ ∈ S := by
  let M_core := (coreCoincidenceEquiv {i : A // i ∉ Set.range φ}).symm ⟨S, f⟩
  change Sum.inl i ∈ (dickeGadgetGraph A B σ).registeredSet
    (gadgetCoincidenceOfPair φ M_core) ↔ _
  rw [mem_registeredSet_gadgetCoincidenceOfPair_inl]
  simp only [M_core, mem_registeredSet_coreCoincidenceEquiv_symm, Finset.mem_coe]
  cases σ <;> simp

/-- Registered excitation set of `(gadgetCanonicalEquiv A B σ).symm ⟨φ, S, f⟩` as an image under
`Sum.inl`. -/
theorem registeredSet_gadgetCanonicalEquiv_symm (A B : Type*)
    [Fintype A] [Fintype B] [DecidableEq A] (σ : GadgetMode)
    (φ : B ↪ A) (S : Finset {i : A // i ∉ Set.range φ})
    (f : S ≃ {x : {i : A // i ∉ Set.range φ} // x ∉ S}) :
    (dickeGadgetGraph A B σ).registeredSet
        ((gadgetCanonicalEquiv A B σ).symm ⟨φ, S, f⟩) =
      match σ with
      | .sink => Sum.inl '' (Subtype.val '' (S : Set {i : A // i ∉ Set.range φ}))
      | .source => Sum.inl '' (Set.range φ ∪
          Subtype.val '' (S : Set {i : A // i ∉ Set.range φ})) := by
  ext (i | v)
  · rw [mem_registeredSet_gadgetCanonicalEquiv_symm_inl]; cases σ <;> simp [Set.mem_image]
  · have hnot := dickeGadgetGraph_spectator_notMem_registeredSet A B σ
      ((gadgetCanonicalEquiv A B σ).symm ⟨φ, S, f⟩) v
    cases σ <;> simp [hnot]

/-- Predicate asserting that coincidence `M` of `dickeGadgetGraph A B σ` registers precisely
the excited signal subset `S_sig : Set A` (and ground on all spectator paths). -/
@[expose]
def RegistersSignalSubset (A B : Type*) (σ : GadgetMode) (S_sig : Set A)
    (M : (dickeGadgetGraph A B σ).Coincidence) : Prop :=
  (dickeGadgetGraph A B σ).registeredSet M = Sum.inl '' S_sig

/-- Definitional expansion of `RegistersSignalSubset`. -/
theorem registersSignalSubset_def (A B : Type*) (σ : GadgetMode) (S_sig : Set A)
    (M : (dickeGadgetGraph A B σ).Coincidence) :
    RegistersSignalSubset A B σ S_sig M ↔
      (dickeGadgetGraph A B σ).registeredSet M = Sum.inl '' S_sig := Iff.rfl

/-- Characterization of `RegistersSignalSubset`. -/
@[simp, grind =]
theorem registersSignalSubset_iff (A B : Type*) (σ : GadgetMode) (S_sig : Set A)
    (M : (dickeGadgetGraph A B σ).Coincidence) :
    RegistersSignalSubset A B σ S_sig M ↔
      (dickeGadgetGraph A B σ).registeredSet M = Sum.inl '' S_sig := Iff.rfl

end Papers.arxiv_2609_22564
