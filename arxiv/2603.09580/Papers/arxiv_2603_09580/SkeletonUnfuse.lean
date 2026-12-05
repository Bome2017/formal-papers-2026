module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kissinger, John van de Wetering,
   "ZX-Flow: A Flexible Criterion for Deterministic Computation with ZX-Diagrams",
   arXiv:2603.09580v1, https://arxiv.org/abs/2603.09580v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09580.Rewrites

/-!
# Unfusing Non-Clifford Spiders and Leaf-Context Decomposition

This module implements Steps 1–3 of the normal-form construction for Theorem 4.11
(`thm:zxflow-iff-pauli-flow`) of Aleks Kissinger and John van de Wetering, *"ZX-Flow: A Flexible
Criterion for Deterministic Computation with ZX-Diagrams"* (`arXiv:2603.09580`):

- **General `PlugData` wire separation**: `PlugData.wireC_injective` and
  `PlugData.wireA_not_mem_range_wireC`.
- **Step 1 (`convertAllNonCliffordXToZ`)**: converting every non-Clifford `X`-spider to a
  non-Clifford `Z`-spider via `(cc)`.
- **Step 2 (`IsUnfusedLeaf`, `unfuseAllNonCliffordZ`)**: unfusing every non-Clifford `Z`-spider
  via `(sp)` into a 1-legged internal `Z`-spider leaf attached to a Clifford `Z(0)` spider.
- **Step 3 (`leafContext`, `decomposeUnfusedDiagram`)**: splitting an unfused diagram into the
  pure-leaf context `leafContext` and a Clifford subdiagram `C_Cl : ZXDiagram n (m + k)`.

## References

- Aleks Kissinger and John van de Wetering, *ZX-Flow: A Flexible Criterion for Deterministic
  Computation with ZX-Diagrams*, arXiv:2603.09580 (2026), Section 4.2 and Appendix E.
-/

public section

namespace Papers.arxiv_2603_09580

open InformationTheory.Coding Finset

universe u

namespace ZXDiagram

variable {n m : ℕ}

/-! ### 1. General `PlugData` wire-separation helpers and single-node excision -/

/-- If `A` has disjoint input and output wires, then `P.wireC` is injective for any
`P : PlugData D C A`. -/
theorem PlugData.wireC_injective {p q : ℕ} {D : ZXDiagram.{u} n m}
    {C : ZXDiagram.{u} (n + q) (m + p)} {A : ZXDiagram.{u} p q}
    (P : PlugData D C A) (hsub : ∀ (i : Fin p) (j : Fin q), A.inputs i ≠ A.outputs j) :
    Function.Injective P.wireC := by
  classical
  intro w₁ w₂ hEq
  by_contra hne
  let fC : C.Wire → Bool := fun w ↦ decide (w = w₁)
  let fA : A.Wire → Bool := fun w ↦
    if hI : w ∈ A.inputSet then
      fC (C.outputs (Fin.natAdd m (Classical.choose ((A.mem_inputSet_iff w).mp hI))))
    else if hO : w ∈ A.outputSet then
      fC (C.inputs (Fin.natAdd n (Classical.choose ((A.mem_outputSet_iff w).mp hO))))
    else false
  have hIn : ∀ i : Fin p, fC (C.outputs (Fin.natAdd m i)) = fA (A.inputs i) := fun i ↦ by
    have hI : A.inputs i ∈ A.inputSet := (A.mem_inputSet_iff _).mpr ⟨i, rfl⟩
    simp only [fA, hI, ↓reduceDIte]
    have hspec := Classical.choose_spec ((A.mem_inputSet_iff (A.inputs i)).mp hI)
    rw [A.inputs.injective hspec]
  have hOut : ∀ j : Fin q, fC (C.inputs (Fin.natAdd n j)) = fA (A.outputs j) := fun j ↦ by
    have hnotI : A.outputs j ∉ A.inputSet := by
      rw [A.mem_inputSet_iff]; rintro ⟨i, hi⟩; exact hsub i j hi
    have hO : A.outputs j ∈ A.outputSet := (A.mem_outputSet_iff _).mpr ⟨j, rfl⟩
    simp only [fA, hnotI, hO, ↓reduceDIte]
    have hspec := Classical.choose_spec ((A.mem_outputSet_iff (A.outputs j)).mp hO)
    rw [A.outputs.injective hspec]
  obtain ⟨f, hf⟩ := (P.wire_universal (α := Bool)).2 ⟨(fC, fA), hIn, hOut⟩
  have hfC : ∀ w, f (P.wireC w) = fC w := congrFun (congrArg (fun x ↦ x.1.1) hf)
  have h1 : fC w₁ = fC w₂ := by rw [← hfC w₁, ← hfC w₂, hEq]
  simp [fC, Ne.symm hne] at h1

/-- An internal wire `wA` of `A` maps under `P.wireA` outside `Set.range P.wireC`. -/
theorem PlugData.wireA_not_mem_range_wireC {p q : ℕ} {D : ZXDiagram.{u} n m}
    {C : ZXDiagram.{u} (n + q) (m + p)} {A : ZXDiagram.{u} p q}
    (P : PlugData D C A) {wA : A.Wire} (hnotI : wA ∉ A.inputSet) (hnotO : wA ∉ A.outputSet)
    (wC : C.Wire) : P.wireA wA ≠ P.wireC wC := by
  classical
  intro hEq
  let fC : C.Wire → Bool := fun _ ↦ false
  let fA : A.Wire → Bool := fun w ↦ decide (w = wA)
  have hIn : ∀ i : Fin p, fC (C.outputs (Fin.natAdd m i)) = fA (A.inputs i) := fun i ↦ by
    have hne : A.inputs i ≠ wA := fun h ↦ hnotI ((A.mem_inputSet_iff _).mpr ⟨i, h⟩)
    simp [fC, fA, hne]
  have hOut : ∀ j : Fin q, fC (C.inputs (Fin.natAdd n j)) = fA (A.outputs j) := fun j ↦ by
    have hne : A.outputs j ≠ wA := fun h ↦ hnotO ((A.mem_outputSet_iff _).mpr ⟨j, h⟩)
    simp [fC, fA, hne]
  obtain ⟨f, hf⟩ := (P.wire_universal (α := Bool)).2 ⟨(fC, fA), hIn, hOut⟩
  have hfC : ∀ w, f (P.wireC w) = fC w := congrFun (congrArg (fun x ↦ x.1.1) hf)
  have hfA : ∀ w, f (P.wireA w) = fA w := congrFun (congrArg (fun x ↦ x.1.2) hf)
  have h1 : fA wA = fC wC := by rw [← hfA wA, ← hfC wC, hEq]
  simp [fA, fC] at h1

/-- A node adjacent to a wire `w` prevents `w` from being simultaneously an input and an output
wire (by `wire_endpoints`). -/
private theorem not_mem_outputSet_of_adj_of_mem_inputSet {D : ZXDiagram.{u} n m}
    {ν : D.Node} {w : D.Wire} (hadj : D.adj ν w) (hI : w ∈ D.inputSet) :
    w ∉ D.outputSet := by
  intro hO
  have hw := D.wire_endpoints w
  have hI' : w ∈ Set.range D.inputs := by
    obtain ⟨i, hi⟩ := (D.mem_inputSet_iff w).mp hI; exact ⟨i, hi⟩
  have hO' : w ∈ Set.range D.outputs := by
    obtain ⟨j, hj⟩ := (D.mem_outputSet_iff w).mp hO; exact ⟨j, hj⟩
  have hpos : 0 < (Finset.univ.filter (fun ν' : D.Node ↦ D.adj ν' w)).card :=
    Finset.card_pos.mpr ⟨ν, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩
  simp only [hI', hO', ↓reduceIte] at hw
  omega

/-- Excising a single spider `ν₀` from `D` produces a context `C : ZXDiagram (n + q) (m + p)`,
a `PlugData` witnessing `D = C[spiderDiagram col p q α]`, hole disjointness, and injectivity
of `P.wireC`. -/
private theorem exists_exciseSpider {D : ZXDiagram.{u} n m} (ν₀ : D.Node)
    (col : SpiderColor) (ht : D.nodeType ν₀ = col.toNodeType) (α : ℝ) (hph : D.phase ν₀ = α) :
    ∃ (p q : ℕ) (C : ZXDiagram.{u} (n + q) (m + p))
      (P : PlugData D C (spiderDiagram col p q α).ulift.{0, u}),
      (∀ (i : Fin p) (j : Fin q),
        C.outputs (Fin.natAdd m i) ≠ C.inputs (Fin.natAdd n j)) ∧
      P.nodeEquiv (.inr ⟨()⟩) = ν₀ ∧
      Function.Injective P.wireC := by
  classical
  let I₀ : Finset D.Wire := (D.adjWires ν₀).filter (fun w ↦ w ∈ D.inputSet)
  let O₀ : Finset D.Wire := (D.adjWires ν₀).filter (fun w ↦ w ∉ D.inputSet)
  let eI : Fin I₀.card ≃ {w : D.Wire // w ∈ I₀} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe I₀)).symm
  let eO : Fin O₀.card ≃ {w : D.Wire // w ∈ O₀} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe O₀)).symm
  have hI_mem : ∀ r : Fin I₀.card, D.adj ν₀ (eI r).1 ∧ (eI r).1 ∈ D.inputSet := fun r ↦ by
    have h := Finset.mem_filter.mp (eI r).2
    exact ⟨(D.mem_adjWires_iff ν₀ _).mp h.1, h.2⟩
  have hO_mem : ∀ r : Fin O₀.card, D.adj ν₀ (eO r).1 ∧ (eO r).1 ∉ D.inputSet := fun r ↦ by
    have h := Finset.mem_filter.mp (eO r).2
    exact ⟨(D.mem_adjWires_iff ν₀ _).mp h.1, h.2⟩
  have hI_notOut : ∀ r : Fin I₀.card, (eI r).1 ∉ D.outputSet := fun r ↦
    not_mem_outputSet_of_adj_of_mem_inputSet (hI_mem r).1 (hI_mem r).2
  let fIn : Fin (n + O₀.card) → D.Wire := fun k ↦
    (finSumFinEquiv.symm k).elim D.inputs (fun r ↦ (eO r).1)
  have hfIn_inj : Function.Injective fIn := by
    intro k₁ k₂ hEq
    dsimp only [fIn] at hEq
    apply finSumFinEquiv.symm.injective
    cases hk₁ : finSumFinEquiv.symm k₁ with
    | inl i₁ =>
      cases hk₂ : finSumFinEquiv.symm k₂ with
      | inl i₂ =>
        rw [hk₁, hk₂] at hEq; exact congrArg Sum.inl (D.inputs.injective hEq)
      | inr r₂ =>
        rw [hk₁, hk₂] at hEq
        exact ((hO_mem r₂).2 ((D.mem_inputSet_iff _).mpr ⟨i₁, hEq⟩)).elim
    | inr r₁ =>
      cases hk₂ : finSumFinEquiv.symm k₂ with
      | inl i₂ =>
        rw [hk₁, hk₂] at hEq
        exact ((hO_mem r₁).2 ((D.mem_inputSet_iff _).mpr ⟨i₂, hEq.symm⟩)).elim
      | inr r₂ =>
        rw [hk₁, hk₂] at hEq
        exact congrArg Sum.inr (eO.injective (Subtype.ext hEq))
  let fOut : Fin (m + I₀.card) → D.Wire := fun k ↦
    (finSumFinEquiv.symm k).elim D.outputs (fun r ↦ (eI r).1)
  have hfOut_inj : Function.Injective fOut := by
    intro k₁ k₂ hEq
    dsimp only [fOut] at hEq
    apply finSumFinEquiv.symm.injective
    cases hk₁ : finSumFinEquiv.symm k₁ with
    | inl j₁ =>
      cases hk₂ : finSumFinEquiv.symm k₂ with
      | inl j₂ =>
        rw [hk₁, hk₂] at hEq; exact congrArg Sum.inl (D.outputs.injective hEq)
      | inr r₂ =>
        rw [hk₁, hk₂] at hEq
        exact (hI_notOut r₂ ((D.mem_outputSet_iff _).mpr ⟨j₁, hEq⟩)).elim
    | inr r₁ =>
      cases hk₂ : finSumFinEquiv.symm k₂ with
      | inl j₂ =>
        rw [hk₁, hk₂] at hEq
        exact (hI_notOut r₁ ((D.mem_outputSet_iff _).mpr ⟨j₂, hEq.symm⟩)).elim
      | inr r₂ =>
        rw [hk₁, hk₂] at hEq
        exact congrArg Sum.inr (eI.injective (Subtype.ext hEq))
  have hfIn_cast : ∀ i : Fin n, fIn (Fin.castAdd O₀.card i) = D.inputs i := fun i ↦ by
    simp [fIn, ← finSumFinEquiv_apply_left]
  have hfIn_nat : ∀ r : Fin O₀.card, fIn (Fin.natAdd n r) = (eO r).1 := fun r ↦ by
    simp [fIn, ← finSumFinEquiv_apply_right]
  have hfOut_cast : ∀ j : Fin m, fOut (Fin.castAdd I₀.card j) = D.outputs j := fun j ↦ by
    simp [fOut, ← finSumFinEquiv_apply_left]
  have hfOut_nat : ∀ r : Fin I₀.card, fOut (Fin.natAdd m r) = (eI r).1 := fun r ↦ by
    simp [fOut, ← finSumFinEquiv_apply_right]
  let C : ZXDiagram.{u} (n + O₀.card) (m + I₀.card) :=
    { Node := {ν : D.Node // ν ≠ ν₀}
      Wire := D.Wire
      fintypeNode := inferInstance
      decEqNode := inferInstance
      fintypeWire := D.fintypeWire
      decEqWire := D.decEqWire
      adj := fun ν w ↦ D.adj ν.1 w
      decAdj := fun ν w ↦ D.decAdj ν.1 w
      nodeType := fun ν ↦ D.nodeType ν.1
      phase := fun ν ↦ D.phase ν.1
      inputs := ⟨fIn, hfIn_inj⟩
      outputs := ⟨fOut, hfOut_inj⟩
      scalar := D.scalar
      phase_H := fun ν h ↦ D.phase_H ν.1 h
      card_adj_H := fun ν h ↦ D.card_adj_H ν.1 h
      wire_endpoints := fun w ↦ by
        have hD := D.wire_endpoints w
        have hCard : (Finset.univ.filter fun ν : {ν : D.Node // ν ≠ ν₀} ↦ D.adj ν.1 w).card +
            (if D.adj ν₀ w then 1 else 0) =
            (Finset.univ.filter fun ν : D.Node ↦ D.adj ν w).card := by
          have hsub : (Finset.univ.filter fun ν : {ν : D.Node // ν ≠ ν₀} ↦ D.adj ν.1 w).card =
              ((Finset.univ.filter fun ν : D.Node ↦ D.adj ν w).erase ν₀).card := by
            refine Finset.card_bij (fun ν _ ↦ ν.1)
              (fun ν hν ↦ Finset.mem_erase.mpr ⟨ν.2,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hν).2⟩⟩)
              (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun ν hν ↦ ⟨⟨ν, Finset.ne_of_mem_erase hν⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (Finset.mem_filter.mp (Finset.mem_of_mem_erase hν)).2⟩, rfl⟩)
          rw [hsub]
          by_cases hadj : D.adj ν₀ w
          · simp only [hadj, ↓reduceIte]
            have hmem : ν₀ ∈ Finset.univ.filter fun ν : D.Node ↦ D.adj ν w :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
            have hpos := Finset.card_pos.mpr ⟨ν₀, hmem⟩
            rw [Finset.card_erase_of_mem hmem]; omega
          · simp only [hadj, ↓reduceIte, add_zero]
            have hnot : ν₀ ∉ Finset.univ.filter fun ν : D.Node ↦ D.adj ν w := by
              simp [hadj]
            rw [Finset.erase_eq_of_notMem hnot]
        have hInRange : (w ∈ Set.range (⟨fIn, hfIn_inj⟩ : Fin (n + O₀.card) ↪ D.Wire)) ↔
            w ∈ Set.range D.inputs ∨ (D.adj ν₀ w ∧ w ∉ D.inputSet) := by
          constructor
          · rintro ⟨k, rfl⟩
            change fIn k ∈ _ ∨ _
            cases hk : finSumFinEquiv.symm k with
            | inl i => exact .inl ⟨i, by simp [fIn, hk]⟩
            | inr r => exact .inr (by simpa [fIn, hk] using hO_mem r)
          · rintro (⟨i, rfl⟩ | ⟨hadj, hnotI⟩)
            · exact ⟨Fin.castAdd O₀.card i, hfIn_cast i⟩
            · have hm : w ∈ O₀ := Finset.mem_filter.mpr ⟨(D.mem_adjWires_iff ν₀ w).mpr hadj, hnotI⟩
              exact ⟨Fin.natAdd n (eO.symm ⟨w, hm⟩), by
                change fIn _ = w; rw [hfIn_nat, Equiv.apply_symm_apply]⟩
        have hOutRange : (w ∈ Set.range (⟨fOut, hfOut_inj⟩ : Fin (m + I₀.card) ↪ D.Wire)) ↔
            w ∈ Set.range D.outputs ∨ (D.adj ν₀ w ∧ w ∈ D.inputSet) := by
          constructor
          · rintro ⟨k, rfl⟩
            change fOut k ∈ _ ∨ _
            cases hk : finSumFinEquiv.symm k with
            | inl j => exact .inl ⟨j, by simp [fOut, hk]⟩
            | inr r => exact .inr (by simpa [fOut, hk] using hI_mem r)
          · rintro (⟨j, rfl⟩ | ⟨hadj, hI⟩)
            · exact ⟨Fin.castAdd I₀.card j, hfOut_cast j⟩
            · have hm : w ∈ I₀ := Finset.mem_filter.mpr ⟨(D.mem_adjWires_iff ν₀ w).mpr hadj, hI⟩
              exact ⟨Fin.natAdd m (eI.symm ⟨w, hm⟩), by
                change fOut _ = w; rw [hfOut_nat, Equiv.apply_symm_apply]⟩
        have hI_iff : w ∈ D.inputSet ↔ w ∈ Set.range D.inputs := by
          rw [D.mem_inputSet_iff]; rfl
        have hO_iff : w ∈ D.outputSet ↔ w ∈ Set.range D.outputs := by
          rw [D.mem_outputSet_iff]; rfl
        simp only [hInRange, hOutRange]
        by_cases hadj : D.adj ν₀ w <;> by_cases hI : w ∈ Set.range D.inputs <;>
            by_cases hO : w ∈ Set.range D.outputs
        · exact (not_mem_outputSet_of_adj_of_mem_inputSet hadj (hI_iff.mpr hI)
            (hO_iff.mpr hO)).elim
        · have hI1 : w ∈ D.inputSet := hI_iff.mpr hI
          simp only [hadj, hI, hO, hI1, ↓reduceIte, not_true_eq_false, and_false, or_false,
            and_self, or_true] at hCard hD ⊢; omega
        · have hnotI : w ∉ D.inputSet := fun h ↦ hI (hI_iff.mp h)
          simp only [hadj, hI, hO, hnotI, ↓reduceIte, not_false_eq_true, true_and, false_or,
            true_or] at hCard hD ⊢; omega
        · have hnotI : w ∉ D.inputSet := fun h ↦ hI (hI_iff.mp h)
          simp only [hadj, hI, hO, hnotI, ↓reduceIte, not_false_eq_true, true_and, false_or,
            or_false] at hCard hD ⊢; omega
        · simp only [hadj, hI, hO, ↓reduceIte, add_zero, false_and, or_false] at hCard hD ⊢; omega
        · simp only [hadj, hI, hO, ↓reduceIte, add_zero, false_and, or_false] at hCard hD ⊢; omega
        · simp only [hadj, hI, hO, ↓reduceIte, add_zero, false_and, or_false] at hCard hD ⊢; omega
        · simp only [hadj, hI, hO, ↓reduceIte, add_zero, false_and, or_false] at hCard hD ⊢; omega }
  let A : ZXDiagram.{u} I₀.card O₀.card := (spiderDiagram col I₀.card O₀.card α).ulift.{0, u}
  let nodeE : (C.Node ⊕ A.Node) ≃ D.Node :=
    { toFun := Sum.elim Subtype.val (fun _ ↦ ν₀)
      invFun := fun ν ↦ if h : ν = ν₀ then .inr ⟨()⟩ else .inl ⟨ν, h⟩
      left_inv := fun z ↦ by
        cases z with
        | inl ν => simp [ν.2]
        | inr u => rcases u with ⟨⟨⟩⟩; simp [Sum.elim]
      right_inv := fun ν ↦ by
        by_cases h : ν = ν₀
        · subst h; simp [Sum.elim]
        · simp [h, Sum.elim] }
  let wireA : A.Wire → D.Wire := fun w ↦ Sum.elim (fun r ↦ (eI r).1) (fun r ↦ (eO r).1) w.down
  let P : PlugData D C A :=
    { nodeEquiv := nodeE
      nodeType_inl := fun _ ↦ rfl
      nodeType_inr := fun _ ↦ ht
      phase_inl := fun _ ↦ rfl
      phase_inr := fun _ ↦ hph
      wireC := id
      wireA := wireA
      match_in := fun r ↦ hfOut_nat r
      match_out := fun r ↦ hfIn_nat r
      ext_in := fun i ↦ hfIn_cast i
      ext_out := fun j ↦ hfOut_cast j
      wire_universal := fun {β} ↦ by
        refine ⟨?_, ?_⟩
        · intro f₁ f₂ hEq
          exact congrArg (fun x ↦ x.1.1) hEq
        · rintro ⟨⟨fC, fA⟩, hIn, hOut⟩
          refine ⟨fC, Subtype.ext (Prod.ext rfl ?_)⟩
          funext w
          rcases w with ⟨s⟩
          cases s with
          | inl r =>
            have h := hIn r
            change fC (fOut (Fin.natAdd m r)) = fA ⟨.inl r⟩ at h
            rw [hfOut_nat] at h; exact h
          | inr r =>
            have h := hOut r
            change fC (fIn (Fin.natAdd n r)) = fA ⟨.inr r⟩ at h
            rw [hfIn_nat] at h; exact h
      adj_inl_bij := fun ν ↦ by
        refine ⟨fun w hw ↦ ?_, Set.injOn_id _, fun w hw ↦ ?_⟩
        · exact Finset.mem_coe.mpr ((D.mem_adjWires_iff _ _).mpr ((C.mem_adjWires_iff ν w).mp
            (Finset.mem_coe.mp hw)))
        · exact ⟨w, Finset.mem_coe.mpr ((C.mem_adjWires_iff ν w).mpr
            ((D.mem_adjWires_iff _ _).mp (Finset.mem_coe.mp hw))), rfl⟩
      adj_inr_bij := fun _ ↦ by
        refine ⟨fun w _ ↦ ?_, ?_, fun w hw ↦ ?_⟩
        · refine Finset.mem_coe.mpr ((D.mem_adjWires_iff _ _).mpr ?_)
          rcases w with ⟨s⟩
          cases s with
          | inl r => exact (hI_mem r).1
          | inr r => exact (hO_mem r).1
        · intro w₁ _ w₂ _ hEq
          rcases w₁ with ⟨s₁⟩; rcases w₂ with ⟨s₂⟩
          cases s₁ with
          | inl r₁ =>
            cases s₂ with
            | inl r₂ => exact congrArg ULift.up (congrArg Sum.inl (eI.injective (Subtype.ext hEq)))
            | inr r₂ =>
              change (eI r₁).1 = (eO r₂).1 at hEq
              exact ((hO_mem r₂).2 (hEq ▸ (hI_mem r₁).2)).elim
          | inr r₁ =>
            cases s₂ with
            | inl r₂ =>
              change (eO r₁).1 = (eI r₂).1 at hEq
              exact ((hO_mem r₁).2 (hEq.symm ▸ (hI_mem r₂).2)).elim
            | inr r₂ => exact congrArg ULift.up (congrArg Sum.inr (eO.injective (Subtype.ext hEq)))
        · have hadj : D.adj ν₀ w := (D.mem_adjWires_iff ν₀ w).mp (Finset.mem_coe.mp hw)
          by_cases hI : w ∈ D.inputSet
          · have hm : w ∈ I₀ := Finset.mem_filter.mpr ⟨(D.mem_adjWires_iff ν₀ w).mpr hadj, hI⟩
            refine ⟨⟨.inl (eI.symm ⟨w, hm⟩)⟩, ?_, ?_⟩
            · exact Finset.mem_coe.mpr ((A.mem_adjWires_iff _ _).mpr trivial)
            · change (eI (eI.symm ⟨w, hm⟩)).1 = w; rw [Equiv.apply_symm_apply]
          · have hm : w ∈ O₀ := Finset.mem_filter.mpr ⟨(D.mem_adjWires_iff ν₀ w).mpr hadj, hI⟩
            refine ⟨⟨.inr (eO.symm ⟨w, hm⟩)⟩, ?_, ?_⟩
            · exact Finset.mem_coe.mpr ((A.mem_adjWires_iff _ _).mpr trivial)
            · change (eO (eO.symm ⟨w, hm⟩)).1 = w; rw [Equiv.apply_symm_apply]
      scalar_eq := (mul_one D.scalar).symm }
  refine ⟨I₀.card, O₀.card, C, P, ?_, rfl, Function.injective_id⟩
  intro r₁ r₂ hEq
  change fOut (Fin.natAdd m r₁) = fIn (Fin.natAdd n r₂) at hEq
  rw [hfOut_nat, hfIn_nat] at hEq
  exact (hO_mem r₂).2 (hEq ▸ (hI_mem r₁).2)

/-- **Step 1**: every ZX-diagram is Clifford-equivalent (via `(cc)`) to a diagram whose
non-Clifford spiders are all `Z`-spiders. -/
theorem convertAllNonCliffordXToZ (D : ZXDiagram.{u} n m) :
    ∃ D₁ : ZXDiagram.{u} n m,
      D.CliffordEquiv D₁ ∧ ∀ ν, D₁.IsNonCliffordSpider ν → D₁.nodeType ν = .Z := by
  classical
  let countX (G : ZXDiagram.{u} n m) : ℕ :=
    (Finset.univ.filter fun ν : G.Node ↦ G.IsNonCliffordSpider ν ∧ G.nodeType ν = .X).card
  suffices hall : ∀ k : ℕ, ∀ G : ZXDiagram.{u} n m, countX G = k →
      ∃ G₁ : ZXDiagram.{u} n m,
        G.CliffordEquiv G₁ ∧ ∀ ν, G₁.IsNonCliffordSpider ν → G₁.nodeType ν = .Z from
    hall (countX D) D rfl
  intro k
  induction k with
  | zero =>
    intro G h0
    refine ⟨G, CliffordEquiv.refl G, fun ν hnc ↦ ?_⟩
    rcases (G.isSpider_iff ν).mp ((G.isNonCliffordSpider_iff ν).mp hnc).1 with hZ | hX
    · exact hZ
    · have hmem : ν ∈ Finset.univ.filter (fun ν : G.Node ↦
          G.IsNonCliffordSpider ν ∧ G.nodeType ν = .X) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnc, hX⟩
      have hpos := Finset.card_pos.mpr ⟨ν, hmem⟩
      dsimp only [countX] at h0; omega
  | succ k ih =>
    intro G hk
    have hpos : 0 < countX G := by omega
    obtain ⟨ν₀, hν₀⟩ := Finset.card_pos.mp hpos
    obtain ⟨_, hX₀⟩ := (Finset.mem_filter.mp hν₀).2
    obtain ⟨p, q, C, P₁, hhole, hν₀Eq, _⟩ := exists_exciseSpider ν₀ .X hX₀ (G.phase ν₀) rfl
    let B : ZXDiagram.{u} p q := (hSurroundedSpiderDiagram .Z p q (G.phase ν₀)).ulift.{0, u}
    have hcond : DisjointGlueCond C B :=
      { hole_disj := hhole
        sub_disj := fun i j hEq ↦ by
          have h := congrArg (fun w ↦ w.down.2) hEq
          exact Sum.inl_ne_inr h }
    let G' := plugDisjoint C B hcond
    let P₂ := plugDisjoint_plugData C B hcond
    have hstep : G.CliffordEquiv G' :=
      CliffordEquiv.of_extRule (ExtCliffordRule.symm (ExtCliffordRule.cc .Z (G.phase ν₀) C P₂ P₁))
    have hcount' : countX G' = k := by
      dsimp only [countX] at hk ⊢
      have hcard : (Finset.univ.filter fun ν : G'.Node ↦
            G'.IsNonCliffordSpider ν ∧ G'.nodeType ν = .X).card =
          ((Finset.univ.filter fun ν : G.Node ↦
            G.IsNonCliffordSpider ν ∧ G.nodeType ν = .X).erase ν₀).card := by
        refine Finset.card_bij
          (fun z _ ↦ match P₂.nodeEquiv.symm z with
            | .inl c => P₁.nodeEquiv (.inl c)
            | .inr _ => ν₀) ?_ ?_ ?_
        · intro z hz
          obtain ⟨hncZ, hXZ⟩ := (Finset.mem_filter.mp hz).2
          cases hs : P₂.nodeEquiv.symm z with
          | inr νB =>
            have hzEq : z = P₂.nodeEquiv (.inr νB) := by rw [← hs, Equiv.apply_symm_apply]
            rw [hzEq, P₂.nodeType_inr] at hXZ
            rcases νB with ⟨s⟩
            cases s with
            | inl _ => change NodeType.Z = NodeType.X at hXZ; nomatch hXZ
            | inr _ => change NodeType.H = NodeType.X at hXZ; nomatch hXZ
          | inl νC =>
            have hzEq : z = P₂.nodeEquiv (.inl νC) := by rw [← hs, Equiv.apply_symm_apply]
            have hne : P₁.nodeEquiv (.inl νC) ≠ ν₀ := fun hEq ↦ by
              have h1 := hEq.trans hν₀Eq.symm
              nomatch P₁.nodeEquiv.injective h1
            refine Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
            · rw [G.isNonCliffordSpider_iff, G.isSpider_iff, P₁.nodeType_inl, P₁.phase_inl]
              rw [hzEq, G'.isNonCliffordSpider_iff, G'.isSpider_iff, P₂.nodeType_inl,
                P₂.phase_inl] at hncZ
              exact hncZ
            · rw [P₁.nodeType_inl]; rw [hzEq, P₂.nodeType_inl] at hXZ; exact hXZ
        · intro z₁ hz₁ z₂ hz₂ hEq
          obtain ⟨_, hX1⟩ := (Finset.mem_filter.mp hz₁).2
          obtain ⟨_, hX2⟩ := (Finset.mem_filter.mp hz₂).2
          cases hs1 : P₂.nodeEquiv.symm z₁ with
          | inr νB =>
            have hzEq : z₁ = P₂.nodeEquiv (.inr νB) := by rw [← hs1, Equiv.apply_symm_apply]
            rw [hzEq, P₂.nodeType_inr] at hX1
            rcases νB with ⟨s⟩; cases s <;> (change _ = NodeType.X at hX1; nomatch hX1)
          | inl c₁ =>
            cases hs2 : P₂.nodeEquiv.symm z₂ with
            | inr νB =>
              have hzEq : z₂ = P₂.nodeEquiv (.inr νB) := by rw [← hs2, Equiv.apply_symm_apply]
              rw [hzEq, P₂.nodeType_inr] at hX2
              rcases νB with ⟨s⟩; cases s <;> (change _ = NodeType.X at hX2; nomatch hX2)
            | inl c₂ =>
              simp only [hs1, hs2] at hEq
              have hc := Sum.inl.inj (P₁.nodeEquiv.injective hEq)
              apply P₂.nodeEquiv.symm.injective
              rw [hs1, hs2, hc]
        · intro ν hν
          have hne := Finset.ne_of_mem_erase hν
          obtain ⟨hnc, hX⟩ := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hν)).2
          cases hs : P₁.nodeEquiv.symm ν with
          | inr u =>
            rcases u with ⟨⟨⟩⟩
            have h1 : ν = ν₀ := (P₁.nodeEquiv.apply_symm_apply ν).symm.trans (by
              rw [hs]; exact hν₀Eq)
            exact (hne h1).elim
          | inl c =>
            have h1 : ν = P₁.nodeEquiv (.inl c) := by rw [← hs, Equiv.apply_symm_apply]
            refine ⟨P₂.nodeEquiv (.inl c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
            · rw [G'.isNonCliffordSpider_iff, G'.isSpider_iff, P₂.nodeType_inl, P₂.phase_inl]
              rw [h1, G.isNonCliffordSpider_iff, G.isSpider_iff, P₁.nodeType_inl,
                P₁.phase_inl] at hnc
              exact hnc
            · rw [P₂.nodeType_inl]; rw [h1, P₁.nodeType_inl] at hX; exact hX
            · simp [h1]
      rw [hcard, Finset.card_erase_of_mem hν₀, hk]; omega
    obtain ⟨G₁, hEq', hZ'⟩ := ih G' hcount'
    exact ⟨G₁, hstep.trans hEq', hZ'⟩

/-- A spider `ν` is an *unfused non-Clifford `Z`-leaf* if it is a 1-legged non-Clifford `Z`-spider
whose unique incident wire is internal (neither input nor output) and connects to a Clifford
spider. -/
def IsUnfusedLeaf (D : ZXDiagram.{u} n m) (ν : D.Node) : Prop :=
  D.nodeType ν = .Z ∧ ¬ IsCliffordPhase (D.phase ν) ∧
    ∃ e : D.Wire, D.adjWires ν = {e} ∧ e ∉ D.inputSet ∧ e ∉ D.outputSet ∧
      ∃ νc : D.Node, D.adj νc e ∧ νc ≠ ν ∧ D.IsSpider νc ∧ IsCliffordPhase (D.phase νc)

/-- **Step 2**: every ZX-diagram whose non-Clifford spiders are all `Z`-spiders is
Clifford-equivalent (via `(sp)`) to one in which every non-Clifford spider is an `IsUnfusedLeaf`. -/
theorem unfuseAllNonCliffordZ (D : ZXDiagram.{u} n m)
    (hZ : ∀ ν, D.IsNonCliffordSpider ν → D.nodeType ν = .Z) :
    ∃ D₁ : ZXDiagram.{u} n m,
      D.CliffordEquiv D₁ ∧ ∀ ν, D₁.IsNonCliffordSpider ν → D₁.IsUnfusedLeaf ν := by
  classical
  let countBad (G : ZXDiagram.{u} n m) : ℕ :=
    (Finset.univ.filter fun ν : G.Node ↦ G.IsNonCliffordSpider ν ∧ ¬ G.IsUnfusedLeaf ν).card
  suffices hall : ∀ k : ℕ, ∀ G : ZXDiagram.{u} n m,
      (∀ ν, G.IsNonCliffordSpider ν → G.nodeType ν = .Z) → countBad G = k →
      ∃ G₁ : ZXDiagram.{u} n m,
        G.CliffordEquiv G₁ ∧ ∀ ν, G₁.IsNonCliffordSpider ν → G₁.IsUnfusedLeaf ν from
    hall (countBad D) D hZ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro G hZG hk
    by_cases hk0 : k = 0
    · refine ⟨G, CliffordEquiv.refl G, fun ν hnc ↦ ?_⟩
      by_contra hbad
      have hmem : ν ∈ Finset.univ.filter (fun ν : G.Node ↦
          G.IsNonCliffordSpider ν ∧ ¬ G.IsUnfusedLeaf ν) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnc, hbad⟩
      have hpos := Finset.card_pos.mpr ⟨ν, hmem⟩
      dsimp only [countBad] at hk; omega
    · have hpos : 0 < countBad G := by omega
      obtain ⟨ν₀, hν₀⟩ := Finset.card_pos.mp hpos
      obtain ⟨hnc₀, _⟩ := (Finset.mem_filter.mp hν₀).2
      have hZ₀ : G.nodeType ν₀ = .Z := hZG ν₀ hnc₀
      have hncPh₀ : ¬ IsCliffordPhase (G.phase ν₀) := ((G.isNonCliffordSpider_iff ν₀).mp hnc₀).2
      obtain ⟨p, q, C, P₁, hhole, hν₀Eq, hwireC_inj⟩ :=
        exists_exciseSpider ν₀ .Z hZ₀ (0 + G.phase ν₀) (zero_add _).symm
      let B : ZXDiagram.{u} p q := (spiderPairDiagram .Z p q 0 0 1 0 (G.phase ν₀)).ulift.{0, u}
      have hsubB : ∀ (i : Fin p) (j : Fin q), B.inputs i ≠ B.outputs j := fun i j hEq ↦
        Sum.inl_ne_inr (congrArg ULift.down hEq)
      have hcond : DisjointGlueCond C B := ⟨hhole, hsubB⟩
      let G' := plugDisjoint C B hcond
      let P₂ := plugDisjoint_plugData C B hcond
      have hwireC2_inj : Function.Injective P₂.wireC := P₂.wireC_injective hsubB
      have hstep : G.CliffordEquiv G' :=
        CliffordEquiv.of_extRule (ExtCliffordRule.symm (ExtCliffordRule.sp
          (p₁ := p) (q₁ := q) (p₂ := 0) (q₂ := 0) (k := 1) (by decide : 0 < 1) .Z
          0 (G.phase ν₀) (.inl isCliffordPhase_zero) C P₂ P₁))
      have hZG' : ∀ ν, G'.IsNonCliffordSpider ν → G'.nodeType ν = .Z := by
        intro ν hnc
        cases hs : P₂.nodeEquiv.symm ν with
        | inl c =>
          have hν : ν = P₂.nodeEquiv (.inl c) := by rw [← hs, Equiv.apply_symm_apply]
          rw [hν, P₂.nodeType_inl]
          have hncG : G.IsNonCliffordSpider (P₁.nodeEquiv (.inl c)) := by
            rw [G.isNonCliffordSpider_iff, G.isSpider_iff, P₁.nodeType_inl, P₁.phase_inl]
            rw [hν, G'.isNonCliffordSpider_iff, G'.isSpider_iff, P₂.nodeType_inl,
              P₂.phase_inl] at hnc
            exact hnc
          have := hZG _ hncG; rwa [P₁.nodeType_inl] at this
        | inr νB =>
          have hν : ν = P₂.nodeEquiv (.inr νB) := by rw [← hs, Equiv.apply_symm_apply]
          rw [hν, P₂.nodeType_inr]; rfl
      let νF : B.Node := ⟨false⟩
      let νT : B.Node := ⟨true⟩
      have hB_cases : ∀ νB : B.Node, νB = νF ∨ νB = νT := fun ⟨b⟩ ↦ by
        cases b
        · exact .inl rfl
        · exact .inr rfl
      have hleaf_true : G'.IsUnfusedLeaf (P₂.nodeEquiv (.inr νT)) := by
        let wIntB : B.Wire := ⟨.inr (.inr 0)⟩
        let e' : G'.Wire := P₂.wireA wIntB
        have hwInt_notI : wIntB ∉ B.inputSet := by
          rw [B.mem_inputSet_iff]; rintro ⟨i, hi⟩
          exact Sum.inl_ne_inr (congrArg ULift.down hi)
        have hwInt_notO : wIntB ∉ B.outputSet := by
          rw [B.mem_outputSet_iff]; rintro ⟨j, hj⟩
          exact Sum.inl_ne_inr (Sum.inr.inj (congrArg ULift.down hj))
        have he'_notI : e' ∉ G'.inputSet := by
          rw [G'.mem_inputSet_iff]; rintro ⟨i, hi⟩
          exact P₂.wireA_not_mem_range_wireC hwInt_notI hwInt_notO (C.inputs (Fin.castAdd q i))
            (by rw [P₂.ext_in]; exact hi.symm)
        have he'_notO : e' ∉ G'.outputSet := by
          rw [G'.mem_outputSet_iff]; rintro ⟨j, hj⟩
          exact P₂.wireA_not_mem_range_wireC hwInt_notI hwInt_notO (C.outputs (Fin.castAdd p j))
            (by rw [P₂.ext_out]; exact hj.symm)
        have hadjB_true : B.adjWires νT = {wIntB} := by
          ext w; rw [B.mem_adjWires_iff νT w, Finset.mem_singleton]
          rcases w with ⟨s⟩
          cases s with
          | inl s1 =>
            cases s1 with
            | inl _ =>
              change False ↔ _
              exact ⟨False.elim, fun h ↦ by cases (congrArg ULift.down h)⟩
            | inr i => exact i.elim0
          | inr s1 =>
            cases s1 with
            | inl s2 =>
              cases s2 with
              | inl _ =>
                change False ↔ _
                exact ⟨False.elim, fun h ↦ by cases (Sum.inr.inj (congrArg ULift.down h))⟩
              | inr j => exact j.elim0
            | inr r =>
              have hr : r = 0 := Subsingleton.elim r 0
              subst hr
              change True ↔ _
              exact ⟨fun _ ↦ rfl, fun _ ↦ trivial⟩
        have hadjG'_true : G'.adjWires (P₂.nodeEquiv (.inr νT)) = {e'} := by
          ext w; rw [Finset.mem_singleton]
          constructor
          · intro hw
            obtain ⟨wB, hwB, rfl⟩ := (P₂.adj_inr_bij νT).2.2 (Finset.mem_coe.mpr hw)
            have hwB' : wB = wIntB := by
              have := Finset.mem_coe.mp hwB; rw [hadjB_true, Finset.mem_singleton] at this
              exact this
            rw [hwB']
          · rintro rfl
            exact Finset.mem_coe.mp ((P₂.adj_inr_bij νT).1
              (Finset.mem_coe.mpr (by rw [hadjB_true]; exact Finset.mem_singleton_self _)))
        have hadjG'_false : G'.adj (P₂.nodeEquiv (.inr νF)) e' := by
          have hm : wIntB ∈ B.adjWires νF := (B.mem_adjWires_iff νF wIntB).mpr trivial
          exact (G'.mem_adjWires_iff _ _).mp
            (Finset.mem_coe.mp ((P₂.adj_inr_bij νF).1 (Finset.mem_coe.mpr hm)))
        have htyT : G'.nodeType (P₂.nodeEquiv (.inr νT)) = .Z := P₂.nodeType_inr νT
        have hphT : G'.phase (P₂.nodeEquiv (.inr νT)) = G.phase ν₀ := P₂.phase_inr νT
        have htyF : G'.nodeType (P₂.nodeEquiv (.inr νF)) = .Z := P₂.nodeType_inr νF
        have hphF : G'.phase (P₂.nodeEquiv (.inr νF)) = 0 := P₂.phase_inr νF
        refine ⟨htyT, hphT ▸ hncPh₀, e', hadjG'_true, he'_notI, he'_notO,
          P₂.nodeEquiv (.inr νF), hadjG'_false,
          (fun h ↦ by
            have := ULift.up.inj (Sum.inr.inj (P₂.nodeEquiv.injective h))
            exact Bool.false_ne_true this),
          (G'.isSpider_iff _).mpr (.inl htyF), hphF ▸ isCliffordPhase_zero⟩
      have hleaf_imp : ∀ c : C.Node,
          G.IsUnfusedLeaf (P₁.nodeEquiv (.inl c)) → G'.IsUnfusedLeaf (P₂.nodeEquiv (.inl c)) := by
        rintro c ⟨hZc, hncC, e, he_adj, he_nI, he_nO, νc, hνc_adj, hνc_ne, hνc_sp, hνc_cl⟩
        have hνc_ne0 : νc ≠ ν₀ := fun h ↦ by subst h; exact hncPh₀ hνc_cl
        obtain ⟨c₂, hc₂⟩ : ∃ c₂ : C.Node, νc = P₁.nodeEquiv (.inl c₂) := by
          cases hs : P₁.nodeEquiv.symm νc with
          | inl c₂ => exact ⟨c₂, by rw [← hs, Equiv.apply_symm_apply]⟩
          | inr u =>
            rcases u with ⟨⟨⟩⟩
            have h1 : νc = ν₀ := (P₁.nodeEquiv.apply_symm_apply νc).symm.trans (by
              rw [hs]; exact hν₀Eq)
            exact (hνc_ne0 h1).elim
        obtain ⟨wC, hwC_mem, hwC_eq⟩ := (P₁.adj_inl_bij c).2.2
          (Finset.mem_coe.mpr (by rw [he_adj]; exact Finset.mem_singleton_self _))
        have hwC_adj : C.adjWires c = {wC} := by
          ext w; rw [Finset.mem_singleton]
          constructor
          · intro hw
            have hm := Finset.mem_coe.mp ((P₁.adj_inl_bij c).1 (Finset.mem_coe.mpr hw))
            rw [he_adj, Finset.mem_singleton] at hm
            exact hwireC_inj (hm.trans hwC_eq.symm)
          · rintro rfl; exact Finset.mem_coe.mp hwC_mem
        have hc₂_adj : C.adj c₂ wC := by
          rw [hc₂] at hνc_adj
          obtain ⟨wC', hwC'_mem, hwC'_eq⟩ :=
            (P₁.adj_inl_bij c₂).2.2 (Finset.mem_coe.mpr ((G.mem_adjWires_iff _ _).mpr hνc_adj))
          have hEq : wC' = wC := hwireC_inj (hwC'_eq.trans hwC_eq.symm)
          rw [← hEq]; exact (C.mem_adjWires_iff _ _).mp (Finset.mem_coe.mp hwC'_mem)
        have he'_adj : G'.adjWires (P₂.nodeEquiv (.inl c)) = {P₂.wireC wC} := by
          ext w; rw [Finset.mem_singleton]
          constructor
          · intro hw
            obtain ⟨w', hw', rfl⟩ := (P₂.adj_inl_bij c).2.2 (Finset.mem_coe.mpr hw)
            have hw'Eq : w' = wC := by
              have := Finset.mem_coe.mp hw'; rw [hwC_adj, Finset.mem_singleton] at this
              exact this
            rw [hw'Eq]
          · rintro rfl; exact Finset.mem_coe.mp ((P₂.adj_inl_bij c).1 hwC_mem)
        have he'_nI : P₂.wireC wC ∉ G'.inputSet := by
          rw [G'.mem_inputSet_iff]; rintro ⟨i, hi⟩
          have hEq : wC = C.inputs (Fin.castAdd q i) :=
            hwireC2_inj (hi.symm.trans (P₂.ext_in i).symm)
          apply he_nI
          rw [G.mem_inputSet_iff]
          exact ⟨i, by rw [← P₁.ext_in i, ← hEq, hwC_eq]⟩
        have he'_nO : P₂.wireC wC ∉ G'.outputSet := by
          rw [G'.mem_outputSet_iff]; rintro ⟨j, hj⟩
          have hEq : wC = C.outputs (Fin.castAdd p j) :=
            hwireC2_inj (hj.symm.trans (P₂.ext_out j).symm)
          apply he_nO
          rw [G.mem_outputSet_iff]
          exact ⟨j, by rw [← P₁.ext_out j, ← hEq, hwC_eq]⟩
        refine ⟨(by rw [P₂.nodeType_inl]; rwa [P₁.nodeType_inl] at hZc),
          (by rw [P₂.phase_inl]; rwa [P₁.phase_inl] at hncC),
          P₂.wireC wC, he'_adj, he'_nI, he'_nO, P₂.nodeEquiv (.inl c₂),
          (G'.mem_adjWires_iff _ _).mp
            (Finset.mem_coe.mp ((P₂.adj_inl_bij c₂).1 (Finset.mem_coe.mpr
              ((C.mem_adjWires_iff _ _).mpr hc₂_adj)))),
          (fun h ↦ hνc_ne (by rw [hc₂, Sum.inl.inj (P₂.nodeEquiv.injective h)])),
          (by
            rw [G'.isSpider_iff, P₂.nodeType_inl]
            rw [hc₂, G.isSpider_iff, P₁.nodeType_inl] at hνc_sp; exact hνc_sp),
          (by rw [P₂.phase_inl]; rw [hc₂, P₁.phase_inl] at hνc_cl; exact hνc_cl)⟩
      have hlt : countBad G' < k := by
        dsimp only [countBad] at hk ⊢
        let mapF : G'.Node → G.Node := fun z ↦
          match P₂.nodeEquiv.symm z with
          | .inl c => P₁.nodeEquiv (.inl c)
          | .inr _ => ν₀
        have hle : (Finset.univ.filter fun ν : G'.Node ↦
              G'.IsNonCliffordSpider ν ∧ ¬ G'.IsUnfusedLeaf ν).card ≤
            ((Finset.univ.filter fun ν : G.Node ↦
              G.IsNonCliffordSpider ν ∧ ¬ G.IsUnfusedLeaf ν).erase ν₀).card := by
          refine Finset.card_le_card_of_injOn mapF ?_ ?_
          · intro z hz
            obtain ⟨hncZ, hbadZ⟩ := (Finset.mem_filter.mp hz).2
            cases hs : P₂.nodeEquiv.symm z with
            | inr νB =>
              have hzEq : z = P₂.nodeEquiv (.inr νB) := by rw [← hs, Equiv.apply_symm_apply]
              rcases hB_cases νB with rfl | rfl
              · rw [hzEq, G'.isNonCliffordSpider_iff, P₂.phase_inr νF] at hncZ
                exact (hncZ.2 isCliffordPhase_zero).elim
              · rw [hzEq] at hbadZ; exact (hbadZ hleaf_true).elim
            | inl c =>
              have hzEq : z = P₂.nodeEquiv (.inl c) := by rw [← hs, Equiv.apply_symm_apply]
              have hne : P₁.nodeEquiv (.inl c) ≠ ν₀ := fun hEq ↦ by
                have h1 := hEq.trans hν₀Eq.symm
                nomatch P₁.nodeEquiv.injective h1
              simp only [mapF, hs, Finset.mem_coe, Finset.mem_erase, Finset.mem_filter,
                Finset.mem_univ, true_and]
              refine ⟨hne, ?_, fun hL ↦ hbadZ (hzEq ▸ hleaf_imp c hL)⟩
              rw [G.isNonCliffordSpider_iff, G.isSpider_iff, P₁.nodeType_inl, P₁.phase_inl]
              rw [hzEq, G'.isNonCliffordSpider_iff, G'.isSpider_iff, P₂.nodeType_inl,
                P₂.phase_inl] at hncZ
              exact hncZ
          · intro z₁ hz₁ z₂ hz₂ hEq
            obtain ⟨hnc1, hbad1⟩ := (Finset.mem_filter.mp hz₁).2
            obtain ⟨hnc2, hbad2⟩ := (Finset.mem_filter.mp hz₂).2
            cases hs1 : P₂.nodeEquiv.symm z₁ with
            | inr νB =>
              have hzEq : z₁ = P₂.nodeEquiv (.inr νB) := by rw [← hs1, Equiv.apply_symm_apply]
              rcases hB_cases νB with rfl | rfl
              · rw [hzEq, G'.isNonCliffordSpider_iff, P₂.phase_inr νF] at hnc1
                exact (hnc1.2 isCliffordPhase_zero).elim
              · rw [hzEq] at hbad1; exact (hbad1 hleaf_true).elim
            | inl c₁ =>
              cases hs2 : P₂.nodeEquiv.symm z₂ with
              | inr νB =>
                have hzEq : z₂ = P₂.nodeEquiv (.inr νB) := by rw [← hs2, Equiv.apply_symm_apply]
                rcases hB_cases νB with rfl | rfl
                · rw [hzEq, G'.isNonCliffordSpider_iff, P₂.phase_inr νF] at hnc2
                  exact (hnc2.2 isCliffordPhase_zero).elim
                · rw [hzEq] at hbad2; exact (hbad2 hleaf_true).elim
              | inl c₂ =>
                simp only [mapF, hs1, hs2] at hEq
                have hc := Sum.inl.inj (P₁.nodeEquiv.injective hEq)
                apply P₂.nodeEquiv.symm.injective
                rw [hs1, hs2, hc]
        rw [Finset.card_erase_of_mem hν₀, hk] at hle; omega
      obtain ⟨G₁, hEq', hLeaf'⟩ := ih (countBad G') hlt G' hZG' rfl
      exact ⟨G₁, hstep.trans hEq', hLeaf'⟩

/-! ### 2. Pure-leaf context `leafContext` and Step 3 (`decomposeUnfusedDiagram`) -/

/-- Input wire map of `leafContext n m k`. -/
@[expose]
def leafContextIn (n m k : ℕ) (s : Fin (n + (m + k))) : Fin n ⊕ Fin m ⊕ Fin k :=
  match finSumFinEquiv.symm s with
  | .inl i => .inl i
  | .inr jk =>
    match finSumFinEquiv.symm jk with
    | .inl j => .inr (.inl j)
    | .inr r => .inr (.inr r)

/-- Output wire map of `leafContext n m k`. -/
@[expose]
def leafContextOut (n m k : ℕ) (s : Fin (m + n)) : Fin n ⊕ Fin m ⊕ Fin k :=
  match finSumFinEquiv.symm s with
  | .inl j => .inr (.inl j)
  | .inr i => .inl i

theorem leafContextIn_injective (n m k : ℕ) : Function.Injective (leafContextIn n m k) := by
  intro s₁ s₂ hEq
  dsimp only [leafContextIn] at hEq
  apply finSumFinEquiv.symm.injective
  cases h1 : finSumFinEquiv.symm s₁ with
  | inl i₁ =>
    cases h2 : finSumFinEquiv.symm s₂ with
    | inl i₂ => rw [h1, h2] at hEq; exact congrArg Sum.inl (Sum.inl.inj hEq)
    | inr jk₂ =>
      rw [h1, h2] at hEq; dsimp only at hEq
      cases h2' : finSumFinEquiv.symm jk₂ with
      | inl _ => rw [h2'] at hEq; nomatch hEq
      | inr _ => rw [h2'] at hEq; nomatch hEq
  | inr jk₁ =>
    cases h2 : finSumFinEquiv.symm s₂ with
    | inl i₂ =>
      rw [h1, h2] at hEq; dsimp only at hEq
      cases h1' : finSumFinEquiv.symm jk₁ with
      | inl _ => rw [h1'] at hEq; nomatch hEq
      | inr _ => rw [h1'] at hEq; nomatch hEq
    | inr jk₂ =>
      rw [h1, h2] at hEq; dsimp only at hEq
      refine congrArg Sum.inr (finSumFinEquiv.symm.injective ?_)
      cases h1' : finSumFinEquiv.symm jk₁ with
      | inl j₁ =>
        cases h2' : finSumFinEquiv.symm jk₂ with
        | inl j₂ => rw [h1', h2'] at hEq; exact congrArg Sum.inl (Sum.inl.inj (Sum.inr.inj hEq))
        | inr r₂ => rw [h1', h2'] at hEq; nomatch Sum.inr.inj hEq
      | inr r₁ =>
        cases h2' : finSumFinEquiv.symm jk₂ with
        | inl j₂ => rw [h1', h2'] at hEq; nomatch Sum.inr.inj hEq
        | inr r₂ => rw [h1', h2'] at hEq; exact congrArg Sum.inr (Sum.inr.inj (Sum.inr.inj hEq))

theorem leafContextOut_injective (n m k : ℕ) : Function.Injective (leafContextOut n m k) := by
  intro s₁ s₂ hEq
  dsimp only [leafContextOut] at hEq
  apply finSumFinEquiv.symm.injective
  cases h1 : finSumFinEquiv.symm s₁ with
  | inl j₁ =>
    cases h2 : finSumFinEquiv.symm s₂ with
    | inl j₂ => rw [h1, h2] at hEq; exact congrArg Sum.inl (Sum.inl.inj (Sum.inr.inj hEq))
    | inr i₂ => rw [h1, h2] at hEq; nomatch hEq
  | inr i₁ =>
    cases h2 : finSumFinEquiv.symm s₂ with
    | inl j₂ => rw [h1, h2] at hEq; nomatch hEq
    | inr i₂ => rw [h1, h2] at hEq; exact congrArg Sum.inr (Sum.inl.inj hEq)

/-- The pure-leaf context `leafContext n m k αs : ZXDiagram.{0} (n + (m + k)) (m + n)`:
`n` input pass-through wires, `m` output pass-through wires, and `k` 1-legged `Z(αs r)` leaves
attached to hole outputs `n + m, ..., n + m + k - 1`. -/
@[expose]
def leafContext (n m k : ℕ) (αs : Fin k → ℝ) : ZXDiagram.{0} (n + (m + k)) (m + n) :=
  let embIn : Fin (n + (m + k)) ↪ Fin n ⊕ Fin m ⊕ Fin k :=
    ⟨leafContextIn n m k, leafContextIn_injective n m k⟩
  let embOut : Fin (m + n) ↪ Fin n ⊕ Fin m ⊕ Fin k :=
    ⟨leafContextOut n m k, leafContextOut_injective n m k⟩
  { Node := Fin k
    Wire := Fin n ⊕ Fin m ⊕ Fin k
    adj := fun r w ↦ w = .inr (.inr r)
    nodeType := fun _ ↦ .Z
    phase := αs
    inputs := embIn
    outputs := embOut
    scalar := 1
    phase_H := fun _ h ↦ nomatch h
    card_adj_H := fun _ h ↦ nomatch h
    wire_endpoints := fun w ↦ by
      classical
      cases w with
      | inl i =>
        have h0 : (Finset.univ.filter fun r : Fin k ↦ (Sum.inl i : Fin n ⊕ Fin m ⊕ Fin k) =
            .inr (.inr r)).card = 0 := by simp
        have hI : (Sum.inl i : Fin n ⊕ Fin m ⊕ Fin k) ∈ Set.range embIn :=
          ⟨finSumFinEquiv (.inl i), by simp [embIn, leafContextIn]⟩
        have hO : (Sum.inl i : Fin n ⊕ Fin m ⊕ Fin k) ∈ Set.range embOut :=
          ⟨finSumFinEquiv (.inr i), by simp [embOut, leafContextOut]⟩
        simp only [h0, hI, hO, ↓reduceIte]
      | inr s =>
        cases s with
        | inl j =>
          have h0 : (Finset.univ.filter fun r : Fin k ↦ (Sum.inr (.inl j) : Fin n ⊕ Fin m ⊕ Fin k) =
              .inr (.inr r)).card = 0 := by simp
          have hI : (Sum.inr (.inl j) : Fin n ⊕ Fin m ⊕ Fin k) ∈ Set.range embIn :=
            ⟨finSumFinEquiv (.inr (finSumFinEquiv (.inl j))), by simp [embIn, leafContextIn]⟩
          have hO : (Sum.inr (.inl j) : Fin n ⊕ Fin m ⊕ Fin k) ∈ Set.range embOut :=
            ⟨finSumFinEquiv (.inl j), by simp [embOut, leafContextOut]⟩
          simp only [h0, hI, hO, ↓reduceIte]
        | inr r =>
          have h1 : (Finset.univ.filter fun r' : Fin k ↦
              (Sum.inr (.inr r) : Fin n ⊕ Fin m ⊕ Fin k) = .inr (.inr r')).card = 1 :=
            Finset.card_eq_one.mpr ⟨r, by ext r'; simp [eq_comm]⟩
          have hI : (Sum.inr (.inr r) : Fin n ⊕ Fin m ⊕ Fin k) ∈ Set.range embIn :=
            ⟨finSumFinEquiv (.inr (finSumFinEquiv (.inr r))), by simp [embIn, leafContextIn]⟩
          have hnotO : (Sum.inr (.inr r) : Fin n ⊕ Fin m ⊕ Fin k) ∉ Set.range embOut := by
            rintro ⟨s, hs⟩
            change leafContextOut n m k s = Sum.inr (.inr r) at hs
            dsimp only [leafContextOut] at hs
            cases h : finSumFinEquiv.symm s with
            | inl _ => rw [h] at hs; nomatch hs
            | inr _ => rw [h] at hs; nomatch hs
          simp only [h1, hI, hnotO, ↓reduceIte] }

/-- Evaluation of `leafContext.inputs` on external input `i`. -/
theorem leafContext_inputs_in (k : ℕ) (αs : Fin k → ℝ) (i : Fin n) :
    (leafContext n m k αs).inputs (Fin.castAdd (m + k) i) = .inl i := by
  change leafContextIn n m k (Fin.castAdd (m + k) i) = _
  rw [leafContextIn, ← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]

/-- Evaluation of `leafContext.inputs` on hole output `j : Fin m`. -/
theorem leafContext_inputs_out (k : ℕ) (αs : Fin k → ℝ) (j : Fin m) :
    (leafContext n m k αs).inputs (Fin.natAdd n (Fin.castAdd k j)) = .inr (.inl j) := by
  change leafContextIn n m k (Fin.natAdd n (Fin.castAdd k j)) = _
  rw [leafContextIn, ← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]
  dsimp only
  rw [← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]

/-- Evaluation of `leafContext.inputs` on hole output `m + r` (`r : Fin k`). -/
theorem leafContext_inputs_leaf (k : ℕ) (αs : Fin k → ℝ) (r : Fin k) :
    (leafContext n m k αs).inputs (Fin.natAdd n (Fin.natAdd m r)) = .inr (.inr r) := by
  change leafContextIn n m k (Fin.natAdd n (Fin.natAdd m r)) = _
  rw [leafContextIn, ← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]
  dsimp only
  rw [← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]

/-- Evaluation of `leafContext.outputs` on external output `j`. -/
theorem leafContext_outputs_out (k : ℕ) (αs : Fin k → ℝ) (j : Fin m) :
    (leafContext n m k αs).outputs (Fin.castAdd n j) = .inr (.inl j) := by
  change leafContextOut n m k (Fin.castAdd n j) = _
  rw [leafContextOut, ← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]

/-- Evaluation of `leafContext.outputs` on hole input `i`. -/
theorem leafContext_outputs_in (k : ℕ) (αs : Fin k → ℝ) (i : Fin n) :
    (leafContext n m k αs).outputs (Fin.natAdd m i) = .inl i := by
  change leafContextOut n m k (Fin.natAdd m i) = _
  rw [leafContextOut, ← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]

/-- Hole outputs and hole inputs of `(leafContext n m k αs).ulift` are disjoint. -/
theorem leafContext_hole_disj (k : ℕ) (αs : Fin k → ℝ) (i : Fin n) (j : Fin (m + k)) :
    (leafContext n m k αs).ulift.{0, u}.outputs (Fin.natAdd m i) ≠
      (leafContext n m k αs).ulift.{0, u}.inputs (Fin.natAdd n j) := by
  intro hEq
  have h : (leafContext n m k αs).outputs (Fin.natAdd m i) =
      (leafContext n m k αs).inputs (Fin.natAdd n j) := congrArg ULift.down hEq
  rw [leafContext_outputs_in] at h
  cases hj : finSumFinEquiv.symm j with
  | inl j' =>
    have hjEq : j = Fin.castAdd k j' := by
      rw [← finSumFinEquiv_apply_left, ← hj, Equiv.apply_symm_apply]
    rw [hjEq, leafContext_inputs_out] at h; nomatch h
  | inr r =>
    have hjEq : j = Fin.natAdd m r := by
      rw [← finSumFinEquiv_apply_right, ← hj, Equiv.apply_symm_apply]
    rw [hjEq, leafContext_inputs_leaf] at h; nomatch h

/-- **Step 3**: any diagram whose non-Clifford spiders are all `IsUnfusedLeaf` decomposes via
`PlugData` into `(leafContext n m k αs).ulift` plugged onto a Clifford diagram
`C_Cl : ZXDiagram n (m + k)`. -/
theorem decomposeUnfusedDiagram (D : ZXDiagram.{u} n m)
    (hLeaf : ∀ ν, D.IsNonCliffordSpider ν → D.IsUnfusedLeaf ν) :
    ∃ (k : ℕ) (αs : Fin k → ℝ) (C_Cl : ZXDiagram.{u} n (m + k)),
      (∀ r : Fin k, ¬ IsCliffordPhase (αs r)) ∧
      C_Cl.IsClifford ∧
      Nonempty (PlugData D (leafContext n m k αs).ulift.{0, u} C_Cl) := by
  classical
  let NC : Finset D.Node := Finset.univ.filter fun ν ↦ D.IsNonCliffordSpider ν
  let eNC : Fin NC.card ≃ {ν : D.Node // ν ∈ NC} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe NC)).symm
  have hnc_r : ∀ r : Fin NC.card, D.IsNonCliffordSpider (eNC r).1 := fun r ↦
    (Finset.mem_filter.mp (eNC r).2).2
  let αs : Fin NC.card → ℝ := fun r ↦ D.phase (eNC r).1
  have hα_nc : ∀ r : Fin NC.card, ¬ IsCliffordPhase (αs r) := fun r ↦
    ((D.isNonCliffordSpider_iff _).mp (hnc_r r)).2
  have hex_wire : ∀ r : Fin NC.card, ∃ e : D.Wire, D.adjWires (eNC r).1 = {e} ∧
      e ∉ D.inputSet ∧ e ∉ D.outputSet ∧
      ∃ νc : D.Node, D.adj νc e ∧ νc ≠ (eNC r).1 ∧ D.IsSpider νc ∧ IsCliffordPhase (D.phase νc) :=
    fun r ↦ (hLeaf _ (hnc_r r)).2.2
  choose leg hleg_adj hleg_nI hleg_nO legC hlegC_adj hlegC_ne hlegC_sp hlegC_cl using hex_wire
  have hleg_adj_self : ∀ r : Fin NC.card, D.adj (eNC r).1 (leg r) := fun r ↦
    (D.mem_adjWires_iff _ _).mp (by rw [hleg_adj r]; exact Finset.mem_singleton_self _)
  have hleg_nodes : ∀ r : Fin NC.card, D.adjNodes (leg r) = {(eNC r).1, legC r} := by
    intro r
    have hsub : {(eNC r).1, legC r} ⊆ D.adjNodes (leg r) := by
      intro ν hν
      rw [Finset.mem_insert, Finset.mem_singleton] at hν
      rw [D.mem_adjNodes_iff]
      rcases hν with rfl | rfl
      · exact hleg_adj_self r
      · exact hlegC_adj r
    have hcard2 : (D.adjNodes (leg r)).card = 2 := by
      have hw := D.wire_endpoints (leg r)
      have hI : leg r ∉ Set.range D.inputs := fun ⟨i, hi⟩ ↦
        hleg_nI r ((D.mem_inputSet_iff _).mpr ⟨i, hi⟩)
      have hO : leg r ∉ Set.range D.outputs := fun ⟨j, hj⟩ ↦
        hleg_nO r ((D.mem_outputSet_iff _).mpr ⟨j, hj⟩)
      simp only [hI, hO, ↓reduceIte, add_zero] at hw
      have hEq : D.adjNodes (leg r) = Finset.univ.filter fun ν : D.Node ↦ D.adj ν (leg r) := by
        ext ν; simp [D.mem_adjNodes_iff]
      rw [hEq]; exact hw
    have hcardPair : ({(eNC r).1, legC r} : Finset D.Node).card = 2 :=
      Finset.card_pair (Ne.symm (hlegC_ne r))
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard2, hcardPair])).symm
  have hleg_inj : Function.Injective leg := by
    intro r₁ r₂ hEq
    have hmem : (eNC r₂).1 ∈ D.adjNodes (leg r₁) := by
      rw [D.mem_adjNodes_iff, hEq]; exact hleg_adj_self r₂
    rw [hleg_nodes r₁, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact eNC.injective (Subtype.ext h1.symm)
    · exact (hα_nc r₂ (by dsimp only [αs]; rw [h2]; exact hlegC_cl r₁)).elim
  let fOut : Fin (m + NC.card) → D.Wire := fun s ↦ (finSumFinEquiv.symm s).elim D.outputs leg
  have hfOut_inj : Function.Injective fOut := by
    intro s₁ s₂ hEq
    dsimp only [fOut] at hEq
    apply finSumFinEquiv.symm.injective
    cases h1 : finSumFinEquiv.symm s₁ with
    | inl j₁ =>
      cases h2 : finSumFinEquiv.symm s₂ with
      | inl j₂ => rw [h1, h2] at hEq; exact congrArg Sum.inl (D.outputs.injective hEq)
      | inr r₂ =>
        rw [h1, h2] at hEq
        exact (hleg_nO r₂ ((D.mem_outputSet_iff _).mpr ⟨j₁, hEq⟩)).elim
    | inr r₁ =>
      cases h2 : finSumFinEquiv.symm s₂ with
      | inl j₂ =>
        rw [h1, h2] at hEq
        exact (hleg_nO r₁ ((D.mem_outputSet_iff _).mpr ⟨j₂, hEq.symm⟩)).elim
      | inr r₂ => rw [h1, h2] at hEq; exact congrArg Sum.inr (hleg_inj hEq)
  have hfOut_cast : ∀ j : Fin m, fOut (Fin.castAdd NC.card j) = D.outputs j := fun j ↦ by
    simp [fOut, ← finSumFinEquiv_apply_left]
  have hfOut_nat : ∀ r : Fin NC.card, fOut (Fin.natAdd m r) = leg r := fun r ↦ by
    simp [fOut, ← finSumFinEquiv_apply_right]
  let C_Cl : ZXDiagram.{u} n (m + NC.card) :=
    { Node := {ν : D.Node // ¬ D.IsNonCliffordSpider ν}
      Wire := D.Wire
      fintypeNode := inferInstance
      decEqNode := inferInstance
      fintypeWire := D.fintypeWire
      decEqWire := D.decEqWire
      adj := fun ν w ↦ D.adj ν.1 w
      decAdj := fun ν w ↦ D.decAdj ν.1 w
      nodeType := fun ν ↦ D.nodeType ν.1
      phase := fun ν ↦ D.phase ν.1
      inputs := D.inputs
      outputs := ⟨fOut, hfOut_inj⟩
      scalar := D.scalar
      phase_H := fun ν h ↦ D.phase_H ν.1 h
      card_adj_H := fun ν h ↦ D.card_adj_H ν.1 h
      wire_endpoints := fun w ↦ by
        have hD := D.wire_endpoints w
        by_cases hLeg : ∃ r : Fin NC.card, w = leg r
        · obtain ⟨r, rfl⟩ := hLeg
          have hnotI : leg r ∉ Set.range D.inputs := fun ⟨i, hi⟩ ↦
            hleg_nI r ((D.mem_inputSet_iff _).mpr ⟨i, hi⟩)
          have hO : leg r ∈ Set.range (⟨fOut, hfOut_inj⟩ : Fin (m + NC.card) ↪ D.Wire) :=
            ⟨Fin.natAdd m r, hfOut_nat r⟩
          have hcard1 : (Finset.univ.filter fun ν : {ν : D.Node // ¬ D.IsNonCliffordSpider ν} ↦
              D.adj ν.1 (leg r)).card = 1 := by
            have hnotNC : ¬ D.IsNonCliffordSpider (legC r) := fun h ↦
              ((D.isNonCliffordSpider_iff _).mp h).2 (hlegC_cl r)
            refine Finset.card_eq_one.mpr ⟨⟨legC r, hnotNC⟩, ?_⟩
            ext ν
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · intro hadj
              have hm : ν.1 ∈ D.adjNodes (leg r) := (D.mem_adjNodes_iff _ _).mpr hadj
              rw [hleg_nodes r, Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h1 | h2
              · exact (ν.2 (h1 ▸ hnc_r r)).elim
              · exact Subtype.ext h2
            · rintro rfl; exact hlegC_adj r
          simp only [hcard1, hnotI, hO, ↓reduceIte]
        · have hnoNC : ∀ ν : D.Node, D.adj ν w → ¬ D.IsNonCliffordSpider ν := by
            intro ν hadj hnc
            have hmem : ν ∈ NC := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnc⟩
            let r := eNC.symm ⟨ν, hmem⟩
            have hrEq : (eNC r).1 = ν := congrArg Subtype.val (eNC.apply_symm_apply ⟨ν, hmem⟩)
            have hw : w ∈ D.adjWires (eNC r).1 := by
              rw [hrEq]; exact (D.mem_adjWires_iff _ _).mpr hadj
            rw [hleg_adj r, Finset.mem_singleton] at hw
            exact hLeg ⟨r, hw⟩
          have hcardEq : (Finset.univ.filter fun ν : {ν : D.Node // ¬ D.IsNonCliffordSpider ν} ↦
              D.adj ν.1 w).card = (Finset.univ.filter fun ν : D.Node ↦ D.adj ν w).card :=
            Finset.card_bij (fun ν _ ↦ ν.1)
              (fun ν hν ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hν).2⟩)
              (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun ν hν ↦ ⟨⟨ν, hnoNC ν (Finset.mem_filter.mp hν).2⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hν).2⟩, rfl⟩)
          have hOutEq : (w ∈ Set.range (⟨fOut, hfOut_inj⟩ : Fin (m + NC.card) ↪ D.Wire)) ↔
              w ∈ Set.range D.outputs := by
            constructor
            · rintro ⟨s, rfl⟩
              change fOut s ∈ _
              cases hs : finSumFinEquiv.symm s with
              | inl j => exact ⟨j, by simp [fOut, hs]⟩
              | inr r => exact (hLeg ⟨r, by simp [fOut, hs]⟩).elim
            · rintro ⟨j, rfl⟩; exact ⟨Fin.castAdd NC.card j, hfOut_cast j⟩
          rw [hcardEq]; simp only [hOutEq]; exact hD }
  have hC_Cl : C_Cl.IsClifford := by
    rw [C_Cl.isClifford_iff]
    intro ν hsp
    by_contra hnc
    exact ν.2 ((D.isNonCliffordSpider_iff ν.1).mpr
      ⟨(D.isSpider_iff ν.1).mpr ((C_Cl.isSpider_iff ν).mp hsp), hnc⟩)
  let Lctx := (leafContext n m NC.card αs).ulift.{0, u}
  let nodeE : (Lctx.Node ⊕ C_Cl.Node) ≃ D.Node :=
    { toFun := Sum.elim (fun r ↦ (eNC r.down).1) Subtype.val
      invFun := fun ν ↦
        if h : D.IsNonCliffordSpider ν then
          .inl ⟨eNC.symm ⟨ν, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩⟩
        else .inr ⟨ν, h⟩
      left_inv := fun z ↦ by
        cases z with
        | inl r =>
          rcases r with ⟨r⟩
          dsimp only [Sum.elim]
          rw [dite_eq_left (hnc_r r)]
          exact congrArg Sum.inl (congrArg ULift.up (eNC.symm_apply_apply r))
        | inr ν => simp [ν.2]
      right_inv := fun ν ↦ by
        by_cases h : D.IsNonCliffordSpider ν
        · simp only [h, ↓reduceDIte]
          exact congrArg Subtype.val (eNC.apply_symm_apply _)
        · simp [h] }
  let wireC : Lctx.Wire → D.Wire := fun w ↦
    Sum.elim D.inputs (Sum.elim D.outputs leg) w.down
  let P : PlugData D Lctx C_Cl :=
    { nodeEquiv := nodeE
      nodeType_inl := fun r ↦ (hLeaf _ (hnc_r r.down)).1
      nodeType_inr := fun _ ↦ rfl
      phase_inl := fun _ ↦ rfl
      phase_inr := fun _ ↦ rfl
      wireC := wireC
      wireA := id
      match_in := fun i ↦ by
        change wireC ⟨(leafContext n m NC.card αs).outputs (Fin.natAdd m i)⟩ = D.inputs i
        rw [leafContext_outputs_in]; rfl
      match_out := fun jk ↦ by
        cases hjk : finSumFinEquiv.symm jk with
        | inl j =>
          have hjEq : jk = Fin.castAdd NC.card j := by
            rw [← finSumFinEquiv_apply_left, ← hjk, Equiv.apply_symm_apply]
          rw [hjEq]
          change wireC ⟨(leafContext n m NC.card αs).inputs (Fin.natAdd n (Fin.castAdd NC.card j))⟩
            = fOut (Fin.castAdd NC.card j)
          rw [leafContext_inputs_out, hfOut_cast]; rfl
        | inr r =>
          have hrEq : jk = Fin.natAdd m r := by
            rw [← finSumFinEquiv_apply_right, ← hjk, Equiv.apply_symm_apply]
          rw [hrEq]
          change wireC ⟨(leafContext n m NC.card αs).inputs (Fin.natAdd n (Fin.natAdd m r))⟩
            = fOut (Fin.natAdd m r)
          rw [leafContext_inputs_leaf, hfOut_nat]; rfl
      ext_in := fun i ↦ by
        change wireC ⟨(leafContext n m NC.card αs).inputs (Fin.castAdd (m + NC.card) i)⟩ =
          D.inputs i
        rw [leafContext_inputs_in]; rfl
      ext_out := fun j ↦ by
        change wireC ⟨(leafContext n m NC.card αs).outputs (Fin.castAdd n j)⟩ = D.outputs j
        rw [leafContext_outputs_out]; rfl
      wire_universal := fun {β} ↦ by
        refine ⟨?_, ?_⟩
        · intro f₁ f₂ hEq; exact congrArg (fun x ↦ x.1.2) hEq
        · rintro ⟨⟨fC, fA⟩, hIn, hOut⟩
          refine ⟨fA, Subtype.ext (Prod.ext ?_ rfl)⟩
          funext w
          rcases w with ⟨s⟩
          cases s with
          | inl i =>
            have h := hIn i
            change fC ⟨(leafContext n m NC.card αs).outputs (Fin.natAdd m i)⟩ = fA (D.inputs i) at h
            rw [leafContext_outputs_in] at h
            exact h.symm
          | inr s' =>
            cases s' with
            | inl j =>
              have h := hOut (Fin.castAdd NC.card j)
              change fC ⟨(leafContext n m NC.card αs).inputs
                  (Fin.natAdd n (Fin.castAdd NC.card j))⟩ = fA (fOut (Fin.castAdd NC.card j)) at h
              rw [leafContext_inputs_out, hfOut_cast] at h
              exact h.symm
            | inr r =>
              have h := hOut (Fin.natAdd m r)
              change fC ⟨(leafContext n m NC.card αs).inputs
                  (Fin.natAdd n (Fin.natAdd m r))⟩ = fA (fOut (Fin.natAdd m r)) at h
              rw [leafContext_inputs_leaf, hfOut_nat] at h
              exact h.symm
      adj_inl_bij := fun r ↦ by
        rcases r with ⟨r⟩
        let νr : Lctx.Node := ⟨r⟩
        let wr : Lctx.Wire := ⟨.inr (.inr r)⟩
        have hadjL : Lctx.adjWires νr = {wr} := by
          ext w; rw [Lctx.mem_adjWires_iff νr w, Finset.mem_singleton]
          rcases w with ⟨s⟩
          change (s = Sum.inr (.inr r)) ↔ (⟨s⟩ : ULift _) = ⟨Sum.inr (.inr r)⟩
          exact ⟨fun h ↦ congrArg ULift.up h, fun h ↦ congrArg ULift.down h⟩
        change Set.BijOn wireC (Lctx.adjWires νr : Set Lctx.Wire)
          (D.adjWires (eNC r).1 : Set D.Wire)
        rw [hadjL, hleg_adj r, Finset.coe_singleton, Finset.coe_singleton]
        exact ⟨fun w hw ↦ by rcases hw with rfl; exact Set.mem_singleton _,
          Set.injOn_singleton _ _, fun w hw ↦ by rcases hw with rfl; exact ⟨wr, rfl, rfl⟩⟩
      adj_inr_bij := fun ν ↦ by
        refine ⟨fun w hw ↦ ?_, Set.injOn_id _, fun w hw ↦ ?_⟩
        · exact Finset.mem_coe.mpr ((D.mem_adjWires_iff _ _).mpr ((C_Cl.mem_adjWires_iff ν w).mp
            (Finset.mem_coe.mp hw)))
        · exact ⟨w, Finset.mem_coe.mpr ((C_Cl.mem_adjWires_iff ν w).mpr
            ((D.mem_adjWires_iff _ _).mp (Finset.mem_coe.mp hw))), rfl⟩
      scalar_eq := (one_mul D.scalar).symm }
  exact ⟨NC.card, αs, C_Cl, hα_nc, hC_Cl, ⟨P⟩⟩

end ZXDiagram

end Papers.arxiv_2603_09580
