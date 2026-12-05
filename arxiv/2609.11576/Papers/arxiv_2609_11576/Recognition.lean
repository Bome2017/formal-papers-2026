module

public import Papers.arxiv_2609_11576.Defs
public import PaperLib.Logic.Intuitionistic.Intermediate

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawel Pawlowski, "Medvedev Logic is Not
   Decidable. It is π01 -complete. Who Would Have Guessed?", arXiv:2609.11576 (v1),
   https://arxiv.org/abs/2609.11576v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_11576/README.md.
-/

/-!
# Recognizing Finite Realizations by Intuitionistic Formulas

Formalizes Section 5 of Pawel Pawlowski, *Medvedev Logic is Not
Decidable. It is $\Pi^0_1$-complete. Who Would Have Guessed?* (`arXiv:2609.11576v1`).

## Main declarations

- `Papers.arxiv_2609_11576.MedvedevCarrier`, `Papers.arxiv_2609_11576.orderIsoMedvedevFrame`:
  Medvedev frame `F(K)` on an arbitrary carrier `K` and order isomorphism to `MedvedevFrame n`.
- `Papers.arxiv_2609_11576.bigAnd`, `wmGenListOf`, `wmMaxListOf`, `wmMidListOf`, `wmRoleListOf`,
  `wmDemandsListOfBool`, `wmDemandsListOf`, `alphaRole`, `alphaNat`, `recognizingRoleFormula`:
  computable list-based recognizing formula `α(P_D, D_D)` and canonical `Finite T` variant.
- `Papers.arxiv_2609_11576.WMRealization.trace`, `trace_nonempty`, `trace_upper`, `trace_mono`,
  `trace_eq_Ici_of_role`, `forbidden_trace_iff`, `kripkeInvalid_alphaRole_of_realization`:
  traces and forward recognition.
- `Papers.arxiv_2609_11576.visibleRoles`, `visibleRoles_nonempty`, `visibleRoles_upper`,
  `exists_subset_visibleRoles_eq_Ici`, `realization_on_world_of_forces_gammaFormula`,
  `WMRealization.liftSurjection`: reverse recognition on the refuting world and surjection lifting.
- `Papers.arxiv_2609_11576.kripkeInvalid_alphaRole_iff_nonempty_realization`,
  `hasFiniteRealization_iff_exists_kripkeInvalid_recognizingFormula`,
  `exists_threshold_realization_fin`: fixed-carrier and finite recognition theorems.

## Source correspondence

- `The_one.tex`:
  `bigAnd`, `wmRoleListOf`, `wmDemandsListOf`, `formulaN`, `formulaA`, `formulaAPair`, `clauseN`,
  `clauseO`, `clauseB`, `clauseS`, `gammaFormula`, `alphaRole`, `alphaNat`,
  `recognizingRoleFormula`.
- `The_one.tex`: `WMRealization.trace`,
  `WMRealization.trace_nonempty`, `WMRealization.trace_upper`, `WMRealization.trace_mono`,
  `WMRealization.trace_eq_Ici_of_role`.
- `The_one.tex`:
  `forbidden_trace_iff`, `WMRealization.not_exists_trace_eq_union`.
- `The_one.tex`:
  `WMRealization.traceValuation`, `kripkeInvalid_alphaRole_of_realization`.
- `The_one.tex`: `visibleRoles`,
  `visibleRoles_nonempty`, `visibleRoles_upper`, `visibleRoles_mono`,
  `forces_bigAnd_filter_iff_visibleRoles_subset`.
- `The_one.tex`:
  `exists_subset_visibleRoles_eq_Ici`.
- `The_one.tex`:
  `realization_on_world_of_forces_gammaFormula`.
- `The_one.tex`:
  `WMRealization.liftSurjection`.
- `The_one.tex`:
  `kripkeInvalid_alphaRole_iff_nonempty_realization`,
  `kripkeInvalid_medvedevFrame_alphaRole_iff_nonempty_realization`,
  `kripkeInvalid_recognizingRoleFormula_iff_nonempty_realization`.
- `The_one.tex`:
  `hasFiniteRealization_iff_exists_kripkeInvalid_alphaRole`,
  `hasFiniteRealization_iff_exists_kripkeInvalid_alphaNat`,
  `hasFiniteRealization_iff_alphaNat_not_mem_mlLogic`,
  `hasFiniteRealization_iff_exists_kripkeInvalid_recognizingFormula`,
  `hasFiniteRealization_iff_recognizingFormula_not_mem_mlLogic`,
  `nonempty_realization_fin_mono`, `two_le_of_realization_fin`,
  `exists_threshold_realization_fin`, `exists_threshold_kripkeInvalid_medvedevFrame`.
-/

public section

namespace Papers.arxiv_2609_11576

universe u v w

/-! ### Kripke Invariance and Finite Conjunctions -/

section KripkeHelpers

/-- Finite conjunction of a list of intuitionistic formulas (`⊤` for the empty list). -/
def bigAnd {P : Type u} : List (IntFormula P) → IntFormula P
  | [] => .top
  | φ :: φs => φ.and (bigAnd φs)

/-- Definitional unfolding of `bigAnd`. -/
lemma bigAnd_def {P : Type u} :
    (bigAnd : List (IntFormula P) → IntFormula P) = fun
      | [] => .top
      | φ :: φs => φ.and (bigAnd φs) := by
  funext φs; cases φs <;> rfl

@[simp]
lemma bigAnd_nil {P : Type u} : bigAnd ([] : List (IntFormula P)) = .top := by rfl

@[simp]
lemma bigAnd_cons {P : Type u} (φ : IntFormula P) (φs : List (IntFormula P)) :
    bigAnd (φ :: φs) = φ.and (bigAnd φs) := by rfl

/-- Forcing a list conjunction `bigAnd φs` holds iff every member of `φs` is forced. -/
@[simp]
theorem forces_bigAnd_iff {P : Type u} {W : Type v} [Preorder W]
    (V : P → UpperSet W) (w : W) (φs : List (IntFormula P)) :
    IntFormula.Forces V w (bigAnd φs) ↔ ∀ φ ∈ φs, IntFormula.Forces V w φ := by
  induction φs with
  | nil => simp
  | cons φ φs ih => simp [ih]

/-- Variable renaming `IntFormula.map f` commutes with `bigAnd`. -/
@[simp]
theorem map_bigAnd {P : Type u} {Q : Type v} (f : P → Q) (φs : List (IntFormula P)) :
    (bigAnd φs).map f = bigAnd (φs.map (IntFormula.map f)) := by
  induction φs with
  | nil => rfl
  | cons φ φs ih => simp [ih]

/-- Kripke forcing is preserved and reflected under an order isomorphism of frames. -/
theorem forces_orderIso_iff {P : Type u} {W : Type v} {W' : Type w}
    [Preorder W] [Preorder W'] (e : W ≃o W') (V' : P → UpperSet W') (w : W)
    (φ : IntFormula P) :
    IntFormula.Forces (fun p ↦ UpperSet.comap (e : W →o W') (V' p)) w φ ↔
      IntFormula.Forces V' (e w) φ := by
  induction φ generalizing w with
  | var _ => exact UpperSet.mem_comap
  | bot => rfl
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ w) (ih₂ w)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ w) (ih₂ w)
  | imp _ _ ih₁ ih₂ =>
    refine ⟨fun h u' hle hu' ↦ ?_, fun h u hle hu ↦ ?_⟩
    · have hwu : w ≤ e.symm u' := e.le_symm_apply.mpr hle
      have heu : e (e.symm u') = u' := e.apply_symm_apply u'
      exact heu ▸ (ih₂ (e.symm u')).mp (h hwu ((ih₁ (e.symm u')).mpr (heu.symm ▸ hu')))
    · exact (ih₂ u).mpr (h (e.monotone hle) ((ih₁ u).mp hu))

/-- Frame validity `IntFormula.KripkeValidOn` is invariant under order isomorphisms. -/
theorem kripkeValidOn_orderIso {P : Type u} {W : Type v} {W' : Type w}
    [Preorder W] [Preorder W'] (e : W ≃o W') (φ : IntFormula P) :
    IntFormula.KripkeValidOn W φ ↔ IntFormula.KripkeValidOn W' φ := by
  refine ⟨fun h V' w' ↦ ?_, fun h V w ↦ ?_⟩
  · have hw := h (fun p ↦ UpperSet.comap (e : W →o W') (V' p)) (e.symm w')
    rwa [forces_orderIso_iff, e.apply_symm_apply] at hw
  · have hw := h (fun p ↦ UpperSet.comap (e.symm : W' →o W) (V p)) (e w)
    rwa [forces_orderIso_iff, e.symm_apply_apply] at hw

/-- Frame validity on any preorder is invariant under injective variable renamings. -/
theorem kripkeValidOn_map_of_injective {P : Type u} {Q : Type v} {f : P → Q}
    (hf : Function.Injective f) {W : Type w} [Preorder W] {φ : IntFormula P} :
    IntFormula.KripkeValidOn W (φ.map f) ↔ IntFormula.KripkeValidOn W φ := by
  refine ⟨fun h V w ↦ ?_, fun h V' w ↦ (IntFormula.forces_map f V' w φ).mpr (h (V' ∘ f) w)⟩
  let V' : Q → UpperSet W := fun q ↦
    ⟨{u : W | ∃ p : P, f p = q ∧ u ∈ V p},
      fun _ _ hxy ⟨p, hp, hx⟩ ↦ ⟨p, hp, (V p).upper hxy hx⟩⟩
  have hcomp : V' ∘ f = V := funext fun p ↦ UpperSet.ext <| Set.ext fun u ↦
    ⟨fun ⟨_, hp', hu⟩ ↦ hf hp' ▸ hu, fun hu ↦ ⟨p, rfl, hu⟩⟩
  have hfw := (IntFormula.forces_map f V' w φ).mp (h V' w)
  rwa [hcomp] at hfw

end KripkeHelpers

/-! ### Medvedev Frame on an Arbitrary Carrier -/

section MedvedevCarrierSection

/-- The Medvedev frame `F(K)` of nonempty finite subsets of `K`, ordered by reverse inclusion
(`s ≤ t ↔ t.carrier ⊆ s.carrier`). -/
@[ext]
structure MedvedevCarrier (K : Type v) where
  /-- Underlying nonempty finite subset of `K`. -/
  carrier : Finset K
  /-- Nonemptiness witness for the world. -/
  nonempty : carrier.Nonempty

namespace MedvedevCarrier

/-- Reverse-inclusion partial order on `MedvedevCarrier K`: `s ≤ t ↔ t.carrier ⊆ s.carrier`. -/
instance instPartialOrder (K : Type v) : PartialOrder (MedvedevCarrier K) where
  le s t := t.carrier ⊆ s.carrier
  lt s t := t.carrier ⊂ s.carrier
  le_refl s := Finset.Subset.refl s.carrier
  le_trans _ _ _ h₁ h₂ := Finset.Subset.trans h₂ h₁
  le_antisymm _ _ h₁ h₂ := MedvedevCarrier.ext (Finset.Subset.antisymm h₂ h₁)
  lt_iff_le_not_ge _ _ := Finset.ssubset_iff_subset_ne.trans
    ⟨fun ⟨h, hne⟩ ↦ ⟨h, fun hr ↦ hne (Finset.Subset.antisymm h hr)⟩,
      fun ⟨h, hnr⟩ ↦ ⟨h, fun he ↦ hnr (he ▸ Finset.Subset.refl _)⟩⟩

section API
variable {K : Type v}

@[simp, grind =] lemma le_iff {s t : MedvedevCarrier K} :
    s ≤ t ↔ t.carrier ⊆ s.carrier := by rfl

@[simp, grind =] lemma lt_iff {s t : MedvedevCarrier K} :
    s < t ↔ t.carrier ⊂ s.carrier := by rfl

/-- Convert a `MedvedevCarrier K` world to a nonempty `Set K`. -/
def toSet (s : MedvedevCarrier K) : {A : Set K // A.Nonempty} :=
  ⟨(s.carrier : Set K), s.nonempty⟩

lemma toSet_def (s : MedvedevCarrier K) :
    s.toSet = ⟨(s.carrier : Set K), s.nonempty⟩ := by rfl

@[simp] lemma mem_toSet_iff {s : MedvedevCarrier K} {k : K} :
    k ∈ s.toSet.1 ↔ k ∈ s.carrier := by rfl

/-- Convert a nonempty `Set K` on a finite carrier `K` into a `MedvedevCarrier K` world. -/
noncomputable def ofSet [Finite K] (A : {X : Set K // X.Nonempty}) : MedvedevCarrier K :=
  ⟨A.1.toFinite.toFinset, by simpa using A.2⟩

@[simp] lemma mem_ofSet_iff [Finite K] {A : {X : Set K // X.Nonempty}} {k : K} :
    k ∈ (ofSet A).carrier ↔ k ∈ A.1 := by simp [ofSet]

@[simp] lemma toSet_ofSet [Finite K] (A : {X : Set K // X.Nonempty}) :
    (ofSet A).toSet = A := Subtype.ext (by ext k; simp)

@[simp] lemma ofSet_toSet [Finite K] (s : MedvedevCarrier K) :
    ofSet s.toSet = s := by ext k; simp

/-- Singleton world `{k}` in `MedvedevCarrier K`. -/
def singleton (k : K) : MedvedevCarrier K := ⟨{k}, Finset.singleton_nonempty k⟩

@[simp] lemma singleton_carrier (k : K) : (singleton k).carrier = {k} := by rfl

/-- Least (root) world `Finset.univ` in `MedvedevCarrier K` for `[Fintype K] [Nonempty K]`. -/
def univ [Fintype K] [Nonempty K] : MedvedevCarrier K :=
  ⟨Finset.univ, Finset.univ_nonempty⟩

@[simp] lemma univ_carrier [Fintype K] [Nonempty K] :
    (univ : MedvedevCarrier K).carrier = Finset.univ := by rfl

lemma univ_le [Fintype K] [Nonempty K] (s : MedvedevCarrier K) : univ ≤ s :=
  Finset.subset_univ s.carrier

end API

end MedvedevCarrier

/-- Order isomorphism `MedvedevCarrier K ≃o MedvedevFrame n` induced by `e : K ≃ Fin n`. -/
def orderIsoMedvedevFrame {K : Type v} {n : ℕ} (e : K ≃ Fin n) :
    MedvedevCarrier K ≃o MedvedevFrame n where
  toFun s := ⟨s.carrier.map e.toEmbedding, s.nonempty.map (f := e.toEmbedding)⟩
  invFun s := ⟨s.1.map e.symm.toEmbedding, s.2.map (f := e.symm.toEmbedding)⟩
  left_inv s := by ext k; simp
  right_inv s := MedvedevFrame.ext (by ext i; simp)
  map_rel_iff' {s t} := by
    change t.carrier.map e.toEmbedding ⊆ s.carrier.map e.toEmbedding ↔ t.carrier ⊆ s.carrier
    exact Finset.map_subset_map

end MedvedevCarrierSection

/-! ### Computable Recognizing Formula Construction -/

section FormulaConstruction

/-- Covering predicate for a finite list of tile types `ts : List T`. -/
def IsRoleCovering {T : Type u} (ts : List T) : Prop := ∀ t : T, t ∈ ts

lemma isRoleCovering_def {T : Type u} (ts : List T) :
    IsRoleCovering ts = ∀ t : T, t ∈ ts := by rfl

@[simp] lemma isRoleCovering_iff {T : Type u} {ts : List T} :
    IsRoleCovering ts ↔ ∀ t : T, t ∈ ts := by rfl

/-- Covering predicate for an explicit ordered list of demanded pairs `demands`. -/
def IsDemandCovering {T : Type u} (D : WangSystem T)
    (demands : List (WMMid T × WMMid T)) : Prop :=
  (∀ p ∈ demands, WMDemand D s(p.1, p.2)) ∧
  (∀ a b : WMMid T, WMDemand D s(a, b) → (a, b) ∈ demands ∨ (b, a) ∈ demands)

lemma isDemandCovering_def {T : Type u} (D : WangSystem T)
    (demands : List (WMMid T × WMMid T)) :
    IsDemandCovering D demands =
      ((∀ p ∈ demands, WMDemand D s(p.1, p.2)) ∧
       (∀ a b : WMMid T, WMDemand D s(a, b) → (a, b) ∈ demands ∨ (b, a) ∈ demands)) := by rfl

@[simp] lemma isDemandCovering_iff {T : Type u} {D : WangSystem T}
    {demands : List (WMMid T × WMMid T)} :
    IsDemandCovering D demands ↔
      (∀ p ∈ demands, WMDemand D s(p.1, p.2)) ∧
      (∀ a b : WMMid T, WMDemand D s(a, b) → (a, b) ∈ demands ∨ (b, a) ∈ demands) := by rfl

/-- Computable list of generator indices `WMGen T` built from a tile list `ts`. -/
def wmGenListOf {T : Type u} (ts : List T) : List (WMGen T) :=
  [.colStep, .rowStep] ++
    ts.flatMap (fun t ↦ [.hSource t, .hCandidate t, .vSource t, .vCandidate t])

lemma wmGenListOf_def {T : Type u} (ts : List T) :
    wmGenListOf ts = [.colStep, .rowStep] ++
      ts.flatMap (fun t ↦ [.hSource t, .hCandidate t, .vSource t, .vCandidate t]) := by rfl

theorem mem_wmGenListOf_of_forall {T : Type u} {ts : List T} (hts : IsRoleCovering ts)
    (g : WMGen T) : g ∈ wmGenListOf ts := by
  rw [wmGenListOf_def]
  cases g with
  | colStep | rowStep => simp
  | hSource t | hCandidate t | vSource t | vCandidate t =>
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, hts t, by simp⟩)

/-- Computable list of maximal roles `WMMax T` built from a tile list `ts`. -/
def wmMaxListOf {T : Type u} (ts : List T) : List (WMMax T) :=
  [.sameCol, .nextCol, .tagCol, .sameRow, .nextRow, .tagRow] ++
    (wmGenListOf ts).map WMMax.key

lemma wmMaxListOf_def {T : Type u} (ts : List T) :
    wmMaxListOf ts = [.sameCol, .nextCol, .tagCol, .sameRow, .nextRow, .tagRow] ++
      (wmGenListOf ts).map WMMax.key := by rfl

theorem mem_wmMaxListOf_of_forall {T : Type u} {ts : List T} (hts : IsRoleCovering ts)
    (x : WMMax T) : x ∈ wmMaxListOf ts := by
  rw [wmMaxListOf_def]
  cases x with
  | sameCol | nextCol | tagCol | sameRow | nextRow | tagRow => simp
  | key g =>
    exact List.mem_append_right _ (List.mem_map.mpr ⟨g, mem_wmGenListOf_of_forall hts g, rfl⟩)

/-- Computable list of Mid-roles `WMMid T` built from a tile list `ts`. -/
def wmMidListOf {T : Type u} (ts : List T) : List (WMMid T) :=
  [.col, .colSep, .notNextCol, .notSameCol, .row, .rowSep, .notNextRow, .notSameRow] ++
  ts.flatMap (fun t ↦ [.cell t, .hExpected t, .vExpected t]) ++
  (wmGenListOf ts).flatMap (fun g ↦ [.gen g, .provider g])

lemma wmMidListOf_def {T : Type u} (ts : List T) :
    wmMidListOf ts =
      [.col, .colSep, .notNextCol, .notSameCol, .row, .rowSep, .notNextRow, .notSameRow] ++
      ts.flatMap (fun t ↦ [.cell t, .hExpected t, .vExpected t]) ++
      (wmGenListOf ts).flatMap (fun g ↦ [.gen g, .provider g]) := by rfl

theorem mem_wmMidListOf_of_forall {T : Type u} {ts : List T} (hts : IsRoleCovering ts)
    (m : WMMid T) : m ∈ wmMidListOf ts := by
  rw [wmMidListOf_def]
  cases m with
  | col | colSep | notNextCol | notSameCol | row | rowSep | notNextRow | notSameRow => simp
  | cell t | hExpected t | vExpected t =>
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨t, hts t, by simp⟩))
  | gen g | provider g =>
    exact List.mem_append_right _
      (List.mem_flatMap.mpr ⟨g, mem_wmGenListOf_of_forall hts g, by simp⟩)

/-- Computable enumeration of all roles in `WMRole T` from a tile list `ts`. -/
def wmRoleListOf {T : Type u} (ts : List T) : List (WMRole T) :=
  [.root] ++ (wmMidListOf ts).map WMRole.mid ++ (wmMaxListOf ts).map WMRole.max

lemma wmRoleListOf_def {T : Type u} (ts : List T) :
    wmRoleListOf ts =
      [.root] ++ (wmMidListOf ts).map WMRole.mid ++ (wmMaxListOf ts).map WMRole.max := by rfl

/-- Every role `r : WMRole T` belongs to `wmRoleListOf ts` when `IsRoleCovering ts`. -/
theorem mem_wmRoleListOf_of_forall {T : Type u} {ts : List T} (hts : IsRoleCovering ts)
    (r : WMRole T) : r ∈ wmRoleListOf ts := by
  rw [wmRoleListOf_def]
  cases r with
  | root => simp
  | mid m =>
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨m, mem_wmMidListOf_of_forall hts m, rfl⟩))
  | max x =>
    exact List.mem_append_right _ (List.mem_map.mpr ⟨x, mem_wmMaxListOf_of_forall hts x, rfl⟩)

/-- Purely Boolean-computable generator of ordered demanded pairs from `ts` and adjacency tests
`inHoriz`, `inVert`. -/
def wmDemandsListOfBool {T : Type u} (ts : List T) (inHoriz inVert : T → T → Bool) :
    List (WMMid T × WMMid T) :=
  [(.col, .notNextCol), (.colSep, .notSameCol), (.row, .notNextRow), (.rowSep, .notSameRow),
    (.col, .row), (.colSep, .provider .colStep), (.rowSep, .provider .rowStep)] ++
  ts.flatMap (fun t ↦ [(.cell t, .provider (.hSource t)), (.cell t, .provider (.hCandidate t)),
    (.cell t, .provider (.vSource t)), (.cell t, .provider (.vCandidate t)),
    (.gen (.hSource t), .gen .colStep), (.gen (.vSource t), .gen .rowStep)]) ++
  ts.flatMap (fun t ↦
    (ts.filter (fun u ↦ !inHoriz t u)).map (fun u ↦ (.hExpected t, .gen (.hCandidate u)))) ++
  ts.flatMap (fun t ↦
    (ts.filter (fun u ↦ !inVert t u)).map (fun u ↦ (.vExpected t, .gen (.vCandidate u))))

lemma wmDemandsListOfBool_def {T : Type u} (ts : List T) (inHoriz inVert : T → T → Bool) :
    wmDemandsListOfBool ts inHoriz inVert =
      [(.col, .notNextCol), (.colSep, .notSameCol), (.row, .notNextRow), (.rowSep, .notSameRow),
        (.col, .row), (.colSep, .provider .colStep), (.rowSep, .provider .rowStep)] ++
      ts.flatMap (fun t ↦ [(.cell t, .provider (.hSource t)), (.cell t, .provider (.hCandidate t)),
        (.cell t, .provider (.vSource t)), (.cell t, .provider (.vCandidate t)),
        (.gen (.hSource t), .gen .colStep), (.gen (.vSource t), .gen .rowStep)]) ++
      ts.flatMap (fun t ↦
        (ts.filter (fun u ↦ !inHoriz t u)).map (fun u ↦ (.hExpected t, .gen (.hCandidate u)))) ++
      ts.flatMap (fun t ↦
        (ts.filter (fun u ↦ !inVert t u)).map (fun u ↦ (.vExpected t, .gen (.vCandidate u)))) := by
  rfl

/-- Computable generator of demanded pairs for `D : WangSystem T` from a covering tile list `ts`
and decidable adjacency predicates. -/
def wmDemandsListOf {T : Type u} (D : WangSystem T) (ts : List T)
    [DecidablePred (· ∈ D.horiz)] [DecidablePred (· ∈ D.vert)] :
    List (WMMid T × WMMid T) :=
  wmDemandsListOfBool ts (fun t u ↦ decide ((t, u) ∈ D.horiz))
    (fun t u ↦ decide ((t, u) ∈ D.vert))

lemma wmDemandsListOf_def {T : Type u} (D : WangSystem T) (ts : List T)
    [DecidablePred (· ∈ D.horiz)] [DecidablePred (· ∈ D.vert)] :
    wmDemandsListOf D ts = wmDemandsListOfBool ts (fun t u ↦ decide ((t, u) ∈ D.horiz))
      (fun t u ↦ decide ((t, u) ∈ D.vert)) := by rfl

theorem isDemandCovering_wmDemandsListOfBool {T : Type u} (D : WangSystem T)
    {ts : List T} (hts : IsRoleCovering ts) {inHoriz inVert : T → T → Bool}
    (hh : ∀ t u : T, inHoriz t u = true ↔ (t, u) ∈ D.horiz)
    (hv : ∀ t u : T, inVert t u = true ↔ (t, u) ∈ D.vert) :
    IsDemandCovering D (wmDemandsListOfBool ts inHoriz inVert) := by
  rw [isDemandCovering_iff, wmDemandsListOfBool_def]
  refine ⟨fun p hp ↦ ?_, fun a b hab ↦ ?_⟩
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_map, List.mem_filter] at hp
    rcases hp with (((hp1 | ⟨t, _, ht⟩) | ⟨t, _, u, ⟨_, htu⟩, rfl⟩) |
        ⟨t, _, u, ⟨_, htu⟩, rfl⟩)
    · rcases hp1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [.d1_col, .d1_colSep, .d1_row, .d1_rowSep, .d2, .d4_col, .d4_row]
    · rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [.d3_hSource t, .d3_hCandidate t, .d3_vSource t, .d3_vCandidate t,
        .d5_col t, .d5_row t]
    · exact WMDemand.d6 (fun hm ↦ by simp [(hh t u).mpr hm] at htu)
    · exact WMDemand.d7 (fun hm ↦ by simp [(hv t u).mpr hm] at htu)
  · suffices hgen : ∀ d : Sym2 (WMMid T), WMDemand D d → ∀ x y : WMMid T, d = s(x, y) →
        (x, y) ∈ wmDemandsListOfBool ts inHoriz inVert ∨
        (y, x) ∈ wmDemandsListOfBool ts inHoriz inVert from hgen s(a, b) hab a b rfl
    intro d hd x y hxy
    have hpair : ∀ {u v : WMMid T}, s(u, v) = s(x, y) →
        (u, v) ∈ wmDemandsListOfBool ts inHoriz inVert →
        (x, y) ∈ wmDemandsListOfBool ts inHoriz inVert ∨
        (y, x) ∈ wmDemandsListOfBool ts inHoriz inVert := fun huv hmem ↦ by
      rw [Sym2.eq_iff] at huv
      exact huv.elim (fun ⟨h1, h2⟩ ↦ Or.inl (h1 ▸ h2 ▸ hmem))
        (fun ⟨h1, h2⟩ ↦ Or.inr (h1 ▸ h2 ▸ hmem))
    have hhead : ∀ p ∈ ([(.col, .notNextCol), (.colSep, .notSameCol), (.row, .notNextRow),
        (.rowSep, .notSameRow), (.col, .row), (.colSep, .provider .colStep),
        (.rowSep, .provider .rowStep)] : List (WMMid T × WMMid T)),
        p ∈ wmDemandsListOfBool ts inHoriz inVert := fun p hp ↦ by
      rw [wmDemandsListOfBool_def]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hp))
    have htile : ∀ (t : T) (p : WMMid T × WMMid T),
        p ∈ [(.cell t, .provider (.hSource t)), (.cell t, .provider (.hCandidate t)),
          (.cell t, .provider (.vSource t)), (.cell t, .provider (.vCandidate t)),
          (.gen (.hSource t), .gen .colStep), (.gen (.vSource t), .gen .rowStep)] →
        p ∈ wmDemandsListOfBool ts inHoriz inVert := fun t p hp ↦ by
      rw [wmDemandsListOfBool_def]
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, hts t, hp⟩)))
    rcases hd with _ | _ | _ | _ | _ | t | t | t | t | _ | _ | t | t | hnot | hnot
    · exact hpair hxy (hhead _ (by simp))
    · exact hpair hxy (hhead _ (by simp))
    · exact hpair hxy (hhead _ (by simp))
    · exact hpair hxy (hhead _ (by simp))
    · exact hpair hxy (hhead _ (by simp))
    · exact hpair hxy (htile t _ (by simp))
    · exact hpair hxy (htile t _ (by simp))
    · exact hpair hxy (htile t _ (by simp))
    · exact hpair hxy (htile t _ (by simp))
    · exact hpair hxy (hhead _ (by simp))
    · exact hpair hxy (hhead _ (by simp))
    · exact hpair hxy (htile t _ (by simp))
    · exact hpair hxy (htile t _ (by simp))
    · rw [wmDemandsListOfBool_def] at hpair ⊢
      exact hpair hxy (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨_, hts _, List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hts _,
          by rw [Bool.not_eq_true', Bool.eq_false_iff]; exact mt (hh _ _).mp hnot⟩, rfl⟩⟩)))
    · rw [wmDemandsListOfBool_def] at hpair ⊢
      exact hpair hxy (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨_, hts _, List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hts _,
          by rw [Bool.not_eq_true', Bool.eq_false_iff]; exact mt (hv _ _).mp hnot⟩, rfl⟩⟩))

theorem isDemandCovering_wmDemandsListOf {T : Type u} (D : WangSystem T)
    {ts : List T} (hts : IsRoleCovering ts)
    [DecidablePred (· ∈ D.horiz)] [DecidablePred (· ∈ D.vert)] :
    IsDemandCovering D (wmDemandsListOf D ts) := by
  rw [wmDemandsListOf_def]
  exact isDemandCovering_wmDemandsListOfBool D hts (fun _ _ ↦ decide_eq_true_iff)
    (fun _ _ ↦ decide_eq_true_iff)

/-- The conjunction `N = ⋀_{λ ∈ P} e_λ`. -/
def formulaN {T : Type u} (ts : List T) : IntFormula (WMRole T) :=
  bigAnd ((wmRoleListOf ts).map IntFormula.var)

lemma formulaN_def {T : Type u} (ts : List T) :
    formulaN ts = bigAnd ((wmRoleListOf ts).map IntFormula.var) := by rfl

/-- The upset-complement conjunction `A_λ = ⋀_{δ ∉ ↑λ} e_δ`. -/
def formulaA {T : Type u} [DecidableEq T] (ts : List T) (lam : WMRole T) :
    IntFormula (WMRole T) :=
  bigAnd (((wmRoleListOf ts).filter (fun d ↦ decide (¬ lam ≤ d))).map IntFormula.var)

lemma formulaA_def {T : Type u} [DecidableEq T] (ts : List T) (lam : WMRole T) :
    formulaA ts lam =
      bigAnd (((wmRoleListOf ts).filter (fun d ↦ decide (¬ lam ≤ d))).map IntFormula.var) := by
  rfl

/-- The two-upset-complement conjunction `A_{λ,γ} = ⋀_{δ ∉ ↑λ ∪ ↑γ} e_δ`. -/
def formulaAPair {T : Type u} [DecidableEq T] (ts : List T) (lam gam : WMRole T) :
    IntFormula (WMRole T) :=
  bigAnd (((wmRoleListOf ts).filter (fun d ↦ decide (¬ lam ≤ d ∧ ¬ gam ≤ d))).map
    IntFormula.var)

lemma formulaAPair_def {T : Type u} [DecidableEq T] (ts : List T) (lam gam : WMRole T) :
    formulaAPair ts lam gam =
      bigAnd (((wmRoleListOf ts).filter (fun d ↦ decide (¬ lam ≤ d ∧ ¬ gam ≤ d))).map
        IntFormula.var) := by rfl

/-- Clause `(N)` asserting `¬ N`: some role is visible at every successor. -/
def clauseN {T : Type u} (ts : List T) : IntFormula (WMRole T) := (formulaN ts).neg

lemma clauseN_def {T : Type u} (ts : List T) : clauseN ts = (formulaN ts).neg := by rfl

/-- Clause `(O)` enforcing upward closure of visibility along poset edges. -/
def clauseO {T : Type u} [DecidableEq T] (ts : List T) : IntFormula (WMRole T) :=
  bigAnd
    (((wmMidListOf ts).map (fun m ↦ (IntFormula.var (.mid m)).imp (.var .root))) ++
     (wmMidListOf ts).flatMap (fun m ↦
       ((wmMaxListOf ts).filter (fun x ↦ decide (m.HasMax x))).map
         (fun x ↦ (IntFormula.var (.max x)).imp (.var (.mid m)))))

lemma clauseO_def {T : Type u} [DecidableEq T] (ts : List T) :
    clauseO ts = bigAnd
      (((wmMidListOf ts).map (fun m ↦ (IntFormula.var (.mid m)).imp (.var .root))) ++
       (wmMidListOf ts).flatMap (fun m ↦
         ((wmMaxListOf ts).filter (fun x ↦ decide (m.HasMax x))).map
           (fun x ↦ (IntFormula.var (.max x)).imp (.var (.mid m))))) := by rfl

/-- Clause `(B)` providing principalization `(A_λ → e_λ) → e_λ` for every `λ ≠ root`. -/
def clauseB {T : Type u} [DecidableEq T] (ts : List T) : IntFormula (WMRole T) :=
  bigAnd (((wmRoleListOf ts).filter (fun r ↦ decide (r ≠ .root))).map
    (fun lam ↦ ((formulaA ts lam).imp (.var lam)).imp (.var lam)))

lemma clauseB_def {T : Type u} [DecidableEq T] (ts : List T) :
    clauseB ts = bigAnd (((wmRoleListOf ts).filter (fun r ↦ decide (r ≠ .root))).map
      (fun lam ↦ ((formulaA ts lam).imp (.var lam)).imp (.var lam))) := by rfl

/-- Clause `(S)` enforcing demand responses `A_{λ,γ} → (e_λ ∨ e_γ)` for each demand. -/
def clauseS {T : Type u} [DecidableEq T] (ts : List T)
    (demands : List (WMMid T × WMMid T)) : IntFormula (WMRole T) :=
  bigAnd (demands.map (fun p ↦
    (formulaAPair ts (.mid p.1) (.mid p.2)).imp
      ((IntFormula.var (.mid p.1)).or (IntFormula.var (.mid p.2)))))

lemma clauseS_def {T : Type u} [DecidableEq T] (ts : List T)
    (demands : List (WMMid T × WMMid T)) :
    clauseS ts demands = bigAnd (demands.map (fun p ↦
      (formulaAPair ts (.mid p.1) (.mid p.2)).imp
        ((IntFormula.var (.mid p.1)).or (IntFormula.var (.mid p.2))))) := by rfl

/-- Conjunction `Γ(P_D, D_D)` of the four recognition clauses `(N)`, `(O)`, `(B)`, `(S)`. -/
def gammaFormula {T : Type u} [DecidableEq T] (ts : List T)
    (demands : List (WMMid T × WMMid T)) : IntFormula (WMRole T) :=
  ((clauseN ts).and (clauseO ts)).and ((clauseB ts).and (clauseS ts demands))

lemma gammaFormula_def {T : Type u} [DecidableEq T] (ts : List T)
    (demands : List (WMMid T × WMMid T)) :
    gammaFormula ts demands =
      ((clauseN ts).and (clauseO ts)).and ((clauseB ts).and (clauseS ts demands)) := by rfl

/-- Computable recognizing formula `α(P_D, D_D) := Γ(P_D, D_D) → e_r` over `WMRole T`. -/
def alphaRole {T : Type u} [DecidableEq T] (ts : List T)
    (demands : List (WMMid T × WMMid T)) : IntFormula (WMRole T) :=
  (gammaFormula ts demands).imp (.var .root)

lemma alphaRole_def {T : Type u} [DecidableEq T] (ts : List T)
    (demands : List (WMMid T × WMMid T)) :
    alphaRole ts demands = (gammaFormula ts demands).imp (.var .root) := by rfl

/-- Computable recognizing formula in `IntFormula ℕ` obtained by renaming `alphaRole` via `enc`. -/
def alphaNat {T : Type u} [DecidableEq T] (ts : List T)
    (demands : List (WMMid T × WMMid T)) (enc : WMRole T → ℕ) : IntFormula ℕ :=
  (alphaRole ts demands).map enc

lemma alphaNat_def {T : Type u} [DecidableEq T] (ts : List T)
    (demands : List (WMMid T × WMMid T)) (enc : WMRole T → ℕ) :
    alphaNat ts demands enc = (alphaRole ts demands).map enc := by rfl

private noncomputable def canonicalTileList (T : Type u) [Finite T] : List T :=
  (Fintype.ofFinite T).elems.toList

private lemma isRoleCovering_canonicalTileList (T : Type u) [Finite T] :
    IsRoleCovering (canonicalTileList T) := fun t ↦ by
  simp [canonicalTileList, Fintype.complete]

private noncomputable def canonicalDemandsList {T : Type u} [Finite T] (D : WangSystem T) :
    List (WMMid T × WMMid T) :=
  let _ := Classical.decEq T
  let _ := Classical.decPred (· ∈ D.horiz)
  let _ := Classical.decPred (· ∈ D.vert)
  wmDemandsListOf D (canonicalTileList T)

private lemma isDemandCovering_canonicalDemandsList {T : Type u} [Finite T] (D : WangSystem T) :
    IsDemandCovering D (canonicalDemandsList D) := by
  let _ := Classical.decEq T
  let _ := Classical.decPred (· ∈ D.horiz)
  let _ := Classical.decPred (· ∈ D.vert)
  exact isDemandCovering_wmDemandsListOf D (isRoleCovering_canonicalTileList T)

/-- Canonical recognizing formula for an arbitrary finite Wang system `D : WangSystem T`. -/
noncomputable def recognizingRoleFormula {T : Type u} [Finite T] (D : WangSystem T) :
    IntFormula (WMRole T) :=
  let _ := Classical.decEq T
  alphaRole (canonicalTileList T) (canonicalDemandsList D)

end FormulaConstruction

/-! ### Traces and Forward Recognition (`lem:trace`, `lem:forbidden-trace`,
`prop:recognition-forward`) -/

section ForwardRecognition

/-- The trace `tr_R(X)` of a nonempty subset `X` in a partial role assignment `role`. -/
def roleTrace {T : Type u} {K : Type v}
    (role : {A : Set K // A.Nonempty} → Option (WMRole T))
    (X : {A : Set K // A.Nonempty}) : Set (WMRole T) :=
  {lam : WMRole T | ∃ E : {A : Set K // A.Nonempty}, E.1 ⊆ X.1 ∧ role E = some lam}

lemma roleTrace_def {T : Type u} {K : Type v}
    (role : {A : Set K // A.Nonempty} → Option (WMRole T))
    (X : {A : Set K // A.Nonempty}) :
    roleTrace role X =
      {lam : WMRole T | ∃ E : {A : Set K // A.Nonempty}, E.1 ⊆ X.1 ∧ role E = some lam} := by rfl

@[simp] lemma mem_roleTrace_iff {T : Type u} {K : Type v}
    {role : {A : Set K // A.Nonempty} → Option (WMRole T)}
    {X : {A : Set K // A.Nonempty}} {lam : WMRole T} :
    lam ∈ roleTrace role X ↔
      ∃ E : {A : Set K // A.Nonempty}, E.1 ⊆ X.1 ∧ role E = some lam := by rfl

lemma roleTrace_mono {T : Type u} {K : Type v}
    (role : {A : Set K // A.Nonempty} → Option (WMRole T))
    {X Y : {A : Set K // A.Nonempty}} (hYX : Y.1 ⊆ X.1) :
    roleTrace role Y ⊆ roleTrace role X := fun _ ⟨E, hEY, hE⟩ ↦ ⟨E, hEY.trans hYX, hE⟩

lemma roleTrace_eq_Ici_of_role {T : Type u} {K : Type v}
    (role : {A : Set K // A.Nonempty} → Option (WMRole T))
    (h1a : ∀ (A : {X : Set K // X.Nonempty}) (lam gam : WMRole T),
      role A = some lam → lam ≤ gam →
      ∃ (C : Set K) (hC : C.Nonempty), C ⊆ A.1 ∧ role ⟨C, hC⟩ = some gam)
    (h1b : ∀ (A B : {X : Set K // X.Nonempty}) (lam gam : WMRole T),
      role A = some lam → role B = some gam → B.1 ⊆ A.1 → lam ≤ gam)
    {E : {A : Set K // A.Nonempty}} {lam : WMRole T} (hE : role E = some lam) :
    roleTrace role E = Set.Ici lam := by
  ext gam
  refine ⟨fun ⟨F, hFE, hF⟩ ↦ h1b E F lam gam hE hF hFE, fun hle ↦ ?_⟩
  obtain ⟨C, hC, hCE, hCr⟩ := h1a E lam gam hE hle
  exact ⟨⟨C, hC⟩, hCE, hCr⟩

/-- Equivalence between the response condition `(H2)` for `{lam, gam}` and absence of a world
with trace `↑lam ∪ ↑gam` (`lem:forbidden-trace`). -/
theorem forbidden_trace_iff {T : Type u} {K : Type v}
    (role : {A : Set K // A.Nonempty} → Option (WMRole T))
    (h1a : ∀ (A : {X : Set K // X.Nonempty}) (lam gam : WMRole T),
      role A = some lam → lam ≤ gam →
      ∃ (C : Set K) (hC : C.Nonempty), C ⊆ A.1 ∧ role ⟨C, hC⟩ = some gam)
    (h1b : ∀ (A B : {X : Set K // X.Nonempty}) (lam gam : WMRole T),
      role A = some lam → role B = some gam → B.1 ⊆ A.1 → lam ≤ gam)
    (lam gam : WMMid T) :
    (∀ (X Y : {A : Set K // A.Nonempty}),
        role X = some (.mid lam) → role Y = some (.mid gam) →
        ∃ (Z : Set K) (hZ : Z.Nonempty) (delta : WMRole T),
          Z ⊆ X.1 ∪ Y.1 ∧ role ⟨Z, hZ⟩ = some delta ∧
          ¬ (WMRole.mid lam ≤ delta) ∧ ¬ (WMRole.mid gam ≤ delta)) ↔
      ¬ ∃ X : {A : Set K // A.Nonempty},
        roleTrace role X = Set.Ici (.mid lam) ∪ Set.Ici (.mid gam) := by
  refine ⟨?_, ?_⟩
  · rintro hresp ⟨X, htr⟩
    obtain ⟨E, hEX, hE⟩ : WMRole.mid lam ∈ roleTrace role X :=
      htr ▸ Or.inl (Set.mem_Ici.mpr le_rfl)
    obtain ⟨F, hFX, hF⟩ : WMRole.mid gam ∈ roleTrace role X :=
      htr ▸ Or.inr (Set.mem_Ici.mpr le_rfl)
    obtain ⟨Z, hZ, delta, hZsub, hZr, hnl, hnr⟩ := hresp E F hE hF
    have hZin : delta ∈ roleTrace role X :=
      ⟨⟨Z, hZ⟩, hZsub.trans (Set.union_subset hEX hFX), hZr⟩
    rw [htr] at hZin
    exact hZin.elim hnl hnr
  · intro hnoforbid X Y hX hY
    let U : {A : Set K // A.Nonempty} := ⟨X.1 ∪ Y.1, X.2.mono Set.subset_union_left⟩
    have hsub : Set.Ici (WMRole.mid lam) ∪ Set.Ici (.mid gam) ⊆ roleTrace role U := by
      rw [← roleTrace_eq_Ici_of_role role h1a h1b hX,
        ← roleTrace_eq_Ici_of_role role h1a h1b hY]
      exact Set.union_subset (roleTrace_mono role Set.subset_union_left)
        (roleTrace_mono role Set.subset_union_right)
    have hss : Set.Ici (WMRole.mid lam) ∪ Set.Ici (.mid gam) ⊂ roleTrace role U :=
      ssubset_of_subset_of_ne hsub (fun heq ↦ hnoforbid ⟨U, heq.symm⟩)
    obtain ⟨delta, ⟨Z, hZU, hZr⟩, hdout⟩ := Set.exists_of_ssubset hss
    rw [Set.mem_union, Set.mem_Ici, Set.mem_Ici, not_or] at hdout
    exact ⟨Z.1, Z.2, delta, hZU, hZr, hdout.1, hdout.2⟩

/-- The trace `tr(X)` of a nonempty set `X ⊆ K` in a finite realization `R`. -/
def WMRealization.trace {T : Type u} {D : WangSystem T} {K : Type v}
    [Finite K] [Nonempty K] (R : WMRealization D K)
    (X : {A : Set K // A.Nonempty}) : Set (WMRole T) :=
  roleTrace R.role X

lemma WMRealization.trace_def {T : Type u} {D : WangSystem T} {K : Type v}
    [Finite K] [Nonempty K] (R : WMRealization D K)
    (X : {A : Set K // A.Nonempty}) : R.trace X = roleTrace R.role X := by rfl

@[simp] lemma WMRealization.mem_trace_iff {T : Type u} {D : WangSystem T} {K : Type v}
    [Finite K] [Nonempty K] (R : WMRealization D K)
    {X : {A : Set K // A.Nonempty}} {lam : WMRole T} :
    lam ∈ R.trace X ↔
      ∃ E : {A : Set K // A.Nonempty}, E.1 ⊆ X.1 ∧ R.role E = some lam := by rfl

section TraceProperties
variable {T : Type u} {D : WangSystem T} {K : Type v} [Finite K] [Nonempty K]

/-- Every trace `R.trace X` is nonempty (`lem:trace`). -/
theorem WMRealization.trace_nonempty (R : WMRealization D K)
    (X : {A : Set K // A.Nonempty}) : (R.trace X).Nonempty := by
  obtain ⟨k, hk⟩ := X.2
  obtain ⟨x, hx⟩ := R.h0_singleton k
  exact ⟨.max x, ⟨{k}, Set.singleton_nonempty k⟩, Set.singleton_subset_iff.mpr hk, hx⟩

/-- Every trace `R.trace X` is upward closed in `WMRole T` (`lem:trace`). -/
theorem WMRealization.trace_upper (R : WMRealization D K)
    (X : {A : Set K // A.Nonempty}) : IsUpperSet (R.trace X) := by
  rintro lam gam hle ⟨E, hEX, hE⟩
  obtain ⟨C, hC, hCE, hCr⟩ := R.h1a E lam gam hE hle
  exact ⟨⟨C, hC⟩, hCE.trans hEX, hCr⟩

/-- Trace inclusion is monotone in the subset `Y ⊆ X` (`lem:trace`). -/
theorem WMRealization.trace_mono (R : WMRealization D K)
    {X Y : {A : Set K // A.Nonempty}} (hYX : Y.1 ⊆ X.1) : R.trace Y ⊆ R.trace X :=
  roleTrace_mono R.role hYX

/-- If `R.role E = some lam`, then `R.trace E = Set.Ici lam` (`lem:trace`). -/
theorem WMRealization.trace_eq_Ici_of_role (R : WMRealization D K)
    {E : {A : Set K // A.Nonempty}} {lam : WMRole T} (hE : R.role E = some lam) :
    R.trace E = Set.Ici lam := roleTrace_eq_Ici_of_role R.role R.h1a R.h1b hE

/-- No world `X` can have trace `↑lam ∪ ↑gam` for a demanded pair `s(lam, gam)`
(`lem:forbidden-trace`). -/
theorem WMRealization.not_exists_trace_eq_union (R : WMRealization D K)
    {lam gam : WMMid T} (hd : WMDemand D s(lam, gam)) :
    ¬ ∃ X : {A : Set K // A.Nonempty},
      R.trace X = Set.Ici (.mid lam) ∪ Set.Ici (.mid gam) :=
  (forbidden_trace_iff R.role R.h1a R.h1b lam gam).mp (R.h2 lam gam hd)

/-- Persistent valuation `V r = {X | r ∉ R.trace X.toSet}` associated to realization `R`. -/
def WMRealization.traceValuation (R : WMRealization D K) (r : WMRole T) :
    UpperSet (MedvedevCarrier K) where
  carrier := {X : MedvedevCarrier K | r ∉ R.trace X.toSet}
  upper' _ _ hXY hX hY := hX (R.trace_mono (MedvedevCarrier.le_iff.mp hXY) hY)

@[simp] lemma WMRealization.mem_traceValuation_iff (R : WMRealization D K)
    {r : WMRole T} {X : MedvedevCarrier K} :
    X ∈ R.traceValuation r ↔ r ∉ R.trace X.toSet := by rfl

end TraceProperties

/-- Forward recognition (`prop:recognition-forward`): a realization on `K` refutes
`alphaRole ts demands` on `MedvedevCarrier K`. -/
theorem kripkeInvalid_alphaRole_of_realization
    {T : Type u} [DecidableEq T] {D : WangSystem T}
    {ts : List T} (hts : IsRoleCovering ts)
    {demands : List (WMMid T × WMMid T)} (hdem : IsDemandCovering D demands)
    {K : Type v} [Finite K] [Nonempty K] (R : WMRealization D K) :
    ¬ IntFormula.KripkeValidOn (MedvedevCarrier K) (alphaRole ts demands) := by
  let : Fintype K := Fintype.ofFinite K
  intro hvalid
  have htop := hvalid R.traceValuation MedvedevCarrier.univ
  rw [alphaRole_def, IntFormula.forces_imp] at htop
  have hgamma : IntFormula.Forces R.traceValuation MedvedevCarrier.univ
      (gammaFormula ts demands) := by
    rw [gammaFormula_def, IntFormula.forces_and, IntFormula.forces_and, IntFormula.forces_and]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [clauseN_def, IntFormula.forces_neg]
      intro Z _ hZ
      rw [formulaN_def, forces_bigAnd_iff] at hZ
      obtain ⟨r, hr⟩ := R.trace_nonempty Z.toSet
      exact hZ (.var r) (List.mem_map.mpr ⟨r, mem_wmRoleListOf_of_forall hts r, rfl⟩) hr
    · rw [clauseO_def, forces_bigAnd_iff]
      intro φ hφ
      simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter] at hφ
      rcases hφ with ⟨m, _, rfl⟩ | ⟨m, _, x, ⟨_, hmx⟩, rfl⟩
      · exact fun Z _ hZm hm ↦ hZm (R.trace_upper Z.toSet (WMRole.root_le (.mid m)) hm)
      · exact fun Z _ hZx hx ↦
          hZx (R.trace_upper Z.toSet (WMRole.mid_le_max_iff.mpr (of_decide_eq_true hmx)) hx)
    · rw [clauseB_def, forces_bigAnd_iff]
      intro φ hφ
      simp only [List.mem_map, List.mem_filter] at hφ
      rcases hφ with ⟨lam, _, rfl⟩
      intro Z _ hZimp
      by_contra hnot
      obtain ⟨E, hEZ, hE⟩ : lam ∈ R.trace Z.toSet := by simpa using hnot
      let Efin : MedvedevCarrier K := MedvedevCarrier.ofSet E
      have hZE : Z ≤ Efin := fun k hk ↦ hEZ (MedvedevCarrier.mem_ofSet_iff.mp hk)
      have htrE : R.trace Efin.toSet = Set.Ici lam :=
        MedvedevCarrier.toSet_ofSet E ▸ R.trace_eq_Ici_of_role hE
      have hEA : IntFormula.Forces R.traceValuation Efin (formulaA ts lam) := by
        rw [formulaA_def, forces_bigAnd_iff]
        intro ψ hψ
        simp only [List.mem_map, List.mem_filter] at hψ
        rcases hψ with ⟨d, ⟨_, hd⟩, rfl⟩
        rw [IntFormula.forces_var, WMRealization.mem_traceValuation_iff, htrE, Set.mem_Ici]
        exact of_decide_eq_true hd
      have hElam := hZimp hZE hEA
      rw [IntFormula.forces_var, WMRealization.mem_traceValuation_iff, htrE, Set.mem_Ici] at hElam
      exact hElam le_rfl
    · rw [clauseS_def, forces_bigAnd_iff]
      intro φ hφ
      rw [List.mem_map] at hφ
      rcases hφ with ⟨⟨a, b⟩, hab, rfl⟩
      intro Z _ hZpair
      by_contra hnor
      rw [IntFormula.forces_or, not_or] at hnor
      have ha : WMRole.mid a ∈ R.trace Z.toSet := by simpa using hnor.1
      have hb : WMRole.mid b ∈ R.trace Z.toSet := by simpa using hnor.2
      have hsub : Set.Ici (WMRole.mid a) ∪ Set.Ici (.mid b) ⊆ R.trace Z.toSet :=
        Set.union_subset (fun _ h ↦ R.trace_upper Z.toSet h ha)
          (fun _ h ↦ R.trace_upper Z.toSet h hb)
      have hsup : R.trace Z.toSet ⊆ Set.Ici (WMRole.mid a) ∪ Set.Ici (.mid b) := by
        intro d hd
        by_contra hdn
        rw [Set.mem_union, Set.mem_Ici, Set.mem_Ici, not_or] at hdn
        rw [formulaAPair_def, forces_bigAnd_iff] at hZpair
        exact hZpair (.var d) (List.mem_map.mpr ⟨d, List.mem_filter.mpr
          ⟨mem_wmRoleListOf_of_forall hts d, decide_eq_true hdn⟩, rfl⟩) hd
      exact R.not_exists_trace_eq_union (hdem.1 (a, b) hab)
        ⟨Z.toSet, Set.Subset.antisymm hsup hsub⟩
  have hroot := htop le_rfl hgamma
  rw [IntFormula.forces_var, WMRealization.mem_traceValuation_iff] at hroot
  have hsub : (MedvedevCarrier.univ : MedvedevCarrier K).toSet =
      ⟨Set.univ, Set.univ_nonempty⟩ := Subtype.ext (by ext k; simp)
  exact hroot ⟨_, Set.Subset.rfl, hsub ▸ R.h0_univ⟩

end ForwardRecognition

/-! ### Reverse Recognition and Carrier Lifting (`lem:G`, `lem:climb`, `prop:recognition-cone`,
`lem:carrier-lifting`) -/

section ReverseRecognition

/-- The set `G(X) = {λ ∈ P | X ⊮ e_λ}` of roles visible at world `X`. -/
def visibleRoles {T : Type u} {K : Type v}
    (V : WMRole T → UpperSet (MedvedevCarrier K)) (X : MedvedevCarrier K) : Set (WMRole T) :=
  {lam : WMRole T | ¬ IntFormula.Forces V X (.var lam)}

lemma visibleRoles_def {T : Type u} {K : Type v}
    (V : WMRole T → UpperSet (MedvedevCarrier K)) (X : MedvedevCarrier K) :
    visibleRoles V X = {lam : WMRole T | ¬ IntFormula.Forces V X (.var lam)} := by rfl

@[simp] lemma mem_visibleRoles_iff {T : Type u} {K : Type v}
    {V : WMRole T → UpperSet (MedvedevCarrier K)} {X : MedvedevCarrier K} {lam : WMRole T} :
    lam ∈ visibleRoles V X ↔ ¬ IntFormula.Forces V X (.var lam) := by rfl

/-- Monotonicity of visible role sets: `X ≤ Y` (meaning `Y ⊆ X`) yields `G(Y) ⊆ G(X)`
(`lem:G`). -/
theorem visibleRoles_mono {T : Type u} {K : Type v}
    (V : WMRole T → UpperSet (MedvedevCarrier K)) {X Y : MedvedevCarrier K} (hXY : X ≤ Y) :
    visibleRoles V Y ⊆ visibleRoles V X := fun _ hlam hX ↦ hlam (IntFormula.Forces.mono hXY hX)

/-- At any world forcing clause `(N)`, the visible role set is nonempty (`lem:G`). -/
theorem visibleRoles_nonempty {T : Type u} {K : Type v}
    {V : WMRole T → UpperSet (MedvedevCarrier K)} {X : MedvedevCarrier K} {ts : List T}
    (hN : IntFormula.Forces V X (clauseN ts)) : (visibleRoles V X).Nonempty := by
  rw [clauseN_def, IntFormula.forces_neg] at hN
  have hnot : ¬ IntFormula.Forces V X (formulaN ts) := hN le_rfl
  rw [formulaN_def, forces_bigAnd_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨φ, hφ, hnf⟩
  rw [List.mem_map] at hφ
  rcases hφ with ⟨r, _, rfl⟩
  exact ⟨r, hnf⟩

/-- At any world forcing clause `(O)`, the visible role set is an upper set (`lem:G`). -/
theorem visibleRoles_upper {T : Type u} [DecidableEq T] {K : Type v}
    {V : WMRole T → UpperSet (MedvedevCarrier K)} {X : MedvedevCarrier K}
    {ts : List T} (hts : IsRoleCovering ts) (hO : IntFormula.Forces V X (clauseO ts)) :
    IsUpperSet (visibleRoles V X) := by
  rw [clauseO_def, forces_bigAnd_iff] at hO
  have hmid_root : ∀ m : WMMid T,
      IntFormula.Forces V X (.var (.mid m)) → IntFormula.Forces V X (.var .root) := fun m hm ↦
    hO _ (List.mem_append_left _ (List.mem_map.mpr
      ⟨m, mem_wmMidListOf_of_forall hts m, rfl⟩)) le_rfl hm
  have hmax_mid : ∀ (m : WMMid T) (x : WMMax T), m.HasMax x →
      IntFormula.Forces V X (.var (.max x)) → IntFormula.Forces V X (.var (.mid m)) :=
    fun m x hmx hx ↦ hO _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨m, mem_wmMidListOf_of_forall hts m, List.mem_map.mpr ⟨x, List.mem_filter.mpr
        ⟨mem_wmMaxListOf_of_forall hts x, decide_eq_true hmx⟩, rfl⟩⟩)) le_rfl hx
  intro lam gam hle hlam hgam
  apply hlam
  cases lam with
  | root =>
    cases gam with
    | root => exact hgam
    | mid m => exact hmid_root m hgam
    | max x =>
      obtain ⟨m, hmx⟩ := x.exists_mid_hasMax
      exact hmid_root m (hmax_mid m x hmx hgam)
  | mid m =>
    cases gam with
    | root => cases WMRole.le_root_iff.mp hle
    | mid m' => obtain rfl : m = m' := WMRole.mid_le_mid_iff.mp hle; exact hgam
    | max x => exact hmax_mid m x (WMRole.mid_le_max_iff.mp hle) hgam
  | max x =>
    cases gam with
    | root => cases WMRole.le_root_iff.mp hle
    | mid m => exact (WMRole.not_max_le_mid x m hle).elim
    | max x' => obtain rfl : x = x' := WMRole.max_le_max_iff.mp hle; exact hgam

/-- Forcing a filtered variable conjunction `⋀_{p d} e_d` at `X` is equivalent to
`G(X) ⊆ {d | p d = false}` (`lem:G`). -/
theorem forces_bigAnd_filter_iff_visibleRoles_subset {T : Type u} {K : Type v}
    (V : WMRole T → UpperSet (MedvedevCarrier K)) (X : MedvedevCarrier K)
    {ts : List T} (hts : IsRoleCovering ts) (p : WMRole T → Bool) :
    IntFormula.Forces V X (bigAnd (((wmRoleListOf ts).filter p).map IntFormula.var)) ↔
      visibleRoles V X ⊆ {d : WMRole T | p d = false} := by
  rw [forces_bigAnd_iff]
  refine ⟨fun h d hd ↦ ?_, fun h φ hφ ↦ ?_⟩
  · by_contra hpf
    exact hd (h (.var d) (List.mem_map.mpr ⟨d, List.mem_filter.mpr
      ⟨mem_wmRoleListOf_of_forall hts d, Bool.eq_true_of_not_eq_false hpf⟩, rfl⟩))
  · simp only [List.mem_map, List.mem_filter] at hφ
    rcases hφ with ⟨d, ⟨_, hd⟩, rfl⟩
    by_contra hnd
    have hdf := h hnd
    rw [Set.mem_ofPred_eq, hd] at hdf
    cases hdf

/-- Principalization (`lem:climb`): if `λ ∈ G(X)`, some successor `Y ≥ X` satisfies `G(Y) = ↑λ`. -/
theorem exists_subset_visibleRoles_eq_Ici {T : Type u} [DecidableEq T] {K : Type v}
    {V : WMRole T → UpperSet (MedvedevCarrier K)} {X : MedvedevCarrier K}
    {ts : List T} (hts : IsRoleCovering ts)
    (hO : IntFormula.Forces V X (clauseO ts)) (hB : IntFormula.Forces V X (clauseB ts))
    {lam : WMRole T} (hlam : lam ∈ visibleRoles V X) :
    ∃ Y : MedvedevCarrier K, X ≤ Y ∧ visibleRoles V Y = Set.Ici lam := by
  by_cases hroot : lam = .root
  · subst hroot
    exact ⟨X, le_rfl, Set.Subset.antisymm (fun _ _ ↦ WMRole.root_le _)
      (fun gam _ ↦ visibleRoles_upper hts hO (WMRole.root_le gam) hlam)⟩
  · rw [clauseB_def, forces_bigAnd_iff] at hB
    have hB_lam := hB _ (List.mem_map.mpr ⟨lam, List.mem_filter.mpr
      ⟨mem_wmRoleListOf_of_forall hts lam, decide_eq_true hroot⟩, rfl⟩)
    have hnot_imp : ¬ IntFormula.Forces V X ((formulaA ts lam).imp (.var lam)) :=
      fun himp ↦ hlam (hB_lam le_rfl himp)
    rw [IntFormula.forces_imp] at hnot_imp
    push Not at hnot_imp
    obtain ⟨Y, hXY, hYA, hYlam⟩ := hnot_imp
    refine ⟨Y, hXY, Set.Subset.antisymm ?_
      (fun _ hgam ↦ visibleRoles_upper hts (IntFormula.Forces.mono hXY hO) hgam hYlam)⟩
    rw [formulaA_def, forces_bigAnd_filter_iff_visibleRoles_subset V Y hts] at hYA
    intro d hd
    have hfd := hYA hd
    rw [Set.mem_ofPred_eq, decide_eq_false_iff_not, not_not] at hfd
    exact hfd

section ConeRealization

private noncomputable def embedWorld {K : Type v} (W : MedvedevCarrier K)
    (A : {S : Set ↥W.carrier // S.Nonempty}) : MedvedevCarrier K where
  carrier := (A.1.toFinite.toFinset).map ⟨Subtype.val, Subtype.val_injective⟩
  nonempty := by
    obtain ⟨w, hw⟩ := A.2
    exact ⟨w.1, Finset.mem_map.mpr ⟨w, (Set.Finite.mem_toFinset _).mpr hw, rfl⟩⟩

private lemma mem_embedWorld_iff {K : Type v} (W : MedvedevCarrier K)
    (A : {S : Set ↥W.carrier // S.Nonempty}) (k : K) :
    k ∈ (embedWorld W A).carrier ↔ ∃ h : k ∈ W.carrier, (⟨k, h⟩ : ↥W.carrier) ∈ A.1 := by
  simp only [embedWorld, Finset.mem_map, Function.Embedding.coeFn_mk, Set.Finite.mem_toFinset]
  exact ⟨fun ⟨⟨k', hk'⟩, hw, hkk'⟩ ↦ hkk' ▸ ⟨hk', hw⟩,
    fun ⟨hk, hw⟩ ↦ ⟨⟨k, hk⟩, hw, rfl⟩⟩

private lemma world_le_embedWorld {K : Type v} (W : MedvedevCarrier K)
    (A : {S : Set ↥W.carrier // S.Nonempty}) : W ≤ embedWorld W A :=
  fun k hk ↦ ((mem_embedWorld_iff W A k).mp hk).1

private lemma embedWorld_le_iff {K : Type v} (W : MedvedevCarrier K)
    (A B : {S : Set ↥W.carrier // S.Nonempty}) :
    embedWorld W A ≤ embedWorld W B ↔ B.1 ⊆ A.1 := by
  simp only [MedvedevCarrier.le_iff, Finset.subset_iff, mem_embedWorld_iff]
  exact ⟨fun h ⟨k, hk⟩ hkB ↦ (h ⟨hk, hkB⟩).2, fun h _ ⟨hk, hkB⟩ ↦ ⟨hk, h hkB⟩⟩

private lemma embedWorld_univ {K : Type v} (W : MedvedevCarrier K) :
    embedWorld W ⟨Set.univ, let ⟨k, hk⟩ := W.nonempty; ⟨⟨k, hk⟩, Set.mem_univ _⟩⟩ = W := by
  ext k; simp [mem_embedWorld_iff]

private lemma embedWorld_singleton {K : Type v} (W : MedvedevCarrier K) (w : ↥W.carrier) :
    embedWorld W ⟨{w}, Set.singleton_nonempty w⟩ = MedvedevCarrier.singleton w.1 := by
  ext k
  rw [mem_embedWorld_iff, MedvedevCarrier.singleton_carrier, Finset.mem_singleton]
  exact ⟨fun ⟨_, hk⟩ ↦ congrArg Subtype.val hk, fun h ↦ h ▸ ⟨w.2, Set.mem_singleton w⟩⟩

private lemma singleton_world_eq {K : Type v} {k : K} {Y : MedvedevCarrier K}
    (hSY : MedvedevCarrier.singleton k ≤ Y) : Y = MedvedevCarrier.singleton k := by
  obtain ⟨y, hy⟩ := Y.nonempty
  have hyk : y = k := Finset.mem_singleton.mp (hSY hy)
  ext z
  exact ⟨fun hz ↦ hSY hz, fun hz ↦ by
    rw [MedvedevCarrier.singleton_carrier, Finset.mem_singleton] at hz
    exact hz ▸ hyk ▸ hy⟩

/-- Reverse recognition on the refuting world (`prop:recognition-cone`): if `W` forces
`Γ(P_D, D_D)` and fails `e_r`, then `(P_D, D_D)` admits a realization on `↥W.carrier`. -/
theorem realization_on_world_of_forces_gammaFormula
    {T : Type u} [DecidableEq T] {D : WangSystem T}
    {ts : List T} (hts : IsRoleCovering ts)
    {demands : List (WMMid T × WMMid T)} (hdem : IsDemandCovering D demands)
    {K : Type v} {V : WMRole T → UpperSet (MedvedevCarrier K)} {W : MedvedevCarrier K}
    (hΓ : IntFormula.Forces V W (gammaFormula ts demands))
    (hr : ¬ IntFormula.Forces V W (.var .root)) :
    ∃ _ : Nonempty ↥W.carrier, Nonempty (WMRealization D ↥W.carrier) := by
  classical
  have : Finite ↥W.carrier := Finset.finite_toSet W.carrier
  have : Nonempty ↥W.carrier := W.nonempty.coe_sort
  rw [gammaFormula_def, IntFormula.forces_and, IntFormula.forces_and, IntFormula.forces_and] at hΓ
  rcases hΓ with ⟨⟨hN, hO⟩, ⟨hB, hS⟩⟩
  let roleW : {S : Set ↥W.carrier // S.Nonempty} → Option (WMRole T) := fun A ↦
    if h : ∃ lam : WMRole T, visibleRoles V (embedWorld W A) = Set.Ici lam then
      some h.choose
    else none
  have roleW_eq_some_iff : ∀ (A : {S : Set ↥W.carrier // S.Nonempty}) (lam : WMRole T),
      roleW A = some lam ↔ visibleRoles V (embedWorld W A) = Set.Ici lam := by
    intro A lam
    dsimp only [roleW]
    split_ifs with hex
    · refine ⟨fun hA ↦ (Option.some.inj hA) ▸ hex.choose_spec, fun hv ↦ ?_⟩
      exact congrArg some (Set.Ici_inj.mp (hex.choose_spec.symm.trans hv))
    · exact ⟨fun hA ↦ hA.elim, fun hv ↦ (hex ⟨lam, hv⟩).elim⟩
  refine ⟨this, ⟨{
    role := roleW
    h0_univ := by
      rw [roleW_eq_some_iff, embedWorld_univ]
      exact Set.Subset.antisymm (fun _ _ ↦ WMRole.root_le _)
        (fun gam _ ↦ visibleRoles_upper hts hO (WMRole.root_le gam) hr)
    h0_singleton := fun w ↦ by
      let S : {S : Set ↥W.carrier // S.Nonempty} := ⟨{w}, Set.singleton_nonempty w⟩
      have hWS : W ≤ embedWorld W S := world_le_embedWorld W S
      obtain ⟨lam, hlam⟩ := visibleRoles_nonempty (IntFormula.Forces.mono hWS hN)
      obtain ⟨Y, hSY, hY⟩ := exists_subset_visibleRoles_eq_Ici hts
        (IntFormula.Forces.mono hWS hO) (IntFormula.Forces.mono hWS hB) hlam
      have hvisS : visibleRoles V (embedWorld W S) = Set.Ici lam := by
        rw [embedWorld_singleton] at hSY ⊢
        rw [singleton_world_eq hSY] at hY
        exact hY
      have hmax : IsMax lam := by
        intro gam hlg
        obtain ⟨Y', hSY', hY'⟩ := exists_subset_visibleRoles_eq_Ici hts
          (IntFormula.Forces.mono hWS hO) (IntFormula.Forces.mono hWS hB)
          (hvisS.symm ▸ Set.mem_Ici.mpr hlg)
        have hY'eq : visibleRoles V (embedWorld W S) = Set.Ici gam := by
          rw [embedWorld_singleton] at hSY' ⊢
          rw [singleton_world_eq hSY'] at hY'
          exact hY'
        exact (Set.Ici_inj.mp (hY'eq.symm.trans hvisS)).le
      obtain ⟨x, rfl⟩ := WMRole.isMax_iff_exists_max.mp hmax
      exact ⟨x, (roleW_eq_some_iff S (.max x)).mpr hvisS⟩
    h1a := fun A lam gam hA hle ↦ by
      have hWA := world_le_embedWorld W A
      obtain ⟨Y, hAY, hY⟩ := exists_subset_visibleRoles_eq_Ici hts
        (IntFormula.Forces.mono hWA hO) (IntFormula.Forces.mono hWA hB)
        (((roleW_eq_some_iff A lam).mp hA).symm ▸ Set.mem_Ici.mpr hle)
      have hYW : Y.carrier ⊆ W.carrier := Finset.Subset.trans hAY hWA
      let C : Set ↥W.carrier := {w : ↥W.carrier | w.1 ∈ Y.carrier}
      have hC : C.Nonempty := let ⟨k, hk⟩ := Y.nonempty; ⟨⟨k, hYW hk⟩, hk⟩
      have hembC : embedWorld W ⟨C, hC⟩ = Y := by
        ext k; rw [mem_embedWorld_iff]; exact ⟨fun ⟨_, hk⟩ ↦ hk, fun hk ↦ ⟨hYW hk, hk⟩⟩
      exact ⟨C, hC, fun w hw ↦ ((mem_embedWorld_iff W A w.1).mp (hAY hw)).2,
        (roleW_eq_some_iff ⟨C, hC⟩ gam).mpr (hembC ▸ hY)⟩
    h1b := fun A B lam gam hA hB hBA ↦ by
      have hsub := visibleRoles_mono V ((embedWorld_le_iff W A B).mpr hBA)
      rw [(roleW_eq_some_iff A lam).mp hA, (roleW_eq_some_iff B gam).mp hB] at hsub
      exact Set.Ici_subset_Ici.mp hsub
    h2 := fun lam gam hd X Y hX hY ↦ by
      let U : {S : Set ↥W.carrier // S.Nonempty} := ⟨X.1 ∪ Y.1, X.2.mono Set.subset_union_left⟩
      have hWU := world_le_embedWorld W U
      have hsub : Set.Ici (WMRole.mid lam) ∪ Set.Ici (.mid gam) ⊆
          visibleRoles V (embedWorld W U) := by
        rw [← (roleW_eq_some_iff X (.mid lam)).mp hX,
          ← (roleW_eq_some_iff Y (.mid gam)).mp hY]
        exact Set.union_subset
          (visibleRoles_mono V ((embedWorld_le_iff W U X).mpr Set.subset_union_left))
          (visibleRoles_mono V ((embedWorld_le_iff W U Y).mpr Set.subset_union_right))
      have hnot_sub : ¬ (visibleRoles V (embedWorld W U) ⊆
          Set.Ici (WMRole.mid lam) ∪ Set.Ici (.mid gam)) := by
        intro hsup
        have hS_U := IntFormula.Forces.mono hWU hS
        rw [clauseS_def, forces_bigAnd_iff] at hS_U
        have check_imp : ∀ a b : WMMid T, (a, b) ∈ demands →
            visibleRoles V (embedWorld W U) ⊆ Set.Ici (.mid a) ∪ Set.Ici (.mid b) →
            WMRole.mid a ∈ visibleRoles V (embedWorld W U) →
            WMRole.mid b ∈ visibleRoles V (embedWorld W U) → False := by
          intro a b hab hsub_ab ha hb
          have hmem : (formulaAPair ts (.mid a) (.mid b)).imp
              ((IntFormula.var (.mid a)).or (IntFormula.var (.mid b))) ∈
              demands.map (fun p ↦ (formulaAPair ts (.mid p.1) (.mid p.2)).imp
                ((IntFormula.var (.mid p.1)).or (IntFormula.var (.mid p.2)))) :=
            List.mem_map.mpr ⟨(a, b), hab, rfl⟩
          have hA : IntFormula.Forces V (embedWorld W U) (formulaAPair ts (.mid a) (.mid b)) := by
            rw [formulaAPair_def, forces_bigAnd_filter_iff_visibleRoles_subset V _ hts]
            intro d hd
            rw [Set.mem_ofPred_eq, decide_eq_false_iff_not]
            rcases hsub_ab hd with h1 | h2
            · exact fun ⟨hl, _⟩ ↦ hl (Set.mem_Ici.mp h1)
            · exact fun ⟨_, hr⟩ ↦ hr (Set.mem_Ici.mp h2)
          rcases hS_U _ hmem le_rfl hA with hfa | hfb
          exacts [ha hfa, hb hfb]
        rcases hdem.2 lam gam hd with hlg | hgl
        · exact check_imp lam gam hlg hsup
            (hsub (Or.inl (Set.mem_Ici.mpr le_rfl))) (hsub (Or.inr (Set.mem_Ici.mpr le_rfl)))
        · exact check_imp gam lam hgl (Set.union_comm _ _ ▸ hsup)
            (hsub (Or.inr (Set.mem_Ici.mpr le_rfl))) (hsub (Or.inl (Set.mem_Ici.mpr le_rfl)))
      obtain ⟨delta, hd_in, hd_out⟩ :=
        Set.exists_of_ssubset (hsub.ssubset_of_not_subset hnot_sub)
      rw [Set.mem_union, Set.mem_Ici, Set.mem_Ici, not_or] at hd_out
      obtain ⟨Rworld, hUR, hRvis⟩ := exists_subset_visibleRoles_eq_Ici hts
        (IntFormula.Forces.mono hWU hO) (IntFormula.Forces.mono hWU hB) hd_in
      have hRW : Rworld.carrier ⊆ W.carrier := Finset.Subset.trans hUR hWU
      let Z : Set ↥W.carrier := {w : ↥W.carrier | w.1 ∈ Rworld.carrier}
      have hZ : Z.Nonempty := let ⟨k, hk⟩ := Rworld.nonempty; ⟨⟨k, hRW hk⟩, hk⟩
      have hembZ : embedWorld W ⟨Z, hZ⟩ = Rworld := by
        ext k; rw [mem_embedWorld_iff]; exact ⟨fun ⟨_, hk⟩ ↦ hk, fun hk ↦ ⟨hRW hk, hk⟩⟩
      exact ⟨Z, hZ, delta, fun w hw ↦ ((mem_embedWorld_iff W U w.1).mp (hUR hw)).2,
        (roleW_eq_some_iff ⟨Z, hZ⟩ delta).mpr (hembZ ▸ hRvis), hd_out.1, hd_out.2⟩
  }⟩⟩

end ConeRealization

section CarrierLifting

private lemma image_inter_preimage {L : Type w} {K : Type v} (q : L → K)
    {A : Set L} {C : Set K} (hCA : C ⊆ q '' A) : q '' (A ∩ q ⁻¹' C) = C := by
  ext c
  refine ⟨?_, fun hc ↦ ?_⟩
  · rintro ⟨_, ⟨_, hql⟩, rfl⟩
    exact hql
  · obtain ⟨l, hlA, rfl⟩ := hCA hc
    exact ⟨l, ⟨hlA, hc⟩, rfl⟩

/-- Lifting a finite realization along a surjection `q : L → K` (`lem:carrier-lifting`). -/
def WMRealization.liftSurjection {T : Type u} {D : WangSystem T}
    {K : Type v} {L : Type w} [Finite K] [Nonempty K] [Finite L] [Nonempty L]
    (q : L → K) (hq : Function.Surjective q) (R : WMRealization D K) :
    WMRealization D L where
  role X := R.role ⟨q '' X.1, X.2.image q⟩
  h0_univ := by
    have hsub : (⟨q '' Set.univ, Set.univ_nonempty.image q⟩ :
        {A : Set K // A.Nonempty}) = ⟨Set.univ, Set.univ_nonempty⟩ :=
      Subtype.ext (Set.image_univ_of_surjective hq)
    exact hsub ▸ R.h0_univ
  h0_singleton l := by
    have hsub : (⟨q '' ({l} : Set L), (Set.singleton_nonempty l).image q⟩ :
        {A : Set K // A.Nonempty}) = ⟨{q l}, Set.singleton_nonempty (q l)⟩ :=
      Subtype.ext Set.image_singleton
    exact hsub ▸ R.h0_singleton (q l)
  h1a A lam gam hA hle := by
    obtain ⟨C, hC, hCA, hCr⟩ := R.h1a ⟨q '' A.1, A.2.image q⟩ lam gam hA hle
    have himg := image_inter_preimage q hCA
    have hY : (A.1 ∩ q ⁻¹' C).Nonempty := by
      obtain ⟨c, hc⟩ := hC; rw [← himg] at hc; obtain ⟨l, hl, _⟩ := hc; exact ⟨l, hl⟩
    have hsub : (⟨q '' (A.1 ∩ q ⁻¹' C), hY.image q⟩ :
        {A : Set K // A.Nonempty}) = ⟨C, hC⟩ := Subtype.ext himg
    exact ⟨A.1 ∩ q ⁻¹' C, hY, Set.inter_subset_left, hsub ▸ hCr⟩
  h1b A B lam gam hA hB hBA :=
    R.h1b ⟨q '' A.1, A.2.image q⟩ ⟨q '' B.1, B.2.image q⟩ lam gam hA hB (Set.image_mono hBA)
  h2 lam gam hd X Y hX hY := by
    obtain ⟨Rset, hR, delta, hRsub, hRr, hnl, hnr⟩ :=
      R.h2 lam gam hd ⟨q '' X.1, X.2.image q⟩ ⟨q '' Y.1, Y.2.image q⟩ hX hY
    have himg := image_inter_preimage q (show Rset ⊆ q '' (X.1 ∪ Y.1) by rwa [Set.image_union])
    have hZ : ((X.1 ∪ Y.1) ∩ q ⁻¹' Rset).Nonempty := by
      obtain ⟨c, hc⟩ := hR; rw [← himg] at hc; obtain ⟨l, hl, _⟩ := hc; exact ⟨l, hl⟩
    have hsub : (⟨q '' ((X.1 ∪ Y.1) ∩ q ⁻¹' Rset), hZ.image q⟩ :
        {A : Set K // A.Nonempty}) = ⟨Rset, hR⟩ := Subtype.ext himg
    exact ⟨(X.1 ∪ Y.1) ∩ q ⁻¹' Rset, hZ, delta, Set.inter_subset_left, hsub ▸ hRr, hnl, hnr⟩

end CarrierLifting

end ReverseRecognition

/-! ### Fixed-Carrier and Finite Recognition Theorems (`thm:recognition`,
`cor:recognition-finite`) -/

section MainRecognition

/-- Recognition on a fixed finite nonempty carrier `K` (`thm:recognition`) for explicit covering
lists `ts` and `demands`. -/
theorem kripkeInvalid_alphaRole_iff_nonempty_realization
    {T : Type u} [DecidableEq T] {D : WangSystem T}
    {ts : List T} (hts : IsRoleCovering ts)
    {demands : List (WMMid T × WMMid T)} (hdem : IsDemandCovering D demands)
    (K : Type v) [Finite K] [Nonempty K] :
    ¬ IntFormula.KripkeValidOn (MedvedevCarrier K) (alphaRole ts demands) ↔
      Nonempty (WMRealization D K) := by
  refine ⟨fun hinv ↦ ?_, fun ⟨R⟩ ↦ kripkeInvalid_alphaRole_of_realization hts hdem R⟩
  classical
  rw [IntFormula.kripkeValidOn_iff] at hinv
  push Not at hinv
  obtain ⟨V, hV⟩ := hinv
  rw [IntFormula.validInKripke_iff] at hV
  push Not at hV
  obtain ⟨X, hX⟩ := hV
  rw [alphaRole_def, IntFormula.forces_imp] at hX
  push Not at hX
  obtain ⟨W, _, hWΓ, hWr⟩ := hX
  obtain ⟨hneW, ⟨RW⟩⟩ := realization_on_world_of_forces_gammaFormula hts hdem hWΓ hWr
  have : Finite ↥W.carrier := Finset.finite_toSet W.carrier
  have : Nonempty ↥W.carrier := hneW
  obtain ⟨w₀⟩ := hneW
  let q : K → ↥W.carrier := fun k ↦ if hk : k ∈ W.carrier then ⟨k, hk⟩ else w₀
  exact ⟨RW.liftSurjection q (fun w ↦ ⟨w.1, by simp [q, w.2]⟩)⟩

/-- Recognition on `MedvedevFrame (n + 1)` for `alphaRole ts demands` (`thm:recognition`). -/
theorem kripkeInvalid_medvedevFrame_alphaRole_iff_nonempty_realization
    {T : Type u} [DecidableEq T] {D : WangSystem T}
    {ts : List T} (hts : IsRoleCovering ts)
    {demands : List (WMMid T × WMMid T)} (hdem : IsDemandCovering D demands) (n : ℕ) :
    ¬ IntFormula.KripkeValidOn (MedvedevFrame (n + 1)) (alphaRole ts demands) ↔
      Nonempty (WMRealization D (Fin (n + 1))) := by
  rw [← kripkeValidOn_orderIso (orderIsoMedvedevFrame (Equiv.refl (Fin (n + 1))))]
  exact kripkeInvalid_alphaRole_iff_nonempty_realization hts hdem (Fin (n + 1))

/-- Recognition on `MedvedevCarrier K` for `alphaNat ts demands enc` (`thm:recognition`). -/
theorem kripkeInvalid_alphaNat_iff_nonempty_realization
    {T : Type u} [DecidableEq T] {D : WangSystem T}
    {ts : List T} (hts : IsRoleCovering ts)
    {demands : List (WMMid T × WMMid T)} (hdem : IsDemandCovering D demands)
    {enc : WMRole T → ℕ} (henc : Function.Injective enc)
    (K : Type v) [Finite K] [Nonempty K] :
    ¬ IntFormula.KripkeValidOn (MedvedevCarrier K) (alphaNat ts demands enc) ↔
      Nonempty (WMRealization D K) := by
  rw [alphaNat_def, kripkeValidOn_map_of_injective henc]
  exact kripkeInvalid_alphaRole_iff_nonempty_realization hts hdem K

/-- Recognition on `MedvedevFrame (n + 1)` for `alphaNat ts demands enc` (`thm:recognition`). -/
theorem kripkeInvalid_medvedevFrame_alphaNat_iff_nonempty_realization
    {T : Type u} [DecidableEq T] {D : WangSystem T}
    {ts : List T} (hts : IsRoleCovering ts)
    {demands : List (WMMid T × WMMid T)} (hdem : IsDemandCovering D demands)
    {enc : WMRole T → ℕ} (henc : Function.Injective enc) (n : ℕ) :
    ¬ IntFormula.KripkeValidOn (MedvedevFrame (n + 1)) (alphaNat ts demands enc) ↔
      Nonempty (WMRealization D (Fin (n + 1))) := by
  rw [alphaNat_def, kripkeValidOn_map_of_injective henc]
  exact kripkeInvalid_medvedevFrame_alphaRole_iff_nonempty_realization hts hdem n

/-- Fixed-carrier recognition for `recognizingRoleFormula D` on any `K` (`thm:recognition`). -/
theorem kripkeInvalid_recognizingRoleFormula_iff_nonempty_realization
    {T : Type u} [Finite T] (D : WangSystem T) (K : Type v) [Finite K] [Nonempty K] :
    ¬ IntFormula.KripkeValidOn (MedvedevCarrier K) (recognizingRoleFormula D) ↔
      Nonempty (WMRealization D K) := by
  let _ := Classical.decEq T
  exact kripkeInvalid_alphaRole_iff_nonempty_realization
    (isRoleCovering_canonicalTileList T) (isDemandCovering_canonicalDemandsList D) K

/-- Fixed-carrier recognition for `(recognizingRoleFormula D).map enc` on `MedvedevFrame (n + 1)`
(`thm:recognition`). -/
theorem kripkeInvalid_medvedevFrame_recognizingFormula_iff_nonempty_realization
    {T : Type u} [Finite T] (D : WangSystem T)
    {enc : WMRole T → ℕ} (henc : Function.Injective enc) (n : ℕ) :
    ¬ IntFormula.KripkeValidOn (MedvedevFrame (n + 1)) ((recognizingRoleFormula D).map enc) ↔
      Nonempty (WMRealization D (Fin (n + 1))) := by
  rw [kripkeValidOn_map_of_injective henc,
    ← kripkeValidOn_orderIso (orderIsoMedvedevFrame (Equiv.refl (Fin (n + 1))))]
  exact kripkeInvalid_recognizingRoleFormula_iff_nonempty_realization D (Fin (n + 1))

/-- Finite recognition (`cor:recognition-finite`, first part) for `alphaRole ts demands`. -/
theorem hasFiniteRealization_iff_exists_kripkeInvalid_alphaRole
    {T : Type u} [DecidableEq T] {D : WangSystem T}
    {ts : List T} (hts : IsRoleCovering ts)
    {demands : List (WMMid T × WMMid T)} (hdem : IsDemandCovering D demands) :
    HasFiniteRealization D ↔
      ∃ n : ℕ, 0 < n ∧ ¬ IntFormula.KripkeValidOn (MedvedevFrame n) (alphaRole ts demands) := by
  rw [hasFiniteRealization_iff_exists_fin]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n + 1, Nat.succ_pos n,
      (kripkeInvalid_medvedevFrame_alphaRole_iff_nonempty_realization hts hdem n).mpr hn⟩,
    fun ⟨n, hpos, hinv⟩ ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  exact ⟨m, (kripkeInvalid_medvedevFrame_alphaRole_iff_nonempty_realization hts hdem m).mp hinv⟩

/-- Finite recognition (`cor:recognition-finite`, first part) for `alphaNat ts demands enc`. -/
theorem hasFiniteRealization_iff_exists_kripkeInvalid_alphaNat
    {T : Type u} [DecidableEq T] {D : WangSystem T}
    {ts : List T} (hts : IsRoleCovering ts)
    {demands : List (WMMid T × WMMid T)} (hdem : IsDemandCovering D demands)
    {enc : WMRole T → ℕ} (henc : Function.Injective enc) :
    HasFiniteRealization D ↔
      ∃ n : ℕ, 0 < n ∧ ¬ IntFormula.KripkeValidOn (MedvedevFrame n)
        (alphaNat ts demands enc) := by
  simp only [alphaNat_def, kripkeValidOn_map_of_injective henc]
  exact hasFiniteRealization_iff_exists_kripkeInvalid_alphaRole hts hdem

/-- Finite recognition in terms of non-membership in `mlLogic` for `alphaNat ts demands enc`. -/
theorem hasFiniteRealization_iff_alphaNat_not_mem_mlLogic
    {T : Type u} [DecidableEq T] {D : WangSystem T}
    {ts : List T} (hts : IsRoleCovering ts)
    {demands : List (WMMid T × WMMid T)} (hdem : IsDemandCovering D demands)
    {enc : WMRole T → ℕ} (henc : Function.Injective enc) :
    HasFiniteRealization D ↔ alphaNat ts demands enc ∉ mlLogic := by
  rw [mem_mlLogic_iff]
  push Not
  exact hasFiniteRealization_iff_exists_kripkeInvalid_alphaNat hts hdem henc

/-- Finite recognition (`cor:recognition-finite`, first part) for
`(recognizingRoleFormula D).map enc`. -/
theorem hasFiniteRealization_iff_exists_kripkeInvalid_recognizingFormula
    {T : Type u} [Finite T] (D : WangSystem T)
    {enc : WMRole T → ℕ} (henc : Function.Injective enc) :
    HasFiniteRealization D ↔
      ∃ n : ℕ, 0 < n ∧
        ¬ IntFormula.KripkeValidOn (MedvedevFrame n) ((recognizingRoleFormula D).map enc) := by
  let _ := Classical.decEq T
  exact hasFiniteRealization_iff_exists_kripkeInvalid_alphaNat
    (isRoleCovering_canonicalTileList T) (isDemandCovering_canonicalDemandsList D) henc

/-- Finite recognition in terms of non-membership in `mlLogic` for
`(recognizingRoleFormula D).map enc`. -/
theorem hasFiniteRealization_iff_recognizingFormula_not_mem_mlLogic
    {T : Type u} [Finite T] (D : WangSystem T)
    {enc : WMRole T → ℕ} (henc : Function.Injective enc) :
    HasFiniteRealization D ↔ (recognizingRoleFormula D).map enc ∉ mlLogic := by
  rw [mem_mlLogic_iff]
  push Not
  exact hasFiniteRealization_iff_exists_kripkeInvalid_recognizingFormula D henc

/-- Upward closure of finite realization sizes (`cor:recognition-finite`): if `WM(D)` has a
realization on `Fin (m + 1)` and `m ≤ n`, then it has a realization on `Fin (n + 1)`. -/
theorem nonempty_realization_fin_mono {T : Type u} {D : WangSystem T} {m n : ℕ} (hmn : m ≤ n) :
    Nonempty (WMRealization D (Fin (m + 1))) → Nonempty (WMRealization D (Fin (n + 1))) := by
  rintro ⟨R⟩
  let q : Fin (n + 1) → Fin (m + 1) := fun i ↦ if h : i.1 < m + 1 then ⟨i.1, h⟩ else 0
  have hq : Function.Surjective q := fun j ↦ by
    refine ⟨⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_succ hmn)⟩, ?_⟩
    dsimp only [q]
    split_ifs with h
    · rfl
    · exact absurd j.2 h
  exact ⟨R.liftSurjection q hq⟩

/-- Every finite realization on `Fin (n + 1)` satisfies `2 ≤ n + 1` (`cor:recognition-finite`). -/
theorem two_le_of_realization_fin {T : Type u} {D : WangSystem T} {n : ℕ}
    (h : Nonempty (WMRealization D (Fin (n + 1)))) : 2 ≤ n + 1 := by
  obtain ⟨R⟩ := h
  have : Nontrivial (Fin (n + 1)) := R.nontrivial_carrier
  have hlt : 1 < Fintype.card (Fin (n + 1)) := Fintype.one_lt_card
  rwa [Fintype.card_fin] at hlt

/-- Threshold characterization of realizable carrier sizes (`cor:recognition-finite`): if `D` has
a finite realization, the realizable `Fin n` sizes are exactly `{n | n₀ ≤ n}` for some
`n₀ ≥ 2`. -/
theorem exists_threshold_realization_fin {T : Type u} {D : WangSystem T}
    (h : HasFiniteRealization D) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ n : ℕ, (∃ _ : Nonempty (Fin n), Nonempty (WMRealization D (Fin n))) ↔ n₀ ≤ n := by
  classical
  have hex : ∃ n : ℕ, ∃ _ : Nonempty (Fin n), Nonempty (WMRealization D (Fin n)) := by
    obtain ⟨m, hm⟩ := (hasFiniteRealization_iff_exists_fin D).mp h
    exact ⟨m + 1, inferInstance, hm⟩
  let n₀ := Nat.find hex
  obtain ⟨hn₀_ne, hn₀_R⟩ := Nat.find_spec hex
  have hn₀_pos : 0 < n₀ := Fin.pos_iff_nonempty.mpr hn₀_ne
  obtain ⟨m₀, hm₀⟩ := Nat.exists_eq_succ_of_ne_zero hn₀_pos.ne'
  change n₀ = m₀ + 1 at hm₀
  obtain ⟨R₀⟩ := hn₀_R
  have hm₀_R : Nonempty (WMRealization D (Fin (m₀ + 1))) :=
    ⟨R₀.liftSurjection (finCongr hm₀.symm) (finCongr hm₀.symm).surjective⟩
  have h2 : 2 ≤ n₀ := by rw [hm₀]; exact two_le_of_realization_fin hm₀_R
  refine ⟨n₀, h2, fun n ↦ ⟨fun hn ↦ Nat.find_min' hex hn, fun hn ↦ ?_⟩⟩
  have hn_pos : 0 < n := lt_of_lt_of_le (by omega) hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
  exact ⟨inferInstance, nonempty_realization_fin_mono (by omega : m₀ ≤ m) hm₀_R⟩

/-- Threshold characterization on finite Medvedev frames (`cor:recognition-finite`). -/
theorem exists_threshold_kripkeInvalid_medvedevFrame
    {T : Type u} [DecidableEq T] {D : WangSystem T}
    {ts : List T} (hts : IsRoleCovering ts)
    {demands : List (WMMid T × WMMid T)} (hdem : IsDemandCovering D demands)
    (h : HasFiniteRealization D) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ,
      (0 < n ∧ ¬ IntFormula.KripkeValidOn (MedvedevFrame n) (alphaRole ts demands)) ↔
        n₀ ≤ n := by
  obtain ⟨n₀, h2, hiff⟩ := exists_threshold_realization_fin h
  refine ⟨n₀, h2, fun n ↦ ?_⟩
  rw [← hiff n]
  refine ⟨fun ⟨hpos, hinv⟩ ↦ ?_, fun ⟨hne, hR⟩ ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    exact ⟨inferInstance,
      (kripkeInvalid_medvedevFrame_alphaRole_iff_nonempty_realization hts hdem m).mp hinv⟩
  · have hpos : 0 < n := Fin.pos_iff_nonempty.mpr hne
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    exact ⟨Nat.succ_pos m,
      (kripkeInvalid_medvedevFrame_alphaRole_iff_nonempty_realization hts hdem m).mpr hR⟩

end MainRecognition

end Papers.arxiv_2609_11576
