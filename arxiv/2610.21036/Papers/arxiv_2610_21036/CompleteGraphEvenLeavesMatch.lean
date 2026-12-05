module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangxu Kong, "Linear bounds for
   rich-neighbor edge-colorings", arXiv:2610.21036, https://arxiv.org/abs/2610.21036. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21036.CompleteGraphEvenLeavesCyc

import Mathlib.Tactic.FinCases

/-!
# Matching Partition and Palette Bounds for Construction II (`arXiv:2610.21036`)

Top-level matching-partition context `EvenLeavesCtx`, edge-disjoint matching family `evenM`, and
vertex-palette adjacency properties on `EvenVert h` for Construction II (`\label{c-even-leaves}`,
Section 3.3) of Jiangxu Kong, "Linear bounds for rich-neighbor edge-colorings"
(`arXiv:2610.21036`), formalized under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_21036

open SimpleGraph (completeGraph)

section EvenLeavesMatch

/-! ### 1. Leaf Vertex Sets and Embeddings -/

/-- The leaf set `A = {.inA s i}` in `EvenVert h`. -/
def evenASet (h : ℕ) : Finset (EvenVert h) :=
  Finset.univ.image fun p : Bool × Fin (h - 1) ↦ .inA p.1 p.2

/-- Definitional unfolding of `evenASet`. -/
theorem evenASet_def (h : ℕ) :
    evenASet h = Finset.univ.image fun p : Bool × Fin (h - 1) ↦ .inA p.1 p.2 := by rfl

/-- Membership characterization for `evenASet`. -/
@[simp] theorem mem_evenASet {h : ℕ} {v : EvenVert h} :
    v ∈ evenASet h ↔ ∃ s i, v = .inA s i := by
  simp only [evenASet_def, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  exact ⟨fun ⟨s, i, h'⟩ ↦ ⟨s, i, h'.symm⟩, fun ⟨s, i, h'⟩ ↦ ⟨s, i, h'.symm⟩⟩

/-- The leaf set `B = {.inB s i}` in `EvenVert h`. -/
def evenBSet (h : ℕ) : Finset (EvenVert h) :=
  Finset.univ.image fun p : Bool × Fin (h - 1) ↦ .inB p.1 p.2

/-- Definitional unfolding of `evenBSet`. -/
theorem evenBSet_def (h : ℕ) :
    evenBSet h = Finset.univ.image fun p : Bool × Fin (h - 1) ↦ .inB p.1 p.2 := by rfl

/-- Membership characterization for `evenBSet`. -/
@[simp] theorem mem_evenBSet {h : ℕ} {v : EvenVert h} :
    v ∈ evenBSet h ↔ ∃ s i, v = .inB s i := by
  simp only [evenBSet_def, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  exact ⟨fun ⟨s, i, h'⟩ ↦ ⟨s, i, h'.symm⟩, fun ⟨s, i, h'⟩ ↦ ⟨s, i, h'.symm⟩⟩

/-- Distinguished half-leaf subset `A₁ = {.inA true i}` used in `switchedBipartiteGraph`. -/
def evenA₁ (h : ℕ) : Finset (EvenVert h) :=
  Finset.univ.image fun i : Fin (h - 1) ↦ .inA true i

private lemma evenA₁_def (h : ℕ) :
    evenA₁ h = Finset.univ.image fun i : Fin (h - 1) ↦ .inA true i := by rfl

/-- Distinguished half-leaf subset `B₁ = {.inB true i}` used in `switchedBipartiteGraph`. -/
def evenB₁ (h : ℕ) : Finset (EvenVert h) :=
  Finset.univ.image fun i : Fin (h - 1) ↦ .inB true i

private lemma evenB₁_def (h : ℕ) :
    evenB₁ h = Finset.univ.image fun i : Fin (h - 1) ↦ .inB true i := by rfl

private lemma mem_evenA₁ {h : ℕ} {v : EvenVert h} : v ∈ evenA₁ h ↔ ∃ i, v = .inA true i := by
  simp only [evenA₁_def, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, h'⟩ ↦ ⟨i, h'.symm⟩, fun ⟨i, h'⟩ ↦ ⟨i, h'.symm⟩⟩

private lemma mem_evenB₁ {h : ℕ} {v : EvenVert h} : v ∈ evenB₁ h ↔ ∃ i, v = .inB true i := by
  simp only [evenB₁_def, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, h'⟩ ↦ ⟨i, h'.symm⟩, fun ⟨i, h'⟩ ↦ ⟨i, h'.symm⟩⟩

/-- Disjointness of `evenASet h` and `evenBSet h`. -/
theorem evenASet_disj_evenBSet (h : ℕ) : Disjoint (evenASet h) (evenBSet h) :=
  Finset.disjoint_left.mpr fun _ hpA hpB ↦ by
    obtain ⟨_, _, rfl⟩ := mem_evenASet.mp hpA
    obtain ⟨_, _, h'⟩ := mem_evenBSet.mp hpB; cases h'

/-- Cardinality of `evenASet h` for `1 ≤ h`: `2 * h - 2`. -/
theorem evenASet_card {h : ℕ} (hh : 1 ≤ h) : (evenASet h).card = 2 * h - 2 := by
  rw [evenASet_def, Finset.card_image_of_injective _ (fun ⟨_, _⟩ ⟨_, _⟩ h' ↦ by cases h'; rfl),
    Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; omega

/-- Cardinality of `evenBSet h` for `1 ≤ h`: `2 * h - 2`. -/
theorem evenBSet_card {h : ℕ} (hh : 1 ≤ h) : (evenBSet h).card = 2 * h - 2 := by
  rw [evenBSet_def, Finset.card_image_of_injective _ (fun ⟨_, _⟩ ⟨_, _⟩ h' ↦ by cases h'; rfl),
    Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; omega

private def evenACMap {h : ℕ} (hh : 3 ≤ h) : EvenCycDom h → EvenVert h
  | .z => .b | .x => .x | .L s i => .inA s i
  | .O j => .inB (chosenIdx hh j).1 (chosenIdx hh j).2 | .C s j => .inC s j

private def evenBCMap {h : ℕ} (hh : 3 ≤ h) : EvenCycDom h → EvenVert h
  | .z => .a | .x => .x | .L s i => .inB s i
  | .O j => .inA (chosenIdx hh j).1 (chosenIdx hh j).2 | .C s j => .inC s j

private def evenSAMap (h : ℕ) : EvenStarDom h → EvenVert h
  | .z => .b | .c => .c | .x => .x | .L s i => .inA s i | .C j => .inC false j

private def evenSBMap (h : ℕ) : EvenStarDom h → EvenVert h
  | .z => .a | .c => .c | .x => .x | .L s i => .inB (!s) i | .C j => .inC true j

private def evenιAC {h : ℕ} (hh : 3 ≤ h) : EvenCycDom h ↪ EvenVert h :=
  ⟨evenACMap hh, fun d₁ d₂ h' ↦ by
    cases d₁ <;> cases d₂ <;> dsimp only [evenACMap] at h'
    all_goals first
      | (cases h'; done)
      | (cases h'; rfl)
      | (have h'' := EvenVert.inB.inj h'
         exact congrArg EvenCycDom.O (chosenIdx_inj hh (Prod.ext h''.1 h''.2)))⟩

private def evenιBC {h : ℕ} (hh : 3 ≤ h) : EvenCycDom h ↪ EvenVert h :=
  ⟨evenBCMap hh, fun d₁ d₂ h' ↦ by
    cases d₁ <;> cases d₂ <;> dsimp only [evenBCMap] at h'
    all_goals first
      | (cases h'; done)
      | (cases h'; rfl)
      | (have h'' := EvenVert.inA.inj h'
         exact congrArg EvenCycDom.O (chosenIdx_inj hh (Prod.ext h''.1 h''.2)))⟩

private def evenιSA (h : ℕ) : EvenStarDom h ↪ EvenVert h :=
  ⟨evenSAMap h, fun d₁ d₂ h' ↦ by
    cases d₁ <;> cases d₂ <;> dsimp only [evenSAMap] at h'
    all_goals first
      | (cases h'; done)
      | (cases h'; rfl)⟩

private def evenιSB (h : ℕ) : EvenStarDom h ↪ EvenVert h :=
  ⟨evenSBMap h, fun d₁ d₂ h' ↦ by
    cases d₁ <;> cases d₂ <;> dsimp only [evenSBMap] at h'
    all_goals first
      | (cases h'; done)
      | (cases h'; rfl)
      | (have h'' := EvenVert.inB.inj h'; rw [Bool.not_inj h''.1, h''.2])⟩

private lemma evenιAC_apply {h : ℕ} (hh : 3 ≤ h) (d : EvenCycDom h) :
    evenιAC hh d = evenACMap hh d := rfl
private lemma evenιBC_apply {h : ℕ} (hh : 3 ≤ h) (d : EvenCycDom h) :
    evenιBC hh d = evenBCMap hh d := rfl
private lemma evenιSA_apply (h : ℕ) (d : EvenStarDom h) : evenιSA h d = evenSAMap h d := rfl
private lemma evenιSB_apply (h : ℕ) (d : EvenStarDom h) : evenιSB h d = evenSBMap h d := rfl

/-! ### 2. Matching Context and Partition `evenM` -/

private def evenσO {h : ℕ} (hh : 3 ≤ h) (t : Fin 2) (p : EvenVert h) : EvenVert h :=
  let u := uStarIdx hh
  if t = 0 then match p with
    | .a => .c | .c => .a | .b => .inB u.1 u.2
    | .inB s i => if (s, i) = u then .b else .inB s i | q => q
  else match p with
    | .b => .c | .c => .b | .a => .inA u.1 u.2
    | .inA s i => if (s, i) = u then .a else .inA s i | q => q

private lemma evenσO_invol {h : ℕ} (hh : 3 ≤ h) (t : Fin 2) :
    Function.Involutive (evenσO hh t) := fun p ↦ by
  by_cases ht : t = 0 <;> cases p <;> simp only [evenσO, ht, ↓reduceIte]
  · split_ifs with h'
    · exact congrArg (fun q : Bool × Fin (h - 1) ↦ EvenVert.inB q.1 q.2) h'.symm
    · simp only [h', ↓reduceIte]
  · split_ifs with h'
    · exact congrArg (fun q : Bool × Fin (h - 1) ↦ EvenVert.inA q.1 q.2) h'.symm
    · simp only [h', ↓reduceIte]

/-- Packaged matching ingredients for Construction II on `EvenVert h` (`3 ≤ h` odd). -/
structure EvenLeavesCtx (h : ℕ) (hh : 3 ≤ h) (hodd : Odd h) : Type where
  /-- Involution family for `P_AC` matchings on `EvenCycDom h`. -/
  σAC : Bool × Fin h → EvenCycDom h → EvenCycDom h
  σAC_invol : ∀ t, Function.Involutive (σAC t)
  σAC_disj : ∀ t₁ t₂ d₁ d₂, d₁ ≠ d₂ → σAC t₁ d₁ = d₂ → σAC t₂ d₁ = d₂ → t₁ = t₂
  σAC_covL : ∀ t s i, σAC t (.L s i) ≠ .L s i
  σAC_covC : ∀ t s j, σAC t (.C s j) ≠ .C s j
  σAC_mem : ∀ t d₁ d₂, d₁ ≠ d₂ → σAC t d₁ = d₂ →
    (∃ s i sc jc, s(d₁, d₂) = s(.L s i, .C sc jc)) ∨
    (∃ sc jc, sc = !false ∧ s(d₁, d₂) = s(.z, .C sc jc)) ∨
    (∃ sc jc, sc = false ∧ s(d₁, d₂) = s(.x, .C sc jc)) ∨ (∃ j, s(d₁, d₂) = s(.z, .O j)) ∨
    (∃ j, have : NeZero h := ⟨by omega⟩
      s(d₁, d₂) = s(.C false j, .C (nextC (false, j)).1 (nextC (false, j)).2))
  covAC_LC : ∀ s i sc jc, ∃ t, σAC t (.L s i) = .C sc jc
  covAC_zC : ∀ sc jc, sc = !false → ∃ t, σAC t .z = .C sc jc
  covAC_xC : ∀ sc jc, sc = false → ∃ t, σAC t .x = .C sc jc
  covAC_zO : ∀ j, ∃ t, σAC t .z = .O j
  covAC_CC : ∀ j, have : NeZero h := ⟨by omega⟩
    ∃ t, σAC t (.C false j) = .C (nextC (false, j)).1 (nextC (false, j)).2
  /-- Involution family for `P_BC` matchings on `EvenCycDom h`. -/
  σBC : Bool × Fin h → EvenCycDom h → EvenCycDom h
  σBC_invol : ∀ t, Function.Involutive (σBC t)
  σBC_disj : ∀ t₁ t₂ d₁ d₂, d₁ ≠ d₂ → σBC t₁ d₁ = d₂ → σBC t₂ d₁ = d₂ → t₁ = t₂
  σBC_covL : ∀ t s i, σBC t (.L s i) ≠ .L s i
  σBC_covC : ∀ t s j, σBC t (.C s j) ≠ .C s j
  σBC_mem : ∀ t d₁ d₂, d₁ ≠ d₂ → σBC t d₁ = d₂ →
    (∃ s i sc jc, s(d₁, d₂) = s(.L s i, .C sc jc)) ∨
    (∃ sc jc, sc = !true ∧ s(d₁, d₂) = s(.z, .C sc jc)) ∨
    (∃ sc jc, sc = true ∧ s(d₁, d₂) = s(.x, .C sc jc)) ∨ (∃ j, s(d₁, d₂) = s(.z, .O j)) ∨
    (∃ j, have : NeZero h := ⟨by omega⟩
      s(d₁, d₂) = s(.C true j, .C (nextC (true, j)).1 (nextC (true, j)).2))
  covBC_LC : ∀ s i sc jc, ∃ t, σBC t (.L s i) = .C sc jc
  covBC_zC : ∀ sc jc, sc = !true → ∃ t, σBC t .z = .C sc jc
  covBC_xC : ∀ sc jc, sc = true → ∃ t, σBC t .x = .C sc jc
  covBC_zO : ∀ j, ∃ t, σBC t .z = .O j
  covBC_CC : ∀ j, have : NeZero h := ⟨by omega⟩
    ∃ t, σBC t (.C true j) = .C (nextC (true, j)).1 (nextC (true, j)).2
  /-- Involution family for `S_A` matchings on `EvenStarDom h`. -/
  σSA : Fin (2 * h - 1) → EvenStarDom h → EvenStarDom h
  σSA_invol : ∀ t, Function.Involutive (σSA t)
  σSA_disj : ∀ t₁ t₂ d₁ d₂, d₁ ≠ d₂ → σSA t₁ d₁ = d₂ → σSA t₂ d₁ = d₂ → t₁ = t₂
  σSA_covL : ∀ t s i, σSA t (.L s i) ≠ .L s i
  σSA_mem : ∀ t d₁ d₂, d₁ ≠ d₂ → σSA t d₁ = d₂ →
    (∃ s₁ i₁ s₂ i₂, (s₁, i₁) ≠ (s₂, i₂) ∧ s(d₁, d₂) = s(.L s₁ i₁, .L s₂ i₂)) ∨
    (∃ s i, s(d₁, d₂) = s(.z, .L s i)) ∨ (∃ i, s(d₁, d₂) = s(.c, .L false i)) ∨
    (∃ i, s(d₁, d₂) = s(.x, .L true i)) ∨ s(d₁, d₂) = s(.z, .x) ∨
    (∃ j, s(d₁, d₂) = s(.c, .C j))
  covSA_LL : ∀ s₁ i₁ s₂ i₂, (s₁, i₁) ≠ (s₂, i₂) → ∃ t, σSA t (.L s₁ i₁) = .L s₂ i₂
  covSA_zL : ∀ s i, ∃ t, σSA t .z = .L s i
  covSA_cL : ∀ i, ∃ t, σSA t .c = .L false i
  covSA_xL : ∀ i, ∃ t, σSA t .x = .L true i
  covSA_zx : ∃ t, σSA t .z = .x
  covSA_cC : ∀ j, ∃ t, σSA t .c = .C j
  /-- Involution family for `S_B` matchings on `EvenStarDom h`. -/
  σSB : Fin (2 * h - 1) → EvenStarDom h → EvenStarDom h
  σSB_invol : ∀ t, Function.Involutive (σSB t)
  σSB_disj : ∀ t₁ t₂ d₁ d₂, d₁ ≠ d₂ → σSB t₁ d₁ = d₂ → σSB t₂ d₁ = d₂ → t₁ = t₂
  σSB_covL : ∀ t s i, σSB t (.L s i) ≠ .L s i
  σSB_mem : ∀ t d₁ d₂, d₁ ≠ d₂ → σSB t d₁ = d₂ →
    (∃ s₁ i₁ s₂ i₂, (s₁, i₁) ≠ (s₂, i₂) ∧ s(d₁, d₂) = s(.L s₁ i₁, .L s₂ i₂)) ∨
    (∃ s i, s(d₁, d₂) = s(.z, .L s i)) ∨ (∃ i, s(d₁, d₂) = s(.c, .L false i)) ∨
    (∃ i, s(d₁, d₂) = s(.x, .L true i)) ∨ s(d₁, d₂) = s(.z, .x) ∨
    (∃ j, s(d₁, d₂) = s(.c, .C j))
  covSB_LL : ∀ s₁ i₁ s₂ i₂, (s₁, i₁) ≠ (s₂, i₂) → ∃ t, σSB t (.L s₁ i₁) = .L s₂ i₂
  covSB_zL : ∀ s i, ∃ t, σSB t .z = .L s i
  covSB_cL : ∀ i, ∃ t, σSB t .c = .L false i
  covSB_xL : ∀ i, ∃ t, σSB t .x = .L true i
  covSB_zx : ∃ t, σSB t .z = .x
  covSB_cC : ∀ j, ∃ t, σSB t .c = .C j
  /-- Involution family for near `S_C` matchings on `EvenVert h`. -/
  σNear : Fin h → EvenVert h → EvenVert h
  /-- Involution family for crossing `S_C` matchings on `EvenVert h`. -/
  σCross : Fin (h - 2) → EvenVert h → EvenVert h
  σN_invol : ∀ i, Function.Involutive (σNear i)
  σC_invol : ∀ d, Function.Involutive (σCross d)
  σN_disj : ∀ i₁ i₂ p q, p ≠ q → σNear i₁ p = q → σNear i₂ p = q → i₁ = i₂
  σC_disj : ∀ d₁ d₂ p q, p ≠ q → σCross d₁ p = q → σCross d₂ p = q → d₁ = d₂
  σN_covC : ∀ i s j, σNear i (.inC s j) ≠ .inC s j
  σC_covC : ∀ d s j, σCross d (.inC s j) ≠ .inC s j
  σN_mem : ∀ i p q, p ≠ q → σNear i p = q →
    (∃ s j₁ j₂, j₁ ≠ j₂ ∧ s(p, q) = s(.inC s j₁, .inC s j₂)) ∨
    (∃ j, s(p, q) = s(.b, .inC false j)) ∨ (∃ j, s(p, q) = s(.a, .inC true j))
  σC_mem : ∀ d p q, p ≠ q → σCross d p = q →
    (∃ j₁ j₂, 1 ≤ (j₂ - j₁).1 ∧ (j₂ - j₁).1 ≤ h - 2 ∧
      s(p, q) = s(.inC false j₁, .inC true j₂)) ∨ s(p, q) = s(.a, .b) ∨
    (∃ d' : Fin (h - 3), s(p, q) = s(.a, .inA (unusedIdx hh d').1 (unusedIdx hh d').2)) ∨
    (∃ d' : Fin (h - 3), s(p, q) = s(.b, .inB (unusedIdx hh d').1 (unusedIdx hh d').2))
  covSC_CC_same : ∀ s j₁ j₂, j₁ ≠ j₂ → ∃ i, σNear i (.inC s j₁) = .inC s j₂
  covSC_bC0 : ∀ j, ∃ i, σNear i .b = .inC false j
  covSC_aC1 : ∀ j, ∃ i, σNear i .a = .inC true j
  covSC_CC_cross : ∀ j₁ j₂, 1 ≤ (j₂ - j₁).1 → (j₂ - j₁).1 ≤ h - 2 →
    ∃ d, σCross d (.inC false j₁) = .inC true j₂
  covSC_ab : ∃ d, σCross d .a = .b
  covSC_aA : ∀ d' : Fin (h - 3), ∃ d, σCross d .a = .inA (unusedIdx hh d').1 (unusedIdx hh d').2
  covSC_bB : ∀ d' : Fin (h - 3), ∃ d, σCross d .b = .inB (unusedIdx hh d').1 (unusedIdx hh d').2
  /-- Switched bipartite `1`-factorization matchings for `P_AB`. -/
  M_sw : Fin (2 * h - 2 + 1) → SimpleGraph (EvenVert h)
  sw_le : ∀ t, M_sw t ≤ switchedBipartiteGraph (evenASet h) (evenBSet h) (evenA₁ h) (evenB₁ h) .c .x
  sw_disj : Pairwise fun t₁ t₂ : Fin (2 * h - 2 + 1) ↦ Disjoint (M_sw t₁) (M_sw t₂)
  sw_sup : (⨆ t : Fin (2 * h - 2 + 1), M_sw t) =
    switchedBipartiteGraph (evenASet h) (evenBSet h) (evenA₁ h) (evenB₁ h) .c .x
  sw_cov : ∀ t, ∀ p ∈ evenASet h ∪ evenBSet h ∪ {EvenVert.c, EvenVert.x},
    ∃! q : EvenVert h, (M_sw t).Adj p q
  sw_miss : ∀ t, ∀ p, p ∉ evenASet h ∪ evenBSet h ∪ {EvenVert.c, EvenVert.x} →
    ∀ q : EvenVert h, ¬ (M_sw t).Adj p q

/-- Canonical construction of an `EvenLeavesCtx` for `3 ≤ h` odd. -/
noncomputable def mkEvenLeavesCtx {h : ℕ} (hh : 3 ≤ h) (hodd : Odd h) :
    EvenLeavesCtx h hh hodd := by
  classical
  have hAC := exists_evenCyclicMatching (h := h) (by omega) false
  have hBC := exists_evenCyclicMatching (h := h) (by omega) true
  have hSA := exists_evenStarMatching (h := h) (by omega)
  have hSB := exists_evenStarMatching (h := h) (by omega)
  have hSC := exists_evenSCMatching hh hodd
  have hA₁_sub : evenA₁ h ⊆ evenASet h := fun _ hp ↦
    let ⟨i, hi⟩ := mem_evenA₁.mp hp; mem_evenASet.mpr ⟨true, i, hi⟩
  have hB₁_sub : evenB₁ h ⊆ evenBSet h := fun _ hp ↦
    let ⟨i, hi⟩ := mem_evenB₁.mp hp; mem_evenBSet.mpr ⟨true, i, hi⟩
  have hAB₁_eq : (evenA₁ h).card = (evenB₁ h).card := by
    rw [evenA₁_def, evenB₁_def,
      Finset.card_image_of_injective _ (fun _ _ h' ↦ (EvenVert.inA.inj h').2),
      Finset.card_image_of_injective _ (fun _ _ h' ↦ (EvenVert.inB.inj h').2)]
  have hSW := exists_switched_bipartite_oneFactorization
    (evenASet_disj_evenBSet h) (evenASet_card (by omega)) (evenBSet_card (by omega))
    (by simp : EvenVert.c ≠ EvenVert.x)
    (by simp : EvenVert.c ∉ evenASet h) (by simp : EvenVert.c ∉ evenBSet h)
    (by simp : EvenVert.x ∉ evenASet h) (by simp : EvenVert.x ∉ evenBSet h)
    hA₁_sub hB₁_sub hAB₁_eq
  have hAC_s := hAC.choose_spec; have hBC_s := hBC.choose_spec
  have hSA_s := hSA.choose_spec; have hSB_s := hSB.choose_spec
  have hSC_s := hSC.choose_spec.choose_spec; have hSW_s := hSW.choose_spec
  exact ⟨hAC.choose, hAC_s.1, hAC_s.2.1, hAC_s.2.2.1, hAC_s.2.2.2.1, hAC_s.2.2.2.2.1,
    hAC_s.2.2.2.2.2.1, hAC_s.2.2.2.2.2.2.1, hAC_s.2.2.2.2.2.2.2.1, hAC_s.2.2.2.2.2.2.2.2.1,
    hAC_s.2.2.2.2.2.2.2.2.2,
    hBC.choose, hBC_s.1, hBC_s.2.1, hBC_s.2.2.1, hBC_s.2.2.2.1, hBC_s.2.2.2.2.1,
    hBC_s.2.2.2.2.2.1, hBC_s.2.2.2.2.2.2.1, hBC_s.2.2.2.2.2.2.2.1, hBC_s.2.2.2.2.2.2.2.2.1,
    hBC_s.2.2.2.2.2.2.2.2.2,
    hSA.choose, hSA_s.1, hSA_s.2.1, hSA_s.2.2.1, hSA_s.2.2.2.2.1, hSA_s.2.2.2.2.2.1,
    hSA_s.2.2.2.2.2.2.1, hSA_s.2.2.2.2.2.2.2.1, hSA_s.2.2.2.2.2.2.2.2.1,
    hSA_s.2.2.2.2.2.2.2.2.2.1, hSA_s.2.2.2.2.2.2.2.2.2.2,
    hSB.choose, hSB_s.1, hSB_s.2.1, hSB_s.2.2.1, hSB_s.2.2.2.2.1, hSB_s.2.2.2.2.2.1,
    hSB_s.2.2.2.2.2.2.1, hSB_s.2.2.2.2.2.2.2.1, hSB_s.2.2.2.2.2.2.2.2.1,
    hSB_s.2.2.2.2.2.2.2.2.2.1, hSB_s.2.2.2.2.2.2.2.2.2.2,
    hSC.choose, hSC.choose_spec.choose, hSC_s.1, hSC_s.2.1, hSC_s.2.2.1, hSC_s.2.2.2.1,
    hSC_s.2.2.2.2.1, hSC_s.2.2.2.2.2.1, hSC_s.2.2.2.2.2.2.1, hSC_s.2.2.2.2.2.2.2.1,
    hSC_s.2.2.2.2.2.2.2.2.1, hSC_s.2.2.2.2.2.2.2.2.2.1, hSC_s.2.2.2.2.2.2.2.2.2.2.1,
    hSC_s.2.2.2.2.2.2.2.2.2.2.2.1, hSC_s.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hSC_s.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hSC_s.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    hSW.choose, hSW_s.1, hSW_s.2.1, hSW_s.2.2.1, hSW_s.2.2.2.1, hSW_s.2.2.2.2⟩

/-- Matching graph `evenM ctx γ` assigned to color `γ : EvenColor h`. -/
def evenM {h : ℕ} {hh : 3 ≤ h} {hodd : Odd h} (ctx : EvenLeavesCtx h hh hodd) :
    EvenColor h → SimpleGraph (EvenVert h)
  | .pab t => ctx.M_sw (t.cast (by omega))
  | .pac t => liftGraphOfInvol (evenιAC hh) (ctx.σAC t) (ctx.σAC_invol t)
  | .pbc t => liftGraphOfInvol (evenιBC hh) (ctx.σBC t) (ctx.σBC_invol t)
  | .sa t => liftGraphOfInvol (evenιSA h) (ctx.σSA t) (ctx.σSA_invol t)
  | .sb t => liftGraphOfInvol (evenιSB h) (ctx.σSB t) (ctx.σSB_invol t)
  | .scNear i => graphOfInvol (ctx.σNear i) (ctx.σN_invol i)
  | .scCross d => graphOfInvol (ctx.σCross d) (ctx.σC_invol d)
  | .o t => graphOfInvol (evenσO hh t) (evenσO_invol hh t)

/-! ### 3. Symmetric Color-Family Assignment `evenFam` -/

private def evenFamUpper {h : ℕ} (hh : 3 ≤ h) (p q : EvenVert h) : EvenColorFamily :=
  match p, q with
  | .a, .b => .scCross | .a, .c => .o | .a, .x => .sb | .a, .inB _ _ => .sb
  | .a, .inA s i => match evenLeafRole hh (s, i) with
    | .ofO => .o | .ofP _ => .pbc | .ofSC _ => .scCross
  | .a, .inC s _ => if s then .scNear else .pbc
  | .b, .c => .o | .b, .x => .sa | .b, .inA _ _ => .sa
  | .b, .inB s i => match evenLeafRole hh (s, i) with
    | .ofO => .o | .ofP _ => .pac | .ofSC _ => .scCross
  | .b, .inC s _ => if s then .pac else .scNear
  | .c, .x => .pab | .c, .inA s _ => if s then .pab else .sa
  | .c, .inB s _ => if s then .sb else .pab | .c, .inC s _ => if s then .sb else .sa
  | .x, .inA s _ => if s then .sa else .pab | .x, .inB s _ => if s then .pab else .sb
  | .x, .inC s _ => if s then .pbc else .pac
  | .inA _ _, .inA _ _ => .sa | .inA _ _, .inB _ _ => .pab | .inA _ _, .inC _ _ => .pac
  | .inB _ _, .inB _ _ => .sb | .inB _ _, .inC _ _ => .pbc
  | .inC s₁ j₁, .inC s₂ j₂ =>
    if s₁ = s₂ then .scNear
    else
      let d := if !s₁ then j₂ - j₁ else j₁ - j₂
      if d.1 = 0 then .pac else if d.1 = h - 1 then .pbc else .scCross
  | _, _ => .o

private def evenFamAux {h : ℕ} (hh : 3 ≤ h) (p q : EvenVert h) : EvenColorFamily :=
  if p.rank ≤ q.rank then evenFamUpper hh p q else evenFamUpper hh q p

private lemma evenFamAux_symm {h : ℕ} (hh : 3 ≤ h) (p q : EvenVert h) :
    evenFamAux hh p q = evenFamAux hh q p := by
  dsimp only [evenFamAux]
  by_cases h1 : p.rank < q.rank
  · simp [h1.le, not_le.mpr h1]
  · by_cases h2 : q.rank < p.rank
    · simp [h2.le, not_le.mpr h2]
    · have hrank : p.rank = q.rank := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      simp only [hrank, le_refl, ↓reduceIte]
      cases p <;> cases q <;>
        simp only [EvenVert.rank_a, EvenVert.rank_b, EvenVert.rank_c, EvenVert.rank_x,
          EvenVert.rank_inA, EvenVert.rank_inB, EvenVert.rank_inC] at hrank
      all_goals first
        | exact absurd hrank (by decide)
        | rfl
        | (rename_i s₁ j₁ s₂ j₂; dsimp only [evenFamUpper]; cases s₁ <;> cases s₂ <;> simp)

private def evenFam {h : ℕ} (hh : 3 ≤ h) : Sym2 (EvenVert h) → EvenColorFamily :=
  Sym2.lift ⟨evenFamAux hh, evenFamAux_symm hh⟩

private lemma evenFam_eq {h : ℕ} (hh : 3 ≤ h) (p q : EvenVert h) (hle : p.rank ≤ q.rank) :
    evenFam hh s(p, q) = evenFamUpper hh p q := by
  change evenFamAux hh p q = evenFamUpper hh p q; simp [evenFamAux, hle]

/-! ### 4. Matching, Family Compatibility, and Disjointness -/

/-- Every color graph `evenM ctx γ` is a matching (maximum degree at most `1`). -/
theorem evenM_match {h : ℕ} {hh : 3 ≤ h} {hodd : Odd h} (ctx : EvenLeavesCtx h hh hodd)
    (γ : EvenColor h) (p q₁ q₂ : EvenVert h)
    (h₁ : (evenM ctx γ).Adj p q₁) (h₂ : (evenM ctx γ).Adj p q₂) : q₁ = q₂ := by
  cases γ with
  | pab t =>
    by_cases hp : p ∈ evenASet h ∪ evenBSet h ∪ {EvenVert.c, EvenVert.x}
    · obtain ⟨_, _, huniq⟩ := ctx.sw_cov (t.cast (by omega)) p hp
      exact (huniq q₁ h₁).trans (huniq q₂ h₂).symm
    · exact absurd h₁ (ctx.sw_miss (t.cast (by omega)) p hp q₁)
  | scNear _ | scCross _ | o _ => exact graphOfInvol_match _ _ h₁ h₂
  | pac _ | pbc _ | sa _ | sb _ => exact liftGraphOfInvol_match _ _ _ h₁ h₂

private lemma evenFam_c_pab {h : ℕ} (hh : 3 ≤ h) {w : EvenVert h}
    (hw : w ∈ evenA₁ h ∪ evenBSet h \ evenB₁ h) : evenFam hh s(.c, w) = .pab := by
  rcases Finset.mem_union.mp hw with hw1 | hw0
  · obtain ⟨i, rfl⟩ := mem_evenA₁.mp hw1; rw [evenFam_eq hh _ _ (by simp)]; rfl
  · obtain ⟨hwB, hwB1⟩ := Finset.mem_sdiff.mp hw0
    obtain ⟨s, j, rfl⟩ := mem_evenBSet.mp hwB
    cases s
    · rw [evenFam_eq hh _ _ (by simp)]; rfl
    · exact absurd (mem_evenB₁.mpr ⟨j, rfl⟩) hwB1

private lemma evenFam_x_pab {h : ℕ} (hh : 3 ≤ h) {w : EvenVert h}
    (hw : w ∈ evenASet h \ evenA₁ h ∪ evenB₁ h) : evenFam hh s(.x, w) = .pab := by
  rcases Finset.mem_union.mp hw with hw0 | hw1
  · obtain ⟨hwA, hwA1⟩ := Finset.mem_sdiff.mp hw0
    obtain ⟨s, i, rfl⟩ := mem_evenASet.mp hwA
    cases s
    · rw [evenFam_eq hh _ _ (by simp)]; rfl
    · exact absurd (mem_evenA₁.mpr ⟨i, rfl⟩) hwA1
  · obtain ⟨j, rfl⟩ := mem_evenB₁.mp hw1; rw [evenFam_eq hh _ _ (by simp)]; rfl

private lemma evenM_adj_fam_pbc {h : ℕ} {hh : 3 ≤ h} {hodd : Odd h}
    (ctx : EvenLeavesCtx h hh hodd) (t : Bool × Fin h) {p q : EvenVert h}
    (hadj : (evenM ctx (.pbc t)).Adj p q) : (EvenColor.pbc t).family = evenFam hh s(p, q) := by
  have : NeZero h := ⟨by omega⟩
  have h1v : (1 : Fin h).1 = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < h)]
  rw [evenM, liftGraphOfInvol_adj] at hadj; obtain ⟨d₁, rfl, hne, rfl⟩ := hadj
  rcases ctx.σBC_mem t d₁ (ctx.σBC t d₁) (fun h' ↦ hne h'.symm) rfl with
    ⟨s, i, sc, jc, hs⟩ | ⟨sc, jc, rfl, hs⟩ | ⟨sc, jc, rfl, hs⟩ | ⟨j, hs⟩ | ⟨j, hs⟩
  · change _ = evenFam hh (Sym2.map (evenιBC hh) s(d₁, ctx.σBC t d₁))
    rw [congrArg (Sym2.map (evenιBC hh)) hs, Sym2.map_mk, evenιBC_apply, evenιBC_apply,
      evenFam_eq hh _ _ (by simp [evenBCMap])]; rfl
  · change _ = evenFam hh (Sym2.map (evenιBC hh) s(d₁, ctx.σBC t d₁))
    rw [congrArg (Sym2.map (evenιBC hh)) hs, Sym2.map_mk, evenιBC_apply, evenιBC_apply,
      evenFam_eq hh _ _ (by simp [evenBCMap])]; rfl
  · change _ = evenFam hh (Sym2.map (evenιBC hh) s(d₁, ctx.σBC t d₁))
    rw [congrArg (Sym2.map (evenιBC hh)) hs, Sym2.map_mk, evenιBC_apply, evenιBC_apply,
      evenFam_eq hh _ _ (by simp [evenBCMap])]; rfl
  · change _ = evenFam hh (Sym2.map (evenιBC hh) s(d₁, ctx.σBC t d₁))
    rw [congrArg (Sym2.map (evenιBC hh)) hs, Sym2.map_mk, evenιBC_apply, evenιBC_apply,
      evenFam_eq hh _ _ (by simp [evenBCMap])]
    simp [evenFamUpper, evenBCMap, Prod.mk.eta]
  · change _ = evenFam hh (Sym2.map (evenιBC hh) s(d₁, ctx.σBC t d₁))
    rw [congrArg (Sym2.map (evenιBC hh)) hs, Sym2.map_mk, evenιBC_apply, evenιBC_apply,
      evenFam_eq hh _ _ (by simp [evenBCMap])]
    have hsub : (j - (j + 1) : Fin h) = (-1 : Fin h) := by abel
    have hval : ((-1 : Fin h)).1 = h - 1 := by
      rw [Fin.val_neg, h1v]
      split_ifs with h0'
      · have hz := congrArg Fin.val h0'; simp at hz; omega
      · rfl
    have hne0 : h - 1 ≠ 0 := by omega
    dsimp only [evenBCMap]
    simp only [nextC_true, evenFamUpper, Bool.true_eq_false, ↓reduceIte, Bool.not_true,
      Bool.false_eq_true, hsub, hval, hne0]
    rfl

private lemma evenM_adj_fam_o {h : ℕ} {hh : 3 ≤ h} {hodd : Odd h}
    (ctx : EvenLeavesCtx h hh hodd) (t : Fin 2) {p q : EvenVert h}
    (hadj : (evenM ctx (.o t)).Adj p q) :
    (EvenColor.o (h := h) t).family = evenFam hh s(p, q) := by
  rw [evenM, graphOfInvol_adj] at hadj; rcases hadj with ⟨hne, rfl⟩
  by_cases ht : t = 0
  · cases p with
    | a =>
      simp only [evenσO, ht, ↓reduceIte]
      rw [evenFam_eq hh _ _ (by simp)]; rfl
    | b =>
      simp only [evenσO, ht, ↓reduceIte]
      rw [evenFam_eq hh _ _ (by simp)]
      simp [evenFamUpper, Prod.mk.eta, evenLeafRole_uStarIdx hh]
    | c =>
      simp only [evenσO, ht, ↓reduceIte]
      rw [Sym2.eq_swap, evenFam_eq hh _ _ (by simp)]; rfl
    | inB s i =>
      by_cases h' : (s, i) = uStarIdx hh
      · simp only [evenσO, ht, ↓reduceIte, h']
        rw [Sym2.eq_swap, evenFam_eq hh _ _ (by simp)]
        simp [evenFamUpper, h' ▸ evenLeafRole_uStarIdx hh]
      · simp [evenσO, ht, h'] at hne
    | x | inA _ _ | inC _ _ => simp [evenσO, ht] at hne
  · cases p with
    | b =>
      simp only [evenσO, ht, ↓reduceIte]
      rw [evenFam_eq hh _ _ (by simp)]; rfl
    | c =>
      simp only [evenσO, ht, ↓reduceIte]
      rw [Sym2.eq_swap, evenFam_eq hh _ _ (by simp)]; rfl
    | a =>
      simp only [evenσO, ht, ↓reduceIte]
      rw [evenFam_eq hh _ _ (by simp)]
      simp [evenFamUpper, Prod.mk.eta, evenLeafRole_uStarIdx hh]
    | inA s i =>
      by_cases h' : (s, i) = uStarIdx hh
      · simp only [evenσO, ht, ↓reduceIte, h']
        rw [Sym2.eq_swap, evenFam_eq hh _ _ (by simp)]
        simp [evenFamUpper, h' ▸ evenLeafRole_uStarIdx hh]
      · simp [evenσO, ht, h'] at hne
    | x | inB _ _ | inC _ _ => simp [evenσO, ht] at hne

private lemma evenM_adj_fam {h : ℕ} {hh : 3 ≤ h} {hodd : Odd h} (ctx : EvenLeavesCtx h hh hodd)
    (γ : EvenColor h) (p q : EvenVert h) (hadj : (evenM ctx γ).Adj p q) :
    γ.family = evenFam hh s(p, q) := by
  have : NeZero h := ⟨by omega⟩
  cases γ with
  | pab t =>
    have hadj' := ctx.sw_le (t.cast (by omega)) hadj
    rw [switchedBipartiteGraph_adj] at hadj'
    rcases hadj'.2 with ⟨hp, hq⟩ | ⟨hq, hp⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, hq⟩ | ⟨rfl, hp⟩ | ⟨rfl, hq⟩ | ⟨rfl, hp⟩
    · obtain ⟨_, _, rfl⟩ := mem_evenASet.mp hp; obtain ⟨_, _, rfl⟩ := mem_evenBSet.mp hq
      rw [evenFam_eq hh _ _ (by simp)]; rfl
    · obtain ⟨_, _, rfl⟩ := mem_evenASet.mp hq; obtain ⟨_, _, rfl⟩ := mem_evenBSet.mp hp
      rw [Sym2.eq_swap, evenFam_eq hh _ _ (by simp)]; rfl
    · rw [evenFam_eq hh _ _ (by simp)]; rfl
    · rw [Sym2.eq_swap, evenFam_eq hh _ _ (by simp)]; rfl
    · exact (evenFam_c_pab hh (Finset.mem_union.mpr hq)).symm
    · rw [Sym2.eq_swap]; exact (evenFam_c_pab hh (Finset.mem_union.mpr hp)).symm
    · exact (evenFam_x_pab hh (Finset.mem_union.mpr hq)).symm
    · rw [Sym2.eq_swap]; exact (evenFam_x_pab hh (Finset.mem_union.mpr hp)).symm
  | pac t =>
    rw [evenM, liftGraphOfInvol_adj] at hadj; obtain ⟨d₁, rfl, hne, rfl⟩ := hadj
    rcases ctx.σAC_mem t d₁ (ctx.σAC t d₁) (fun h' ↦ hne h'.symm) rfl with
      ⟨s, i, sc, jc, hs⟩ | ⟨sc, jc, rfl, hs⟩ | ⟨sc, jc, rfl, hs⟩ | ⟨j, hs⟩ | ⟨j, hs⟩ <;>
      (change _ = evenFam hh (Sym2.map (evenιAC hh) s(d₁, ctx.σAC t d₁));
       rw [congrArg (Sym2.map (evenιAC hh)) hs, Sym2.map_mk, evenιAC_apply, evenιAC_apply,
         evenFam_eq hh _ _ (by simp [evenACMap])]) <;>
      simp [evenFamUpper, evenACMap, Prod.mk.eta]
  | pbc t => exact evenM_adj_fam_pbc ctx t hadj
  | sa t =>
    rw [evenM, liftGraphOfInvol_adj] at hadj; obtain ⟨d₁, rfl, hne, rfl⟩ := hadj
    rcases ctx.σSA_mem t d₁ (ctx.σSA t d₁) (fun h' ↦ hne h'.symm) rfl with
      ⟨s₁, i₁, s₂, i₂, _, hs⟩ | ⟨s, i, hs⟩ | ⟨i, hs⟩ | ⟨i, hs⟩ | hs | ⟨j, hs⟩ <;>
      (change _ = evenFam hh (Sym2.map (evenιSA h) s(d₁, ctx.σSA t d₁));
       rw [congrArg (Sym2.map (evenιSA h)) hs, Sym2.map_mk, evenιSA_apply, evenιSA_apply,
         evenFam_eq hh _ _ (by simp [evenSAMap])]) <;> rfl
  | sb t =>
    rw [evenM, liftGraphOfInvol_adj] at hadj; obtain ⟨d₁, rfl, hne, rfl⟩ := hadj
    rcases ctx.σSB_mem t d₁ (ctx.σSB t d₁) (fun h' ↦ hne h'.symm) rfl with
      ⟨s₁, i₁, s₂, i₂, _, hs⟩ | ⟨s, i, hs⟩ | ⟨i, hs⟩ | ⟨i, hs⟩ | hs | ⟨j, hs⟩ <;>
      (change _ = evenFam hh (Sym2.map (evenιSB h) s(d₁, ctx.σSB t d₁));
       rw [congrArg (Sym2.map (evenιSB h)) hs, Sym2.map_mk, evenιSB_apply, evenιSB_apply,
         evenFam_eq hh _ _ (by simp [evenSBMap])]) <;> rfl
  | scNear i =>
    rw [evenM, graphOfInvol_adj] at hadj
    rcases ctx.σN_mem i p q hadj.1 hadj.2 with ⟨s, j₁, j₂, _, hs⟩ | ⟨j, hs⟩ | ⟨j, hs⟩ <;>
      (rw [hs, evenFam_eq hh _ _ (by simp)]; first | rfl | simp [evenFamUpper])
  | scCross d =>
    rw [evenM, graphOfInvol_adj] at hadj
    rcases ctx.σC_mem d p q hadj.1 hadj.2 with
      ⟨j₁, j₂, h1, h2, hs⟩ | hs | ⟨d', hs⟩ | ⟨d', hs⟩
    · rw [hs, evenFam_eq hh _ _ (by simp)]
      have hne0 : (j₂ - j₁).1 ≠ 0 := by omega
      have hne1 : (j₂ - j₁).1 ≠ h - 1 := by omega
      simp only [evenFamUpper, Bool.false_eq_true, ↓reduceIte, Bool.not_false, hne0, hne1]; rfl
    · rw [hs, evenFam_eq hh _ _ (by simp)]; rfl
    · rw [hs, evenFam_eq hh _ _ (by simp)]; simp [evenFamUpper, Prod.mk.eta]
    · rw [hs, evenFam_eq hh _ _ (by simp)]; simp [evenFamUpper, Prod.mk.eta]
  | o t => exact evenM_adj_fam_o ctx t hadj

/-- Pairwise edge-disjointness of the color matchings `evenM ctx`. -/
theorem evenM_disj {h : ℕ} {hh : 3 ≤ h} {hodd : Odd h} (ctx : EvenLeavesCtx h hh hodd)
    (γ₁ γ₂ : EvenColor h) (p q : EvenVert h)
    (h1 : (evenM ctx γ₁).Adj p q) (h2 : (evenM ctx γ₂).Adj p q) : γ₁ = γ₂ := by
  have hfam : γ₁.family = γ₂.family :=
    (evenM_adj_fam ctx γ₁ p q h1).trans (evenM_adj_fam ctx γ₂ p q h2).symm
  cases γ₁ with
  | pab t₁ => cases γ₂ with
    | pab t₂ =>
      by_contra hne
      exact SimpleGraph.disjoint_left.mp (ctx.sw_disj fun h' ↦ hne <| congrArg EvenColor.pab <|
        Fin.ext (by simpa using congrArg Fin.val h')) p q h1 h2
    | _ => cases hfam
  | pac t₁ => cases γ₂ with
    | pac t₂ => exact congrArg EvenColor.pac (liftGraphOfInvol_disj _ _ _ ctx.σAC_disj h1 h2)
    | _ => cases hfam
  | pbc t₁ => cases γ₂ with
    | pbc t₂ => exact congrArg EvenColor.pbc (liftGraphOfInvol_disj _ _ _ ctx.σBC_disj h1 h2)
    | _ => cases hfam
  | sa t₁ => cases γ₂ with
    | sa t₂ => exact congrArg EvenColor.sa (liftGraphOfInvol_disj _ _ _ ctx.σSA_disj h1 h2)
    | _ => cases hfam
  | sb t₁ => cases γ₂ with
    | sb t₂ => exact congrArg EvenColor.sb (liftGraphOfInvol_disj _ _ _ ctx.σSB_disj h1 h2)
    | _ => cases hfam
  | scNear i₁ => cases γ₂ with
    | scNear i₂ =>
      rw [evenM, graphOfInvol_adj] at h1 h2
      exact congrArg EvenColor.scNear (ctx.σN_disj _ _ p q h1.1 h1.2 h2.2)
    | _ => cases hfam
  | scCross d₁ => cases γ₂ with
    | scCross d₂ =>
      rw [evenM, graphOfInvol_adj] at h1 h2
      exact congrArg EvenColor.scCross (ctx.σC_disj _ _ p q h1.1 h1.2 h2.2)
    | _ => cases hfam
  | o t₁ => cases γ₂ with
    | o t₂ =>
      rw [evenM, graphOfInvol_adj] at h1 h2
      by_cases ht1 : t₁ = 0 <;> by_cases ht2 : t₂ = 0
      · exact congrArg EvenColor.o (Fin.ext (by omega))
      · simp only [evenσO, ht1, ht2, ↓reduceIte] at h1 h2
        cases p <;> first | exact absurd h1.2 h1.1 | exact absurd h2.2 h2.1 |
          (dsimp only at h1 h2; cases (h1.2.trans h2.2.symm))
      · simp only [evenσO, ht1, ht2, ↓reduceIte] at h1 h2
        cases p <;> first | exact absurd h1.2 h1.1 | exact absurd h2.2 h2.1 |
          (dsimp only at h1 h2; cases (h1.2.trans h2.2.symm))
      · exact congrArg EvenColor.o (Fin.ext (by omega))
    | _ => cases hfam

/-! ### 5. Edge-Covering Proof `evenM_cov` and Palette Adjacency Specs -/

private lemma evenM_cov_sw {h : ℕ} {hh : 3 ≤ h} {hodd : Odd h} (ctx : EvenLeavesCtx h hh hodd)
    {p q : EvenVert h}
    (hadj : (switchedBipartiteGraph (evenASet h) (evenBSet h) (evenA₁ h) (evenB₁ h) .c .x).Adj
      p q) :
    ∃ γ, (evenM ctx γ).Adj p q := by
  rw [← ctx.sw_sup, SimpleGraph.iSup_adj] at hadj
  obtain ⟨t', ht'⟩ := hadj; exact ⟨.pab (t'.cast (by omega)), ht'⟩

private lemma evenM_cov_ac {h : ℕ} {hh : 3 ≤ h} {hodd : Odd h} (ctx : EvenLeavesCtx h hh hodd)
    {d₁ d₂ : EvenCycDom h} (hσ : ∃ t, ctx.σAC t d₁ = d₂) (hne : d₁ ≠ d₂) :
    ∃ γ, (evenM ctx γ).Adj (evenACMap hh d₁) (evenACMap hh d₂) :=
  ⟨.pac hσ.choose, (liftGraphOfInvol_adj_img _ _ _ _ _).mpr
    ⟨by rw [hσ.choose_spec]; exact hne.symm, congrArg _ hσ.choose_spec⟩⟩

private lemma evenM_cov_bc {h : ℕ} {hh : 3 ≤ h} {hodd : Odd h} (ctx : EvenLeavesCtx h hh hodd)
    {d₁ d₂ : EvenCycDom h} (hσ : ∃ t, ctx.σBC t d₁ = d₂) (hne : d₁ ≠ d₂) :
    ∃ γ, (evenM ctx γ).Adj (evenBCMap hh d₁) (evenBCMap hh d₂) :=
  ⟨.pbc hσ.choose, (liftGraphOfInvol_adj_img _ _ _ _ _).mpr
    ⟨by rw [hσ.choose_spec]; exact hne.symm, congrArg _ hσ.choose_spec⟩⟩

private lemma evenM_cov_sa {h : ℕ} {hh : 3 ≤ h} {hodd : Odd h} (ctx : EvenLeavesCtx h hh hodd)
    {d₁ d₂ : EvenStarDom h} (hσ : ∃ t, ctx.σSA t d₁ = d₂) (hne : d₁ ≠ d₂) :
    ∃ γ, (evenM ctx γ).Adj (evenSAMap h d₁) (evenSAMap h d₂) :=
  ⟨.sa hσ.choose, (liftGraphOfInvol_adj_img _ _ _ _ _).mpr
    ⟨by rw [hσ.choose_spec]; exact hne.symm, congrArg _ hσ.choose_spec⟩⟩

private lemma evenM_cov_sb {h : ℕ} {hh : 3 ≤ h} {hodd : Odd h} (ctx : EvenLeavesCtx h hh hodd)
    {d₁ d₂ : EvenStarDom h} (hσ : ∃ t, ctx.σSB t d₁ = d₂) (hne : d₁ ≠ d₂) :
    ∃ γ, (evenM ctx γ).Adj (evenSBMap h d₁) (evenSBMap h d₂) :=
  ⟨.sb hσ.choose, (liftGraphOfInvol_adj_img _ _ _ _ _).mpr
    ⟨by rw [hσ.choose_spec]; exact hne.symm, congrArg _ hσ.choose_spec⟩⟩

private lemma evenM_cov_a {h : ℕ} {hh : 3 ≤ h} {hodd : Odd h} (ctx : EvenLeavesCtx h hh hodd)
    (q : EvenVert h) (hpq : .a ≠ q) : ∃ γ, (evenM ctx γ).Adj .a q := by
  cases q with
  | a => exact absurd rfl hpq
  | b => obtain ⟨d, hd⟩ := ctx.covSC_ab; exact ⟨.scCross d, graphOfInvol_adj.mpr ⟨hpq, hd⟩⟩
  | c => exact ⟨.o 0, graphOfInvol_adj.mpr ⟨hpq, rfl⟩⟩
  | x => exact evenM_cov_sb ctx ctx.covSB_zx (by simp)
  | inA s i =>
    cases hr : evenLeafRole hh (s, i) with
    | ofO =>
      have hpair := (evenLeafRole_eq_ofO_iff hh).mp hr
      refine ⟨.o 1, graphOfInvol_adj.mpr ⟨hpq, ?_⟩⟩
      simp only [evenσO, Fin.isValue, one_ne_zero, ↓reduceIte]
      exact congrArg (fun p ↦ EvenVert.inA p.1 p.2) hpair.symm
    | ofP j =>
      rw [show EvenVert.inA s i = evenBCMap hh (.O j) from
        congrArg (fun p ↦ EvenVert.inA p.1 p.2) ((evenLeafRole_eq_ofP_iff hh).mp hr)]
      exact evenM_cov_bc ctx (ctx.covBC_zO j) (by simp)
    | ofSC d' =>
      obtain ⟨d, hd⟩ := ctx.covSC_aA d'
      exact ⟨.scCross d, graphOfInvol_adj.mpr
        ⟨hpq, hd.trans (congrArg (fun p ↦ EvenVert.inA p.1 p.2)
          ((evenLeafRole_eq_ofSC_iff hh).mp hr).symm)⟩⟩
  | inB s i => simpa [evenSBMap] using evenM_cov_sb ctx (ctx.covSB_zL (!s) i) (by simp)
  | inC s j =>
    cases s
    · exact evenM_cov_bc ctx (ctx.covBC_zC false j rfl) (by simp)
    · obtain ⟨i, hi⟩ := ctx.covSC_aC1 j; exact ⟨.scNear i, graphOfInvol_adj.mpr ⟨hpq, hi⟩⟩

private lemma evenM_cov_b {h : ℕ} {hh : 3 ≤ h} {hodd : Odd h} (ctx : EvenLeavesCtx h hh hodd)
    (q : EvenVert h) (hrank : (EvenVert.b (h := h)).rank ≤ q.rank) (hpq : .b ≠ q) :
    ∃ γ, (evenM ctx γ).Adj .b q := by
  cases q with
  | a => simp at hrank
  | b => exact absurd rfl hpq
  | c => exact ⟨.o 1, graphOfInvol_adj.mpr ⟨hpq, rfl⟩⟩
  | x => exact evenM_cov_sa ctx ctx.covSA_zx (by simp)
  | inA s i => exact evenM_cov_sa ctx (ctx.covSA_zL s i) (by simp)
  | inB s i =>
    cases hr : evenLeafRole hh (s, i) with
    | ofO =>
      have hpair := (evenLeafRole_eq_ofO_iff hh).mp hr
      refine ⟨.o 0, graphOfInvol_adj.mpr ⟨hpq, ?_⟩⟩
      simp only [evenσO, Fin.isValue, ↓reduceIte]
      exact congrArg (fun p ↦ EvenVert.inB p.1 p.2) hpair.symm
    | ofP j =>
      rw [show EvenVert.inB s i = evenACMap hh (.O j) from
        congrArg (fun p ↦ EvenVert.inB p.1 p.2) ((evenLeafRole_eq_ofP_iff hh).mp hr)]
      exact evenM_cov_ac ctx (ctx.covAC_zO j) (by simp)
    | ofSC d' =>
      obtain ⟨d, hd⟩ := ctx.covSC_bB d'
      exact ⟨.scCross d, graphOfInvol_adj.mpr
        ⟨hpq, hd.trans (congrArg (fun p ↦ EvenVert.inB p.1 p.2)
          ((evenLeafRole_eq_ofSC_iff hh).mp hr).symm)⟩⟩
  | inC s j =>
    cases s
    · obtain ⟨i, hi⟩ := ctx.covSC_bC0 j; exact ⟨.scNear i, graphOfInvol_adj.mpr ⟨hpq, hi⟩⟩
    · exact evenM_cov_ac ctx (ctx.covAC_zC true j rfl) (by simp)

private lemma evenM_cov_c {h : ℕ} {hh : 3 ≤ h} {hodd : Odd h} (ctx : EvenLeavesCtx h hh hodd)
    (q : EvenVert h) (hrank : (EvenVert.c (h := h)).rank ≤ q.rank) (hpq : .c ≠ q) :
    ∃ γ, (evenM ctx γ).Adj .c q := by
  cases q with
  | a | b => simp at hrank
  | c => exact absurd rfl hpq
  | x =>
    exact evenM_cov_sw ctx (switchedBipartiteGraph_adj.mpr
      ⟨hpq, Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl⟩⟩)
  | inA s i =>
    cases s
    · exact evenM_cov_sa ctx (ctx.covSA_cL i) (by simp)
    · exact evenM_cov_sw ctx (switchedBipartiteGraph_adj.mpr
        ⟨hpq, Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, Or.inl (by simp [evenA₁_def])⟩⟩)
  | inB s i =>
    cases s
    · have hmem : EvenVert.inB false i ∈ evenBSet h \ evenB₁ h := Finset.mem_sdiff.mpr
        ⟨by simp, fun h' ↦ by obtain ⟨_, h''⟩ := mem_evenB₁.mp h'; cases h''⟩
      exact evenM_cov_sw ctx (switchedBipartiteGraph_adj.mpr
        ⟨hpq, Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, Or.inr hmem⟩⟩)
    · simpa [evenSBMap] using evenM_cov_sb ctx (ctx.covSB_cL i) (by simp)
  | inC s j =>
    cases s
    · exact evenM_cov_sa ctx (ctx.covSA_cC j) (by simp)
    · exact evenM_cov_sb ctx (ctx.covSB_cC j) (by simp)

private lemma evenM_cov_x {h : ℕ} {hh : 3 ≤ h} {hodd : Odd h} (ctx : EvenLeavesCtx h hh hodd)
    (q : EvenVert h) (hrank : (EvenVert.x (h := h)).rank ≤ q.rank) (hpq : .x ≠ q) :
    ∃ γ, (evenM ctx γ).Adj .x q := by
  cases q with
  | a | b | c => simp at hrank
  | x => exact absurd rfl hpq
  | inA s i =>
    cases s
    · have hmem : EvenVert.inA false i ∈ evenASet h \ evenA₁ h := Finset.mem_sdiff.mpr
        ⟨by simp, fun h' ↦ by obtain ⟨_, h''⟩ := mem_evenA₁.mp h'; cases h''⟩
      exact evenM_cov_sw ctx (switchedBipartiteGraph_adj.mpr ⟨hpq, Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, Or.inl hmem⟩⟩)
    · exact evenM_cov_sa ctx (ctx.covSA_xL i) (by simp)
  | inB s i =>
    cases s
    · simpa [evenSBMap] using evenM_cov_sb ctx (ctx.covSB_xL i) (by simp)
    · exact evenM_cov_sw ctx (switchedBipartiteGraph_adj.mpr ⟨hpq, Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, Or.inr (by simp [evenB₁_def])⟩⟩)
  | inC s j =>
    cases s
    · exact evenM_cov_ac ctx (ctx.covAC_xC false j rfl) (by simp)
    · exact evenM_cov_bc ctx (ctx.covBC_xC true j rfl) (by simp)

private lemma evenM_cov_inC_ft {h : ℕ} {hh : 3 ≤ h} {hodd : Odd h}
    (ctx : EvenLeavesCtx h hh hodd) (j₁ j₂ : Fin h) :
    ∃ γ, (evenM ctx γ).Adj (.inC false j₁) (.inC true j₂) := by
  have : NeZero h := ⟨by omega⟩
  have h1v : (1 : Fin h).1 = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < h)]
  by_cases h0 : (j₂ - j₁).1 = 0
  · obtain rfl : j₁ = j₂ := (sub_eq_zero.mp (Fin.ext h0)).symm
    exact evenM_cov_ac ctx (by simpa using ctx.covAC_CC j₁) (by simp)
  · by_cases h1 : (j₂ - j₁).1 = h - 1
    · have heq : j₁ = j₂ + 1 := by
        have hneg : j₂ - j₁ = (-1 : Fin h) := Fin.ext (by
          rw [h1, Fin.val_neg, h1v]
          split_ifs with h0'
          · have hz := congrArg Fin.val h0'; simp at hz; omega
          · rfl)
        calc j₁ = j₂ - (j₂ - j₁) := by abel
          _ = j₂ - (-1) := by rw [hneg]
          _ = j₂ + 1 := by abel
      subst heq
      obtain ⟨γ, hγ⟩ := evenM_cov_bc ctx (by simpa using ctx.covBC_CC j₂) (by simp)
      exact ⟨γ, hγ.symm⟩
    · have hle : (j₂ - j₁).1 ≤ h - 2 := by have := (j₂ - j₁).isLt; omega
      obtain ⟨d, hd⟩ := ctx.covSC_CC_cross j₁ j₂ (by omega) hle
      exact ⟨.scCross d, graphOfInvol_adj.mpr ⟨by simp, hd⟩⟩

/-- Edge covering: every distinct pair of vertices in `EvenVert h` is matched by some color. -/
theorem evenM_cov {h : ℕ} {hh : 3 ≤ h} {hodd : Odd h} (ctx : EvenLeavesCtx h hh hodd)
    (p q : EvenVert h) (hpq : p ≠ q) : ∃ γ, (evenM ctx γ).Adj p q := by
  suffices hle : ∀ p q : EvenVert h, p.rank ≤ q.rank → p ≠ q → ∃ γ, (evenM ctx γ).Adj p q by
    rcases le_total p.rank q.rank with h' | h'
    · exact hle p q h' hpq
    · obtain ⟨γ, hγ⟩ := hle q p h' hpq.symm; exact ⟨γ, hγ.symm⟩
  intro p q hrank hpq
  cases p with
  | a => exact evenM_cov_a ctx q hpq
  | b => exact evenM_cov_b ctx q hrank hpq
  | c => exact evenM_cov_c ctx q hrank hpq
  | x => exact evenM_cov_x ctx q hrank hpq
  | inA s₁ i₁ =>
    cases q with
    | a | b | c | x => simp at hrank
    | inA s₂ i₂ =>
      have hne : (s₁, i₁) ≠ (s₂, i₂) := fun h' ↦ hpq (by rcases Prod.mk.inj h' with ⟨rfl, rfl⟩; rfl)
      exact evenM_cov_sa ctx (ctx.covSA_LL s₁ i₁ s₂ i₂ hne)
        (fun h' ↦ hne (by rcases EvenStarDom.L.inj h' with ⟨rfl, rfl⟩; rfl))
    | inB s₂ i₂ =>
      exact evenM_cov_sw ctx (switchedBipartiteGraph_adj.mpr ⟨hpq, Or.inl ⟨by simp, by simp⟩⟩)
    | inC s₂ j₂ => exact evenM_cov_ac ctx (ctx.covAC_LC s₁ i₁ s₂ j₂) (by simp)
  | inB s₁ i₁ =>
    cases q with
    | a | b | c | x | inA _ _ => simp at hrank
    | inB s₂ i₂ =>
      have hne : (!s₁, i₁) ≠ (!s₂, i₂) := fun h' ↦ hpq (by
        rcases Prod.mk.inj h' with ⟨h1, rfl⟩; rw [Bool.not_inj h1])
      simpa [evenSBMap] using evenM_cov_sb ctx (ctx.covSB_LL (!s₁) i₁ (!s₂) i₂ hne)
        (fun h' ↦ hne (by rcases EvenStarDom.L.inj h' with ⟨h1, rfl⟩; exact congrArg (·, i₁) h1))
    | inC s₂ j₂ => exact evenM_cov_bc ctx (ctx.covBC_LC s₁ i₁ s₂ j₂) (by simp)
  | inC s₁ j₁ =>
    cases q with
    | a | b | c | x | inA _ _ | inB _ _ => simp at hrank
    | inC s₂ j₂ =>
      by_cases hs : s₁ = s₂
      · subst hs
        obtain ⟨i, hi⟩ := ctx.covSC_CC_same s₁ j₁ j₂ (fun h' ↦ hpq (congrArg _ h'))
        exact ⟨.scNear i, graphOfInvol_adj.mpr ⟨hpq, hi⟩⟩
      · cases s₁ <;> cases s₂
        · exact absurd rfl hs
        · exact evenM_cov_inC_ft ctx j₁ j₂
        · obtain ⟨γ, hγ⟩ := evenM_cov_inC_ft ctx j₂ j₁; exact ⟨γ, hγ.symm⟩
        · exact absurd rfl hs

/-- Every edge incident to `.a` in `evenM ctx` belongs to `.pbc`, `.sb`, `.scNear`, `.scCross`, or
`.o`. -/
theorem evenM_adj_a_family {h : ℕ} {hh : 3 ≤ h} {hodd : Odd h} (ctx : EvenLeavesCtx h hh hodd)
    {γ : EvenColor h} {w : EvenVert h} (hadj : (evenM ctx γ).Adj .a w) :
    γ.family = .pbc ∨ γ.family = .sb ∨ γ.family = .scNear ∨ γ.family = .scCross ∨
      γ.family = .o := by
  have hfam := (evenM_adj_fam ctx γ .a w hadj).trans (evenFam_eq hh .a w (by cases w <;> simp))
  cases w with
  | a => exact (hadj.ne rfl).elim
  | b | c | x | inB _ _ => simp [evenFamUpper] at hfam; simp [hfam]
  | inA s i =>
    cases hr : evenLeafRole hh (s, i) <;> simp [evenFamUpper, hr] at hfam <;> simp [hfam]
  | inC s _ =>
    cases s <;> simp [evenFamUpper] at hfam <;> simp [hfam]

/-- Every edge incident to `.b` in `evenM ctx` belongs to `.pac`, `.sa`, `.scNear`, `.scCross`, or
`.o`. -/
theorem evenM_adj_b_family {h : ℕ} {hh : 3 ≤ h} {hodd : Odd h} (ctx : EvenLeavesCtx h hh hodd)
    {γ : EvenColor h} {w : EvenVert h} (hadj : (evenM ctx γ).Adj .b w) :
    γ.family = .pac ∨ γ.family = .sa ∨ γ.family = .scNear ∨ γ.family = .scCross ∨
      γ.family = .o := by
  have hfam : γ.family = evenFam hh s(.b, w) := evenM_adj_fam ctx γ .b w hadj
  cases w with
  | a =>
    rw [Sym2.eq_swap, evenFam_eq hh _ _ (by simp)] at hfam
    simp [evenFamUpper] at hfam; simp [hfam]
  | b => exact (hadj.ne rfl).elim
  | c | x | inA _ _ =>
    rw [evenFam_eq hh _ _ (by simp)] at hfam; simp [evenFamUpper] at hfam; simp [hfam]
  | inB s i =>
    rw [evenFam_eq hh _ _ (by simp)] at hfam
    cases hr : evenLeafRole hh (s, i) <;> simp [evenFamUpper, hr] at hfam <;> simp [hfam]
  | inC s _ =>
    rw [evenFam_eq hh _ _ (by simp)] at hfam
    cases s <;> simp [evenFamUpper] at hfam <;> simp [hfam]

/-- Every edge incident to `.c` in `evenM ctx` belongs to `.pab`, `.sa`, `.sb`, or `.o`. -/
theorem evenM_adj_c_family {h : ℕ} {hh : 3 ≤ h} {hodd : Odd h} (ctx : EvenLeavesCtx h hh hodd)
    {γ : EvenColor h} {w : EvenVert h} (hadj : (evenM ctx γ).Adj .c w) :
    γ.family = .pab ∨ γ.family = .sa ∨ γ.family = .sb ∨ γ.family = .o := by
  have hfam : γ.family = evenFam hh s(.c, w) := evenM_adj_fam ctx γ .c w hadj
  cases w with
  | a | b =>
    rw [Sym2.eq_swap, evenFam_eq hh _ _ (by simp)] at hfam
    simp [evenFamUpper] at hfam; simp [hfam]
  | c => exact (hadj.ne rfl).elim
  | x => rw [evenFam_eq hh _ _ (by simp)] at hfam; simp [evenFamUpper] at hfam; simp [hfam]
  | inA s _ | inB s _ | inC s _ =>
    rw [evenFam_eq hh _ _ (by simp)] at hfam
    cases s <;> simp [evenFamUpper] at hfam <;> simp [hfam]

/-- Every color in the `A`-palette (`pab`, `pac`, `sa`) is incident to `.inA s i`. -/
theorem evenM_exists_adj_inA {h : ℕ} {hh : 3 ≤ h} {hodd : Odd h} (ctx : EvenLeavesCtx h hh hodd)
    (s : Bool) (i : Fin (h - 1)) {γ : EvenColor h}
    (hγ : γ.family = .pab ∨ γ.family = .pac ∨ γ.family = .sa) :
    ∃ w : EvenVert h, (evenM ctx γ).Adj (.inA s i) w := by
  cases γ with
  | pab t =>
    obtain ⟨w, hw, _⟩ := ctx.sw_cov (t.cast (by omega)) (.inA s i)
      (Finset.mem_union.mpr <| Or.inl <| Finset.mem_union.mpr <| Or.inl <| by simp)
    exact ⟨w, hw⟩
  | pac t => exact ⟨evenιAC hh (ctx.σAC t (.L s i)),
      (liftGraphOfInvol_adj_img _ _ _ _ _).mpr ⟨ctx.σAC_covL t s i, rfl⟩⟩
  | sa t => exact ⟨evenιSA h (ctx.σSA t (.L s i)),
      (liftGraphOfInvol_adj_img _ _ _ _ _).mpr ⟨ctx.σSA_covL t s i, rfl⟩⟩
  | _ => simp at hγ

/-- Every color in the `B`-palette (`pab`, `pbc`, `sb`) is incident to `.inB s i`. -/
theorem evenM_exists_adj_inB {h : ℕ} {hh : 3 ≤ h} {hodd : Odd h} (ctx : EvenLeavesCtx h hh hodd)
    (s : Bool) (i : Fin (h - 1)) {γ : EvenColor h}
    (hγ : γ.family = .pab ∨ γ.family = .pbc ∨ γ.family = .sb) :
    ∃ w : EvenVert h, (evenM ctx γ).Adj (.inB s i) w := by
  cases γ with
  | pab t =>
    obtain ⟨w, hw, _⟩ := ctx.sw_cov (t.cast (by omega)) (.inB s i)
      (Finset.mem_union.mpr <| Or.inl <| Finset.mem_union.mpr <| Or.inr <| by simp)
    exact ⟨w, hw⟩
  | pbc t => exact ⟨evenιBC hh (ctx.σBC t (.L s i)),
      (liftGraphOfInvol_adj_img _ _ _ _ _).mpr ⟨ctx.σBC_covL t s i, rfl⟩⟩
  | sb t =>
    have heq : EvenVert.inB s i = evenιSB h (.L (!s) i) := by rw [evenιSB_apply]; simp [evenSBMap]
    rw [heq]
    exact ⟨evenιSB h (ctx.σSB t (.L (!s) i)),
      (liftGraphOfInvol_adj_img _ _ _ _ _).mpr ⟨ctx.σSB_covL t (!s) i, rfl⟩⟩
  | _ => simp at hγ

/-- Every color in the `C`-palette (`pac`, `pbc`, `scNear`, `scCross`) is incident to `.inC s j`. -/
theorem evenM_exists_adj_inC {h : ℕ} {hh : 3 ≤ h} {hodd : Odd h} (ctx : EvenLeavesCtx h hh hodd)
    (s : Bool) (j : Fin h) {γ : EvenColor h}
    (hγ : γ.family = .pac ∨ γ.family = .pbc ∨ γ.family = .scNear ∨ γ.family = .scCross) :
    ∃ w : EvenVert h, (evenM ctx γ).Adj (.inC s j) w := by
  cases γ with
  | pac t => exact ⟨evenιAC hh (ctx.σAC t (.C s j)),
      (liftGraphOfInvol_adj_img _ _ _ _ _).mpr ⟨ctx.σAC_covC t s j, rfl⟩⟩
  | pbc t => exact ⟨evenιBC hh (ctx.σBC t (.C s j)),
      (liftGraphOfInvol_adj_img _ _ _ _ _).mpr ⟨ctx.σBC_covC t s j, rfl⟩⟩
  | scNear i =>
    exact ⟨ctx.σNear i (.inC s j), graphOfInvol_adj.mpr ⟨(ctx.σN_covC i s j).symm, rfl⟩⟩
  | scCross d =>
    exact ⟨ctx.σCross d (.inC s j), graphOfInvol_adj.mpr ⟨(ctx.σC_covC d s j).symm, rfl⟩⟩
  | _ => simp at hγ

end EvenLeavesMatch

end Papers.arxiv_2610_21036
