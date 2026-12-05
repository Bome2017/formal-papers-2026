module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juha Kontinen, Ivano Ciardelli, "On the
   Expressive Power of Inquisitive Team Logic and Inquisitive First-Order Logic",
   arXiv:2603.08646, https://arxiv.org/abs/2603.08646, DOI:
   https://doi.org/10.4204/EPTCS.447.31. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_08646.Semantics
public import PaperLib.Computability.Complexity.PolynomialHierarchy
public import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# $\mathrm{coNP}$ Membership of `InqBT` Model Checking over Finite `{V, C}`-Structures

This module formalizes the decision problem carrier, unary encoding, and $\mathrm{coNP}$
membership half of Theorem 3 in Section 3 of Kontinen and Ciardelli (`arXiv:2603.08646`):

1. **Vocabulary and Formula**: The relational signature `vcLang` with two unary predicates `V`
   and `C`, the five-variable type `CoNPVar = {z, u, x, y, w}`, and the `InqBT` formula
   `phiCoNP := (=(x, y) → ∃i w (C(w) ∧ w ≠ z))`.
2. **Finite Model-Checking Instance and Encoding**: The canonical carrier `FiniteVCTeam`
   representing finite `{V, C}`-structures on `Fin (sizePred + 1)` together with finite teams
   over `{z, u, x, y}`, the prefix-free unary encoding `encodeFiniteVCTeam`, polynomial-time
   token extractors, and the decision language `inqBTCoNPLang`.
3. **$\mathrm{coNP}$ Membership (`theorem3_inCoNP`)**: `inqBTCoNPLang ∈ InCoNP encodeFiniteVCTeam`
   proved under standard Lean axioms via complementation (`inCoNP_iff_compl_inNP`) and an explicit
   `ArrayMachine` bitmask verifier checking subteam nonemptiness, `=(x, y)`, and coverage of all
   `C`-elements.

## Main declarations

- `VCRel`, `vcLang`, `CoNPVar`, `phiCoNP`.
- `FiniteVCTeam`, `FiniteVCTeam.toStructure`, `FiniteVCTeam.toTeam`, `inqBTCoNPLang`,
  `mem_inqBTCoNPLang_iff_forall_subteam`.
- `vcTokens`, `encodeFiniteVCTeam`, `encodeFiniteVCTeam_injective`, `vcWitnessCheck`,
  `theorem3_inCoNP`.

## Source correspondence

Corresponds to `Kontinen_Ciardelli.tex`, Section 3 (lines 348–400):
- Formula `φ` (lines 390–392): `vcLang`, `CoNPVar`, `phiCoNP`.
- Finite structure + team model-checking instance (lines 349–351, 378): `FiniteVCTeam`,
  `inqBTCoNPLang`.
- Membership in `coNP` (line 399): `vcWitnessCheck`, `theorem3_inCoNP`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_08646

open FirstOrder FirstOrder.Language

/-! ### 1. Vocabulary `{V, C}`, Variables, and the `InqBT` Formula `phiCoNP` -/

/-- Unary relation symbols `{V, C}` for encoding 3-SAT variables and clauses. -/
inductive VCRel : ℕ → Type where
  /-- Unary relation symbol `V` marking variables. -/
  | V : VCRel 1
  /-- Unary relation symbol `C` marking clauses. -/
  | C : VCRel 1
  deriving DecidableEq, Repr

/-- Relational first-order vocabulary `{V, C}` with two unary predicates and no functions. -/
def vcLang : FirstOrder.Language.{0, 0} where
  Functions _ := Empty
  Relations := VCRel

lemma vcLang_def : vcLang = ⟨fun _ ↦ Empty, VCRel⟩ := rfl

/-- Variables `{z, u, x, y, w}` used in the `coNP` model-checking formula and reduction. -/
inductive CoNPVar : Type where
  /-- Clause variable `z`. -/
  | z
  /-- Literal-position variable `u`. -/
  | u
  /-- Variable-index variable `x`. -/
  | x
  /-- Literal-polarity variable `y`. -/
  | y
  /-- Witness/auxiliary variable `w`. -/
  | w
  deriving DecidableEq, Repr

/-- The `InqBT` formula `φ := (=(x, y) → ∃i w (C(w) ∧ w ≠ z))` over `{V, C}`. -/
def phiCoNP : InqBTFormula vcLang CoNPVar :=
  .imp (.depAtom [.x] .y .w)
    (.exInq .w (.and (.atom (.rel (L := vcLang) VCRel.C fun _ ↦ .var .w))
      (.neg (.atom (.equal (.var .w) (.var .z))))))

lemma phiCoNP_def :
    phiCoNP = .imp (.depAtom [.x] .y .w)
      (.exInq .w (.and (.atom (.rel (L := vcLang) VCRel.C fun _ ↦ .var .w))
        (.neg (.atom (.equal (.var .w) (.var .z)))))) := rfl

private lemma toInqBTe_neg (φ : InqBTFormula vcLang CoNPVar) :
    φ.neg.toInqBTe = .imp φ.toInqBTe .bot := rfl

private lemma modelsDep_pair_iff {V M : Type*} (X : FirstOrder.Team V M) (x y : V) :
    X.ModelsDep [x] [y] ↔ ∀ s ∈ X, ∀ s' ∈ X, s x = s' x → s y = s' y := by
  change (∀ s ∈ X, ∀ s' ∈ X, [s x] = [s' x] → [s y] = [s' y]) ↔ _
  simp

/-! ### 2. Finite `{V, C}`-Structure + Team Carrier and Decision Language -/

/-- Canonical finite `{V, C}`-structure with nonempty domain `Fin (sizePred + 1)` paired with a
finite team over `{z, u, x, y}` listed as 4-tuples `(z, u, x, y)`. -/
structure FiniteVCTeam where
  /-- Predecessor of domain size (`|M| = sizePred + 1 ≥ 1`). -/
  sizePred : ℕ
  /-- Interpretation of unary predicate `V` on `Fin (sizePred + 1)`. -/
  VPred : Fin (sizePred + 1) → Bool
  /-- Interpretation of unary predicate `C` on `Fin (sizePred + 1)`. -/
  CPred : Fin (sizePred + 1) → Bool
  /-- Finite list of team rows `(z, u, x, y)`. -/
  rows : List (Fin (sizePred + 1) × Fin (sizePred + 1) × Fin (sizePred + 1) × Fin (sizePred + 1))

/-- Extensionality for `FiniteVCTeam`. -/
@[ext] theorem FiniteVCTeam.ext {inst₁ inst₂ : FiniteVCTeam}
    (hs : inst₁.sizePred = inst₂.sizePred)
    (hV : HEq inst₁.VPred inst₂.VPred)
    (hC : HEq inst₁.CPred inst₂.CPred)
    (hr : HEq inst₁.rows inst₂.rows) : inst₁ = inst₂ := by
  cases inst₁; cases inst₂; simp only at hs hV hC hr; subst hs; cases hV; cases hC; cases hr; rfl

/-- Concrete `vcLang`-structure on `Fin (inst.sizePred + 1)` induced by `inst`. -/
@[instance_reducible]
def FiniteVCTeam.toStructure (inst : FiniteVCTeam) :
    vcLang.Structure (Fin (inst.sizePred + 1)) where
  funMap := fun f _ ↦ Empty.elim f
  RelMap := fun r v ↦ match r with
    | .V => inst.VPred (v 0) = true
    | .C => inst.CPred (v 0) = true

@[simp] lemma FiniteVCTeam.relMap_V (inst : FiniteVCTeam)
    (v : Fin 1 → Fin (inst.sizePred + 1)) :
    let _ := inst.toStructure
    Structure.RelMap (L := vcLang) VCRel.V v ↔ inst.VPred (v 0) = true := Iff.rfl

@[simp] lemma FiniteVCTeam.relMap_C (inst : FiniteVCTeam)
    (v : Fin 1 → Fin (inst.sizePred + 1)) :
    let _ := inst.toStructure
    Structure.RelMap (L := vcLang) VCRel.C v ↔ inst.CPred (v 0) = true := Iff.rfl

/-- Embeds a 4-tuple `(z, u, x, y)` in `Fin (n + 1)` as an assignment `CoNPVar → Fin (n + 1)`. -/
def rowToAssign {n : ℕ} (r : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) :
    FirstOrder.Assignment CoNPVar (Fin (n + 1))
  | .z => r.1
  | .u => r.2.1
  | .x => r.2.2.1
  | .y => r.2.2.2
  | .w => ⟨0, Nat.succ_pos n⟩

@[simp, grind =] lemma rowToAssign_z {n : ℕ}
    (r : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) : rowToAssign r .z = r.1 := rfl

@[simp, grind =] lemma rowToAssign_u {n : ℕ}
    (r : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) : rowToAssign r .u = r.2.1 := rfl

@[simp, grind =] lemma rowToAssign_x {n : ℕ}
    (r : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) : rowToAssign r .x = r.2.2.1 := rfl

@[simp, grind =] lemma rowToAssign_y {n : ℕ}
    (r : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) : rowToAssign r .y = r.2.2.2 := rfl

/-- Finite team `X ⊆ (CoNPVar → Fin (inst.sizePred + 1))` induced by `inst.rows`. -/
def FiniteVCTeam.toTeam (inst : FiniteVCTeam) :
    FirstOrder.Team CoNPVar (Fin (inst.sizePred + 1)) :=
  { g | ∃ r ∈ inst.rows, rowToAssign r = g }

lemma FiniteVCTeam.toTeam_def (inst : FiniteVCTeam) :
    inst.toTeam = { g | ∃ r ∈ inst.rows, rowToAssign r = g } := rfl

@[simp, grind =] lemma FiniteVCTeam.mem_toTeam_iff {inst : FiniteVCTeam}
    {g : FirstOrder.Assignment CoNPVar (Fin (inst.sizePred + 1))} :
    g ∈ inst.toTeam ↔ ∃ r ∈ inst.rows, rowToAssign r = g := Iff.rfl

/-- `InqBT` finite-structure model-checking language `{ inst | inst.toStructure ⊨_X phiCoNP }`. -/
def inqBTCoNPLang : Set FiniteVCTeam :=
  { inst | let _ := inst.toStructure
    SupportsBT (Fin (inst.sizePred + 1)) inst.toTeam phiCoNP }

lemma inqBTCoNPLang_def :
    inqBTCoNPLang =
      { inst : FiniteVCTeam | let _ := inst.toStructure
        SupportsBT (Fin (inst.sizePred + 1)) inst.toTeam phiCoNP } := rfl

@[simp, grind =] lemma mem_inqBTCoNPLang_iff {inst : FiniteVCTeam} :
    inst ∈ inqBTCoNPLang ↔
      let _ := inst.toStructure
      SupportsBT (Fin (inst.sizePred + 1)) inst.toTeam phiCoNP := Iff.rfl

private lemma realize_rel_C (inst : FiniteVCTeam)
    (g : FirstOrder.Assignment CoNPVar (Fin (inst.sizePred + 1))) :
    @Atom.Realize vcLang CoNPVar (Fin (inst.sizePred + 1)) inst.toStructure g
      (.rel (L := vcLang) VCRel.C fun _ ↦ .var .w) ↔
      inst.CPred (g .w) = true := Iff.rfl

private lemma supportsBT_consequent_iff (inst : FiniteVCTeam)
    (Y : FirstOrder.Team CoNPVar (Fin (inst.sizePred + 1))) :
    (let _ := inst.toStructure
     SupportsBT (Fin (inst.sizePred + 1)) Y
       (.exInq .w (.and (.atom (.rel (L := vcLang) VCRel.C fun _ ↦ .var .w))
         (.neg (.atom (.equal (.var .w) (.var .z))))))) ↔
      Y = ∅ ∨ ∃ d : Fin (inst.sizePred + 1), inst.CPred d = true ∧ ∀ g ∈ Y, g .z ≠ d := by
  dsimp only
  rw [supportsBT_def, InqBTFormula.toInqBTe_exInq, supports_exInq]
  simp only [InqBTFormula.toInqBTe_and, InqBTFormula.toInqBTe_atom, toInqBTe_neg,
    supports_and, supports_atom, supports_imp, supports_bot, realize_rel_C,
    Atom.realize_equal, Term.realize_var, mem_teamUpdateConst_iff, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · rintro ⟨d, hC, hne⟩
    rcases Y.eq_empty_or_nonempty with rfl | ⟨g₀, hg₀⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨d, ?_, fun g hg heq ↦ ?_⟩
      · have hCd := hC g₀ hg₀
        simpa [Function.update_self] using hCd
      · have hsub := hne {Function.update g .w d} (fun _ h ↦ by
            obtain rfl := Set.mem_singleton_iff.mp h
            exact ⟨g, hg, rfl⟩) fun _ h ↦ by
          obtain rfl := Set.mem_singleton_iff.mp h
          simp [heq]
        exact Set.singleton_ne_empty _ hsub
  · rintro (rfl | ⟨d, hCd, hne⟩)
    · refine ⟨⟨0, Nat.succ_pos _⟩, fun _ h ↦ False.elim h, fun Z hZ _ ↦ ?_⟩
      exact Set.subset_empty_iff.mp (hZ.trans (fun _ ⟨_, h, _⟩ ↦ False.elim h))
    · refine ⟨d, fun g _ ↦ by simpa [Function.update_self] using hCd, fun Z hZ heq ↦ ?_⟩
      refine Set.eq_empty_of_forall_notMem fun g' hg' ↦ ?_
      rcases hZ hg' with ⟨g, hg, rfl⟩
      have hzw := heq (Function.update g .w d) hg'
      simp only [Function.update_self, Function.update_of_ne (by decide : CoNPVar.z ≠ .w)] at hzw
      exact hne g hg hzw.symm

/-- Semantic characterization of `inqBTCoNPLang`: every nonempty `=(x, y)`-subteam of `inst.toTeam`
omits at least one `C`-element from its `z`-projection. -/
theorem mem_inqBTCoNPLang_iff_forall_subteam (inst : FiniteVCTeam) :
    inst ∈ inqBTCoNPLang ↔
      ∀ Y ⊆ inst.toTeam, Y.Nonempty →
        (∀ s ∈ Y, ∀ s' ∈ Y, s .x = s' .x → s .y = s' .y) →
          ∃ d : Fin (inst.sizePred + 1), inst.CPred d = true ∧ ∀ g ∈ Y, g .z ≠ d := by
  let _ := inst.toStructure
  rw [mem_inqBTCoNPLang_iff, phiCoNP_def, supportsBT_def, InqBTFormula.toInqBTe_imp, supports_imp]
  have hiff : ∀ Y : FirstOrder.Team CoNPVar (Fin (inst.sizePred + 1)),
      (Supports (Fin (inst.sizePred + 1)) Y
        (InqBTFormula.depAtom (L := vcLang) [.x] .y .w).toInqBTe →
      Supports (Fin (inst.sizePred + 1)) Y
        (InqBTFormula.exInq (L := vcLang) .w
          (.and (.atom (.rel (L := vcLang) VCRel.C fun _ ↦ .var .w))
            (.neg (.atom (.equal (.var .w) (.var .z)))))).toInqBTe) ↔
      (Y.Nonempty → (∀ s ∈ Y, ∀ s' ∈ Y, s .x = s' .x → s .y = s' .y) →
        ∃ d : Fin (inst.sizePred + 1), inst.CPred d = true ∧ ∀ g ∈ Y, g .z ≠ d) := by
    intro Y
    change (SupportsBT (Fin (inst.sizePred + 1)) Y (.depAtom [.x] .y .w) →
      SupportsBT (Fin (inst.sizePred + 1)) Y _) ↔ _
    rw [supports_depAtom_iff_modelsDep vcLang Y [.x] .y (by decide) (by decide),
      modelsDep_pair_iff, supportsBT_consequent_iff]
    constructor
    · intro h hne hdep
      exact (h hdep).resolve_left hne.ne_empty
    · intro h hdep
      rcases Y.eq_empty_or_nonempty with rfl | hne
      · exact Or.inl rfl
      · exact Or.inr (h hne hdep)
  simp only [hiff]

/-! ### 3. Prefix-Free Unary Encoding and Polynomial-Time Token Extractors -/

/-- Token list encoding `inst : FiniteVCTeam`:
`[sizePred, rows.length] ++ VPred bits ++ CPred bits ++ flattened row coordinates`. -/
def vcTokens (inst : FiniteVCTeam) : List ℕ :=
  [inst.sizePred, inst.rows.length] ++
    ((List.finRange (inst.sizePred + 1)).map fun i ↦ cond (inst.VPred i) 1 0) ++
    ((List.finRange (inst.sizePred + 1)).map fun i ↦ cond (inst.CPred i) 1 0) ++
    (inst.rows.flatMap fun r ↦ [r.1.1, r.2.1.1, r.2.2.1.1, r.2.2.2.1])

lemma vcTokens_def (inst : FiniteVCTeam) :
    vcTokens inst =
      [inst.sizePred, inst.rows.length] ++
        ((List.finRange (inst.sizePred + 1)).map fun i ↦ cond (inst.VPred i) 1 0) ++
        ((List.finRange (inst.sizePred + 1)).map fun i ↦ cond (inst.CPred i) 1 0) ++
        (inst.rows.flatMap fun r ↦ [r.1.1, r.2.1.1, r.2.2.1.1, r.2.2.2.1]) := rfl

/-- Prefix-free unary bit-string encoding of `FiniteVCTeam`. -/
def encodeFiniteVCTeam (inst : FiniteVCTeam) : List Bool :=
  (vcTokens inst).flatMap Computability.encodeUnaryNat

lemma encodeFiniteVCTeam_def (inst : FiniteVCTeam) :
    encodeFiniteVCTeam inst = (vcTokens inst).flatMap Computability.encodeUnaryNat := rfl

private lemma length_le_length_flatMap_encodeUnaryNat (ts : List ℕ) :
    ts.length ≤ (ts.flatMap Computability.encodeUnaryNat).length := by
  induction ts with
  | nil => simp
  | cons k ts ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons,
      Computability.length_encodeUnaryNat]
    omega

private lemma length_vcTokens (inst : FiniteVCTeam) :
    (vcTokens inst).length = 4 + 2 * inst.sizePred + 4 * inst.rows.length := by
  rw [vcTokens_def, List.length_append, List.length_append, List.length_append,
    List.length_cons, List.length_cons, List.length_nil, List.length_map, List.length_finRange,
    List.length_map, List.length_finRange, List.length_flatMap]
  have h4 : (inst.rows.map fun r ↦ [r.1.1, r.2.1.1, r.2.2.1.1, r.2.2.2.1].length).sum =
      4 * inst.rows.length := by
    simp [List.map_const', Nat.mul_comm]
  rw [h4]
  omega

/-- The domain size `inst.sizePred + 1` is bounded by `(encodeFiniteVCTeam inst).length`. -/
theorem sizePred_succ_le_length_encodeFiniteVCTeam (inst : FiniteVCTeam) :
    inst.sizePred + 1 ≤ (encodeFiniteVCTeam inst).length := by
  have h1 := length_le_length_flatMap_encodeUnaryNat (vcTokens inst)
  rw [length_vcTokens] at h1
  rw [encodeFiniteVCTeam_def]
  omega

/-- The row count `inst.rows.length` is bounded by `(encodeFiniteVCTeam inst).length`. -/
theorem rows_length_le_length_encodeFiniteVCTeam (inst : FiniteVCTeam) :
    inst.rows.length ≤ (encodeFiniteVCTeam inst).length := by
  have h1 := length_le_length_flatMap_encodeUnaryNat (vcTokens inst)
  rw [length_vcTokens] at h1
  rw [encodeFiniteVCTeam_def]
  omega

private lemma getD_append_left {α : Type*} (a b : List α) (d : α) {i : ℕ} (hi : i < a.length) :
    (a ++ b).getD i d = a.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma getD_append_right {α : Type*} (a b : List α) (d : α) {i : ℕ} (hi : a.length ≤ i) :
    (a ++ b).getD i d = b.getD (i - a.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private lemma flatMap_four_getD {α : Type*} (f : α → List ℕ) (hf : ∀ a, (f a).length = 4)
    (L : List α) (j k : ℕ) (hk : k < 4) :
    (L.flatMap f).getD (4 * j + k) 0 = (L[j]?.map fun a ↦ (f a).getD k 0).getD 0 := by
  induction L generalizing j with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons]
    cases j with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, getD_append_left _ _ _ (by rw [hf]; exact hk)]
      rfl
    | succ j' =>
      rw [getD_append_right _ _ _ (by rw [hf]; omega),
        show 4 * (j' + 1) + k - (f a).length = 4 * j' + k by rw [hf]; omega]
      exact ih j'

private lemma nthUnaryToken_encodeFiniteVCTeam (inst : FiniteVCTeam) (r : ℕ) :
    Computability.nthUnaryToken (encodeFiniteVCTeam inst) r = (vcTokens inst).getD r 0 := by
  rw [encodeFiniteVCTeam_def, Computability.nthUnaryToken_flatMap_encodeUnaryNat]

private lemma nthUnaryToken_vc_sizePred (inst : FiniteVCTeam) :
    Computability.nthUnaryToken (encodeFiniteVCTeam inst) 0 = inst.sizePred := by
  rw [nthUnaryToken_encodeFiniteVCTeam, vcTokens_def, List.append_assoc, List.append_assoc]
  rfl

private lemma nthUnaryToken_vc_numRows (inst : FiniteVCTeam) :
    Computability.nthUnaryToken (encodeFiniteVCTeam inst) 1 = inst.rows.length := by
  rw [nthUnaryToken_encodeFiniteVCTeam, vcTokens_def, List.append_assoc, List.append_assoc]
  rfl

private lemma vcTokens_seg_lengths (inst : FiniteVCTeam) :
    ([inst.sizePred, inst.rows.length] ++
      ((List.finRange (inst.sizePred + 1)).map fun j ↦ cond (inst.VPred j) 1 0)).length =
        inst.sizePred + 3 ∧
    ([inst.sizePred, inst.rows.length] ++
      ((List.finRange (inst.sizePred + 1)).map fun j ↦ cond (inst.VPred j) 1 0) ++
      ((List.finRange (inst.sizePred + 1)).map fun j ↦ cond (inst.CPred j) 1 0)).length =
        2 * inst.sizePred + 4 := by
  simp; omega

private lemma nthUnaryToken_vc_VPred (inst : FiniteVCTeam) {i : ℕ} (hi : i < inst.sizePred + 1) :
    Computability.nthUnaryToken (encodeFiniteVCTeam inst) (2 + i) =
      cond (inst.VPred ⟨i, hi⟩) 1 0 := by
  obtain ⟨hl1, hl2⟩ := vcTokens_seg_lengths inst
  rw [nthUnaryToken_encodeFiniteVCTeam, vcTokens_def,
    getD_append_left _ _ 0 (by rw [hl2]; omega),
    getD_append_left _ _ 0 (by rw [hl1]; omega),
    getD_append_right _ _ 0 (by simp)]
  simp [hi, List.getD_eq_getElem?_getD]

private lemma nthUnaryToken_vc_CPred (inst : FiniteVCTeam) {i : ℕ} (hi : i < inst.sizePred + 1) :
    Computability.nthUnaryToken (encodeFiniteVCTeam inst) (inst.sizePred + 3 + i) =
      cond (inst.CPred ⟨i, hi⟩) 1 0 := by
  obtain ⟨hl1, hl2⟩ := vcTokens_seg_lengths inst
  rw [nthUnaryToken_encodeFiniteVCTeam, vcTokens_def,
    getD_append_left _ _ 0 (by rw [hl2]; omega),
    getD_append_right _ _ 0 (by rw [hl1]; omega), hl1,
    show inst.sizePred + 3 + i - (inst.sizePred + 3) = i by omega]
  simp [hi, List.getD_eq_getElem?_getD]

private lemma nthUnaryToken_vc_row (inst : FiniteVCTeam) (j k : ℕ) (hk : k < 4) :
    Computability.nthUnaryToken (encodeFiniteVCTeam inst) (2 * inst.sizePred + 4 + 4 * j + k) =
      (inst.rows[j]?.map fun r ↦ [r.1.1, r.2.1.1, r.2.2.1.1, r.2.2.2.1].getD k 0).getD 0 := by
  obtain ⟨_, hl2⟩ := vcTokens_seg_lengths inst
  rw [nthUnaryToken_encodeFiniteVCTeam, vcTokens_def,
    getD_append_right _ _ 0 (by rw [hl2]; omega), hl2,
    show 2 * inst.sizePred + 4 + 4 * j + k - (2 * inst.sizePred + 4) = 4 * j + k by omega]
  exact flatMap_four_getD _ (fun _ ↦ rfl) inst.rows j k hk

private lemma decide_cond_one_zero (b : Bool) : decide ((cond b 1 0 : ℕ) = 1) = b := by
  cases b <;> rfl

/-- `encodeFiniteVCTeam` is injective on `FiniteVCTeam`. -/
theorem encodeFiniteVCTeam_injective : Function.Injective encodeFiniteVCTeam := by
  intro ⟨n₁, V₁, C₁, rs₁⟩ ⟨n₂, V₂, C₂, rs₂⟩ heq
  have hn : n₁ = n₂ := by
    simpa [nthUnaryToken_vc_sizePred] using
      congrArg (fun s ↦ Computability.nthUnaryToken s 0) heq
  subst hn
  have hlen : rs₁.length = rs₂.length := by
    simpa [nthUnaryToken_vc_numRows] using
      congrArg (fun s ↦ Computability.nthUnaryToken s 1) heq
  have hbool : ∀ b₁ b₂ : Bool, (cond b₁ 1 0 : ℕ) = cond b₂ 1 0 → b₁ = b₂ := fun b₁ b₂ h ↦ by
    simpa [decide_cond_one_zero] using congrArg (fun x ↦ decide (x = 1)) h
  have hV : V₁ = V₂ := funext fun ⟨i, hi⟩ ↦ by
    have h := congrArg (fun s ↦ Computability.nthUnaryToken s (2 + i)) heq
    rw [nthUnaryToken_vc_VPred _ hi, nthUnaryToken_vc_VPred _ hi] at h
    exact hbool _ _ h
  have hC : C₁ = C₂ := funext fun ⟨i, hi⟩ ↦ by
    have h := congrArg (fun s ↦ Computability.nthUnaryToken s (n₁ + 3 + i)) heq
    rw [nthUnaryToken_vc_CPred _ hi, nthUnaryToken_vc_CPred _ hi] at h
    exact hbool _ _ h
  have hrs : rs₁ = rs₂ := List.ext_getElem hlen fun j hj₁ hj₂ ↦ by
    have hcoord (k : ℕ) (hk : k < 4) :
        ([rs₁[j].1.1, rs₁[j].2.1.1, rs₁[j].2.2.1.1, rs₁[j].2.2.2.1].getD k 0) =
          ([rs₂[j].1.1, rs₂[j].2.1.1, rs₂[j].2.2.1.1, rs₂[j].2.2.2.1].getD k 0) := by
      have h := congrArg (fun s ↦ Computability.nthUnaryToken s (2 * n₁ + 4 + 4 * j + k)) heq
      rw [nthUnaryToken_vc_row _ j k hk, nthUnaryToken_vc_row _ j k hk,
        List.getElem?_eq_getElem hj₁, List.getElem?_eq_getElem hj₂] at h
      exact h
    exact Prod.ext (Fin.ext (hcoord 0 (by omega)))
      (Prod.ext (Fin.ext (hcoord 1 (by omega)))
        (Prod.ext (Fin.ext (hcoord 2 (by omega))) (Fin.ext (hcoord 3 (by omega)))))
  subst hV hC hrs; rfl

section LocalPolyCombinators
open Computability
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalPolyCombinators

/-- Totalized `CPred` lookup at index `d : ℕ` (`false` if out of bounds). -/
def vcCPredNat (inst : FiniteVCTeam) (d : ℕ) : Bool :=
  if h : d < inst.sizePred + 1 then inst.CPred ⟨d, h⟩ else false

/-- Totalized `z`-coordinate lookup for row `j` (`0` if out of bounds). -/
def vcRowZ (inst : FiniteVCTeam) (j : ℕ) : ℕ := (inst.rows[j]?.map fun r ↦ r.1.1).getD 0

/-- Totalized `x`-coordinate lookup for row `j` (`0` if out of bounds). -/
def vcRowX (inst : FiniteVCTeam) (j : ℕ) : ℕ := (inst.rows[j]?.map fun r ↦ r.2.2.1.1).getD 0

/-- Totalized `y`-coordinate lookup for row `j` (`0` if out of bounds). -/
def vcRowY (inst : FiniteVCTeam) (j : ℕ) : ℕ := (inst.rows[j]?.map fun r ↦ r.2.2.2.1).getD 0

lemma vcCPredNat_of_lt {inst : FiniteVCTeam} {d : ℕ} (hd : d < inst.sizePred + 1) :
    vcCPredNat inst d = inst.CPred ⟨d, hd⟩ := dite_eq_left hd
lemma vcRowZ_of_lt {inst : FiniteVCTeam} {j : ℕ} (hj : j < inst.rows.length) :
    vcRowZ inst j = (inst.rows[j]'hj).1.1 := by simp [vcRowZ, List.getElem?_eq_getElem hj]
lemma vcRowX_of_lt {inst : FiniteVCTeam} {j : ℕ} (hj : j < inst.rows.length) :
    vcRowX inst j = (inst.rows[j]'hj).2.2.1.1 := by simp [vcRowX, List.getElem?_eq_getElem hj]
lemma vcRowY_of_lt {inst : FiniteVCTeam} {j : ℕ} (hj : j < inst.rows.length) :
    vcRowY inst j = (inst.rows[j]'hj).2.2.2.1 := by simp [vcRowY, List.getElem?_eq_getElem hj]

private lemma finiteVCTeam_encode_id :
    Computability.ComputableInPolyTime encodeFiniteVCTeam (id : List Bool → List Bool)
      encodeFiniteVCTeam :=
  (Computability.ComputableInPolyTime.reencode
    (Computability.computableInPolyTime_id (id : List Bool → List Bool))) fun _ ↦ rfl

private lemma poly_vcSizePred :
    Computability.ComputableInPolyTime encodeFiniteVCTeam Computability.unaryUnit
      (fun inst ↦ inst.sizePred) :=
  ((finiteVCTeam_encode_id.prodMk (pconst 0)).comp
    Computability.computableInPolyTime_nthUnaryToken).of_eq nthUnaryToken_vc_sizePred

private lemma poly_vcNumRows :
    Computability.ComputableInPolyTime encodeFiniteVCTeam Computability.unaryUnit
      (fun inst ↦ inst.rows.length) :=
  ((finiteVCTeam_encode_id.prodMk (pconst 1)).comp
    Computability.computableInPolyTime_nthUnaryToken).of_eq nthUnaryToken_vc_numRows

private lemma poly_vcCPredNat :
    Computability.ComputableInPolyTime
      (Computability.encodeProdList encodeFiniteVCTeam Computability.unaryUnit)
      Computability.encodeBool (fun p ↦ vcCPredNat p.1 p.2) := by
  have hsz : Computability.ComputableInPolyTime
      (Computability.encodeProdList encodeFiniteVCTeam Computability.unaryUnit)
      Computability.unaryUnit (fun p ↦ p.1.sizePred + 1) :=
    pfst.comp (poly_vcSizePred.comp Computability.computableInPolyTime_succ_unary)
  have htok : Computability.ComputableInPolyTime
      (Computability.encodeProdList encodeFiniteVCTeam Computability.unaryUnit)
      Computability.unaryUnit
      (fun p ↦ Computability.nthUnaryToken (encodeFiniteVCTeam p.1) (p.1.sizePred + 3 + p.2)) :=
    ((pfst.comp finiteVCTeam_encode_id).prodMk
      (padd (padd (pfst.comp poly_vcSizePred) (pconst 3)) psnd)).comp
        Computability.computableInPolyTime_nthUnaryToken
  refine ((plt psnd hsz).and (peq htok (pconst 1))).of_eq fun ⟨inst, d⟩ ↦ ?_
  dsimp only [Function.comp_apply, vcCPredNat]
  split_ifs with hd
  · rw [nthUnaryToken_vc_CPred inst hd, decide_eq_true hd, Bool.true_and, decide_cond_one_zero]
  · simp [hd]

private lemma poly_vcRowCoord (k : ℕ) (hk : k < 4) (f : FiniteVCTeam → ℕ → ℕ)
    (hf : ∀ inst j, f inst j =
      (inst.rows[j]?.map fun r ↦ [r.1.1, r.2.1.1, r.2.2.1.1, r.2.2.2.1].getD k 0).getD 0) :
    Computability.ComputableInPolyTime
      (Computability.encodeProdList encodeFiniteVCTeam Computability.unaryUnit)
      Computability.unaryUnit (fun p ↦ f p.1 p.2) :=
  (((pfst.comp finiteVCTeam_encode_id).prodMk
    (padd (padd (padd (pmul (pconst 2) (pfst.comp poly_vcSizePred)) (pconst 4))
      (pmul (pconst 4) psnd)) (pconst k))).comp
      Computability.computableInPolyTime_nthUnaryToken).of_eq fun ⟨inst, j⟩ ↦ by
    dsimp only [Function.comp_apply]
    rw [nthUnaryToken_vc_row inst j k hk, hf]

private lemma poly_vcRowZ :
    Computability.ComputableInPolyTime
      (Computability.encodeProdList encodeFiniteVCTeam Computability.unaryUnit)
      Computability.unaryUnit (fun p ↦ vcRowZ p.1 p.2) :=
  poly_vcRowCoord 0 (by omega) vcRowZ fun _ _ ↦ rfl

private lemma poly_vcRowX :
    Computability.ComputableInPolyTime
      (Computability.encodeProdList encodeFiniteVCTeam Computability.unaryUnit)
      Computability.unaryUnit (fun p ↦ vcRowX p.1 p.2) :=
  poly_vcRowCoord 2 (by omega) vcRowX fun _ _ ↦ rfl

private lemma poly_vcRowY :
    Computability.ComputableInPolyTime
      (Computability.encodeProdList encodeFiniteVCTeam Computability.unaryUnit)
      Computability.unaryUnit (fun p ↦ vcRowY p.1 p.2) :=
  poly_vcRowCoord 3 (by omega) vcRowY fun _ _ ↦ rfl

/-! ### 4. $\mathrm{coNP}$ Membership of `inqBTCoNPLang` (`theorem3_inCoNP`) -/

/-- Polynomial-time witness verifier for the complement `inqBTCoNPLangᶜ`: checks that the bitmask
`w : List Bool` selects a nonempty subteam satisfying `=(x, y)` and hitting every `C`-element. -/
def vcWitnessCheck (p : FiniteVCTeam × List Bool) : Bool :=
  let inst := p.1
  let w := p.2
  let m := inst.rows.length
  let nonempty := (List.range m).any fun j ↦ w.getD j false
  let dep := (List.range m).all fun j₁ ↦ (List.range m).all fun j₂ ↦
    !(w.getD j₁ false && w.getD j₂ false) ||
      !(decide (vcRowX inst j₁ = vcRowX inst j₂)) ||
      decide (vcRowY inst j₁ = vcRowY inst j₂)
  let coversC := (List.range (inst.sizePred + 1)).all fun d ↦
    !(vcCPredNat inst d) ||
      (List.range m).any fun j ↦ w.getD j false && decide (vcRowZ inst j = d)
  nonempty && dep && coversC

lemma vcWitnessCheck_def (p : FiniteVCTeam × List Bool) :
    vcWitnessCheck p =
      (((List.range p.1.rows.length).any fun j ↦ p.2.getD j false) &&
        ((List.range p.1.rows.length).all fun j₁ ↦ (List.range p.1.rows.length).all fun j₂ ↦
          !(p.2.getD j₁ false && p.2.getD j₂ false) ||
            !(decide (vcRowX p.1 j₁ = vcRowX p.1 j₂)) ||
            decide (vcRowY p.1 j₁ = vcRowY p.1 j₂)) &&
        ((List.range (p.1.sizePred + 1)).all fun d ↦
          !(vcCPredNat p.1 d) ||
            (List.range p.1.rows.length).any fun j ↦
              p.2.getD j false && decide (vcRowZ p.1 j = d))) := rfl

private lemma computableInPolyTime_vcWitnessCheck :
    Computability.ComputableInPolyTime (Computability.encodeProdList encodeFiniteVCTeam id)
      Computability.encodeBool vcWitnessCheck := by
  open Computability in
  let enc := encodeProdList encodeFiniteVCTeam (id : List Bool → List Bool)
  let encJ := encodeProdList enc unaryUnit
  let encJJ := encodeProdList encJ unaryUnit
  have hm : ComputableInPolyTime enc unaryUnit
      (fun p : FiniteVCTeam × List Bool ↦ p.1.rows.length) := pfst.comp poly_vcNumRows
  have hN : ComputableInPolyTime enc unaryUnit
      (fun p : FiniteVCTeam × List Bool ↦ p.1.sizePred + 1) :=
    pfst.comp (poly_vcSizePred.comp computableInPolyTime_succ_unary)
  have hnonempty : ComputableInPolyTime enc encodeBool
      (fun p : FiniteVCTeam × List Bool ↦
        (List.range p.1.rows.length).any fun j ↦ p.2.getD j false) :=
    hm.exists_lt (pgetD (pfst.comp psnd) psnd)
  have hmJ : ComputableInPolyTime encJ unaryUnit
      (fun q : (FiniteVCTeam × List Bool) × ℕ ↦ q.1.1.rows.length) := pfst.comp hm
  have hwJJ : ComputableInPolyTime encJJ (id : List Bool → List Bool)
      (fun q : ((FiniteVCTeam × List Bool) × ℕ) × ℕ ↦ q.1.1.2) := (pfst.comp pfst).comp psnd
  have hj₁ : ComputableInPolyTime encJJ unaryUnit
      (fun q : ((FiniteVCTeam × List Bool) × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hj₂ : ComputableInPolyTime encJJ unaryUnit
      (fun q : ((FiniteVCTeam × List Bool) × ℕ) × ℕ ↦ q.2) := psnd
  have hp₁ : ComputableInPolyTime encJJ (encodeProdList encodeFiniteVCTeam unaryUnit)
      (fun q : ((FiniteVCTeam × List Bool) × ℕ) × ℕ ↦ (q.1.1.1, q.1.2)) :=
    ((pfst.comp pfst).comp pfst).prodMk hj₁
  have hp₂ : ComputableInPolyTime encJJ (encodeProdList encodeFiniteVCTeam unaryUnit)
      (fun q : ((FiniteVCTeam × List Bool) × ℕ) × ℕ ↦ (q.1.1.1, q.2)) :=
    ((pfst.comp pfst).comp pfst).prodMk hj₂
  have hdep := hm.forall_lt (hmJ.forall_lt
    ((((pgetD hwJJ hj₁).and (pgetD hwJJ hj₂)).not.or
      (peq (hp₁.comp poly_vcRowX) (hp₂.comp poly_vcRowX)).not).or
      (peq (hp₁.comp poly_vcRowY) (hp₂.comp poly_vcRowY))))
  have hz := hp₂.comp poly_vcRowZ
  have hcovInner := hmJ.exists_lt ((pgetD hwJJ hj₂).and (peq hz hj₁))
  have hcov := hN.forall_lt
    (((((pfst.comp pfst).prodMk psnd).comp poly_vcCPredNat).not).or hcovInner)
  exact ((hnonempty.and hdep).and hcov).of_eq fun _ ↦ rfl

/-- **Theorem 3 (Membership in $\mathrm{coNP}$)**: `inqBTCoNPLang ∈ InCoNP encodeFiniteVCTeam`. -/
theorem theorem3_inCoNP : Computability.InCoNP encodeFiniteVCTeam inqBTCoNPLang := by
  refine Computability.inCoNP_iff_compl_inNP.mpr
    (Computability.inNP_iff.mpr ⟨Polynomial.X, vcWitnessCheck,
      computableInPolyTime_vcWitnessCheck, fun inst ↦ ?_⟩)
  rw [Set.mem_compl_iff, mem_inqBTCoNPLang_iff_forall_subteam]
  push Not
  simp only [Polynomial.eval_X, vcWitnessCheck_def, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_eq,
    List.any_eq_true, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨Y, hYsub, hYne, hYdep, hYC⟩
    classical
    let w : List Bool := inst.rows.map fun r ↦ decide (rowToAssign r ∈ Y)
    have hw_len : w.length ≤ (encodeFiniteVCTeam inst).length := by
      simpa [w] using rows_length_le_length_encodeFiniteVCTeam inst
    have hw_get : ∀ j (hj : j < inst.rows.length),
        w.getD j false = true ↔ rowToAssign (inst.rows[j]'hj) ∈ Y := by
      intro j hj
      simp [w, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    refine ⟨w, hw_len, ⟨?_, ?_⟩, ?_⟩
    · rcases hYne with ⟨g, hgY⟩
      obtain ⟨r, hr, rfl⟩ := hYsub hgY
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
      exact ⟨j, hj, (hw_get j hj).mpr hgY⟩
    · intro j₁ hj₁ j₂ hj₂
      by_cases hw₁ : w.getD j₁ false = true
      · by_cases hw₂ : w.getD j₂ false = true
        · by_cases hx : vcRowX inst j₁ = vcRowX inst j₂
          · right
            have hg₁ := (hw_get j₁ hj₁).mp hw₁
            have hg₂ := (hw_get j₂ hj₂).mp hw₂
            rw [vcRowX_of_lt hj₁, vcRowX_of_lt hj₂] at hx
            have hxeq : rowToAssign (inst.rows[j₁]'hj₁) .x =
                rowToAssign (inst.rows[j₂]'hj₂) .x := Fin.ext hx
            have hy := hYdep _ hg₁ _ hg₂ hxeq
            rw [vcRowY_of_lt hj₁, vcRowY_of_lt hj₂]
            exact congrArg Fin.val hy
          · left; right; exact hx
        · left; left; right; exact Bool.eq_false_iff.mpr hw₂
      · left; left; left; exact Bool.eq_false_iff.mpr hw₁
    · intro d hd
      by_cases hCd : vcCPredNat inst d = true
      · rw [vcCPredNat_of_lt hd] at hCd
        obtain ⟨g, hgY, hgz⟩ := hYC ⟨d, hd⟩ hCd
        obtain ⟨r, hr, rfl⟩ := hYsub hgY
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
        refine Or.inr ⟨j, hj, (hw_get j hj).mpr hgY, ?_⟩
        rw [vcRowZ_of_lt hj]
        exact congrArg Fin.val hgz
      · exact Or.inl (Bool.eq_false_iff.mpr hCd)
  · rintro ⟨w, _, ⟨⟨j₀, hj₀, hw₀⟩, hdep⟩, hcov⟩
    let Y : FirstOrder.Team CoNPVar (Fin (inst.sizePred + 1)) :=
      { g | ∃ (j : ℕ) (hj : j < inst.rows.length),
        w.getD j false = true ∧ rowToAssign (inst.rows[j]'hj) = g }
    refine ⟨Y, ?_, ⟨rowToAssign (inst.rows[j₀]'hj₀), j₀, hj₀, hw₀, rfl⟩, ?_, ?_⟩
    · rintro g ⟨j, hj, _, rfl⟩
      exact ⟨inst.rows[j]'hj, List.getElem_mem hj, rfl⟩
    · rintro _ ⟨j₁, hj₁, hw₁, rfl⟩ _ ⟨j₂, hj₂, hw₂, rfl⟩ hxeq
      have h := hdep j₁ hj₁ j₂ hj₂
      rw [vcRowX_of_lt hj₁, vcRowX_of_lt hj₂, vcRowY_of_lt hj₁, vcRowY_of_lt hj₂] at h
      have hxv : (inst.rows[j₁]'hj₁).2.2.1.1 = (inst.rows[j₂]'hj₂).2.2.1.1 :=
        congrArg Fin.val hxeq
      rcases h with (hbad | hxne) | hy
      · rcases hbad with h1 | h2
        · exact absurd (h1.symm.trans hw₁) (by decide)
        · exact absurd (h2.symm.trans hw₂) (by decide)
      · exact (hxne hxv).elim
      · exact Fin.ext hy
    · intro d hCd
      rcases hcov d.1 d.2 with hCfalse | ⟨j, hj, hwj, hzj⟩
      · rw [vcCPredNat_of_lt d.2, hCd] at hCfalse
        cases hCfalse
      · refine ⟨rowToAssign (inst.rows[j]'hj), ⟨j, hj, hwj, rfl⟩, ?_⟩
        rw [vcRowZ_of_lt hj] at hzj
        exact Fin.ext hzj

end Papers.arxiv_2603_08646
