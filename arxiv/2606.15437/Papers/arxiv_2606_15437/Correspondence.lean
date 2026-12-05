module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Baris Basaran,
   "GPU-Accelerated Search and Certification of Bounded Indistinguishability in Finite Kripke
   Semantics", arXiv:2606.15437, https://arxiv.org/abs/2606.15437. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_15437.Frontier
public import Papers.arxiv_2606_15437.Indistinguishability
import Mathlib.Tactic.FinCases

/-! # Correspondence Recovery, Sahlqvist Landmarks, and McKinsey Control

This module formalizes Section 10 (`sec:backproject`, `main.tex:1166-1228`) of `arXiv:2606.15437`:
Proposition 6 (`prop:bp`, soundness of correspondence recovery over the searched universe), full
frame-correspondence theorems for all eight Sahlqvist landmarks of Table 6 (`tab:backproj`)
reusing `Cslib.Logic.Modal.Unimodal`, the McKinsey non-recovery control over `N = 4`, and
unconditional non-degenerate joint non-vacuity witnesses for the formalization's main structures
and predicates.

## Main definitions

* `Papers.arxiv_2606_15437.valLe` and `Papers.arxiv_2606_15437.extLe`: finite-universe
  validity and frame-condition extensions `Val_{≤N}(φ)` and `Ext_{≤N}(X)`.
* `Papers.arxiv_2606_15437.IsRecovered`: exact extension agreement `Val_{≤N}(φ) = Ext_{≤N}(X)`.
* `Papers.arxiv_2606_15437.LibraryCondition`: the eight first-order frame conditions of Table 6.

## Main results

* `Papers.arxiv_2606_15437.correspondence_recovery_sound`: Proposition 6 (`prop:bp`,
  `main.tex:1176-1186`).
* `Papers.arxiv_2606_15437.sahlqvist_correspondences`: exact frame correspondences for `T`, `D`,
  `4`, `5`, `B`, `CD`, `C4`, `G` (Table 6).
* `Papers.arxiv_2606_15437.mckinsey_not_recovered_by_library`: McKinsey axiom `M` matches none
  of the eight library conditions over `N = 4` (Table 6).
* `Papers.arxiv_2606_15437.nonvacuity_main_witnesses`: unconditional non-degenerate joint
  non-vacuity witnesses for main structures and predicates.
-/

public section

namespace Papers.arxiv_2606_15437

universe u v

open Cslib Cslib.Logic.Modal
open scoped Cslib.Logic.Modal.Satisfies Cslib.Logic.InferenceSystem

/-! ### Correspondence Recovery Over `≤ N` Worlds (Proposition 6, `prop:bp`) -/

/-- The finite universe of all labelled frames of size `≤ N`. -/
abbrev BoundedFrame (N : ℕ) : Type := Σ n : Fin (N + 1), FinFrame n.val

/-- Validity extension `Val_{≤N}(φ) = {F : |F| ≤ N | F ⊨ φ}` (`main.tex:1171`). -/
@[expose]
def valLe (N : ℕ) {Atom : Type v} (φ : ModalFormula Atom) : Set (BoundedFrame N) :=
  {p | FrameValid p.2 φ}

/-- Condition extension `Ext_{≤N}(X) = {F : |F| ≤ N | F ⊨ X}` (`main.tex:1173`). -/
@[expose]
def extLe (N : ℕ) (X : ∀ {n : ℕ}, FinFrame n → Prop) : Set (BoundedFrame N) :=
  {p | X p.2}

/-- A frame condition `X` is recovered for `φ` over `N` iff `Val_{≤N}(φ) = Ext_{≤N}(X)`
(`main.tex:1173-1174`). -/
def IsRecovered (N : ℕ) {Atom : Type v} (φ : ModalFormula Atom)
    (X : ∀ {n : ℕ}, FinFrame n → Prop) : Prop :=
  valLe N φ = extLe N X

/-- Characterization of `IsRecovered` without unfolding the definition. -/
theorem isRecovered_iff {N : ℕ} {Atom : Type v} {φ : ModalFormula Atom}
    {X : ∀ {n : ℕ}, FinFrame n → Prop} :
    IsRecovered N φ X ↔ valLe N φ = extLe N X :=
  Iff.rfl

/-- `X†` is a frame correspondent of `φ` (in universe `u`) iff `F ⊨ φ ↔ X† F` for all frames `F`. -/
def IsFrameCorrespondent {Atom : Type v} (φ : ModalFormula Atom)
    (X : ∀ {W : Type u}, KripkeFrame W → Prop) : Prop :=
  ∀ (W : Type u) (F : KripkeFrame W), FrameValid F φ ↔ X F

/-- Characterization of `IsFrameCorrespondent` without unfolding the definition. -/
theorem isFrameCorrespondent_iff {Atom : Type v} {φ : ModalFormula Atom}
    {X : ∀ {W : Type u}, KripkeFrame W → Prop} :
    IsFrameCorrespondent.{u} φ X ↔ ∀ (W : Type u) (F : KripkeFrame W), FrameValid F φ ↔ X F :=
  Iff.rfl

/-- **Proposition 6 (Soundness over the searched universe, `prop:bp`, `main.tex:1176-1186`)**:
1. If `X` is recovered for `φ` over `N`, then `F ⊨ φ ↔ X F` for every frame `F` of size `≤ N`.
2. If moreover `φ` has frame correspondent `X†` (e.g. a Sahlqvist formula with first-order
   correspondent `X†`), then `X` and `X†` agree on all frames of size `≤ N`. -/
theorem correspondence_recovery_sound (N : ℕ) {Atom : Type v} (φ : ModalFormula Atom)
    (X : ∀ {n : ℕ}, FinFrame n → Prop) (hRec : IsRecovered N φ X) :
    (∀ (n : ℕ) (_ : n ≤ N) (F : FinFrame n), FrameValid F φ ↔ X F) ∧
    (∀ (Xdag : ∀ {W : Type}, KripkeFrame W → Prop),
      IsFrameCorrespondent.{0} φ Xdag →
        ∀ (n : ℕ) (_ : n ≤ N) (F : FinFrame n), X F ↔ Xdag F) := by
  have hEq : ∀ (n : ℕ) (hn : n ≤ N) (F : FinFrame n), FrameValid F φ ↔ X F := by
    intro n hn F
    have hSet := isRecovered_iff.mp hRec
    have hMem : (⟨⟨n, Nat.lt_succ_of_le hn⟩, F⟩ : BoundedFrame N) ∈ valLe N φ ↔
        (⟨⟨n, Nat.lt_succ_of_le hn⟩, F⟩ : BoundedFrame N) ∈ extLe N X := by
      rw [hSet]
    simpa [valLe, extLe] using hMem
  refine ⟨hEq, fun Xdag hCorr n hn F => ?_⟩
  exact (hEq n hn F).symm.trans ((isFrameCorrespondent_iff.mp hCorr) (Fin n) F)

/-! ### Table 6 (`tab:backproj`): Sahlqvist Frame Correspondences & McKinsey Control -/

/-- The eight first-order frame conditions in the back-projection library of Table 6
(`main.tex:1188-1209`). -/
inductive LibraryCondition : Type where
  | reflexive
  | serial
  | transitive
  | euclidean
  | symmetric
  | partiallyFunctional
  | dense
  | directed
  deriving DecidableEq

/-- Semantics of each Table 6 first-order frame condition on an arbitrary `KripkeFrame W`. -/
@[expose]
def LibraryCondition.Holds {W : Type u} (c : LibraryCondition) (F : KripkeFrame W) : Prop :=
  match c with
  | .reflexive => Std.Refl F.rel
  | .serial => Relation.Serial F.rel
  | .transitive => IsTrans W F.rel
  | .euclidean => Relation.RightEuclidean F.rel
  | .symmetric => Std.Symm F.rel
  | .partiallyFunctional => Relator.RightUnique F.rel
  | .dense => ∀ u v, F.rel u v → ∃ z, F.rel u z ∧ F.rel z v
  | .directed => Relation.Diamond F.rel

/-- Axiom T (`□p₀ → p₀`) corresponds to reflexivity (`Std.Refl`). -/
theorem correspondence_T :
    IsFrameCorrespondent.{u} namedAxiomT (fun F => LibraryCondition.reflexive.Holds F) := by
  rw [isFrameCorrespondent_iff]
  intro W F
  rw [frameValid_iff]
  constructor
  · intro h
    refine ⟨fun w => ?_⟩
    by_contra hNotRefl
    have hVal := h (fun u _ => u ≠ w) w
    have hBox : Satisfies ⟨F, fun u _ => u ≠ w⟩ w (.box (.atom 0)) :=
      fun v hv heq => hNotRefl (heq ▸ hv)
    exact hVal hBox rfl
  · intro hRefl V w hBox
    exact hBox w (hRefl.refl w)

/-- Axiom D (`□p₀ → ◇p₀`) corresponds to seriality (`Relation.Serial`), reusing
`Cslib.Logic.Modal.Satisfies.d` and `d_serial`. -/
theorem correspondence_D :
    IsFrameCorrespondent.{u} namedAxiomD (fun F => LibraryCondition.serial.Holds F) := by
  rw [isFrameCorrespondent_iff]
  intro W F
  constructor
  · intro h
    have hCslib : ∀ ψ : Unimodal.Proposition (Fin 2),
        Axiom (F.toCslib (Fin 2))⇓(Cslib.Logic.HasImp.imp
          (Cslib.Logic.HasBox.box ψ) (Cslib.Logic.HasDiamond.diamond ψ)) := by
      intro ψ V w
      have hInst := frameValid_iff.mp h (fun u _ => ⇓Modal[⟨F.toCslib (Fin 2), V⟩, u ⊨ ψ]) w
      change (∀ v, F.rel w v → ⇓Modal[⟨F.toCslib (Fin 2), V⟩, v ⊨ ψ]) →
        ∃ v, F.rel w v ∧ ⇓Modal[⟨F.toCslib (Fin 2), V⟩, v ⊨ ψ] at hInst
      rw [Cslib.Logic.Modal.Satisfies.imp_iff_imp, Cslib.Logic.Modal.Satisfies.box_iff_forall,
        Cslib.Logic.Modal.Satisfies.diamond_iff_exists]
      exact hInst
    exact Cslib.Logic.Modal.Satisfies.d_serial (F.toCslib (Fin 2)) hCslib
  · intro hSer
    have : Relation.Serial (F.toCslib (Fin 2)).rel := hSer
    rw [frameValid_iff_cslib_axiom]
    exact Cslib.Logic.Modal.Satisfies.d (F.toCslib (Fin 2)) (ModalFormula.atom 0).toCslib

/-- Axiom 4 (`□p₀ → □□p₀`) corresponds to transitivity (`IsTrans`). -/
theorem correspondence_4 :
    IsFrameCorrespondent.{u} namedAxiom4 (fun F => LibraryCondition.transitive.Holds F) := by
  rw [isFrameCorrespondent_iff]
  intro W F
  rw [frameValid_iff]
  constructor
  · intro h
    refine ⟨fun u v z huv hvz => ?_⟩
    exact h (fun x _ => F.rel u x) u (fun y huy => huy) v huv z hvz
  · intro hTrans V w hBox v hv z hz
    exact hBox z (hTrans.trans w v z hv hz)

/-- Axiom 5 (`◇p₀ → □◇p₀`) corresponds to right-Euclideanness (`Relation.RightEuclidean`),
reusing `Cslib.Logic.Modal.Satisfies.unimodal_five` and `unimodal_five_rightEuclidean`. -/
theorem correspondence_5 :
    IsFrameCorrespondent.{u} namedAxiom5 (fun F => LibraryCondition.euclidean.Holds F) := by
  rw [isFrameCorrespondent_iff]
  intro W F
  constructor
  · intro h
    have hCslib : ∀ ψ : Unimodal.Proposition (Fin 2),
        Axiom (F.toCslib (Fin 2))⇓(Cslib.Logic.HasImp.imp
          (Cslib.Logic.HasDiamond.diamond ψ)
          (Cslib.Logic.HasBox.box (Cslib.Logic.HasDiamond.diamond ψ))) := by
      intro ψ V w
      have hInst := frameValid_iff.mp h (fun u _ => ⇓Modal[⟨F.toCslib (Fin 2), V⟩, u ⊨ ψ]) w
      change (∃ v, F.rel w v ∧ ⇓Modal[⟨F.toCslib (Fin 2), V⟩, v ⊨ ψ]) →
        ∀ v, F.rel w v → ∃ u, F.rel v u ∧ ⇓Modal[⟨F.toCslib (Fin 2), V⟩, u ⊨ ψ] at hInst
      rw [Cslib.Logic.Modal.Satisfies.imp_iff_imp, Cslib.Logic.Modal.Satisfies.diamond_iff_exists,
        Cslib.Logic.Modal.Satisfies.box_iff_forall]
      intro hDia v hv
      rw [Cslib.Logic.Modal.Satisfies.diamond_iff_exists]
      exact hInst hDia v hv
    exact Cslib.Logic.Modal.Satisfies.unimodal_five_rightEuclidean (F.toCslib (Fin 2)) hCslib
  · intro hEuc
    have : Relation.RightEuclidean (F.toCslib (Fin 2)).rel := hEuc
    rw [frameValid_iff_cslib_axiom]
    exact Cslib.Logic.Modal.Satisfies.unimodal_five (F.toCslib (Fin 2))
      (ModalFormula.atom 0).toCslib

/-- Axiom B (`p₀ → □◇p₀`) corresponds to symmetry (`Std.Symm`), reusing
`Cslib.Logic.Modal.Satisfies.unimodal_b` and `unimodal_b_symm`. -/
theorem correspondence_B :
    IsFrameCorrespondent.{u} namedAxiomB (fun F => LibraryCondition.symmetric.Holds F) := by
  rw [isFrameCorrespondent_iff]
  intro W F
  constructor
  · intro h
    have hCslib : ∀ ψ : Unimodal.Proposition (Fin 2),
        Axiom (F.toCslib (Fin 2))⇓(Cslib.Logic.HasImp.imp ψ
          (Cslib.Logic.HasBox.box (Cslib.Logic.HasDiamond.diamond ψ))) := by
      intro ψ V w
      have hInst := frameValid_iff.mp h (fun u _ => ⇓Modal[⟨F.toCslib (Fin 2), V⟩, u ⊨ ψ]) w
      change ⇓Modal[⟨F.toCslib (Fin 2), V⟩, w ⊨ ψ] →
        ∀ v, F.rel w v → ∃ u, F.rel v u ∧ ⇓Modal[⟨F.toCslib (Fin 2), V⟩, u ⊨ ψ] at hInst
      rw [Cslib.Logic.Modal.Satisfies.imp_iff_imp, Cslib.Logic.Modal.Satisfies.box_iff_forall]
      intro hw v hv
      rw [Cslib.Logic.Modal.Satisfies.diamond_iff_exists]
      exact hInst hw v hv
    exact Cslib.Logic.Modal.Satisfies.unimodal_b_symm (F.toCslib (Fin 2)) hCslib
  · intro hSymm
    have : Std.Symm (F.toCslib (Fin 2)).rel := hSymm
    rw [frameValid_iff_cslib_axiom]
    exact Cslib.Logic.Modal.Satisfies.unimodal_b (F.toCslib (Fin 2)) (ModalFormula.atom 0).toCslib

/-- Axiom CD (`◇p₀ → □p₀`) corresponds to partial functionality (`Relator.RightUnique`). -/
theorem correspondence_CD :
    IsFrameCorrespondent.{u} namedAxiomCD
      (fun F => LibraryCondition.partiallyFunctional.Holds F) := by
  rw [isFrameCorrespondent_iff]
  intro W F
  rw [frameValid_iff]
  constructor
  · intro h u v₁ v₂ hv₁ hv₂
    exact (h (fun x _ => x = v₁) u ⟨v₁, hv₁, rfl⟩ v₂ hv₂).symm
  · intro hPF V w ⟨v₁, hv₁, hSat⟩ v₂ hv₂
    have heq : v₁ = v₂ := hPF hv₁ hv₂
    exact heq ▸ hSat

/-- Axiom C4 (`□□p₀ → □p₀`) corresponds to density (`∀ u v, R u v → ∃ z, R u z ∧ R z v`). -/
theorem correspondence_C4 :
    IsFrameCorrespondent.{u} namedAxiomC4 (fun F => LibraryCondition.dense.Holds F) := by
  rw [isFrameCorrespondent_iff]
  intro W F
  rw [frameValid_iff]
  constructor
  · intro h u v huv
    by_contra hNo
    push Not at hNo
    have hBB : Satisfies ⟨F, fun x _ => x ≠ v⟩ u (.box (.box (.atom 0))) :=
      fun z huz y hzy hy => hNo z huz (hy ▸ hzy)
    exact h (fun x _ => x ≠ v) u hBB v huv rfl
  · intro hDense V w hBB v huv
    obtain ⟨z, huz, hzv⟩ := hDense w v huv
    exact hBB z huz v hzv

/-- Axiom G (`◇□p₀ → □◇p₀`) corresponds to directedness/confluence (`Relation.Diamond`), reusing
`Cslib.Logic.Modal.Satisfies.pointTwo` and `pointTwo_diamond`. -/
theorem correspondence_G :
    IsFrameCorrespondent.{u} namedAxiomG (fun F => LibraryCondition.directed.Holds F) := by
  rw [isFrameCorrespondent_iff]
  intro W F
  constructor
  · intro h
    have hCslib : ∀ ψ : Unimodal.Proposition (Fin 2),
        Axiom (F.toCslib (Fin 2))⇓(Cslib.Logic.HasImp.imp
          (Cslib.Logic.HasDiamond.diamond (Cslib.Logic.HasBox.box ψ))
          (Cslib.Logic.HasBox.box (Cslib.Logic.HasDiamond.diamond ψ))) := by
      intro ψ V w
      have hInst := frameValid_iff.mp h (fun u _ => ⇓Modal[⟨F.toCslib (Fin 2), V⟩, u ⊨ ψ]) w
      change (∃ v, F.rel w v ∧ ∀ z, F.rel v z → ⇓Modal[⟨F.toCslib (Fin 2), V⟩, z ⊨ ψ]) →
        ∀ u, F.rel w u → ∃ z, F.rel u z ∧ ⇓Modal[⟨F.toCslib (Fin 2), V⟩, z ⊨ ψ] at hInst
      rw [Cslib.Logic.Modal.Satisfies.imp_iff_imp, Cslib.Logic.Modal.Satisfies.diamond_iff_exists,
        Cslib.Logic.Modal.Satisfies.box_iff_forall]
      rintro ⟨v, hv, hBox⟩ u hu
      rw [Cslib.Logic.Modal.Satisfies.box_iff_forall] at hBox
      rw [Cslib.Logic.Modal.Satisfies.diamond_iff_exists]
      exact hInst ⟨v, hv, hBox⟩ u hu
    intro _ _ _ h1 h2
    exact Cslib.Logic.Modal.Satisfies.pointTwo_diamond (F.toCslib (Fin 2)) hCslib h1 h2
  · intro hDir
    rw [frameValid_iff_cslib_axiom]
    exact Cslib.Logic.Modal.Satisfies.pointTwo (F.toCslib (Fin 2)) hDir
      (ModalFormula.atom 0).toCslib

/-- **Table 6 (`tab:backproj`, `main.tex:1188-1209`), Sahlqvist recovery**:
Every Sahlqvist landmark (`T, D, 4, 5, B, CD, C4, G`) recovers its exact textbook first-order
frame condition over every universe size `N` (in particular `N = 4`). -/
theorem sahlqvist_library_recovered (N : ℕ) :
    IsRecovered N namedAxiomT (fun F => LibraryCondition.reflexive.Holds F) ∧
    IsRecovered N namedAxiomD (fun F => LibraryCondition.serial.Holds F) ∧
    IsRecovered N namedAxiom4 (fun F => LibraryCondition.transitive.Holds F) ∧
    IsRecovered N namedAxiom5 (fun F => LibraryCondition.euclidean.Holds F) ∧
    IsRecovered N namedAxiomB (fun F => LibraryCondition.symmetric.Holds F) ∧
    IsRecovered N namedAxiomCD (fun F => LibraryCondition.partiallyFunctional.Holds F) ∧
    IsRecovered N namedAxiomC4 (fun F => LibraryCondition.dense.Holds F) ∧
    IsRecovered N namedAxiomG (fun F => LibraryCondition.directed.Holds F) := by
  have hOfCorr : ∀ (φ : ModalFormula (Fin 2)) (c : LibraryCondition),
      IsFrameCorrespondent.{0} φ (fun F => c.Holds F) →
      IsRecovered N φ (fun F => c.Holds F) := by
    intro φ c hCorr
    rw [isRecovered_iff]
    ext ⟨n, F⟩
    exact (isFrameCorrespondent_iff.mp hCorr) (Fin n.val) F
  exact ⟨hOfCorr _ _ correspondence_T, hOfCorr _ _ correspondence_D,
    hOfCorr _ _ correspondence_4, hOfCorr _ _ correspondence_5,
    hOfCorr _ _ correspondence_B, hOfCorr _ _ correspondence_CD,
    hOfCorr _ _ correspondence_C4, hOfCorr _ _ correspondence_G⟩

/-- **Table 6 (`tab:backproj`, `main.tex:1202`), McKinsey control**:
The McKinsey axiom `M = □◇p₀ → ◇□p₀` is not recovered by *any* of the eight first-order
conditions in `LibraryCondition` over `N = 4` (in fact already separated on `≤ 2`-world frames). -/
theorem mckinsey_not_recovered_by_library :
    ∀ c : LibraryCondition, ¬IsRecovered 4 namedAxiomM (fun F => c.Holds F) := by
  intro c hRec
  have hAgree := (correspondence_recovery_sound 4 namedAxiomM (fun F => c.Holds F) hRec).1
  -- Frame 1: 1-world empty frame (`Fin 1`, `R = ∅`), where `M` fails (`□◇p` vacuous, `◇□p` false)
  let Fempty : FinFrame 1 := ⟨fun _ _ => False⟩
  have hNotM_empty : ¬FrameValid Fempty namedAxiomM := by
    rw [frameValid_iff]
    intro h
    obtain ⟨_, hrel, _⟩ := h (fun _ _ => False) 0 (fun _ hrel => hrel.elim)
    exact hrel
  -- Frame 2: 2-world total frame (`Fin 2`, `R = True`), where `M` fails (`0 ⊨ p, 1 ⊭ p`)
  let Ftotal : FinFrame 2 := ⟨fun _ _ => True⟩
  have hNotM_total : ¬FrameValid Ftotal namedAxiomM := by
    rw [frameValid_iff]
    intro h
    have hBD : Satisfies ⟨Ftotal, fun u _ => u = 0⟩ (0 : Fin 2) (.box (.dia (.atom 0))) :=
      fun _ _ => ⟨0, trivial, rfl⟩
    obtain ⟨_, _, hv⟩ := h (fun u _ => u = 0) 0 hBD
    exact Fin.zero_ne_one.symm (hv 1 trivial)
  cases c with
  | reflexive =>
    exact hNotM_total ((hAgree 2 (by decide) Ftotal).mpr ⟨fun _ => trivial⟩)
  | serial =>
    exact hNotM_total ((hAgree 2 (by decide) Ftotal).mpr ⟨fun _ => ⟨0, trivial⟩⟩)
  | transitive =>
    exact hNotM_empty ((hAgree 1 (by decide) Fempty).mpr ⟨fun _ _ _ h => h.elim⟩)
  | euclidean =>
    exact hNotM_empty ((hAgree 1 (by decide) Fempty).mpr ⟨fun h => h.elim⟩)
  | symmetric =>
    exact hNotM_empty ((hAgree 1 (by decide) Fempty).mpr ⟨fun _ _ h => h.elim⟩)
  | partiallyFunctional =>
    exact hNotM_empty ((hAgree 1 (by decide) Fempty).mpr (fun _ _ _ h => h.elim))
  | dense =>
    exact hNotM_empty ((hAgree 1 (by decide) Fempty).mpr (fun _ _ h => h.elim))
  | directed =>
    exact hNotM_empty ((hAgree 1 (by decide) Fempty).mpr (fun h => h.elim))

/-! ### Unconditional Non-Degenerate Joint Non-Vacuity Witnesses -/

private lemma scanLayer_congr_masks {n k : ℕ} {ms₁ ms₂ : List (Fin n → ℕ)}
    (h : ms₁ = ms₂) (φ : ModalFormula (Fin k)) :
    (scanLayer n k ms₁ φ).failCount = (scanLayer n k ms₂ φ).failCount ∧
    (scanLayer n k ms₁ φ).firstFail.map Fin.val =
      (scanLayer n k ms₂ φ).firstFail.map Fin.val := by
  subst h; exact ⟨rfl, rfl⟩

/-- Unconditional non-degenerate joint non-vacuity witnesses confirming that the paper's main
predicates and structures (`Certificate.IsValid`, `checkCertificate`, `IsKIndistinguishable`,
`IsMinCountermodelSize`, `IsRecovered`, and `scanLayer`) are jointly inhabited on concrete
intended-domain modal formulas and multi-world Kripke frames. -/
theorem nonvacuity_main_witnesses :
    -- 1. Non-degenerate 6-world valid certificate for `(α_2 ↔ α_3)`
    ((sixWorldPathCert (Atom := Fin 2)).IsValid ∧
      checkCertificate (sixWorldPathCert (Atom := Fin 2)) = true ∧
      IsKIndistinguishable 5 (alpha (Atom := Fin 2) 2) (alpha (Atom := Fin 2) 3)) ∧
    -- 2. Non-degenerate 2-world minimal countermodel for Axiom 4 (`□p₀ → □□p₀`)
    IsMinCountermodelSize .K 2 namedAxiom4 ∧
    -- 3. Non-degenerate correspondence recovery over `N = 4`
    IsRecovered 4 namedAxiom4 (fun F => LibraryCondition.transitive.Holds F) ∧
    -- 4. Non-degenerate `scanLayer` run on two 2-world frames detecting failure of Axiom 4
    let fTrans : FinFrame 2 := ⟨fun u v => u.val ≤ v.val⟩
    let fCycle : FinFrame 2 := ⟨fun u v => u ≠ v⟩
    let res := scanLayer 2 2 [succMask fTrans, succMask fCycle] namedAxiom4
    res.failCount > 0 ∧ res.firstFail = some ⟨1, by decide⟩ := by
  refine ⟨⟨sixWorldPathCert_valid.1, sixWorldPathCert_valid.2,
    synthesized_late_separation.2.2.1⟩,
    namedAxiom4_min_countermodel_two.2.2,
    (sahlqvist_library_recovered 4).2.2.1, ?_⟩
  dsimp only
  let fTrans : FinFrame 2 := ⟨fun u v => u.val ≤ v.val⟩
  let fCycle : FinFrame 2 := ⟨fun u v => u ≠ v⟩
  let dTrans : DecidableRel fTrans.rel := inferInstance
  let dCycle : DecidableRel fCycle.rel := inferInstance
  let frames : List (FinFrame 2) := [fTrans, fCycle]
  have hTransVal : FrameValid fTrans namedAxiom4 :=
    (isFrameCorrespondent_iff.mp correspondence_4 (Fin 2) fTrans).mpr
      ⟨fun _ _ _ => le_trans⟩
  have hCycleFail : ¬FrameValid fCycle namedAxiom4 := by
    rw [isFrameCorrespondent_iff.mp correspondence_4 (Fin 2) fCycle]
    intro hTr
    exact hTr.trans 0 1 0 Fin.zero_ne_one Fin.zero_ne_one.symm rfl
  let decAll : ∀ F : FinFrame 2, DecidableRel F.rel := fun F => Classical.decRel F.rel
  have hMap : frames.map (fun F => @succMask 2 F (decAll F)) =
      [@succMask 2 fTrans dTrans, @succMask 2 fCycle dCycle] := by
    simp only [frames, List.map_cons, List.map_nil]
    refine congrArg₂ List.cons (funext fun w => ?_) (congrArg₂ List.cons (funext fun w => ?_) rfl)
    · apply Nat.eq_of_testBit_eq; intro i
      rw [testBit_succMask, testBit_succMask]
      split_ifs <;> simp
    · apply Nat.eq_of_testBit_eq; intro i
      rw [testBit_succMask, testBit_succMask]
      split_ifs <;> simp
  have hCongr := scanLayer_congr_masks hMap namedAxiom4
  have hScan := @scanLayer_correct_and_complexity 2 2 frames decAll namedAxiom4
  have hPos : (scanLayer 2 2 (frames.map (fun F => @succMask 2 F (decAll F)))
      namedAxiom4).failCount > 0 := by
    by_contra hLe
    have hZ : (scanLayer 2 2 (frames.map (fun F => @succMask 2 F (decAll F)))
        namedAxiom4).failCount = 0 := by
      omega
    exact hCycleFail (hScan.1.mp hZ fCycle (by simp [frames]))
  have hFirst : (scanLayer 2 2 (frames.map (fun F => @succMask 2 F (decAll F)))
      namedAxiom4).firstFail = some ⟨1, by decide⟩ := by
    cases hOpt : (scanLayer 2 2 (frames.map (fun F => @succMask 2 F (decAll F)))
        namedAxiom4).firstFail with
    | none =>
      exact absurd (hScan.2.1.mp hOpt fCycle (by simp [frames])) hCycleFail
    | some idx =>
      have hFailIdx := (hScan.2.2.1 idx hOpt).1
      fin_cases idx
      · exact absurd hTransVal hFailIdx
      · rfl
  refine ⟨hCongr.1 ▸ hPos, ?_⟩
  have hVal := hCongr.2
  rw [hFirst] at hVal
  cases hOut : (scanLayer 2 2 [@succMask 2 fTrans dTrans, @succMask 2 fCycle dCycle]
      namedAxiom4).firstFail with
  | none => simp [hOut] at hVal
  | some j =>
    simp only [hOut, Option.map_some, Option.some.injEq] at hVal
    congr 1
    exact Fin.ext hVal.symm

end Papers.arxiv_2606_15437
