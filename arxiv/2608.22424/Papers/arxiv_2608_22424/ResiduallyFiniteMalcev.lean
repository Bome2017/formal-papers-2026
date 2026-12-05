module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Patrick Cégielski and Irène Guessarian,
"Preorder Preservation versus Congruence Preservation", arXiv:2608.22424 (v1),
https://arxiv.org/abs/2608.22424. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.ModelTheory.UniversalAlgebra.Product
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2608_22424.FryingPan
public import Papers.arxiv_2608_22424.GeneralLattices

import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strong Residual Finiteness and Malcev Terms

Sections 3.4–3.5 (`FuturTCSrevArxiv.tex`, lines 1218–1478) of Patrick Cégielski and Irène
Guessarian, *Preorder Preservation versus Congruence Preservation*, `arXiv:2608.22424v1`, under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `\label{def:residually finite c sp}`, Remark 3.8, lines 1241–1243: `IsCResiduallyFiniteCong`,
  `IsSPResiduallyFinitePreorder`, `IsCResiduallyFinite`, `IsSPResiduallyFinite`,
  `IsUsuallyResiduallyFinite`, `isUsuallyResiduallyFinite_iff_isCResiduallyFiniteCong_bot`,
  `isCResiduallyFiniteCong_of_isSPResiduallyFinitePreorder`.
- `\label{ex:PrimeSupport}` (2, 3, 3', 4),
  `\label{th:RecLatGeneralResiduallyFinite}`: `isCResiduallyFinite_addLanguage_nat`,
  `firstCoordEqCong`, `primeDivisorCong`, `samePrimeDivisorsCong`,
  `eq_top_of_hasFiniteIndex_addLanguage_rat`, `ratDiffIntCong`,
  `IsSPResiduallyFinite.isUnaryStablePreorderPreserving_iff`,
  `IsCResiduallyFinite.isUnaryCongPreserving_iff`, recognizable-hull theorems.
- `\label{def Malcev}`–`\label{th:RecLatGeneralGroup}`: `IsMalcevTerm`, `HasMalcevTerm`,
  `isMalcevTerm_pi`, `isMalcevTerm_prod`, `IsAlgStable.equivalence_of_hasMalcevTerm`,
  `hasMalcevTerm_addGroupLanguage`, `tfae_nonFiniteIndex_of_hasMalcevTerm`,
  `tfae_finiteIndex_of_hasMalcevTerm`, `tfae_of_isCResiduallyFinite_hasMalcevTerm`.

## Formalization Notes

- `\label{l Malcev}` (1391–1393): uniform Malcev terms pass to products (`isMalcevTerm_pi`), while
  `twoTernaryLanguage` fails on `ℤ × Bool` (`not_hasMalcevTerm_twoTernaryLanguage_prod`).
- `\label{ex Malcev}` item 2 (1414): `ℤ` has `x - y + z` in `addGroupLanguage`, but no Malcev
  term in `addLanguage` (`not_hasMalcevTerm_addLanguage_int`).
-/

public section

universe u v w

namespace Papers.arxiv_2608_22424

open FirstOrder FirstOrder.Language

/-! ### Section 3.4: Strong residual finiteness -/

section ResidualFiniteness

/-- A congruence `c` is c-residually finite if it is an infimum of finite-index congruences. -/
def IsCResiduallyFiniteCong (L : Language.{u, v}) {A : Type w} [L.Structure A]
    (c : L.Congruence A) : Prop :=
  ∃ I : Set (L.Congruence A), (∀ d ∈ I, HasFiniteIndex L d) ∧ c = sInf I
theorem isCResiduallyFiniteCong_def (L : Language.{u, v}) {A : Type w} [L.Structure A]
    (c : L.Congruence A) : IsCResiduallyFiniteCong L c =
      ∃ I : Set (L.Congruence A), (∀ d ∈ I, HasFiniteIndex L d) ∧ c = sInf I := by rfl
@[simp, grind =] theorem isCResiduallyFiniteCong_iff (L : Language.{u, v}) {A : Type w}
    [L.Structure A] {c : L.Congruence A} : IsCResiduallyFiniteCong L c ↔
      ∃ I : Set (L.Congruence A), (∀ d ∈ I, HasFiniteIndex L d) ∧ c = sInf I := by rfl

/-- `c` is c-residually finite iff it equals the `sInf` of finite-index congruences `≥ c`. -/
theorem isCResiduallyFiniteCong_iff_sInf (L : Language.{u, v}) {A : Type w} [L.Structure A]
    {c : L.Congruence A} : IsCResiduallyFiniteCong L c ↔
      c = sInf { d : L.Congruence A | c ≤ d ∧ HasFiniteIndex L d } := by
  refine ⟨?_, fun hc ↦ ⟨{ d : L.Congruence A | c ≤ d ∧ HasFiniteIndex L d }, fun _ h ↦ h.2, hc⟩⟩
  rintro ⟨I, hIfin, rfl⟩
  exact le_antisymm (le_sInf fun _ hd ↦ hd.1) (sInf_le_sInf fun d hd ↦ ⟨sInf_le hd, hIfin d hd⟩)

/-- Pointwise separation characterization of `IsCResiduallyFiniteCong L c`. -/
theorem isCResiduallyFiniteCong_iff_forall_not_rel (L : Language.{u, v}) {A : Type w}
    [L.Structure A] {c : L.Congruence A} : IsCResiduallyFiniteCong L c ↔
      ∀ x y : A, ¬ c x y → ∃ d : L.Congruence A, c ≤ d ∧ HasFiniteIndex L d ∧ ¬ d x y := by
  rw [isCResiduallyFiniteCong_iff_sInf]; constructor
  · intro hc x y hxy; have hs := hc ▸ hxy; rw [Congruence.sInf_rel] at hs; push Not at hs
    rcases hs with ⟨d, hd, hdxy⟩; exact ⟨d, hd.1, hd.2, hdxy⟩
  · intro hsep; refine le_antisymm (le_sInf fun _ hd ↦ hd.1) fun x y hxy ↦ ?_
    by_contra hnot; rcases hsep x y hnot with ⟨d, hcd, hfin, hdxy⟩
    exact hdxy (Congruence.sInf_rel.mp hxy d ⟨hcd, hfin⟩)

/-- A relation `r` is sp-residually finite if it is an intersection of finite-index `L`-stable
preorders. -/
def IsSPResiduallyFinitePreorder (L : Language.{u, v}) {A : Type w} [L.Structure A]
    (r : A → A → Prop) : Prop :=
  ∃ I : Set (A → A → Prop),
    (∀ q ∈ I, ∃ hq : IsStablePreorder L q, HasFiniteIndexPreorder L hq) ∧
      ∀ x y : A, r x y ↔ ∀ q ∈ I, q x y
theorem isSPResiduallyFinitePreorder_def (L : Language.{u, v}) {A : Type w} [L.Structure A]
    (r : A → A → Prop) : IsSPResiduallyFinitePreorder L r =
      ∃ I : Set (A → A → Prop), (∀ q ∈ I, ∃ hq : IsStablePreorder L q,
        HasFiniteIndexPreorder L hq) ∧ ∀ x y : A, r x y ↔ ∀ q ∈ I, q x y := by rfl
@[simp, grind =] theorem isSPResiduallyFinitePreorder_iff (L : Language.{u, v}) {A : Type w}
    [L.Structure A] {r : A → A → Prop} :
    IsSPResiduallyFinitePreorder L r ↔ ∃ I : Set (A → A → Prop), (∀ q ∈ I,
      ∃ hq : IsStablePreorder L q, HasFiniteIndexPreorder L hq) ∧
        ∀ x y : A, r x y ↔ ∀ q ∈ I, q x y := by rfl

/-- `A` is c-residually finite if every congruence on `A` is c-residually finite. -/
def IsCResiduallyFinite (L : Language.{u, v}) (A : Type w) [L.Structure A] : Prop :=
  ∀ c : L.Congruence A, IsCResiduallyFiniteCong L c
theorem isCResiduallyFinite_def (L : Language.{u, v}) (A : Type w) [L.Structure A] :
    IsCResiduallyFinite L A = ∀ c : L.Congruence A, IsCResiduallyFiniteCong L c := by rfl
@[simp, grind =] theorem isCResiduallyFinite_iff (L : Language.{u, v}) (A : Type w)
    [L.Structure A] : IsCResiduallyFinite L A ↔
      ∀ c : L.Congruence A, IsCResiduallyFiniteCong L c := by rfl

/-- `A` is sp-residually finite if every `L`-stable preorder on `A` is sp-residually finite. -/
def IsSPResiduallyFinite (L : Language.{u, v}) (A : Type w) [L.Structure A] : Prop :=
  ∀ (r : A → A → Prop), IsStablePreorder L r → IsSPResiduallyFinitePreorder L r
theorem isSPResiduallyFinite_def (L : Language.{u, v}) (A : Type w) [L.Structure A] :
    IsSPResiduallyFinite L A = ∀ (r : A → A → Prop), IsStablePreorder L r →
      IsSPResiduallyFinitePreorder L r := by rfl
@[simp, grind =] theorem isSPResiduallyFinite_iff (L : Language.{u, v}) (A : Type w)
    [L.Structure A] : IsSPResiduallyFinite L A ↔ ∀ (r : A → A → Prop),
      IsStablePreorder L r → IsSPResiduallyFinitePreorder L r := by rfl

/-- `A` is residually finite in the usual sense if morphisms into finite structures separate
points. -/
def IsUsuallyResiduallyFinite (L : Language.{u, v}) (A : Type w) [L.Structure A] : Prop :=
  ∀ x y : A, x ≠ y →
    ∃ (M : Type w) (_ : L.Structure M) (_ : Finite M) (φ : A →[L] M), φ x ≠ φ y
theorem isUsuallyResiduallyFinite_def (L : Language.{u, v}) (A : Type w) [L.Structure A] :
    IsUsuallyResiduallyFinite L A = ∀ x y : A, x ≠ y →
      ∃ (M : Type w) (_ : L.Structure M) (_ : Finite M) (φ : A →[L] M), φ x ≠ φ y := by rfl
@[simp, grind =] theorem isUsuallyResiduallyFinite_iff (L : Language.{u, v}) (A : Type w)
    [L.Structure A] : IsUsuallyResiduallyFinite L A ↔ ∀ x y : A, x ≠ y →
      ∃ (M : Type w) (_ : L.Structure M) (_ : Finite M) (φ : A →[L] M), φ x ≠ φ y := by rfl

/-- Usual residual finiteness is equivalent to c-residual finiteness of `⊥`. -/
theorem isUsuallyResiduallyFinite_iff_isCResiduallyFiniteCong_bot (L : Language.{u, v})
    (A : Type w) [L.Structure A] :
    IsUsuallyResiduallyFinite L A ↔ IsCResiduallyFiniteCong L (⊥ : L.Congruence A) := by
  rw [isUsuallyResiduallyFinite_iff, isCResiduallyFiniteCong_iff_forall_not_rel]; constructor
  · intro h x y hne; rcases h x y (Congruence.bot_rel.not.mp hne) with ⟨M, _, _, φ, hφ⟩
    exact ⟨Congruence.ker φ, bot_le, hasFiniteIndex_iff.mpr (Finite.of_injective
      (Congruence.kerLift φ) (Congruence.kerLift_injective φ)),
      fun hk ↦ hφ ((Congruence.ker_rel φ).mp hk)⟩
  · intro h x y hne; rcases h x y (Congruence.bot_rel.not.mpr hne) with ⟨d, _, hfin, hd⟩
    exact ⟨d.Quotient, inferInstance, hasFiniteIndex_iff.mp hfin, d.quotMk,
      fun heq ↦ hd (Congruence.quotMk_eq_iff.mp heq)⟩

/-- Every c-residually finite algebra is residually finite in the usual sense. -/
theorem IsCResiduallyFinite.isUsuallyResiduallyFinite {L : Language.{u, v}} {A : Type w}
    [L.Structure A] (h : IsCResiduallyFinite L A) : IsUsuallyResiduallyFinite L A :=
  (isUsuallyResiduallyFinite_iff_isCResiduallyFiniteCong_bot L A).mpr (h ⊥)

/-- If a stable preorder `r` is sp-residually finite, `assocCong L hr` is c-residually finite. -/
theorem isCResiduallyFiniteCong_of_isSPResiduallyFinitePreorder {L : Language.{u, v}} {A : Type w}
    [L.Structure A] {r : A → A → Prop} {hr : IsStablePreorder L r}
    (hsp : IsSPResiduallyFinitePreorder L r) : IsCResiduallyFiniteCong L (assocCong L hr) := by
  classical
  rcases hsp with ⟨I, hIfin, hr_iff⟩
  refine ⟨{ d | ∃ (q : A → A → Prop) (hq : IsStablePreorder L q),
    q ∈ I ∧ HasFiniteIndexPreorder L hq ∧ d = assocCong L hq }, ?_, ?_⟩
  · rintro d ⟨_, _, _, hfin, rfl⟩
    exact hasFiniteIndex_iff.mpr (hasFiniteIndexPreorder_iff.mp hfin)
  · ext x y; rw [Congruence.sInf_rel, assocCong_rel, hr_iff x y, hr_iff y x]; constructor
    · rintro ⟨hxy, hyx⟩ _ ⟨q, hq, hqI, _, rfl⟩
      exact (assocCong_rel hq).mpr ⟨hxy q hqI, hyx q hqI⟩
    · intro hJ; refine ⟨fun q hqI ↦ ?_, fun q hqI ↦ ?_⟩ <;>
        · rcases hIfin q hqI with ⟨hq, hfin⟩
          have hm := (assocCong_rel hq).mp (hJ (assocCong L hq) ⟨q, hq, hqI, hfin, rfl⟩)
          first | exact hm.1 | exact hm.2

/-- A congruence is c-residually finite iff, as a preorder, it is sp-residually finite. -/
theorem isCResiduallyFiniteCong_iff_isSPResiduallyFinitePreorder {L : Language.{u, v}}
    {A : Type w} [L.Structure A] (c : L.Congruence A) : IsCResiduallyFiniteCong L c ↔
      IsSPResiduallyFinitePreorder L (fun x y ↦ c x y) := by
  have hassoc : ∀ d : L.Congruence A, assocCong L (isStablePreorder_congruence d) = d :=
    fun d ↦ by ext x y; rw [assocCong_rel]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, d.symm h⟩⟩
  constructor
  · rintro ⟨I, hIfin, rfl⟩
    refine ⟨{ q : A → A → Prop | ∃ d ∈ I, q = fun x y ↦ d x y }, ?_, fun x y ↦ ?_⟩
    · rintro q ⟨d, hdI, rfl⟩; refine ⟨isStablePreorder_congruence d, ?_⟩
      rw [hasFiniteIndexPreorder_iff, hassoc d, ← hasFiniteIndex_iff]; exact hIfin d hdI
    · dsimp only; rw [Congruence.sInf_rel]
      exact ⟨fun h q ⟨d, hdI, hq⟩ ↦ hq ▸ h d hdI, fun h d hdI ↦ h (fun u v ↦ d u v) ⟨d, hdI, rfl⟩⟩
  · intro hsp
    simpa only [hassoc c] using isCResiduallyFiniteCong_of_isSPResiduallyFinitePreorder
      (hr := isStablePreorder_congruence c) hsp

/-- Every sp-residually finite algebra is c-residually finite. -/
theorem IsSPResiduallyFinite.isCResiduallyFinite {L : Language.{u, v}} {A : Type w}
    [L.Structure A] (h : IsSPResiduallyFinite L A) : IsCResiduallyFinite L A :=
  fun c ↦ (isCResiduallyFiniteCong_iff_isSPResiduallyFinitePreorder c).mpr
    (h (fun x y ↦ c x y) (isStablePreorder_congruence c))

/-- On sp-RF and c-RF algebras, preservation reduces to finite-index preorders/congruences. -/
theorem IsSPResiduallyFinite.isUnaryStablePreorderPreserving_iff {L : Language.{u, v}}
    {A : Type w} [L.Structure A] (hsp : IsSPResiduallyFinite L A) (f : A → A) :
    IsUnaryStablePreorderPreserving L f ↔ ∀ ⦃r : A → A → Prop⦄ (hr : IsStablePreorder L r),
      HasFiniteIndexPreorder L hr → ∀ ⦃x y : A⦄, r x y → r (f x) (f y) := by
  refine ⟨fun hf ↦ hf.preserves_finiteIndex_stablePreorder, fun hf ↦
    Papers.arxiv_2608_22424.isUnaryStablePreorderPreserving_iff.mpr fun r hr x y hxy ↦ ?_⟩
  rcases hsp r hr with ⟨I, hIfin, hr_iff⟩; rw [hr_iff] at hxy ⊢
  intro q hqI; rcases hIfin q hqI with ⟨hq, hfin⟩; exact hf hq hfin (hxy q hqI)
theorem IsCResiduallyFinite.isUnaryCongPreserving_iff {L : Language.{u, v}} {A : Type w}
    [L.Structure A] (hc : IsCResiduallyFinite L A) (f : A → A) : IsUnaryCongPreserving L f ↔
      ∀ (c : L.Congruence A), HasFiniteIndex L c → ∀ ⦃x y : A⦄, c x y → c (f x) (f y) := by
  refine ⟨fun hf ↦ hf.preserves_finiteIndex_congruence, fun hf ↦
    Papers.arxiv_2608_22424.isUnaryCongPreserving_iff.mpr fun c x y hxy ↦ ?_⟩
  rcases hc c with ⟨I, hIfin, rfl⟩; rw [Congruence.sInf_rel] at hxy ⊢
  exact fun d hdI ↦ hf d (hIfin d hdI) (hxy d hdI)

/-- Recognizable-lattice and Boolean-algebra characterizations on sp-RF and c-RF algebras. -/
theorem IsSPResiduallyFinite.isUnaryStablePreorderPreserving_iff_forall_preimageLattice
    {L : Language.{u, v}} {A : Type w} [L.Structure A] (hsp : IsSPResiduallyFinite L A)
    (f : A → A) : IsUnaryStablePreorderPreserving L f ↔
      ∀ S : Set A, IsRecognizable L S → f ⁻¹' S ∈ preimageLattice L S :=
  (hsp.isUnaryStablePreorderPreserving_iff f).trans
    (preserves_finiteIndex_stablePreorder_iff_forall_preimageLattice L f)
theorem IsSPResiduallyFinite.isUnaryStablePreorderPreserving_iff_isClosedPreimage_preimageLattice
    {L : Language.{u, v}} {A : Type w} [L.Structure A] (hsp : IsSPResiduallyFinite L A)
    (f : A → A) : IsUnaryStablePreorderPreserving L f ↔ ∀ S : Set A, IsRecognizable L S →
      IsClosedPreimage f (preimageLattice L S : Set (Set A)) :=
  (hsp.isUnaryStablePreorderPreserving_iff f).trans
    (preserves_finiteIndex_stablePreorder_iff_forall_preimageLattice_isClosedPreimage L f)
theorem IsCResiduallyFinite.isUnaryCongPreserving_iff_forall_preimageBoolAlg
    {L : Language.{u, v}} {A : Type w} [L.Structure A] (hc : IsCResiduallyFinite L A)
    (f : A → A) : IsUnaryCongPreserving L f ↔
      ∀ S : Set A, IsRecognizable L S → f ⁻¹' S ∈ preimageBoolAlg L S :=
  (hc.isUnaryCongPreserving_iff f).trans
    (preserves_finiteIndex_congruence_iff_forall_preimageBoolAlg L f)
theorem IsCResiduallyFinite.isUnaryCongPreserving_iff_isClosedPreimage_preimageBoolAlg
    {L : Language.{u, v}} {A : Type w} [L.Structure A] (hc : IsCResiduallyFinite L A)
    (f : A → A) : IsUnaryCongPreserving L f ↔ ∀ S : Set A, IsRecognizable L S →
      IsClosedPreimage f (preimageBoolAlg L S : Set (Set A)) :=
  (hc.isUnaryCongPreserving_iff f).trans
    (preserves_finiteIndex_congruence_iff_forall_preimageBoolAlg_isClosedPreimage L f)

end ResidualFiniteness

/-! ### Examples of c-residually finite and non-c-residually finite algebras -/

section ResidualFinitenessExamples

private theorem hasFiniteIndex_comap {L : Language.{u, v}} {A B : Type*} [L.Structure A]
    [L.Structure B] (φ : A →[L] B) {d : L.Congruence B} (hd : HasFiniteIndex L d) :
    HasFiniteIndex L (Congruence.comap φ d) := by
  rw [hasFiniteIndex_iff] at hd ⊢; let ψ : A →[L] d.Quotient := d.quotMk.comp φ
  have hker : Congruence.ker ψ = Congruence.comap φ d := by ext x y; simp [ψ]
  rw [← hker]; exact Finite.of_injective (Congruence.kerLift ψ) (Congruence.kerLift_injective ψ)

private theorem isCResiduallyFinite_nat_aux {L : Language.{0, 0}} [L.Structure ℕ]
    (fc : ℕ → ℕ+ → L.Congruence ℕ) (hfc : ∀ a k x y, fc a k x y ↔ fryingPanRel a k x y)
    (hclass : ∀ c : L.Congruence ℕ, c = ⊥ ∨ ∃ a k, c = fc a k) : IsCResiduallyFinite L ℕ := by
  have hfin : ∀ a k, HasFiniteIndex L (fc a k) := fun a k ↦ by
    have _ := hasFiniteIndex_iff.mp (hasFiniteIndex_fryingPanCongAdd a k)
    exact hasFiniteIndex_iff.mpr <| Finite.of_equiv (fryingPanCongAdd a k).Quotient
      (Quotient.congr (Equiv.refl ℕ) fun x y ↦ by simp [hfc, fryingPanCongAdd_rel]).symm
  intro c; rcases hclass c with rfl | ⟨a, k, rfl⟩
  · refine ⟨Set.range (fc · 1), by rintro _ ⟨n, rfl⟩; exact hfin n 1, ?_⟩
    ext x y; rw [Congruence.bot_rel, Congruence.sInf_rel]
    refine ⟨fun h _ ⟨n, hn⟩ ↦ hn ▸ h ▸ (fc n 1).refl x, fun h ↦ ?_⟩
    have hx := h (fc (x + 1) 1) ⟨x + 1, rfl⟩
    rw [hfc, fryingPanRel_iff] at hx; rcases hx with rfl | ⟨_, _, _⟩ <;> [rfl; omega]
  · exact ⟨{fc a k}, fun _ hd ↦ (Set.mem_singleton_iff.mp hd) ▸ hfin a k, sInf_singleton.symm⟩

/-- `⟨ℕ; +⟩`, `⟨ℕ; Suc⟩`, and `⟨ℕ; +, ×⟩` are c-residually finite. -/
theorem isCResiduallyFinite_addLanguage_nat : IsCResiduallyFinite addLanguage ℕ :=
  isCResiduallyFinite_nat_aux fryingPanCongAdd (fun _ _ _ _ ↦ fryingPanCongAdd_rel)
    addLanguage_congruence_eq_bot_or_fryingPan
theorem isCResiduallyFinite_succLanguage_nat : IsCResiduallyFinite succLanguage ℕ :=
  isCResiduallyFinite_nat_aux fryingPanCongSucc (fun _ _ _ _ ↦ fryingPanCongSucc_rel)
    succLanguage_congruence_eq_bot_or_fryingPan
theorem isCResiduallyFinite_addMulLanguage_nat : IsCResiduallyFinite addMulLanguage ℕ :=
  isCResiduallyFinite_nat_aux fryingPanCongAddMul (fun _ _ _ _ ↦ fryingPanCongAddMul_rel)
    addMulLanguage_congruence_eq_bot_or_fryingPan

/-- Congruence on `Fin k → ℕ` equating the first coordinate `x 0 = y 0`. -/
def firstCoordEqCong (k : ℕ) : addLanguage.Congruence (Fin k → ℕ) :=
  congruenceOfEquivStable (r := fun x y : Fin k → ℕ ↦ ∀ h : 0 < k, x ⟨0, h⟩ = y ⟨0, h⟩)
    ⟨fun _ _ ↦ rfl, fun h hk ↦ (h hk).symm, fun h₁ h₂ hk ↦ (h₁ hk).trans (h₂ hk)⟩
    (isAlgStable_iff.mpr fun f x y h hk ↦ by
      cases f; simp only [addLanguage_funMap_add, Pi.add_apply]; rw [h 0 hk, h 1 hk])
theorem firstCoordEqCong_rel' {k : ℕ} {x y : Fin k → ℕ} :
    firstCoordEqCong k x y ↔ ∀ h : 0 < k, x ⟨0, h⟩ = y ⟨0, h⟩ := by
  rw [firstCoordEqCong, congruenceOfEquivStable_rel]
@[simp, grind =] theorem firstCoordEqCong_rel {k : ℕ} [NeZero k] {x y : Fin k → ℕ} :
    firstCoordEqCong k x y ↔ x 0 = y 0 := by
  rw [firstCoordEqCong_rel']; exact ⟨fun h ↦ h (NeZero.pos k), fun h _ ↦ h⟩

/-- For `2 ≤ k`, `firstCoordEqCong k` is nontrivial (`≠ ⊥`), infinite-index, and c-RF. -/
theorem firstCoordEqCong_ne_bot {k : ℕ} (hk : 2 ≤ k) : firstCoordEqCong k ≠ ⊥ := fun hbot ↦ by
  have hrel : firstCoordEqCong k (fun _ ↦ 0) (fun i ↦ if i.1 = 0 then 0 else 1) :=
    firstCoordEqCong_rel'.mpr fun _ ↦ rfl
  rw [hbot, Congruence.bot_rel] at hrel; have h1 := congrFun hrel ⟨1, by omega⟩; simp at h1
theorem not_hasFiniteIndex_firstCoordEqCong {k : ℕ} (hk : 2 ≤ k) :
    ¬ HasFiniteIndex addLanguage (firstCoordEqCong k) := by
  rw [hasFiniteIndex_iff]; intro hfin
  let emb : ℕ → (firstCoordEqCong k).Quotient := fun n ↦ (firstCoordEqCong k).toQuotient fun _ ↦ n
  have : Finite ℕ := Finite.of_injective emb fun _ _ hmn ↦
    firstCoordEqCong_rel'.mp (Congruence.toQuotient_eq_iff.mp hmn) (by omega)
  exact not_finite ℕ
theorem isCResiduallyFiniteCong_firstCoordEqCong {k : ℕ} (hk : 2 ≤ k) :
    IsCResiduallyFiniteCong addLanguage (firstCoordEqCong k) := by
  let π : (Fin k → ℕ) →[addLanguage] ℕ :=
    ⟨fun x ↦ x ⟨0, by omega⟩, fun f _ ↦ by cases f; rfl, fun r ↦ r.elim⟩
  refine ⟨Set.range (fun n : ℕ ↦ Congruence.comap π (fryingPanCongAdd n 1)),
    by rintro _ ⟨n, rfl⟩; exact hasFiniteIndex_comap π (hasFiniteIndex_fryingPanCongAdd n 1), ?_⟩
  ext x y; rw [Congruence.sInf_rel, firstCoordEqCong_rel']; constructor
  · rintro h _ ⟨n, rfl⟩; rw [Congruence.comap_rel]
    rw [show π x = π y from h (by omega)]; exact (fryingPanCongAdd n 1).refl (π y)
  · intro h _; have hx1 := h _ ⟨x ⟨0, by omega⟩ + 1, rfl⟩
    have hpx : π x = x ⟨0, by omega⟩ := rfl; have hpy : π y = y ⟨0, by omega⟩ := rfl
    rw [Congruence.comap_rel, hpx, hpy, fryingPanCongAdd_rel, fryingPanRel_iff] at hx1
    rcases hx1 with heq | ⟨_, _, _⟩ <;> [exact heq; omega]

/-- Congruence `x ~_p y` on `⟨ℕ; ×⟩` (`p` prime) holding iff `p ∣ x ↔ p ∣ y`. -/
def primeDivisorCong (p : ℕ) (hp : p.Prime) : mulLanguage.Congruence ℕ :=
  congruenceOfEquivStable (r := fun x y : ℕ ↦ (p ∣ x ↔ p ∣ y))
    ⟨fun _ ↦ Iff.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
    (isAlgStable_iff.mpr fun f x y h ↦ by
      cases f; simp only [mulLanguage_funMap_mul]
      exact (hp.dvd_mul.trans ((h 0).or (h 1))).trans hp.dvd_mul.symm)
@[simp, grind =] theorem primeDivisorCong_rel {p : ℕ} (hp : p.Prime) {x y : ℕ} :
    primeDivisorCong p hp x y ↔ (p ∣ x ↔ p ∣ y) := by
  rw [primeDivisorCong, congruenceOfEquivStable_rel]

private noncomputable def primeDivisorCongEquivBool (p : ℕ) (hp : p.Prime) :
    (primeDivisorCong p hp).Quotient ≃ Bool :=
  let _ : mulLanguage.Structure Bool :=
    { funMap := fun | .mul, x => x 0 || x 1, RelMap := fun r ↦ r.elim }
  let φ : ℕ →[mulLanguage] Bool :=
    { toFun := fun x ↦ decide (p ∣ x)
      map_fun' := fun f x ↦ by
        cases f; change decide (p ∣ x 0 * x 1) = (decide (p ∣ x 0) || decide (p ∣ x 1))
        by_cases h0 : p ∣ x 0 <;> by_cases h1 : p ∣ x 1 <;> simp [hp.dvd_mul, h0, h1]
      map_rel' := fun r ↦ r.elim }
  have hker : primeDivisorCong p hp = Congruence.ker φ := by
    ext x y; rw [primeDivisorCong_rel, Congruence.ker_rel]
    change (p ∣ x ↔ p ∣ y) ↔ decide (p ∣ x) = decide (p ∣ y); simp [decide_eq_decide]
  Equiv.ofBijective ((primeDivisorCong p hp).lift φ hker.le)
    ⟨(Congruence.injective_lift_iff hker.le).mpr hker,
      (Congruence.surjective_lift_iff hker.le).mpr fun
        | false => ⟨1, by change decide (p ∣ 1) = false; exact decide_eq_false hp.not_dvd_one⟩
        | true => ⟨p, by change decide (p ∣ p) = true; exact decide_eq_true dvd_rfl⟩⟩

/-- For every prime `p`, `primeDivisorCong p hp` has index `2` and finite index. -/
theorem nat_card_primeDivisorCong_quotient (p : ℕ) (hp : p.Prime) :
    Nat.card (primeDivisorCong p hp).Quotient = 2 := by
  rw [Nat.card_congr (primeDivisorCongEquivBool p hp), Nat.card_eq_fintype_card,
    Fintype.card_bool]
theorem hasFiniteIndex_primeDivisorCong (p : ℕ) (hp : p.Prime) :
    HasFiniteIndex mulLanguage (primeDivisorCong p hp) :=
  hasFiniteIndex_iff.mpr (Finite.of_equiv Bool (primeDivisorCongEquivBool p hp).symm)

/-- Congruence on `⟨ℕ; ×⟩` equating numbers with the same set of prime divisors. -/
def samePrimeDivisorsCong : mulLanguage.Congruence ℕ :=
  congruenceOfEquivStable (r := fun x y : ℕ ↦ ∀ p : ℕ, p.Prime → (p ∣ x ↔ p ∣ y))
    ⟨fun _ _ _ ↦ Iff.rfl, fun h p hp ↦ (h p hp).symm,
      fun h₁ h₂ p hp ↦ (h₁ p hp).trans (h₂ p hp)⟩
    (isAlgStable_iff.mpr fun f x y h p hp ↦ by
      cases f; simp only [mulLanguage_funMap_mul]
      exact (hp.dvd_mul.trans ((h 0 p hp).or (h 1 p hp))).trans hp.dvd_mul.symm)
@[simp, grind =] theorem samePrimeDivisorsCong_rel {x y : ℕ} :
    samePrimeDivisorsCong x y ↔ ∀ p : ℕ, p.Prime → (p ∣ x ↔ p ∣ y) := by
  rw [samePrimeDivisorsCong, congruenceOfEquivStable_rel]

/-- `samePrimeDivisorsCong` equals `⨅ p, primeDivisorCong p.1 p.2`, is nontrivial, c-RF, and
infinite-index. -/
theorem samePrimeDivisorsCong_eq_iInf :
    samePrimeDivisorsCong = ⨅ p : Nat.Primes, primeDivisorCong p.1 p.2 := by
  ext x y; rw [samePrimeDivisorsCong_rel, Congruence.iInf_rel]
  exact ⟨fun h p ↦ (primeDivisorCong_rel p.2).mpr (h p.1 p.2),
    fun h p hp ↦ (primeDivisorCong_rel hp).mp (h ⟨p, hp⟩)⟩
theorem samePrimeDivisorsCong_ne_bot : samePrimeDivisorsCong ≠ ⊥ := fun hbot ↦ by
  have h24 : samePrimeDivisorsCong 2 4 := samePrimeDivisorsCong_rel.mpr fun p hp ↦ by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, hp.dvd_mul, or_self]
  rw [hbot, Congruence.bot_rel] at h24; omega
theorem isCResiduallyFiniteCong_samePrimeDivisorsCong :
    IsCResiduallyFiniteCong mulLanguage samePrimeDivisorsCong :=
  ⟨Set.range (fun p : Nat.Primes ↦ primeDivisorCong p.1 p.2),
    by rintro _ ⟨p, rfl⟩; exact hasFiniteIndex_primeDivisorCong p.1 p.2,
    by rw [samePrimeDivisorsCong_eq_iInf, sInf_range]⟩
theorem not_hasFiniteIndex_samePrimeDivisorsCong :
    ¬ HasFiniteIndex mulLanguage samePrimeDivisorsCong := by
  rw [hasFiniteIndex_iff]; intro hfin
  let emb : { p : ℕ | p.Prime } → samePrimeDivisorsCong.Quotient :=
    fun p ↦ samePrimeDivisorsCong.toQuotient p.1
  have hfinP : ({ p : ℕ | p.Prime } : Set ℕ).Finite := Finite.of_injective emb fun p q hpq ↦
    Subtype.ext <| (Nat.prime_dvd_prime_iff_eq p.2 q.2).mp
      ((samePrimeDivisorsCong_rel.mp (Congruence.toQuotient_eq_iff.mp hpq) p.1 p.2).mp dvd_rfl)
  exact Nat.not_bddAbove_setOfPred_prime hfinP.bddAbove

private theorem rat_add_iff (c : addLanguage.Congruence ℚ) (x y z : ℚ) :
    c (x + z) (y + z) ↔ c x y := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [addLanguage_funMap_add, Matrix.cons_val_zero, Matrix.cons_val_one,
      add_neg_cancel_right] using
      c.fun_equiv AddOpFunc.add (x := ![x + z, -z]) (y := ![y + z, -z]) fun i ↦ by
        fin_cases i; exacts [h, c.refl (-z)]
  · simpa only [addLanguage_funMap_add, Matrix.cons_val_zero, Matrix.cons_val_one] using
      c.fun_equiv AddOpFunc.add (x := ![x, z]) (y := ![y, z]) fun i ↦ by
        fin_cases i; exacts [h, c.refl z]

/-- Every finite-index congruence on `⟨ℚ; +⟩` is the top congruence `⊤`. -/
theorem eq_top_of_hasFiniteIndex_addLanguage_rat (c : addLanguage.Congruence ℚ)
    (hfin : HasFiniteIndex addLanguage c) : c = ⊤ := by
  classical
  rw [hasFiniteIndex_iff] at hfin; let ft : Fintype c.Quotient := Fintype.ofFinite c.Quotient
  let N : ℕ := @Fintype.card _ ft; let M : ℕ := Nat.factorial N
  have hMq : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.factorial_pos N))
  have hnsmul : ∀ {a : ℚ}, c 0 a → ∀ n : ℕ, c 0 ((n : ℚ) * a) := fun {a} ha n ↦ by
    induction n with
    | zero => simpa using c.refl 0
    | succ n ih =>
      have hadd := c.fun_equiv AddOpFunc.add (x := ![0, 0]) (y := ![(n : ℚ) * a, a]) fun i ↦ by
        fin_cases i; exacts [ih, ha]
      simp only [addLanguage_funMap_add, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_add] at hadd
      push_cast; rwa [add_mul, one_mul]
  have hzero : ∀ q : ℚ, c 0 q := fun q ↦ by
    let r : ℚ := q / (M : ℚ)
    obtain ⟨i, j, hij, heq⟩ := @Fintype.exists_ne_map_eq_of_card_lt _ _ _ ft
      (fun k : Fin (N + 1) ↦ c.toQuotient ((k.1 : ℚ) * r)) (by simp [N])
    have hdiff : ∀ {u v : ℕ}, u < v → c ((u : ℚ) * r) ((v : ℚ) * r) →
        c 0 (((v - u : ℕ) : ℚ) * r) := fun {u v} huv huvc ↦
      (rat_add_iff c 0 (((v - u : ℕ) : ℚ) * r) ((u : ℚ) * r)).mp <| by
        rwa [zero_add, ← add_mul, ← Nat.cast_add, Nat.sub_add_cancel huv.le]
    obtain ⟨d, hdpos, hdle, hcd⟩ : ∃ d : ℕ, 0 < d ∧ d ≤ N ∧ c 0 ((d : ℚ) * r) := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
      · exact ⟨_, Nat.sub_pos_of_lt h, by omega, hdiff h (Congruence.toQuotient_eq_iff.mp heq)⟩
      · exact ⟨_, Nat.sub_pos_of_lt h, by omega,
          hdiff h (c.symm (Congruence.toQuotient_eq_iff.mp heq))⟩
    obtain ⟨k, hk⟩ := Nat.dvd_factorial hdpos hdle
    have hqeq : (k : ℚ) * ((d : ℚ) * r) = q := by
      dsimp [r]; rw [← mul_assoc, ← Nat.cast_mul, mul_comm k d, ← hk, mul_div_cancel₀ _ hMq]
    exact hqeq ▸ hnsmul hcd k
  ext x y; refine ⟨fun _ ↦ Congruence.top_rel x y, fun _ ↦ ?_⟩
  exact (rat_add_iff c x y (-x)).mp (by simpa [sub_eq_add_neg] using hzero (y - x))

/-- `⟨ℚ; +⟩` is neither residually finite in the usual sense nor c-residually finite. -/
theorem not_isUsuallyResiduallyFinite_addLanguage_rat :
    ¬ IsUsuallyResiduallyFinite addLanguage ℚ := by
  rw [isUsuallyResiduallyFinite_iff_isCResiduallyFiniteCong_bot]; rintro ⟨I, hIfin, hbot⟩
  have h01 : (⊥ : addLanguage.Congruence ℚ) 0 1 := by
    rw [hbot, Congruence.sInf_rel]; intro d hdI
    rw [eq_top_of_hasFiniteIndex_addLanguage_rat d (hIfin d hdI)]; exact Congruence.top_rel 0 1
  exact zero_ne_one (Congruence.bot_rel.mp h01)
theorem not_isCResiduallyFinite_addLanguage_rat : ¬ IsCResiduallyFinite addLanguage ℚ :=
  fun h ↦ not_isUsuallyResiduallyFinite_addLanguage_rat h.isUsuallyResiduallyFinite

/-- Congruence `x ~ y ↔ (x - y) ∈ ℤ` on `⟨ℚ; +⟩`, which is not `⊤` and not c-RF. -/
def ratDiffIntCong : addLanguage.Congruence ℚ :=
  congruenceOfEquivStable (r := fun x y : ℚ ↦ ∃ k : ℤ, x - y = k)
    ⟨fun _ ↦ ⟨0, by simp⟩, fun ⟨k, _⟩ ↦ ⟨-k, by push_cast; linarith⟩,
      fun ⟨k₁, _⟩ ⟨k₂, _⟩ ↦ ⟨k₁ + k₂, by push_cast; linarith⟩⟩
    (isAlgStable_iff.mpr fun f x y h ↦ by
      cases f; rcases h 0 with ⟨k₀, _⟩; rcases h 1 with ⟨k₁, _⟩
      exact ⟨k₀ + k₁, by simp only [addLanguage_funMap_add]; push_cast; linarith⟩)
@[simp, grind =] theorem ratDiffIntCong_rel {x y : ℚ} :
    ratDiffIntCong x y ↔ ∃ k : ℤ, x - y = k := by
  rw [ratDiffIntCong, congruenceOfEquivStable_rel]
theorem not_ratDiffIntCong_zero_half : ¬ ratDiffIntCong 0 (1 / 2) := by
  rw [ratDiffIntCong_rel]; rintro ⟨k, hk⟩
  have : 2 * k = -1 :=
    Rat.intCast_injective (by push_cast; linarith : ((2 * k : ℤ) : ℚ) = (-1 : ℤ))
  omega
theorem ratDiffIntCong_ne_top : ratDiffIntCong ≠ ⊤ := fun htop ↦
  not_ratDiffIntCong_zero_half (htop ▸ Congruence.top_rel 0 (1 / 2))
theorem not_isCResiduallyFiniteCong_ratDiffIntCong :
    ¬ IsCResiduallyFiniteCong addLanguage ratDiffIntCong := by
  rintro ⟨I, hIfin, hIeq⟩; apply ratDiffIntCong_ne_top; ext x y
  refine ⟨fun _ ↦ Congruence.top_rel x y, fun _ ↦ ?_⟩
  rw [hIeq, Congruence.sInf_rel]; intro d hdI
  rw [eq_top_of_hasFiniteIndex_addLanguage_rat d (hIfin d hdI)]; exact Congruence.top_rel x y

end ResidualFinitenessExamples

/-! ### Section 3.5: Malcev terms -/

section MalcevTerms

/-- A ternary term `t : L.Term (Fin 3)` is a Malcev term on `A` if `t(x, z, z) = x` and
`t(x, x, z) = z` for all `x, z : A`. -/
def IsMalcevTerm (L : Language.{u, v}) (A : Type w) [L.Structure A]
    (t : L.Term (Fin 3)) : Prop :=
  ∀ x z : A, t.realize ![x, z, z] = x ∧ t.realize ![x, x, z] = z
theorem isMalcevTerm_def (L : Language.{u, v}) (A : Type w) [L.Structure A] (t : L.Term (Fin 3)) :
    IsMalcevTerm L A t = ∀ x z : A, t.realize ![x, z, z] = x ∧ t.realize ![x, x, z] = z := by
  rfl
@[simp, grind =] theorem isMalcevTerm_iff {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {t : L.Term (Fin 3)} : IsMalcevTerm L A t ↔
      ∀ x z : A, t.realize ![x, z, z] = x ∧ t.realize ![x, x, z] = z := by rfl

/-- An `L`-structure `A` has a Malcev term if some `t : L.Term (Fin 3)` is a Malcev term on
`A`. -/
def HasMalcevTerm (L : Language.{u, v}) (A : Type w) [L.Structure A] : Prop :=
  ∃ t : L.Term (Fin 3), IsMalcevTerm L A t
theorem hasMalcevTerm_def (L : Language.{u, v}) (A : Type w) [L.Structure A] :
    HasMalcevTerm L A = ∃ t : L.Term (Fin 3), IsMalcevTerm L A t := by rfl
@[simp, grind =] theorem hasMalcevTerm_iff {L : Language.{u, v}} {A : Type w} [L.Structure A] :
    HasMalcevTerm L A ↔ ∃ t : L.Term (Fin 3), IsMalcevTerm L A t := by rfl

/-- Uniform Malcev terms pass to arbitrary direct products `∀ i, A i` and `M × N`. -/
theorem isMalcevTerm_pi {L : Language.{u, v}} {ι : Type*} {A : ι → Type*}
    [∀ i, L.Structure (A i)] {t : L.Term (Fin 3)} (ht : ∀ i, IsMalcevTerm L (A i) t) :
    IsMalcevTerm L (∀ i, A i) t := fun x z ↦ by
  have hmap : ∀ (u v w : ∀ i, A i) (i : ι), (fun a ↦ ![u, v, w] a i) = ![u i, v i, w i] :=
    fun _ _ _ _ ↦ by ext j; fin_cases j <;> rfl
  refine ⟨?_, ?_⟩ <;> rw [Term.realize_pi] <;> funext i <;> rw [hmap]
  exacts [(ht i (x i) (z i)).1, (ht i (x i) (z i)).2]
theorem hasMalcevTerm_pi {L : Language.{u, v}} {ι : Type*} {A : ι → Type*}
    [∀ i, L.Structure (A i)] (ht : ∃ t : L.Term (Fin 3), ∀ i, IsMalcevTerm L (A i) t) :
    HasMalcevTerm L (∀ i, A i) := let ⟨t, h⟩ := ht; ⟨t, isMalcevTerm_pi h⟩
theorem isMalcevTerm_prod {L : Language.{u, v}} {M N : Type*} [L.Structure M] [L.Structure N]
    {t : L.Term (Fin 3)} (hM : IsMalcevTerm L M t) (hN : IsMalcevTerm L N t) :
    IsMalcevTerm L (M × N) t := fun x z ↦ by
  have hf : ∀ u v w : M × N, (Prod.fst ∘ ![u, v, w]) = ![u.1, v.1, w.1] :=
    fun _ _ _ ↦ by ext j; fin_cases j <;> rfl
  have hs : ∀ u v w : M × N, (Prod.snd ∘ ![u, v, w]) = ![u.2, v.2, w.2] :=
    fun _ _ _ ↦ by ext j; fin_cases j <;> rfl
  refine ⟨?_, ?_⟩ <;> rw [Term.realize_prod, hf, hs]
  exacts [Prod.ext (hM x.1 z.1).1 (hN x.2 z.2).1, Prod.ext (hM x.1 z.1).2 (hN x.2 z.2).2]
theorem hasMalcevTerm_prod {L : Language.{u, v}} {M N : Type*} [L.Structure M] [L.Structure N]
    (ht : ∃ t : L.Term (Fin 3), IsMalcevTerm L M t ∧ IsMalcevTerm L N t) :
    HasMalcevTerm L (M × N) := let ⟨t, hM, hN⟩ := ht; ⟨t, isMalcevTerm_prod hM hN⟩

/-- Function symbols of the two-ternary-operation signature `{f, g}`. -/
inductive TwoTernaryFunc : ℕ → Type
  /-- First ternary operation symbol `f`. -/
  | f : TwoTernaryFunc 3
  /-- Second ternary operation symbol `g`. -/
  | g : TwoTernaryFunc 3

/-- Algebraic language with two ternary operations `f` and `g`. -/
abbrev twoTernaryLanguage : Language.{0, 0} :=
  { Functions := TwoTernaryFunc, Relations := fun _ ↦ Empty }

/-- `twoTernaryLanguage`-structure on `ℤ` with `f(x, y, z) = x - y + z` and `g = 0`. -/
instance instTwoTernaryLanguageStructureInt : twoTernaryLanguage.Structure ℤ :=
  ⟨fun | .f, x => x 0 - x 1 + x 2 | .g, _ => 0, fun r ↦ r.elim⟩

/-- `twoTernaryLanguage`-structure on `Bool` with `f = false` and `g(x, y, z) = x ⊻ y ⊻ z`. -/
instance instTwoTernaryLanguageStructureBool : twoTernaryLanguage.Structure Bool :=
  ⟨fun | .f, _ => false | .g, x => Bool.xor (Bool.xor (x 0) (x 1)) (x 2), fun r ↦ r.elim⟩

/-- `ℤ` and `Bool` each admit a Malcev term in `twoTernaryLanguage`, while `ℤ × Bool` does not. -/
theorem hasMalcevTerm_twoTernaryLanguage_int : HasMalcevTerm twoTernaryLanguage ℤ := by
  refine ⟨Term.func TwoTernaryFunc.f Term.var, fun x z ↦ ?_⟩
  change x - z + z = x ∧ x - x + z = z; omega
theorem hasMalcevTerm_twoTernaryLanguage_bool : HasMalcevTerm twoTernaryLanguage Bool := by
  refine ⟨Term.func TwoTernaryFunc.g Term.var, fun x z ↦ ?_⟩
  change Bool.xor (Bool.xor x z) z = x ∧ Bool.xor (Bool.xor x x) z = z
  cases x <;> cases z <;> decide
theorem not_hasMalcevTerm_twoTernaryLanguage_prod :
    ¬ HasMalcevTerm twoTernaryLanguage (ℤ × Bool) := by
  rintro ⟨t, ht⟩; cases t with
  | var i =>
    fin_cases i
    · have h := congrArg Prod.fst (ht (0, false) (1, true)).2; simp at h
    · have h := congrArg Prod.fst (ht (0, false) (1, true)).1; simp at h
    · have h := congrArg Prod.fst (ht (0, false) (1, true)).1; simp at h
  | func s _ => cases s with
    | f =>
      have h := congrArg Prod.snd (ht (0, false) (0, true)).2
      rw [Term.snd_realize_prod, Term.realize_func] at h; exact Bool.false_ne_true h
    | g =>
      have h := congrArg Prod.fst (ht (1, false) (0, false)).1
      rw [Term.fst_realize_prod, Term.realize_func] at h; exact zero_ne_one h

/-- Every `L`-stable relation preserves evaluation of `L`-terms. -/
theorem IsAlgStable.realize_term {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {r : A → A → Prop} (hr : IsAlgStable L r) {α : Type*} (t : L.Term α)
    {v₁ v₂ : α → A} (hv : ∀ a, r (v₁ a) (v₂ a)) : r (t.realize v₁) (t.realize v₂) := by
  induction t with | var a => exact hv a | func f _ ih => exact isAlgStable_iff.mp hr f ih

/-- If `A` has a Malcev term, every reflexive `L`-stable relation on `A` is an equivalence. -/
theorem IsAlgStable.equivalence_of_hasMalcevTerm {L : Language.{u, v}} {A : Type w}
    [L.Structure A] (hmal : HasMalcevTerm L A) {r : A → A → Prop} (hrefl : ∀ x : A, r x x)
    (hst : IsAlgStable L r) : Equivalence r := by
  rcases hmal with ⟨t, ht⟩; refine ⟨hrefl, fun {x y} hxy ↦ ?_, fun {x y z} hxy hyz ↦ ?_⟩
  · have hs := hst.realize_term t (v₁ := ![x, x, y]) (v₂ := ![x, y, y]) fun i ↦ by
      fin_cases i; exacts [hrefl x, hxy, hrefl y]
    rwa [(ht x y).2, (ht x y).1] at hs
  · have hs := hst.realize_term t (v₁ := ![x, y, y]) (v₂ := ![y, y, z]) fun i ↦ by
      fin_cases i; exacts [hxy, hrefl y, hyz]
    rwa [(ht x y).1, (ht y z).2] at hs

/-- Build a congruence from a reflexive `L`-stable relation when `A` has a Malcev term. -/
def congruenceOfReflexiveStableOfHasMalcevTerm {L : Language.{u, v}} {A : Type w} [L.Structure A]
    (hmal : HasMalcevTerm L A) {r : A → A → Prop} (hrefl : ∀ x : A, r x x)
    (hst : IsAlgStable L r) : L.Congruence A :=
  congruenceOfEquivStable (IsAlgStable.equivalence_of_hasMalcevTerm hmal hrefl hst) hst
@[simp, grind =] theorem congruenceOfReflexiveStableOfHasMalcevTerm_rel {L : Language.{u, v}}
    {A : Type w} [L.Structure A] (hmal : HasMalcevTerm L A) {r : A → A → Prop}
    (hrefl : ∀ x : A, r x x) (hst : IsAlgStable L r) {x y : A} :
    congruenceOfReflexiveStableOfHasMalcevTerm hmal hrefl hst x y ↔ r x y := by
  rw [congruenceOfReflexiveStableOfHasMalcevTerm, congruenceOfEquivStable_rel]

/-- If `A` has a Malcev term, every `L`-stable preorder is symmetric and equals `assocCong`. -/
theorem IsStablePreorder.symm_of_hasMalcevTerm {L : Language.{u, v}} {A : Type w} [L.Structure A]
    (hmal : HasMalcevTerm L A) {r : A → A → Prop} (hr : IsStablePreorder L r)
    {x y : A} (hxy : r x y) : r y x := by
  rcases isStablePreorder_iff.mp hr with ⟨hr_r, _, hr_st⟩
  exact (IsAlgStable.equivalence_of_hasMalcevTerm hmal hr_r hr_st).symm hxy
theorem IsStablePreorder.assocCong_rel_iff_of_hasMalcevTerm {L : Language.{u, v}} {A : Type w}
    [L.Structure A] (hmal : HasMalcevTerm L A) {r : A → A → Prop} (hr : IsStablePreorder L r)
    {x y : A} : assocCong L hr x y ↔ r x y := by
  rw [assocCong_rel]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hr.symm_of_hasMalcevTerm hmal h⟩⟩

/-- Canonical Malcev term `x - y + z` in `addGroupLanguage`. -/
def addGroupMalcevTerm : addGroupLanguage.Term (Fin 3) :=
  Functions.apply₂ (L := addGroupLanguage) AddGroupFunc.add
    (Functions.apply₂ (L := addGroupLanguage) AddGroupFunc.add (Term.var 0)
      (Functions.apply₁ (L := addGroupLanguage) AddGroupFunc.neg (Term.var 1)))
    (Term.var 2)
theorem addGroupMalcevTerm_def :
    addGroupMalcevTerm = Functions.apply₂ (L := addGroupLanguage) AddGroupFunc.add
      (Functions.apply₂ (L := addGroupLanguage) AddGroupFunc.add (Term.var 0)
        (Functions.apply₁ (L := addGroupLanguage) AddGroupFunc.neg (Term.var 1)))
      (Term.var 2) := by rfl

/-- `x - y + z` is a Malcev term for any additive group and direct product thereof. -/
theorem isMalcevTerm_addGroupLanguage (G : Type*) [AddGroup G] :
    IsMalcevTerm addGroupLanguage G addGroupMalcevTerm := fun x z ↦
  ⟨by change x + -z + z = x; exact neg_add_cancel_right x z,
   by change x + -x + z = z; rw [add_neg_cancel, zero_add]⟩
theorem hasMalcevTerm_addGroupLanguage (G : Type*) [AddGroup G] :
    HasMalcevTerm addGroupLanguage G := ⟨addGroupMalcevTerm, isMalcevTerm_addGroupLanguage G⟩
theorem hasMalcevTerm_addGroupLanguage_pi {ι : Type*} (G : ι → Type*) [∀ i, AddGroup (G i)] :
    HasMalcevTerm addGroupLanguage (∀ i, G i) := hasMalcevTerm_addGroupLanguage (∀ i, G i)
theorem hasMalcevTerm_addGroupLanguage_piStructure {ι : Type*} (G : ι → Type*)
    [∀ i, AddGroup (G i)] : @HasMalcevTerm addGroupLanguage (∀ i, G i) piStructure :=
  hasMalcevTerm_pi ⟨addGroupMalcevTerm, fun i ↦ isMalcevTerm_addGroupLanguage (G i)⟩

/-- `≤` on `ℤ` is an `addLanguage`-stable preorder, so `ℤ` has no Malcev term in `addLanguage`. -/
theorem isStablePreorder_int_le_addLanguage :
    IsStablePreorder addLanguage (fun x y : ℤ ↦ x ≤ y) := by
  rw [isStablePreorder_iff]
  refine ⟨le_refl, fun {_ _ _} ↦ le_trans, isAlgStable_iff.mpr fun f x y h ↦ ?_⟩
  cases f; exact Int.add_le_add (h 0) (h 1)
theorem not_hasMalcevTerm_addLanguage_int : ¬ HasMalcevTerm addLanguage ℤ := fun hmal ↦ by
  have h10 := IsStablePreorder.symm_of_hasMalcevTerm hmal isStablePreorder_int_le_addLanguage
    (by decide : (0 : ℤ) ≤ 1)
  omega

/-- Negation `x ↦ -x` preserves `addLanguage`-congruences on `ℤ`, but not stable preorders. -/
theorem neg_isUnaryCongPreserving_addLanguage_int :
    IsUnaryCongPreserving addLanguage (fun x : ℤ ↦ -x) := by
  rw [isUnaryCongPreserving_iff]; intro c x y hxy
  have hstep := c.fun_equiv AddOpFunc.add (x := ![x, -x + -y]) (y := ![y, -x + -y]) fun i ↦ by
    fin_cases i; exacts [hxy, c.refl (-x + -y)]
  simp only [addLanguage_funMap_add, Matrix.cons_val_zero, Matrix.cons_val_one] at hstep
  have : x + (-x + -y) = -y := by ring
  have : y + (-x + -y) = -x := by ring
  rw [‹x + _ = -y›, ‹y + _ = -x›] at hstep; exact c.symm hstep
theorem neg_not_isUnaryStablePreorderPreserving_addLanguage_int :
    ¬ IsUnaryStablePreorderPreserving addLanguage (fun x : ℤ ↦ -x) := by
  rw [isUnaryStablePreorderPreserving_iff]; intro h
  have h01 := h isStablePreorder_int_le_addLanguage (by decide : (0 : ℤ) ≤ 1); omega

/-- Consequences of `HasMalcevTerm`. -/
theorem assocCong_rel_iff_of_hasFiniteIndexPreorder {L : Language.{u, v}} {A : Type w}
    [L.Structure A] (hmal : HasMalcevTerm L A) {r : A → A → Prop} (hr : IsStablePreorder L r)
    (hfin : HasFiniteIndexPreorder L hr) :
    HasFiniteIndex L (assocCong L hr) ∧ ∀ x y : A, r x y ↔ assocCong L hr x y :=
  ⟨hasFiniteIndex_iff.mpr (hasFiniteIndexPreorder_iff.mp hfin),
    fun _ _ ↦ (hr.assocCong_rel_iff_of_hasMalcevTerm hmal).symm⟩
theorem isCResiduallyFiniteCong_assocCong_of_isSPResiduallyFinitePreorder {L : Language.{u, v}}
    {A : Type w} [L.Structure A] (hmal : HasMalcevTerm L A) {r : A → A → Prop}
    {hr : IsStablePreorder L r} (hsp : IsSPResiduallyFinitePreorder L r) :
    IsCResiduallyFiniteCong L (assocCong L hr) ∧ (∀ x y : A, r x y ↔ assocCong L hr x y) :=
  ⟨isCResiduallyFiniteCong_of_isSPResiduallyFinitePreorder hsp,
    fun _ _ ↦ (hr.assocCong_rel_iff_of_hasMalcevTerm hmal).symm⟩
theorem HasMalcevTerm.isCResiduallyFinite_iff_isSPResiduallyFinite {L : Language.{u, v}}
    {A : Type w} [L.Structure A] (hmal : HasMalcevTerm L A) :
    IsCResiduallyFinite L A ↔ IsSPResiduallyFinite L A := by
  refine ⟨fun hc r hr ↦ ?_, IsSPResiduallyFinite.isCResiduallyFinite⟩
  rcases hc (assocCong L hr) with ⟨I, hIfin, heq⟩
  refine ⟨{ q : A → A → Prop | ∃ d ∈ I, q = fun x y ↦ d x y }, ?_, fun x y ↦ ?_⟩
  · rintro q ⟨d, hdI, rfl⟩; refine ⟨isStablePreorder_congruence d, ?_⟩
    have hassoc : assocCong L (isStablePreorder_congruence d) = d := by
      ext x y; rw [assocCong_rel]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, d.symm h⟩⟩
    rw [hasFiniteIndexPreorder_iff, hassoc, ← hasFiniteIndex_iff]; exact hIfin d hdI
  · rw [← hr.assocCong_rel_iff_of_hasMalcevTerm hmal, heq, Congruence.sInf_rel]
    exact ⟨fun h q ⟨d, hdI, hq⟩ ↦ hq ▸ h d hdI, fun h d hdI ↦ h (fun u v ↦ d u v) ⟨d, hdI, rfl⟩⟩
theorem syntacticPreorder_iff_syntacticCong_of_hasMalcevTerm {L : Language.{u, v}} {A : Type w}
    [L.Structure A] (hmal : HasMalcevTerm L A) (S : Set A) (x y : A) :
    syntacticPreorder L S x y ↔ syntacticCong L S x y := by
  rw [← assocCong_syntacticPreorder L S]
  exact ((isStablePreorder_syntacticPreorder L S).assocCong_rel_iff_of_hasMalcevTerm hmal).symm

/-- Half-collapse of non-finite-index conditions: `(i) ↔ (iii) ↔ (vii) ↔ (viii)`. -/
theorem tfae_nonFiniteIndex_of_hasMalcevTerm {L : Language.{u, v}} {A : Type w} [L.Structure A]
    (hmal : HasMalcevTerm L A) (f : A → A) : List.TFAE
      [IsUnaryStablePreorderPreserving L f, IsUnaryCongPreserving L f,
       ∀ S : Set A, f ⁻¹' S ∈ preimageCompleteLattice L S,
       ∀ S : Set A, f ⁻¹' S ∈ preimageCompleteBoolAlg L S] := by
  tfae_have 1 → 2 := fun h ↦ h.isUnaryCongPreserving
  tfae_have 2 → 1 := fun hcp ↦ isUnaryStablePreorderPreserving_iff.mpr fun r hr x y hxy ↦ by
    rw [← hr.assocCong_rel_iff_of_hasMalcevTerm hmal] at hxy ⊢
    exact isUnaryCongPreserving_iff.mp hcp (assocCong L hr) hxy
  tfae_have 1 ↔ 3 := isUnaryStablePreorderPreserving_iff_forall_preimageCompleteLattice L f
  tfae_have 2 ↔ 4 := isUnaryCongPreserving_iff_forall_preimageCompleteBoolAlg L f; tfae_finish

/-- Half-collapse of finite-index conditions: `(ii) ↔ (iv) ↔ (v) ↔ (vi)`. -/
theorem tfae_finiteIndex_of_hasMalcevTerm {L : Language.{u, v}} {A : Type w} [L.Structure A]
    (hmal : HasMalcevTerm L A) (f : A → A) : List.TFAE
      [∀ ⦃r : A → A → Prop⦄ (hr : IsStablePreorder L r),
        HasFiniteIndexPreorder L hr → ∀ ⦃x y : A⦄, r x y → r (f x) (f y),
       ∀ (c : L.Congruence A), HasFiniteIndex L c → ∀ ⦃x y : A⦄, c x y → c (f x) (f y),
       ∀ S : Set A, IsRecognizable L S → f ⁻¹' S ∈ preimageLattice L S,
       ∀ S : Set A, IsRecognizable L S → f ⁻¹' S ∈ preimageBoolAlg L S] := by
  tfae_have 1 → 2 := preserves_finiteIndex_congruence_of_preserves_finiteIndex_stablePreorder
  tfae_have 2 → 1 := fun hcp r hr hfin x y hxy ↦ by
    rw [← hr.assocCong_rel_iff_of_hasMalcevTerm hmal] at hxy ⊢
    exact hcp (assocCong L hr) (hasFiniteIndex_iff.mpr (hasFiniteIndexPreorder_iff.mp hfin)) hxy
  tfae_have 1 ↔ 3 := preserves_finiteIndex_stablePreorder_iff_forall_preimageLattice L f
  tfae_have 2 ↔ 4 := preserves_finiteIndex_congruence_iff_forall_preimageBoolAlg L f; tfae_finish

/-- Full 8-way equivalence theorem for a c-residually finite algebra with a Malcev term. -/
theorem tfae_of_isCResiduallyFinite_hasMalcevTerm {L : Language.{u, v}} {A : Type w}
    [L.Structure A] (hc : IsCResiduallyFinite L A) (hmal : HasMalcevTerm L A) (f : A → A) :
    List.TFAE
      [IsUnaryStablePreorderPreserving L f,
       ∀ ⦃r : A → A → Prop⦄ (hr : IsStablePreorder L r),
         HasFiniteIndexPreorder L hr → ∀ ⦃x y : A⦄, r x y → r (f x) (f y),
       IsUnaryCongPreserving L f,
       ∀ (c : L.Congruence A), HasFiniteIndex L c → ∀ ⦃x y : A⦄, c x y → c (f x) (f y),
       ∀ S : Set A, IsRecognizable L S → f ⁻¹' S ∈ preimageLattice L S,
       ∀ S : Set A, IsRecognizable L S → f ⁻¹' S ∈ preimageBoolAlg L S,
       ∀ S : Set A, f ⁻¹' S ∈ preimageCompleteLattice L S,
       ∀ S : Set A, f ⁻¹' S ∈ preimageCompleteBoolAlg L S] := by
  have h1 := tfae_nonFiniteIndex_of_hasMalcevTerm hmal f
  have h2 := tfae_finiteIndex_of_hasMalcevTerm hmal f
  tfae_have 1 ↔ 3 := h1.out 1 2; tfae_have 1 ↔ 7 := h1.out 1 3; tfae_have 1 ↔ 8 := h1.out 1 4
  tfae_have 2 ↔ 4 := h2.out 1 2; tfae_have 2 ↔ 5 := h2.out 1 3; tfae_have 2 ↔ 6 := h2.out 1 4
  tfae_have 3 ↔ 4 := hc.isUnaryCongPreserving_iff f; tfae_finish

end MalcevTerms

end Papers.arxiv_2608_22424
