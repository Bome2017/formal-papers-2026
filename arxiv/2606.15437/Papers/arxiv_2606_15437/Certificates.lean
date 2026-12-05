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

public import Papers.arxiv_2606_15437.Bitmask
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Countermodel Certificates, Filtration FMP, and Bounded Decision Theorem

This module formalizes Section 5 (`sec:certificates`, `main.tex:446-487`) of `arXiv:2606.15437`,
including an unconditional proof of the Finite Model Property (filtration theorem) for the four
modal logics `K`, `T`, `S4`, and `S5` under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2606_15437.Certificate`: countermodel certificate `c = (φ, n, succ, V, w, C)`
  (`main.tex:449-453`).
* `Papers.arxiv_2606_15437.evalExplicitSet` and `Papers.arxiv_2606_15437.checkCertificate`:
  independent recursive set-based certificate checker sharing no code with `evalBitmask`.
* `Papers.arxiv_2606_15437.filtrationBound`: computable filtration bound `2^|Sub(φ)|`.

## Main results

* `Papers.arxiv_2606_15437.certificate_sound` and
  `Papers.arxiv_2606_15437.checkCertificate_iff_isValid`: Proposition 2 (`prop:cert`,
  `main.tex:455-465`).
* `Papers.arxiv_2606_15437.fmp_of_class`: unconditional Finite Model Property for
  `K`, `T`, `S4`, `S5` with explicit computable bound `b_C(φ) = 2^|Sub(φ)|`.
* `Papers.arxiv_2606_15437.bounded_decision_valid` and
  `Papers.arxiv_2606_15437.bounded_decision_minimal_countermodel`: Theorem 2 (`thm:decision`,
  `main.tex:473-487`).
-/

public section

namespace Papers.arxiv_2606_15437

universe u v

/-! ### Certificates (Definition 1, `main.tex:449-453`) -/

/-- A countermodel certificate `c = (φ, n, succ, V, w, C)` recording a formula, world count,
frame as successor masks, valuation masks, falsifying world, and frame class (`main.tex:449-453`).
-/
@[ext]
structure Certificate (Atom : Type v) : Type v where
  /-- Target modal formula `φ`. -/
  formula : ModalFormula Atom
  /-- Number of worlds `n`. -/
  worldCount : ℕ
  /-- Frame encoded as successor bitmasks `succ[w]`. -/
  succ : Fin worldCount → ℕ
  /-- Valuation encoded as one bitmask per propositional atom. -/
  val : Atom → ℕ
  /-- Designated falsifying world `w : Fin n`. -/
  world : Fin worldCount
  /-- Target frame class `C ∈ {K, T, S4, S5}`. -/
  frameClass : FrameClass

namespace Certificate

variable {Atom : Type v}

/-- The finite Kripke frame decoded from a certificate's successor bitmasks. -/
@[expose]
def frame (c : Certificate Atom) : FinFrame c.worldCount :=
  frameOfSuccMask c.worldCount c.succ

/-- The finite Kripke model decoded from a certificate's successor and valuation masks. -/
@[expose]
def model (c : Certificate Atom) : FinModel c.worldCount Atom :=
  ⟨c.frame, valOfMask c.worldCount c.val⟩

/-- Valuation predicate of a certificate's decoded model. -/
theorem model_val (c : Certificate Atom) (w : Fin c.worldCount) (p : Atom) :
    c.model.val w p ↔ (c.val p).testBit w.val = true :=
  Iff.rfl

/-- A certificate is valid iff its frame belongs to `c.frameClass` and `c.model, c.world ⊭ φ`
(`main.tex:451-452`). -/
def IsValid (c : Certificate Atom) : Prop :=
  c.frameClass.InClass c.frame ∧ ¬Satisfies c.model c.world c.formula

/-- Characterization of `Certificate.IsValid` without unfolding the definition. -/
theorem isValid_iff {c : Certificate Atom} :
    c.IsValid ↔ c.frameClass.InClass c.frame ∧ ¬Satisfies c.model c.world c.formula :=
  Iff.rfl

/-- Every valid certificate has positive world count `1 ≤ c.worldCount`. -/
theorem worldCount_pos (c : Certificate Atom) : 1 ≤ c.worldCount :=
  Nat.pos_of_ne_zero (by intro h; exact Fin.elim0 (h ▸ c.world))

end Certificate

/-! ### Independent Recursive Set-Based Certificate Checker (`prop:cert`, `main.tex:455-471`) -/

/-- Independent recursive explicit-set truth-table evaluator (`main.tex:467-468`), computing
`Fin n → Bool` directly from the recursive satisfaction definition without calling `evalBitmask`.
-/
@[expose]
def evalExplicitSet (n : ℕ) {Atom : Type v} (rel : Fin n → Fin n → Bool)
    (val : Fin n → Atom → Bool) : ModalFormula Atom → (Fin n → Bool)
  | .top => fun _ => true
  | .bot => fun _ => false
  | .atom p => fun w => val w p
  | .not φ => let t := evalExplicitSet n rel val φ; fun w => !t w
  | .and φ ψ =>
      let t₁ := evalExplicitSet n rel val φ
      let t₂ := evalExplicitSet n rel val ψ
      fun w => t₁ w && t₂ w
  | .or φ ψ =>
      let t₁ := evalExplicitSet n rel val φ
      let t₂ := evalExplicitSet n rel val ψ
      fun w => t₁ w || t₂ w
  | .imp φ ψ =>
      let t₁ := evalExplicitSet n rel val φ
      let t₂ := evalExplicitSet n rel val ψ
      fun w => !t₁ w || t₂ w
  | .box φ =>
      let t := evalExplicitSet n rel val φ
      fun w => (List.finRange n).all (fun v => !rel w v || t v)
  | .dia φ =>
      let t := evalExplicitSet n rel val φ
      fun w => (List.finRange n).any (fun v => rel w v && t v)

/-- Per-world row operation cost of `evalExplicitSet` (each connective processes `n` worlds in
`O(n)` row operations, matching the `O(|φ| * n)` bound in `prop:cert`, `main.tex:458, 463`). -/
@[expose]
def evalExplicitSetRowOps (n : ℕ) {Atom : Type v} : ModalFormula Atom → ℕ
  | .top => n
  | .bot => n
  | .atom _ => n
  | .not φ => evalExplicitSetRowOps n φ + n
  | .and φ ψ => evalExplicitSetRowOps n φ + evalExplicitSetRowOps n ψ + n
  | .or φ ψ => evalExplicitSetRowOps n φ + evalExplicitSetRowOps n ψ + n
  | .imp φ ψ => evalExplicitSetRowOps n φ + evalExplicitSetRowOps n ψ + n
  | .box φ => evalExplicitSetRowOps n φ + n
  | .dia φ => evalExplicitSetRowOps n φ + n

/-- Scalar operation cost of `evalExplicitSet` (where each modal operator scans all `n`
successors for each of the `n` worlds, costing `n^2` scalar checks). -/
@[expose]
def evalExplicitSetScalarOps (n : ℕ) {Atom : Type v} : ModalFormula Atom → ℕ
  | .top => n
  | .bot => n
  | .atom _ => n
  | .not φ => evalExplicitSetScalarOps n φ + n
  | .and φ ψ => evalExplicitSetScalarOps n φ + evalExplicitSetScalarOps n ψ + n
  | .or φ ψ => evalExplicitSetScalarOps n φ + evalExplicitSetScalarOps n ψ + n
  | .imp φ ψ => evalExplicitSetScalarOps n φ + evalExplicitSetScalarOps n ψ + n
  | .box φ => evalExplicitSetScalarOps n φ + n * n
  | .dia φ => evalExplicitSetScalarOps n φ + n * n

/-- Exact row-operation count of `evalExplicitSet` equals `|φ| * n` (`O(|φ| * n)`). -/
theorem evalExplicitSetRowOps_eq (n : ℕ) {Atom : Type v} (φ : ModalFormula Atom) :
    evalExplicitSetRowOps n φ = φ.nodeCount * n := by
  induction φ with
  | top | bot | atom _ => simp [evalExplicitSetRowOps]
  | not φ ih | box φ ih | dia φ ih =>
    simp only [evalExplicitSetRowOps, ModalFormula.nodeCount_not, ModalFormula.nodeCount_box,
      ModalFormula.nodeCount_dia, ih]; ring
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ | imp φ ψ ih₁ ih₂ =>
    simp only [evalExplicitSetRowOps, ModalFormula.nodeCount_and, ModalFormula.nodeCount_or,
      ModalFormula.nodeCount_imp, ih₁, ih₂]; ring

/-- Scalar operation count of `evalExplicitSet` is bounded by `|φ| * n^2` for `1 ≤ n`. -/
theorem evalExplicitSetScalarOps_le {n : ℕ} (hn : 1 ≤ n) {Atom : Type v}
    (φ : ModalFormula Atom) :
    evalExplicitSetScalarOps n φ ≤ φ.nodeCount * (n * n) := by
  have hle : n ≤ n * n := Nat.le_mul_of_pos_right n hn
  induction φ with
  | top | bot | atom _ =>
    simpa [evalExplicitSetScalarOps] using hle
  | not φ ih =>
    simp only [evalExplicitSetScalarOps, ModalFormula.nodeCount_not]
    nlinarith
  | box φ ih | dia φ ih =>
    simp only [evalExplicitSetScalarOps, ModalFormula.nodeCount_box, ModalFormula.nodeCount_dia]
    nlinarith
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ | imp φ ψ ih₁ ih₂ =>
    simp only [evalExplicitSetScalarOps, ModalFormula.nodeCount_and, ModalFormula.nodeCount_or,
      ModalFormula.nodeCount_imp]
    nlinarith

/-- Correctness of the independent recursive evaluator `evalExplicitSet`. -/
theorem evalExplicitSet_correct {n : ℕ} {Atom : Type v} (M : FinModel n Atom)
    (rel : Fin n → Fin n → Bool) (val : Fin n → Atom → Bool)
    (hRel : ∀ u v, rel u v = true ↔ M.rel u v)
    (hVal : ∀ u p, val u p = true ↔ M.val u p)
    (φ : ModalFormula Atom) (w : Fin n) :
    evalExplicitSet n rel val φ w = true ↔ Satisfies M w φ := by
  induction φ generalizing w with
  | top => simp [evalExplicitSet, satisfies_top]
  | bot => simp [evalExplicitSet, satisfies_bot]
  | atom p => exact hVal w p
  | not φ ih =>
    simp only [evalExplicitSet, satisfies_not, Bool.not_eq_true', Bool.eq_false_iff]
    exact not_congr (ih w)
  | and φ ψ ih₁ ih₂ =>
    simp only [evalExplicitSet, satisfies_and, Bool.and_eq_true]
    exact and_congr (ih₁ w) (ih₂ w)
  | or φ ψ ih₁ ih₂ =>
    simp only [evalExplicitSet, satisfies_or, Bool.or_eq_true]
    exact or_congr (ih₁ w) (ih₂ w)
  | imp φ ψ ih₁ ih₂ =>
    simp only [evalExplicitSet, satisfies_imp, Bool.or_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff]
    rw [← ih₁ w, ← ih₂ w]
    exact imp_iff_not_or.symm
  | box φ ih =>
    simp only [evalExplicitSet, satisfies_box, List.all_eq_true, List.mem_finRange, true_implies,
      Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
    constructor
    · intro h v hv
      rcases h v with hNot | hSat
      · exact absurd ((hRel w v).mpr hv) hNot
      · exact (ih v).mp hSat
    · intro h v
      by_cases hrv : rel w v = true
      · exact Or.inr ((ih v).mpr (h v ((hRel w v).mp hrv)))
      · exact Or.inl hrv
  | dia φ ih =>
    simp only [evalExplicitSet, satisfies_dia, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true]
    constructor
    · rintro ⟨v, hrv, hSat⟩
      exact ⟨v, (hRel w v).mp hrv, (ih v).mp hSat⟩
    · rintro ⟨v, hrv, hSat⟩
      exact ⟨v, (hRel w v).mpr hrv, (ih v).mpr hSat⟩

/-- Computable frame-class membership checker over an explicit Boolean relation table. -/
@[expose]
def checkFrameClass (C : FrameClass) (n : ℕ) (rel : Fin n → Fin n → Bool) : Bool :=
  let allW := List.finRange n
  let isRefl := allW.all (fun w => rel w w)
  let isSymm := allW.all (fun u => allW.all (fun v => !rel u v || rel v u))
  let isTrans := allW.all (fun u => allW.all (fun v => !rel u v ||
    allW.all (fun z => !rel v z || rel u z)))
  match C with
  | .K => true
  | .T => isRefl
  | .S4 => isRefl && isTrans
  | .S5 => isRefl && isSymm && isTrans

/-- Exact correctness of `checkFrameClass`. -/
theorem checkFrameClass_iff {n : ℕ} (C : FrameClass) (F : FinFrame n)
    (rel : Fin n → Fin n → Bool) (hRel : ∀ u v, rel u v = true ↔ F.rel u v) :
    checkFrameClass C n rel = true ↔ C.InClass F := by
  have hRefl : (List.finRange n).all (fun w => rel w w) = true ↔ Std.Refl F.rel := by
    simp only [List.all_eq_true, List.mem_finRange, true_implies, hRel]
    exact ⟨fun h => ⟨h⟩, fun h => h.refl⟩
  have hSymm : (List.finRange n).all (fun u => (List.finRange n).all (fun v =>
      !rel u v || rel v u)) = true ↔ Std.Symm F.rel := by
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
      Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hRel]
    constructor
    · intro h
      refine ⟨fun u v huv => ?_⟩
      rcases h u v with hNot | hvu
      · exact absurd huv hNot
      · exact hvu
    · intro h u v
      by_cases huv : F.rel u v
      · exact Or.inr (h.symm u v huv)
      · exact Or.inl huv
  have hTrans : (List.finRange n).all (fun u => (List.finRange n).all (fun v =>
      !rel u v || (List.finRange n).all (fun z => !rel v z || rel u z))) = true ↔
      IsTrans (Fin n) F.rel := by
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
      Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hRel]
    constructor
    · intro h
      refine ⟨fun u v z huv hvz => ?_⟩
      rcases h u v with hNot | h2
      · exact absurd huv hNot
      · rcases h2 z with hNot2 | huz
        · exact absurd hvz hNot2
        · exact huz
    · intro h u v
      by_cases huv : F.rel u v
      · refine Or.inr fun z => ?_
        by_cases hvz : F.rel v z
        · exact Or.inr (h.trans u v z huv hvz)
        · exact Or.inl hvz
      · exact Or.inl huv
  cases C with
  | K => simp [checkFrameClass, FrameClass.inClass_K_iff]
  | T => simpa [checkFrameClass, FrameClass.inClass_T_iff] using hRefl
  | S4 =>
    simp only [checkFrameClass, FrameClass.inClass_S4_iff, Bool.and_eq_true, hRefl, hTrans]
  | S5 =>
    simp only [checkFrameClass, FrameClass.inClass_S5_iff, Bool.and_eq_true, hRefl, hSymm, hTrans]
    tauto

/-- Independent certificate verification procedure (`prop:cert`, `main.tex:455-471`). -/
@[expose]
def checkCertificate {Atom : Type v} (c : Certificate Atom) : Bool :=
  let rel : Fin c.worldCount → Fin c.worldCount → Bool :=
    fun u v => (c.succ u).testBit v.val
  let val : Fin c.worldCount → Atom → Bool :=
    fun u p => (c.val p).testBit u.val
  checkFrameClass c.frameClass c.worldCount rel &&
    !evalExplicitSet c.worldCount rel val c.formula c.world

/-- Exact correctness of the independent certificate checker (`prop:cert`). -/
theorem checkCertificate_iff_isValid {Atom : Type v} (c : Certificate Atom) :
    checkCertificate c = true ↔ c.IsValid := by
  rw [Certificate.isValid_iff, checkCertificate, Bool.and_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq]
  have hRel : ∀ u v : Fin c.worldCount, (c.succ u).testBit v.val = true ↔ c.frame.rel u v :=
    fun _ _ => Iff.rfl
  have hVal : ∀ (u : Fin c.worldCount) (p : Atom),
      (c.val p).testBit u.val = true ↔ c.model.val u p :=
    fun _ _ => Iff.rfl
  rw [checkFrameClass_iff c.frameClass c.frame _ hRel,
    evalExplicitSet_correct c.model _ _ hRel hVal c.formula c.world]

/-- Decidability of certificate validity via the independent checker (`prop:cert`). -/
instance instDecidableCertificateIsValid {Atom : Type v} (c : Certificate Atom) :
    Decidable c.IsValid :=
  decidable_of_iff (checkCertificate c = true) (checkCertificate_iff_isValid c)

/-- **Proposition 2 (Soundness, `prop:cert`, `main.tex:455-465`)**:
If a certificate `c` is valid then `c.formula` is not valid on `c.frameClass`, and certificate
validity is independently decidable with recursive satisfaction cost `|φ| * n` row operations. -/
theorem certificate_sound {Atom : Type v} (c : Certificate Atom) (hValid : c.IsValid) :
    ¬ValidOnClassIn.{u} c.frameClass c.formula := by
  intro hAll
  obtain ⟨hClass, hFail⟩ := Certificate.isValid_iff.mp hValid
  let F' : KripkeFrame (ULift.{u} (Fin c.worldCount)) :=
    ⟨fun a b => c.frame.rel a.down b.down⟩
  have hClass' : c.frameClass.InClass F' := by
    cases hC : c.frameClass with
    | K => trivial
    | T =>
      rw [hC] at hClass
      exact ⟨fun a => hClass.refl a.down⟩
    | S4 =>
      rw [hC] at hClass
      exact ⟨⟨fun a => hClass.1.refl a.down⟩, ⟨fun _ _ _ => hClass.2.trans _ _ _⟩⟩
    | S5 =>
      rw [hC] at hClass
      exact ⟨⟨fun a => hClass.1.refl a.down⟩, ⟨fun _ _ => hClass.2.1.symm _ _⟩,
        ⟨fun _ _ _ => hClass.2.2.trans _ _ _⟩⟩
  have hSatULift := frameValid_iff.mp
    ((validOnClassIn_iff.mp hAll) (ULift.{u} (Fin c.worldCount)) F' hClass')
    (fun a p => c.model.val a.down p) (ULift.up c.world)
  have hSat := (satisfies_equiv (F₁ := F') (F₂ := c.frame) Equiv.ulift (fun _ _ => Iff.rfl)
    c.model.val (ULift.up c.world) c.formula).mp hSatULift
  exact hFail hSat

/-- Constructing a valid certificate from any finite countermodel on `Fin n`. -/
theorem exists_valid_certificate_of_countermodel {C : FrameClass} {n : ℕ} {Atom : Type v}
    {φ : ModalFormula Atom} (hCM : HasCountermodelOfSize C n φ) :
    ∃ c : Certificate Atom,
      c.formula = φ ∧ c.worldCount = n ∧ c.frameClass = C ∧ c.IsValid := by
  classical
  obtain ⟨F, hC, V, w, hFail⟩ := hasCountermodelOfSize_iff.mp hCM
  let c : Certificate Atom :=
    { formula := φ
      worldCount := n
      succ := succMask F
      val := valMask V
      world := w
      frameClass := C }
  refine ⟨c, rfl, rfl, rfl, ?_⟩
  rw [Certificate.isValid_iff]
  have hFrame : c.frame = F := frameOfSuccMask_succMask F
  have hVal : valOfMask n (valMask V) = V := valOfMask_valMask V
  have hMod : c.model = ⟨F, V⟩ := by
    ext u v
    · exact iff_of_eq (congrFun (congrFun (congrArg KripkeFrame.rel hFrame) u) v)
    · exact iff_of_eq (congrFun (congrFun hVal u) v)
  rw [hFrame, hMod]
  exact ⟨hC, hFail⟩

/-! ### Unconditional Filtration Theorem (FMP for `K`, `T`, `S4`, `S5`) -/

/-- Standard filtration bound `b_C(φ) = 2^|Sub(φ)|` (`main.tex:162, 255, 530`). -/
@[expose]
def filtrationBound {Atom : Type v} [DecidableEq Atom] (φ : ModalFormula Atom) : ℕ :=
  2 ^ φ.subformulas.card

/-- Filtration equivalence relation on worlds of `M` induced by `Sub(φ)`. -/
private def filtRel {W : Type u} {Atom : Type v} [DecidableEq Atom]
    (M : KripkeModel W Atom) (φ : ModalFormula Atom) (w₁ w₂ : W) : Prop :=
  ∀ ψ ∈ φ.subformulas, Satisfies M w₁ ψ ↔ Satisfies M w₂ ψ

private def filtSetoid {W : Type u} {Atom : Type v} [DecidableEq Atom]
    (M : KripkeModel W Atom) (φ : ModalFormula Atom) : Setoid W where
  r := filtRel M φ
  iseqv :=
    ⟨fun _ _ _ => Iff.rfl,
     fun h ψ hψ => (h ψ hψ).symm,
     fun h₁ h₂ ψ hψ => (h₁ ψ hψ).trans (h₂ ψ hψ)⟩

/-- Cardinality of the filtration quotient `W / ~_{Sub(φ)}` is at most `2^|Sub(φ)|`. -/
private noncomputable def filtProfile {W : Type u} {Atom : Type v} [DecidableEq Atom]
    (M : KripkeModel W Atom) (φ : ModalFormula Atom) :
    Quotient (filtSetoid M φ) → (φ.subformulas → Bool) := by
  classical
  exact Quotient.lift (fun w ψ => decide (Satisfies M w ψ.val)) fun w₁ w₂ h => by
    funext ⟨ψ, hψ⟩
    exact propext (h ψ hψ) ▸ rfl

private lemma filtProfile_injective {W : Type u} {Atom : Type v} [DecidableEq Atom]
    (M : KripkeModel W Atom) (φ : ModalFormula Atom) :
    Function.Injective (filtProfile M φ) := by
  classical
  intro q₁ q₂ h
  induction q₁ using Quotient.inductionOn with
  | h w₁ =>
    induction q₂ using Quotient.inductionOn with
    | h w₂ =>
      apply Quotient.sound
      intro ψ hψ
      have hEval := congrFun h ⟨ψ, hψ⟩
      simpa [filtProfile] using hEval

/-- Filtration conditions for a relation `R_f` on `Quotient (filtSetoid M φ)`. -/
private structure IsFiltration {W : Type u} {Atom : Type v} [DecidableEq Atom]
    (M : KripkeModel W Atom) (φ : ModalFormula Atom)
    (Rf : Quotient (filtSetoid M φ) → Quotient (filtSetoid M φ) → Prop) : Prop where
  forth : ∀ u v, M.rel u v → Rf ⟦u⟧ ⟦v⟧
  back_box : ∀ u v ψ, ModalFormula.box ψ ∈ φ.subformulas → Rf ⟦u⟧ ⟦v⟧ →
    Satisfies M u (.box ψ) → Satisfies M v ψ
  back_dia : ∀ u v ψ, ModalFormula.dia ψ ∈ φ.subformulas → Rf ⟦u⟧ ⟦v⟧ →
    Satisfies M v ψ → Satisfies M u (.dia ψ)

/-- The filtration model on `Quotient (filtSetoid M φ)`. -/
private noncomputable def filtModel {W : Type u} {Atom : Type v} [DecidableEq Atom]
    (M : KripkeModel W Atom) (φ : ModalFormula Atom)
    (Rf : Quotient (filtSetoid M φ) → Quotient (filtSetoid M φ) → Prop) :
    KripkeModel (Quotient (filtSetoid M φ)) Atom where
  rel := Rf
  val q p :=
    if h : ModalFormula.atom p ∈ φ.subformulas then
      Quotient.liftOn q (fun w => Satisfies M w (.atom p)) (fun _ _ heq => propext (heq _ h))
    else False

/-- Fundamental Filtration Lemma: satisfaction of every `ψ ∈ Sub(φ)` is preserved by any
filtration `(Quotient (filtSetoid M φ), Rf)`. -/
private theorem filtration_lemma {W : Type u} {Atom : Type v} [DecidableEq Atom]
    (M : KripkeModel W Atom) (φ : ModalFormula Atom)
    (Rf : Quotient (filtSetoid M φ) → Quotient (filtSetoid M φ) → Prop)
    (hFilt : IsFiltration M φ Rf) :
    ∀ ψ ∈ φ.subformulas, ∀ w : W, Satisfies (filtModel M φ Rf) ⟦w⟧ ψ ↔ Satisfies M w ψ := by
  intro ψ hψ
  induction ψ with
  | top => intro w; rfl
  | bot => intro w; rfl
  | atom p =>
    intro w
    simp [satisfies_atom, filtModel, hψ]
  | not ψ ih =>
    intro w
    have hSub : ψ ∈ φ.subformulas :=
      ModalFormula.subformulas_subset_of_mem hψ (by simp)
    simp only [satisfies_not, ih hSub w]
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    intro w
    have h₁ : ψ₁ ∈ φ.subformulas :=
      ModalFormula.subformulas_subset_of_mem hψ (by simp)
    have h₂ : ψ₂ ∈ φ.subformulas :=
      ModalFormula.subformulas_subset_of_mem hψ (by simp)
    simp only [satisfies_and, ih₁ h₁ w, ih₂ h₂ w]
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    intro w
    have h₁ : ψ₁ ∈ φ.subformulas :=
      ModalFormula.subformulas_subset_of_mem hψ (by simp)
    have h₂ : ψ₂ ∈ φ.subformulas :=
      ModalFormula.subformulas_subset_of_mem hψ (by simp)
    simp only [satisfies_or, ih₁ h₁ w, ih₂ h₂ w]
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    intro w
    have h₁ : ψ₁ ∈ φ.subformulas :=
      ModalFormula.subformulas_subset_of_mem hψ (by simp)
    have h₂ : ψ₂ ∈ φ.subformulas :=
      ModalFormula.subformulas_subset_of_mem hψ (by simp)
    simp only [satisfies_imp, ih₁ h₁ w, ih₂ h₂ w]
  | box ψ ih =>
    intro w
    have hSub : ψ ∈ φ.subformulas :=
      ModalFormula.subformulas_subset_of_mem hψ (by simp)
    simp only [satisfies_box]
    constructor
    · intro h v hv
      exact (ih hSub v).mp (h ⟦v⟧ (hFilt.forth w v hv))
    · intro h q hq
      induction q using Quotient.inductionOn with
      | h v =>
        exact (ih hSub v).mpr (hFilt.back_box w v ψ hψ hq h)
  | dia ψ ih =>
    intro w
    have hSub : ψ ∈ φ.subformulas :=
      ModalFormula.subformulas_subset_of_mem hψ (by simp)
    simp only [satisfies_dia]
    constructor
    · rintro ⟨q, hq, hSat⟩
      induction q using Quotient.inductionOn with
      | h v =>
        exact hFilt.back_dia w v ψ hψ hq ((ih hSub v).mp hSat)
    · rintro ⟨v, hv, hSat⟩
      exact ⟨⟦v⟧, hFilt.forth w v hv, (ih hSub v).mpr hSat⟩

/-- Minimal filtration relation (preserves `K` and `T`). -/
private def minFiltRel {W : Type u} {Atom : Type v} [DecidableEq Atom]
    (M : KripkeModel W Atom) (φ : ModalFormula Atom)
    (q₁ q₂ : Quotient (filtSetoid M φ)) : Prop :=
  ∃ u v, ⟦u⟧ = q₁ ∧ ⟦v⟧ = q₂ ∧ M.rel u v

private lemma minFiltRel_isFiltration {W : Type u} {Atom : Type v} [DecidableEq Atom]
    (M : KripkeModel W Atom) (φ : ModalFormula Atom) :
    IsFiltration M φ (minFiltRel M φ) where
  forth u v huv := ⟨u, v, rfl, rfl, huv⟩
  back_box u v ψ hBox hR hu := by
    rcases hR with ⟨u', v', hu', hv', huv'⟩
    have hEqU : filtRel M φ u' u := Quotient.exact hu'
    have hEqV : filtRel M φ v' v := Quotient.exact hv'
    have hSub : ψ ∈ φ.subformulas :=
      ModalFormula.subformulas_subset_of_mem hBox (by simp)
    have hu'Box : Satisfies M u' (.box ψ) := (hEqU (.box ψ) hBox).mpr hu
    exact (hEqV ψ hSub).mp (hu'Box v' huv')
  back_dia u v ψ hDia hR hv := by
    rcases hR with ⟨u', v', hu', hv', huv'⟩
    have hEqU : filtRel M φ u' u := Quotient.exact hu'
    have hEqV : filtRel M φ v' v := Quotient.exact hv'
    have hSub : ψ ∈ φ.subformulas :=
      ModalFormula.subformulas_subset_of_mem hDia (by simp)
    have hv'Sat : Satisfies M v' ψ := (hEqV ψ hSub).mpr hv
    exact (hEqU (.dia ψ) hDia).mp ⟨v', huv', hv'Sat⟩

/-- Transitive Lemmon filtration relation (preserves `S4`). -/
private def s4FiltRel {W : Type u} {Atom : Type v} [DecidableEq Atom]
    (M : KripkeModel W Atom) (φ : ModalFormula Atom) :
    Quotient (filtSetoid M φ) → Quotient (filtSetoid M φ) → Prop :=
  Quotient.lift₂
    (fun u v =>
      (∀ ψ, ModalFormula.box ψ ∈ φ.subformulas →
        Satisfies M u (.box ψ) → Satisfies M v (.box ψ) ∧ Satisfies M v ψ) ∧
      (∀ ψ, ModalFormula.dia ψ ∈ φ.subformulas →
        (Satisfies M v ψ ∨ Satisfies M v (.dia ψ)) → Satisfies M u (.dia ψ)))
    (fun u₁ v₁ u₂ v₂ hu hv => by
      apply propext
      constructor
      · rintro ⟨hB, hD⟩
        refine ⟨fun ψ hBox hu₂ => ?_, fun ψ hDia hv₂ => ?_⟩
        · have hSub : ψ ∈ φ.subformulas :=
            ModalFormula.subformulas_subset_of_mem hBox (by simp)
          have ⟨h1, h2⟩ := hB ψ hBox ((hu _ hBox).mpr hu₂)
          exact ⟨(hv _ hBox).mp h1, (hv _ hSub).mp h2⟩
        · have hSub : ψ ∈ φ.subformulas :=
            ModalFormula.subformulas_subset_of_mem hDia (by simp)
          refine (hu _ hDia).mp (hD ψ hDia ?_)
          rcases hv₂ with h1 | h2
          · exact Or.inl ((hv _ hSub).mpr h1)
          · exact Or.inr ((hv _ hDia).mpr h2)
      · rintro ⟨hB, hD⟩
        refine ⟨fun ψ hBox hu₁ => ?_, fun ψ hDia hv₁ => ?_⟩
        · have hSub : ψ ∈ φ.subformulas :=
            ModalFormula.subformulas_subset_of_mem hBox (by simp)
          have ⟨h1, h2⟩ := hB ψ hBox ((hu _ hBox).mp hu₁)
          exact ⟨(hv _ hBox).mpr h1, (hv _ hSub).mpr h2⟩
        · have hSub : ψ ∈ φ.subformulas :=
            ModalFormula.subformulas_subset_of_mem hDia (by simp)
          refine (hu _ hDia).mpr (hD ψ hDia ?_)
          rcases hv₁ with h1 | h2
          · exact Or.inl ((hv _ hSub).mp h1)
          · exact Or.inr ((hv _ hDia).mp h2))

private lemma s4FiltRel_isFiltration {W : Type u} {Atom : Type v} [DecidableEq Atom]
    (M : KripkeModel W Atom) (φ : ModalFormula Atom)
    (hTrans : IsTrans W M.rel) :
    IsFiltration M φ (s4FiltRel M φ) where
  forth u v huv := by
    refine ⟨fun ψ _ huBox => ⟨fun z hvz => huBox z (hTrans.trans u v z huv hvz), huBox v huv⟩,
      fun ψ _ hv => ?_⟩
    rcases hv with hvψ | ⟨z, hvz, hz⟩
    · exact ⟨v, huv, hvψ⟩
    · exact ⟨z, hTrans.trans u v z huv hvz, hz⟩
  back_box _ _ ψ hBox hR hu := (hR.1 ψ hBox hu).2
  back_dia _ _ ψ hDia hR hv := hR.2 ψ hDia (Or.inl hv)

/-- Equivalence filtration relation (preserves `S5`). -/
private def s5FiltRel {W : Type u} {Atom : Type v} [DecidableEq Atom]
    (M : KripkeModel W Atom) (φ : ModalFormula Atom) :
    Quotient (filtSetoid M φ) → Quotient (filtSetoid M φ) → Prop :=
  Quotient.lift₂
    (fun u v =>
      (∀ ψ, ModalFormula.box ψ ∈ φ.subformulas →
        (Satisfies M u (.box ψ) ↔ Satisfies M v (.box ψ))) ∧
      (∀ ψ, ModalFormula.dia ψ ∈ φ.subformulas →
        (Satisfies M u (.dia ψ) ↔ Satisfies M v (.dia ψ))))
    (fun u₁ v₁ u₂ v₂ hu hv => by
      apply propext
      constructor
      · rintro ⟨hB, hD⟩
        exact ⟨fun ψ hBox => (hu _ hBox).symm.trans ((hB ψ hBox).trans (hv _ hBox)),
          fun ψ hDia => (hu _ hDia).symm.trans ((hD ψ hDia).trans (hv _ hDia))⟩
      · rintro ⟨hB, hD⟩
        exact ⟨fun ψ hBox => (hu _ hBox).trans ((hB ψ hBox).trans (hv _ hBox).symm),
          fun ψ hDia => (hu _ hDia).trans ((hD ψ hDia).trans (hv _ hDia).symm)⟩)

private lemma s5FiltRel_isFiltration {W : Type u} {Atom : Type v} [DecidableEq Atom]
    (M : KripkeModel W Atom) (φ : ModalFormula Atom)
    (hRefl : Std.Refl M.rel) (hSymm : Std.Symm M.rel) (hTrans : IsTrans W M.rel) :
    IsFiltration M φ (s5FiltRel M φ) where
  forth u v huv := by
    have hvu : M.rel v u := hSymm.symm u v huv
    refine ⟨fun ψ _ => ⟨fun hu z hvz => hu z (hTrans.trans u v z huv hvz),
      fun hv z huz => hv z (hTrans.trans v u z hvu huz)⟩,
      fun ψ _ => ⟨fun ⟨z, huz, hz⟩ => ⟨z, hTrans.trans v u z hvu huz, hz⟩,
      fun ⟨z, hvz, hz⟩ => ⟨z, hTrans.trans u v z huv hvz, hz⟩⟩⟩
  back_box _ v ψ hBox hR hu := (hR.1 ψ hBox).mp hu v (hRefl.refl v)
  back_dia _ v ψ hDia hR hv := (hR.2 ψ hDia).mpr ⟨v, hRefl.refl v, hv⟩

/-- **Unconditional Finite Model Property (Filtration Theorem)** for `K`, `T`, `S4`, and `S5`
(`main.tex:162, 254-255`): any countermodel of `φ` in class `C` (of any cardinality in any
universe `Type u`) yields a finite countermodel in `C` of size `n ≤ 2^|Sub(φ)|`. -/
theorem fmp_of_class {Atom : Type v} [DecidableEq Atom] (C : FrameClass)
    (φ : ModalFormula Atom) (hNotValid : ¬ValidOnClassIn.{u} C φ) :
    ∃ n ≤ filtrationBound φ, HasCountermodelOfSize C n φ := by
  classical
  rw [validOnClassIn_iff] at hNotValid
  push Not at hNotValid
  obtain ⟨W, F, hC, hNotFV⟩ := hNotValid
  rw [frameValid_iff] at hNotFV
  push Not at hNotFV
  obtain ⟨V, w₀, hFail⟩ := hNotFV
  let M : KripkeModel W Atom := ⟨F, V⟩
  let _ : Fintype (Quotient (filtSetoid M φ)) :=
    Fintype.ofInjective (filtProfile M φ) (filtProfile_injective M φ)
  have hCard : Fintype.card (Quotient (filtSetoid M φ)) ≤ filtrationBound φ := by
    calc Fintype.card (Quotient (filtSetoid M φ))
        ≤ Fintype.card (φ.subformulas → Bool) :=
          Fintype.card_le_of_injective _ (filtProfile_injective M φ)
      _ = 2 ^ φ.subformulas.card := by simp
  cases C with
  | K =>
    let Mf := filtModel M φ (minFiltRel M φ)
    have hFailF : ¬Satisfies Mf ⟦w₀⟧ φ := fun h =>
      hFail ((filtration_lemma M φ _ (minFiltRel_isFiltration M φ) φ
        (ModalFormula.self_mem_subformulas φ) w₀).mp h)
    exact ⟨Fintype.card (Quotient (filtSetoid M φ)), hCard,
      hasCountermodelOfSize_of_fintype (C := .K) trivial hFailF⟩
  | T =>
    let Mf := filtModel M φ (minFiltRel M φ)
    have hReflF : FrameClass.T.InClass Mf.toKripkeFrame := ⟨fun q => by
      induction q using Quotient.inductionOn with
      | h u => exact ⟨u, u, rfl, rfl, hC.refl u⟩⟩
    have hFailF : ¬Satisfies Mf ⟦w₀⟧ φ := fun h =>
      hFail ((filtration_lemma M φ _ (minFiltRel_isFiltration M φ) φ
        (ModalFormula.self_mem_subformulas φ) w₀).mp h)
    exact ⟨Fintype.card (Quotient (filtSetoid M φ)), hCard,
      hasCountermodelOfSize_of_fintype (C := .T) hReflF hFailF⟩
  | S4 =>
    let Mf := filtModel M φ (s4FiltRel M φ)
    have hS4F : FrameClass.S4.InClass Mf.toKripkeFrame := by
      refine ⟨⟨fun q => ?_⟩, ⟨fun q₁ q₂ q₃ h₁₂ h₂₃ => ?_⟩⟩
      · induction q using Quotient.inductionOn with
        | h u =>
          exact ⟨fun ψ _ hu => ⟨hu, hu u (hC.1.refl u)⟩,
            fun ψ _ hu => hu.elim (fun h => ⟨u, hC.1.refl u, h⟩) id⟩
      · induction q₁ using Quotient.inductionOn with
        | h u =>
          induction q₂ using Quotient.inductionOn with
          | h v =>
            induction q₃ using Quotient.inductionOn with
            | h z =>
              exact ⟨fun ψ hBox hu => h₂₃.1 ψ hBox (h₁₂.1 ψ hBox hu).1,
                fun ψ hDia hz => h₁₂.2 ψ hDia (Or.inr (h₂₃.2 ψ hDia hz))⟩
    have hFailF : ¬Satisfies Mf ⟦w₀⟧ φ := fun h =>
      hFail ((filtration_lemma M φ _ (s4FiltRel_isFiltration M φ hC.2) φ
        (ModalFormula.self_mem_subformulas φ) w₀).mp h)
    exact ⟨Fintype.card (Quotient (filtSetoid M φ)), hCard,
      hasCountermodelOfSize_of_fintype (C := .S4) hS4F hFailF⟩
  | S5 =>
    let Mf := filtModel M φ (s5FiltRel M φ)
    have hS5F : FrameClass.S5.InClass Mf.toKripkeFrame := by
      refine ⟨⟨fun q => ?_⟩, ⟨fun q₁ q₂ h₁₂ => ?_⟩, ⟨fun q₁ q₂ q₃ h₁₂ h₂₃ => ?_⟩⟩
      · induction q using Quotient.inductionOn with
        | h u => exact ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
      · induction q₁ using Quotient.inductionOn with
        | h u =>
          induction q₂ using Quotient.inductionOn with
          | h v => exact ⟨fun ψ hBox => (h₁₂.1 ψ hBox).symm, fun ψ hDia => (h₁₂.2 ψ hDia).symm⟩
      · induction q₁ using Quotient.inductionOn with
        | h u =>
          induction q₂ using Quotient.inductionOn with
          | h v =>
            induction q₃ using Quotient.inductionOn with
            | h z =>
              exact ⟨fun ψ hBox => (h₁₂.1 ψ hBox).trans (h₂₃.1 ψ hBox),
                fun ψ hDia => (h₁₂.2 ψ hDia).trans (h₂₃.2 ψ hDia)⟩
    have hFailF : ¬Satisfies Mf ⟦w₀⟧ φ := fun h =>
      hFail ((filtration_lemma M φ _ (s5FiltRel_isFiltration M φ hC.1 hC.2.1 hC.2.2) φ
        (ModalFormula.self_mem_subformulas φ) w₀).mp h)
    exact ⟨Fintype.card (Quotient (filtSetoid M φ)), hCard,
      hasCountermodelOfSize_of_fintype (C := .S5) hS5F hFailF⟩

/-! ### Theorem 2: Bounded Decision & Minimal Countermodels (`thm:decision`, `main.tex:473`) -/

/-- **Theorem 2, part (1) (Bounded decision, `thm:decision`, `main.tex:473-480`)**:
Fix `C ∈ {K, T, S4, S5}` and `φ`. If no countermodel exists of size `≤ N` and
`N ≥ filtrationBound φ`, then `φ` is valid on `C` (over all Kripke frames in any universe). -/
theorem bounded_decision_valid {Atom : Type v} [DecidableEq Atom]
    (C : FrameClass) (φ : ModalFormula Atom) (N : ℕ)
    (hNoCM : ValidUpTo C N φ) (hBound : filtrationBound φ ≤ N) :
    ValidOnClassIn.{u} C φ := by
  by_contra hNotValid
  obtain ⟨n, hn, hCM⟩ := fmp_of_class.{u} C φ hNotValid
  exact (validUpTo_iff_no_countermodel C N φ).mp hNoCM n (hn.trans hBound) hCM

/-- Exact equivalence between class validity and bounded validity up to `filtrationBound φ`. -/
theorem validOnClassIn_iff_validUpTo_filtrationBound {Atom : Type v} [DecidableEq Atom]
    (C : FrameClass) (φ : ModalFormula Atom) :
    ValidOnClassIn.{u} C φ ↔ ValidUpTo C (filtrationBound φ) φ := by
  constructor
  · intro h
    rw [validUpTo_iff_fintype.{u}]
    intro W _ _ F hC
    exact (validOnClassIn_iff.mp h) W F hC
  · intro h
    exact bounded_decision_valid C φ (filtrationBound φ) h le_rfl

/-- **Theorem 2, part (2) (Minimal countermodels, `thm:decision`, `main.tex:478-487`)**:
If a countermodel of size `≤ N` exists in class `C`, then the least `n ≤ N` admitting a
countermodel is the minimal countermodel size of `φ` in `C`, witnessed by a valid
independently checkable certificate `c`. -/
theorem bounded_decision_minimal_countermodel {Atom : Type v}
    (C : FrameClass) (φ : ModalFormula Atom) (N : ℕ)
    (hExists : ∃ n ≤ N, HasCountermodelOfSize C n φ) :
    ∃ n ≤ N, IsMinCountermodelSize C n φ ∧
      ∃ c : Certificate Atom,
        c.formula = φ ∧ c.worldCount = n ∧ c.frameClass = C ∧
          c.IsValid ∧ checkCertificate c = true := by
  classical
  have hEx : ∃ n, HasCountermodelOfSize C n φ := by
    obtain ⟨n, _, hn⟩ := hExists
    exact ⟨n, hn⟩
  let nMin := Nat.find hEx
  have hCM : HasCountermodelOfSize C nMin φ := Nat.find_spec hEx
  have hMin : ∀ m < nMin, ¬HasCountermodelOfSize C m φ := fun m hm => Nat.find_min hEx hm
  have hLeN : nMin ≤ N := by
    obtain ⟨n, hnN, hnCM⟩ := hExists
    exact (Nat.find_min' hEx hnCM).trans hnN
  obtain ⟨c, hcF, hcW, hcC, hcVal⟩ := exists_valid_certificate_of_countermodel hCM
  exact ⟨nMin, hLeN, (isMinCountermodelSize_iff.mpr ⟨hCM, hMin⟩),
    c, hcF, hcW, hcC, hcVal, (checkCertificate_iff_isValid c).mpr hcVal⟩

end Papers.arxiv_2606_15437
