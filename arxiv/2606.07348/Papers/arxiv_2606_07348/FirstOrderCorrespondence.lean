module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Balbiani, Çigdem Gencer, "Four
   intuitionistic modal connectives", arXiv:2606.07348 (v1), https://arxiv.org/abs/2606.07348.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07348.Eliminability
public import PaperLib.ModelTheory.SequentialTheory.KripkePlatekR
public import PaperLib.ModelTheory.SequentialTheory.TarskiRosser
public import PaperLib.ModelTheory.Decidability.EffectiveProof
public import PaperLib.ModelTheory.Decidability.EffectiveSyntax
public import PaperLib.ModelTheory.Decidability.HensonCriterion
public import PaperLib.ModelTheory.Decidability.ProofSystem
import Mathlib.Tactic

/-!
# First-Order Correspondence, Relativized Reducts, and Undecidability of Modal Definability
This module formalizes Section 6 ("Correspondence: the general situation") of Balbiani and Gencer,
*Four intuitionistic modal connectives* (`arXiv:2606.07348v1`), under standard Lean axioms.
## Main declarations
* `Papers.«arxiv-2606.07348».FOVar`, `Papers.«arxiv-2606.07348».FOFormula`,
  `Papers.«arxiv-2606.07348».FOFormula.freeVars`, `Papers.«arxiv-2606.07348».FOFormula.boundVars`,
  `Papers.«arxiv-2606.07348».FOFormula.IsSentence`, `Papers.«arxiv-2606.07348».FOSentence`,
  `Papers.«arxiv-2606.07348».FOFormula.relativize`,
  `Papers.«arxiv-2606.07348».FOFormula.freeVars_relativize_subset`: First-order formulas
  $\mathbf{Fo}'$ over $R$, $=$, $\le$, free/bound variables, sentences, and relativization $(C)^x$
  (Proposition 30).
* `Papers.«arxiv-2606.07348».FOSatisfies`, `Papers.«arxiv-2606.07348».FOFrameValid`,
  `Papers.«arxiv-2606.07348».FOClassValid`, `Papers.«arxiv-2606.07348».foDefinedClass`,
  `Papers.«arxiv-2606.07348».IsElementaryClass`,
  `Papers.«arxiv-2606.07348».Frame.HasRelativizedReduct`,
  `Papers.«arxiv-2606.07348».Frame.relativizedReduct`,
  `Papers.«arxiv-2606.07348».Frame.hasRelativizedReduct_iff_foSatisfies`,
  `Papers.«arxiv-2606.07348».foSatisfies_relativize_iff`,
  `Papers.«arxiv-2606.07348».foSatisfies_relativize_iff_foFrameValid_relativizedReduct`:
  First-order satisfaction/validity, relativized reducts $(W, \le, R)_s$, and the Relativization
  Property (Propositions 31–32).
* `Papers.«arxiv-2606.07348».MDProblem`, `Papers.«arxiv-2606.07348».PDProblem`,
  `Papers.«arxiv-2606.07348».NDProblem`, `Papers.«arxiv-2606.07348».phiReduction`,
  `Papers.«arxiv-2606.07348».foClassValid_C_all_definable_tfae`,
  `Papers.«arxiv-2606.07348».not_computablePred_foClassValid_C_all`,
  `Papers.«arxiv-2606.07348».not_computablePred_MDProblem`,
  `Papers.«arxiv-2606.07348».not_computablePred_PDProblem`,
  `Papers.«arxiv-2606.07348».not_computablePred_NDProblem`: Decision problems $\mathbf{MD}$,
  $\mathbf{PD}$, $\mathbf{ND}$, the reduction $\Phi(C)$, Kalmár undecidability of first-order
  frame validity, and undecidability of $\mathbf{MD}$, $\mathbf{PD}$, $\mathbf{ND}$
  (Proposition 33).
## Source correspondence
* Section 6 (`\label{section:correspondence:general:situation}`, lines 2595–3175):
  Sections 6.1–6.4, Propositions 30–33.
-/

@[expose] public section

namespace Papers.arxiv_2606_07348

/-! ### Section 6.1: First-order formulas $\mathbf{Fo}'$, variables, sentences, and
relativization -/

/-- Countable set of first-order individual variables indexed by $\mathbb{N}$. -/
abbrev FOVar : Type := ℕ
/-- First-order formulas $\mathbf{Fo}'$ over binary predicates $R$, $=$, and $\le$:
$A ::= R(x,y) \mid x=y \mid x\le y \mid \bot \mid \neg A \mid (A \vee A) \mid \forall x\, A$. -/
inductive FOFormula : Type where
  | rel (x y : FOVar) : FOFormula
  | eq (x y : FOVar) : FOFormula
  | le (x y : FOVar) : FOFormula
  | bot : FOFormula
  | neg (C : FOFormula) : FOFormula
  | or (C D : FOFormula) : FOFormula
  | all (x : FOVar) (C : FOFormula) : FOFormula
  deriving DecidableEq, Repr
instance : Inhabited FOFormula := ⟨.bot⟩
/-- Boolean truth abbreviation $\top := \neg \bot$. -/
def FOFormula.top : FOFormula := FOFormula.bot.neg
/-- Boolean conjunction abbreviation $C \wedge D := \neg (\neg C \vee \neg D)$. -/
def FOFormula.and (C D : FOFormula) : FOFormula := (C.neg.or D.neg).neg
/-- Material implication abbreviation $C \to D := \neg C \vee D$. -/
def FOFormula.imp (C D : FOFormula) : FOFormula := C.neg.or D
/-- Material equivalence abbreviation $C \leftrightarrow D := (C \to D) \wedge (D \to C)$. -/
def FOFormula.iff (C D : FOFormula) : FOFormula := (C.imp D).and (D.imp C)
/-- Existential quantifier abbreviation $\exists x\, C := \neg \forall x\, \neg C$. -/
def FOFormula.ex (x : FOVar) (C : FOFormula) : FOFormula := (FOFormula.all x C.neg).neg
/-- Symbol-count length $\|C\|$ of a first-order formula $C \in \mathbf{Fo}'$. -/
@[simp] def FOFormula.length : FOFormula → ℕ
  | .rel _ _ => 6 | .eq _ _ | .le _ _ => 3 | .bot => 1 | .neg C => C.length + 1
  | .or C D => C.length + D.length + 3 | .all _ C => C.length + 2
/-- Every first-order formula has strictly positive symbol length $\|C\| > 0$. -/
theorem FOFormula.length_pos (C : FOFormula) : 0 < C.length := by cases C <;> simp
/-- Atomic first-order formulas are those of the form $R(x, y)$, $x = y$, or $x \le y$. -/
def FOFormula.IsAtomic : FOFormula → Prop
  | .rel _ _ | .eq _ _ | .le _ _ => True | _ => False
/-- The finite set $fiv(C)$ of individual variables occurring freely in $C \in \mathbf{Fo}'$. -/
@[simp] def FOFormula.freeVars : FOFormula → Finset FOVar
  | .rel x y | .eq x y | .le x y => {x, y} | .bot => ∅ | .neg C => C.freeVars
  | .or C D => C.freeVars ∪ D.freeVars | .all x C => C.freeVars.erase x
@[simp] theorem FOFormula.freeVars_top : FOFormula.top.freeVars = ∅ := rfl
@[simp] theorem FOFormula.freeVars_and (C D : FOFormula) :
    (C.and D).freeVars = C.freeVars ∪ D.freeVars := rfl
@[simp] theorem FOFormula.freeVars_imp (C D : FOFormula) :
    (C.imp D).freeVars = C.freeVars ∪ D.freeVars := rfl
@[simp] theorem FOFormula.freeVars_iff (C D : FOFormula) :
    (C.iff D).freeVars = (C.freeVars ∪ D.freeVars) ∪ (D.freeVars ∪ C.freeVars) := rfl
@[simp] theorem FOFormula.freeVars_ex (x : FOVar) (C : FOFormula) :
    (FOFormula.ex x C).freeVars = C.freeVars.erase x := rfl
/-- The finite set of individual variables occurring bound in $C \in \mathbf{Fo}'$. -/
@[simp] def FOFormula.boundVars : FOFormula → Finset FOVar
  | .rel _ _ | .eq _ _ | .le _ _ | .bot => ∅ | .neg C => C.boundVars
  | .or C D => C.boundVars ∪ D.boundVars | .all x C => insert x C.boundVars
@[simp] theorem FOFormula.boundVars_top : FOFormula.top.boundVars = ∅ := rfl
@[simp] theorem FOFormula.boundVars_and (C D : FOFormula) :
    (C.and D).boundVars = C.boundVars ∪ D.boundVars := rfl
@[simp] theorem FOFormula.boundVars_imp (C D : FOFormula) :
    (C.imp D).boundVars = C.boundVars ∪ D.boundVars := rfl
@[simp] theorem FOFormula.boundVars_ex (x : FOVar) (C : FOFormula) :
    (FOFormula.ex x C).boundVars = insert x C.boundVars := rfl
/-- The finite set of all individual variables (free or bound) occurring in $C \in \mathbf{Fo}'$. -/
def FOFormula.allVars (C : FOFormula) : Finset FOVar := C.freeVars ∪ C.boundVars
@[simp] theorem FOFormula.mem_allVars_iff {x : FOVar} {C : FOFormula} :
    x ∈ C.allVars ↔ x ∈ C.freeVars ∨ x ∈ C.boundVars := Finset.mem_union
/-- A first-order formula $C \in \mathbf{Fo}'$ is a sentence if $fiv(C) = \emptyset$. -/
def FOFormula.IsSentence (C : FOFormula) : Prop := C.freeVars = ∅
instance (C : FOFormula) : Decidable C.IsSentence :=
  inferInstanceAs (Decidable (C.freeVars = ∅))
@[simp] theorem FOFormula.isSentence_iff (C : FOFormula) :
    C.IsSentence ↔ C.freeVars = ∅ := Iff.rfl
/-- Subtype of first-order sentences $\{C \in \mathbf{Fo}' \mid fiv(C) = \emptyset\}$. -/
abbrev FOSentence : Type := {C : FOFormula // C.IsSentence}
/-- Relativization $(C)^x$ of a first-order formula $C \in \mathbf{Fo}'$ to the $R$-successors of a
variable $x$, replacing $\forall y\, D$ by $\forall y (R(x, y) \to (D)^x)$. -/
@[simp] def FOFormula.relativize (x : FOVar) : FOFormula → FOFormula
  | .rel y z => .rel y z | .eq y z => .eq y z | .le y z => .le y z | .bot => .bot
  | .neg C => .neg (C.relativize x)
  | .or C D => .or (C.relativize x) (D.relativize x)
  | .all y C => .all y ((FOFormula.rel x y).imp (C.relativize x))
@[simp] theorem FOFormula.relativize_top (x : FOVar) :
    FOFormula.top.relativize x = FOFormula.top := rfl
@[simp] theorem FOFormula.relativize_and (x : FOVar) (C D : FOFormula) :
    (C.and D).relativize x = (C.relativize x).and (D.relativize x) := rfl
@[simp] theorem FOFormula.relativize_imp (x : FOVar) (C D : FOFormula) :
    (C.imp D).relativize x = (C.relativize x).imp (D.relativize x) := rfl
@[simp] theorem FOFormula.relativize_iff (x : FOVar) (C D : FOFormula) :
    (C.iff D).relativize x = (C.relativize x).iff (D.relativize x) := rfl
/-- For every variable $x$ and formula $C \in \mathbf{Fo}'$, the free variables of $(C)^x$ are
contained in $\{x\} \cup fiv(C)$. -/
theorem FOFormula.freeVars_relativize_subset (x : FOVar) (C : FOFormula) :
    (C.relativize x).freeVars ⊆ insert x C.freeVars := by
  induction C with
  | rel y z | eq y z | le y z => exact Finset.subset_insert x {y, z}
  | bot => exact Finset.empty_subset _
  | neg C ih => exact ih
  | or C D ihC ihD =>
    intro u hu; simp only [relativize, freeVars, Finset.mem_union] at hu ⊢
    rcases hu with hu | hu
    · exact (Finset.mem_insert.mp (ihC hu)).elim (fun h ↦ h ▸ Finset.mem_insert_self _ _)
        (fun h ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
    · exact (Finset.mem_insert.mp (ihD hu)).elim (fun h ↦ h ▸ Finset.mem_insert_self _ _)
        (fun h ↦ Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
  | all y C ih =>
    intro u hu
    simp only [relativize, freeVars_imp, freeVars, Finset.mem_erase, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with ⟨huy, (rfl | rfl) | huC⟩
    exacts [Or.inl rfl, absurd rfl huy,
      (Finset.mem_insert.mp (ih huC)).elim Or.inl (fun h ↦ Or.inr ⟨huy, h⟩)]
/-- Shift all individual variables (free and bound) in a first-order formula $C$ by $+ k$. -/
@[simp] def FOFormula.shiftVars (k : ℕ) : FOFormula → FOFormula
  | .rel x y => .rel (x + k) (y + k) | .eq x y => .eq (x + k) (y + k)
  | .le x y => .le (x + k) (y + k) | .bot => .bot
  | .neg C => .neg (C.shiftVars k)
  | .or C D => .or (C.shiftVars k) (D.shiftVars k)
  | .all x C => .all (x + k) (C.shiftVars k)
/-- Free variables of `C.shiftVars k` belong to the shifted image of `C.freeVars`. -/
theorem FOFormula.freeVars_shiftVars_subset (k : ℕ) (C : FOFormula) :
    (C.shiftVars k).freeVars ⊆ C.freeVars.image (· + k) := by
  induction C with
  | rel x y | eq x y | le x y =>
    intro v hv; simp only [shiftVars, freeVars, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image] at hv ⊢
    rcases hv with rfl | rfl; exacts [⟨x, Or.inl rfl, rfl⟩, ⟨y, Or.inr rfl, rfl⟩]
  | bot => simp
  | neg C ih => exact ih
  | or C D ihC ihD =>
    intro v hv; simp only [shiftVars, freeVars, Finset.mem_union, Finset.mem_image] at hv ⊢
    rcases hv with hv | hv
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (ihC hv); exact ⟨u, Or.inl hu, rfl⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (ihD hv); exact ⟨u, Or.inr hu, rfl⟩
  | all x C ih =>
    intro v hv; simp only [shiftVars, freeVars, Finset.mem_erase, Finset.mem_image] at hv ⊢
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (ih hv.2)
    exact ⟨u, ⟨fun hux ↦ hv.1 (by rw [hux]), hu⟩, rfl⟩
/-- Every variable occurring freely in `C.shiftVars k` is at least `k`. -/
theorem FOFormula.le_of_mem_freeVars_shiftVars {k : ℕ} {C : FOFormula} {v : FOVar}
    (hv : v ∈ (C.shiftVars k).freeVars) : k ≤ v := by
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (C.freeVars_shiftVars_subset k hv)
  exact Nat.le_add_left k u
/-- Every bound variable occurring in `C.shiftVars k` is at least `k`. -/
theorem FOFormula.le_of_mem_boundVars_shiftVars {k : ℕ} {C : FOFormula} {v : FOVar}
    (hv : v ∈ (C.shiftVars k).boundVars) : k ≤ v := by
  induction C generalizing v with
  | rel _ _ | eq _ _ | le _ _ | bot => simp at hv
  | neg C ih => exact ih hv
  | or C D ihC ihD =>
    simp only [shiftVars, boundVars, Finset.mem_union] at hv; exact hv.elim ihC ihD
  | all x C ih =>
    simp only [shiftVars, boundVars, Finset.mem_insert] at hv
    exact hv.elim (fun h ↦ h ▸ Nat.le_add_left k x) ih
/-- No variable $v < k$ occurs (freely or bound) in `C.shiftVars k`. -/
theorem FOFormula.not_mem_ShiftVars_of_lt {k : ℕ} {v : FOVar} (hvk : v < k) (C : FOFormula) :
    v ∉ (C.shiftVars k).boundVars ∧ v ∉ (C.shiftVars k).freeVars :=
  ⟨fun h ↦ Nat.not_le_of_lt hvk (C.le_of_mem_boundVars_shiftVars h),
   fun h ↦ Nat.not_le_of_lt hvk (C.le_of_mem_freeVars_shiftVars h)⟩
/-- Shifting variables preserves sentences. -/
theorem FOFormula.IsSentence.shiftVars {C : FOFormula} (hC : C.IsSentence) (k : ℕ) :
    (C.shiftVars k).IsSentence := by
  rw [IsSentence, ← Finset.subset_empty]
  refine (C.freeVars_shiftVars_subset k).trans ?_; rw [hC, Finset.image_empty]

/-! ### Section 6.2: Satisfiability and validity of first-order formulas -/

/-- First-order satisfaction $(W, \le, R) \models C\ [v]$ of a formula $C \in \mathbf{Fo}'$ in a
frame $F = (W, \le, R)$ under an individual-variable assignment $v : \mathtt{FOVar} \to W$. -/
@[simp] def FOSatisfies (F : Frame) (v : FOVar → F.World) : FOFormula → Prop
  | .rel x y => F.rel (v x) (v y) | .eq x y => v x = v y | .le x y => F.le (v x) (v y)
  | .bot => False | .neg C => ¬ FOSatisfies F v C
  | .or C D => FOSatisfies F v C ∨ FOSatisfies F v D
  | .all x C => ∀ s : F.World, FOSatisfies F (Function.update v x s) C
@[simp] theorem foSatisfies_top (F : Frame) (v : FOVar → F.World) :
    FOSatisfies F v FOFormula.top ↔ True := by
  simp [FOFormula.top]
@[simp] theorem foSatisfies_and (F : Frame) (v : FOVar → F.World) (C D : FOFormula) :
    FOSatisfies F v (C.and D) ↔ FOSatisfies F v C ∧ FOSatisfies F v D := by
  simp [FOFormula.and, not_or]
@[simp] theorem foSatisfies_imp (F : Frame) (v : FOVar → F.World) (C D : FOFormula) :
    FOSatisfies F v (C.imp D) ↔ (FOSatisfies F v C → FOSatisfies F v D) := by
  simp [FOFormula.imp, imp_iff_not_or]
@[simp] theorem foSatisfies_iff (F : Frame) (v : FOVar → F.World) (C D : FOFormula) :
    FOSatisfies F v (C.iff D) ↔ (FOSatisfies F v C ↔ FOSatisfies F v D) := by
  simp [FOFormula.iff, iff_iff_implies_and_implies]
@[simp] theorem foSatisfies_ex (F : Frame) (v : FOVar → F.World) (x : FOVar) (C : FOFormula) :
    FOSatisfies F v (FOFormula.ex x C) ↔
      ∃ s : F.World, FOSatisfies F (Function.update v x s) C := by
  simp [FOFormula.ex]
/-- First-order satisfaction depends only on the values assigned to the free variables $fiv(C)$. -/
theorem foSatisfies_congr {F : Frame} {v₁ v₂ : FOVar → F.World} {C : FOFormula}
    (h : ∀ x ∈ C.freeVars, v₁ x = v₂ x) : FOSatisfies F v₁ C ↔ FOSatisfies F v₂ C := by
  induction C generalizing v₁ v₂ with
  | rel x y | eq x y | le x y => simp [h x (by simp), h y (by simp)]
  | bot => rfl
  | neg C ih => exact not_congr (ih h)
  | or C D ihC ihD =>
    exact or_congr (ihC fun x hx ↦ h x (Finset.mem_union_left _ hx))
      (ihD fun x hx ↦ h x (Finset.mem_union_right _ hx))
  | all x C ih =>
    refine forall_congr' fun s ↦ ih fun y hy ↦ ?_
    by_cases hyx : y = x
    · subst hyx; simp
    · simp [Function.update_of_ne hyx, h y (Finset.mem_erase.mpr ⟨hyx, hy⟩)]
/-- A first-order formula $C \in \mathbf{Fo}'$ is valid in a frame $F = (W, \le, R)$
(written $(W, \le, R) \models C$) if it is satisfied under all variable assignments in $W$. -/
def FOFrameValid (F : Frame) (C : FOFormula) : Prop := ∀ v : FOVar → F.World, FOSatisfies F v C
/-- For a sentence $C \in \mathbf{Fo}'$, satisfaction under any assignment $v$ is equivalent to
validity in the frame $F$. -/
theorem foSatisfies_iff_foFrameValid_of_isSentence {F : Frame} {C : FOFormula}
    (hC : C.IsSentence) (v : FOVar → F.World) : FOSatisfies F v C ↔ FOFrameValid F C := by
  refine ⟨fun hv w ↦ (foSatisfies_congr ?_).mp hv, fun h ↦ h v⟩
  intro x hx; rw [hC] at hx; exact (Finset.notMem_empty x hx).elim
/-- Satisfaction of a variable-shifted formula `C.shiftVars k` under `v` is equivalent to
satisfaction of `C` under `fun x ↦ v (x + k)`. -/
theorem foSatisfies_shiftVars_iff (F : Frame) (k : ℕ) (v : FOVar → F.World) (C : FOFormula) :
    FOSatisfies F v (C.shiftVars k) ↔ FOSatisfies F (fun x ↦ v (x + k)) C := by
  induction C generalizing v with
  | rel x y | eq x y | le x y | bot => rfl
  | neg C ih => exact not_congr (ih v)
  | or C D ihC ihD => exact or_congr (ihC v) (ihD v)
  | all x C ih =>
    refine forall_congr' fun s ↦ (ih (Function.update v (x + k) s)).trans
      (foSatisfies_congr fun y _ ↦ ?_)
    by_cases hyx : y = x
    · subst hyx; simp
    · simp [Function.update_of_ne (fun h ↦ hyx (Nat.add_right_cancel h)), Function.update_of_ne hyx]
/-- Frame validity is invariant under uniform variable shifting `C.shiftVars k`. -/
theorem foFrameValid_shiftVars_iff (F : Frame) (k : ℕ) (C : FOFormula) :
    FOFrameValid F (C.shiftVars k) ↔ FOFrameValid F C := by
  refine ⟨fun h w ↦ ?_, fun h v ↦ (foSatisfies_shiftVars_iff F k v C).mpr (h (fun x ↦ v (x + k)))⟩
  have hw := (foSatisfies_shiftVars_iff F k (fun n ↦ w (n - k)) C).mp (h (fun n ↦ w (n - k)))
  simpa [Nat.add_sub_cancel] using hw
/-- A first-order formula $C \in \mathbf{Fo}'$ is valid in a class of frames $\mathcal{C}$
(written $\mathcal{C} \models C$) if it is valid in every frame $F \in \mathcal{C}$. -/
def FOClassValid (K : Set Frame) (C : FOFormula) : Prop := ∀ F ∈ K, FOFrameValid F C
@[simp] theorem foClassValid_C_all_iff (C : FOFormula) :
    FOClassValid C_all C ↔ ∀ F : Frame, FOFrameValid F C :=
  ⟨fun h F ↦ h F trivial, fun h F _ ↦ h F⟩
theorem foClassValid_shiftVars_iff (K : Set Frame) (k : ℕ) (C : FOFormula) :
    FOClassValid K (C.shiftVars k) ↔ FOClassValid K C :=
  forall_congr' fun F ↦ imp_congr_right fun _ ↦ foFrameValid_shiftVars_iff F k C
/-- The class of frames $\{F \mid F \models C\}$ defined by a first-order formula $C$. -/
def foDefinedClass (C : FOFormula) : Set Frame := {F : Frame | FOFrameValid F C}
@[simp] theorem mem_foDefinedClass_iff {C : FOFormula} {F : Frame} :
    F ∈ foDefinedClass C ↔ FOFrameValid F C := Iff.rfl
/-- A class of frames $\mathcal{C}$ is elementary if there exists a first-order sentence $C$ such
that $\mathcal{C} = \{F \mid F \models C\}$. -/
def IsElementaryClass (K : Set Frame) : Prop :=
  ∃ C : FOFormula, C.IsSentence ∧ ∀ F : Frame, F ∈ K ↔ FOFrameValid F C
theorem isElementaryClass_foDefinedClass {C : FOFormula} (hC : C.IsSentence) :
    IsElementaryClass (foDefinedClass C) := ⟨C, hC, fun _ ↦ Iff.rfl⟩

/-! ### Section 6.3: Relativized reducts and the Relativization Property -/

/-- A frame $F = (W, \le, R)$ admits a relativized reduct with respect to $s \in W$ when the set
$W_s := \{t \in W \mid s R t\}$ is nonempty (since every frame must have a nonempty carrier). -/
def Frame.HasRelativizedReduct (F : Frame) (s : F.World) : Prop := ∃ t : F.World, F.rel s t
/-- For every frame $F = (W, \le, R)$, world $s \in W$, and distinct variables $x \ne y$, there
exists a relativized reduct of $F$ with respect to $s$ if and only if
$(W, \le, R) \models \exists y\, R(x, y)\ [x \mapsto s]$. -/
theorem Frame.hasRelativizedReduct_iff_foSatisfies (F : Frame) (s : F.World)
    (v : FOVar → F.World) {x y : FOVar} (hxy : x ≠ y) :
    F.HasRelativizedReduct s ↔ FOSatisfies F (Function.update v x s) (.ex y (.rel x y)) := by
  simp [Frame.HasRelativizedReduct, FOSatisfies, Function.update_of_ne hxy]
/-- The relativized reduct $(W, \le, R)_s = (W_s, \le_s, R_s)$ of a frame $F = (W, \le, R)$ with
respect to a world $s \in W$ having at least one $R$-successor (`hWs : ∃ t, F.rel s t`), obtained
by restricting $W$, $\le$, and $R$ to $W_s = \{t \in W \mid s R t\}$. -/
@[reducible] def Frame.relativizedReduct (F : Frame) (s : F.World)
    (hWs : ∃ t : F.World, F.rel s t) : Frame where
  World := {t : F.World // F.rel s t}
  nonempty := let ⟨t, ht⟩ := hWs; ⟨⟨t, ht⟩⟩
  le t₁ t₂ := F.le t₁.1 t₂.1
  rel t₁ t₂ := F.rel t₁.1 t₂.1
  le_refl t := F.le_refl t.1
  le_trans h₁ h₂ := F.le_trans h₁ h₂
@[simp] theorem Frame.relativizedReduct_le (F : Frame) (s : F.World)
    (hWs : ∃ t : F.World, F.rel s t) (t₁ t₂ : (F.relativizedReduct s hWs).World) :
    (F.relativizedReduct s hWs).le t₁ t₂ ↔ F.le t₁.1 t₂.1 := Iff.rfl
@[simp] theorem Frame.relativizedReduct_rel (F : Frame) (s : F.World)
    (hWs : ∃ t : F.World, F.rel s t) (t₁ t₂ : (F.relativizedReduct s hWs).World) :
    (F.relativizedReduct s hWs).rel t₁ t₂ ↔ F.rel t₁.1 t₂.1 := Iff.rfl
private lemma relativizedReduct_update_comm (F : Frame) (s : F.World)
    (hWs : ∃ t : F.World, F.rel s t) (v : FOVar → (F.relativizedReduct s hWs).World)
    {x y : FOVar} (hxy : x ≠ y) (u : F.World) (hu : F.rel s u) :
    Function.update (Function.update (fun z ↦ (v z).1) x s) y u =
      Function.update (fun z ↦ (Function.update v y ⟨u, hu⟩ z).1) x s := by
  ext z; by_cases hzy : z = y
  · subst hzy; simp [Function.update_of_ne hxy.symm]
  · by_cases hzx : z = x
    · subst hzx; simp [Function.update_of_ne hxy]
    · simp [Function.update_of_ne hzy, Function.update_of_ne hzx]
/-- **Relativization Property (formula version)**: If $(W', \le', R')$ is the relativized reduct of
$F = (W, \le, R)$ with respect to $s \in W$, and $x$ does not occur in $C \in \mathbf{Fo}'$, then
for any assignment $v : \mathtt{FOVar} \to W'$, $(C)^x$ holds in $F$ when $x$ is interpreted by $s$
and all other variables $y$ are interpreted by $(v\ y).1$ if and only if $C$ holds in
$(W', \le', R')$ under $v$. -/
theorem foSatisfies_relativize_iff (F : Frame) (s : F.World) (hWs : ∃ t : F.World, F.rel s t)
    {C : FOFormula} {x : FOVar} (hx : x ∉ C.boundVars ∧ x ∉ C.freeVars)
    (v : FOVar → (F.relativizedReduct s hWs).World) :
    FOSatisfies F (Function.update (fun y ↦ (v y).1) x s) (C.relativize x) ↔
      FOSatisfies (F.relativizedReduct s hWs) v C := by
  induction C generalizing v with
  | rel y z | le y z =>
    simp only [FOFormula.boundVars, FOFormula.freeVars, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hx
    simp [FOFormula.relativize, FOSatisfies, Function.update_of_ne (Ne.symm hx.2.1),
      Function.update_of_ne (Ne.symm hx.2.2)]
  | eq y z =>
    simp only [FOFormula.boundVars, FOFormula.freeVars, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hx
    simp only [FOFormula.relativize, FOSatisfies, Function.update_of_ne (Ne.symm hx.2.1),
      Function.update_of_ne (Ne.symm hx.2.2)]
    exact Subtype.ext_iff.symm
  | bot => rfl
  | neg C ih => exact not_congr (ih hx v)
  | or C D ihC ihD =>
    simp only [FOFormula.boundVars, FOFormula.freeVars, Finset.mem_union, not_or] at hx
    exact or_congr (ihC ⟨hx.1.1, hx.2.1⟩ v) (ihD ⟨hx.1.2, hx.2.2⟩ v)
  | all y C ih =>
    rcases hx with ⟨hxb, hxf⟩
    simp only [FOFormula.boundVars, Finset.mem_insert, not_or] at hxb
    simp only [FOFormula.freeVars, Finset.mem_erase, not_and] at hxf
    have hxy : x ≠ y := hxb.1
    simp only [FOFormula.relativize, FOSatisfies, foSatisfies_imp]
    refine ⟨fun h u ↦ ?_, fun h u hu ↦ ?_⟩
    · have hu := h u.1 (by simp [Function.update_of_ne hxy, u.2])
      rw [relativizedReduct_update_comm F s hWs v hxy u.1 u.2] at hu
      exact (ih ⟨hxb.2, hxf hxy⟩ (Function.update v y u)).mp hu
    · simp only [Function.update_of_ne hxy, Function.update_self] at hu
      rw [relativizedReduct_update_comm F s hWs v hxy u hu]
      exact (ih ⟨hxb.2, hxf hxy⟩ (Function.update v y ⟨u, hu⟩)).mpr (h ⟨u, hu⟩)
/-- **Relativization Property (sentence version)**: For any frame $F = (W, \le, R)$, world $s \in W$
with $W_s \ne \emptyset$, sentence $C \in \mathbf{Fo}'$ in which $x$ does not occur, and assignment
$v : \mathtt{FOVar} \to W$,
$(W, \le, R) \models (C)^x\ [x \mapsto s] \iff (W, \le, R)_s \models C$. -/
theorem foSatisfies_relativize_iff_foFrameValid_relativizedReduct
    (F : Frame) (s : F.World) (hWs : ∃ t : F.World, F.rel s t)
    {C : FOFormula} (hC : C.IsSentence) {x : FOVar} (hx : x ∉ C.boundVars ∧ x ∉ C.freeVars)
    (v : FOVar → F.World) :
    FOSatisfies F (Function.update v x s) (C.relativize x) ↔
      FOFrameValid (F.relativizedReduct s hWs) C := by
  let v₀ : FOVar → (F.relativizedReduct s hWs).World := fun _ ↦ ⟨hWs.choose, hWs.choose_spec⟩
  have hcongr : FOSatisfies F (Function.update v x s) (C.relativize x) ↔
      FOSatisfies F (Function.update (fun y ↦ (v₀ y).1) x s) (C.relativize x) := by
    refine foSatisfies_congr fun y hy ↦ ?_
    have hy' := C.freeVars_relativize_subset x hy
    rw [hC] at hy'; simp only [Finset.insert_empty, Finset.mem_singleton] at hy'
    subst hy'; simp
  rw [hcongr, foSatisfies_relativize_iff F s hWs hx v₀,
    foSatisfies_iff_foFrameValid_of_isSentence hC v₀]

/-! ### Section 6.4: Modal, positive, and negative definability with respect to
$\mathcal{C}_{\mathbf{all}}$ -/

/-- Modal definability problem $\mathbf{MD}$: whether the elementary class of frames defined by $C$
is modally definable with respect to $\mathcal{C}_{\mathbf{all}}$ (Section 5.1). -/
def MDProblem (C : FOFormula) : Prop :=
  IsModallyDefinableWRT (foDefinedClass C) C_all
/-- Positive definability problem $\mathbf{PD}$: whether the elementary class of frames defined by
$C$ is positively definable with respect to $\mathcal{C}_{\mathbf{all}}$ (Section 5.1). -/
def PDProblem (C : FOFormula) : Prop :=
  IsPositivelyDefinableWRT (foDefinedClass C) C_all
/-- Negative definability problem $\mathbf{ND}$: whether the elementary class of frames defined by
$C$ is negatively definable with respect to $\mathcal{C}_{\mathbf{all}}$ (Section 5.1). -/
def NDProblem (C : FOFormula) : Prop :=
  IsNegativelyDefinableWRT (foDefinedClass C) C_all
/-- Positive definability of an elementary class implies modal definability. -/
theorem PDProblem.mdProblem {C : FOFormula} (h : PDProblem C) : MDProblem C :=
  h.isModallyDefinableWRT
/-- Negative definability of an elementary class implies modal definability. -/
theorem NDProblem.mdProblem {C : FOFormula} (h : NDProblem C) : MDProblem C :=
  h.isModallyDefinableWRT
/-- The empty class of frames is positively definable with respect to $\mathcal{C}_{\mathbf{all}}$
(witnessed by $(-, \top)$ or $(+, \bot)$). -/
theorem isPositivelyDefinableWRT_empty_C_all : IsPositivelyDefinableWRT ∅ C_all :=
  ⟨(.neg, .top), (isPositiveDefWRT_C_all_iff ∅ (.neg, .top)).mpr fun F ↦ by simp⟩
/-- The empty class of frames is negatively definable with respect to $\mathcal{C}_{\mathbf{all}}$
(witnessed by $(+, \top)$). -/
theorem isNegativelyDefinableWRT_empty_C_all : IsNegativelyDefinableWRT ∅ C_all :=
  ⟨[(.pos, .top)], Or.inl fun F _ ↦ by simp⟩
/-- Formula $B_1(y) := \forall z (\neg R(y, z) \wedge \neg R(z, y))$ asserting that $y$ is
$R$-isolated. -/
def foB1 (y z : FOVar) : FOFormula :=
  FOFormula.all z ((FOFormula.neg (.rel y z)).and (FOFormula.neg (.rel z y)))
/-- Sentence $B_2 := \forall y' \forall y'' (B_1(y') \wedge B_1(y'') \to y' = y'')$ asserting that
at most one world is $R$-isolated. -/
def foB2 (y₁ y₂ z : FOVar) : FOFormula :=
  FOFormula.all y₁ (FOFormula.all y₂ (((foB1 y₁ z).and (foB1 y₂ z)).imp (.eq y₁ y₂)))
/-- Unshifted reduction formula
$\Phi_0(C) := \exists x (\exists y\, R(x, y) \wedge \neg (C)^x) \wedge \exists y\, B_1(y) \wedge
B_2$ with fixed bound variables $x = 0, y = 1, z = 2, y'' = 3$. -/
def phiReductionRaw (C : FOFormula) : FOFormula :=
  (FOFormula.ex 0 ((FOFormula.ex 1 (.rel 0 1)).and (FOFormula.neg (C.relativize 0)))).and
    ((FOFormula.ex 1 (foB1 1 2)).and (foB2 1 3 2))
/-- The reduction formula $\Phi(C) := \Phi_0(\mathtt{shiftVars}\ 1\ C)$, shifting the variables of
$C$ by $1$ so that $x = 0$ never occurs in the relativized subformula. -/
def phiReduction (C : FOFormula) : FOFormula := phiReductionRaw (C.shiftVars 1)
/-- If $C$ is a sentence, then $\Phi_0(C)$ is a sentence. -/
theorem isSentence_phiReductionRaw {C : FOFormula} (hC : C.IsSentence) :
    (phiReductionRaw C).IsSentence := by
  have hrel : (C.relativize 0).freeVars ⊆ {0} := by
    have h := C.freeVars_relativize_subset 0; rwa [hC, Finset.insert_empty] at h
  have h1 : ((FOFormula.ex 1 (.rel 0 1)).and
      (FOFormula.neg (C.relativize 0))).freeVars.erase 0 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
    simp only [FOFormula.freeVars_and, FOFormula.freeVars_ex, FOFormula.freeVars,
      Finset.mem_erase, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with ⟨hu0, ⟨hu1, rfl | rfl⟩ | huC⟩
    exacts [hu0 rfl, hu1 rfl, hu0 (Finset.mem_singleton.mp (hrel huC))]
  have h2 : (foB1 1 2).freeVars.erase 1 = ∅ := by decide
  have h3 : (foB2 1 3 2).freeVars = ∅ := by decide
  change ((FOFormula.ex 1 (.rel 0 1)).and (FOFormula.neg (C.relativize 0))).freeVars.erase 0 ∪
    ((foB1 1 2).freeVars.erase 1 ∪ (foB2 1 3 2).freeVars) = ∅
  rw [h1, h2, h3]; rfl
/-- If $C$ is a sentence, then $\Phi(C)$ is a sentence. -/
theorem isSentence_phiReduction {C : FOFormula} (hC : C.IsSentence) :
    (phiReduction C).IsSentence := isSentence_phiReductionRaw (hC.shiftVars 1)
/-- Satisfaction of $\Phi_0(C)$ in a frame $F = (W, \le, R)$ when $0$ does not occur in the
sentence $C$. -/
theorem foFrameValid_phiReductionRaw_iff (F : Frame) {C : FOFormula} (hC : C.IsSentence)
    (h0 : 0 ∉ C.boundVars ∧ 0 ∉ C.freeVars) :
    FOFrameValid F (phiReductionRaw C) ↔
      (∃ (s : F.World) (hWs : ∃ t : F.World, F.rel s t),
        ¬ FOFrameValid (F.relativizedReduct s hWs) C) ∧
      (∃ y : F.World, ∀ z : F.World, ¬ F.rel y z ∧ ¬ F.rel z y) ∧
      (∀ y₁ y₂ : F.World,
        (∀ z : F.World, ¬ F.rel y₁ z ∧ ¬ F.rel z y₁) →
        (∀ z : F.World, ¬ F.rel y₂ z ∧ ¬ F.rel z y₂) → y₁ = y₂) := by
  obtain ⟨w₀⟩ := F.nonempty
  let v₀ : FOVar → F.World := fun _ ↦ w₀
  rw [← foSatisfies_iff_foFrameValid_of_isSentence (isSentence_phiReductionRaw hC) v₀]
  have hB1 : ∀ (v : FOVar → F.World) (y : FOVar), y ≠ 2 →
      (FOSatisfies F v (foB1 y 2) ↔ ∀ z : F.World, ¬ F.rel (v y) z ∧ ¬ F.rel z (v y)) :=
    fun v y hy2 ↦ by simp [foB1, FOSatisfies, Function.update_of_ne hy2]
  have hexB1 : FOSatisfies F v₀ (FOFormula.ex 1 (foB1 1 2)) ↔
      ∃ y : F.World, ∀ z : F.World, ¬ F.rel y z ∧ ¬ F.rel z y := by
    simp only [foSatisfies_ex]
    refine exists_congr fun y ↦ ?_; rw [hB1 (Function.update v₀ 1 y) 1 (by decide)]; simp
  have hB2 : FOSatisfies F v₀ (foB2 1 3 2) ↔
      ∀ y₁ y₂ : F.World, (∀ z : F.World, ¬ F.rel y₁ z ∧ ¬ F.rel z y₁) →
        (∀ z : F.World, ¬ F.rel y₂ z ∧ ¬ F.rel z y₂) → y₁ = y₂ := by
    simp only [foB2, FOSatisfies, foSatisfies_imp, foSatisfies_and, and_imp]
    refine forall_congr' fun y₁ ↦ forall_congr' fun y₂ ↦ ?_
    let v₂ := Function.update (Function.update v₀ 1 y₁) 3 y₂
    have h1 : FOSatisfies F v₂ (foB1 1 2) ↔ ∀ z : F.World, ¬ F.rel y₁ z ∧ ¬ F.rel z y₁ := by
      rw [hB1 v₂ 1 (by decide)]; simp [v₂]
    have h2 : FOSatisfies F v₂ (foB1 3 2) ↔ ∀ z : F.World, ¬ F.rel y₂ z ∧ ¬ F.rel z y₂ := by
      rw [hB1 v₂ 3 (by decide)]; simp [v₂]
    have h3 : v₂ 1 = v₂ 3 ↔ y₁ = y₂ := by simp [v₂]
    rw [h1, h2, h3]
  have hexC : FOSatisfies F v₀
      (FOFormula.ex 0 ((FOFormula.ex 1 (.rel 0 1)).and (FOFormula.neg (C.relativize 0)))) ↔
      ∃ (s : F.World) (hWs : ∃ t : F.World, F.rel s t),
        ¬ FOFrameValid (F.relativizedReduct s hWs) C := by
    simp only [foSatisfies_ex, foSatisfies_and, FOSatisfies]
    refine exists_congr fun s ↦ ?_
    have hrel : (∃ t : F.World, F.rel (Function.update (Function.update v₀ 0 s) 1 t 0)
        (Function.update (Function.update v₀ 0 s) 1 t 1)) ↔ ∃ t : F.World, F.rel s t := by simp
    rw [hrel]
    exact ⟨fun ⟨hWs, hnot⟩ ↦ ⟨hWs, fun hV ↦ hnot
        ((foSatisfies_relativize_iff_foFrameValid_relativizedReduct F s hWs hC h0 v₀).mpr hV)⟩,
      fun ⟨hWs, hnot⟩ ↦ ⟨hWs, fun hS ↦ hnot
        ((foSatisfies_relativize_iff_foFrameValid_relativizedReduct F s hWs hC h0 v₀).mp hS)⟩⟩
  simp only [phiReductionRaw, foSatisfies_and, hexC, hexB1, hB2]

/-! #### Auxiliary frames $(W', \le', R')$ and $(W'', \le'', R'')$ for Proposition 32 -/

/-- Carrier $W' = W \cup \{s', t'\}$ of the first extension frame $F'$. -/
inductive ExtWorld1 (W : Type) : Type where
  | old (w : W) | s' | t'
  deriving DecidableEq
/-- Carrier $W'' = W \cup \{s', t', t''\}$ of the second extension frame $F''$. -/
inductive ExtWorld2 (W : Type) : Type where
  | old (w : W) | s' | t' | t''
  deriving DecidableEq
/-- Preorder $\le' = \le \cup \{(s', s'), (t', t')\}$ on `ExtWorld1 F.World`. -/
def extLe1 (F : Frame) : ExtWorld1 F.World → ExtWorld1 F.World → Prop
  | .old w₁, .old w₂ => F.le w₁ w₂ | .s', .s' | .t', .t' => True | _, _ => False
/-- Accessibility relation $R' = R \cup (\{s'\} \times W)$ on `ExtWorld1 F.World`. -/
def extRel1 (F : Frame) : ExtWorld1 F.World → ExtWorld1 F.World → Prop
  | .old w₁, .old w₂ => F.rel w₁ w₂ | .s', .old _ => True | _, _ => False
/-- First extension frame $F' = (W', \le', R')$ with $W' = W \cup \{s', t'\}$. -/
@[reducible] def extFrame1 (F : Frame) : Frame where
  World := ExtWorld1 F.World
  nonempty := ⟨.s'⟩
  le := extLe1 F
  rel := extRel1 F
  le_refl | .old w => F.le_refl w | .s' | .t' => trivial
  le_trans {a b c} h₁ h₂ := by
    cases a <;> cases b <;> cases c <;> try contradiction
    exacts [F.le_trans h₁ h₂, trivial, trivial]
/-- Preorder $\le'' = \le \cup \{(s', s'), (t', t'), (t'', t'')\}$ on `ExtWorld2 F.World`. -/
def extLe2 (F : Frame) : ExtWorld2 F.World → ExtWorld2 F.World → Prop
  | .old w₁, .old w₂ => F.le w₁ w₂ | .s', .s' | .t', .t' | .t'', .t'' => True | _, _ => False
/-- Accessibility relation $R'' = R \cup (\{s'\} \times W)$ on `ExtWorld2 F.World`. -/
def extRel2 (F : Frame) : ExtWorld2 F.World → ExtWorld2 F.World → Prop
  | .old w₁, .old w₂ => F.rel w₁ w₂ | .s', .old _ => True | _, _ => False
/-- Second extension frame $F'' = (W'', \le'', R'')$ with $W'' = W \cup \{s', t', t''\}$. -/
@[reducible] def extFrame2 (F : Frame) : Frame where
  World := ExtWorld2 F.World
  nonempty := ⟨.s'⟩
  le := extLe2 F
  rel := extRel2 F
  le_refl | .old w => F.le_refl w | .s' | .t' | .t'' => trivial
  le_trans {a b c} h₁ h₂ := by
    cases a <;> cases b <;> cases c <;> try contradiction
    exacts [F.le_trans h₁ h₂, trivial, trivial, trivial]
private lemma extFrame1_hasRelativizedReduct_s' (F : Frame) :
    ∃ u : (extFrame1 F).World, (extFrame1 F).rel .s' u :=
  let ⟨w₀⟩ := F.nonempty; ⟨.old w₀, trivial⟩
private lemma extFrame1_isolated_iff (F : Frame) (y : (extFrame1 F).World) :
    (∀ z : (extFrame1 F).World, ¬ (extFrame1 F).rel y z ∧ ¬ (extFrame1 F).rel z y) ↔ y = .t' := by
  refine ⟨fun hy ↦ ?_, by rintro rfl z; cases z <;> exact ⟨fun h ↦ h, fun h ↦ h⟩⟩
  cases y with
  | old _ => exact False.elim ((hy .s').2 trivial)
  | s' => obtain ⟨w₀⟩ := F.nonempty; exact False.elim ((hy (.old w₀)).1 trivial)
  | t' => rfl
private abbrev ext1Reduct (F : Frame) : Frame :=
  (extFrame1 F).relativizedReduct ExtWorld1.s' (extFrame1_hasRelativizedReduct_s' F)
private abbrev toExt1ReductWorld (F : Frame) (w : F.World) : (ext1Reduct F).World :=
  ⟨ExtWorld1.old w, trivial⟩
private lemma update_toExt1ReductWorld (F : Frame) (v : FOVar → F.World) (x : FOVar)
    (w : F.World) (hu : (extFrame1 F).rel ExtWorld1.s' (ExtWorld1.old w)) :
    Function.update (fun y ↦ toExt1ReductWorld F (v y)) x ⟨ExtWorld1.old w, hu⟩ =
      fun y ↦ toExt1ReductWorld F (Function.update v x w y) := by
  ext y; by_cases hyx : y = x
  · subst hyx; rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hyx, Function.update_of_ne hyx]
private lemma foSatisfies_relativizedReduct_extFrame1_iff (F : Frame)
    (v : FOVar → F.World) (C : FOFormula) :
    FOSatisfies (ext1Reduct F) (fun x ↦ toExt1ReductWorld F (v x)) C ↔ FOSatisfies F v C := by
  induction C generalizing v with
  | rel x y | le x y | bot => rfl
  | eq x y =>
    change (⟨ExtWorld1.old (v x), trivial⟩ : (ext1Reduct F).World) =
      ⟨ExtWorld1.old (v y), trivial⟩ ↔ v x = v y
    exact ⟨fun h ↦ by injection h with h'; injection h', fun h ↦ by rw [h]⟩
  | neg C ih => exact not_congr (ih v)
  | or C D ihC ihD => exact or_congr (ihC v) (ihD v)
  | all x C ih =>
    simp only [FOSatisfies]; refine ⟨fun h w ↦ ?_, fun h u ↦ ?_⟩
    · have hw := h (toExt1ReductWorld F w)
      rw [update_toExt1ReductWorld F v x w trivial] at hw; exact (ih (Function.update v x w)).mp hw
    · rcases u with ⟨_ | _ | _, hu⟩
      · rw [update_toExt1ReductWorld F v x _ hu]; exact (ih (Function.update v x _)).mpr (h _)
      · exact False.elim hu
      · exact False.elim hu
private lemma foFrameValid_relativizedReduct_extFrame1_iff (F : Frame) (C : FOFormula) :
    FOFrameValid (ext1Reduct F) C ↔ FOFrameValid F C := by
  refine ⟨fun h v ↦ (foSatisfies_relativizedReduct_extFrame1_iff F v C).mp
      (h fun x ↦ toExt1ReductWorld F (v x)), fun h u ↦ ?_⟩
  let v : FOVar → F.World := fun x ↦ match u x with
    | ⟨.old w, _⟩ => w | ⟨.s', hu⟩ | ⟨.t', hu⟩ => False.elim hu
  have hu_eq : u = fun x ↦ toExt1ReductWorld F (v x) := by
    ext x; rcases hx : u x with ⟨_ | _ | _, hu⟩
    exacts [by dsimp [toExt1ReductWorld, v]; rw [hx], False.elim hu, False.elim hu]
  rw [hu_eq]; exact (foSatisfies_relativizedReduct_extFrame1_iff F v C).mpr (h v)
private lemma foFrameValid_extFrame1_phiReductionRaw {F : Frame} {C : FOFormula}
    (hC : C.IsSentence) (h0 : 0 ∉ C.boundVars ∧ 0 ∉ C.freeVars) (hnot : ¬ FOFrameValid F C) :
    FOFrameValid (extFrame1 F) (phiReductionRaw C) := by
  rw [foFrameValid_phiReductionRaw_iff (extFrame1 F) hC h0]
  refine ⟨⟨.s', extFrame1_hasRelativizedReduct_s' F, ?_⟩,
    ⟨.t', (extFrame1_isolated_iff F .t').mpr rfl⟩, fun y₁ y₂ hy₁ hy₂ ↦ ?_⟩
  · rwa [foFrameValid_relativizedReduct_extFrame1_iff]
  · rw [(extFrame1_isolated_iff F y₁).mp hy₁, (extFrame1_isolated_iff F y₂).mp hy₂]
private lemma not_foFrameValid_extFrame2_phiReductionRaw (F : Frame) {C : FOFormula}
    (hC : C.IsSentence) (h0 : 0 ∉ C.boundVars ∧ 0 ∉ C.freeVars) :
    ¬ FOFrameValid (extFrame2 F) (phiReductionRaw C) := by
  rw [foFrameValid_phiReductionRaw_iff (extFrame2 F) hC h0]; rintro ⟨_, _, hB2⟩
  have ht1 : ∀ z : (extFrame2 F).World, ¬ (extFrame2 F).rel .t' z ∧ ¬ (extFrame2 F).rel z .t' :=
    fun z ↦ by cases z <;> exact ⟨fun h ↦ h, fun h ↦ h⟩
  have ht2 : ∀ z : (extFrame2 F).World, ¬ (extFrame2 F).rel .t'' z ∧ ¬ (extFrame2 F).rel z .t'' :=
    fun z ↦ by cases z <;> exact ⟨fun h ↦ h, fun h ↦ h⟩
  have heq : (ExtWorld2.t' : ExtWorld2 F.World) = ExtWorld2.t'' := hB2 .t' .t'' ht1 ht2
  nomatch heq

/-! #### Equivalence of modal validity between $F'$ and $F''$ (Claim in Proposition 32) -/

private structure IsPMorphism (F₁ F₂ : Frame) (f : F₁.World → F₂.World) : Prop where
  le_map : ∀ {x y : F₁.World}, F₁.le x y → F₂.le (f x) (f y)
  rel_map : ∀ {x y : F₁.World}, F₁.rel x y → F₂.rel (f x) (f y)
  le_forth : ∀ (x : F₁.World) {y' : F₂.World}, F₂.le (f x) y' →
    ∃ y : F₁.World, F₁.le x y ∧ f y = y'
  le_back : ∀ (x : F₁.World) {y' : F₂.World}, F₂.le y' (f x) →
    ∃ y : F₁.World, F₁.le y x ∧ f y = y'
  rel_forth : ∀ (x : F₁.World) {y' : F₂.World}, F₂.rel (f x) y' →
    ∃ y : F₁.World, F₁.rel x y ∧ f y = y'
private def pullbackValuation {F₁ F₂ : Frame} {f : F₁.World → F₂.World}
    (hf : IsPMorphism F₁ F₂ f) (V₂ : Valuation F₂) : Valuation F₁ where
  val p := {x | f x ∈ V₂.val p}
  isLeClosed p {_ _} hx hle := V₂.isLeClosed p hx (hf.le_map hle)
private lemma satisfies_pullbackValuation_iff {F₁ F₂ : Frame} {f : F₁.World → F₂.World}
    (hf : IsPMorphism F₁ F₂ f) (V₂ : Valuation F₂) (x : F₁.World) (A : Formula) :
    Satisfies ⟨F₁, pullbackValuation hf V₂⟩ x A ↔ Satisfies ⟨F₂, V₂⟩ (f x) A := by
  induction A generalizing x with
  | var p | top | bot => rfl
  | or A B ihA ihB => exact or_congr (ihA x) (ihB x)
  | and A B ihA ihB => exact and_congr (ihA x) (ihB x)
  | imp A B ihA ihB =>
    rw [satisfies_imp_iff, satisfies_imp_iff]
    refine ⟨fun h y' hle hy'A ↦ ?_, fun h y hxy hyA ↦ (ihB y).mpr
      (h (f y) (hf.le_map hxy) ((ihA y).mp hyA))⟩
    obtain ⟨y, hxy, rfl⟩ := hf.le_forth x hle; exact (ihB y).mp (h y hxy ((ihA y).mpr hy'A))
  | coimp A B ihA ihB =>
    refine ⟨fun ⟨y, hyx, hnyA, hyB⟩ ↦ ⟨f y, hf.le_map hyx, (ihA y).not.mp hnyA, (ihB y).mp hyB⟩,
      fun ⟨y', hy', hny'A, hy'B⟩ ↦ ?_⟩
    obtain ⟨y, hyx, rfl⟩ := hf.le_back x hy'
    exact ⟨y, hyx, (ihA y).not.mpr hny'A, (ihB y).mpr hy'B⟩
  | dia A ih =>
    refine ⟨fun ⟨y, hyx, z, hyz, hzA⟩ ↦ ⟨f y, hf.le_map hyx, f z, hf.rel_map hyz, (ih z).mp hzA⟩,
      fun ⟨y', hy', z', hy'z', hz'A⟩ ↦ ?_⟩
    obtain ⟨y, hyx, rfl⟩ := hf.le_back x hy'; obtain ⟨z, hyz, rfl⟩ := hf.rel_forth y hy'z'
    exact ⟨y, hyx, z, hyz, (ih z).mpr hz'A⟩
  | box A ih =>
    refine ⟨fun h y' hxy' z' hy'z' ↦ ?_,
      fun h y hxy z hyz ↦ (ih z).mpr (h (f y) (hf.le_map hxy) (f z) (hf.rel_map hyz))⟩
    obtain ⟨y, hxy, rfl⟩ := hf.le_forth x hxy'; obtain ⟨z, hyz, rfl⟩ := hf.rel_forth y hy'z'
    exact (ih z).mp (h y hxy z hyz)
  | bdia A ih =>
    refine ⟨fun h y' hxy' ↦ ?_, fun h y hxy ↦ ?_⟩
    · obtain ⟨y, hxy, rfl⟩ := hf.le_forth x hxy'; obtain ⟨z, hyz, hzA⟩ := h y hxy
      exact ⟨f z, hf.rel_map hyz, (ih z).mp hzA⟩
    · obtain ⟨z', hyz', hz'A⟩ := h (f y) (hf.le_map hxy)
      obtain ⟨z, hyz, rfl⟩ := hf.rel_forth y hyz'; exact ⟨z, hyz, (ih z).mpr hz'A⟩
  | bbox A ih =>
    refine ⟨fun ⟨y, hyx, hy⟩ ↦ ⟨f y, hf.le_map hyx, fun z' hyz' ↦ ?_⟩,
      fun ⟨y', hy', hy'rel⟩ ↦ ?_⟩
    · obtain ⟨z, hyz, rfl⟩ := hf.rel_forth y hyz'; exact (ih z).mp (hy z hyz)
    · obtain ⟨y, hyx, rfl⟩ := hf.le_back x hy'
      exact ⟨y, hyx, fun z hyz ↦ (ih z).mpr (hy'rel (f z) (hf.rel_map hyz))⟩
private lemma satisfiesSigned_pullbackValuation_iff {F₁ F₂ : Frame} {f : F₁.World → F₂.World}
    (hf : IsPMorphism F₁ F₂ f) (V₂ : Valuation F₂) (x : F₁.World) (φ : SignedFormula) :
    SatisfiesSigned ⟨F₁, pullbackValuation hf V₂⟩ x φ ↔ SatisfiesSigned ⟨F₂, V₂⟩ (f x) φ := by
  rcases φ with ⟨_ | _, A⟩
  · exact satisfies_pullbackValuation_iff hf V₂ x A
  · exact (satisfies_pullbackValuation_iff hf V₂ x A).not
private def projExt2To1 {W : Type} : ExtWorld2 W → ExtWorld1 W
  | .old w => .old w | .s' => .s' | .t' | .t'' => .t'
private def injExt1To2 (b : Bool) {W : Type} : ExtWorld1 W → ExtWorld2 W
  | .old w => .old w | .s' => .s' | .t' => if b then .t'' else .t'
private lemma isPMorphism_projExt2To1 (F : Frame) :
    IsPMorphism (extFrame2 F) (extFrame1 F) projExt2To1 where
  le_map {x y} h := by cases x <;> cases y <;> first | exact h | exact False.elim h
  rel_map {x y} h := by cases x <;> cases y <;> exact h
  le_forth x {y'} h := by
    cases x <;> cases y' <;> try contradiction
    exacts [⟨.old _, h, rfl⟩, ⟨.s', trivial, rfl⟩, ⟨.t', trivial, rfl⟩, ⟨.t'', trivial, rfl⟩]
  le_back x {y'} h := by
    cases x <;> cases y' <;> try contradiction
    exacts [⟨.old _, h, rfl⟩, ⟨.s', trivial, rfl⟩, ⟨.t', trivial, rfl⟩, ⟨.t'', trivial, rfl⟩]
  rel_forth x {y'} h := by
    cases x <;> cases y' <;> try contradiction
    exacts [⟨.old _, h, rfl⟩, ⟨.old _, trivial, rfl⟩]
private lemma isPMorphism_injExt1To2 (F : Frame) (b : Bool) :
    IsPMorphism (extFrame1 F) (extFrame2 F) (injExt1To2 b) where
  le_map {x y} h := by cases b <;> cases x <;> cases y <;> exact h
  rel_map {x y} h := by cases b <;> cases x <;> cases y <;> exact h
  le_forth x {y'} h := by
    cases b <;> cases x <;> cases y' <;> try contradiction
    exacts [⟨.old _, h, rfl⟩, ⟨.s', trivial, rfl⟩, ⟨.t', trivial, rfl⟩,
      ⟨.old _, h, rfl⟩, ⟨.s', trivial, rfl⟩, ⟨.t', trivial, rfl⟩]
  le_back x {y'} h := by
    cases b <;> cases x <;> cases y' <;> try contradiction
    exacts [⟨.old _, h, rfl⟩, ⟨.s', trivial, rfl⟩, ⟨.t', trivial, rfl⟩,
      ⟨.old _, h, rfl⟩, ⟨.s', trivial, rfl⟩, ⟨.t', trivial, rfl⟩]
  rel_forth x {y'} h := by
    cases b <;> cases x <;> cases y' <;> try contradiction
    exacts [⟨.old _, h, rfl⟩, ⟨.old _, trivial, rfl⟩, ⟨.old _, h, rfl⟩, ⟨.old _, trivial, rfl⟩]
/-- For every signed modal formula $(\gamma, A) \in \mathbf{SFo}$,
$(W', \le', R') \models (\gamma, A) \iff (W'', \le'', R'') \models (\gamma, A)$. -/
theorem frameValid_extFrame1_iff_extFrame2 (F : Frame) (φ : SignedFormula) :
    FrameValid (extFrame1 F) φ ↔ FrameValid (extFrame2 F) φ := by
  have hL := isPMorphism_injExt1To2 F false; have hR := isPMorphism_injExt1To2 F true
  have hP := isPMorphism_projExt2To1 F
  refine ⟨fun h1 V2 u ↦ ?_, fun h2 V1 x ↦ ?_⟩
  · cases u with
    | old w => exact (satisfiesSigned_pullbackValuation_iff hL V2 (.old w) φ).mp (h1 _ (.old w))
    | s' => exact (satisfiesSigned_pullbackValuation_iff hL V2 .s' φ).mp (h1 _ .s')
    | t' => exact (satisfiesSigned_pullbackValuation_iff hL V2 .t' φ).mp (h1 _ .t')
    | t'' => exact (satisfiesSigned_pullbackValuation_iff hR V2 .t' φ).mp (h1 _ .t')
  · have hx := (satisfiesSigned_pullbackValuation_iff hP V1 (injExt1To2 false x) φ).mp (h2 _ _)
    have hproj : projExt2To1 (injExt1To2 false x) = x := by cases x <;> rfl
    rwa [hproj] at hx
/-- If a first-order sentence $C$ (with $0$ not occurring in $C$) is valid in
$\mathcal{C}_{\mathbf{all}}$, then the class of frames defined by $\Phi_0(C)$ is empty. -/
theorem foDefinedClass_phiReductionRaw_eq_empty_of_foClassValid {C : FOFormula}
    (hC : C.IsSentence) (h0 : 0 ∉ C.boundVars ∧ 0 ∉ C.freeVars)
    (hvalid : FOClassValid C_all C) : foDefinedClass (phiReductionRaw C) = ∅ := by
  ext F; simp only [mem_foDefinedClass_iff, Set.mem_empty_iff_false, iff_false]
  rw [foFrameValid_phiReductionRaw_iff F hC h0]
  rintro ⟨⟨s, hWs, hnot⟩, _, _⟩; exact hnot (hvalid (F.relativizedReduct s hWs) trivial)
/-- If a first-order sentence $C$ is valid in $\mathcal{C}_{\mathbf{all}}$, then the class of
frames defined by $\Phi(C)$ is empty. -/
theorem foDefinedClass_phiReduction_eq_empty_of_foClassValid {C : FOFormula}
    (hC : C.IsSentence) (hvalid : FOClassValid C_all C) : foDefinedClass (phiReduction C) = ∅ :=
  foDefinedClass_phiReductionRaw_eq_empty_of_foClassValid (hC.shiftVars 1)
    (C.not_mem_ShiftVars_of_lt Nat.zero_lt_one)
    ((foClassValid_shiftVars_iff C_all 1 C).mpr hvalid)
/-- If $C$ is not valid in $\mathcal{C}_{\mathbf{all}}$, then the elementary class defined by
$\Phi(C)$ is not modally definable with respect to $\mathcal{C}_{\mathbf{all}}$. -/
theorem not_mdProblem_phiReduction_of_not_foClassValid {C : FOFormula} (hC : C.IsSentence)
    (hnotValid : ¬ FOClassValid C_all C) : ¬ MDProblem (phiReduction C) := by
  have hC' : (C.shiftVars 1).IsSentence := hC.shiftVars 1
  have h0' : 0 ∉ (C.shiftVars 1).boundVars ∧ 0 ∉ (C.shiftVars 1).freeVars :=
    C.not_mem_ShiftVars_of_lt Nat.zero_lt_one
  rcases not_forall.mp hnotValid with ⟨F, hF⟩
  rcases not_imp.mp hF with ⟨_, hnotF⟩
  have hnot' : ¬ FOFrameValid F (C.shiftVars 1) :=
    fun h ↦ hnotF ((foFrameValid_shiftVars_iff F 1 C).mp h)
  exact not_isModallyDefinableWRT_of_equiv_frames (F₁ := extFrame1 F) (F₂ := extFrame2 F)
    trivial trivial (foFrameValid_extFrame1_phiReductionRaw hC' h0' hnot')
    (not_foFrameValid_extFrame2_phiReductionRaw F hC' h0') (frameValid_extFrame1_iff_extFrame2 F)
/-- For every first-order sentence $C \in \mathbf{Fo}'$, $\mathcal{C}_{\mathbf{all}} \models C$ if
and only if $\Phi(C)$ is modally definable (`MDProblem (phiReduction C)`). -/
theorem foClassValid_C_all_iff_MDProblem {C : FOFormula} (hC : C.IsSentence) :
    FOClassValid C_all C ↔ MDProblem (phiReduction C) := by
  refine ⟨fun hvalid ↦ ?_, fun hMD ↦ ?_⟩
  · unfold MDProblem
    rw [foDefinedClass_phiReduction_eq_empty_of_foClassValid hC hvalid]
    exact isPositivelyDefinableWRT_empty_C_all.isModallyDefinableWRT
  · by_contra hnot
    exact not_mdProblem_phiReduction_of_not_foClassValid hC hnot hMD
/-- For every first-order sentence $C \in \mathbf{Fo}'$, $\mathcal{C}_{\mathbf{all}} \models C$ if
and only if $\Phi(C)$ is positively definable (`PDProblem (phiReduction C)`). -/
theorem foClassValid_C_all_iff_PDProblem {C : FOFormula} (hC : C.IsSentence) :
    FOClassValid C_all C ↔ PDProblem (phiReduction C) := by
  refine ⟨fun hvalid ↦ ?_, fun hPD ↦ (foClassValid_C_all_iff_MDProblem hC).mpr hPD.mdProblem⟩
  unfold PDProblem
  rw [foDefinedClass_phiReduction_eq_empty_of_foClassValid hC hvalid]
  exact isPositivelyDefinableWRT_empty_C_all
/-- For every first-order sentence $C \in \mathbf{Fo}'$, $\mathcal{C}_{\mathbf{all}} \models C$ if
and only if $\Phi(C)$ is negatively definable (`NDProblem (phiReduction C)`). -/
theorem foClassValid_C_all_iff_NDProblem {C : FOFormula} (hC : C.IsSentence) :
    FOClassValid C_all C ↔ NDProblem (phiReduction C) := by
  refine ⟨fun hvalid ↦ ?_, fun hND ↦ (foClassValid_C_all_iff_MDProblem hC).mpr hND.mdProblem⟩
  unfold NDProblem
  rw [foDefinedClass_phiReduction_eq_empty_of_foClassValid hC hvalid]
  exact isNegativelyDefinableWRT_empty_C_all
/-- **Reduction of first-order frame validity to modal definability**:
For every first-order sentence $C \in \mathbf{Fo}'$, the following conditions are equivalent:
1. $\mathcal{C}_{\mathbf{all}} \models C$ (`FOClassValid C_all C`);
2. $\Phi(C)$ is modally definable (`MDProblem (phiReduction C)`);
3. $\Phi(C)$ is positively definable (`PDProblem (phiReduction C)`);
4. $\Phi(C)$ is negatively definable (`NDProblem (phiReduction C)`). -/
theorem foClassValid_C_all_definable_tfae {C : FOFormula} (hC : C.IsSentence) :
    [FOClassValid C_all C, MDProblem (phiReduction C),
     PDProblem (phiReduction C), NDProblem (phiReduction C)].TFAE := by
  tfae_have 1 ↔ 2 := foClassValid_C_all_iff_MDProblem hC
  tfae_have 1 ↔ 3 := foClassValid_C_all_iff_PDProblem hC
  tfae_have 1 ↔ 4 := foClassValid_C_all_iff_NDProblem hC
  tfae_finish

/-! ### Section 6.5: Effective coding of $\mathbf{Fo}'$, Kalmár's theorem, and undecidability of
$\mathbf{MD}$, $\mathbf{PD}$, and $\mathbf{ND}$ -/

/-- Gödel encoding of a first-order formula $C \in \mathbf{Fo}'$ into $\mathbb{N}$. -/
@[simp] def FOFormula.toNat : FOFormula → ℕ
  | .rel x y => Nat.pair 0 (Nat.pair x y) | .eq x y => Nat.pair 1 (Nat.pair x y)
  | .le x y => Nat.pair 2 (Nat.pair x y) | .bot => Nat.pair 3 0
  | .neg C => Nat.pair 4 C.toNat | .or C D => Nat.pair 5 (Nat.pair C.toNat D.toNat)
  | .all x C => Nat.pair 6 (Nat.pair x C.toNat)
private lemma add_le_pair_nat (a b : ℕ) : a + b ≤ Nat.pair a b := by
  have h := Nat.unpair_add_le (Nat.pair a b); rwa [Nat.unpair_pair] at h
@[simp] private lemma lt_pair_succ (t c : ℕ) : c < Nat.pair (t + 1) c := by
  have := add_le_pair_nat (t + 1) c; omega
@[simp] private lemma lt_pair_succ_left (t c₁ c₂ : ℕ) :
    c₁ < Nat.pair (t + 1) (Nat.pair c₁ c₂) := by
  have := add_le_pair_nat c₁ c₂; have := add_le_pair_nat (t + 1) (Nat.pair c₁ c₂); omega
@[simp] private lemma lt_pair_succ_right (t c₁ c₂ : ℕ) :
    c₂ < Nat.pair (t + 1) (Nat.pair c₁ c₂) := by
  have := add_le_pair_nat c₁ c₂; have := add_le_pair_nat (t + 1) (Nat.pair c₁ c₂); omega
/-- Total Gödel decoding from $\mathbb{N}$ into $\mathbf{Fo}'$. -/
def FOFormula.ofNat (c : ℕ) : FOFormula :=
  let b := c.unpair.2
  match c.unpair.1 with
  | 0 => .rel b.unpair.1 b.unpair.2 | 1 => .eq b.unpair.1 b.unpair.2
  | 2 => .le b.unpair.1 b.unpair.2 | 3 => .bot
  | 4 => .neg (if _ : b < c then ofNat b else .bot)
  | 5 => .or (if _ : b.unpair.1 < c then ofNat b.unpair.1 else .bot)
      (if _ : b.unpair.2 < c then ofNat b.unpair.2 else .bot)
  | 6 => .all b.unpair.1 (if _ : b.unpair.2 < c then ofNat b.unpair.2 else .bot)
  | _ => .bot
termination_by c
/-- `FOFormula.ofNat` is a left inverse to `FOFormula.toNat`. -/
@[simp] theorem FOFormula.ofNat_toNat (C : FOFormula) : FOFormula.ofNat C.toNat = C := by
  induction C <;> (rw [toNat, ofNat]; simp [*])
private lemma list_getD_range_map_fo (f : ℕ → ℕ) (d c x : ℕ) :
    ((List.range c).map f).getD x d = if x < c then f x else d := by
  by_cases hx : x < c <;> simp [hx, List.getD_eq_getElem?_getD]
private abbrev RecArg : Type := ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))
private lemma pr_ht : Primrec fun p : RecArg ↦ p.1.1.1 :=
  Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
private lemma pr_hb : Primrec fun p : RecArg ↦ p.1.1.2 :=
  Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
private lemma pr_hb1 : Primrec fun p : RecArg ↦ p.1.2.1 :=
  Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
private lemma pr_hb2 : Primrec fun p : RecArg ↦ p.1.2.2 :=
  Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
private lemma pr_hrB : Primrec fun p : RecArg ↦ p.2.1 := Primrec.fst.comp Primrec.snd
private lemma pr_hr1 : Primrec fun p : RecArg ↦ p.2.2.1 :=
  Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
private lemma pr_hr2 : Primrec fun p : RecArg ↦ p.2.2.2 :=
  Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
private lemma pr_hp12 : Primrec fun p : RecArg ↦ Nat.pair p.2.2.1 p.2.2.2 :=
  Primrec₂.natPair.comp pr_hr1 pr_hr2
private lemma pr_ite_tag (n : ℕ) {f g : RecArg → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun p : RecArg ↦ if p.1.1.1 = n then f p else g p :=
  Primrec.ite (Primrec.eq.comp pr_ht (Primrec.const n)) hf hg
private lemma pr_pair_c (n : ℕ) {f : RecArg → ℕ} (hf : Primrec f) :
    Primrec fun p : RecArg ↦ Nat.pair n (f p) := Primrec₂.natPair.comp (Primrec.const n) hf
private lemma primrec_fo_code_rec {f : ℕ → ℕ} (d0 : ℕ) {step : RecArg → ℕ} (hstep : Primrec step)
    (heq : ∀ c : ℕ, f c = step (((c.unpair.1, c.unpair.2),
      (c.unpair.2.unpair.1, c.unpair.2.unpair.2)),
      (if _ : c.unpair.2 < c then f c.unpair.2 else d0,
       (if _ : c.unpair.2.unpair.1 < c then f c.unpair.2.unpair.1 else d0,
        if _ : c.unpair.2.unpair.2 < c then f c.unpair.2.unpair.2 else d0)))) :
    Primrec f := by
  have hlen : Primrec fun hist : List ℕ ↦ hist.length := Primrec.list_length
  have htag := Primrec.fst.comp (Primrec.unpair.comp hlen)
  have hbody := Primrec.snd.comp (Primrec.unpair.comp hlen)
  have hb1 := Primrec.fst.comp (Primrec.unpair.comp hbody)
  have hb2 := Primrec.snd.comp (Primrec.unpair.comp hbody)
  have hgetB := (Primrec.list_getD d0).comp Primrec.id hbody
  have hget1 := (Primrec.list_getD d0).comp Primrec.id hb1
  have hget2 := (Primrec.list_getD d0).comp Primrec.id hb2
  have harg := ((htag.pair hbody).pair (hb1.pair hb2)).pair (hgetB.pair (hget1.pair hget2))
  refine (Primrec.nat_strong_rec (fun (_ : PUnit.{1}) (c : ℕ) ↦ f c)
    ((Primrec.option_some.comp (hstep.comp harg)).comp Primrec.snd).to₂
    fun _ c ↦ ?_).comp (Primrec.const PUnit.unit) Primrec.id
  simp only [id_eq, List.length_map, List.length_range, Option.some.injEq, list_getD_range_map_fo]
  exact (heq c).symm
private def normFOCode (c : ℕ) : ℕ :=
  let b := c.unpair.2
  match c.unpair.1 with
  | 0 => Nat.pair 0 (Nat.pair b.unpair.1 b.unpair.2)
  | 1 => Nat.pair 1 (Nat.pair b.unpair.1 b.unpair.2)
  | 2 => Nat.pair 2 (Nat.pair b.unpair.1 b.unpair.2)
  | 3 => Nat.pair 3 0
  | 4 => Nat.pair 4 (if _ : b < c then normFOCode b else Nat.pair 3 0)
  | 5 => Nat.pair 5 (Nat.pair (if _ : b.unpair.1 < c then normFOCode b.unpair.1 else Nat.pair 3 0)
      (if _ : b.unpair.2 < c then normFOCode b.unpair.2 else Nat.pair 3 0))
  | 6 => Nat.pair 6 (Nat.pair b.unpair.1
      (if _ : b.unpair.2 < c then normFOCode b.unpair.2 else Nat.pair 3 0))
  | _ => Nat.pair 3 0
termination_by c
private lemma toNat_ofNat_eq_normFOCode (c : ℕ) : (FOFormula.ofNat c).toNat = normFOCode c := by
  induction c using Nat.strongRecOn with | ind c ih =>
  rw [FOFormula.ofNat, normFOCode]
  rcases h : c.unpair.1 with _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp only [FOFormula.toNat]
  · congr 1; split_ifs with h1; exacts [ih _ h1, rfl]
  · congr 1; congr 1 <;> (split_ifs with h1; exacts [ih _ h1, rfl])
  · congr 1; congr 1; split_ifs with h2; exacts [ih _ h2, rfl]
private lemma primrec_normFOCode : Primrec normFOCode := by
  let d0 := Nat.pair 3 0
  have hpB := Primrec₂.natPair.comp pr_hb1 pr_hb2
  have hpX2 := Primrec₂.natPair.comp pr_hb1 pr_hr2
  refine primrec_fo_code_rec d0
    (pr_ite_tag 0 (pr_pair_c 0 hpB) (pr_ite_tag 1 (pr_pair_c 1 hpB)
    (pr_ite_tag 2 (pr_pair_c 2 hpB) (pr_ite_tag 3 (Primrec.const (Nat.pair 3 0))
    (pr_ite_tag 4 (pr_pair_c 4 pr_hrB) (pr_ite_tag 5 (pr_pair_c 5 pr_hp12)
    (pr_ite_tag 6 (pr_pair_c 6 hpX2) (Primrec.const d0))))))))
    fun c ↦ by
      conv_lhs => rw [normFOCode]
      rcases h : c.unpair.1 with _ | _ | _ | _ | _ | _ | _ | _ <;>
        simp [d0, dite_eq_ite]
instance : Encodable FOFormula where
  encode := FOFormula.toNat
  decode c := some (FOFormula.ofNat c)
  encodek C := congrArg some (FOFormula.ofNat_toNat C)
instance : Primcodable FOFormula where
  prim := by
    refine Primrec.nat_iff.mp <| (Primrec.succ.comp primrec_normFOCode).of_eq fun c ↦ ?_
    change (normFOCode c).succ = (FOFormula.ofNat c).toNat.succ; rw [toNat_ofNat_eq_normFOCode]
private lemma primrec_fo_toNat : Primrec FOFormula.toNat := Primrec.encode
private lemma primrec_fo_ofNat : Primrec FOFormula.ofNat :=
  (Primrec.option_getD.comp Primrec.decode (Primrec.const FOFormula.bot)).of_eq fun _ ↦ rfl
/-- Shift only the bound quantifier variables in a first-order formula $C$ by $+ d$. -/
@[simp] def FOFormula.shiftBinders (d : ℕ) : FOFormula → FOFormula
  | .rel x y => .rel x y | .eq x y => .eq x y | .le x y => .le x y | .bot => .bot
  | .neg C => .neg (C.shiftBinders d)
  | .or C D => .or (C.shiftBinders d) (D.shiftBinders d)
  | .all x C => .all (x + d) (C.shiftBinders d)
@[simp] theorem FOFormula.shiftBinders_zero (C : FOFormula) : C.shiftBinders 0 = C := by
  induction C <;> simp_all
theorem FOFormula.shiftBinders_shiftBinders (d₁ d₂ : ℕ) (C : FOFormula) :
    (C.shiftBinders d₁).shiftBinders d₂ = C.shiftBinders (d₁ + d₂) := by
  induction C <;> simp_all [Nat.add_assoc]
/-- Code-level operation shifting bound quantifier variables by $+ d$. -/
def shiftBindersCode (d c : ℕ) : ℕ :=
  let b := c.unpair.2
  match c.unpair.1 with
  | 4 => Nat.pair 4 (if _ : b < c then shiftBindersCode d b else 0)
  | 5 => Nat.pair 5 (Nat.pair (if _ : b.unpair.1 < c then shiftBindersCode d b.unpair.1 else 0)
      (if _ : b.unpair.2 < c then shiftBindersCode d b.unpair.2 else 0))
  | 6 => Nat.pair 6 (Nat.pair (b.unpair.1 + d)
      (if _ : b.unpair.2 < c then shiftBindersCode d b.unpair.2 else 0))
  | t => Nat.pair t b
termination_by c
private lemma shiftBindersCode_toNat (d : ℕ) (C : FOFormula) :
    shiftBindersCode d C.toNat = (C.shiftBinders d).toNat := by
  induction C <;> (rw [FOFormula.toNat, shiftBindersCode]; simp [*])
private lemma primrec_shiftBindersCode (d : ℕ) : Primrec (shiftBindersCode d) := by
  have hpXd := Primrec₂.natPair.comp (Primrec.nat_add.comp pr_hb1 (Primrec.const d)) pr_hr2
  refine primrec_fo_code_rec 0
    (pr_ite_tag 4 (pr_pair_c 4 pr_hrB) (pr_ite_tag 5 (pr_pair_c 5 pr_hp12)
    (pr_ite_tag 6 (pr_pair_c 6 hpXd) (Primrec₂.natPair.comp pr_ht pr_hb))))
    fun c ↦ by
      conv_lhs => rw [shiftBindersCode]
      rcases h : c.unpair.1 with _ | _ | _ | _ | _ | _ | _ | _ <;> simp [dite_eq_ite]
private def shiftRelativizeCode (c : ℕ) : ℕ :=
  let b := c.unpair.2
  match c.unpair.1 with
  | 0 => Nat.pair 0 (Nat.pair (b.unpair.1 + 1) (b.unpair.2 + 1))
  | 1 => Nat.pair 1 (Nat.pair (b.unpair.1 + 1) (b.unpair.2 + 1))
  | 2 => Nat.pair 2 (Nat.pair (b.unpair.1 + 1) (b.unpair.2 + 1))
  | 4 => Nat.pair 4 (if _ : b < c then shiftRelativizeCode b else 0)
  | 5 => Nat.pair 5 (Nat.pair (if _ : b.unpair.1 < c then shiftRelativizeCode b.unpair.1 else 0)
      (if _ : b.unpair.2 < c then shiftRelativizeCode b.unpair.2 else 0))
  | 6 =>
    let rel0y := Nat.pair 0 (Nat.pair 0 (b.unpair.1 + 1))
    let body := if _ : b.unpair.2 < c then shiftRelativizeCode b.unpair.2 else 0
    Nat.pair 6 (Nat.pair (b.unpair.1 + 1) (Nat.pair 5 (Nat.pair (Nat.pair 4 rel0y) body)))
  | t => Nat.pair t b
termination_by c
private lemma shiftRelativizeCode_toNat (C : FOFormula) :
    shiftRelativizeCode C.toNat = ((C.shiftVars 1).relativize 0).toNat := by
  induction C <;> (rw [FOFormula.toNat, shiftRelativizeCode]; simp [FOFormula.imp, *])
private lemma primrec_shiftRelativizeCode : Primrec shiftRelativizeCode := by
  have hy1 := Primrec.nat_add.comp pr_hb1 (Primrec.const 1)
  have hpB := Primrec₂.natPair.comp hy1 (Primrec.nat_add.comp pr_hb2 (Primrec.const 1))
  have hrel0y := pr_pair_c 0 (pr_pair_c 0 hy1)
  have hallB := pr_pair_c 6 (Primrec₂.natPair.comp hy1
    (pr_pair_c 5 (Primrec₂.natPair.comp (pr_pair_c 4 hrel0y) pr_hr2)))
  refine primrec_fo_code_rec 0
    (pr_ite_tag 0 (pr_pair_c 0 hpB) (pr_ite_tag 1 (pr_pair_c 1 hpB)
    (pr_ite_tag 2 (pr_pair_c 2 hpB) (pr_ite_tag 4 (pr_pair_c 4 pr_hrB)
    (pr_ite_tag 5 (pr_pair_c 5 pr_hp12)
    (pr_ite_tag 6 hallB (Primrec₂.natPair.comp pr_ht pr_hb)))))))
    fun c ↦ by
      conv_lhs => rw [shiftRelativizeCode]
      rcases h : c.unpair.1 with _ | _ | _ | _ | _ | _ | _ | _ <;> simp [dite_eq_ite]
/-- The reduction function $\Phi : \mathbf{Fo}' \to \mathbf{Fo}'$ is primitive recursive. -/
theorem primrec_phiReduction : Primrec phiReduction := by
  let cExR := (FOFormula.ex 1 (.rel 0 1)).toNat
  let cTail := ((FOFormula.ex 1 (foB1 1 2)).and (foB2 1 3 2)).toNat
  have hrel0 : Primrec fun C : FOFormula ↦ ((C.shiftVars 1).relativize 0).toNat :=
    (primrec_shiftRelativizeCode.comp primrec_fo_toNat).of_eq shiftRelativizeCode_toNat
  have hNeg : ∀ {f : FOFormula → ℕ}, Primrec f → Primrec fun C ↦ Nat.pair 4 (f C) :=
    fun hf ↦ Primrec₂.natPair.comp (Primrec.const 4) hf
  have hOr : ∀ {f g : FOFormula → ℕ}, Primrec f → Primrec g →
      Primrec fun C ↦ Nat.pair 5 (Nat.pair (f C) (g C)) :=
    fun hf hg ↦ Primrec₂.natPair.comp (Primrec.const 5) (Primrec₂.natPair.comp hf hg)
  have hAnd : ∀ {f g : FOFormula → ℕ}, Primrec f → Primrec g →
      Primrec fun C ↦ Nat.pair 4 (Nat.pair 5 (Nat.pair (Nat.pair 4 (f C)) (Nat.pair 4 (g C)))) :=
    fun hf hg ↦ hNeg (hOr (hNeg hf) (hNeg hg))
  have hEx0 : ∀ {f : FOFormula → ℕ}, Primrec f →
      Primrec fun C ↦ Nat.pair 4 (Nat.pair 6 (Nat.pair 0 (Nat.pair 4 (f C)))) :=
    fun hf ↦ hNeg (Primrec₂.natPair.comp (Primrec.const 6)
      (Primrec₂.natPair.comp (Primrec.const 0) (hNeg hf)))
  have hcode : Primrec fun C : FOFormula ↦ (phiReduction C).toNat :=
    (hAnd (hEx0 (hAnd (Primrec.const cExR) (hNeg hrel0))) (Primrec.const cTail)).of_eq
      fun _ ↦ rfl
  exact (primrec_fo_ofNat.comp hcode).of_eq fun C ↦ FOFormula.ofNat_toNat (phiReduction C)
/-- The reduction function $\Phi : \mathbf{Fo}' \to \mathbf{Fo}'$ is computable. -/
theorem computable_phiReduction : Computable phiReduction := primrec_phiReduction.to_comp

/-! #### Translation from `Language.setTheory` to $\mathbf{Fo}'$ and Kalmár's Theorem -/

/-- Extracts the de Bruijn variable index of a term in `Language.setTheory`. -/
def setTermVar {k : ℕ} : FirstOrder.Language.setTheory.Term (Empty ⊕ Fin k) → FOVar
  | .var (.inl e) => e.elim | .var (.inr i) => i.val | .func f _ => f.elim
/-- Syntactic translation of a `Language.setTheory` bounded formula into $\mathbf{Fo}'$, mapping
the binary membership symbol $\in$ to the frame accessibility relation $R$ and equality to $=$. -/
def setTheoryToFO : ∀ {k : ℕ}, FirstOrder.Language.setTheory.BoundedFormula Empty k → FOFormula
  | _, .falsum => .bot | _, .equal t₁ t₂ => .eq (setTermVar t₁) (setTermVar t₂)
  | _, .rel .mem ts => .rel (setTermVar (ts 0)) (setTermVar (ts 1))
  | _, .imp φ₁ φ₂ => (setTheoryToFO φ₁).imp (setTheoryToFO φ₂)
  | k, .all φ => .all k (setTheoryToFO φ)
private lemma setTermVar_lt {k : ℕ} (t : FirstOrder.Language.setTheory.Term (Empty ⊕ Fin k)) :
    setTermVar t < k := by
  cases t with
  | var x => rcases x with e | i; exacts [e.elim, i.isLt]
  | func f _ => exact f.elim
private lemma lt_of_mem_freeVars_setTheoryToFO {k : ℕ}
    (φ : FirstOrder.Language.setTheory.BoundedFormula Empty k) {v : FOVar}
    (hv : v ∈ (setTheoryToFO φ).freeVars) : v < k := by
  induction φ generalizing v with
  | falsum => simp [setTheoryToFO] at hv
  | equal t₁ t₂ =>
    simp only [setTheoryToFO, FOFormula.freeVars, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl; exacts [setTermVar_lt t₁, setTermVar_lt t₂]
  | rel r ts =>
    cases r
    simp only [setTheoryToFO, FOFormula.freeVars, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl; exacts [setTermVar_lt (ts 0), setTermVar_lt (ts 1)]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [setTheoryToFO, FOFormula.freeVars_imp, Finset.mem_union] at hv
    exact hv.elim ih₁ ih₂
  | @all m φ ih =>
    simp only [setTheoryToFO, FOFormula.freeVars, Finset.mem_erase] at hv
    exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (ih hv.2)) hv.1
/-- The translation of every `Language.setTheory.Sentence` into $\mathbf{Fo}'$ is a sentence. -/
theorem isSentence_setTheoryToFO (σ : FirstOrder.Language.setTheory.Sentence) :
    (setTheoryToFO σ).IsSentence := by
  rw [FOFormula.IsSentence, Finset.eq_empty_iff_forall_notMem]
  exact fun v hv ↦ Nat.not_lt_zero v (lt_of_mem_freeVars_setTheoryToFO σ hv)
/-- Every frame $F = (W, \le, R)$ carries a `Language.setTheory.Structure` on $W$ interpreting
membership $\in$ by $R$. -/
@[instance_reducible]
def frameSetTheoryStructure (F : Frame) : FirstOrder.Language.setTheory.Structure F.World where
  funMap f _ := f.elim
  RelMap | .mem, xs => F.rel (xs 0) (xs 1)
/-- Every nonempty `Language.setTheory.Structure` $M$ carries a relational frame structure with
discrete preorder $=$ and accessibility relation $\in$. -/
@[reducible] def frameOfSetTheoryStructure (M : Type) [Nonempty M]
    [FirstOrder.Language.setTheory.Structure M] : Frame where
  World := M
  nonempty := inferInstance
  le := Eq
  rel x y := FirstOrder.Language.Structure.RelMap FirstOrder.Language.setTheory.memSymb ![x, y]
  le_refl _ := rfl
  le_trans h₁ h₂ := h₁.trans h₂
private lemma realize_setTerm_eq (F : Frame) (v : FOVar → F.World) {k : ℕ}
    (t : FirstOrder.Language.setTheory.Term (Empty ⊕ Fin k)) :
    @FirstOrder.Language.Term.realize _ F.World (frameSetTheoryStructure F) _
      (Sum.elim Empty.elim (fun i : Fin k ↦ v i.val)) t = v (setTermVar t) := by
  cases t with
  | var x => rcases x with e | i; exacts [e.elim, rfl]
  | func f _ => exact f.elim
private lemma foSatisfies_setTheoryToFO_iff (F : Frame) {k : ℕ}
    (φ : FirstOrder.Language.setTheory.BoundedFormula Empty k) (v : FOVar → F.World) :
    FOSatisfies F v (setTheoryToFO φ) ↔
      @FirstOrder.Language.BoundedFormula.Realize _ F.World (frameSetTheoryStructure F)
        Empty k φ Empty.elim (fun i : Fin k ↦ v i.val) := by
  let _ : FirstOrder.Language.setTheory.Structure F.World := frameSetTheoryStructure F
  induction φ generalizing v with
  | falsum => rfl
  | equal t₁ t₂ =>
    change (v (setTermVar t₁) = v (setTermVar t₂)) ↔
      t₁.realize (Sum.elim Empty.elim (fun i : Fin _ ↦ v i.val)) =
        t₂.realize (Sum.elim Empty.elim (fun i : Fin _ ↦ v i.val))
    rw [realize_setTerm_eq F v t₁, realize_setTerm_eq F v t₂]
  | rel r ts =>
    cases r; change F.rel (v (setTermVar (ts 0))) (v (setTermVar (ts 1))) ↔
      F.rel ((ts 0).realize (Sum.elim Empty.elim (fun i : Fin _ ↦ v i.val)))
        ((ts 1).realize (Sum.elim Empty.elim (fun i : Fin _ ↦ v i.val)))
    rw [realize_setTerm_eq F v (ts 0), realize_setTerm_eq F v (ts 1)]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [setTheoryToFO, foSatisfies_imp, FirstOrder.Language.BoundedFormula.realize_imp,
      ih₁ v, ih₂ v]
  | @all m φ ih =>
    simp only [setTheoryToFO, FOSatisfies, FirstOrder.Language.BoundedFormula.realize_all]
    refine forall_congr' fun a ↦ (ih (Function.update v m a)).trans
      (iff_of_eq (congrArg (φ.Realize Empty.elim) (funext fun j ↦ ?_)))
    refine Fin.lastCases (by simp) (fun i ↦ ?_) j
    simp [Function.update_of_ne (Nat.ne_of_lt i.isLt)]
/-- Validity of `setTheoryToFO σ` across $\mathcal{C}_{\mathbf{all}}$ is equivalent to semantic
entailment of $\sigma$ by the empty theory in `Language.setTheory`. -/
theorem foClassValid_C_all_setTheoryToFO_iff (σ : FirstOrder.Language.setTheory.Sentence) :
    FOClassValid C_all (setTheoryToFO σ) ↔
      (∅ : FirstOrder.Language.setTheory.Theory) ⊨ᵇ σ := by
  rw [foClassValid_C_all_iff, FirstOrder.Language.Theory.models_sentence_iff]
  refine ⟨fun h M ↦ ?_, fun h F v ↦ ?_⟩
  · let F := frameOfSetTheoryStructure M
    have hreal := (foSatisfies_setTheoryToFO_iff F σ (fun _ ↦ Classical.arbitrary M)).mp
      (h F (fun _ ↦ Classical.arbitrary M))
    have hstruct : frameSetTheoryStructure F =
        (inferInstance : FirstOrder.Language.setTheory.Structure M) := by
      ext n f xs
      · exact f.elim
      · cases f
        change FirstOrder.Language.Structure.RelMap
            FirstOrder.Language.setTheory.memSymb ![xs 0, xs 1] ↔
          FirstOrder.Language.Structure.RelMap FirstOrder.Language.setTheory.memSymb xs
        exact iff_of_eq (congrArg
          (FirstOrder.Language.Structure.RelMap FirstOrder.Language.setTheory.memSymb)
          (funext fun i ↦ by fin_cases i <;> rfl))
    change @FirstOrder.Language.BoundedFormula.Realize FirstOrder.Language.setTheory M
      (inferInstance : FirstOrder.Language.setTheory.Structure M) Empty 0 σ default default
    rw [← hstruct, Subsingleton.elim (default : Empty → M) Empty.elim,
      Subsingleton.elim (default : Fin 0 → M) (fun i : Fin 0 ↦ Classical.arbitrary M)]
    exact hreal
  · let _ : FirstOrder.Language.setTheory.Structure F.World := frameSetTheoryStructure F
    have _ : F.World ⊨ (∅ : FirstOrder.Language.setTheory.Theory) :=
      (FirstOrder.Language.Theory.model_iff _).mpr fun _ hmem ↦ False.elim hmem
    have hM := h (FirstOrder.Language.Theory.ModelType.of
      (∅ : FirstOrder.Language.setTheory.Theory) F.World)
    change @FirstOrder.Language.BoundedFormula.Realize _ F.World (frameSetTheoryStructure F)
      Empty 0 σ default default at hM
    rw [Subsingleton.elim (default : Empty → F.World) Empty.elim,
      Subsingleton.elim (default : Fin 0 → F.World) (fun i : Fin 0 ↦ v i.val)] at hM
    exact (foSatisfies_setTheoryToFO_iff F σ v).mpr hM
/-- Code-level translation mapping `Language.setTheory` Gödel codes to `FOFormula.toNat` codes. -/
def decodeSetFormula0Code (c : ℕ) : ℕ :=
  let body := c.unpair.2
  match c.unpair.1 with
  | 0 => Nat.pair 3 0
  | 1 => Nat.pair 1 (Nat.pair (body.unpair.1.unpair.2 / 2) (body.unpair.2.unpair.2 / 2))
  | 2 =>
    let l := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
    Nat.pair 0 (Nat.pair ((l.getD 0 0).unpair.2 / 2) ((l.getD 1 0).unpair.2 / 2))
  | 3 =>
    let c₁ := if _ : body.unpair.1 < c then decodeSetFormula0Code body.unpair.1 else Nat.pair 3 0
    let c₂ := if _ : body.unpair.2 < c then decodeSetFormula0Code body.unpair.2 else Nat.pair 3 0
    Nat.pair 5 (Nat.pair (Nat.pair 4 c₁) c₂)
  | 4 =>
    let c₀ := if _ : body < c then decodeSetFormula0Code body else Nat.pair 3 0
    Nat.pair 6 (Nat.pair 0 (shiftBindersCode 1 c₀))
  | _ => Nat.pair 3 0
termination_by c
private lemma primrec_decodeSetFormula0Code : Primrec decodeSetFormula0Code := by
  let d0 := Nat.pair 3 0
  have hvEq1 := Primrec.nat_div.comp (Primrec.snd.comp (Primrec.unpair.comp pr_hb1))
    (Primrec.const 2)
  have hvEq2 := Primrec.nat_div.comp (Primrec.snd.comp (Primrec.unpair.comp pr_hb2))
    (Primrec.const 2)
  have heqB := pr_pair_c 1 (Primrec₂.natPair.comp hvEq1 hvEq2)
  have hl := (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp pr_hb2))
  have hl0 := (Primrec.list_getD 0).comp hl (Primrec.const 0)
  have hl1 := (Primrec.list_getD 0).comp hl (Primrec.const 1)
  have hvRel1 := Primrec.nat_div.comp (Primrec.snd.comp (Primrec.unpair.comp hl0)) (Primrec.const 2)
  have hvRel2 := Primrec.nat_div.comp (Primrec.snd.comp (Primrec.unpair.comp hl1)) (Primrec.const 2)
  have hrelB := pr_pair_c 0 (Primrec₂.natPair.comp hvRel1 hvRel2)
  have himpB := pr_pair_c 5 (Primrec₂.natPair.comp (pr_pair_c 4 pr_hr1) pr_hr2)
  have hallB := pr_pair_c 6 (pr_pair_c 0 ((primrec_shiftBindersCode 1).comp pr_hrB))
  refine primrec_fo_code_rec d0
    (pr_ite_tag 0 (Primrec.const d0) (pr_ite_tag 1 heqB (pr_ite_tag 2 hrelB
    (pr_ite_tag 3 himpB (pr_ite_tag 4 hallB (Primrec.const d0))))))
    fun c ↦ by
      conv_lhs => rw [decodeSetFormula0Code]
      rcases h : c.unpair.1 with _ | _ | _ | _ | _ | _ <;> simp [d0, dite_eq_ite]
/-- Computable decoder mapping Gödel codes of `Language.setTheory` sentences into $\mathbf{Fo}'$. -/
def decodeSetFormula0 (c : ℕ) : FOFormula := FOFormula.ofNat (decodeSetFormula0Code c)
theorem primrec_decodeSetFormula0 : Primrec decodeSetFormula0 := by
  exact primrec_fo_ofNat.comp primrec_decodeSetFormula0Code
theorem computable_decodeSetFormula0 : Computable decodeSetFormula0 := by
  exact primrec_decodeSetFormula0.to_comp
private lemma encodeTerm_unpair_div2 {k : ℕ}
    (t : FirstOrder.Language.setTheory.Term (Empty ⊕ Fin k)) :
    (FirstOrder.Language.encodeTerm t).unpair.2 / 2 = setTermVar t := by
  cases t with
  | var x =>
    rcases x with e | i
    · exact e.elim
    · rw [FirstOrder.Language.encodeTerm_var, FirstOrder.Language.varCode_def, Nat.unpair_pair]
      have henc : Encodable.encode (Sum.inr i : Empty ⊕ Fin k) = 2 * i.val + 1 := rfl
      rw [henc, setTermVar]; omega
  | func f _ => exact f.elim
private lemma decodeSetFormula0_encodeBoundedFormula :
    ∀ {k : ℕ} (φ : FirstOrder.Language.setTheory.BoundedFormula Empty k),
      ∃ C : FOFormula,
        decodeSetFormula0Code (FirstOrder.Language.encodeBoundedFormula φ) = C.toNat ∧
        C.shiftBinders k = setTheoryToFO φ
  | _, .falsum =>
    ⟨.bot, by rw [FirstOrder.Language.encodeBoundedFormula_falsum,
      FirstOrder.Language.falsumCode_def, decodeSetFormula0Code]; simp, rfl⟩
  | _, .equal t₁ t₂ =>
    ⟨.eq (setTermVar t₁) (setTermVar t₂), by
      rw [FirstOrder.Language.encodeBoundedFormula_equal,
        FirstOrder.Language.equalCode_def, decodeSetFormula0Code]
      simp [encodeTerm_unpair_div2], rfl⟩
  | _, .rel r ts => by
    have hrel := FirstOrder.Language.encodeBoundedFormula_rel r ts; cases r
    refine ⟨.rel (setTermVar (ts 0)) (setTermVar (ts 1)), ?_, rfl⟩
    rw [hrel, FirstOrder.Language.relCode_def, decodeSetFormula0Code]
    simp [List.ofFn_succ, encodeTerm_unpair_div2]
  | k, .imp φ₁ φ₂ => by
    obtain ⟨C₁, hC₁, hS₁⟩ := decodeSetFormula0_encodeBoundedFormula φ₁
    obtain ⟨C₂, hC₂, hS₂⟩ := decodeSetFormula0_encodeBoundedFormula φ₂
    refine ⟨C₁.imp C₂, ?_, ?_⟩
    · have h1 := FirstOrder.Language.lt_impCode_left
        (FirstOrder.Language.encodeBoundedFormula φ₁) (FirstOrder.Language.encodeBoundedFormula φ₂)
      have h2 := FirstOrder.Language.lt_impCode_right
        (FirstOrder.Language.encodeBoundedFormula φ₁) (FirstOrder.Language.encodeBoundedFormula φ₂)
      simp only [FirstOrder.Language.impCode_def] at h1 h2
      rw [FirstOrder.Language.encodeBoundedFormula_imp,
        FirstOrder.Language.impCode_def, decodeSetFormula0Code]
      simp [h1, h2, hC₁, hC₂, FOFormula.imp]
    · change ((C₁.shiftBinders k).neg).or (C₂.shiftBinders k) =
        (setTheoryToFO φ₁).imp (setTheoryToFO φ₂)
      rw [hS₁, hS₂]; rfl
  | k, .all φ => by
    obtain ⟨C₀, hC₀, hS₀⟩ := decodeSetFormula0_encodeBoundedFormula φ
    refine ⟨.all 0 (C₀.shiftBinders 1), ?_, ?_⟩
    · have hlt := FirstOrder.Language.lt_allCode (FirstOrder.Language.encodeBoundedFormula φ)
      simp only [FirstOrder.Language.allCode_def] at hlt
      rw [FirstOrder.Language.encodeBoundedFormula_all,
        FirstOrder.Language.allCode_def, decodeSetFormula0Code]
      simp [hlt, hC₀, shiftBindersCode_toNat]
    · change FOFormula.all (0 + k) ((C₀.shiftBinders 1).shiftBinders k) =
        FOFormula.all k (setTheoryToFO φ)
      rw [Nat.zero_add, FOFormula.shiftBinders_shiftBinders, Nat.add_comm 1 k, hS₀]
/-- On the Gödel code of any `Language.setTheory.Sentence` $\sigma$, `decodeSetFormula0` recovers
`setTheoryToFO σ`. -/
@[simp] theorem decodeSetFormula0_encodeSentence (σ : FirstOrder.Language.setTheory.Sentence) :
    decodeSetFormula0 (FirstOrder.Language.encodeSentence σ) = setTheoryToFO σ := by
  obtain ⟨C, hC, hS⟩ := decodeSetFormula0_encodeBoundedFormula (k := 0) σ
  rw [FOFormula.shiftBinders_zero] at hS; rw [hS] at hC
  rw [decodeSetFormula0, FirstOrder.Language.encodeSentence_def,
    FirstOrder.Language.encodeFormula_def, hC, FOFormula.ofNat_toNat]

/-! #### Undecidability of the empty theory in `Language.setTheory` -/

private lemma computablePred_and_fo {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a ↦ p a ∧ q a := by
  classical
  exact (Computable.computablePred (p := fun a ↦ (decide (p a) && decide (q a)) = true)
    (Primrec.and.to_comp.comp hp.decide hq.decide)).of_eq fun _ ↦ by simp
private lemma computablePred_comp_fo {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} (hp : ComputablePred p) {f : α → β} (hf : Computable f) :
    ComputablePred fun a ↦ p (f a) := by
  classical
  exact (Computable.computablePred (p := fun a ↦ decide (p (f a)) = true)
    (hp.decide.comp hf)).of_eq fun _ ↦ by simp
private lemma isUndecidable_of_interpretsVia_theoryR
    {L : FirstOrder.Language.{0, 0}} [FirstOrder.Language.ComputableLanguage L]
    {T : L.Theory} {I : L.SyntacticInterpretation FirstOrder.Language.arithmetic}
    (hsat : T.IsSatisfiable) (hI : T.InterpretsVia FirstOrder.Arithmetic.theoryR I) :
    T.IsUndecidable := by
  intro hdec
  have hP : ComputablePred fun n : ℕ ↦ ¬ T.consequenceCodes (FirstOrder.Language.diagCode I n) :=
    (computablePred_comp_fo hdec (FirstOrder.Language.computable_diagCode I)).not
  obtain ⟨φ, hφ⟩ := FirstOrder.Arithmetic.exists_strong_rep_of_computablePred.{0} hP
  let τ : L.BoundedFormula Empty 1 := I.translateFormula false φ
  let n₀ : ℕ := FirstOrder.Language.encodeBoundedFormula τ
  let σ₀ : L.Sentence := I.atNumeral τ n₀
  have hP_iff : (¬ T.consequenceCodes (FirstOrder.Language.diagCode I n₀)) ↔ ¬ (T ⊨ᵇ σ₀) := by
    rw [FirstOrder.Language.diagCode_encodeBoundedFormula I τ,
      FirstOrder.Language.Theory.consequenceCodes_encodeSentence_iff]
  have hmodel : ∀ (M : Type) [Nonempty M] [L.Structure M] [M ⊨ T],
      (M ⊨ σ₀) ↔ ¬ (T ⊨ᵇ σ₀) := fun M _ _ _ ↦ by
    let hV := hI.validIn_of_models M
    let N := I.InterpretedQuotient M hV.equivalence
    let _ : FirstOrder.Language.arithmetic.Structure N := hV.quotientStructure
    have _ : N ⊨ FirstOrder.Arithmetic.theoryR := hI.models_quotient M
    exact (I.realize_atNumeral_translateFormula_iff hV.interprets_quotient φ n₀).trans
      ((hφ N n₀).trans hP_iff)
  by_cases hTσ : T ⊨ᵇ σ₀
  · obtain ⟨M₀⟩ := hsat; exact (hmodel M₀).mp (hTσ.realize_sentence M₀) hTσ
  · exact hTσ (FirstOrder.Language.Theory.models_sentence_iff.mpr fun M ↦ (hmodel M).mpr hTσ)
private lemma finite_range_arithFunc
    (G : ∀ m, FirstOrder.Language.arithmetic.Functions m →
      FirstOrder.Language.setTheory.Sentence) :
    {σ : FirstOrder.Language.setTheory.Sentence |
      ∃ (m : ℕ) (f : FirstOrder.Language.arithmetic.Functions m), σ = G m f}.Finite := by
  refine ((((Set.finite_singleton (G 0 FirstOrder.Arithmetic.zeroFunc)).insert
    (G 0 FirstOrder.Arithmetic.oneFunc)).insert
    (G 2 FirstOrder.Arithmetic.addFunc)).insert (G 2 FirstOrder.Arithmetic.mulFunc)).subset ?_
  rintro _ ⟨m, f | f, rfl⟩
  · cases f <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> tauto
  · exact f.elim
private lemma finite_range_arithRel
    (G : ∀ m, FirstOrder.Language.arithmetic.Relations m →
      FirstOrder.Language.setTheory.Sentence) :
    {σ : FirstOrder.Language.setTheory.Sentence |
      ∃ (m : ℕ) (R : FirstOrder.Language.arithmetic.Relations m), σ = G m R}.Finite := by
  refine (Set.finite_singleton (G 2 FirstOrder.Language.leSymb)).subset ?_
  rintro _ ⟨m, r | r, rfl⟩; exacts [r.elim, by cases r; exact Set.mem_singleton _]
private lemma validityTheory_finOrdinalInterp_finite :
    FirstOrder.SetTheory.finOrdinalInterp.validityTheory.Finite := by
  have h0 : ∀ (a b c d : FirstOrder.Language.setTheory.Sentence),
      ({a, b, c, d} : Set FirstOrder.Language.setTheory.Sentence).Finite :=
    fun _ _ _ _ ↦ (((Set.finite_singleton _).insert _).insert _).insert _
  exact ((((h0 _ _ _ _).union (finite_range_arithFunc _)).union
    (finite_range_arithFunc _)).union (finite_range_arithFunc _)).union (finite_range_arithRel _)
/-- The empty theory in `Language.setTheory` is undecidable. -/
theorem isUndecidable_empty_setTheory :
    (∅ : FirstOrder.Language.setTheory.Theory).IsUndecidable := by
  let I := FirstOrder.SetTheory.finOrdinalInterp
  let T₀ : FirstOrder.Language.setTheory.Theory :=
    I.validityTheory ∪ (I.translateSentence '' FirstOrder.Arithmetic.robinsonQ)
  have hfin : T₀.Finite := validityTheory_finOrdinalInterp_finite.union
    (FirstOrder.Arithmetic.robinsonQ_finite.image I.translateSentence)
  have hKP := FirstOrder.SetTheory.kripkePlatekTheory_interpretsVia_robinsonQ
  have hent : ∀ σ ∈ T₀, FirstOrder.SetTheory.kripkePlatekTheory ⊨ᵇ σ := by
    rintro σ (hσ | ⟨τ, hτ, rfl⟩); exacts [hKP.1 σ hσ, hKP.2 τ hτ]
  have hsat : T₀.IsSatisfiable := by
    obtain ⟨M⟩ := FirstOrder.SetTheory.kripkePlatekTheory_isSatisfiable
    have _ : M ⊨ T₀ := (FirstOrder.Language.Theory.model_iff T₀).mpr fun σ hσ ↦
      (hent σ hσ).realize_sentence M
    exact FirstOrder.Language.Theory.Model.isSatisfiable M
  have hQ : T₀.InterpretsVia FirstOrder.Arithmetic.robinsonQ I :=
    ⟨fun _ hσ ↦ FirstOrder.Language.Theory.models_sentence_of_mem (Or.inl hσ),
     fun τ hτ ↦ FirstOrder.Language.Theory.models_sentence_of_mem (Or.inr ⟨τ, hτ, rfl⟩)⟩
  have hR : T₀.InterpretsVia FirstOrder.Arithmetic.theoryR I := by
    refine ⟨hQ.1, fun σ hσ ↦ FirstOrder.Language.Theory.models_sentence_iff.mpr fun M ↦ ?_⟩
    let hV := hQ.validIn_of_models M
    let Q := I.InterpretedQuotient M hV.equivalence
    let _ : FirstOrder.Language.arithmetic.Structure Q := hV.quotientStructure
    have _ : Q ⊨ FirstOrder.Arithmetic.robinsonQ := hQ.models_quotient M
    have hQR := FirstOrder.Arithmetic.models_theoryR_of_models_robinsonQ Q
    exact (I.realize_translateSentence_iff hV.interprets_quotient σ).mpr
      (@FirstOrder.Language.Theory.realize_sentence_of_mem _ _ _
        FirstOrder.Arithmetic.theoryR hQR σ hσ)
  exact FirstOrder.Language.Theory.isHereditarilyUndecidable_of_finite hfin
    (isUndecidable_of_interpretsVia_theoryR hsat hR) ∅ (Set.empty_subset T₀)
private lemma not_computablePred_of_reduction {f : FOFormula → FOFormula} (hf : Computable f)
    (hfs : ∀ {C : FOFormula}, C.IsSentence → (f C).IsSentence) {P : FOFormula → Prop}
    (hiff : ∀ {C : FOFormula}, C.IsSentence → (FOClassValid C_all C ↔ P (f C))) :
    ¬ ComputablePred (fun D : FOFormula ↦ D.IsSentence ∧ P D) ∧ ¬ ComputablePred P := by
  have hsent := FirstOrder.Language.computablePred_isSentenceCode FirstOrder.Language.setTheory
  have hfn : Computable fun c : ℕ ↦ f (decodeSetFormula0 c) := hf.comp computable_decodeSetFormula0
  refine ⟨fun hdec ↦ isUndecidable_empty_setTheory ?_,
    fun hdec ↦ isUndecidable_empty_setTheory ?_⟩
  · refine (computablePred_and_fo hsent (computablePred_comp_fo hdec hfn)).of_eq fun c ↦ ?_
    constructor
    · rintro ⟨⟨σ, rfl⟩, _, hP⟩; rw [decodeSetFormula0_encodeSentence] at hP
      exact ⟨σ, (foClassValid_C_all_setTheoryToFO_iff σ).mp
        ((hiff (isSentence_setTheoryToFO σ)).mpr hP), rfl⟩
    · rintro ⟨σ, hσ, rfl⟩
      refine ⟨⟨σ, rfl⟩, ?_, ?_⟩
      · rw [decodeSetFormula0_encodeSentence]; exact hfs (isSentence_setTheoryToFO σ)
      · rw [decodeSetFormula0_encodeSentence]
        exact (hiff (isSentence_setTheoryToFO σ)).mp
          ((foClassValid_C_all_setTheoryToFO_iff σ).mpr hσ)
  · refine (computablePred_and_fo hsent (computablePred_comp_fo hdec hfn)).of_eq fun c ↦ ?_
    constructor
    · rintro ⟨⟨σ, rfl⟩, hP⟩; rw [decodeSetFormula0_encodeSentence] at hP
      exact ⟨σ, (foClassValid_C_all_setTheoryToFO_iff σ).mp
        ((hiff (isSentence_setTheoryToFO σ)).mpr hP), rfl⟩
    · rintro ⟨σ, hσ, rfl⟩; refine ⟨⟨σ, rfl⟩, ?_⟩; rw [decodeSetFormula0_encodeSentence]
      exact (hiff (isSentence_setTheoryToFO σ)).mp
        ((foClassValid_C_all_setTheoryToFO_iff σ).mpr hσ)
/-- **Kalmár's Theorem (Undecidability of first-order frame validity over
$\mathcal{C}_{\mathbf{all}}$)**: The problem of determining whether a first-order sentence
$C \in \mathbf{Fo}'$ is valid in $\mathcal{C}_{\mathbf{all}}$ is undecidable. -/
theorem not_computablePred_foClassValid_C_all :
    ¬ ComputablePred (fun C : FOFormula ↦ C.IsSentence ∧ FOClassValid C_all C) := by
  exact (not_computablePred_of_reduction Computable.id (fun h ↦ h) (fun _ ↦ Iff.rfl)).1
/-- Unrestricted first-order frame validity over $\mathcal{C}_{\mathbf{all}}$ is undecidable. -/
theorem not_computablePred_foClassValid_C_all_unrestricted :
    ¬ ComputablePred (fun C : FOFormula ↦ FOClassValid C_all C) := by
  exact (not_computablePred_of_reduction Computable.id (fun h ↦ h) (fun _ ↦ Iff.rfl)).2
private lemma not_computablePred_of_phiReduction {P : FOFormula → Prop}
    (hiff : ∀ {C : FOFormula}, C.IsSentence → (FOClassValid C_all C ↔ P (phiReduction C))) :
    ¬ ComputablePred (fun D : FOFormula ↦ D.IsSentence ∧ P D) ∧ ¬ ComputablePred P :=
  not_computablePred_of_reduction computable_phiReduction isSentence_phiReduction hiff
/-- **Undecidability of $\mathbf{MD}$**: The modal definability decision problem
$\mathbf{MD}$ with respect to $\mathcal{C}_{\mathbf{all}}$ is undecidable. -/
theorem not_computablePred_MDProblem : ¬ ComputablePred MDProblem := by
  exact (not_computablePred_of_phiReduction foClassValid_C_all_iff_MDProblem).2
/-- Sentence-restricted modal definability problem $\mathbf{MD}$ is undecidable. -/
theorem not_computablePred_sentence_MDProblem :
    ¬ ComputablePred (fun C : FOFormula ↦ C.IsSentence ∧ MDProblem C) := by
  exact (not_computablePred_of_phiReduction foClassValid_C_all_iff_MDProblem).1
/-- **Undecidability of $\mathbf{PD}$**: The positive definability decision
problem $\mathbf{PD}$ with respect to $\mathcal{C}_{\mathbf{all}}$ is undecidable. -/
theorem not_computablePred_PDProblem : ¬ ComputablePred PDProblem := by
  exact (not_computablePred_of_phiReduction foClassValid_C_all_iff_PDProblem).2
/-- Sentence-restricted positive definability problem $\mathbf{PD}$ is undecidable. -/
theorem not_computablePred_sentence_PDProblem :
    ¬ ComputablePred (fun C : FOFormula ↦ C.IsSentence ∧ PDProblem C) := by
  exact (not_computablePred_of_phiReduction foClassValid_C_all_iff_PDProblem).1
/-- **Undecidability of $\mathbf{ND}$**: The negative definability decision
problem $\mathbf{ND}$ with respect to $\mathcal{C}_{\mathbf{all}}$ is undecidable. -/
theorem not_computablePred_NDProblem : ¬ ComputablePred NDProblem := by
  exact (not_computablePred_of_phiReduction foClassValid_C_all_iff_NDProblem).2
/-- Sentence-restricted negative definability problem $\mathbf{ND}$ is undecidable. -/
theorem not_computablePred_sentence_NDProblem :
    ¬ ComputablePred (fun C : FOFormula ↦ C.IsSentence ∧ NDProblem C) := by
  exact (not_computablePred_of_phiReduction foClassValid_C_all_iff_NDProblem).1

end Papers.arxiv_2606_07348
