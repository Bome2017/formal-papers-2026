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

public import Papers.arxiv_2606_07348.Syntax
import Mathlib.Tactic

/-!
# Eliminability and Modal Definability of Four Intuitionistic Modal Connectives

This module formalizes the eliminability theory of the four intuitionistic modal connectives
($\lozenge$, $\square$, $\blacklozenge$, $\blacksquare$) across classes of confluent relational
frames, as well as the correspondence and modal definability (and undefinability) results for
relational frame classes, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.07348».Formula.IsDiaFree`, `Formula.IsBoxFree`, `Formula.IsBdiaFree`,
  `Formula.IsBboxFree`, `SemanticallyEquiv`, `IsDiaEliminable`, `IsBoxEliminable`,
  `IsBdiaEliminable`, `IsBboxEliminable`: Connective-free predicates and eliminability.
* `Papers.«arxiv-2606.07348».elimDia`, `elimBox`, `elimBdia`, `elimBbox`,
  `not_isDiaEliminable_C_bdu`, `not_isBoxEliminable_C_fbu`, `not_isBdiaEliminable_C_bdu`,
  `not_isBboxEliminable_C_fbu`: Eliminability over $\mathcal{C}_{\mathbf{f}}$ and
  $\mathcal{C}_{\mathbf{d}}$ and non-eliminability countermodels over $\mathcal{C}_{\mathbf{bdu}}$
  and $\mathcal{C}_{\mathbf{fbu}}$.
* `Papers.«arxiv-2606.07348».Frame.RespectsInferenceRule`, `CorrespondsToInferenceRule`,
  `IsModallyDefinableWRT`, `IsPositiveDefWRT`, `IsPositivelyDefinableWRT`, `IsNegativeDefWRT`,
  `IsNegativelyDefinableWRT`, `Table1Cond1`–`Table1Cond14`,
  `isPositiveDefWRT_table1_row1`–`isPositiveDefWRT_table1_row14`: Table 1 correspondences and
  modal/positive/negative definability and undefinability of frame classes.

## Source correspondence

* Section 4 (`\label{section:expressivity}`, lines 1640–1856): Propositions 20–21.
* Section 5 (`\label{section:miscellaneous}`, lines 1861–2590): Table 1 and Propositions 22–29.
-/

@[expose] public section

namespace Papers.arxiv_2606_07348

/-! ### Section 4.1: Connective-free formulas, semantic equivalence, and eliminability -/

/-- Predicate characterizing $\lozenge$-free formulas. -/
@[simp] def Formula.IsDiaFree : Formula → Prop
  | .var _ | .top | .bot => True
  | .imp A B | .coimp A B | .or A B | .and A B => A.IsDiaFree ∧ B.IsDiaFree
  | .box A | .bdia A | .bbox A => A.IsDiaFree | .dia _ => False

/-- Predicate characterizing $\square$-free formulas. -/
@[simp] def Formula.IsBoxFree : Formula → Prop
  | .var _ | .top | .bot => True
  | .imp A B | .coimp A B | .or A B | .and A B => A.IsBoxFree ∧ B.IsBoxFree
  | .dia A | .bdia A | .bbox A => A.IsBoxFree | .box _ => False

/-- Predicate characterizing $\blacklozenge$-free formulas. -/
@[simp] def Formula.IsBdiaFree : Formula → Prop
  | .var _ | .top | .bot => True
  | .imp A B | .coimp A B | .or A B | .and A B => A.IsBdiaFree ∧ B.IsBdiaFree
  | .dia A | .box A | .bbox A => A.IsBdiaFree | .bdia _ => False

/-- Predicate characterizing $\blacksquare$-free formulas. -/
@[simp] def Formula.IsBboxFree : Formula → Prop
  | .var _ | .top | .bot => True
  | .imp A B | .coimp A B | .or A B | .and A B => A.IsBboxFree ∧ B.IsBboxFree
  | .dia A | .box A | .bdia A => A.IsBboxFree | .bbox _ => False

/-- $\mathtt{tr}(A)$ is $\lozenge$-free if and only if $A$ is $\square$-free. -/
@[simp] theorem isDiaFree_tr_iff_isBoxFree (A : Formula) : A.tr.IsDiaFree ↔ A.IsBoxFree := by
  induction A <;> simp_all
/-- $\mathtt{tr}(A)$ is $\square$-free if and only if $A$ is $\lozenge$-free. -/
@[simp] theorem isBoxFree_tr_iff_isDiaFree (A : Formula) : A.tr.IsBoxFree ↔ A.IsDiaFree := by
  induction A <;> simp_all
/-- $\mathtt{tr}(A)$ is $\blacklozenge$-free if and only if $A$ is $\blacksquare$-free. -/
@[simp] theorem isBdiaFree_tr_iff_isBboxFree (A : Formula) : A.tr.IsBdiaFree ↔ A.IsBboxFree := by
  induction A <;> simp_all
/-- $\mathtt{tr}(A)$ is $\blacksquare$-free if and only if $A$ is $\blacklozenge$-free. -/
@[simp] theorem isBboxFree_tr_iff_isBdiaFree (A : Formula) : A.tr.IsBboxFree ↔ A.IsBdiaFree := by
  induction A <;> simp_all

theorem Formula.IsDiaFree.subst {A : Formula} {σ : Atom → Formula}
    (hA : A.IsDiaFree) (hσ : ∀ p, (σ p).IsDiaFree) : (A.subst σ).IsDiaFree := by
  induction A <;> simp_all
theorem Formula.IsBoxFree.subst {A : Formula} {σ : Atom → Formula}
    (hA : A.IsBoxFree) (hσ : ∀ p, (σ p).IsBoxFree) : (A.subst σ).IsBoxFree := by
  induction A <;> simp_all
theorem Formula.IsBdiaFree.subst {A : Formula} {σ : Atom → Formula}
    (hA : A.IsBdiaFree) (hσ : ∀ p, (σ p).IsBdiaFree) : (A.subst σ).IsBdiaFree := by
  induction A <;> simp_all
theorem Formula.IsBboxFree.subst {A : Formula} {σ : Atom → Formula}
    (hA : A.IsBboxFree) (hσ : ∀ p, (σ p).IsBboxFree) : (A.subst σ).IsBboxFree := by
  induction A <;> simp_all

/-- Semantic equivalence of formulas $A$ and $B$ over a class of frames $\mathcal{C}$. -/
def SemanticallyEquiv (C : Set Frame) (A B : Formula) : Prop :=
  ∀ F ∈ C, ∀ V : Valuation F, ∀ s : F.World, Satisfies ⟨F, V⟩ s A ↔ Satisfies ⟨F, V⟩ s B

@[refl] theorem SemanticallyEquiv.refl (C : Set Frame) (A : Formula) :
    SemanticallyEquiv C A A := fun _ _ _ _ ↦ Iff.rfl
@[symm] theorem SemanticallyEquiv.symm {C : Set Frame} {A B : Formula}
    (h : SemanticallyEquiv C A B) : SemanticallyEquiv C B A :=
  fun F hF V s ↦ (h F hF V s).symm
@[trans] theorem SemanticallyEquiv.trans {C : Set Frame} {A B D : Formula}
    (h1 : SemanticallyEquiv C A B) (h2 : SemanticallyEquiv C B D) :
    SemanticallyEquiv C A D :=
  fun F hF V s ↦ (h1 F hF V s).trans (h2 F hF V s)
theorem SemanticallyEquiv.mono {C₁ C₂ : Set Frame} (hsub : C₁ ⊆ C₂) {A B : Formula}
    (h : SemanticallyEquiv C₂ A B) : SemanticallyEquiv C₁ A B :=
  fun F hF ↦ h F (hsub hF)

/-- Semantic equivalence of $A$ and $B$ over $\mathcal{C}$ is equivalent to the joint class
validity of $(+, A \rightharpoonup B)$ and $(-, A \leftharpoondown B)$. -/
theorem semanticallyEquiv_iff_classValid (C : Set Frame) (A B : Formula) :
    SemanticallyEquiv C A B ↔
      ClassValid C (.pos, A.imp B) ∧ ClassValid C (.neg, A.coimp B) := by
  refine ⟨fun h ↦ ⟨fun F hF V ↦ (modelValid_pos_imp_iff ⟨F, V⟩ A B).mpr fun s ↦ (h F hF V s).mp,
    fun F hF V ↦ (modelValid_neg_coimp_iff ⟨F, V⟩ B A).mpr fun s ↦ (h F hF V s).mpr⟩,
    fun ⟨h1, h2⟩ F hF V s ↦ ⟨(modelValid_pos_imp_iff ⟨F, V⟩ A B).mp (h1 F hF V) s,
      (modelValid_neg_coimp_iff ⟨F, V⟩ B A).mp (h2 F hF V) s⟩⟩

/-- Duality for semantic equivalence under $\mathtt{tr}$ and $\mathcal{C}^{\mathtt{tr}}$. -/
theorem semanticallyEquiv_iff_trClass (C : Set Frame) (A B : Formula) :
    SemanticallyEquiv C A B ↔ SemanticallyEquiv (trClass C) A.tr B.tr := by
  rw [semanticallyEquiv_iff_classValid, semanticallyEquiv_iff_classValid,
    classValid_iff_tr C (.pos, A.imp B), classValid_iff_tr C (.neg, A.coimp B)]
  exact and_comm

/-- Induced valuation assigning to $p$ the truth set of $\sigma(p)$ in $\langle F, V \rangle$. -/
private def Valuation.subst {F : Frame} (V : Valuation F) (σ : Atom → Formula) : Valuation F where
  val p := {s | Satisfies ⟨F, V⟩ s (σ p)}
  isLeClosed _ _ _ hs hle := hs.mono hle

/-- Substitution lemma: $\langle F, V \rangle, s \models \sigma(A) \iff
\langle F, V^\sigma \rangle, s \models A$. -/
private theorem satisfies_subst_iff {F : Frame} (V : Valuation F) (σ : Atom → Formula)
    (A : Formula) (s : F.World) :
    Satisfies ⟨F, V⟩ s (A.subst σ) ↔ Satisfies ⟨F, V.subst σ⟩ s A := by
  induction A generalizing s <;> simp_all [Valuation.subst]

theorem SemanticallyEquiv.subst {C : Set Frame} {A B : Formula}
    (h : SemanticallyEquiv C A B) (σ : Atom → Formula) :
    SemanticallyEquiv C (A.subst σ) (B.subst σ) := by
  intro F hF V s; rw [satisfies_subst_iff, satisfies_subst_iff]; exact h F hF (V.subst σ) s

/-- $\lozenge$ is eliminable with respect to $\mathcal{C}$. -/
def IsDiaEliminable (C : Set Frame) : Prop :=
  ∀ A : Formula, ∃ B : Formula, B.IsDiaFree ∧ SemanticallyEquiv C A B
/-- $\square$ is eliminable with respect to $\mathcal{C}$. -/
def IsBoxEliminable (C : Set Frame) : Prop :=
  ∀ A : Formula, ∃ B : Formula, B.IsBoxFree ∧ SemanticallyEquiv C A B
/-- $\blacklozenge$ is eliminable with respect to $\mathcal{C}$. -/
def IsBdiaEliminable (C : Set Frame) : Prop :=
  ∀ A : Formula, ∃ B : Formula, B.IsBdiaFree ∧ SemanticallyEquiv C A B
/-- $\blacksquare$ is eliminable with respect to $\mathcal{C}$. -/
def IsBboxEliminable (C : Set Frame) : Prop :=
  ∀ A : Formula, ∃ B : Formula, B.IsBboxFree ∧ SemanticallyEquiv C A B

theorem IsDiaEliminable.mono {C₁ C₂ : Set Frame} (hsub : C₁ ⊆ C₂) (h : IsDiaEliminable C₂) :
    IsDiaEliminable C₁ := fun A ↦ let ⟨B, hB, heq⟩ := h A; ⟨B, hB, heq.mono hsub⟩
theorem IsBoxEliminable.mono {C₁ C₂ : Set Frame} (hsub : C₁ ⊆ C₂) (h : IsBoxEliminable C₂) :
    IsBoxEliminable C₁ := fun A ↦ let ⟨B, hB, heq⟩ := h A; ⟨B, hB, heq.mono hsub⟩
theorem IsBdiaEliminable.mono {C₁ C₂ : Set Frame} (hsub : C₁ ⊆ C₂) (h : IsBdiaEliminable C₂) :
    IsBdiaEliminable C₁ := fun A ↦ let ⟨B, hB, heq⟩ := h A; ⟨B, hB, heq.mono hsub⟩
theorem IsBboxEliminable.mono {C₁ C₂ : Set Frame} (hsub : C₁ ⊆ C₂) (h : IsBboxEliminable C₂) :
    IsBboxEliminable C₁ := fun A ↦ let ⟨B, hB, heq⟩ := h A; ⟨B, hB, heq.mono hsub⟩

@[simp] private def replaceDia (B₀ : Formula) : Formula → Formula
  | .var p => .var p | .top => .top | .bot => .bot
  | .imp A B => (replaceDia B₀ A).imp (replaceDia B₀ B)
  | .coimp A B => (replaceDia B₀ A).coimp (replaceDia B₀ B)
  | .or A B => (replaceDia B₀ A).or (replaceDia B₀ B)
  | .and A B => (replaceDia B₀ A).and (replaceDia B₀ B)
  | .dia A => B₀.subst (fun _ ↦ replaceDia B₀ A) | .box A => (replaceDia B₀ A).box
  | .bdia A => (replaceDia B₀ A).bdia | .bbox A => (replaceDia B₀ A).bbox

@[simp] private def replaceBdia (B₀ : Formula) : Formula → Formula
  | .var p => .var p | .top => .top | .bot => .bot
  | .imp A B => (replaceBdia B₀ A).imp (replaceBdia B₀ B)
  | .coimp A B => (replaceBdia B₀ A).coimp (replaceBdia B₀ B)
  | .or A B => (replaceBdia B₀ A).or (replaceBdia B₀ B)
  | .and A B => (replaceBdia B₀ A).and (replaceBdia B₀ B)
  | .dia A => (replaceBdia B₀ A).dia | .box A => (replaceBdia B₀ A).box
  | .bdia A => B₀.subst (fun _ ↦ replaceBdia B₀ A) | .bbox A => (replaceBdia B₀ A).bbox

/-- Eliminability of $\lozenge$ over $\mathcal{C}$ is equivalent to atomic eliminability of
$\lozenge p$ for all atoms $p$. -/
theorem isDiaEliminable_iff_forall_atom (C : Set Frame) :
    IsDiaEliminable C ↔
      ∀ p : Atom, ∃ B : Formula, B.IsDiaFree ∧ SemanticallyEquiv C (.dia (.var p)) B := by
  refine ⟨fun h p ↦ h (.dia (.var p)), fun h A ↦ ?_⟩
  rcases h 0 with ⟨B₀, hB₀, heq₀⟩
  refine ⟨replaceDia B₀ A, by induction A <;> simp_all [hB₀.subst], fun F hF V s ↦ ?_⟩
  induction A generalizing s with
  | dia A ih =>
    have hdia : Satisfies ⟨F, V⟩ s A.dia ↔ Satisfies ⟨F, V⟩ s (replaceDia B₀ A).dia := by
      simp [ih]
    exact hdia.trans (heq₀.subst (fun _ ↦ replaceDia B₀ A) F hF V s)
  | _ => simp_all

/-- Eliminability of $\lozenge$ on $\mathcal{C}$ iff $\square$ on $\mathcal{C}^{\mathtt{tr}}$. -/
theorem isDiaEliminable_iff_trClass_isBoxEliminable (C : Set Frame) :
    IsDiaEliminable C ↔ IsBoxEliminable (trClass C) := by
  refine ⟨fun h A ↦ ?_, fun h A ↦ ?_⟩
  · rcases h A.tr with ⟨B, hB, heq⟩
    exact ⟨B.tr, (isBoxFree_tr_iff_isDiaFree B).mpr hB,
      by simpa using (semanticallyEquiv_iff_trClass C A.tr B).mp heq⟩
  · rcases h A.tr with ⟨B, hB, heq⟩
    exact ⟨B.tr, (isDiaFree_tr_iff_isBoxFree B).mpr hB,
      by simpa using (semanticallyEquiv_iff_trClass (trClass C) A.tr B).mp heq⟩
/-- Eliminability of $\square$ on $\mathcal{C}$ iff $\lozenge$ on $\mathcal{C}^{\mathtt{tr}}$. -/
theorem isBoxEliminable_iff_trClass_isDiaEliminable (C : Set Frame) :
    IsBoxEliminable C ↔ IsDiaEliminable (trClass C) := by
  rw [isDiaEliminable_iff_trClass_isBoxEliminable, trClass_trClass]
/-- Eliminability of $\blacklozenge$ over $\mathcal{C}$ iff $\blacksquare$ over
$\mathcal{C}^{\mathtt{tr}}$. -/
theorem isBdiaEliminable_iff_trClass_isBboxEliminable (C : Set Frame) :
    IsBdiaEliminable C ↔ IsBboxEliminable (trClass C) := by
  refine ⟨fun h A ↦ ?_, fun h A ↦ ?_⟩
  · rcases h A.tr with ⟨B, hB, heq⟩
    exact ⟨B.tr, (isBboxFree_tr_iff_isBdiaFree B).mpr hB,
      by simpa using (semanticallyEquiv_iff_trClass C A.tr B).mp heq⟩
  · rcases h A.tr with ⟨B, hB, heq⟩
    exact ⟨B.tr, (isBdiaFree_tr_iff_isBboxFree B).mpr hB,
      by simpa using (semanticallyEquiv_iff_trClass (trClass C) A.tr B).mp heq⟩
/-- Eliminability of $\blacksquare$ over $\mathcal{C}$ iff $\blacklozenge$ over
$\mathcal{C}^{\mathtt{tr}}$. -/
theorem isBboxEliminable_iff_trClass_isBdiaEliminable (C : Set Frame) :
    IsBboxEliminable C ↔ IsBdiaEliminable (trClass C) := by
  rw [isBdiaEliminable_iff_trClass_isBboxEliminable, trClass_trClass]
/-- Eliminability of $\square$ over $\mathcal{C}$ iff atomic eliminability of $\square p$. -/
theorem isBoxEliminable_iff_forall_atom (C : Set Frame) :
    IsBoxEliminable C ↔
      ∀ p : Atom, ∃ B : Formula, B.IsBoxFree ∧ SemanticallyEquiv C (.box (.var p)) B := by
  rw [isBoxEliminable_iff_trClass_isDiaEliminable, isDiaEliminable_iff_forall_atom]
  refine forall_congr' fun p ↦ ⟨fun ⟨B, hB, heq⟩ ↦ ⟨B.tr, (isBoxFree_tr_iff_isDiaFree B).mpr hB,
    by simpa using (semanticallyEquiv_iff_trClass (trClass C) (.dia (.var p)) B).mp heq⟩,
    fun ⟨B, hB, heq⟩ ↦ ⟨B.tr, (isDiaFree_tr_iff_isBoxFree B).mpr hB,
    (semanticallyEquiv_iff_trClass C (.box (.var p)) B).mp heq⟩⟩
/-- Eliminability of $\blacklozenge$ over $\mathcal{C}$ iff atomic eliminability of
$\blacklozenge p$. -/
theorem isBdiaEliminable_iff_forall_atom (C : Set Frame) :
    IsBdiaEliminable C ↔
      ∀ p : Atom, ∃ B : Formula, B.IsBdiaFree ∧ SemanticallyEquiv C (.bdia (.var p)) B := by
  refine ⟨fun h p ↦ h (.bdia (.var p)), fun h A ↦ ?_⟩
  rcases h 0 with ⟨B₀, hB₀, heq₀⟩
  refine ⟨replaceBdia B₀ A, by induction A <;> simp_all [hB₀.subst], fun F hF V s ↦ ?_⟩
  induction A generalizing s with
  | bdia A ih =>
    have hbdia : Satisfies ⟨F, V⟩ s A.bdia ↔ Satisfies ⟨F, V⟩ s (replaceBdia B₀ A).bdia := by
      simp [ih]
    exact hbdia.trans (heq₀.subst (fun _ ↦ replaceBdia B₀ A) F hF V s)
  | _ => simp_all
/-- Eliminability of $\blacksquare$ over $\mathcal{C}$ iff atomic eliminability of
$\blacksquare p$. -/
theorem isBboxEliminable_iff_forall_atom (C : Set Frame) :
    IsBboxEliminable C ↔
      ∀ p : Atom, ∃ B : Formula, B.IsBboxFree ∧ SemanticallyEquiv C (.bbox (.var p)) B := by
  rw [isBboxEliminable_iff_trClass_isBdiaEliminable, isBdiaEliminable_iff_forall_atom]
  refine forall_congr' fun p ↦ ⟨fun ⟨B, hB, heq⟩ ↦ ⟨B.tr, (isBboxFree_tr_iff_isBdiaFree B).mpr hB,
    by simpa using (semanticallyEquiv_iff_trClass (trClass C) (.bdia (.var p)) B).mp heq⟩,
    fun ⟨B, hB, heq⟩ ↦ ⟨B.tr, (isBdiaFree_tr_iff_isBboxFree B).mpr hB,
    (semanticallyEquiv_iff_trClass C (.bbox (.var p)) B).mp heq⟩⟩

/-! ### Section 4.2: Eliminability over forward and downward confluent frames (Proposition 20) -/

/-- Over any model $M$, $s \models \blacklozenge A$ implies $s \models \lozenge A$. -/
theorem Satisfies.dia_of_bdia {M : Model} {s : M.toFrame.World} {A : Formula}
    (h : Satisfies M s A.bdia) : Satisfies M s A.dia :=
  let ⟨u, hsu, hu⟩ := h s (M.toFrame.le_refl s); ⟨s, M.toFrame.le_refl s, u, hsu, hu⟩

/-- Over any model $M$, $s \models \square A$ implies $s \models \blacksquare A$. -/
theorem Satisfies.bbox_of_box {M : Model} {s : M.toFrame.World} {A : Formula}
    (h : Satisfies M s A.box) : Satisfies M s A.bbox :=
  ⟨s, M.toFrame.le_refl s, h s (M.toFrame.le_refl s)⟩

/-- Over $F \in \mathcal{C}_{\mathbf{f}}$, $\lozenge A$ and $\blacklozenge A$ are equivalent. -/
theorem satisfies_dia_iff_bdia_of_mem_C_f {F : Frame} (hF : F ∈ C_f) (V : Valuation F)
    (s : F.World) (A : Formula) :
    Satisfies ⟨F, V⟩ s A.dia ↔ Satisfies ⟨F, V⟩ s A.bdia := by
  refine ⟨fun ⟨t, hts, u, htu, hu⟩ w hsw ↦ ?_, Satisfies.dia_of_bdia⟩
  rcases hF ⟨t, F.le_trans hts hsw, htu⟩ with ⟨v, hwv, huv⟩; exact ⟨v, hwv, hu.mono huv⟩

/-- Over $F \in \mathcal{C}_{\mathbf{d}}$, $\square A$ and $\blacksquare A$ are equivalent. -/
theorem satisfies_box_iff_bbox_of_mem_C_d {F : Frame} (hF : F ∈ C_d) (V : Valuation F)
    (s : F.World) (A : Formula) :
    Satisfies ⟨F, V⟩ s A.box ↔ Satisfies ⟨F, V⟩ s A.bbox := by
  refine ⟨Satisfies.bbox_of_box, fun ⟨t, hts, ht⟩ w hsw u hwu ↦ ?_⟩
  rcases hF ⟨w, F.le_trans hts hsw, hwu⟩ with ⟨v, htv, hvu⟩; exact (ht v htv).mono hvu

theorem classValid_C_all_pos_bdia_imp_dia (p : Atom) :
    ClassValid C_all (.pos, (Formula.var p).bdia.imp (Formula.var p).dia) :=
  fun F _ V ↦ (modelValid_pos_imp_iff ⟨F, V⟩ _ _).mpr fun _ ↦ Satisfies.dia_of_bdia
theorem classValid_C_all_neg_dia_coimp_bdia (p : Atom) :
    ClassValid C_all (.neg, (Formula.var p).dia.coimp (Formula.var p).bdia) :=
  (classValid_neg_coimp_iff_pos_imp C_all _ _).mpr (classValid_C_all_pos_bdia_imp_dia p)
theorem classValid_C_f_pos_dia_imp_bdia (p : Atom) :
    ClassValid C_f (.pos, (Formula.var p).dia.imp (Formula.var p).bdia) :=
  fun F hF V ↦ (modelValid_pos_imp_iff ⟨F, V⟩ _ _).mpr fun s ↦
    (satisfies_dia_iff_bdia_of_mem_C_f hF V s (.var p)).mp
theorem classValid_C_f_neg_bdia_coimp_dia (p : Atom) :
    ClassValid C_f (.neg, (Formula.var p).bdia.coimp (Formula.var p).dia) :=
  (classValid_neg_coimp_iff_pos_imp C_f _ _).mpr (classValid_C_f_pos_dia_imp_bdia p)
theorem classValid_C_all_pos_box_imp_bbox (p : Atom) :
    ClassValid C_all (.pos, (Formula.var p).box.imp (Formula.var p).bbox) :=
  fun F _ V ↦ (modelValid_pos_imp_iff ⟨F, V⟩ _ _).mpr fun _ ↦ Satisfies.bbox_of_box
theorem classValid_C_all_neg_bbox_coimp_box (p : Atom) :
    ClassValid C_all (.neg, (Formula.var p).bbox.coimp (Formula.var p).box) :=
  (classValid_neg_coimp_iff_pos_imp C_all _ _).mpr (classValid_C_all_pos_box_imp_bbox p)
theorem classValid_C_d_pos_bbox_imp_box (p : Atom) :
    ClassValid C_d (.pos, (Formula.var p).bbox.imp (Formula.var p).box) :=
  fun F hF V ↦ (modelValid_pos_imp_iff ⟨F, V⟩ _ _).mpr fun s ↦
    (satisfies_box_iff_bbox_of_mem_C_d hF V s (.var p)).mpr
theorem classValid_C_d_neg_box_coimp_bbox (p : Atom) :
    ClassValid C_d (.neg, (Formula.var p).box.coimp (Formula.var p).bbox) :=
  (classValid_neg_coimp_iff_pos_imp C_d _ _).mpr (classValid_C_d_pos_bbox_imp_box p)

/-- Recursive translation replacing every occurrence of $\lozenge$ by $\blacklozenge$. -/
@[simp] def elimDia : Formula → Formula
  | .var p => .var p | .top => .top | .bot => .bot
  | .imp A B => (elimDia A).imp (elimDia B) | .coimp A B => (elimDia A).coimp (elimDia B)
  | .or A B => (elimDia A).or (elimDia B) | .and A B => (elimDia A).and (elimDia B)
  | .dia A | .bdia A => (elimDia A).bdia | .box A => (elimDia A).box | .bbox A => (elimDia A).bbox

/-- Recursive translation replacing every occurrence of $\square$ by $\blacksquare$. -/
@[simp] def elimBox : Formula → Formula
  | .var p => .var p | .top => .top | .bot => .bot
  | .imp A B => (elimBox A).imp (elimBox B) | .coimp A B => (elimBox A).coimp (elimBox B)
  | .or A B => (elimBox A).or (elimBox B) | .and A B => (elimBox A).and (elimBox B)
  | .dia A => (elimBox A).dia | .bdia A => (elimBox A).bdia | .box A | .bbox A => (elimBox A).bbox

/-- Recursive translation replacing every occurrence of $\blacklozenge$ by $\lozenge$. -/
@[simp] def elimBdia : Formula → Formula
  | .var p => .var p | .top => .top | .bot => .bot
  | .imp A B => (elimBdia A).imp (elimBdia B) | .coimp A B => (elimBdia A).coimp (elimBdia B)
  | .or A B => (elimBdia A).or (elimBdia B) | .and A B => (elimBdia A).and (elimBdia B)
  | .dia A | .bdia A => (elimBdia A).dia | .box A => (elimBdia A).box | .bbox A => (elimBdia A).bbox

/-- Recursive translation replacing every occurrence of $\blacksquare$ by $\square$. -/
@[simp] def elimBbox : Formula → Formula
  | .var p => .var p | .top => .top | .bot => .bot
  | .imp A B => (elimBbox A).imp (elimBbox B) | .coimp A B => (elimBbox A).coimp (elimBbox B)
  | .or A B => (elimBbox A).or (elimBbox B) | .and A B => (elimBbox A).and (elimBbox B)
  | .dia A => (elimBbox A).dia | .bdia A => (elimBbox A).bdia | .box A | .bbox A => (elimBbox A).box

@[simp] theorem isDiaFree_elimDia (A : Formula) : (elimDia A).IsDiaFree := by
  induction A <;> simp_all
@[simp] theorem isBoxFree_elimBox (A : Formula) : (elimBox A).IsBoxFree := by
  induction A <;> simp_all
@[simp] theorem isBdiaFree_elimBdia (A : Formula) : (elimBdia A).IsBdiaFree := by
  induction A <;> simp_all
@[simp] theorem isBboxFree_elimBbox (A : Formula) : (elimBbox A).IsBboxFree := by
  induction A <;> simp_all

theorem semanticallyEquiv_C_f_elimDia (A : Formula) : SemanticallyEquiv C_f A (elimDia A) := by
  intro F hF V s; induction A generalizing s with
  | dia A ihA => rw [elimDia, satisfies_dia_iff_bdia_of_mem_C_f hF V s A]; simp [ihA]
  | _ => simp_all
theorem semanticallyEquiv_C_f_elimBdia (A : Formula) : SemanticallyEquiv C_f A (elimBdia A) := by
  intro F hF V s; induction A generalizing s with
  | bdia A ihA => rw [elimBdia, ← satisfies_dia_iff_bdia_of_mem_C_f hF V s A]; simp [ihA]
  | _ => simp_all
theorem semanticallyEquiv_C_d_elimBox (A : Formula) : SemanticallyEquiv C_d A (elimBox A) := by
  intro F hF V s; induction A generalizing s with
  | box A ihA => rw [elimBox, satisfies_box_iff_bbox_of_mem_C_d hF V s A]; simp [ihA]
  | _ => simp_all
theorem semanticallyEquiv_C_d_elimBbox (A : Formula) : SemanticallyEquiv C_d A (elimBbox A) := by
  intro F hF V s; induction A generalizing s with
  | bbox A ihA => rw [elimBbox, ← satisfies_box_iff_bbox_of_mem_C_d hF V s A]; simp [ihA]
  | _ => simp_all

/-- $\lozenge$ is eliminable with respect to $\mathcal{C}_{\mathbf{f}}$. -/
theorem isDiaEliminable_C_f : IsDiaEliminable C_f :=
  fun A ↦ ⟨elimDia A, isDiaFree_elimDia A, semanticallyEquiv_C_f_elimDia A⟩
/-- $\square$ is eliminable with respect to $\mathcal{C}_{\mathbf{d}}$. -/
theorem isBoxEliminable_C_d : IsBoxEliminable C_d :=
  fun A ↦ ⟨elimBox A, isBoxFree_elimBox A, semanticallyEquiv_C_d_elimBox A⟩
/-- $\blacklozenge$ is eliminable with respect to $\mathcal{C}_{\mathbf{f}}$. -/
theorem isBdiaEliminable_C_f : IsBdiaEliminable C_f :=
  fun A ↦ ⟨elimBdia A, isBdiaFree_elimBdia A, semanticallyEquiv_C_f_elimBdia A⟩
/-- $\blacksquare$ is eliminable with respect to $\mathcal{C}_{\mathbf{d}}$. -/
theorem isBboxEliminable_C_d : IsBboxEliminable C_d :=
  fun A ↦ ⟨elimBbox A, isBboxFree_elimBbox A, semanticallyEquiv_C_d_elimBbox A⟩

theorem isDiaEliminable_C_fd : IsDiaEliminable C_fd :=
  isDiaEliminable_C_f.mono Set.inter_subset_left
theorem isBoxEliminable_C_fd : IsBoxEliminable C_fd :=
  isBoxEliminable_C_d.mono Set.inter_subset_right
theorem isBdiaEliminable_C_fd : IsBdiaEliminable C_fd :=
  isBdiaEliminable_C_f.mono Set.inter_subset_left
theorem isBboxEliminable_C_fd : IsBboxEliminable C_fd :=
  isBboxEliminable_C_d.mono Set.inter_subset_right
theorem isDiaEliminable_C_fdu : IsDiaEliminable C_fdu :=
  isDiaEliminable_C_fd.mono Set.inter_subset_left
theorem isBoxEliminable_C_fdu : IsBoxEliminable C_fdu :=
  isBoxEliminable_C_fd.mono Set.inter_subset_left
theorem isBdiaEliminable_C_fb : IsBdiaEliminable C_fb :=
  isBdiaEliminable_C_f.mono Set.inter_subset_left
theorem isBboxEliminable_C_du : IsBboxEliminable C_du :=
  isBboxEliminable_C_d.mono Set.inter_subset_left
theorem isDiaEliminable_C_fbdu : IsDiaEliminable C_fbdu :=
  isDiaEliminable_C_f.mono fun _ h ↦ h.1.1.1
theorem isBoxEliminable_C_fbdu : IsBoxEliminable C_fbdu :=
  isBoxEliminable_C_d.mono fun _ h ↦ h.1.2
theorem isBdiaEliminable_C_fbdu : IsBdiaEliminable C_fbdu :=
  isBdiaEliminable_C_f.mono fun _ h ↦ h.1.1.1
theorem isBboxEliminable_C_fbdu : IsBboxEliminable C_fbdu :=
  isBboxEliminable_C_d.mono fun _ h ↦ h.1.2

/-! ### Section 4.3: Non-eliminability countermodels (Proposition 21) -/

private abbrev IsConfluentF {W : Type} (le R : W → W → Prop) : Prop :=
  ∀ ⦃s t : W⦄, (∃ u, le u s ∧ R u t) → ∃ u, R s u ∧ le t u
private abbrev IsConfluentB {W : Type} (le R : W → W → Prop) : Prop :=
  ∀ ⦃s t : W⦄, (∃ u, R s u ∧ le u t) → ∃ u, le s u ∧ R u t
private abbrev IsConfluentD {W : Type} (le R : W → W → Prop) : Prop :=
  ∀ ⦃s t : W⦄, (∃ u, le s u ∧ R u t) → ∃ u, R s u ∧ le u t
private abbrev IsConfluentU {W : Type} (le R : W → W → Prop) : Prop :=
  ∀ ⦃s t : W⦄, (∃ u, R s u ∧ le t u) → ∃ u, le u s ∧ R u t
private abbrev IsConfluentFD {W : Type} (le R : W → W → Prop) : Prop :=
  IsConfluentF le R ∧ IsConfluentD le R
private abbrev IsConfluentBDU {W : Type} (le R : W → W → Prop) : Prop :=
  (IsConfluentB le R ∧ IsConfluentD le R) ∧ IsConfluentU le R
private abbrev IsConfluentFBDU {W : Type} (le R : W → W → Prop) : Prop :=
  ((IsConfluentF le R ∧ IsConfluentB le R) ∧ IsConfluentD le R) ∧ IsConfluentU le R

@[simp] theorem trClass_C_bdu : trClass C_bdu = C_fbu := by
  ext F; rw [mem_trClass_iff]
  change F.tr ∈ C_b ∩ C_d ∩ C_u ↔ F ∈ C_f ∩ C_b ∩ C_u
  simp only [Set.mem_inter_iff,
    ← mem_C_u_iff_tr_mem_C_b, ← mem_C_f_iff_tr_mem_C_d, ← mem_C_b_iff_tr_mem_C_u]
  tauto

@[simp] theorem trClass_C_fbu : trClass C_fbu = C_bdu := by
  rw [← trClass_C_bdu, trClass_trClass]

/-- Preorder on `Fin 5` ($a=0, b=1, c=2, d=3, e=4$) generated by $a \le c \le e$ and $b \le d$. -/
def counterLe5 (s t : Fin 5) : Prop :=
  s = t ∨ (s = 0 ∧ (t = 2 ∨ t = 4)) ∨ (s = 1 ∧ t = 3) ∨ (s = 2 ∧ t = 4)
  deriving Decidable
/-- First accessibility relation $R'$ on `Fin 5` with edges $(a,b), (a,d), (c,d)$. -/
def counterRelDia1 (s t : Fin 5) : Prop :=
  (s = 0 ∧ (t = 1 ∨ t = 3)) ∨ (s = 2 ∧ t = 3)
  deriving Decidable
/-- Second accessibility relation $R''$ on `Fin 5` with edges $(a,b), (c,d)$. -/
def counterRelDia2 (s t : Fin 5) : Prop :=
  (s = 0 ∧ t = 1) ∨ (s = 2 ∧ t = 3)
  deriving Decidable

private theorem counterRelDia2_sub {s t : Fin 5} (h : counterRelDia2 s t) :
    counterRelDia1 s t := by decide +revert

/-- First 5-world countermodel frame $(W', \le', R') \in \mathcal{C}_{\mathbf{bdu}}$. -/
abbrev counterFrameDia1 : Frame :=
  ⟨Fin 5, ⟨0⟩, counterLe5, counterRelDia1, by decide, by decide +revert⟩
/-- Second 5-world countermodel frame $(W'', \le'', R'') \in \mathcal{C}_{\mathbf{bdu}}$. -/
abbrev counterFrameDia2 : Frame :=
  ⟨Fin 5, ⟨0⟩, counterLe5, counterRelDia2, by decide, by decide +revert⟩

theorem counterFrameDia1_mem_C_bdu : counterFrameDia1 ∈ C_bdu := by
  change IsConfluentBDU counterLe5 counterRelDia1; decide
theorem counterFrameDia2_mem_C_bdu : counterFrameDia2 ∈ C_bdu := by
  change IsConfluentBDU counterLe5 counterRelDia2; decide

theorem isLeClosed_counterLe5_singleton3 : IsLeClosed counterLe5 ({3} : Set (Fin 5)) := by
  change ∀ ⦃s t : Fin 5⦄, s ∈ ({3} : Set (Fin 5)) → counterLe5 s t → t ∈ ({3} : Set (Fin 5))
  decide

/-- Model $M'$ on `counterFrameDia1` with valuation $V'(p) = \{d\} = \{3\}$. -/
abbrev counterModelDia1 : Model :=
  ⟨counterFrameDia1, ⟨fun _ ↦ {3}, fun _ ↦ isLeClosed_counterLe5_singleton3⟩⟩
/-- Model $M''$ on `counterFrameDia2` with valuation $V''(p) = \{d\} = \{3\}$. -/
abbrev counterModelDia2 : Model :=
  ⟨counterFrameDia2, ⟨fun _ ↦ {3}, fun _ ↦ isLeClosed_counterLe5_singleton3⟩⟩

/-- Every $\lozenge$-free formula $A$ has the same truth value at every world
$s \in \mathrm{Fin}\ 5$ in `counterModelDia1` and `counterModelDia2`. -/
theorem satisfies_counterModelDia1_iff_counterModelDia2 {A : Formula} (hA : A.IsDiaFree)
    (s : Fin 5) :
    Satisfies counterModelDia1 s A ↔ Satisfies counterModelDia2 s A := by
  induction A generalizing s with
  | var _ | top | bot => rfl
  | imp A B ihA ihB | coimp A B ihA ihB | or A B ihA ihB | and A B ihA ihB =>
    simp [ihA hA.1, ihB hA.2]
  | dia _ => exact False.elim hA
  | box A ihA =>
    refine ⟨fun h t hst u htu ↦ (ihA hA u).mp (h t hst u (counterRelDia2_sub htu)),
      fun h t hst u htu ↦ (ihA hA u).mpr ?_⟩
    rcases htu with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
    · exact h 0 hst 1 (Or.inl ⟨rfl, rfl⟩)
    · exact h 2 (counterFrameDia2.le_trans hst (by decide)) 3 (Or.inr ⟨rfl, rfl⟩)
    · exact h 2 hst 3 (Or.inr ⟨rfl, rfl⟩)
  | bdia A ihA =>
    refine ⟨fun h t hst ↦ ?_, fun h t hst ↦ ?_⟩
    · rcases h t hst with ⟨u, htu, hu⟩
      rcases htu with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨1, Or.inl ⟨rfl, rfl⟩, (ihA hA 1).mp hu⟩
      · rcases h 4 (counterFrameDia1.le_trans hst (by decide)) with ⟨v, h4v, _⟩
        exact False.elim ((by decide : ∀ v : Fin 5, ¬ counterRelDia1 4 v) v h4v)
      · exact ⟨3, Or.inr ⟨rfl, rfl⟩, (ihA hA 3).mp hu⟩
    · rcases h t hst with ⟨u, htu, hu⟩; exact ⟨u, counterRelDia2_sub htu, (ihA hA u).mpr hu⟩
  | bbox A ihA =>
    refine exists_congr fun t ↦ and_congr_right fun _ ↦
      ⟨fun h u htu ↦ (ihA hA u).mp (h u (counterRelDia2_sub htu)), fun h u htu ↦ ?_⟩
    rcases htu with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
    · exact (ihA hA 1).mpr (h 1 (Or.inl ⟨rfl, rfl⟩))
    · exact ((ihA hA 1).mpr (h 1 (Or.inl ⟨rfl, rfl⟩))).mono (by decide : counterLe5 1 3)
    · exact (ihA hA 3).mpr (h 3 (Or.inr ⟨rfl, rfl⟩))

theorem satisfies_counterModelDia1_dia_var (p : Atom) :
    Satisfies counterModelDia1 0 (.dia (.var p)) :=
  ⟨0, by decide, 3, Or.inl ⟨rfl, Or.inr rfl⟩, rfl⟩

theorem not_satisfies_counterModelDia2_dia_var (p : Atom) :
    ¬ Satisfies counterModelDia2 0 (.dia (.var p)) := by
  rintro ⟨t, ht0, u, htu, hu⟩
  have ht : t = 0 := (by decide : ∀ t : Fin 5, counterLe5 t 0 → t = 0) t ht0; subst ht
  have hu1 : u = 1 := (by decide : ∀ u : Fin 5, counterRelDia2 0 u → u = 1) u htu; subst hu1
  exact (by decide : (1 : Fin 5) ≠ 3) hu

/-- $\lozenge$ is not eliminable with respect to $\mathcal{C}_{\mathbf{bdu}}$. -/
theorem not_isDiaEliminable_C_bdu : ¬ IsDiaEliminable C_bdu := by
  intro h; rcases h (.dia (.var 0)) with ⟨B, hB, heq⟩
  have h1 := (heq counterFrameDia1 counterFrameDia1_mem_C_bdu counterModelDia1.valuation 0).mp
    (satisfies_counterModelDia1_dia_var 0)
  have h2 := (satisfies_counterModelDia1_iff_counterModelDia2 hB 0).mp h1
  exact not_satisfies_counterModelDia2_dia_var 0
    ((heq counterFrameDia2 counterFrameDia2_mem_C_bdu counterModelDia2.valuation 0).mpr h2)

/-- $\square$ is not eliminable with respect to $\mathcal{C}_{\mathbf{fbu}}$. -/
theorem not_isBoxEliminable_C_fbu : ¬ IsBoxEliminable C_fbu := by
  rw [isBoxEliminable_iff_trClass_isDiaEliminable, trClass_C_fbu]; exact not_isDiaEliminable_C_bdu

/-- Preorder on `Fin 6` ($a=0, b=1, c=2, d=3, e=4, f=5$) generated by $a \le c \le e$ and
$b \le d \le f$. -/
def counterLe6 (s t : Fin 6) : Prop :=
  s = t ∨ (s = 0 ∧ (t = 2 ∨ t = 4)) ∨ (s = 2 ∧ t = 4) ∨
    (s = 1 ∧ (t = 3 ∨ t = 5)) ∨ (s = 3 ∧ t = 5)
  deriving Decidable
/-- First accessibility relation $R'$ on `Fin 6` with edges
$(a,b), (a,d), (a,f), (c,d), (c,f), (e,f)$. -/
def counterRelBdia1 (s t : Fin 6) : Prop :=
  (s = 0 ∧ (t = 1 ∨ t = 3 ∨ t = 5)) ∨ (s = 2 ∧ (t = 3 ∨ t = 5)) ∨ (s = 4 ∧ t = 5)
  deriving Decidable
/-- Second accessibility relation $R''$ on `Fin 6` with edges
$(a,b), (a,d), (a,f), (c,d), (e,f)$. -/
def counterRelBdia2 (s t : Fin 6) : Prop :=
  (s = 0 ∧ (t = 1 ∨ t = 3 ∨ t = 5)) ∨ (s = 2 ∧ t = 3) ∨ (s = 4 ∧ t = 5)
  deriving Decidable

private theorem counterRelBdia2_sub {s t : Fin 6} (h : counterRelBdia2 s t) :
    counterRelBdia1 s t := by decide +revert

/-- First 6-world countermodel frame $(W', \le', R') \in \mathcal{C}_{\mathbf{bdu}}$. -/
abbrev counterFrameBdia1 : Frame :=
  ⟨Fin 6, ⟨0⟩, counterLe6, counterRelBdia1, by decide, by decide +revert⟩
/-- Second 6-world countermodel frame $(W'', \le'', R'') \in \mathcal{C}_{\mathbf{bdu}}$. -/
abbrev counterFrameBdia2 : Frame :=
  ⟨Fin 6, ⟨0⟩, counterLe6, counterRelBdia2, by decide, by decide +revert⟩

theorem counterFrameBdia1_mem_C_bdu : counterFrameBdia1 ∈ C_bdu := by
  change IsConfluentBDU counterLe6 counterRelBdia1; decide
theorem counterFrameBdia2_mem_C_bdu : counterFrameBdia2 ∈ C_bdu := by
  change IsConfluentBDU counterLe6 counterRelBdia2; decide

theorem isLeClosed_counterLe6_singleton5 : IsLeClosed counterLe6 ({5} : Set (Fin 6)) := by
  change ∀ ⦃s t : Fin 6⦄, s ∈ ({5} : Set (Fin 6)) → counterLe6 s t → t ∈ ({5} : Set (Fin 6))
  decide

/-- Model $M'$ on `counterFrameBdia1` with valuation $V'(p) = \{f\} = \{5\}$. -/
abbrev counterModelBdia1 : Model :=
  ⟨counterFrameBdia1, ⟨fun _ ↦ {5}, fun _ ↦ isLeClosed_counterLe6_singleton5⟩⟩
/-- Model $M''$ on `counterFrameBdia2` with valuation $V''(p) = \{f\} = \{5\}$. -/
abbrev counterModelBdia2 : Model :=
  ⟨counterFrameBdia2, ⟨fun _ ↦ {5}, fun _ ↦ isLeClosed_counterLe6_singleton5⟩⟩

/-- Every $\blacklozenge$-free formula $A$ has the same truth value at every world
$s \in \mathrm{Fin}\ 6$ in `counterModelBdia1` and `counterModelBdia2`. -/
theorem satisfies_counterModelBdia1_iff_counterModelBdia2 {A : Formula} (hA : A.IsBdiaFree)
    (s : Fin 6) :
    Satisfies counterModelBdia1 s A ↔ Satisfies counterModelBdia2 s A := by
  induction A generalizing s with
  | var _ | top | bot => rfl
  | imp A B ihA ihB | coimp A B ihA ihB | or A B ihA ihB | and A B ihA ihB =>
    simp [ihA hA.1, ihB hA.2]
  | bdia _ => exact False.elim hA
  | dia A ihA =>
    refine ⟨fun ⟨t, hts, u, htu, hu⟩ ↦ ?_,
      fun ⟨t, hts, u, htu, hu⟩ ↦ ⟨t, hts, u, counterRelBdia2_sub htu, (ihA hA u).mpr hu⟩⟩
    have hu' := (ihA hA u).mp hu
    rcases htu with ⟨rfl, h0⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, hts, u, Or.inl ⟨rfl, h0⟩, hu'⟩
    · exact ⟨2, hts, 3, Or.inr (Or.inl ⟨rfl, rfl⟩), hu'⟩
    · exact ⟨0, counterFrameBdia2.le_trans (by decide) hts, 5,
        Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩, hu'⟩
    · exact ⟨4, hts, 5, Or.inr (Or.inr ⟨rfl, rfl⟩), hu'⟩
  | box A ihA =>
    refine ⟨fun h t hst u htu ↦ (ihA hA u).mp (h t hst u (counterRelBdia2_sub htu)),
      fun h t hst u htu ↦ (ihA hA u).mpr ?_⟩
    rcases htu with ⟨rfl, h0⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
    · exact h 0 hst u (Or.inl ⟨rfl, h0⟩)
    · exact h 2 hst 3 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact h 4 (counterFrameBdia2.le_trans hst (by decide)) 5 (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact h 4 hst 5 (Or.inr (Or.inr ⟨rfl, rfl⟩))
  | bbox A ihA =>
    refine exists_congr fun t ↦ and_congr_right fun _ ↦
      ⟨fun h u htu ↦ (ihA hA u).mp (h u (counterRelBdia2_sub htu)), fun h u htu ↦ ?_⟩
    rcases htu with ⟨rfl, h0⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
    · exact (ihA hA u).mpr (h u (Or.inl ⟨rfl, h0⟩))
    · exact (ihA hA 3).mpr (h 3 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact ((ihA hA 3).mpr (h 3 (Or.inr (Or.inl ⟨rfl, rfl⟩)))).mono
        (by decide : counterLe6 3 5)
    · exact (ihA hA 5).mpr (h 5 (Or.inr (Or.inr ⟨rfl, rfl⟩)))

theorem satisfies_counterModelBdia1_bdia_var (p : Atom) :
    Satisfies counterModelBdia1 0 (.bdia (.var p)) := by
  intro t h0t
  have ht : t = 0 ∨ t = 2 ∨ t = 4 :=
    (by decide : ∀ t : Fin 6, counterLe6 0 t → t = 0 ∨ t = 2 ∨ t = 4) t h0t
  rcases ht with rfl | rfl | rfl
  · exact ⟨5, Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩, rfl⟩
  · exact ⟨5, Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩), rfl⟩
  · exact ⟨5, Or.inr (Or.inr ⟨rfl, rfl⟩), rfl⟩

theorem not_satisfies_counterModelBdia2_bdia_var (p : Atom) :
    ¬ Satisfies counterModelBdia2 0 (.bdia (.var p)) := by
  intro h; rcases h 2 (by decide) with ⟨u, h2u, hu⟩
  have hu3 : u = 3 := (by decide : ∀ u : Fin 6, counterRelBdia2 2 u → u = 3) u h2u; subst hu3
  exact (by decide : (3 : Fin 6) ≠ 5) hu

/-- $\blacklozenge$ is not eliminable with respect to $\mathcal{C}_{\mathbf{bdu}}$. -/
theorem not_isBdiaEliminable_C_bdu : ¬ IsBdiaEliminable C_bdu := by
  intro h; rcases h (.bdia (.var 0)) with ⟨B, hB, heq⟩
  have h1 := (heq counterFrameBdia1 counterFrameBdia1_mem_C_bdu counterModelBdia1.valuation 0).mp
    (satisfies_counterModelBdia1_bdia_var 0)
  have h2 := (satisfies_counterModelBdia1_iff_counterModelBdia2 hB 0).mp h1
  exact not_satisfies_counterModelBdia2_bdia_var 0
    ((heq counterFrameBdia2 counterFrameBdia2_mem_C_bdu counterModelBdia2.valuation 0).mpr h2)

/-- $\blacksquare$ is not eliminable with respect to $\mathcal{C}_{\mathbf{fbu}}$. -/
theorem not_isBboxEliminable_C_fbu : ¬ IsBboxEliminable C_fbu := by
  rw [isBboxEliminable_iff_trClass_isBdiaEliminable, trClass_C_fbu]
  exact not_isBdiaEliminable_C_bdu

theorem not_isDiaEliminable_C_all : ¬ IsDiaEliminable C_all :=
  fun h ↦ not_isDiaEliminable_C_bdu (h.mono (Set.subset_univ _))
theorem not_isBoxEliminable_C_all : ¬ IsBoxEliminable C_all :=
  fun h ↦ not_isBoxEliminable_C_fbu (h.mono (Set.subset_univ _))
theorem not_isBdiaEliminable_C_all : ¬ IsBdiaEliminable C_all :=
  fun h ↦ not_isBdiaEliminable_C_bdu (h.mono (Set.subset_univ _))
theorem not_isBboxEliminable_C_all : ¬ IsBboxEliminable C_all :=
  fun h ↦ not_isBboxEliminable_C_fbu (h.mono (Set.subset_univ _))

/-! ### Section 5.1: Modal, positive, and negative definability of frame classes -/

/-- A frame $F$ respects an inference rule $r$ if validity of all premises implies validity of the
conclusion. -/
def Frame.RespectsInferenceRule (F : Frame) (r : InferenceRule) : Prop :=
  (∀ φ ∈ r.premises, FrameValid F φ) → FrameValid F r.conclusion
/-- A class $\mathcal{C}$ of frames corresponds to an inference rule $r$ with respect to
$\mathcal{D}$. -/
def CorrespondsToInferenceRule (C D : Set Frame) (r : InferenceRule) : Prop :=
  ∀ F ∈ D, F.RespectsInferenceRule r ↔ F ∈ C
/-- $\mathcal{C}$ is modally definable with respect to $\mathcal{D}$. -/
def IsModallyDefinableWRT (C D : Set Frame) : Prop :=
  ∃ r : InferenceRule, CorrespondsToInferenceRule C D r
/-- $(\beta, B)$ is a positive definition of $\mathcal{C}$ with respect to $\mathcal{D}$. -/
def IsPositiveDefWRT (C D : Set Frame) (φ : SignedFormula) : Prop :=
  CorrespondsToInferenceRule C D ⟨[], φ⟩
/-- $\mathcal{C}$ is positively definable with respect to $\mathcal{D}$. -/
def IsPositivelyDefinableWRT (C D : Set Frame) : Prop :=
  ∃ φ : SignedFormula, IsPositiveDefWRT C D φ
/-- $L$ is a negative definition of $\mathcal{C}$ with respect to $\mathcal{D}$. -/
def IsNegativeDefWRT (C D : Set Frame) (L : List SignedFormula) : Prop :=
  CorrespondsToInferenceRule C D ⟨L, (.neg, .top)⟩ ∨
    CorrespondsToInferenceRule C D ⟨L, (.pos, .bot)⟩
/-- $\mathcal{C}$ is negatively definable with respect to $\mathcal{D}$. -/
def IsNegativelyDefinableWRT (C D : Set Frame) : Prop :=
  ∃ L : List SignedFormula, IsNegativeDefWRT C D L

@[simp] theorem Frame.respectsInferenceRule_nil (F : Frame) (φ : SignedFormula) :
    F.RespectsInferenceRule ⟨[], φ⟩ ↔ FrameValid F φ := by
  simp [Frame.RespectsInferenceRule]
theorem isPositiveDefWRT_iff (C D : Set Frame) (φ : SignedFormula) :
    IsPositiveDefWRT C D φ ↔ ∀ F ∈ D, FrameValid F φ ↔ F ∈ C := by
  simp [IsPositiveDefWRT, CorrespondsToInferenceRule]
theorem isPositiveDefWRT_C_all_iff (C : Set Frame) (φ : SignedFormula) :
    IsPositiveDefWRT C C_all φ ↔ ∀ F : Frame, FrameValid F φ ↔ F ∈ C := by
  rw [isPositiveDefWRT_iff]
  exact ⟨fun h F ↦ h F (Set.mem_univ F), fun h F _ ↦ h F⟩
theorem IsPositivelyDefinableWRT.isModallyDefinableWRT {C D : Set Frame}
    (h : IsPositivelyDefinableWRT C D) : IsModallyDefinableWRT C D :=
  let ⟨φ, hφ⟩ := h; ⟨⟨[], φ⟩, hφ⟩
theorem IsNegativelyDefinableWRT.isModallyDefinableWRT {C D : Set Frame}
    (h : IsNegativelyDefinableWRT C D) : IsModallyDefinableWRT C D := by
  rcases h with ⟨L, hL | hL⟩
  · exact ⟨⟨L, (.neg, .top)⟩, hL⟩
  · exact ⟨⟨L, (.pos, .bot)⟩, hL⟩
theorem IsModallyDefinableWRT.mono {C D₁ D₂ : Set Frame} (hsub : D₁ ⊆ D₂)
    (h : IsModallyDefinableWRT C D₂) : IsModallyDefinableWRT C D₁ :=
  let ⟨r, hr⟩ := h; ⟨r, fun F hF ↦ hr F (hsub hF)⟩


/-! ### Section 5.2: Table 1 correspondences and positive definability (Propositions 22–24) -/

/-- Principal $\le$-closed valuation on $F$ at world $s$, assigning $\{v \mid s \le v\}$ to every
atom. -/
def principalValuation (F : Frame) (s : F.World) : Valuation F where
  val _ := {v | F.le s v}
  isLeClosed _ _ _ hsv hvt := F.le_trans hsv hvt

@[simp] theorem mem_principalValuation_val (F : Frame) (s v : F.World) (p : Atom) :
    v ∈ (principalValuation F s).val p ↔ F.le s v := Iff.rfl
theorem satisfies_principalValuation_var (F : Frame) (s v : F.World) (p : Atom) :
    Satisfies ⟨F, principalValuation F s⟩ v (.var p) ↔ F.le s v := Iff.rfl

/-- Condition 1 of Table 1: $\forall s, \exists t, s ({\ge} \circ R) t$. -/
def Table1Cond1 (F : Frame) : Prop := ∀ s, ∃ t, RelComp (RelInv F.le) F.rel s t
/-- Condition 2 of Table 1: $\forall s, \exists t, s ({\le} \circ R) t$. -/
def Table1Cond2 (F : Frame) : Prop := ∀ s, ∃ t, RelComp F.le F.rel s t
/-- Condition 3 of Table 1: $\forall s, s ({\ge} \circ R \circ {\ge}) s$. -/
def Table1Cond3 (F : Frame) : Prop := ∀ s, RelComp (RelComp (RelInv F.le) F.rel) (RelInv F.le) s s
/-- Condition 4 of Table 1: $\forall s, s ({\le} \circ R \circ {\le}) s$. -/
def Table1Cond4 (F : Frame) : Prop := ∀ s, RelComp (RelComp F.le F.rel) F.le s s
/-- Condition 5 of Table 1: $\forall s, s (R \circ {\ge}) s$. -/
def Table1Cond5 (F : Frame) : Prop := ∀ s, RelComp F.rel (RelInv F.le) s s
/-- Condition 6 of Table 1: $\forall s, s (R \circ {\le}) s$. -/
def Table1Cond6 (F : Frame) : Prop := ∀ s, RelComp F.rel F.le s s
/-- Condition 7 of Table 1: $\forall s, t, s R t \Rightarrow t ({\ge} \circ R \circ {\ge}) s$. -/
def Table1Cond7 (F : Frame) : Prop :=
  ∀ s t, F.rel s t → RelComp (RelComp (RelInv F.le) F.rel) (RelInv F.le) t s
/-- Condition 8 of Table 1: $\forall s, t, s R t \Rightarrow t ({\le} \circ R \circ {\le}) s$. -/
def Table1Cond8 (F : Frame) : Prop :=
  ∀ s t, F.rel s t → RelComp (RelComp F.le F.rel) F.le t s
/-- Condition 9 of Table 1: $\forall s, t, s (R \circ {\le}) t \Rightarrow t (R \circ {\ge}) s$. -/
def Table1Cond9 (F : Frame) : Prop :=
  ∀ s t, RelComp F.rel F.le s t → RelComp F.rel (RelInv F.le) t s
/-- Condition 10 of Table 1: $\forall s, t, s (R \circ {\ge}) t \Rightarrow t (R \circ {\le}) s$. -/
def Table1Cond10 (F : Frame) : Prop :=
  ∀ s t, RelComp F.rel (RelInv F.le) s t → RelComp F.rel F.le t s
/-- Condition 11 of Table 1: $\forall s, \exists t \le s, \forall u, t R u \Rightarrow
u ({\ge} \circ R \circ {\ge}) s$. -/
def Table1Cond11 (F : Frame) : Prop :=
  ∀ s, ∃ t, F.le t s ∧ ∀ u, F.rel t u → RelComp (RelComp (RelInv F.le) F.rel) (RelInv F.le) u s
/-- Condition 12 of Table 1: $\forall s, \exists t \ge s, \forall u, t R u \Rightarrow
u ({\le} \circ R \circ {\le}) s$. -/
def Table1Cond12 (F : Frame) : Prop :=
  ∀ s, ∃ t, RelInv F.le t s ∧ ∀ u, F.rel t u → RelComp (RelComp F.le F.rel) F.le u s
/-- Condition 13 of Table 1: $\forall s, \exists t \le s, \forall u, t (R \circ {\le}) u \Rightarrow
u (R \circ {\ge}) s$. -/
def Table1Cond13 (F : Frame) : Prop :=
  ∀ s, ∃ t, F.le t s ∧ ∀ u, RelComp F.rel F.le t u → RelComp F.rel (RelInv F.le) u s
/-- Condition 14 of Table 1: $\forall s, \exists t \ge s, \forall u, t (R \circ {\ge}) u \Rightarrow
u (R \circ {\le}) s$. -/
def Table1Cond14 (F : Frame) : Prop :=
  ∀ s, ∃ t, RelInv F.le t s ∧ ∀ u, RelComp F.rel (RelInv F.le) t u → RelComp F.rel F.le u s

theorem frameValid_table1_row1_iff (F : Frame) :
    FrameValid F (.pos, Formula.top.dia) ↔ Table1Cond1 F := by
  refine ⟨fun h s ↦ ?_, fun h V s ↦ let ⟨t, u, hus, hut⟩ := h s; ⟨u, hus, t, hut, trivial⟩⟩
  rcases h (principalValuation F s) s with ⟨u, hus, t, hut, -⟩; exact ⟨t, u, hus, hut⟩
theorem frameValid_table1_row2_iff (F : Frame) :
    FrameValid F (.neg, Formula.bot.box) ↔ Table1Cond2 F :=
  (frameValid_iff_tr F _).trans (frameValid_table1_row1_iff F.tr)
theorem frameValid_table1_row3_iff (F : Frame) (p : Atom) :
    FrameValid F (.pos, (Formula.var p).imp (Formula.var p).dia) ↔ Table1Cond3 F := by
  refine ⟨fun h s ↦ ?_, fun h V ↦ (modelValid_pos_imp_iff _ _ _).mpr fun s hs ↦ ?_⟩
  · rcases (modelValid_pos_imp_iff ⟨F, principalValuation F s⟩ _ _).mp
      (h (principalValuation F s)) s (F.le_refl s) with ⟨t, hts, u, htu, hsu⟩
    exact ⟨u, ⟨t, hts, htu⟩, hsu⟩
  · rcases h s with ⟨u, ⟨t, hts, htu⟩, hsu⟩; exact ⟨t, hts, u, htu, hs.mono hsu⟩
theorem frameValid_table1_row4_iff (F : Frame) (p : Atom) :
    FrameValid F (.neg, (Formula.var p).coimp (Formula.var p).box) ↔ Table1Cond4 F :=
  (frameValid_iff_tr F _).trans (frameValid_table1_row3_iff F.tr p)
theorem frameValid_table1_row5_iff (F : Frame) (p : Atom) :
    FrameValid F (.pos, (Formula.var p).imp (Formula.var p).bdia) ↔ Table1Cond5 F := by
  refine ⟨fun h s ↦ ?_, fun h V ↦ (modelValid_pos_imp_iff _ _ _).mpr fun s hs t hst ↦ ?_⟩
  · rcases (modelValid_pos_imp_iff ⟨F, principalValuation F s⟩ _ _).mp
      (h (principalValuation F s)) s (F.le_refl s) s (F.le_refl s) with ⟨u, hsu, hleu⟩
    exact ⟨u, hsu, hleu⟩
  · rcases h t with ⟨u, htu, hleu⟩; exact ⟨u, htu, hs.mono (F.le_trans hst hleu)⟩
theorem frameValid_table1_row6_iff (F : Frame) (p : Atom) :
    FrameValid F (.neg, (Formula.var p).coimp (Formula.var p).bbox) ↔ Table1Cond6 F :=
  (frameValid_iff_tr F _).trans (frameValid_table1_row5_iff F.tr p)
theorem frameValid_table1_row7_iff (F : Frame) (p : Atom) :
    FrameValid F (.pos, (Formula.var p).imp (Formula.var p).dia.box) ↔ Table1Cond7 F := by
  refine ⟨fun h s t hst ↦ ?_,
    fun h V ↦ (modelValid_pos_imp_iff _ _ _).mpr fun s hs w hsw t hwt ↦ ?_⟩
  · rcases (modelValid_pos_imp_iff ⟨F, principalValuation F s⟩ _ _).mp
      (h (principalValuation F s)) s (F.le_refl s) s (F.le_refl s) t hst with ⟨w, hwt, u, hwu, hsu⟩
    exact ⟨u, ⟨w, hwt, hwu⟩, hsu⟩
  · rcases h w t hwt with ⟨u, ⟨v, hvt, hvu⟩, hwu⟩
    exact ⟨v, hvt, u, hvu, hs.mono (F.le_trans hsw hwu)⟩
theorem frameValid_table1_row8_iff (F : Frame) (p : Atom) :
    FrameValid F (.neg, (Formula.var p).coimp (Formula.var p).box.dia) ↔ Table1Cond8 F :=
  (frameValid_iff_tr F _).trans (frameValid_table1_row7_iff F.tr p)
theorem frameValid_table1_row9_iff (F : Frame) (p : Atom) :
    FrameValid F (.pos, (Formula.var p).imp (Formula.var p).bdia.box) ↔ Table1Cond9 F := by
  refine ⟨fun h s t ⟨u, hsu, hut⟩ ↦ ?_,
    fun h V ↦ (modelValid_pos_imp_iff _ _ _).mpr fun s hs w hsw u hwu t hut ↦ ?_⟩
  · rcases (modelValid_pos_imp_iff ⟨F, principalValuation F s⟩ _ _).mp
      (h (principalValuation F s)) s (F.le_refl s) s (F.le_refl s) u hsu t hut with ⟨z, htz, hsz⟩
    exact ⟨z, htz, hsz⟩
  · rcases h w t ⟨u, hwu, hut⟩ with ⟨z, htz, hwz⟩; exact ⟨z, htz, hs.mono (F.le_trans hsw hwz)⟩
theorem frameValid_table1_row10_iff (F : Frame) (p : Atom) :
    FrameValid F (.neg, (Formula.var p).coimp (Formula.var p).bbox.dia) ↔ Table1Cond10 F :=
  (frameValid_iff_tr F _).trans (frameValid_table1_row9_iff F.tr p)
theorem frameValid_table1_row11_iff (F : Frame) (p : Atom) :
    FrameValid F (.pos, (Formula.var p).imp (Formula.var p).dia.bbox) ↔ Table1Cond11 F := by
  refine ⟨fun h s ↦ ?_, fun h V ↦ (modelValid_pos_imp_iff _ _ _).mpr fun s hs ↦ ?_⟩
  · rcases (modelValid_pos_imp_iff ⟨F, principalValuation F s⟩ _ _).mp
      (h (principalValuation F s)) s (F.le_refl s) with ⟨t, hts, ht⟩
    refine ⟨t, hts, fun u htu ↦ ?_⟩
    rcases ht u htu with ⟨w, hwu, z, hwz, hsz⟩; exact ⟨z, ⟨w, hwu, hwz⟩, hsz⟩
  · rcases h s with ⟨t, hts, ht⟩
    refine ⟨t, hts, fun u htu ↦ ?_⟩
    rcases ht u htu with ⟨z, ⟨w, hwu, hwz⟩, hsz⟩; exact ⟨w, hwu, z, hwz, hs.mono hsz⟩
theorem frameValid_table1_row12_iff (F : Frame) (p : Atom) :
    FrameValid F (.neg, (Formula.var p).coimp (Formula.var p).box.bdia) ↔ Table1Cond12 F :=
  (frameValid_iff_tr F _).trans (frameValid_table1_row11_iff F.tr p)
theorem frameValid_table1_row13_iff (F : Frame) (p : Atom) :
    FrameValid F (.pos, (Formula.var p).imp (Formula.var p).bdia.bbox) ↔ Table1Cond13 F := by
  refine ⟨fun h s ↦ ?_, fun h V ↦ (modelValid_pos_imp_iff _ _ _).mpr fun s hs ↦ ?_⟩
  · rcases (modelValid_pos_imp_iff ⟨F, principalValuation F s⟩ _ _).mp
      (h (principalValuation F s)) s (F.le_refl s) with ⟨t, hts, ht⟩
    refine ⟨t, hts, fun u ⟨v, htv, hvu⟩ ↦ ?_⟩
    rcases ht v htv u hvu with ⟨z, huz, hsz⟩; exact ⟨z, huz, hsz⟩
  · rcases h s with ⟨t, hts, ht⟩
    refine ⟨t, hts, fun v htv u hvu ↦ ?_⟩
    rcases ht u ⟨v, htv, hvu⟩ with ⟨z, huz, hsz⟩; exact ⟨z, huz, hs.mono hsz⟩
theorem frameValid_table1_row14_iff (F : Frame) (p : Atom) :
    FrameValid F (.neg, (Formula.var p).coimp (Formula.var p).bbox.bdia) ↔ Table1Cond14 F :=
  (frameValid_iff_tr F _).trans (frameValid_table1_row13_iff F.tr p)

/-- Proposition 22 (Table 1, rows 1–14): each Table 1 signed formula positively defines the
corresponding elementary frame class with respect to $\mathcal{C}_{\mathbf{all}}$. -/
theorem isPositiveDefWRT_table1_row1 :
    IsPositiveDefWRT {F | Table1Cond1 F} C_all (.pos, Formula.top.dia) :=
  (isPositiveDefWRT_C_all_iff _ _).mpr frameValid_table1_row1_iff
theorem isPositiveDefWRT_table1_row2 :
    IsPositiveDefWRT {F | Table1Cond2 F} C_all (.neg, Formula.bot.box) :=
  (isPositiveDefWRT_C_all_iff _ _).mpr frameValid_table1_row2_iff
theorem isPositiveDefWRT_table1_row3 (p : Atom) :
    IsPositiveDefWRT {F | Table1Cond3 F} C_all (.pos, (Formula.var p).imp (Formula.var p).dia) :=
  (isPositiveDefWRT_C_all_iff _ _).mpr fun F ↦ frameValid_table1_row3_iff F p
theorem isPositiveDefWRT_table1_row4 (p : Atom) :
    IsPositiveDefWRT {F | Table1Cond4 F} C_all
      (.neg, (Formula.var p).coimp (Formula.var p).box) :=
  (isPositiveDefWRT_C_all_iff _ _).mpr fun F ↦ frameValid_table1_row4_iff F p
theorem isPositiveDefWRT_table1_row5 (p : Atom) :
    IsPositiveDefWRT {F | Table1Cond5 F} C_all (.pos, (Formula.var p).imp (Formula.var p).bdia) :=
  (isPositiveDefWRT_C_all_iff _ _).mpr fun F ↦ frameValid_table1_row5_iff F p
theorem isPositiveDefWRT_table1_row6 (p : Atom) :
    IsPositiveDefWRT {F | Table1Cond6 F} C_all
      (.neg, (Formula.var p).coimp (Formula.var p).bbox) :=
  (isPositiveDefWRT_C_all_iff _ _).mpr fun F ↦ frameValid_table1_row6_iff F p
theorem isPositiveDefWRT_table1_row7 (p : Atom) :
    IsPositiveDefWRT {F | Table1Cond7 F} C_all
      (.pos, (Formula.var p).imp (Formula.var p).dia.box) :=
  (isPositiveDefWRT_C_all_iff _ _).mpr fun F ↦ frameValid_table1_row7_iff F p
theorem isPositiveDefWRT_table1_row8 (p : Atom) :
    IsPositiveDefWRT {F | Table1Cond8 F} C_all
      (.neg, (Formula.var p).coimp (Formula.var p).box.dia) :=
  (isPositiveDefWRT_C_all_iff _ _).mpr fun F ↦ frameValid_table1_row8_iff F p
theorem isPositiveDefWRT_table1_row9 (p : Atom) :
    IsPositiveDefWRT {F | Table1Cond9 F} C_all
      (.pos, (Formula.var p).imp (Formula.var p).bdia.box) :=
  (isPositiveDefWRT_C_all_iff _ _).mpr fun F ↦ frameValid_table1_row9_iff F p
theorem isPositiveDefWRT_table1_row10 (p : Atom) :
    IsPositiveDefWRT {F | Table1Cond10 F} C_all
      (.neg, (Formula.var p).coimp (Formula.var p).bbox.dia) :=
  (isPositiveDefWRT_C_all_iff _ _).mpr fun F ↦ frameValid_table1_row10_iff F p
theorem isPositiveDefWRT_table1_row11 (p : Atom) :
    IsPositiveDefWRT {F | Table1Cond11 F} C_all
      (.pos, (Formula.var p).imp (Formula.var p).dia.bbox) :=
  (isPositiveDefWRT_C_all_iff _ _).mpr fun F ↦ frameValid_table1_row11_iff F p
theorem isPositiveDefWRT_table1_row12 (p : Atom) :
    IsPositiveDefWRT {F | Table1Cond12 F} C_all
      (.neg, (Formula.var p).coimp (Formula.var p).box.bdia) :=
  (isPositiveDefWRT_C_all_iff _ _).mpr fun F ↦ frameValid_table1_row12_iff F p
theorem isPositiveDefWRT_table1_row13 (p : Atom) :
    IsPositiveDefWRT {F | Table1Cond13 F} C_all
      (.pos, (Formula.var p).imp (Formula.var p).bdia.bbox) :=
  (isPositiveDefWRT_C_all_iff _ _).mpr fun F ↦ frameValid_table1_row13_iff F p
theorem isPositiveDefWRT_table1_row14 (p : Atom) :
    IsPositiveDefWRT {F | Table1Cond14 F} C_all
      (.neg, (Formula.var p).coimp (Formula.var p).bbox.bdia) :=
  (isPositiveDefWRT_C_all_iff _ _).mpr fun F ↦ frameValid_table1_row14_iff F p

/-- Positive definability of $\mathcal{C}_{\mathbf{ser}}$ by $(+, \blacklozenge \top)$. -/
theorem frameValid_pos_bdia_top_iff_mem_C_ser (F : Frame) :
    FrameValid F (.pos, Formula.top.bdia) ↔ F ∈ C_ser := by
  refine ⟨fun h s ↦ ?_, fun h V s t _ ↦ let ⟨u, htu⟩ := h t; ⟨u, htu, trivial⟩⟩
  rcases h (principalValuation F s) s s (F.le_refl s) with ⟨t, hst, -⟩; exact ⟨t, hst⟩

/-- Positive definability of $\mathcal{C}_{\mathbf{ser}}$ by $(-, \blacksquare \bot)$. -/
theorem frameValid_neg_bbox_bot_iff_mem_C_ser (F : Frame) :
    FrameValid F (.neg, Formula.bot.bbox) ↔ F ∈ C_ser :=
  (frameValid_iff_tr F _).trans (frameValid_pos_bdia_top_iff_mem_C_ser F.tr)

theorem isPositiveDefWRT_C_ser_pos_bdia_top :
    IsPositiveDefWRT C_ser C_all (.pos, Formula.top.bdia) :=
  (isPositiveDefWRT_C_all_iff C_ser _).mpr frameValid_pos_bdia_top_iff_mem_C_ser
theorem isPositiveDefWRT_C_ser_neg_bbox_bot :
    IsPositiveDefWRT C_ser C_all (.neg, Formula.bot.bbox) :=
  (isPositiveDefWRT_C_all_iff C_ser _).mpr frameValid_neg_bbox_bot_iff_mem_C_ser
theorem isPositivelyDefinableWRT_C_ser_C_all : IsPositivelyDefinableWRT C_ser C_all :=
  ⟨(.pos, Formula.top.bdia), isPositiveDefWRT_C_ser_pos_bdia_top⟩

/-- Positive definability of $\mathcal{C}_{\mathbf{f}}$ by
$(+, \lozenge p \rightharpoonup \blacklozenge p)$. -/
theorem frameValid_pos_dia_imp_bdia_iff_mem_C_f (F : Frame) (p : Atom) :
    FrameValid F (.pos, (Formula.var p).dia.imp (Formula.var p).bdia) ↔ F ∈ C_f := by
  refine ⟨fun h s t ⟨w, hws, hwt⟩ ↦ ?_, fun hF ↦ classValid_C_f_pos_dia_imp_bdia p F hF⟩
  have hvalid := (modelValid_pos_imp_iff ⟨F, principalValuation F t⟩ _ _).mp
    (h (principalValuation F t)) s
  rcases hvalid ⟨w, hws, t, hwt, F.le_refl t⟩ s (F.le_refl s) with ⟨u, hsu, htu⟩
  exact ⟨u, hsu, htu⟩
theorem frameValid_neg_bdia_coimp_dia_iff_mem_C_f (F : Frame) (p : Atom) :
    FrameValid F (.neg, (Formula.var p).bdia.coimp (Formula.var p).dia) ↔ F ∈ C_f := by
  rw [← frameValid_pos_dia_imp_bdia_iff_mem_C_f F p]
  exact forall_congr' fun V ↦ modelValid_neg_coimp_iff_pos_imp ⟨F, V⟩ _ _
theorem frameValid_neg_dia_imp_bdia_lneg_iff_mem_C_f (F : Frame) (p : Atom) :
    FrameValid F (.neg, ((Formula.var p).dia.imp (Formula.var p).bdia).coimp .top) ↔ F ∈ C_f := by
  have h := frameValid_iff_projLower F (.pos, (Formula.var p).dia.imp (Formula.var p).bdia)
  exact h.symm.trans (frameValid_pos_dia_imp_bdia_iff_mem_C_f F p)
theorem frameValid_pos_box_imp_dia_imp_bdia_iff_mem_C_f (F : Frame) (p q : Atom) :
    FrameValid F
      (.pos, ((Formula.var p).imp (.var q)).box.imp
        (((Formula.var p).dia).imp ((Formula.var q).bdia))) ↔ F ∈ C_f := by
  refine ⟨fun h s t ⟨w, hws, hwt⟩ ↦ ?_,
    fun hF ↦ classValid_C_f_pos_box_imp_dia_imp_bdia p q F hF⟩
  have hbox : Satisfies ⟨F, principalValuation F t⟩ s
      (((Formula.var p).imp (.var q)).box) :=
    fun _ _ u _ ↦ (satisfies_imp_iff _ u _ _).mpr fun _ _ htv ↦ htv
  have himp := (modelValid_pos_imp_iff ⟨F, principalValuation F t⟩ _ _).mp
    (h (principalValuation F t)) s hbox
  rw [satisfies_imp_iff] at himp
  rcases himp s (F.le_refl s) ⟨w, hws, t, hwt, F.le_refl t⟩ s (F.le_refl s) with ⟨u, hsu, htu⟩
  exact ⟨u, hsu, htu⟩
theorem frameValid_neg_dia_imp_bdia_coimp_box_imp_iff_mem_C_f (F : Frame) (p q : Atom) :
    FrameValid F
      (.neg, (((Formula.var p).dia).imp ((Formula.var q).bdia)).coimp
        (((Formula.var p).imp (.var q)).box)) ↔ F ∈ C_f := by
  rw [← frameValid_pos_box_imp_dia_imp_bdia_iff_mem_C_f F p q]
  exact forall_congr' fun V ↦ modelValid_neg_coimp_iff_pos_imp ⟨F, V⟩ _ _
theorem frameValid_pos_bbox_imp_box_iff_mem_C_d (F : Frame) (p : Atom) :
    FrameValid F (.pos, (Formula.var p).bbox.imp (Formula.var p).box) ↔ F ∈ C_d := by
  rw [frameValid_iff_tr, mem_C_d_iff_tr_mem_C_f]
  exact frameValid_neg_bdia_coimp_dia_iff_mem_C_f F.tr p
theorem frameValid_neg_box_coimp_bbox_iff_mem_C_d (F : Frame) (p : Atom) :
    FrameValid F (.neg, (Formula.var p).box.coimp (Formula.var p).bbox) ↔ F ∈ C_d := by
  rw [frameValid_iff_tr, mem_C_d_iff_tr_mem_C_f]
  exact frameValid_pos_dia_imp_bdia_iff_mem_C_f F.tr p
theorem frameValid_pos_box_coimp_bbox_imp_dia_coimp_iff_mem_C_d (F : Frame) (p q : Atom) :
    FrameValid F
      (.pos, (((Formula.var p).box).coimp ((Formula.var q).bbox)).imp
        (((Formula.var p).coimp (.var q)).dia)) ↔ F ∈ C_d := by
  rw [frameValid_iff_tr, mem_C_d_iff_tr_mem_C_f]
  exact frameValid_neg_dia_imp_bdia_coimp_box_imp_iff_mem_C_f F.tr p q
theorem frameValid_neg_dia_coimp_coimp_box_coimp_bbox_iff_mem_C_d (F : Frame) (p q : Atom) :
    FrameValid F
      (.neg, (((Formula.var p).coimp (.var q)).dia).coimp
        (((Formula.var p).box).coimp ((Formula.var q).bbox))) ↔ F ∈ C_d := by
  rw [frameValid_iff_tr, mem_C_d_iff_tr_mem_C_f]
  exact frameValid_pos_box_imp_dia_imp_bdia_iff_mem_C_f F.tr p q

theorem isPositiveDefWRT_C_f_pos_dia_imp_bdia (p : Atom) :
    IsPositiveDefWRT C_f C_all (.pos, (Formula.var p).dia.imp (Formula.var p).bdia) :=
  (isPositiveDefWRT_C_all_iff C_f _).mpr fun F ↦ frameValid_pos_dia_imp_bdia_iff_mem_C_f F p
theorem isPositiveDefWRT_C_f_neg_bdia_coimp_dia (p : Atom) :
    IsPositiveDefWRT C_f C_all (.neg, (Formula.var p).bdia.coimp (Formula.var p).dia) :=
  (isPositiveDefWRT_C_all_iff C_f _).mpr fun F ↦ frameValid_neg_bdia_coimp_dia_iff_mem_C_f F p
theorem isPositiveDefWRT_C_f_pos_box_imp_dia_imp_bdia (p q : Atom) :
    IsPositiveDefWRT C_f C_all (.pos, ((Formula.var p).imp (.var q)).box.imp
      (((Formula.var p).dia).imp ((Formula.var q).bdia))) :=
  (isPositiveDefWRT_C_all_iff C_f _).mpr fun F ↦
    frameValid_pos_box_imp_dia_imp_bdia_iff_mem_C_f F p q
theorem isPositiveDefWRT_C_f_neg_dia_imp_bdia_coimp_box_imp (p q : Atom) :
    IsPositiveDefWRT C_f C_all (.neg, (((Formula.var p).dia).imp ((Formula.var q).bdia)).coimp
      (((Formula.var p).imp (.var q)).box)) :=
  (isPositiveDefWRT_C_all_iff C_f _).mpr fun F ↦
    frameValid_neg_dia_imp_bdia_coimp_box_imp_iff_mem_C_f F p q
theorem isPositiveDefWRT_C_d_pos_bbox_imp_box (p : Atom) :
    IsPositiveDefWRT C_d C_all (.pos, (Formula.var p).bbox.imp (Formula.var p).box) :=
  (isPositiveDefWRT_C_all_iff C_d _).mpr fun F ↦ frameValid_pos_bbox_imp_box_iff_mem_C_d F p
theorem isPositiveDefWRT_C_d_neg_box_coimp_bbox (p : Atom) :
    IsPositiveDefWRT C_d C_all (.neg, (Formula.var p).box.coimp (Formula.var p).bbox) :=
  (isPositiveDefWRT_C_all_iff C_d _).mpr fun F ↦ frameValid_neg_box_coimp_bbox_iff_mem_C_d F p
theorem isPositiveDefWRT_C_d_pos_box_coimp_bbox_imp_dia_coimp (p q : Atom) :
    IsPositiveDefWRT C_d C_all (.pos, (((Formula.var p).box).coimp ((Formula.var q).bbox)).imp
      (((Formula.var p).coimp (.var q)).dia)) :=
  (isPositiveDefWRT_C_all_iff C_d _).mpr fun F ↦
    frameValid_pos_box_coimp_bbox_imp_dia_coimp_iff_mem_C_d F p q
theorem isPositiveDefWRT_C_d_neg_dia_coimp_coimp_box_coimp_bbox (p q : Atom) :
    IsPositiveDefWRT C_d C_all (.neg, (((Formula.var p).coimp (.var q)).dia).coimp
      (((Formula.var p).box).coimp ((Formula.var q).bbox))) :=
  (isPositiveDefWRT_C_all_iff C_d _).mpr fun F ↦
    frameValid_neg_dia_coimp_coimp_box_coimp_bbox_iff_mem_C_d F p q
theorem isPositivelyDefinableWRT_C_f_C_all : IsPositivelyDefinableWRT C_f C_all :=
  ⟨_, isPositiveDefWRT_C_f_pos_dia_imp_bdia 0⟩
theorem isPositivelyDefinableWRT_C_d_C_all : IsPositivelyDefinableWRT C_d C_all :=
  ⟨_, isPositiveDefWRT_C_d_pos_bbox_imp_box 0⟩

/-! ### Section 5.3: Negative definability and relative complements (Proposition 25) -/

@[simp] theorem respectsInferenceRule_neg_top_iff (F : Frame) (L : List SignedFormula) :
    F.RespectsInferenceRule ⟨L, (.neg, .top)⟩ ↔ ¬ ∀ φ ∈ L, FrameValid F φ := by
  simp [Frame.RespectsInferenceRule]
@[simp] theorem respectsInferenceRule_pos_bot_iff (F : Frame) (L : List SignedFormula) :
    F.RespectsInferenceRule ⟨L, (.pos, .bot)⟩ ↔ ¬ ∀ φ ∈ L, FrameValid F φ := by
  simp [Frame.RespectsInferenceRule]

theorem frameValid_pos_and_iff (F : Frame) (A B : Formula) :
    FrameValid F (.pos, A.and B) ↔ FrameValid F (.pos, A) ∧ FrameValid F (.pos, B) :=
  ⟨fun h ↦ ⟨fun V s ↦ (h V s).1, fun V s ↦ (h V s).2⟩,
   fun ⟨hA, hB⟩ V s ↦ ⟨hA V s, hB V s⟩⟩

theorem frameValid_pos_conjList_projUpper_iff (F : Frame) (L : List SignedFormula) :
    FrameValid F (.pos, Formula.conjList (L.map fun φ ↦ φ.2.projUpper φ.1)) ↔
      ∀ φ ∈ L, FrameValid F φ := by
  induction L with
  | nil => simp
  | cons φ L ih =>
    change FrameValid F
        (.pos, (φ.2.projUpper φ.1).and (Formula.conjList (L.map fun ψ ↦ ψ.2.projUpper ψ.1))) ↔
      ∀ ψ ∈ φ :: L, FrameValid F ψ
    simp only [frameValid_pos_and_iff,
      ← frameValid_iff_projUpper, ih, List.mem_cons, forall_eq_or_imp]

/-- $\mathcal{C}$ is negatively definable with respect to $\mathcal{D}$ if and only if
$\mathcal{D} \setminus \mathcal{C}$ is positively definable with respect to $\mathcal{D}$. -/
theorem isNegativelyDefinableWRT_iff_sdiff_isPositivelyDefinableWRT (C D : Set Frame) :
    IsNegativelyDefinableWRT C D ↔ IsPositivelyDefinableWRT (D \ C) D := by
  refine ⟨fun ⟨L, hL⟩ ↦ ⟨(.pos, Formula.conjList (L.map fun φ ↦ φ.2.projUpper φ.1)),
    (isPositiveDefWRT_iff _ _ _).mpr fun F hFD ↦ ?_⟩, fun ⟨φ, hφ⟩ ↦ ⟨[φ], Or.inl fun F hFD ↦ ?_⟩⟩
  · rcases hL with hL | hL
    · have hcorr := (respectsInferenceRule_neg_top_iff F L).symm.trans (hL F hFD)
      rw [frameValid_pos_conjList_projUpper_iff, Set.mem_sdiff, and_iff_right hFD, ← hcorr, not_not]
    · have hcorr := (respectsInferenceRule_pos_bot_iff F L).symm.trans (hL F hFD)
      rw [frameValid_pos_conjList_projUpper_iff, Set.mem_sdiff, and_iff_right hFD, ← hcorr, not_not]
  · rw [isPositiveDefWRT_iff] at hφ
    rw [respectsInferenceRule_neg_top_iff, List.forall_mem_singleton, hφ F hFD,
      Set.mem_sdiff, not_and, not_not]
    exact ⟨fun h ↦ h hFD, fun h _ ↦ h⟩

/-! ### Section 5.4: Modally undefinable classes of frames (Propositions 26–29) -/

theorem not_isModallyDefinableWRT_of_equiv_frames {C D : Set Frame} {F₁ F₂ : Frame}
    (hD₁ : F₁ ∈ D) (hD₂ : F₂ ∈ D) (hC₁ : F₁ ∈ C) (hC₂ : F₂ ∉ C)
    (hequiv : ∀ φ : SignedFormula, FrameValid F₁ φ ↔ FrameValid F₂ φ) :
    ¬ IsModallyDefinableWRT C D := by
  rintro ⟨r, hr⟩
  have hresp : F₁.RespectsInferenceRule r ↔ F₂.RespectsInferenceRule r := by
    simp only [Frame.RespectsInferenceRule, hequiv]
  exact hC₂ ((hr F₂ hD₂).mp (hresp.mp ((hr F₁ hD₁).mpr hC₁)))

/-- Two accessibility relations $R_1, R_2$ on a common preorder $(W, \le)$ are order-equivalent if
each $R_i$-successor of $t$ is bounded both above and below by an $R_{3-i}$-successor of $t$. -/
abbrev AreOrderEquivRel {W : Type} (le R₁ R₂ : W → W → Prop) : Prop :=
  (∀ t u, R₁ t u → ∃ v, R₂ t v ∧ le u v) ∧
  (∀ t u, R₂ t u → ∃ v, R₁ t v ∧ le u v) ∧
  (∀ t u, R₁ t u → ∃ v, R₂ t v ∧ le v u) ∧
  (∀ t u, R₂ t u → ∃ v, R₁ t v ∧ le v u)

theorem satisfies_iff_of_areOrderEquivRel {W : Type} {hne₁ hne₂ : Nonempty W}
    {le R₁ R₂ : W → W → Prop} {hrefl₁ hrefl₂ : ∀ s, le s s}
    {htrans₁ htrans₂ : ∀ {s t u}, le s t → le t u → le s u}
    (hR : AreOrderEquivRel le R₁ R₂)
    (V : Valuation ⟨W, hne₁, le, R₁, hrefl₁, htrans₁⟩) (A : Formula) (s : W) :
    Satisfies ⟨⟨W, hne₁, le, R₁, hrefl₁, htrans₁⟩, V⟩ s A ↔
      Satisfies ⟨⟨W, hne₂, le, R₂, hrefl₂, htrans₂⟩, ⟨V.val, V.isLeClosed⟩⟩ s A := by
  induction A generalizing s with
  | var _ | top | bot => rfl
  | imp _ _ ihA ihB | coimp _ _ ihA ihB | or _ _ ihA ihB | and _ _ ihA ihB =>
    simp [ihA, ihB]
  | dia A ihA =>
    refine exists_congr fun t ↦ and_congr_right fun _ ↦
      ⟨fun ⟨u, htu, hu⟩ ↦ let ⟨v, htv, huv⟩ := hR.1 t u htu; ⟨v, htv, ((ihA u).mp hu).mono huv⟩,
       fun ⟨u, htu, hu⟩ ↦ let ⟨v, htv, huv⟩ := hR.2.1 t u htu; ⟨v, htv, ((ihA u).mpr hu).mono huv⟩⟩
  | box A ihA =>
    refine forall_congr' fun t ↦ imp_congr_right fun _ ↦
      ⟨fun h u htu ↦ let ⟨v, htv, hvu⟩ := hR.2.2.2 t u htu; (ihA u).mp ((h v htv).mono hvu),
       fun h u htu ↦ let ⟨v, htv, hvu⟩ := hR.2.2.1 t u htu; (ihA u).mpr ((h v htv).mono hvu)⟩
  | bdia A ihA =>
    refine forall_congr' fun t ↦ imp_congr_right fun _ ↦
      ⟨fun ⟨u, htu, hu⟩ ↦ let ⟨v, htv, huv⟩ := hR.1 t u htu; ⟨v, htv, ((ihA u).mp hu).mono huv⟩,
       fun ⟨u, htu, hu⟩ ↦ let ⟨v, htv, huv⟩ := hR.2.1 t u htu; ⟨v, htv, ((ihA u).mpr hu).mono huv⟩⟩
  | bbox A ihA =>
    refine exists_congr fun t ↦ and_congr_right fun _ ↦
      ⟨fun h u htu ↦ let ⟨v, htv, hvu⟩ := hR.2.2.2 t u htu; (ihA u).mp ((h v htv).mono hvu),
       fun h u htu ↦ let ⟨v, htv, hvu⟩ := hR.2.2.1 t u htu; (ihA u).mpr ((h v htv).mono hvu)⟩

theorem frameValid_iff_of_areOrderEquivRel {W : Type} {hne₁ hne₂ : Nonempty W}
    {le R₁ R₂ : W → W → Prop} {hrefl₁ hrefl₂ : ∀ s, le s s}
    {htrans₁ htrans₂ : ∀ {s t u}, le s t → le t u → le s u}
    (hR : AreOrderEquivRel le R₁ R₂) (φ : SignedFormula) :
    FrameValid ⟨W, hne₁, le, R₁, hrefl₁, htrans₁⟩ φ ↔
      FrameValid ⟨W, hne₂, le, R₂, hrefl₂, htrans₂⟩ φ := by
  refine ⟨fun h V₂ s ↦ ?_, fun h V₁ s ↦ ?_⟩
  · let V₁ : Valuation ⟨W, hne₁, le, R₁, hrefl₁, htrans₁⟩ := ⟨V₂.val, V₂.isLeClosed⟩
    have heq := satisfies_iff_of_areOrderEquivRel (hne₂ := hne₂)
      (hrefl₂ := hrefl₂) (htrans₂ := htrans₂) hR V₁ φ.2 s
    rcases φ with ⟨pos | neg, A⟩
    · exact heq.mp (h V₁ s)
    · exact heq.not.mp (h V₁ s)
  · let V₂ : Valuation ⟨W, hne₂, le, R₂, hrefl₂, htrans₂⟩ := ⟨V₁.val, V₁.isLeClosed⟩
    have heq := satisfies_iff_of_areOrderEquivRel (hne₂ := hne₂)
      (hrefl₂ := hrefl₂) (htrans₂ := htrans₂) hR V₁ φ.2 s
    rcases φ with ⟨pos | neg, A⟩
    · exact heq.mpr (h V₂ s)
    · exact heq.not.mpr (h V₂ s)

/-- First 2-world frame $(W', \le', R')$ on `Fin 2` with universal preorder and $R' = (=)$. -/
abbrev counterFrameRef1 : Frame :=
  ⟨Fin 2, ⟨0⟩, fun _ _ ↦ True, fun s t ↦ s = t, fun _ ↦ trivial, fun _ _ ↦ trivial⟩
/-- Second 2-world frame $(W'', \le'', R'')$ on `Fin 2` with universal preorder and
$R'' = (\ne)$. -/
abbrev counterFrameRef2 : Frame :=
  ⟨Fin 2, ⟨0⟩, fun _ _ ↦ True, fun s t ↦ s ≠ t, fun _ ↦ trivial, fun _ _ ↦ trivial⟩
/-- Third 2-world frame $(W''', \le''', R''')$ on `Fin 2` with universal preorder and universal
$R'''$. -/
abbrev counterFrameDet2 : Frame :=
  ⟨Fin 2, ⟨0⟩, fun _ _ ↦ True, fun _ _ ↦ True, fun _ ↦ trivial, fun _ _ ↦ trivial⟩

theorem counterFrameRef1_mem_C_fbdu : counterFrameRef1 ∈ C_fbdu := by
  change IsConfluentFBDU counterFrameRef1.le counterFrameRef1.rel; decide
theorem counterFrameRef2_mem_C_fbdu : counterFrameRef2 ∈ C_fbdu := by
  change IsConfluentFBDU counterFrameRef2.le counterFrameRef2.rel; decide
theorem counterFrameDet2_mem_C_fbdu : counterFrameDet2 ∈ C_fbdu := by
  change IsConfluentFBDU counterFrameDet2.le counterFrameDet2.rel; decide

theorem counterFrameRef1_mem_C_ref : counterFrameRef1 ∈ C_ref := fun _ ↦ rfl
theorem counterFrameRef2_not_mem_C_ref : counterFrameRef2 ∉ C_ref := fun h ↦ h 0 rfl
theorem counterFrameRef1_mem_C_sym : counterFrameRef1 ∈ C_sym := fun _ _ h ↦ h.symm
theorem counterFrameRef2_mem_C_sym : counterFrameRef2 ∈ C_sym := fun _ _ h ↦ h.symm
theorem counterFrameRef1_mem_C_tra : counterFrameRef1 ∈ C_tra := fun _ _ _ h1 h2 ↦ h1.trans h2
theorem counterFrameRef2_not_mem_C_tra : counterFrameRef2 ∉ C_tra :=
  fun h ↦ h (by decide : counterFrameRef2.rel 0 1) (by decide : counterFrameRef2.rel 1 0) rfl
theorem counterFrameRef1_mem_C_Euc : counterFrameRef1 ∈ C_Euc :=
  fun _ _ _ h1 h2 ↦ h1.symm.trans h2
theorem counterFrameRef2_not_mem_C_Euc : counterFrameRef2 ∉ C_Euc :=
  fun h ↦ h (by decide : counterFrameRef2.rel 0 1) (by decide : counterFrameRef2.rel 0 1) rfl
theorem counterFrameRef1_mem_C_det : counterFrameRef1 ∈ C_det :=
  fun _ _ _ h1 h2 ↦ h1.symm.trans h2
theorem counterFrameDet2_not_mem_C_det : counterFrameDet2 ∉ C_det :=
  fun h ↦ absurd (h (s := 0) trivial trivial : (0 : Fin 2) = 1) (by decide)

theorem frameValid_counterFrameRef1_iff_counterFrameRef2 (φ : SignedFormula) :
    FrameValid counterFrameRef1 φ ↔ FrameValid counterFrameRef2 φ := by
  refine frameValid_iff_of_areOrderEquivRel ?_ φ; decide
theorem frameValid_counterFrameRef1_iff_counterFrameDet2 (φ : SignedFormula) :
    FrameValid counterFrameRef1 φ ↔ FrameValid counterFrameDet2 φ := by
  refine frameValid_iff_of_areOrderEquivRel ?_ φ; decide

/-- With respect to $\mathcal{C}_{\mathbf{fbdu}}$, $\mathcal{C}_{\mathbf{ref}}$ is not modally
definable. -/
theorem not_isModallyDefinableWRT_C_ref_C_fbdu : ¬ IsModallyDefinableWRT C_ref C_fbdu :=
  not_isModallyDefinableWRT_of_equiv_frames
    counterFrameRef1_mem_C_fbdu counterFrameRef2_mem_C_fbdu
    counterFrameRef1_mem_C_ref counterFrameRef2_not_mem_C_ref
    frameValid_counterFrameRef1_iff_counterFrameRef2

/-- First 6-world accessibility relation $R'$ on `Fin 6` for Proposition 27 (symmetric). -/
def counterRelSym1 (s t : Fin 6) : Prop :=
  (s = 0 ∧ (t = 1 ∨ t = 3)) ∨ (s = 1 ∧ (t = 0 ∨ t = 2)) ∨
  (s = 2 ∧ (t = 1 ∨ t = 3 ∨ t = 5)) ∨ (s = 3 ∧ (t = 0 ∨ t = 2 ∨ t = 4)) ∨
  (s = 4 ∧ (t = 3 ∨ t = 5)) ∨ (s = 5 ∧ (t = 2 ∨ t = 4))
  deriving Decidable
/-- Second 6-world accessibility relation $R''$ on `Fin 6` for Proposition 27 (removing $(3,2)$). -/
def counterRelSym2 (s t : Fin 6) : Prop :=
  (s = 0 ∧ (t = 1 ∨ t = 3)) ∨ (s = 1 ∧ (t = 0 ∨ t = 2)) ∨
  (s = 2 ∧ (t = 1 ∨ t = 3 ∨ t = 5)) ∨ (s = 3 ∧ (t = 0 ∨ t = 4)) ∨
  (s = 4 ∧ (t = 3 ∨ t = 5)) ∨ (s = 5 ∧ (t = 2 ∨ t = 4))
  deriving Decidable

/-- Symmetric 6-world frame $(W', \le', R') \in \mathcal{C}_{\mathbf{fbdu}}$. -/
abbrev counterFrameSym1 : Frame :=
  ⟨Fin 6, ⟨0⟩, counterLe6, counterRelSym1, by decide, by decide +revert⟩
/-- Non-symmetric 6-world frame $(W'', \le'', R'') \in \mathcal{C}_{\mathbf{fbdu}}$. -/
abbrev counterFrameSym2 : Frame :=
  ⟨Fin 6, ⟨0⟩, counterLe6, counterRelSym2, by decide, by decide +revert⟩

theorem counterFrameSym1_mem_C_fbdu : counterFrameSym1 ∈ C_fbdu := by
  change IsConfluentFBDU counterLe6 counterRelSym1; decide
theorem counterFrameSym2_mem_C_fbdu : counterFrameSym2 ∈ C_fbdu := by
  change IsConfluentFBDU counterLe6 counterRelSym2; decide
theorem counterFrameSym1_mem_C_sym : counterFrameSym1 ∈ C_sym := by
  change ∀ ⦃s t : Fin 6⦄, counterRelSym1 s t → counterRelSym1 t s; decide
theorem counterFrameSym2_not_mem_C_sym : counterFrameSym2 ∉ C_sym :=
  fun h ↦ absurd (h (by decide : counterRelSym2 2 3)) (by decide)

theorem frameValid_counterFrameSym1_iff_counterFrameSym2 (φ : SignedFormula) :
    FrameValid counterFrameSym1 φ ↔ FrameValid counterFrameSym2 φ := by
  refine frameValid_iff_of_areOrderEquivRel (htrans₁ := @counterFrameSym1.le_trans)
    (htrans₂ := @counterFrameSym2.le_trans) ?_ φ; decide

/-- With respect to $\mathcal{C}_{\mathbf{fbdu}}$, $\mathcal{C}_{\mathbf{sym}}$ is not modally
definable. -/
theorem not_isModallyDefinableWRT_C_sym_C_fbdu : ¬ IsModallyDefinableWRT C_sym C_fbdu :=
  not_isModallyDefinableWRT_of_equiv_frames counterFrameSym1_mem_C_fbdu
    counterFrameSym2_mem_C_fbdu counterFrameSym1_mem_C_sym counterFrameSym2_not_mem_C_sym
    frameValid_counterFrameSym1_iff_counterFrameSym2
/-- With respect to $\mathcal{C}_{\mathbf{fbdu}}$, $\mathcal{C}_{\mathbf{tra}}$ is not modally
definable. -/
theorem not_isModallyDefinableWRT_C_tra_C_fbdu : ¬ IsModallyDefinableWRT C_tra C_fbdu :=
  not_isModallyDefinableWRT_of_equiv_frames counterFrameRef1_mem_C_fbdu
    counterFrameRef2_mem_C_fbdu counterFrameRef1_mem_C_tra counterFrameRef2_not_mem_C_tra
    frameValid_counterFrameRef1_iff_counterFrameRef2
/-- With respect to $\mathcal{C}_{\mathbf{fbdu}}$, $\mathcal{C}_{\mathbf{Euc}}$ is not modally
definable. -/
theorem not_isModallyDefinableWRT_C_Euc_C_fbdu : ¬ IsModallyDefinableWRT C_Euc C_fbdu :=
  not_isModallyDefinableWRT_of_equiv_frames counterFrameRef1_mem_C_fbdu
    counterFrameRef2_mem_C_fbdu counterFrameRef1_mem_C_Euc counterFrameRef2_not_mem_C_Euc
    frameValid_counterFrameRef1_iff_counterFrameRef2
/-- With respect to $\mathcal{C}_{\mathbf{fbdu}}$, $\mathcal{C}_{\mathbf{det}}$ is not modally
definable. -/
theorem not_isModallyDefinableWRT_C_det_C_fbdu : ¬ IsModallyDefinableWRT C_det C_fbdu :=
  not_isModallyDefinableWRT_of_equiv_frames counterFrameRef1_mem_C_fbdu
    counterFrameDet2_mem_C_fbdu counterFrameRef1_mem_C_det counterFrameDet2_not_mem_C_det
    frameValid_counterFrameRef1_iff_counterFrameDet2

/-- Preorder on `Fin 4` ($a=0, b=1, c=2, d=3$) generated by $b \le c \le d$ for Proposition 29. -/
def counterLeBC (s t : Fin 4) : Prop :=
  s = t ∨ (s = 1 ∧ (t = 2 ∨ t = 3)) ∨ (s = 2 ∧ t = 3)
  deriving Decidable
/-- First accessibility relation $R'$ on `Fin 4` with edges $(a,b), (a,c), (a,d)$. -/
def counterRelBC1 (s t : Fin 4) : Prop :=
  s = 0 ∧ (t = 1 ∨ t = 2 ∨ t = 3)
  deriving Decidable
/-- Second accessibility relation $R''$ on `Fin 4` with edges $(a,b), (a,d)$. -/
def counterRelBC2 (s t : Fin 4) : Prop :=
  s = 0 ∧ (t = 1 ∨ t = 3)
  deriving Decidable

/-- First 4-world frame $(W', \le', R') \in \mathcal{C}_{\mathbf{fd}}$ for Proposition 29. -/
abbrev counterFrameBC1 : Frame :=
  ⟨Fin 4, ⟨0⟩, counterLeBC, counterRelBC1, by decide, by decide +revert⟩
/-- Second 4-world frame $(W'', \le'', R'') \in \mathcal{C}_{\mathbf{fd}}$ for Proposition 29. -/
abbrev counterFrameBC2 : Frame :=
  ⟨Fin 4, ⟨0⟩, counterLeBC, counterRelBC2, by decide, by decide +revert⟩

theorem counterFrameBC1_mem_C_fd : counterFrameBC1 ∈ C_fd := by
  change IsConfluentFD counterLeBC counterRelBC1; decide
theorem counterFrameBC2_mem_C_fd : counterFrameBC2 ∈ C_fd := by
  change IsConfluentFD counterLeBC counterRelBC2; decide
theorem counterFrameBC1_mem_C_b : counterFrameBC1 ∈ C_b := by
  change IsConfluentB counterLeBC counterRelBC1; decide
theorem counterFrameBC2_not_mem_C_b : counterFrameBC2 ∉ C_b := by
  change ¬ IsConfluentB counterLeBC counterRelBC2; decide
theorem counterFrameBC1_mem_C_u : counterFrameBC1 ∈ C_u := by
  change IsConfluentU counterLeBC counterRelBC1; decide
theorem counterFrameBC2_not_mem_C_u : counterFrameBC2 ∉ C_u := by
  change ¬ IsConfluentU counterLeBC counterRelBC2; decide

theorem frameValid_counterFrameBC1_iff_counterFrameBC2 (φ : SignedFormula) :
    FrameValid counterFrameBC1 φ ↔ FrameValid counterFrameBC2 φ := by
  refine frameValid_iff_of_areOrderEquivRel (htrans₁ := @counterFrameBC1.le_trans)
    (htrans₂ := @counterFrameBC2.le_trans) ?_ φ; decide
/-- With respect to $\mathcal{C}_{\mathbf{fd}}$, $\mathcal{C}_{\mathbf{b}}$ is not modally
definable. -/
theorem not_isModallyDefinableWRT_C_b_C_fd : ¬ IsModallyDefinableWRT C_b C_fd :=
  not_isModallyDefinableWRT_of_equiv_frames counterFrameBC1_mem_C_fd counterFrameBC2_mem_C_fd
    counterFrameBC1_mem_C_b counterFrameBC2_not_mem_C_b
    frameValid_counterFrameBC1_iff_counterFrameBC2
/-- With respect to $\mathcal{C}_{\mathbf{fd}}$, $\mathcal{C}_{\mathbf{u}}$ is not modally
definable. -/
theorem not_isModallyDefinableWRT_C_u_C_fd : ¬ IsModallyDefinableWRT C_u C_fd :=
  not_isModallyDefinableWRT_of_equiv_frames counterFrameBC1_mem_C_fd counterFrameBC2_mem_C_fd
    counterFrameBC1_mem_C_u counterFrameBC2_not_mem_C_u
    frameValid_counterFrameBC1_iff_counterFrameBC2

end Papers.arxiv_2606_07348
