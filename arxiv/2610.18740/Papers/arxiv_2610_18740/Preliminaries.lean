module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Cremer, "Selecting the 7th
   Smallest of 16 Elements Takes Exactly 28 Comparisons", arXiv:2610.18740 (v1),
   https://arxiv.org/abs/2610.18740. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Extension.SelectionComplexity
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Relation
public import Mathlib.Order.Minimal
public import Mathlib.Order.UpperLower.Basic

/-!
# Poset Selection Preliminaries, Bellman Recurrence, Element Deletion, and Transfer Lemma

Formalizes Section 2 (`\label{sec:prelim}`) of Jonathan Cremer, *Selecting the 7th Smallest of 16
Elements Takes Exactly 28 Comparisons* (`arXiv:2610.18740v1`).

## Source correspondence
`selection-7-of-16.tex` (`arXiv:2610.18740v1`, `\label{sec:prelim}`,
lines 163--203): lines 171--175 (`Incomparable`, `addComparison`,
`isLinearExtension_addComparison_iff`, `addComparison_lt_iff_transGen`), lines 175--180
(`IsSolvedPoset`, `posetSelectionComplexity_eq_zero_iff`,
`posetSelectionComplexity_eq_one_add_sInf`), lines 182--187 (`subposetNe`,
`posetSelectionComplexity_subposet_of_too_large`, `posetSelectionComplexity_subposet_of_too_small`),
lines 189--202 (`transfer_lemma_left`, `transfer_lemma_right`).
-/
@[expose] public section
universe u v
namespace Papers.arxiv_2610_18740
open Order
section IncomparableAndExtension
variable {α : Type u}
private lemma po_lt_irrefl (P : PartialOrder α) (x : α) : ¬ P.lt x x := @lt_irrefl α P.toPreorder x
private lemma po_lt_trans (P : PartialOrder α) {x y z : α} : P.lt x y → P.lt y z → P.lt x z :=
  @lt_trans α P.toPreorder _ _ _
private lemma po_lt_of_le_of_lt (P : PartialOrder α) {x y z : α} :
    P.le x y → P.lt y z → P.lt x z := @lt_of_le_of_lt α P.toPreorder _ _ _
private lemma po_lt_of_lt_of_le (P : PartialOrder α) {x y z : α} :
    P.lt x y → P.le y z → P.lt x z := @lt_of_lt_of_le α P.toPreorder _ _ _
private lemma po_eq_or_lt_of_le (P : PartialOrder α) {x y : α} :
    P.le x y → x = y ∨ P.lt x y := @eq_or_lt_of_le α P _ _
/-- Pairwise incomparability $a \parallel_P b$ ($\neg (a \le_P b) \land \neg (b \le_P a)$). -/
def Incomparable (P : PartialOrder α) (a b : α) : Prop := ¬ P.le a b ∧ ¬ P.le b a
@[simp, grind =] lemma incomparable_iff {P : PartialOrder α} {a b : α} :
    Incomparable P a b ↔ ¬ P.le a b ∧ ¬ P.le b a := Iff.rfl
lemma Incomparable.not_le {P : PartialOrder α} {a b : α} (h : Incomparable P a b) : ¬ P.le a b :=
  h.1
lemma Incomparable.not_ge {P : PartialOrder α} {a b : α} (h : Incomparable P a b) : ¬ P.le b a :=
  h.2
/-- Symmetry of pairwise incomparability: $a \parallel_P b \implies b \parallel_P a$. -/
lemma Incomparable.symm {P : PartialOrder α} {a b : α} (h : Incomparable P a b) :
    Incomparable P b a := ⟨h.2, h.1⟩
lemma incomparable_comm {P : PartialOrder α} {a b : α} :
    Incomparable P a b ↔ Incomparable P b a := ⟨Incomparable.symm, Incomparable.symm⟩
/-- Incomparable elements in any partial order are distinct. -/
lemma Incomparable.ne {P : PartialOrder α} {a b : α} (h : Incomparable P a b) : a ≠ b :=
  fun heq ↦ h.1 (heq ▸ P.le_refl a)
/-- In the discrete (antichain) partial order, two elements are incomparable iff distinct. -/
theorem incomparable_discretePartialOrder_iff {a b : α} :
    Incomparable (discretePartialOrder α) a b ↔ a ≠ b := by simp [ne_comm]
/-- Extension $P + ab$ of a partial order $P$ obtained by adjoining $a < b$ ($\neg (b \le_P a)$). -/
@[instance_reducible]
def addComparison (P : PartialOrder α) {a b : α} (hnot : ¬ P.le b a) : PartialOrder α where
  le u v := P.le u v ∨ (P.le u a ∧ P.le b v)
  lt u v := (P.le u v ∨ (P.le u a ∧ P.le b v)) ∧ ¬ (P.le v u ∨ (P.le v a ∧ P.le b u))
  le_refl u := Or.inl (P.le_refl u); lt_iff_le_not_ge _ _ := Iff.rfl
  le_trans u v w huv hvw := by
    rcases huv with huv | ⟨hua, hbv⟩ <;> rcases hvw with hvw | ⟨hva, hbw⟩
    exacts [Or.inl (P.le_trans u v w huv hvw), Or.inr ⟨P.le_trans u v a huv hva, hbw⟩,
      Or.inr ⟨hua, P.le_trans b v w hbv hvw⟩, (hnot (P.le_trans b v a hbv hva)).elim]
  le_antisymm u v huv hvu := by
    rcases huv with huv | ⟨hua, hbv⟩ <;> rcases hvu with hvu | ⟨hva, hbu⟩
    exacts [P.le_antisymm u v huv hvu,
      (hnot (P.le_trans b u a hbu (P.le_trans u v a huv hva))).elim,
      (hnot (P.le_trans b v a hbv (P.le_trans v u a hvu hua))).elim,
      (hnot (P.le_trans b v a hbv hva)).elim]
@[simp] lemma addComparison_le_iff (P : PartialOrder α) {a b : α} (hnot : ¬ P.le b a) {u v : α} :
    (addComparison P hnot).le u v ↔ P.le u v ∨ (P.le u a ∧ P.le b v) := Iff.rfl
/-- Strict inequality in $P + ab$: $u <_{P + ab} v$ iff $u <_P v$ or $u \le_P a \land b \le_P v$. -/
@[simp] lemma addComparison_lt_iff (P : PartialOrder α) {a b : α} (hnot : ¬ P.le b a) {u v : α} :
    (addComparison P hnot).lt u v ↔ P.lt u v ∨ (P.le u a ∧ P.le b v) := by
  rw [(addComparison P hnot).lt_iff_le_not_ge]
  refine ⟨fun ⟨huv, hnvu⟩ ↦ huv.elim
    (fun h ↦ Or.inl ((P.lt_iff_le_not_ge u v).mpr ⟨h, fun g ↦ hnvu (Or.inl g)⟩)) Or.inr, fun h ↦ ?_⟩
  rcases h with hlt | ⟨hua, hbv⟩
  · obtain ⟨huv, hnvu⟩ := (P.lt_iff_le_not_ge u v).mp hlt
    exact ⟨Or.inl huv, fun g ↦ g.elim hnvu fun ⟨hva, hbu⟩ ↦
      hnot (P.le_trans b u a hbu (P.le_trans u v a huv hva))⟩
  · exact ⟨Or.inr ⟨hua, hbv⟩, fun g ↦ g.elim
      (fun hvu ↦ hnot (P.le_trans b v a hbv (P.le_trans v u a hvu hua)))
      fun ⟨hva, _⟩ ↦ hnot (P.le_trans b v a hbv hva)⟩
lemma le_addComparison_of_le {P : PartialOrder α} {a b : α} (hnot : ¬ P.le b a) {u v : α}
    (huv : P.le u v) : (addComparison P hnot).le u v := Or.inl huv
lemma lt_addComparison_of_lt {P : PartialOrder α} {a b : α} (hnot : ¬ P.le b a) {u v : α}
    (huv : P.lt u v) : (addComparison P hnot).lt u v :=
  (addComparison_lt_iff P hnot).mpr (Or.inl huv)
lemma addComparison_lt_self (P : PartialOrder α) {a b : α} (hnot : ¬ P.le b a) :
    (addComparison P hnot).lt a b :=
  (addComparison_lt_iff P hnot).mpr (Or.inr ⟨P.le_refl a, P.le_refl b⟩)
/-- A bijection $e : \beta \simeq \alpha$ from a preorder $\beta$ is a linear extension of $P + ab$
if and only if it is a linear extension of $P$ and $e^{-1}(a) \le e^{-1}(b)$. -/
theorem isLinearExtension_addComparison_iff {β : Type v} [Preorder β] (P : PartialOrder α)
    {a b : α} (hnot : ¬ P.le b a) (e : β ≃ α) :
    @Equiv.IsLinearExtension β α _ (addComparison P hnot).toLE e ↔
      @Equiv.IsLinearExtension β α _ P.toLE e ∧ e.symm a ≤ e.symm b := by
  refine ⟨fun he ↦ ⟨fun _ _ hij ↦ he (Or.inl hij), he ?_⟩, fun ⟨he, hab⟩ i j hij ↦ ?_⟩
  · simp only [Equiv.apply_symm_apply, addComparison_le_iff]
    exact Or.inr ⟨P.le_refl a, P.le_refl b⟩
  · refine hij.elim (fun h ↦ he h) fun ⟨hia, hbj⟩ ↦ ?_
    have h1 := @Equiv.IsLinearExtension.symm_le_of_le _ _ _ P.toLE e he _ _ hia
    have h2 := @Equiv.IsLinearExtension.symm_le_of_le _ _ _ P.toLE e he _ _ hbj
    exact (by simpa using h1 : i ≤ e.symm a).trans (hab.trans (by simpa using h2))
/-- On a partial order $\beta$, $e : \beta \simeq \alpha$ is a linear extension of $P + ab$ iff it
is a linear extension of $P$ and $e^{-1}(a) < e^{-1}(b)$. -/
theorem isLinearExtension_addComparison_iff_lt {β : Type v} [PartialOrder β] (P : PartialOrder α)
    {a b : α} (hnot : ¬ P.le b a) (e : β ≃ α) :
    @Equiv.IsLinearExtension β α _ (addComparison P hnot).toLE e ↔
      @Equiv.IsLinearExtension β α _ P.toLE e ∧ e.symm a < e.symm b := by
  rw [isLinearExtension_addComparison_iff]
  have hne : a ≠ b := fun heq ↦ hnot (heq ▸ P.le_refl b)
  exact and_congr_right fun _ ↦
    ⟨fun hle ↦ lt_of_le_of_ne hle fun h ↦ hne (e.symm.injective h), le_of_lt⟩
/-- Characterization of $P + ab$ as the transitive closure of $<_P$ plus $(a, b)$. -/
theorem addComparison_lt_iff_transGen (P : PartialOrder α) {a b : α} (hnot : ¬ P.le b a) {u v : α} :
    (addComparison P hnot).lt u v ↔
      Relation.TransGen (fun x y ↦ P.lt x y ∨ (x = a ∧ y = b)) u v := by
  refine ⟨fun huv ↦ ?_, fun htr ↦ ?_⟩
  · rcases (addComparison_lt_iff P hnot).mp huv with hlt | ⟨hua, hbv⟩
    · exact Relation.TransGen.single (Or.inl hlt)
    · have hub : Relation.TransGen (fun x y ↦ P.lt x y ∨ (x = a ∧ y = b)) u b := by
        rcases po_eq_or_lt_of_le P hua with rfl | hlt_ua
        exacts [Relation.TransGen.single (Or.inr ⟨rfl, rfl⟩),
          Relation.TransGen.head (Or.inl hlt_ua) (Relation.TransGen.single (Or.inr ⟨rfl, rfl⟩))]
      rcases po_eq_or_lt_of_le P hbv with rfl | hlt_bv
      exacts [hub, Relation.TransGen.tail hub (Or.inl hlt_bv)]
  · induction htr with
    | single hstep =>
      rcases hstep with hlt | ⟨rfl, rfl⟩
      exacts [lt_addComparison_of_lt hnot hlt, addComparison_lt_self P hnot]
    | tail _ hstep ih =>
      rcases hstep with hlt | ⟨rfl, rfl⟩
      exacts [po_lt_trans (addComparison P hnot) ih (lt_addComparison_of_lt hnot hlt),
        po_lt_trans (addComparison P hnot) ih (addComparison_lt_self P hnot)]
end IncomparableAndExtension
section RealizingLinearExtensions
variable {α : Type u} [Fintype α]
@[instance_reducible]
private def setPartialOrder (P : PartialOrder α) (S : Set α) : PartialOrder ↥S where
  le u v := P.le u.1 v.1; lt u v := P.lt u.1 v.1; le_refl u := P.le_refl u.1
  le_trans u v w := P.le_trans u.1 v.1 w.1; lt_iff_le_not_ge u v := P.lt_iff_le_not_ge u.1 v.1
  le_antisymm u v huv hvu := Subtype.ext (P.le_antisymm u.1 v.1 huv hvu)
/-- For any lower set $L$ of $P$ and any minimal element $x$ of $L^c$, there exists a linear
extension of $P$ listing $L$, then $x$, then $(L \cup \{x\})^c$. -/
theorem exists_isLinearExtension_of_isLowerSet_minimal (P : PartialOrder α) {L : Set α}
    (hL : @IsLowerSet α P.toLE L) {x : α} (hx : @Minimal α P.toLE (· ∈ Lᶜ) x) :
    ∃ (hlt : L.ncard < Fintype.card α) (e : Fin (Fintype.card α) ≃ α),
      @Equiv.IsLinearExtension _ _ _ P.toLE e ∧ L = {y : α | e.symm y < ⟨L.ncard, hlt⟩} ∧
      e ⟨L.ncard, hlt⟩ = x ∧ (L ∪ {x})ᶜ = {y : α | ⟨L.ncard, hlt⟩ < e.symm y} := by
  classical
  have hx_not_L : x ∉ L := hx.prop; let U : Set α := (L ∪ {x})ᶜ
  have hcard_sum : L.ncard + 1 + U.ncard = Fintype.card α := by
    have h1 : (L ∪ {x}).ncard = L.ncard + 1 := by
      rw [Set.ncard_union_eq (Set.disjoint_singleton_right.mpr hx_not_L), Set.ncard_singleton]
    have h2 := Set.ncard_union_eq (s := L ∪ {x}) (t := U) disjoint_compl_right
    rw [Set.union_compl_self, Set.ncard_univ, Nat.card_eq_fintype_card, h1] at h2; omega
  have hlt : L.ncard < Fintype.card α := by omega
  obtain ⟨eL₀, heL₀⟩ := @Equiv.exists_isLinearExtension ↥L (setPartialOrder P L) _
  obtain ⟨eU₀, heU₀⟩ := @Equiv.exists_isLinearExtension ↥U (setPartialOrder P U) _
  let eL : Fin L.ncard ≃ ↥L := (finCongr (Set.fintypeCard_eq_ncard L).symm).trans eL₀
  let eU : Fin U.ncard ≃ ↥U := (finCongr (Set.fintypeCard_eq_ncard U).symm).trans eU₀
  have memU_of (y : α) (hyL : y ∉ L) (hyx : y ≠ x) : y ∈ U := by simp [U, hyL, hyx]
  let invF : α → Fin (Fintype.card α) := fun y ↦
    if hyL : y ∈ L then ⟨(eL.symm ⟨y, hyL⟩ : ℕ), by have := (eL.symm ⟨y, hyL⟩).isLt; omega⟩
    else if hyx : y = x then ⟨L.ncard, hlt⟩
    else ⟨L.ncard + 1 + (eU.symm ⟨y, memU_of y hyL hyx⟩ : ℕ),
      by have := (eU.symm ⟨y, memU_of y hyL hyx⟩).isLt; omega⟩
  have hinv_inj : Function.Injective invF := fun a b hab ↦ by
    have hv := congr_arg Fin.val hab; dsimp only [invF] at hv
    by_cases haL : a ∈ L <;> by_cases hbL : b ∈ L
    · rw [dite_eq_left haL, dite_eq_left hbL] at hv; dsimp at hv
      exact congr_arg Subtype.val (eL.symm.injective (Fin.ext hv))
    · rw [dite_eq_left haL, dite_eq_right hbL] at hv
      have := (eL.symm ⟨a, haL⟩).isLt; split_ifs at hv <;> dsimp at hv <;> omega
    · rw [dite_eq_right haL, dite_eq_left hbL] at hv
      have := (eL.symm ⟨b, hbL⟩).isLt; split_ifs at hv <;> dsimp at hv <;> omega
    · rw [dite_eq_right haL, dite_eq_right hbL] at hv
      by_cases hax : a = x <;> by_cases hbx : b = x
      · exact hax.trans hbx.symm
      · rw [dite_eq_left hax, dite_eq_right hbx] at hv; dsimp at hv; omega
      · rw [dite_eq_right hax, dite_eq_left hbx] at hv; dsimp at hv; omega
      · rw [dite_eq_right hax, dite_eq_right hbx] at hv; dsimp at hv
        exact congr_arg Subtype.val (eU.symm.injective (Fin.ext (Nat.add_left_cancel hv)))
  have hbij : Function.Bijective invF :=
    (Fintype.bijective_iff_injective_and_card invF).mpr ⟨hinv_inj, (Fintype.card_fin _).symm⟩
  let e : Fin (Fintype.card α) ≃ α := (Equiv.ofBijective invF hbij).symm
  have hsymm : ∀ y : α, e.symm y = invF y := fun _ ↦ rfl
  refine ⟨hlt, e, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hmono : ∀ u v : α, P.le u v → invF u ≤ invF v := fun u v huv ↦ by
      rw [Fin.le_def]; dsimp only [invF]; by_cases huL : u ∈ L
      · rw [dite_eq_left huL]; by_cases hvL : v ∈ L
        · rw [dite_eq_left hvL]; exact Fin.le_def.mp (@Equiv.IsLinearExtension.symm_le_of_le _ _ _
            (setPartialOrder P L).toLE eL₀ heL₀ ⟨u, huL⟩ ⟨v, hvL⟩ huv)
        · have := (eL.symm ⟨u, huL⟩).isLt; split_ifs <;> dsimp <;> omega
      · rw [dite_eq_right huL]; by_cases hvL : v ∈ L
        · exact (huL (hL huv hvL)).elim
        · rw [dite_eq_right hvL]; by_cases hux : u = x
          · rw [dite_eq_left hux]; split_ifs <;> dsimp <;> omega
          · rw [dite_eq_right hux]; by_cases hvx : v = x
            · exact (hux (P.le_antisymm u x (hvx ▸ huv) (hx.2 huL (hvx ▸ huv)))).elim
            · rw [dite_eq_right hvx]; dsimp
              have hleU := Fin.le_def.mp (@Equiv.IsLinearExtension.symm_le_of_le _ _ _
                (setPartialOrder P U).toLE eU₀ heU₀ ⟨u, memU_of u huL hux⟩
                ⟨v, memU_of v hvL hvx⟩ huv)
              dsimp [eU] at hleU ⊢; omega
    have hle := hmono (e i) (e j) hij
    rwa [← hsymm, ← hsymm, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hle
  · ext y; simp only [Set.mem_ofPred_eq, Fin.lt_def, hsymm]; dsimp only [invF]
    by_cases hyL : y ∈ L
    · rw [dite_eq_left hyL]; exact ⟨fun _ ↦ (eL.symm ⟨y, hyL⟩).isLt, fun _ ↦ hyL⟩
    · rw [dite_eq_right hyL]; split_ifs <;> simp [hyL]; omega
  · apply e.symm.injective; rw [Equiv.symm_apply_apply, hsymm]; dsimp only [invF]
    rw [dite_eq_right hx_not_L, dite_eq_left rfl]
  · ext y; simp only [Set.mem_ofPred_eq, Fin.lt_def, hsymm]; dsimp only [invF]
    by_cases hyL : y ∈ L
    · rw [dite_eq_left hyL]; have := (eL.symm ⟨y, hyL⟩).isLt
      exact ⟨fun hU ↦ (hU (Or.inl hyL)).elim, fun h ↦ by dsimp at h; omega⟩
    · rw [dite_eq_right hyL]; by_cases hyx : y = x
      · subst hyx; rw [dite_eq_left rfl]
        exact ⟨fun hU ↦ (hU (Or.inr rfl)).elim, fun h ↦ by dsimp at h; omega⟩
      · rw [dite_eq_right hyx]; exact ⟨fun _ ↦ by dsimp; omega, fun _ ↦ memU_of y hyL hyx⟩
end RealizingLinearExtensions
section SolvedAndBellman
variable {α : Type u} [Fintype α]
/-- A selection state $(P, i)$ is solved if $1 \le i \le |\alpha|$ and some element has $i - 1$
strict predecessors and $|\alpha| - i$ strict successors in $P$. -/
def IsSolvedPoset (P : PartialOrder α) (i : ℕ) : Prop :=
  1 ≤ i ∧ i ≤ Fintype.card α ∧
    ∃ e : α, {x : α | P.lt x e}.ncard = i - 1 ∧ {x : α | P.lt e x}.ncard = Fintype.card α - i
@[simp, grind =] lemma isSolvedPoset_iff {P : PartialOrder α} {i : ℕ} :
    IsSolvedPoset P i ↔ 1 ≤ i ∧ i ≤ Fintype.card α ∧
      ∃ e : α, {x : α | P.lt x e}.ncard = i - 1 ∧
        {x : α | P.lt e x}.ncard = Fintype.card α - i := Iff.rfl
private lemma ncard_lt_symm_eq (e : Fin (Fintype.card α) ≃ α) (k : Fin (Fintype.card α)) :
    {x : α | e.symm x < k}.ncard = (k : ℕ) := by
  have himg : {x : α | e.symm x < k} =
      (fun j : Fin (k : ℕ) ↦ e ⟨j.1, j.2.trans k.isLt⟩) '' Set.univ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.image_univ, Set.mem_range, Fin.lt_def]
    exact ⟨fun hx ↦ ⟨⟨(e.symm x : ℕ), hx⟩, by simp⟩, fun ⟨j, hj⟩ ↦ by rw [← hj]; simp [j.2]⟩
  rw [himg, Set.ncard_image_of_injective _ fun a b hab ↦ Fin.ext (Fin.mk.inj (e.injective hab)),
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
/-- A single-leaf tree `ComparisonTree.leaf e` selects rank $i$ on $P$ iff $1 \le i \le |\alpha|$,
$|\{x \mid x <_P e\}| = i - 1$, and $|\{x \mid e <_P x\}| = |\alpha| - i$. -/
theorem leaf_selectsRank_iff (P : PartialOrder α) (i : ℕ) (e : α) :
    (ComparisonTree.leaf e).SelectsRank P i ↔ 1 ≤ i ∧ i ≤ Fintype.card α ∧
      {x : α | P.lt x e}.ncard = i - 1 ∧ {x : α | P.lt e x}.ncard = Fintype.card α - i := by
  classical
  rw [ComparisonTree.selectsRank_iff]
  refine ⟨fun ⟨⟨hi1, hi2⟩, hleaf⟩ ↦ ⟨hi1, hi2, ?_⟩,
    fun ⟨hi1, hi2, hpred, hsucc⟩ ↦ ⟨⟨hi1, hi2⟩, fun σ hσ ↦ ?_⟩⟩
  · let L₁ : Set α := {x : α | P.lt x e}
    have hL₁ : @IsLowerSet α P.toLE L₁ := fun a b hab ha ↦ po_lt_of_le_of_lt P hab ha
    have hmin₁ : @Minimal α P.toLE (· ∈ L₁ᶜ) e := ⟨po_lt_irrefl P e, fun y hy hye ↦
      Decidable.byContradiction fun hne ↦ hy ((P.lt_iff_le_not_ge y e).mpr ⟨hye, hne⟩)⟩
    obtain ⟨_, σ₁, hσ₁, _, he₁, _⟩ := exists_isLinearExtension_of_isLowerSet_minimal P hL₁ hmin₁
    have hev₁ := hleaf σ₁ hσ₁; rw [ComparisonTree.eval_leaf, ← he₁] at hev₁
    have hpred_eq : L₁.ncard = i - 1 := congr_arg Fin.val (σ₁.injective hev₁)
    let U : Set α := {x : α | P.lt e x}; let L₂ : Set α := Uᶜ \ {e}
    have hL₂ : @IsLowerSet α P.toLE L₂ := fun a b hab ⟨haU, hae⟩ ↦
      ⟨fun hlt_eb ↦ haU (po_lt_of_lt_of_le P hlt_eb hab), fun hbe ↦ by
        subst hbe
        exact haU ((P.lt_iff_le_not_ge b a).mpr ⟨hab, fun hba ↦ hae (P.le_antisymm a b hba hab)⟩)⟩
    have hmin₂ : @Minimal α P.toLE (· ∈ L₂ᶜ) e := ⟨fun h ↦ h.2 rfl, fun y hy hye ↦
      if hye_eq : y = e then hye_eq ▸ P.le_refl e
      else (hy ⟨fun hey ↦ po_lt_irrefl P e (po_lt_of_lt_of_le P hey hye), hye_eq⟩).elim⟩
    obtain ⟨_, σ₂, hσ₂, _, he₂, _⟩ := exists_isLinearExtension_of_isLowerSet_minimal P hL₂ hmin₂
    have hev₂ := hleaf σ₂ hσ₂; rw [ComparisonTree.eval_leaf, ← he₂] at hev₂
    have hL₂_eq : L₂.ncard = i - 1 := congr_arg Fin.val (σ₂.injective hev₂)
    have h1 : L₂.ncard + 1 = Uᶜ.ncard := Set.ncard_sdiff_singleton_add_one (po_lt_irrefl P e)
    have h2 : Uᶜ.ncard + {x : α | P.lt e x}.ncard = Fintype.card α := by
      change Uᶜ.ncard + U.ncard = Fintype.card α
      rw [← Set.ncard_union_eq disjoint_compl_left, Set.compl_union_self, Set.ncard_univ,
        Nat.card_eq_fintype_card]
    exact ⟨hpred_eq, by omega⟩
  · rw [ComparisonTree.eval_leaf]
    let D : Set α := {x : α | P.lt x e}; let U : Set α := {x : α | P.lt e x}
    have hdisj_De : Disjoint D {e} := Set.disjoint_singleton_right.mpr (po_lt_irrefl P e)
    have hdisj_DU : Disjoint (D ∪ {e}) U := Set.disjoint_left.mpr fun x hx hxU ↦
      hx.elim (fun hxD ↦ po_lt_irrefl P x (po_lt_trans P hxD hxU)) fun hxe ↦
        po_lt_irrefl P x (by dsimp [U] at hxU; rwa [← Set.mem_singleton_iff.mp hxe] at hxU)
    have hpart : D ∪ {e} ∪ U = Set.univ := Set.eq_of_subset_of_ncard_le (Set.subset_univ _) <| by
      rw [Set.ncard_union_eq hdisj_DU, Set.ncard_union_eq hdisj_De, Set.ncard_singleton, hpred,
        hsucc, Set.ncard_univ, Nat.card_eq_fintype_card]; omega
    have hD_eq : {x : α | σ.symm x < σ.symm e} = D := by
      ext x; simp only [Set.mem_ofPred_eq, D]
      refine ⟨fun hlt ↦ ?_, fun hlt ↦ @Equiv.IsLinearExtension.symm_lt_of_lt _ _ _ P σ hσ x e hlt⟩
      rcases (hpart.symm ▸ Set.mem_univ x : x ∈ D ∪ {e} ∪ U) with (hxD | rfl) | hxU
      exacts [hxD, (lt_irrefl _ hlt).elim,
        (lt_asymm hlt (@Equiv.IsLinearExtension.symm_lt_of_lt _ _ _ P σ hσ e x hxU)).elim]
    have hval : (σ.symm e : ℕ) = i - 1 := by rw [← ncard_lt_symm_eq σ (σ.symm e), hD_eq, hpred]
    exact (σ.eq_symm_apply.mp (Fin.ext hval.symm)).symm
/-- For $1 \le i \le |\alpha|$, $V_i(P) = 0$ iff $(P, i)$ is solved. -/
theorem posetSelectionComplexity_eq_zero_iff (P : PartialOrder α) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ Fintype.card α) :
    posetSelectionComplexity P i = 0 ↔
      ∃ e : α, {x : α | P.lt x e}.ncard = i - 1 ∧
        {x : α | P.lt e x}.ncard = Fintype.card α - i := by
  rw [← Nat.le_zero, posetSelectionComplexity_le_iff hi1 hi2]
  refine ⟨fun ⟨T, hsel, hd⟩ ↦ ?_, fun ⟨e, hp, hs⟩ ↦
    ⟨.leaf e, (leaf_selectsRank_iff P i e).mpr ⟨hi1, hi2, hp, hs⟩, le_rfl⟩⟩
  cases T with
  | leaf e => obtain ⟨_, _, hp, hs⟩ := (leaf_selectsRank_iff P i e).mp hsel; exact ⟨e, hp, hs⟩
  | node _ _ _ _ => rw [ComparisonTree.depth_node] at hd; omega
/-- Any partial order with $V_i(P) \ne 0$ has at least one pair of incomparable elements. -/
theorem exists_incomparable_of_posetSelectionComplexity_ne_zero (P : PartialOrder α) {i : ℕ}
    (hne : posetSelectionComplexity P i ≠ 0) : ∃ a b : α, Incomparable P a b := by
  by_contra hno; push Not at hno; classical
  let L : LinearOrder α :=
    { toPartialOrder := P
      le_total := fun a b ↦ if hab : P.le a b then Or.inl hab
        else Or.inr (Decidable.byContradiction fun hba ↦ hno a b ⟨hab, hba⟩)
      toDecidableLE := Classical.decRel P.le, toDecidableEq := Classical.decEq α
      toDecidableLT := Classical.decRel P.lt }
  exact hne (@posetSelectionComplexity_of_linearOrder α L _ i)
/-- **Bellman optimality recurrence**: for $1 \le i \le |\alpha|$ and $V_i(P) \ne 0$,
$V_i(P) = 1 + \min_{a \parallel b} \max\{V_i(P + ab), V_i(P + ba)\}$. -/
theorem posetSelectionComplexity_eq_one_add_sInf (P : PartialOrder α) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ Fintype.card α) (hne : posetSelectionComplexity P i ≠ 0) :
    posetSelectionComplexity P i =
      1 + sInf {k : ℕ | ∃ (a b : α) (h : Incomparable P a b),
        k = max (posetSelectionComplexity (addComparison P h.2) i)
                (posetSelectionComplexity (addComparison P h.1) i)} := by
  classical
  set S : Set ℕ := {k : ℕ | ∃ (a b : α) (h : Incomparable P a b),
    k = max (posetSelectionComplexity (addComparison P h.2) i)
            (posetSelectionComplexity (addComparison P h.1) i)}
  obtain ⟨a₀, b₀, h₀⟩ := exists_incomparable_of_posetSelectionComplexity_ne_zero P hne
  refine le_antisymm ?_ ?_
  · obtain ⟨a, b, hab, hmin⟩ := Nat.sInf_mem (s := S) ⟨_, a₀, b₀, h₀, rfl⟩
    obtain ⟨T₁, hsel₁, hd₁⟩ := exists_selectsRank_depth_eq_posetSelectionComplexity
      (addComparison P hab.2) hi1 hi2
    obtain ⟨T₂, hsel₂, hd₂⟩ := exists_selectsRank_depth_eq_posetSelectionComplexity
      (addComparison P hab.1) hi1 hi2
    refine (posetSelectionComplexity_le_iff hi1 hi2).mpr ⟨.node a b T₁ T₂,
      ComparisonTree.selectsRank_iff.mpr ⟨⟨hi1, hi2⟩, fun e he ↦ ?_⟩,
      by rw [ComparisonTree.depth_node, hd₁, hd₂, ← hmin]⟩
    by_cases hlt : e.symm a < e.symm b
    · rw [ComparisonTree.eval_node, decide_eq_true hlt]
      exact hsel₁.eval_eq e ((isLinearExtension_addComparison_iff P hab.2 e).mpr ⟨he, hlt.le⟩)
    · rw [ComparisonTree.eval_node, decide_eq_false hlt]
      exact hsel₂.eval_eq e
        ((isLinearExtension_addComparison_iff P hab.1 e).mpr ⟨he, le_of_not_gt hlt⟩)
  · rw [le_posetSelectionComplexity_iff hi1 hi2]; intro T hsel
    induction T with
    | leaf val =>
      exact (hne (Nat.eq_zero_of_le_zero
        ((posetSelectionComplexity_le_iff hi1 hi2).mpr ⟨.leaf val, hsel, le_rfl⟩))).elim
    | node a b l r ihl ihr =>
      by_cases hab : Incomparable P a b
      · have hl_le := (posetSelectionComplexity_le_iff (P := addComparison P hab.2) hi1 hi2).mpr
          ⟨l, ComparisonTree.selectsRank_iff.mpr ⟨⟨hi1, hi2⟩, fun e he ↦ by
            obtain ⟨heP, hlt⟩ := (isLinearExtension_addComparison_iff_lt P hab.2 e).mp he
            have hev := hsel.eval_eq e heP
            rwa [ComparisonTree.eval_node, decide_eq_true hlt] at hev⟩, le_rfl⟩
        have hr_le := (posetSelectionComplexity_le_iff (P := addComparison P hab.1) hi1 hi2).mpr
          ⟨r, ComparisonTree.selectsRank_iff.mpr ⟨⟨hi1, hi2⟩, fun e he ↦ by
            obtain ⟨heP, hba⟩ := (isLinearExtension_addComparison_iff P hab.1 e).mp he
            have hev := hsel.eval_eq e heP
            rwa [ComparisonTree.eval_node, decide_eq_false (not_lt_of_ge hba)] at hev⟩, le_rfl⟩
        have hsInf_le : sInf S ≤ max l.depth r.depth :=
          (Nat.sInf_le (s := S) ⟨a, b, hab, rfl⟩).trans (max_le_max hl_le hr_le)
        rw [ComparisonTree.depth_node]; omega
      · by_cases hba : P.le b a
        · have hih := ihr (ComparisonTree.selectsRank_iff.mpr ⟨⟨hi1, hi2⟩, fun e he ↦ by
            have hle := @Equiv.IsLinearExtension.symm_le_of_le _ _ _ P.toLE e he b a hba
            have hev := hsel.eval_eq e he
            rwa [ComparisonTree.eval_node, decide_eq_false (not_lt_of_ge hle)] at hev⟩)
          rw [ComparisonTree.depth_node]; omega
        · have hab_lt : P.lt a b := (P.lt_iff_le_not_ge a b).mpr
            ⟨Decidable.byContradiction fun hn ↦ hab ⟨hn, hba⟩, hba⟩
          have hih := ihl (ComparisonTree.selectsRank_iff.mpr ⟨⟨hi1, hi2⟩, fun e he ↦ by
            have hlt := @Equiv.IsLinearExtension.symm_lt_of_lt _ _ _ P e he a b hab_lt
            have hev := hsel.eval_eq e he
            rwa [ComparisonTree.eval_node, decide_eq_true hlt] at hev⟩)
          rw [ComparisonTree.depth_node]; omega
end SolvedAndBellman
section ElementDeletion
/-- Induced partial order on $\{x : \alpha \mid x \ne z\}$ obtained by deleting element $z$. -/
@[instance_reducible]
def subposetNe {α : Type u} (P : PartialOrder α) (z : α) : PartialOrder {x : α // x ≠ z} where
  le u v := P.le u.1 v.1; lt u v := P.lt u.1 v.1; le_refl u := P.le_refl u.1
  le_trans u v w := P.le_trans u.1 v.1 w.1; lt_iff_le_not_ge u v := P.lt_iff_le_not_ge u.1 v.1
  le_antisymm u v huv hvu := Subtype.ext (P.le_antisymm u.1 v.1 huv hvu)
@[grind =] lemma subposetNe_le_iff {α : Type u} (P : PartialOrder α) (z : α)
    {u v : {x : α // x ≠ z}} : (subposetNe P z).le u v ↔ P.le u.1 v.1 := Iff.rfl
@[grind =] lemma subposetNe_lt_iff {α : Type u} (P : PartialOrder α) (z : α)
    {u v : {x : α // x ≠ z}} : (subposetNe P z).lt u v ↔ P.lt u.1 v.1 := Iff.rfl
private lemma card_subtype_ne {α : Type u} [Fintype α] (z : α) [Fintype {x : α // x ≠ z}] :
    Fintype.card {x : α // x ≠ z} = Fintype.card α - 1 := by
  rw [← Nat.card_eq_fintype_card, Order.natCard_subtype_ne, Nat.card_eq_fintype_card]
private lemma le_card_subposet_of_too_large {α : Type u} (P : PartialOrder α)
    {z : α} [Fintype {x : α // x ≠ z}] {i : ℕ} (hlarge : i ≤ {x : α | P.lt x z}.ncard) :
    i ≤ Fintype.card {x : α // x ≠ z} := by
  have hsub : {x : α | P.lt x z} ⊆ {x : α | x ≠ z} := fun x hx hxz ↦ po_lt_irrefl P z (hxz ▸ hx)
  exact hlarge.trans ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq
    (Set.fintypeCard_eq_ncard _).symm)

private lemma posetSelectionComplexity_le_subposet_of_too_large {α : Type u} [Fintype α]
    (P : PartialOrder α) {z : α} [Fintype {x : α // x ≠ z}] {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ Fintype.card α) (hlarge : i ≤ {x : α | P.lt x z}.ncard) :
    posetSelectionComplexity P i ≤ posetSelectionComplexity (subposetNe P z) i := by
  have hi2' : i ≤ Fintype.card {x : α // x ≠ z} := le_card_subposet_of_too_large P hlarge
  obtain ⟨T', hsel', hd'⟩ := exists_selectsRank_depth_eq_posetSelectionComplexity
    (subposetNe P z) hi1 hi2'
  rw [← hd', posetSelectionComplexity_le_iff hi1 hi2]
  refine ⟨T'.map Subtype.val, ComparisonTree.selectsRank_iff.mpr ⟨⟨hi1, hi2⟩, fun e he ↦ ?_⟩,
    by simp⟩
  have hcard : Fintype.card {x : α // x ≠ z} = Fintype.card α - 1 := card_subtype_ne z
  have hz_ge : i ≤ (e.symm z : ℕ) := hlarge.trans ((Set.ncard_le_ncard fun x hx ↦
    @Equiv.IsLinearExtension.symm_lt_of_lt _ _ _ P e he x z hx).trans_eq
    (ncard_lt_symm_eq e (e.symm z)))
  let invSub : {x : α // x ≠ z} → Fin (Fintype.card {x : α // x ≠ z}) := fun u ↦
    if _ : (e.symm u.1 : ℕ) < (e.symm z : ℕ) then
      ⟨(e.symm u.1 : ℕ), by have := (e.symm z).isLt; omega⟩
    else ⟨(e.symm u.1 : ℕ) - 1, by
      have := (e.symm u.1).isLt
      have : (e.symm u.1 : ℕ) ≠ (e.symm z : ℕ) := fun h ↦ u.2 (e.symm.injective (Fin.ext h)); omega⟩
  have hmono_idx : ∀ a b : {x : α // x ≠ z}, invSub a < invSub b ↔ e.symm a.1 < e.symm b.1 := by
    intro a b
    have hnea : (e.symm a.1 : ℕ) ≠ (e.symm z : ℕ) := fun h ↦ a.2 (e.symm.injective (Fin.ext h))
    have hneb : (e.symm b.1 : ℕ) ≠ (e.symm z : ℕ) := fun h ↦ b.2 (e.symm.injective (Fin.ext h))
    simp only [Fin.lt_def, invSub]; split_ifs <;> dsimp <;> omega
  have hinj : Function.Injective invSub := fun a b hab ↦ by
    by_contra hne; rcases lt_trichotomy (e.symm a.1) (e.symm b.1) with hlt | heq | hgt
    exacts [lt_irrefl _ (hab ▸ (hmono_idx a b).mpr hlt), hne (Subtype.ext (e.symm.injective heq)),
      lt_irrefl _ (hab ▸ (hmono_idx b a).mpr hgt)]
  let e' : Fin (Fintype.card {x : α // x ≠ z}) ≃ {x : α // x ≠ z} := (Equiv.ofBijective invSub
    ((Fintype.bijective_iff_injective_and_card invSub).mpr ⟨hinj, (Fintype.card_fin _).symm⟩)).symm
  have hsymm : ∀ u : {x : α // x ≠ z}, e'.symm u = invSub u := fun _ ↦ rfl
  have he' : @Equiv.IsLinearExtension _ _ _ (subposetNe P z).toLE e' := fun j₁ j₂ hle ↦ by
    rcases po_eq_or_lt_of_le (subposetNe P z) hle with heq | hlt
    · exact (e'.injective heq).le
    · have hlt' := ((hmono_idx (e' j₁) (e' j₂)).mpr
        (@Equiv.IsLinearExtension.symm_lt_of_lt _ _ _ P e he (e' j₁).1 (e' j₂).1 hlt)).le
      rwa [← hsymm, ← hsymm, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hlt'
  have hlt_eq : (fun a b : {x : α // x ≠ z} ↦ decide (e.symm a.1 < e.symm b.1)) =
      fun a b ↦ decide (e'.symm a < e'.symm b) := by
    funext a b; exact decide_eq_decide.mpr (by rw [hsymm, hsymm]; exact (hmono_idx a b).symm)
  rw [ComparisonTree.eval_map, hlt_eq, hsel'.eval_eq e' he']
  let target : {x : α // x ≠ z} := ⟨e ⟨i - 1, by omega⟩, fun h ↦ by
    have := congr_arg Fin.val (e.eq_symm_apply.mpr h).symm; dsimp at this; omega⟩
  have htarget : e' ⟨i - 1, by omega⟩ = target := by
    apply e'.symm.injective; rw [Equiv.symm_apply_apply, hsymm]; dsimp only [invSub, target]
    simp only [Equiv.symm_apply_apply]; rw [dite_eq_left (by omega)]
  exact congr_arg Subtype.val htarget

private def pruneMaxElem {α : Type u} [DecidableEq α] (z : α) (fb : {x : α // x ≠ z}) :
    ComparisonTree α → ComparisonTree {x : α // x ≠ z}
  | .leaf v => if hv : v ≠ z then .leaf ⟨v, hv⟩ else .leaf fb
  | .node a b l r => if ha : a = z then pruneMaxElem z fb r else if hb : b = z then
      pruneMaxElem z fb l else .node ⟨a, ha⟩ ⟨b, hb⟩ (pruneMaxElem z fb l) (pruneMaxElem z fb r)

private lemma depth_pruneMaxElem_le {α : Type u} [DecidableEq α] (z : α) (fb : {x : α // x ≠ z})
    (T : ComparisonTree α) : (pruneMaxElem z fb T).depth ≤ T.depth := by
  induction T with
  | leaf _ => dsimp only [pruneMaxElem]; split_ifs <;> simp
  | node _ _ _ _ ihl ihr =>
    dsimp only [pruneMaxElem]; split_ifs <;> simp only [ComparisonTree.depth_node]
    exacts [by omega, by omega, Nat.add_le_add_left (max_le_max ihl ihr) 1]

private lemma eval_pruneMaxElem {α : Type u} [DecidableEq α] (z : α) (fb : {x : α // x ≠ z})
    (T : ComparisonTree α) (lt : α → α → Bool) (hlt_z : ∀ x, x ≠ z → lt x z = true)
    (hgt_z : ∀ x, lt z x = false) (hne : T.eval lt ≠ z) :
    ((pruneMaxElem z fb T).eval fun u v ↦ lt u.1 v.1).1 = T.eval lt := by
  induction T with
  | leaf v =>
    rw [ComparisonTree.eval_leaf] at hne ⊢
    rw [pruneMaxElem, dite_eq_left hne, ComparisonTree.eval_leaf]
  | node a b l r ihl ihr =>
    dsimp only [pruneMaxElem]; by_cases ha : a = z
    · subst ha; simp only [↓reduceDIte]
      have hev : (ComparisonTree.node a b l r).eval lt = r.eval lt := by simp [hgt_z b]
      rw [hev] at hne ⊢; exact ihr hne
    · by_cases hb : b = z
      · subst hb; simp only [ha, ↓reduceDIte]
        have hev : (ComparisonTree.node a b l r).eval lt = l.eval lt := by simp [hlt_z a ha]
        rw [hev] at hne ⊢; exact ihl hne
      · simp only [ha, hb, ↓reduceDIte, ComparisonTree.eval_node]
        cases h : lt a b <;> simp only [Bool.false_eq_true, ↓reduceIte]
        exacts [ihr (by simpa [h] using hne), ihl (by simpa [h] using hne)]

private lemma posetSelectionComplexity_subposet_of_isMax_too_large {α : Type u} [Fintype α]
    (P : PartialOrder α) {z : α} [Fintype {x : α // x ≠ z}] {i : ℕ} (hi1 : 1 ≤ i)
    (hi2 : i ≤ Fintype.card α) (hz_max : ∀ y : α, ¬ P.lt z y)
    (hlarge : i ≤ {x : α | P.lt x z}.ncard) :
    posetSelectionComplexity P i = posetSelectionComplexity (subposetNe P z) i := by
  refine le_antisymm (posetSelectionComplexity_le_subposet_of_too_large P hi1 hi2 hlarge) ?_
  classical
  have hi2' : i ≤ Fintype.card {x : α // x ≠ z} := le_card_subposet_of_too_large P hlarge
  have hcard : Fintype.card {x : α // x ≠ z} = Fintype.card α - 1 := card_subtype_ne z
  have h0 : 0 < Fintype.card α := by omega
  have hisMax : @IsMax α P.toLE z := fun y hzy ↦
    Decidable.byContradiction fun hyz ↦ hz_max y ((P.lt_iff_le_not_ge z y).mpr ⟨hzy, hyz⟩)
  obtain ⟨T, hsel, hd⟩ := exists_selectsRank_depth_eq_posetSelectionComplexity P hi1 hi2
  let fb : {x : α // x ≠ z} := Classical.choice (Fintype.card_pos_iff.mp (by omega))
  rw [← hd, posetSelectionComplexity_le_iff hi1 hi2']
  refine ⟨pruneMaxElem z fb T, ComparisonTree.selectsRank_iff.mpr ⟨⟨hi1, hi2'⟩, fun e' he' ↦ ?_⟩,
    depth_pruneMaxElem_le z fb T⟩
  let lifted := (@Order.linearExtensionLastFiberEquiv α P _ h0 z hisMax _).symm ⟨e', he'⟩
  let e : Fin (Fintype.card α) ≃ α := lifted.1.1
  have he_lt : ∀ (j : Fin (Fintype.card α)) (hj : (j : ℕ) < Fintype.card {x : α // x ≠ z}),
      e j = (e' ⟨j, hj⟩).1 :=
    @Order.coe_linearExtensionLastFiberEquiv_symm_apply_lt α P _ h0 z hisMax _ ⟨e', he'⟩
  have hsymm_z : e.symm z = ⟨Fintype.card α - 1, Nat.sub_lt h0 zero_lt_one⟩ :=
    (e.eq_symm_apply.mpr lifted.2).symm
  have hsymm_sub : ∀ u : {x : α // x ≠ z}, (e.symm u.1 : ℕ) = (e'.symm u : ℕ) := fun u ↦ by
    let j := e'.symm u
    have hej : e ⟨j, by have := j.isLt; omega⟩ = u.1 := by rw [he_lt _ j.isLt]; simp [j]
    exact congr_arg Fin.val (e.eq_symm_apply.mpr hej).symm
  let lt : α → α → Bool := fun a b ↦ decide (e.symm a < e.symm b)
  have hlt_z : ∀ x : α, x ≠ z → lt x z = true := fun x hxz ↦ by
    simp only [lt, decide_eq_true_eq, Fin.lt_def, hsymm_z, hsymm_sub ⟨x, hxz⟩]
    have := (e'.symm ⟨x, hxz⟩).isLt; omega
  have hgt_z : ∀ x : α, lt z x = false := fun x ↦ by
    simp only [lt, decide_eq_false_iff_not, not_lt, Fin.le_def, hsymm_z]
    exact Nat.le_sub_one_of_lt (e.symm x).isLt
  have hi_sub : i - 1 < Fintype.card {x : α // x ≠ z} := by omega
  have hev_T : T.eval lt = (e' ⟨i - 1, hi_sub⟩).1 := by
    rw [hsel.eval_eq e lifted.1.2, he_lt ⟨i - 1, by omega⟩ hi_sub]
  have hlt_sub : (fun u v : {x : α // x ≠ z} ↦ decide (e'.symm u < e'.symm v)) =
      fun u v ↦ lt u.1 v.1 := by
    funext u v; exact decide_eq_decide.mpr (by simp only [Fin.lt_def, hsymm_sub])
  ext; rw [hlt_sub, eval_pruneMaxElem z fb T lt hlt_z hgt_z (hev_T ▸ (e' ⟨i - 1, hi_sub⟩).2), hev_T]
/-- **Deletion of too-large elements**: if element $z$ has at least $i$ strict predecessors in $P$,
then $i \le |\{x \mid x \ne z\}|$ and deleting $z$ leaves $V_i$ unchanged. -/
theorem posetSelectionComplexity_subposet_of_too_large {α : Type u} [Fintype α]
    (P : PartialOrder α) {z : α} [Fintype {x : α // x ≠ z}] {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ Fintype.card α) (hlarge : i ≤ {x : α | P.lt x z}.ncard) :
    i ≤ Fintype.card {x : α // x ≠ z} ∧
      posetSelectionComplexity P i = posetSelectionComplexity (subposetNe P z) i := by
  refine ⟨le_card_subposet_of_too_large P hlarge, ?_⟩
  generalize hk : {y : α | P.lt z y}.ncard = k
  induction k using Nat.strong_induction_on generalizing α with
  | ind k ih =>
    by_cases hk0 : k = 0
    · subst hk0; have hemp : {y : α | P.lt z y} = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hk
      exact posetSelectionComplexity_subposet_of_isMax_too_large P hi1 hi2
        (fun y hy ↦ Set.notMem_empty y (hemp ▸ hy)) hlarge
    · classical
      obtain ⟨w, hw_max⟩ := @Set.Finite.exists_maximal α P.toLE ⟨P.le_trans⟩ {y : α | P.lt z y}
        (Set.toFinite _) ((Set.ncard_pos (Set.toFinite _)).mp (hk ▸ Nat.pos_of_ne_zero hk0))
      have hzw : P.lt z w := hw_max.prop; have hne_wz : w ≠ z := fun h ↦ po_lt_irrefl P z (h ▸ hzw)
      have hw_no_succ : ∀ y : α, ¬ P.lt w y := fun y hwy ↦ ((P.lt_iff_le_not_ge w y).mp hwy).2
        (hw_max.2 (po_lt_trans P hzw hwy) ((P.lt_iff_le_not_ge w y).mp hwy).1)
      have hw_large : i ≤ {x : α | P.lt x w}.ncard :=
        hlarge.trans (Set.ncard_le_ncard fun x hxz ↦ po_lt_trans P hxz hzw)
      have hstep1 := posetSelectionComplexity_subposet_of_isMax_too_large P hi1 hi2 hw_no_succ
        hw_large
      let z' : {x : α // x ≠ w} := ⟨z, hne_wz.symm⟩
      have hz'_large : i ≤ {u : {x : α // x ≠ w} | (subposetNe P w).lt u z'}.ncard := by
        have himg : {x : α | P.lt x z} =
            Subtype.val '' {u : {x : α // x ≠ w} | (subposetNe P w).lt u z'} := by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_image, Subtype.exists, subposetNe_lt_iff]
          exact ⟨fun hxz ↦
            ⟨x, fun hxw ↦ po_lt_irrefl P z (po_lt_trans P hzw (hxw ▸ hxz)), hxz, rfl⟩,
            fun ⟨_, _, hxz, rfl⟩ ↦ hxz⟩
        rwa [himg, Set.ncard_image_of_injective _ Subtype.val_injective] at hlarge
      have hz'_succ_lt : {u : {x : α // x ≠ w} | (subposetNe P w).lt z' u}.ncard < k := by
        have hc1 := Set.ncard_le_ncard (show Subtype.val ''
            {u : {x : α // x ≠ w} | (subposetNe P w).lt z' u} ⊆ {y : α | P.lt z y} \ {w} from
          fun _ ⟨⟨_, huw⟩, huz, heq⟩ ↦ heq ▸ ⟨huz, huw⟩)
        rw [Set.ncard_image_of_injective _ Subtype.val_injective,
          Set.ncard_sdiff_singleton_of_mem hzw, hk] at hc1; omega
      have hstep2 := ih _ hz'_succ_lt (subposetNe P w) (le_card_subposet_of_too_large P hw_large)
        hz'_large rfl
      let w' : {x : α // x ≠ z} := ⟨w, hne_wz⟩
      have hw'_large : i ≤ {u : {x : α // x ≠ z} | (subposetNe P z).lt u w'}.ncard :=
        hlarge.trans ((Set.ncard_le_ncard (show {x : α | P.lt x z} ⊆
            Subtype.val '' {u : {x : α // x ≠ z} | (subposetNe P z).lt u w'} from
          fun x hxz ↦ ⟨⟨x, fun h ↦ po_lt_irrefl P z (h ▸ hxz)⟩,
            po_lt_trans P hxz hzw, rfl⟩)).trans_eq
          (Set.ncard_image_of_injective _ Subtype.val_injective))
      have hstep3 := posetSelectionComplexity_subposet_of_isMax_too_large (subposetNe P z)
        hi1 (le_card_subposet_of_too_large P hlarge) (fun u hu ↦ hw_no_succ u.1 hu) hw'_large
      let iso : {u : {x : α // x ≠ w} // u ≠ z'} ≃ {u : {x : α // x ≠ z} // u ≠ w'} :=
        { toFun := fun u ↦
            ⟨⟨u.1.1, fun h ↦ u.2 (Subtype.ext h)⟩, fun h ↦ u.1.2 (congr_arg Subtype.val h)⟩
          invFun := fun u ↦
            ⟨⟨u.1.1, fun h ↦ u.2 (Subtype.ext h)⟩, fun h ↦ u.1.2 (congr_arg Subtype.val h)⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      exact hstep1.trans (hstep2.trans
        ((posetSelectionComplexity_congr iso (fun _ _ ↦ Iff.rfl) i).trans hstep3.symm))
/-- **Deletion of too-small elements**: if element $z$ has at least $|\alpha| - i + 1$ strict
successors in $P$, then $2 \le i$ and deleting $z$ reduces the target rank by $1$. -/
theorem posetSelectionComplexity_subposet_of_too_small {α : Type u} [Fintype α]
    (P : PartialOrder α) {z : α} [Fintype {x : α // x ≠ z}] {i : ℕ} (hi1 : 1 ≤ i)
    (hi2 : i ≤ Fintype.card α) (hsmall : Fintype.card α - i + 1 ≤ {x : α | P.lt z x}.ncard) :
    2 ≤ i ∧ posetSelectionComplexity P i = posetSelectionComplexity (subposetNe P z) (i - 1) := by
  have hsucc_bound : {x : α | P.lt z x}.ncard ≤ Fintype.card α - 1 := by
    have hsub : {x : α | P.lt z x} ⊆ {x : α | x ≠ z} := fun x hx hxz ↦ po_lt_irrefl P z (hxz ▸ hx)
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq
      ((Set.fintypeCard_eq_ncard _).symm.trans (card_subtype_ne z))
  refine ⟨by omega, ?_⟩; classical
  let Pop := @OrderDual.instPartialOrder α P; let z' : αᵒᵈ := OrderDual.toDual z
  let j : ℕ := Fintype.card α + 1 - i
  have hpred_dual : j ≤ {x : αᵒᵈ | Pop.lt x z'}.ncard := by
    have himg : {x : αᵒᵈ | Pop.lt x z'} = OrderDual.toDual '' {x : α | P.lt z x} := by
      ext x; exact ⟨fun hx ↦ ⟨OrderDual.ofDual x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy⟩
    rw [himg, Set.ncard_image_of_injective _ OrderDual.toDual.injective]; omega
  have hcongr : posetSelectionComplexity (subposetNe Pop z') j =
      posetSelectionComplexity (@OrderDual.instPartialOrder _ (subposetNe P z)) j :=
    posetSelectionComplexity_congr (P := subposetNe Pop z')
      (Q := @OrderDual.instPartialOrder _ (subposetNe P z))
      (@OrderIso.subtypeNeOrderDualOrderIso α P.toPreorder z).toEquiv (fun _ _ ↦ Iff.rfl) j
  rw [posetSelectionComplexity_orderDual P hi1 hi2,
    (posetSelectionComplexity_subposet_of_too_large Pop (by omega)
      (by change j ≤ Fintype.card α; omega) hpred_dual).2, hcongr,
    show j = Fintype.card {x : α // x ≠ z} + 1 - (i - 1) by rw [card_subtype_ne z]; omega]
  exact (posetSelectionComplexity_orderDual (subposetNe P z) (i := i - 1) (by omega)
    (by rw [card_subtype_ne z]; omega)).symm
end ElementDeletion
section TransferLemma
private def restrictLast {n : ℕ} (fb : Fin n) :
    ComparisonTree (Fin (n + 1)) → ComparisonTree (Fin n)
  | .leaf v => if hv : (v : ℕ) < n then .leaf ⟨v, hv⟩ else .leaf fb
  | .node a b l r => if ha : a = Fin.last n then restrictLast fb r else if hb : b = Fin.last n then
      restrictLast fb l else .node ⟨a, Fin.val_lt_last ha⟩ ⟨b, Fin.val_lt_last hb⟩
      (restrictLast fb l) (restrictLast fb r)
private def usesLast {n : ℕ} :
    ComparisonTree (Fin (n + 1)) → (Fin (n + 1) → Fin (n + 1) → Bool) → Prop
  | .leaf _, _ => False
  | .node a b l r, lt =>
    a = Fin.last n ∨ b = Fin.last n ∨ if lt a b then usesLast l lt else usesLast r lt
private lemma restrictLast_eval_and_cost {n : ℕ} (fb : Fin n) (T : ComparisonTree (Fin (n + 1)))
    (lt₁ lt₂ : Fin (n + 1) → Fin (n + 1) → Bool)
    (hlt_last : ∀ u, u ≠ Fin.last n → lt₁ u (Fin.last n) = true)
    (hgt_last : ∀ u, lt₁ (Fin.last n) u = false)
    (heq_nonlast : ∀ u v, u ≠ Fin.last n → v ≠ Fin.last n → lt₂ u v = lt₁ u v) :
    (restrictLast fb T).pathCost (fun u v : Fin n ↦ lt₁ u.castSucc v.castSucc) ≤ T.pathCost lt₁ ∧
    (T.eval lt₁ ≠ Fin.last n → ((restrictLast fb T).eval
      (fun u v : Fin n ↦ lt₁ u.castSucc v.castSucc)).castSucc = T.eval lt₁) ∧
    (usesLast T lt₁ → (restrictLast fb T).pathCost
      (fun u v : Fin n ↦ lt₁ u.castSucc v.castSucc) + 1 ≤ T.pathCost lt₁) ∧
    (¬ usesLast T lt₁ → T.eval lt₂ = T.eval lt₁) := by
  induction T with
  | leaf v =>
    refine ⟨by dsimp only [restrictLast]; split_ifs <;> rfl, fun hv ↦ ?_, False.elim, fun _ ↦ rfl⟩
    rw [ComparisonTree.eval_leaf] at hv ⊢
    rw [restrictLast, dite_eq_left (Fin.val_lt_last hv), ComparisonTree.eval_leaf]; ext; rfl
  | node a b l r ihl ihr =>
    obtain ⟨ihl_le, ihl_ev, ihl_cost, ihl_eq⟩ := ihl
    obtain ⟨ihr_le, ihr_ev, ihr_cost, ihr_eq⟩ := ihr
    refine ⟨?_, fun hne ↦ ?_, fun huse ↦ ?_, fun hnuse ↦ ?_⟩
    · dsimp only [restrictLast]; by_cases ha : a = Fin.last n
      · subst ha; simp [hgt_last b]; omega
      · by_cases hb : b = Fin.last n
        · subst hb; simp [ha, hlt_last a ha]; omega
        · simp only [ha, hb, ↓reduceDIte, ComparisonTree.pathCost_node]
          rw [show (⟨a, Fin.val_lt_last ha⟩ : Fin n).castSucc = a by ext; rfl,
              show (⟨b, Fin.val_lt_last hb⟩ : Fin n).castSucc = b by ext; rfl]
          cases lt₁ a b <;> dsimp <;> omega
    · dsimp only [restrictLast]; by_cases ha : a = Fin.last n
      · subst ha; simp only [↓reduceDIte]
        have hev : (ComparisonTree.node (Fin.last n) b l r).eval lt₁ = r.eval lt₁ := by
          simp [hgt_last b]
        rw [hev] at hne ⊢; exact ihr_ev hne
      · by_cases hb : b = Fin.last n
        · subst hb; simp only [ha, ↓reduceDIte]
          have hev : (ComparisonTree.node a (Fin.last n) l r).eval lt₁ = l.eval lt₁ := by
            simp [hlt_last a ha]
          rw [hev] at hne ⊢; exact ihl_ev hne
        · simp only [ha, hb, ↓reduceDIte, ComparisonTree.eval_node]
          rw [ComparisonTree.eval_node] at hne
          rw [show (⟨a, Fin.val_lt_last ha⟩ : Fin n).castSucc = a by ext; rfl,
              show (⟨b, Fin.val_lt_last hb⟩ : Fin n).castSucc = b by ext; rfl]
          cases hab : lt₁ a b <;> simp only [hab, Bool.false_eq_true, ↓reduceIte] at hne ⊢
          exacts [ihr_ev hne, ihl_ev hne]
    · dsimp only [restrictLast, usesLast] at huse ⊢; by_cases ha : a = Fin.last n
      · subst ha; simp [hgt_last b]; omega
      · by_cases hb : b = Fin.last n
        · subst hb; simp [ha, hlt_last a ha]; omega
        · simp only [ha, hb, false_or, ↓reduceDIte, ComparisonTree.pathCost_node] at huse ⊢
          rw [show (⟨a, Fin.val_lt_last ha⟩ : Fin n).castSucc = a by ext; rfl,
              show (⟨b, Fin.val_lt_last hb⟩ : Fin n).castSucc = b by ext; rfl]
          cases hab : lt₁ a b <;> simp only [hab, Bool.false_eq_true, ↓reduceIte] at huse ⊢
          exacts [by have := ihr_cost huse; omega, by have := ihl_cost huse; omega]
    · dsimp only [usesLast] at hnuse; push Not at hnuse; obtain ⟨ha, hb, hrest⟩ := hnuse
      rw [ComparisonTree.eval_node, ComparisonTree.eval_node, heq_nonlast a b ha hb]
      cases hab : lt₁ a b <;> simp only [Bool.false_eq_true, ↓reduceIte]
      exacts [ihr_eq (by simpa [hab] using hrest), ihl_eq (by simpa [hab] using hrest)]
private lemma exists_top_bot_lifts {n : ℕ} (hn : 1 ≤ n) (e : Fin n ≃ Fin n) :
    ∃ e_top e_bot : Fin (n + 1) ≃ Fin (n + 1),
      (∀ j : Fin n, e_top j.castSucc = (e j).castSucc) ∧
      (∀ u : Fin n, (e_top.symm u.castSucc : ℕ) = (e.symm u : ℕ)) ∧
      (e_top.symm (Fin.last n) : ℕ) = n ∧ e_bot ⟨0, by omega⟩ = Fin.last n ∧
      (∀ j : Fin n, e_bot j.succ = (e j).castSucc) ∧
      (∀ u : Fin n, (e_bot.symm u.castSucc : ℕ) = (e.symm u : ℕ) + 1) := by
  let e_top := finSuccEquivLast.trans ((Equiv.optionCongr e).trans finSuccEquivLast.symm)
  let e_bot := (finSuccEquiv n).trans ((Equiv.optionCongr e).trans finSuccEquivLast.symm)
  have htop_cast : ∀ j : Fin n, e_top j.castSucc = (e j).castSucc := fun j ↦ by simp [e_top]
  have htop_last : e_top (Fin.last n) = Fin.last n := by simp [e_top]
  have hbot_zero : e_bot ⟨0, by omega⟩ = Fin.last n := by change e_bot 0 = Fin.last n; simp [e_bot]
  have hbot_succ : ∀ j : Fin n, e_bot j.succ = (e j).castSucc := fun j ↦ by simp [e_bot]
  refine ⟨e_top, e_bot, htop_cast, fun u ↦ ?_,
    congr_arg Fin.val (e_top.eq_symm_apply.mpr htop_last).symm, hbot_zero, hbot_succ, fun u ↦ ?_⟩
  · have hj : e_top (e.symm u).castSucc = u.castSucc := by rw [htop_cast, e.apply_symm_apply]
    exact congr_arg Fin.val (e_top.eq_symm_apply.mpr hj).symm
  · have hj : e_bot (e.symm u).succ = u.castSucc := by rw [hbot_succ, e.apply_symm_apply]
    exact congr_arg Fin.val (e_bot.eq_symm_apply.mpr hj).symm
/-- **Transfer Lemma (left)**: for $1 \le i \le n$, $V_i(n) + 1 \le V_i(n + 1)$. -/
theorem transfer_lemma_left {n i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n) :
    selectionComplexity n i + 1 ≤ selectionComplexity (n + 1) i := by
  have hc_n : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hc_n1 : Fintype.card (Fin (n + 1)) = n + 1 := Fintype.card_fin (n + 1)
  have hi2_n : i ≤ Fintype.card (Fin n) := hc_n.symm ▸ hi2
  obtain ⟨T, hsel, hd⟩ := exists_selectsRank_depth_eq_posetSelectionComplexity
    (discretePartialOrder (Fin (n + 1))) hi1 (by rw [hc_n1]; omega)
  rw [selectionComplexity_def, selectionComplexity_def]
  let T' : ComparisonTree (Fin n) := restrictLast ⟨0, by omega⟩ T
  suffices hmain : ∀ e : Fin (Fintype.card (Fin n)) ≃ Fin n,
      T'.eval (fun u v ↦ decide (e.symm u < e.symm v)) = e ⟨i - 1, by omega⟩ ∧
      T'.pathCost (fun u v ↦ decide (e.symm u < e.symm v)) + 1 ≤ T.depth by
    have hpos : 1 ≤ T.depth := by have := (hmain (finCongr hc_n)).2; omega
    have hle : posetSelectionComplexity (discretePartialOrder (Fin n)) i ≤ T.depth - 1 :=
      (posetSelectionComplexity_le_iff_hasWorstCostLe hi1 hi2_n).mpr ⟨T',
        ComparisonTree.selectsRank_iff.mpr ⟨⟨hi1, hi2_n⟩, fun e _ ↦ (hmain e).1⟩,
        fun e _ ↦ by have := (hmain e).2; omega⟩; omega
  intro e; let e₀ : Fin n ≃ Fin n := (finCongr hc_n.symm).trans e
  obtain ⟨e_top₀, e_bot₀, htop_cast, htop_symm_cast, htop_symm_last, hbot_zero, hbot_succ,
    hbot_symm_cast⟩ := exists_top_bot_lifts (hi1.trans hi2) e₀
  let e_top : Fin (Fintype.card (Fin (n + 1))) ≃ Fin (n + 1) := (finCongr hc_n1).trans e_top₀
  let e_bot : Fin (Fintype.card (Fin (n + 1))) ≃ Fin (n + 1) := (finCongr hc_n1).trans e_bot₀
  let lt₁ : Fin (n + 1) → Fin (n + 1) → Bool := fun a b ↦ decide (e_top.symm a < e_top.symm b)
  let lt₂ : Fin (n + 1) → Fin (n + 1) → Bool := fun a b ↦ decide (e_bot.symm a < e_bot.symm b)
  have hlt_last : ∀ u : Fin (n + 1), u ≠ Fin.last n → lt₁ u (Fin.last n) = true := fun u hu ↦ by
    let u' : Fin n := ⟨u, Fin.val_lt_last hu⟩; rw [show u = u'.castSucc by ext; rfl]
    simp only [lt₁, e_top, Equiv.symm_trans_apply, finCongr_symm, decide_eq_true_eq, Fin.lt_def,
      finCongr_apply, Fin.val_cast, htop_symm_cast u', htop_symm_last]; exact (e₀.symm u').isLt
  have hgt_last : ∀ u : Fin (n + 1), lt₁ (Fin.last n) u = false := fun u ↦ by
    simp only [lt₁, e_top, Equiv.symm_trans_apply, finCongr_symm, decide_eq_false_iff_not, not_lt,
      Fin.le_def, finCongr_apply, Fin.val_cast, htop_symm_last]
    exact Nat.le_of_lt_succ (e_top₀.symm u).isLt
  have heq_nonlast : ∀ u v : Fin (n + 1), u ≠ Fin.last n → v ≠ Fin.last n → lt₂ u v = lt₁ u v :=
    fun u v hu hv ↦ by
      let u' : Fin n := ⟨u, Fin.val_lt_last hu⟩; let v' : Fin n := ⟨v, Fin.val_lt_last hv⟩
      rw [show u = u'.castSucc by ext; rfl, show v = v'.castSucc by ext; rfl]
      exact decide_eq_decide.mpr (by simp only [e_top, e_bot, Equiv.symm_trans_apply,
        finCongr_symm, Fin.lt_def, finCongr_apply, Fin.val_cast, hbot_symm_cast, htop_symm_cast]
                                     omega)
  obtain ⟨_, hT_ev, hT_cost, hT_eq⟩ :=
    restrictLast_eval_and_cost ⟨0, by omega⟩ T lt₁ lt₂ hlt_last hgt_last heq_nonlast
  have hev₁ : T.eval lt₁ = (e ⟨i - 1, by omega⟩).castSucc := by
    rw [hsel.eval_eq e_top (isLinearExtension_discretePartialOrder e_top)]
    change e_top₀ ⟨i - 1, by omega⟩ = (e ⟨i - 1, by omega⟩).castSucc
    rw [show (⟨i - 1, by omega⟩ : Fin (n + 1)) = (⟨i - 1, by omega⟩ : Fin n).castSucc by ext; rfl,
      htop_cast]; rfl
  have huse : usesLast T lt₁ := by
    by_contra hnuse; have heq_ev := (hT_eq hnuse).symm.trans
      (hsel.eval_eq e_bot (isLinearExtension_discretePartialOrder e_bot))
    rw [hev₁] at heq_ev; change (e ⟨i - 1, by omega⟩).castSucc = e_bot₀ ⟨i - 1, by omega⟩ at heq_ev
    by_cases hi_one : i = 1
    · subst hi_one; simp only [Nat.sub_self, hbot_zero] at heq_ev
      exact Fin.castSucc_ne_last _ heq_ev
    · rw [show (⟨i - 1, by omega⟩ : Fin (n + 1)) = (⟨i - 2, by omega⟩ : Fin n).succ from
        Fin.ext (by dsimp; omega), hbot_succ] at heq_ev
      have hinj := congr_arg Fin.val (e.injective (Fin.castSucc_injective _ heq_ev))
      dsimp at hinj; omega
  have hlt_cast : (fun u v : Fin n ↦ lt₁ u.castSucc v.castSucc) =
      fun u v ↦ decide (e.symm u < e.symm v) := by
    funext u v; exact decide_eq_decide.mpr (by simp only [e_top, e₀, Equiv.symm_trans_apply,
      finCongr_symm, Fin.lt_def, finCongr_apply, Fin.val_cast, htop_symm_cast])
  refine ⟨Fin.castSucc_injective _ ?_, ?_⟩
  · rw [← hlt_cast, hT_ev (hev₁ ▸ Fin.castSucc_ne_last _), hev₁]
  · rw [← hlt_cast]; exact (hT_cost huse).trans (T.pathCost_le_depth lt₁)
/-- **Transfer Lemma (right)**: for $1 \le i \le n$, $V_i(n) + 1 \le V_{i + 1}(n + 1)$. -/
theorem transfer_lemma_right {n i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n) :
    selectionComplexity n i + 1 ≤ selectionComplexity (n + 1) (i + 1) := by
  have hi2' : i + 1 ≤ n + 1 := by omega
  rw [selectionComplexity_symm hi1 hi2, selectionComplexity_symm (by omega) hi2',
    show n + 1 + 1 - (i + 1) = n + 1 - i by omega]; exact transfer_lemma_left (by omega) (by omega)
end TransferLemma
end Papers.arxiv_2610_18740
end
