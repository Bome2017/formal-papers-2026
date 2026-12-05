module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan P. Aguilera, Nick Bezhanishvili, Tenyo
   Takahashi, "The Cardinalities of Intervals of Equational Theories and Logics",
   arXiv:2603.27203v2, https://arxiv.org/abs/2603.27203v2, DOI:
   https://doi.org/10.1017/s1755020326101269. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Logic.Modal.TenseTabularity
public import Papers.arxiv_2603_27203.DescriptiveCoding

import PaperLib.Computability.Primrec.Arithmetic
import Mathlib.Computability.Primrec.List
import Mathlib.Logic.Encodable.Basic
import TauCeti.Computability.Primrec.Bitwise

/-!
# Pretabular Extensions of Tense Logics and Cardinality Dichotomy

Formalizes **Lemma 3.12**, **Lemma 3.13**, and **Theorem 3.14** of Aguilera, Bezhanishvili,
and Takahashi (*The Cardinalities of Intervals of Equational Theories and Logics*,
`arXiv:2603.27203v2`), using standard Lean axioms only:

- **Finite-axiomatization characterization of pretabularity**:
  `tensePTAB`, `tense_isPretabular_iff_fin_ax`, `tense_isPretabular_iff_finset_ax`, and
  non-vacuity witnesses (`isPretabular_univInfLogic`, `tensePTAB_ktLogic_nonempty`,
  `ktLogic_not_isPretabular`).
- **Gödel coding and coded Hilbert proof predicate**: `validTenseCode`, `encodeTenseLogic`,
  `substTenseCode`, `ValidTenseSubstEnc`, `codedNExtTense` (`codedNExtTense_isPi0In_one`), and
  the relativized recursive proof family `tenseProofFam` (`tenseProofFam_isRecFam`,
  `mem_closure_insert_iff_exists_tenseProofFam`).
- **$\Pi^0_2$ characterization, complexity, and dichotomy (`\label{Lem pretabular Pi02}` &
  `\label{Thm tense pretab}`)**: `mem_tensePTAB_iff_char`, `tensePTAB_isPi0In_two`, and
  `tense_ptab_card_dichotomy`.

## Source correspondence

`main.tex` (lines 459–491): `\label{fact tense tab}`, and
`\label{Thm tense pretab}` (Theorem 3.14).
-/

public section

open TenseFormula TenseLogic Set Cardinal
open scoped Computability

namespace Papers.arxiv_2603_27203

/-! ### Pretabular extensions and Lemma 3.12 -/

section PretabularCharacterization

/-- The set `tensePTAB L` of pretabular normal extensions of a tense logic `L`. -/
def tensePTAB (L : Set (TenseFormula ℕ)) : Set (Set (TenseFormula ℕ)) :=
  {L' | L ⊆ L' ∧ IsPretabular L'}

/-- Definitional unfolding of `tensePTAB`. -/
lemma tensePTAB_def (L : Set (TenseFormula ℕ)) :
    tensePTAB L = {L' | L ⊆ L' ∧ IsPretabular L'} := by rw [tensePTAB]

/-- Membership characterization of `tensePTAB`. -/
@[simp, grind =]
lemma mem_tensePTAB_iff {L L' : Set (TenseFormula ℕ)} :
    L' ∈ tensePTAB L ↔ L ⊆ L' ∧ IsPretabular L' := Iff.rfl

private lemma closure_isConsistent_of_subset {Γ L' : Set (TenseFormula ℕ)}
    (hsub : Γ ⊆ L') (hL'norm : IsNormal L') (hL'cons : IsConsistent L') :
    IsConsistent (closure Γ) := (isConsistent_iff _).mpr fun hbot ↦
  (isConsistent_iff _).mp hL'cons (closure_minimal hsub hL'norm hbot)

/-- **Lemma 3.12**: a normal consistent tense logic `L`
is pretabular iff it is not tabular while every consistent single-formula extension
`closure (insert φ L)` (`φ ∉ L`) is tabular. -/
theorem tense_isPretabular_iff_fin_ax {L : Set (TenseFormula ℕ)}
    (hnorm : IsNormal L) (hcons : IsConsistent L) :
    IsPretabular L ↔ ¬ IsTabular L ∧ ∀ φ : TenseFormula ℕ,
      φ ∉ L → IsConsistent (closure (insert φ L)) → IsTabular (closure (insert φ L)) := by
  rw [isPretabular_iff]; constructor
  · rintro ⟨_, _, hntab, hmax⟩
    refine ⟨hntab, fun φ hφ hconsφ ↦ hmax (closure (insert φ L)) (isNormal_closure _) ?_ hconsφ⟩
    exact Set.ssubset_iff_exists.mpr ⟨(Set.subset_insert φ L).trans (subset_closure _),
      φ, subset_closure (insert φ L) (Set.mem_insert φ L), hφ⟩
  · rintro ⟨hntab, hfin⟩
    refine ⟨hnorm, hcons, hntab, fun L' hL'norm hssub hL'cons ↦ ?_⟩
    obtain ⟨φ, hφL', hφL⟩ := Set.exists_of_ssubset hssub
    have hsub : insert φ L ⊆ L' := Set.insert_subset hφL' hssub.1
    have hMc : IsConsistent (closure (insert φ L)) :=
      closure_isConsistent_of_subset hsub hL'norm hL'cons
    obtain ⟨k, hk⟩ := (isTabular_iff_exists_tabFormula_mem (isNormal_closure _) hMc).mp
      (hfin φ hφL hMc)
    exact isTabular_of_tabFormula_mem hL'norm hL'cons (closure_minimal hsub hL'norm hk)

/-- **Lemma 3.12 (`Finset` form)**: a normal consistent tense logic `L` is pretabular iff it is
not tabular while every proper consistent finitely axiomatized extension `closure (L ∪ ↑Γ)` is
tabular. -/
theorem tense_isPretabular_iff_finset_ax {L : Set (TenseFormula ℕ)}
    (hnorm : IsNormal L) (hcons : IsConsistent L) :
    IsPretabular L ↔ ¬ IsTabular L ∧ ∀ Γ : Finset (TenseFormula ℕ),
      L ⊂ closure (L ∪ ↑Γ) → IsConsistent (closure (L ∪ ↑Γ)) → IsTabular (closure (L ∪ ↑Γ)) := by
  constructor
  · intro hpret; rw [isPretabular_iff] at hpret
    exact ⟨hpret.2.2.1, fun Γ hssub hconsΓ ↦
      hpret.2.2.2 (closure (L ∪ ↑Γ)) (isNormal_closure _) hssub hconsΓ⟩
  · rintro ⟨hntab, hfinset⟩
    refine (tense_isPretabular_iff_fin_ax hnorm hcons).mpr ⟨hntab, fun φ hφ hconsφ ↦ ?_⟩
    have hu : L ∪ ↑({φ} : Finset (TenseFormula ℕ)) = insert φ L := by ext ψ; simp
    simpa [hu] using hfinset {φ} (by
      rw [hu]; exact Set.ssubset_iff_exists.mpr ⟨(Set.subset_insert φ L).trans (subset_closure _),
        φ, subset_closure (insert φ L) (Set.mem_insert φ L), hφ⟩) (by simpa [hu] using hconsφ)

private lemma top_mem_of_maxConsistent {L w : Set (TenseFormula ℕ)}
    (hL : IsNormal L) (hw : MaxConsistent L w) : (top : TenseFormula ℕ) ∈ w := by
  have ht : (top : TenseFormula ℕ).IsPropTautology := by
    rw [isPropTautology_iff]; intro v hbot _ himp; simp [top_def, neg_eq, himp, hbot]
  exact hw.subset_of_isNormal hL (((isNormal_iff L).mp hL).1 _ ht)

private lemma maxConsistent_sep_pair {L : Set (TenseFormula ℕ)} (hL : IsNormal L)
    {u v : {w : Set (TenseFormula ℕ) // MaxConsistent L w}} (hne : u ≠ v) :
    ∃ δ : TenseFormula ℕ, δ ∈ u.1 ∧ δ ∉ v.1 := by
  by_contra hnone; push Not at hnone
  apply hne; apply Subtype.ext; ext φ
  refine ⟨hnone φ, fun hφv ↦ by_contra fun hφu ↦ ?_⟩
  exact (v.2.neg_mem_iff hL φ).mp (hnone φ.neg ((u.2.neg_mem_iff hL φ).mpr hφu)) hφv

private lemma satisfies_univRel_surj {W₁ W₂ : Type*} (g : W₁ → W₂) (hg : Function.Surjective g)
    (V₂ : ℕ → Set W₂) :
    ∀ (φ : TenseFormula ℕ) (w : W₁),
      Satisfies (fun _ _ ↦ True) (fun p ↦ g ⁻¹' V₂ p) w φ ↔
        Satisfies (fun _ _ ↦ True) V₂ (g w) φ
  | .var _, _ => by simp only [satisfies_var, Set.mem_preimage]
  | .bot, _ => by simp only [satisfies_bot]
  | .and φ ψ, w => by simp only [satisfies_and, satisfies_univRel_surj g hg V₂ φ w,
      satisfies_univRel_surj g hg V₂ ψ w]
  | .imp φ ψ, w => by simp only [satisfies_imp, satisfies_univRel_surj g hg V₂ φ w,
      satisfies_univRel_surj g hg V₂ ψ w]
  | .box0 φ, _ => by
    simp only [satisfies_box0]
    exact ⟨fun h y _ ↦ let ⟨u, hu⟩ := hg y; hu ▸ (satisfies_univRel_surj g hg V₂ φ u).mp
      (h u trivial), fun h u _ ↦ (satisfies_univRel_surj g hg V₂ φ u).mpr (h (g u) trivial)⟩
  | .box1 φ, _ => by
    simp only [satisfies_box1]
    exact ⟨fun h y _ ↦ let ⟨u, hu⟩ := hg y; hu ▸ (satisfies_univRel_surj g hg V₂ φ u).mp
      (h u trivial), fun h u _ ↦ (satisfies_univRel_surj g hg V₂ φ u).mpr (h (g u) trivial)⟩

private lemma exists_fin_univRel_not_frameValid {φ : TenseFormula ℕ}
    (hnot : φ ∉ frameLogic (fun _ _ : ℕ ↦ True)) :
    ∃ (M : ℕ) (V : ℕ → Set (Fin (M + 1))) (x₀ : Fin (M + 1)),
      ¬ Satisfies (fun _ _ ↦ True) V x₀ φ := by
  classical
  rw [mem_frameLogic_iff, frameValid_iff] at hnot; push Not at hnot
  obtain ⟨V, w₀, hsat⟩ := hnot
  let tag : ℕ → (φ.varFinset → Bool) := fun u p ↦ decide (u ∈ V p.1)
  let W₂ : Type := {t : φ.varFinset → Bool // ∃ u : ℕ, tag u = t}
  let _ : Fintype W₂ := Subtype.fintype _; have _ : Nonempty W₂ := ⟨⟨tag w₀, w₀, rfl⟩⟩
  have hpos : 0 < Fintype.card W₂ := Fintype.card_pos
  let e : W₂ ≃ Fin ((Fintype.card W₂ - 1) + 1) := Fintype.equivFinOfCardEq (by omega)
  let g : ℕ → Fin ((Fintype.card W₂ - 1) + 1) := fun u ↦ e ⟨tag u, u, rfl⟩
  have hg : Function.Surjective g := fun x ↦ by
    obtain ⟨u, hu⟩ := (e.symm x).2
    exact ⟨u, by simp [g, (Subtype.ext hu : (⟨tag u, u, rfl⟩ : W₂) = e.symm x)]⟩
  let V₂ : ℕ → Set (Fin ((Fintype.card W₂ - 1) + 1)) := fun p ↦
    if hp : p ∈ φ.varFinset then {x | (e.symm x).1 ⟨p, hp⟩ = true} else ∅
  have hcongr : ∀ p ∈ φ.varFinset, V p = g ⁻¹' V₂ p := fun p hp ↦ by
    ext u; simp only [Set.mem_preimage, V₂, hp, ↓reduceDIte, Set.mem_ofPred_eq, g,
      e.symm_apply_apply, tag, decide_eq_true_eq]
  refine ⟨Fintype.card W₂ - 1, V₂, g w₀, fun hsat₂ ↦ hsat ?_⟩
  rw [satisfies_congr hcongr w₀]; exact (satisfies_univRel_surj g hg V₂ φ w₀).mpr hsat₂

private lemma connRel_eq_true_of_univInfLogic_subset {L' : Set (TenseFormula ℕ)}
    (hL' : IsNormal L') (hsub : frameLogic (fun _ _ : ℕ ↦ True) ⊆ L')
    (w₀ : {w : Set (TenseFormula ℕ) // MaxConsistent L' w}) (u v : ConnComp L' w₀) :
    connRel L' w₀ u v := by
  have hval : ∀ {ψ}, (∀ V (w : ℕ), Satisfies (fun _ _ ↦ True) V w ψ) → ψ ∈ L' :=
    fun h ↦ hsub ((mem_frameLogic_iff _ _).mpr ((frameValid_iff _ _).mpr h))
  have hT : ((TenseFormula.var 0).box0.imp (TenseFormula.var 0)) ∈ L' := hval fun _ _ ↦ by
    simp only [satisfies_imp, satisfies_box0, satisfies_var]; exact fun h ↦ h _ trivial
  have h4 : ((TenseFormula.var 0).box0.imp (TenseFormula.var 0).box0.box0) ∈ L' :=
    hval fun _ _ ↦ by
      simp only [satisfies_imp, satisfies_box0, satisfies_var]; exact fun h _ _ _ _ ↦ h _ trivial
  have hSym : ((TenseFormula.var 0).box0.biimp (TenseFormula.var 0).box1) ∈ L' :=
    hval fun _ _ ↦ by simp only [satisfies_biimp, satisfies_box0, satisfies_box1, satisfies_var]
  have hsubst := ((isNormal_iff L').mp hL').2.2.2.2.2.2.2.2
  have hrefl : ∀ x, canRel L' x x := fun x ↦ (canRel_iff _ _ _).mpr fun φ hφ ↦ by
    have hi := hsubst _ (fun _ ↦ φ) hT; simp only [subst_imp, subst_box0, subst_var] at hi
    exact (x.2.imp_mem_iff hL' _ _).mp (x.2.subset_of_isNormal hL' hi) hφ
  have hsymm : ∀ x y, canRel L' x y → canRel L' y x := fun x y hxy ↦
    (canRel_symm_box1 hL' x y).mpr fun ψ hψ ↦ by
      have hi := hsubst _ (fun _ ↦ ψ) hSym
      simp only [subst_biimp, subst_box0, subst_box1, subst_var] at hi
      have hbi := x.2.subset_of_isNormal hL' hi
      rw [biimp_eq, x.2.and_mem_iff hL', x.2.imp_mem_iff hL', x.2.imp_mem_iff hL'] at hbi
      exact (canRel_iff _ _ _).mp hxy ψ (hbi.2 hψ)
  have htrans : ∀ x y z, canRel L' x y → canRel L' y z → canRel L' x z := fun x y z hxy hyz ↦
    (canRel_iff _ _ _).mpr fun φ hφ ↦ by
      have hi := hsubst _ (fun _ ↦ φ) h4; simp only [subst_imp, subst_box0, subst_var] at hi
      exact (canRel_iff _ _ _).mp hyz φ ((canRel_iff _ _ _).mp hxy _
        ((x.2.imp_mem_iff hL' _ _).mp (x.2.subset_of_isNormal hL' hi) hφ))
  have hreach : ∀ a b, Relation.ReflTransGen (SymmRel (canRel L')) a b → canRel L' a b :=
    fun a b h ↦ by induction h with
    | refl => exact hrefl a
    | tail _ hs ih =>
      rcases (symmRel_iff _ _ _).mp hs with hc | hc
      exacts [htrans _ _ _ ih hc, htrans _ _ _ ih (hsymm _ _ hc)]
  have hrtgSym : ∀ {a b}, Relation.ReflTransGen (SymmRel (canRel L')) a b →
      Relation.ReflTransGen (SymmRel (canRel L')) b a := fun h ↦ by induction h with
    | refl => exact .refl
    | tail _ hs ih =>
      exact .trans (.single ((symmRel_iff _ _ _).mpr ((symmRel_iff _ _ _).mp hs).symm)) ih
  rw [connRel_iff]
  exact hreach u.1 v.1
    ((hrtgSym (by simpa [connComp_def] using u.2)).trans (by simpa [connComp_def] using v.2))

private lemma lConsistent_singleton_neg_tense {L : Set (TenseFormula ℕ)} (hL : IsNormal L)
    {φ : TenseFormula ℕ} (hnot : φ ∉ L) : LConsistent L {φ.neg} := by
  rw [lConsistent_iff]; intro Γ hΓ hneg
  have ht : ((conjList Γ).neg.imp φ).IsPropTautology := by
    rw [isPropTautology_iff]; intro v hbot hand himp
    simp only [neg_eq, himp, hbot, Bool.or_false, Bool.not_not]
    cases hφ : v φ with
    | true => simp
    | false =>
      have hc : v (conjList Γ) = true := by clear hneg; induction Γ with
        | nil => simp [top_def, neg_eq, himp, hbot]
        | cons γ _ ih =>
          have hγ : γ = φ.neg := hΓ γ List.mem_cons_self
          simp [conjList_cons, hand, hγ, neg_eq, himp, hbot, hφ,
            ih fun δ hδ ↦ hΓ δ (List.mem_cons_of_mem γ hδ)]
      simp [hc]
  exact hnot (((isNormal_iff L).mp hL).2.2.2.2.2.1 _ _ (((isNormal_iff L).mp hL).1 _ ht) hneg)

private def partSepFml (M : ℕ) (pt : Fin (M + 1) → TenseFormula ℕ)
    (i : Fin (M + 1)) : TenseFormula ℕ :=
  let negPref := conjList (((List.finRange (M + 1)).filter (· < i)).map fun j ↦ (pt j).neg)
  if i.1 < M then (pt i).and negPref else negPref

private lemma partSepFml_mem_of {L' : Set (TenseFormula ℕ)} (hL' : IsNormal L') {M : ℕ}
    {pt : Fin (M + 1) → TenseFormula ℕ} {w : Set (TenseFormula ℕ)} (hw : MaxConsistent L' w)
    {i : Fin (M + 1)} (hhi : i.1 < M → pt i ∈ w) (hneg : ∀ j < i, pt j ∉ w) :
    partSepFml M pt i ∈ w := by
  have hconj : conjList (((List.finRange (M + 1)).filter (· < i)).map fun j ↦ (pt j).neg) ∈
      w := by
    rw [hw.conjList_mem_iff hL']; rintro _ hγ; rcases List.mem_map.mp hγ with ⟨j, hj, rfl⟩
    exact (hw.neg_mem_iff hL' _).mpr (hneg j (decide_eq_true_eq.mp (List.mem_filter.mp hj).2))
  dsimp only [partSepFml]; split_ifs with hiM
  exacts [(hw.and_mem_iff hL' _ _).mpr ⟨hhi hiM, hconj⟩, hconj]

private lemma partSepFml_disjoint_lt {L' : Set (TenseFormula ℕ)} (hL' : IsNormal L') {M : ℕ}
    {pt : Fin (M + 1) → TenseFormula ℕ} {w : Set (TenseFormula ℕ)} (hw : MaxConsistent L' w)
    {i₁ i₂ : Fin (M + 1)} (hlt : i₁ < i₂)
    (h₁ : partSepFml M pt i₁ ∈ w) (h₂ : partSepFml M pt i₂ ∈ w) : False := by
  have hi₁M : i₁.1 < M := Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ i₂.2)
  dsimp only [partSepFml] at h₁ h₂; simp only [hi₁M, ↓reduceIte, hw.and_mem_iff hL'] at h₁
  have hconj : conjList (((List.finRange (M + 1)).filter (· < i₂)).map fun j ↦ (pt j).neg) ∈
      w := by split_ifs at h₂; exacts [((hw.and_mem_iff hL' _ _).mp h₂).2, h₂]
  rw [hw.conjList_mem_iff hL'] at hconj
  exact (hw.neg_mem_iff hL' (pt i₁)).mp (hconj _ (List.mem_map.mpr
    ⟨i₁, List.mem_filter.mpr ⟨List.mem_finRange i₁, decide_eq_true hlt⟩, rfl⟩)) h₁.1

private lemma exists_unique_partSepFml {L' : Set (TenseFormula ℕ)} (hL' : IsNormal L')
    (M : ℕ) (pt : Fin (M + 1) → TenseFormula ℕ)
    (w : {w : Set (TenseFormula ℕ) // MaxConsistent L' w}) :
    ∃! i : Fin (M + 1), partSepFml M pt i ∈ w.1 := by
  classical
  let P : ℕ → Prop := fun j ↦ ∃ hj : j < M, pt ⟨j, Nat.lt_trans hj (Nat.lt_succ_self M)⟩ ∈ w.1
  have huniq : ∀ {i₁ i₂ : Fin (M + 1)},
      partSepFml M pt i₁ ∈ w.1 → partSepFml M pt i₂ ∈ w.1 → i₁ = i₂ := fun h₁ h₂ ↦ by
    by_contra hne; rcases lt_or_gt_of_ne hne with h | h
    exacts [(partSepFml_disjoint_lt hL' w.2 h h₁ h₂).elim,
      (partSepFml_disjoint_lt hL' w.2 h h₂ h₁).elim]
  suffices ∃ i, partSepFml M pt i ∈ w.1 from
    let ⟨i, hi⟩ := this; ⟨i, hi, fun _ hj ↦ huniq hj hi⟩
  by_cases hex : ∃ j, P j
  · obtain ⟨hi₀M, hi₀w⟩ := Nat.find_spec hex
    exact ⟨⟨Nat.find hex, Nat.lt_trans hi₀M (Nat.lt_succ_self M)⟩,
      partSepFml_mem_of hL' w.2 (fun _ ↦ hi₀w)
        fun j hj hm ↦ Nat.find_min hex hj ⟨lt_trans hj hi₀M, by simpa using hm⟩⟩
  · exact ⟨⟨M, Nat.lt_succ_self M⟩, partSepFml_mem_of hL' w.2 (fun h ↦ (lt_irrefl M h).elim)
      fun j hj hm ↦ hex ⟨j.1, hj, by simpa using hm⟩⟩

/-- No tabularity formula `tabFormula k` holds on the countably infinite universal frame. -/
theorem tabFormula_not_mem_univInfLogic (k : ℕ) :
    tabFormula k ∉ frameLogic (fun _ _ : ℕ ↦ True) := by
  intro hmem; rw [mem_frameLogic_iff, frameValid_iff] at hmem
  let V : ℕ → Set ℕ := fun p ↦ {p}
  have h0 := hmem V 0; rw [tabFormula_def, satisfies_neg, satisfies_conjList] at h0
  apply h0; intro γ hγ; rcases List.mem_map.mp hγ with ⟨i, _, rfl⟩
  have huniq : Satisfies (fun _ _ : ℕ ↦ True) V i (uniqueAt k i) :=
    (satisfies_uniqueAt_iff _ _ _ _ _).mpr fun _ _ ↦ ⟨fun h ↦ h.symm, fun h hV ↦ h hV.symm⟩
  have hstep : ∀ d : ℕ, Satisfies (fun _ _ : ℕ ↦ True) V 0 (iterStepDia (d + 1) (uniqueAt k i)) :=
    fun d ↦ by induction d with
      | zero => rw [iterStepDia_succ, iterStepDia_zero, satisfies_stepDia]
                exact Or.inr (Or.inl ⟨i, trivial, huniq⟩)
      | succ _ ih => rw [iterStepDia_succ, satisfies_stepDia]; exact Or.inl ih
  exact hstep k

/-- The countably infinite universal tense frame logic is not tabular. -/
theorem not_isTabular_univInfLogic : ¬ IsTabular (frameLogic (fun _ _ : ℕ ↦ True)) := fun h ↦ by
  obtain ⟨k, hk⟩ := (isTabular_iff_exists_tabFormula_mem
    (isNormal_frameLogic _) (isConsistent_frameLogic _)).mp h
  exact tabFormula_not_mem_univInfLogic k hk

/-- **Non-vacuity witness**: the logic of the countably infinite universal frame is pretabular. -/
theorem isPretabular_univInfLogic : IsPretabular (frameLogic (fun _ _ : ℕ ↦ True)) := by
  classical
  refine (tense_isPretabular_iff_fin_ax (isNormal_frameLogic _)
    (isConsistent_frameLogic _)).mpr ⟨not_isTabular_univInfLogic, fun φ hφ hcons ↦ ?_⟩
  let L' := closure (insert φ (frameLogic (fun _ _ : ℕ ↦ True)))
  have hL'norm : IsNormal L' := isNormal_closure _
  have hUsub : frameLogic (fun _ _ : ℕ ↦ True) ⊆ L' :=
    (Set.subset_insert φ _).trans (subset_closure _)
  have hφL' : φ ∈ L' := subset_closure (insert φ _) (Set.mem_insert φ _)
  obtain ⟨M, V_fin, x₀, hnot_sat⟩ := exists_fin_univRel_not_frameValid hφ
  have hno_inj : ∀ w₀ : {w : Set (TenseFormula ℕ) // MaxConsistent L' w},
      ¬ ∃ f : Fin (M + 1) → ConnComp L' w₀, Function.Injective f := by
    rintro w₀ ⟨f, hfinj⟩
    have hsep : ∀ i j : Fin (M + 1),
        ∃ δ : TenseFormula ℕ, δ ∈ (f i).1.1 ∧ (i ≠ j → δ ∉ (f j).1.1) := fun i j ↦ by
      by_cases hij : i = j
      · exact ⟨top, top_mem_of_maxConsistent hL'norm (f i).1.2, fun hne ↦ (hne hij).elim⟩
      · obtain ⟨δ, hdi, hdj⟩ :=
          maxConsistent_sep_pair hL'norm fun heq ↦ hij (hfinj (Subtype.ext heq))
        exact ⟨δ, hdi, fun _ ↦ hdj⟩
    choose δ hdi hdj using hsep
    let pt : Fin (M + 1) → TenseFormula ℕ := fun i ↦ conjList ((List.finRange (M + 1)).map (δ i))
    have hpt_self : ∀ i, pt i ∈ (f i).1.1 := fun i ↦ (f i).1.2.conjList_mem_iff hL'norm _ |>.mpr
      fun γ hγ ↦ by rcases List.mem_map.mp hγ with ⟨j, _, rfl⟩; exact hdi i j
    have hpt_ne : ∀ {i j}, i ≠ j → pt i ∉ (f j).1.1 := fun {i j} hij hmem ↦ by
      rw [(f j).1.2.conjList_mem_iff hL'norm] at hmem
      exact hdj i j hij (hmem _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))
    let huniq := exists_unique_partSepFml hL'norm M pt
    let g : ConnComp L' w₀ → Fin (M + 1) := fun v ↦ Classical.choose (huniq v.1).exists
    have hg_mem : ∀ v, partSepFml M pt (g v) ∈ v.1.1 :=
      fun v ↦ Classical.choose_spec (huniq v.1).exists
    have hg_surj : Function.Surjective g := fun i ↦ ⟨f i, (huniq (f i).1).unique (hg_mem (f i))
      (partSepFml_mem_of hL'norm (f i).1.2 (fun _ ↦ hpt_self i) fun _ hj ↦ hpt_ne hj.ne)⟩
    let σ : ℕ → TenseFormula ℕ := fun p ↦ disjList
      (((List.finRange (M + 1)).filter fun i ↦ decide (i ∈ V_fin p)).map (partSepFml M pt))
    have hVeq : (fun p ↦ {v : ConnComp L' w₀ | Satisfies (connRel L' w₀)
        (fun q ↦ {z : ConnComp L' w₀ | .var q ∈ z.1.1}) v (σ p)}) = fun p ↦ g ⁻¹' V_fin p := by
      funext p; ext v
      simp only [Set.mem_ofPred_eq, satisfies_connRel_iff hL'norm w₀ v (σ p), Set.mem_preimage, σ,
        v.1.2.disjList_mem_iff hL'norm, List.mem_map, List.mem_filter, List.mem_finRange,
        true_and, decide_eq_true_eq]
      exact ⟨by rintro ⟨_, ⟨i, hi, rfl⟩, hmem⟩; exact (huniq v.1).unique hmem (hg_mem v) ▸ hi,
        fun hgv ↦ ⟨_, ⟨g v, hgv, rfl⟩, hg_mem v⟩⟩
    have hrel_true : connRel L' w₀ = fun _ _ ↦ True := funext fun _ ↦ funext fun _ ↦
      propext ⟨fun _ ↦ trivial, fun _ ↦ connRel_eq_true_of_univInfLogic_subset hL'norm hUsub ..⟩
    obtain ⟨v₀, hv₀⟩ := hg_surj x₀
    have hsat_v : Satisfies (connRel L' w₀)
        (fun p ↦ {v : ConnComp L' w₀ | .var p ∈ v.1.1}) v₀ (φ.subst σ) :=
      (satisfies_connRel_iff hL'norm w₀ v₀ (φ.subst σ)).mpr
        (v₀.1.2.subset_of_isNormal hL'norm
          (((isNormal_iff L').mp hL'norm).2.2.2.2.2.2.2.2 φ σ hφL'))
    rw [satisfies_subst, hVeq, hrel_true, satisfies_univRel_surj g hg_surj V_fin φ v₀,
      hv₀] at hsat_v
    exact hnot_sat hsat_v
  have htabM : tabFormula M ∈ L' := by
    by_contra hnot
    obtain ⟨w₀, hSw₀, hw₀⟩ := lindenbaum hL'norm (lConsistent_singleton_neg_tense hL'norm hnot)
    have hno := hno_inj ⟨w₀, hw₀⟩
    have _ : Finite (ConnComp L' ⟨w₀, hw₀⟩) := not_infinite_iff_finite.mp fun _ ↦ hno
      ⟨fun i ↦ (Infinite.natEmbedding _) i.1,
        fun _ _ hij ↦ Fin.ext ((Infinite.natEmbedding _).injective hij)⟩
    let _ := Fintype.ofFinite (ConnComp L' ⟨w₀, hw₀⟩)
    have hcard : Nat.card (ConnComp L' ⟨w₀, hw₀⟩) ≤ M + 1 := by
      rw [Nat.card_eq_fintype_card]; by_contra hgt
      exact hno ⟨fun i ↦ (Fintype.equivFin _).symm (Fin.castLE (by omega) i),
        fun _ _ hij ↦ Fin.ext (by
          simpa using congrArg Fin.val ((Fintype.equivFin _).symm.injective hij))⟩
    have hsat := (frameValid_iff _ _).mp
      ((mem_frameLogic_iff _ _).mp (tabFormula_mem_frameLogic (connRel L' ⟨w₀, hw₀⟩) hcard))
      (fun p ↦ {x : ConnComp L' ⟨w₀, hw₀⟩ | .var p ∈ x.1.1}) ⟨⟨w₀, hw₀⟩, .refl⟩
    rw [satisfies_connRel_iff hL'norm ⟨w₀, hw₀⟩ ⟨⟨w₀, hw₀⟩, .refl⟩ (tabFormula M)] at hsat
    exact (hw₀.neg_mem_iff hL'norm (tabFormula M)).mp (hSw₀ rfl) hsat
  exact isTabular_of_tabFormula_mem hL'norm hcons htabM

/-- Non-vacuity check: `tensePTAB ktLogic` is nonempty. -/
theorem tensePTAB_ktLogic_nonempty : (tensePTAB ktLogic).Nonempty :=
  ⟨frameLogic (fun _ _ : ℕ ↦ True),
    ktLogic_subset_of_isNormal (isNormal_frameLogic _), isPretabular_univInfLogic⟩

/-- Non-vacuity check: the minimal tense logic `ktLogic` is not pretabular. -/
theorem ktLogic_not_isPretabular : ¬ IsPretabular ktLogic := fun hpret ↦ by
  have hne : ktLogic ≠ frameLogic (fun _ _ : ℕ ↦ True) := fun heq ↦ by
    have hT : ((TenseFormula.var 0).box0.imp (TenseFormula.var 0)) ∈ ktLogic := heq ▸
      (mem_frameLogic_iff _ _).mpr ((frameValid_iff _ _).mpr fun _ _ ↦ by
        simp only [satisfies_imp, satisfies_box0, satisfies_var]; exact fun h ↦ h _ trivial)
    have hval := (frameValid_iff _ _).mp
      ((mem_frameLogic_iff _ _).mp (ktLogic_subset_of_isNormal isNormal_frameLogic_irreflOne hT))
      (fun _ ↦ ∅) ()
    simp only [satisfies_imp, satisfies_box0, satisfies_var, irreflOneFrame_def] at hval
    exact hval (fun _ h ↦ h.elim)
  exact not_isTabular_univInfLogic
    (((isPretabular_iff _).mp hpret).2.2.2 _ (isNormal_frameLogic _)
      (ssubset_iff_subset_ne.mpr ⟨ktLogic_subset_of_isNormal (isNormal_frameLogic _), hne⟩)
      (isConsistent_frameLogic _))

/-- Sharpness check: the tabular logic `frameLogic reflOneFrame` has no pretabular extensions. -/
theorem tensePTAB_reflOneFrame_eq_empty : tensePTAB (frameLogic reflOneFrame) = ∅ := by
  ext L'; simp only [mem_tensePTAB_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hsub hpret; obtain ⟨h1, h2, hnt, _⟩ := (isPretabular_iff _).mp hpret
  exact hnt (isTabular_of_tabFormula_mem h1 h2 (hsub tabFormula_zero_mem_frameLogic_reflOne))

end PretabularCharacterization

/-! ### Effective Gödel coding, `codedNExtTense`, and coded Hilbert proof predicate -/

section TenseCodingAndProofs

private lemma lt_pair_of_pos {a b : ℕ} (ha : 0 < a) : b < Nat.pair a b := by
  rw [Nat.pair]; split_ifs <;> nlinarith

private lemma unpair_r_lt {c : ℕ} (h : 0 < c.unpair.1) : c.unpair.2 < c :=
  (lt_pair_of_pos h).trans_eq (Nat.pair_unpair c)

private lemma unpair_rl_lt {c : ℕ} (h : 0 < c.unpair.1) : c.unpair.2.unpair.1 < c :=
  lt_of_le_of_lt (Nat.unpair_left_le _) (unpair_r_lt h)

private lemma unpair_rr_lt {c : ℕ} (h : 0 < c.unpair.1) : c.unpair.2.unpair.2 < c :=
  lt_of_le_of_lt (Nat.unpair_right_le _) (unpair_r_lt h)

/-- Decoding a natural number `e` to a list of natural numbers via `Encodable (List ℕ)`. -/
def tenseDecodeNatList (e : ℕ) : List ℕ := (Encodable.decode (α := List ℕ) e).getD []

/-- Definitional unfolding of `tenseDecodeNatList`. -/
lemma tenseDecodeNatList_def (e : ℕ) :
    tenseDecodeNatList e = (Encodable.decode (α := List ℕ) e).getD [] := by
  rw [tenseDecodeNatList]

/-- Round-trip property for `tenseDecodeNatList` on encoded lists. -/
@[simp, grind =]
lemma tenseDecodeNatList_encode (l : List ℕ) :
    tenseDecodeNatList (Encodable.encode l) = l := by simp [tenseDecodeNatList_def]

private lemma primrec_tenseDecodeNatList : Primrec tenseDecodeNatList :=
  Primrec.option_getD.comp (Primrec.decode (α := List ℕ)) (Primrec.const [])

/-- Boolean check whether `c : ℕ` is a valid Gödel code of a `TenseFormula ℕ`. -/
def validTenseCode (c : ℕ) : Bool := (TenseFormula.decode c).isSome

/-- Definitional unfolding of `validTenseCode`. -/
lemma validTenseCode_def (c : ℕ) :
    validTenseCode c = (TenseFormula.decode c).isSome := by rw [validTenseCode]

/-- `validTenseCode c = true` iff `c` lies in the range of `TenseFormula.encode`. -/
@[simp, grind =]
theorem validTenseCode_eq_true_iff (c : ℕ) :
    validTenseCode c = true ↔ ∃ φ : TenseFormula ℕ, TenseFormula.encode φ = c := by
  rw [validTenseCode_def, Option.isSome_iff_exists]
  exact ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ, TenseFormula.encode_of_decode_eq_some hφ⟩,
    fun ⟨φ, hφ⟩ ↦ ⟨φ, hφ ▸ TenseFormula.decode_encode φ⟩⟩

/-- `validTenseCode` is primitive recursive. -/
theorem primrec_validTenseCode : Primrec validTenseCode :=
  (Primrec.not.comp (Primrec.beq.comp (Primrec.nat_iff.mpr
    (Primcodable.prim (α := TenseFormula ℕ))) (Primrec.const 0))).of_eq fun n ↦ by
    change (!Encodable.encode (TenseFormula.decode n) == 0) = validTenseCode n
    cases h : TenseFormula.decode n <;> simp [validTenseCode_def, Encodable.encode, h]

/-- Coded uniform substitution on Gödel codes of `TenseFormula ℕ`. -/
def substTenseCode (σEnc c : ℕ) : ℕ :=
  Nat.lt_wfRel.wf.fix (fun c rec ↦
    if c.unpair.1 = 0 then (tenseDecodeNatList σEnc).getD c.unpair.2 (Nat.pair 0 c.unpair.2)
    else if c.unpair.1 = 1 then if c.unpair.2 = 0 then Nat.pair 1 0 else 0
    else if h2 : c.unpair.1 = 2 then
      Nat.pair 2 (Nat.pair (rec c.unpair.2.unpair.1 (unpair_rl_lt (h2 ▸ Nat.two_pos)))
        (rec c.unpair.2.unpair.2 (unpair_rr_lt (h2 ▸ Nat.two_pos))))
    else if h3 : c.unpair.1 = 3 then
      Nat.pair 3 (Nat.pair (rec c.unpair.2.unpair.1 (unpair_rl_lt (h3 ▸ Nat.succ_pos 2)))
        (rec c.unpair.2.unpair.2 (unpair_rr_lt (h3 ▸ Nat.succ_pos 2))))
    else if h4 : c.unpair.1 = 4 then
      Nat.pair 4 (rec c.unpair.2 (unpair_r_lt (h4 ▸ Nat.succ_pos 3)))
    else if h5 : c.unpair.1 = 5 then
      Nat.pair 5 (rec c.unpair.2 (unpair_r_lt (h5 ▸ Nat.succ_pos 4)))
    else 0) c

private lemma substTenseCode_eq (σEnc c : ℕ) :
    substTenseCode σEnc c =
      (if c.unpair.1 = 0 then (tenseDecodeNatList σEnc).getD c.unpair.2 (Nat.pair 0 c.unpair.2)
      else if c.unpair.1 = 1 then if c.unpair.2 = 0 then Nat.pair 1 0 else 0
      else if c.unpair.1 = 2 then
        Nat.pair 2 (Nat.pair (substTenseCode σEnc c.unpair.2.unpair.1)
          (substTenseCode σEnc c.unpair.2.unpair.2))
      else if c.unpair.1 = 3 then
        Nat.pair 3 (Nat.pair (substTenseCode σEnc c.unpair.2.unpair.1)
          (substTenseCode σEnc c.unpair.2.unpair.2))
      else if c.unpair.1 = 4 then Nat.pair 4 (substTenseCode σEnc c.unpair.2)
      else if c.unpair.1 = 5 then Nat.pair 5 (substTenseCode σEnc c.unpair.2) else 0) := by
  conv_lhs => rw [substTenseCode, WellFounded.fix_eq]
  by_cases h0 : c.unpair.1 = 0; · simp [h0]
  by_cases h1 : c.unpair.1 = 1; · simp [h1]
  simp only [h0, h1, ↓reduceIte]
  by_cases h2 : c.unpair.1 = 2; · simp only [h2, ↓reduceDIte, ↓reduceIte]; rfl
  by_cases h3 : c.unpair.1 = 3; · simp only [h3, ↓reduceDIte, ↓reduceIte]; rfl
  by_cases h4 : c.unpair.1 = 4; · simp only [h4, ↓reduceDIte, ↓reduceIte]; rfl
  by_cases h5 : c.unpair.1 = 5; · simp only [h5, ↓reduceDIte, ↓reduceIte]; rfl
  · simp only [h2, h3, h4, h5, ↓reduceDIte, ↓reduceIte]

/-- `substTenseCode` is binary primitive recursive. -/
theorem primrec₂_substTenseCode : Primrec₂ substTenseCode := by
  let g : ℕ → List ℕ → Option ℕ := fun σEnc l ↦
    let c := l.length; let tag := c.unpair.1; let arg := c.unpair.2
    some (if tag = 0 then (tenseDecodeNatList σEnc).getD arg (Nat.pair 0 arg)
      else if tag = 1 then if arg = 0 then Nat.pair 1 0 else 0
      else if tag = 2 then Nat.pair 2 (Nat.pair (l.getD arg.unpair.1 0) (l.getD arg.unpair.2 0))
      else if tag = 3 then Nat.pair 3 (Nat.pair (l.getD arg.unpair.1 0) (l.getD arg.unpair.2 0))
      else if tag = 4 then Nat.pair 4 (l.getD arg 0)
      else if tag = 5 then Nat.pair 5 (l.getD arg 0) else 0)
  have hg : Primrec₂ g := by
    have hc : Primrec fun p : ℕ × List ℕ ↦ p.2.length := Primrec.list_length.comp Primrec.snd
    have htag := Primrec.fst.comp (Primrec.unpair.comp hc)
    have harg := Primrec.snd.comp (Primrec.unpair.comp hc)
    have hpair12 := Primrec₂.natPair.comp
      ((Primrec.list_getD 0).comp Primrec.snd (Primrec.fst.comp (Primrec.unpair.comp harg)))
      ((Primrec.list_getD 0).comp Primrec.snd (Primrec.snd.comp (Primrec.unpair.comp harg)))
    have hl := (Primrec.list_getD 0).comp Primrec.snd harg
    exact Primrec.option_some.comp <| Primrec.ite (Primrec.eq.comp htag (Primrec.const 0))
      (Primrec.option_getD.comp (Primrec.list_getElem?.comp
        (primrec_tenseDecodeNatList.comp Primrec.fst) harg)
        (Primrec₂.natPair.comp (Primrec.const 0) harg)) <|
      Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) (Primrec.ite
        (Primrec.eq.comp harg (Primrec.const 0))
        (Primrec.const (Nat.pair 1 0)) (Primrec.const 0)) <|
      Primrec.ite (Primrec.eq.comp htag (Primrec.const 2))
        (Primrec₂.natPair.comp (Primrec.const 2) hpair12) <|
      Primrec.ite (Primrec.eq.comp htag (Primrec.const 3))
        (Primrec₂.natPair.comp (Primrec.const 3) hpair12) <|
      Primrec.ite (Primrec.eq.comp htag (Primrec.const 4))
        (Primrec₂.natPair.comp (Primrec.const 4) hl) <|
      Primrec.ite (Primrec.eq.comp htag (Primrec.const 5))
        (Primrec₂.natPair.comp (Primrec.const 5) hl) (Primrec.const 0)
  refine Primrec.nat_strong_rec substTenseCode hg fun σEnc c ↦ ?_
  dsimp only [g]; congr 1; rw [substTenseCode_eq]; simp only [List.length_map, List.length_range]
  split_ifs with h0 h1 h1z h2 h3 h4 h5 <;> try rfl
  all_goals solve
    | simp [List.getD, unpair_rl_lt (c := c) (by omega), unpair_rr_lt (c := c) (by omega)]
    | simp [List.getD, unpair_r_lt (c := c) (by omega)]

/-- Predicate checking that every entry in `tenseDecodeNatList σEnc` is a valid formula code. -/
def ValidTenseSubstEnc (σEnc : ℕ) : Prop :=
  ∀ j < (tenseDecodeNatList σEnc).length,
    validTenseCode ((tenseDecodeNatList σEnc).getD j 0) = true

/-- Definitional unfolding of `ValidTenseSubstEnc`. -/
lemma validTenseSubstEnc_def (σEnc : ℕ) : ValidTenseSubstEnc σEnc =
    (∀ j < (tenseDecodeNatList σEnc).length,
      validTenseCode ((tenseDecodeNatList σEnc).getD j 0) = true) := by
  rw [ValidTenseSubstEnc]

/-- Characterization of `ValidTenseSubstEnc`. -/
@[simp, grind =]
lemma validTenseSubstEnc_iff (σEnc : ℕ) : ValidTenseSubstEnc σEnc ↔
    ∀ j < (tenseDecodeNatList σEnc).length,
      validTenseCode ((tenseDecodeNatList σEnc).getD j 0) = true := Iff.rfl

/-- `ValidTenseSubstEnc` is primitive recursive. -/
theorem primrecPred_validTenseSubstEnc : PrimrecPred ValidTenseSubstEnc :=
  PrimrecRel.forall_lt_bound (Primrec.list_length.comp primrec_tenseDecodeNatList)
    (Primrec.eq.comp (primrec_validTenseCode.comp
      ((Primrec.list_getD 0).comp (primrec_tenseDecodeNatList.comp Primrec.fst) Primrec.snd))
      (Primrec.const true))

private lemma pair2_lt {a b c d : ℕ} (ha : 0 < a) (h : Nat.pair a (Nat.pair c d) < b) :
    c < b ∧ d < b :=
  ⟨lt_trans (lt_of_le_of_lt (Nat.left_le_pair _ _) (lt_pair_of_pos ha)) h,
   lt_trans (lt_of_le_of_lt (Nat.right_le_pair _ _) (lt_pair_of_pos ha)) h⟩

/-- On codes of formulas bounded by `B`, `substTenseCode σEnc` agrees with `TenseFormula.subst σ`
whenever `σEnc` agrees with `σ` on variables below `B`. -/
theorem substTenseCode_eq_encode_of_agree {σEnc : ℕ} {σ : ℕ → TenseFormula ℕ} :
    ∀ {φ : TenseFormula ℕ} {B : ℕ}, TenseFormula.encode φ < B →
      (∀ p < B, (tenseDecodeNatList σEnc).getD p (Nat.pair 0 p) = TenseFormula.encode (σ p)) →
      substTenseCode σEnc (TenseFormula.encode φ) = TenseFormula.encode (φ.subst σ)
  | .var p, _, hlt, hagree => by
    rw [encode_var] at hlt; rw [substTenseCode_eq]
    simp only [encode_var, Nat.unpair_pair, ↓reduceIte, subst_var]
    exact hagree p (lt_of_le_of_lt (Nat.right_le_pair 0 p) hlt)
  | .bot, _, _, _ => by rw [substTenseCode_eq, encode_bot]; simp
  | .and φ ψ, _, hlt, hagree => by
    rw [encode_and] at hlt; obtain ⟨h1, h2⟩ := pair2_lt (by omega) hlt; rw [substTenseCode_eq]
    simp only [encode_and, Nat.unpair_pair, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff,
      subst_and, substTenseCode_eq_encode_of_agree h1 hagree,
      substTenseCode_eq_encode_of_agree h2 hagree]
  | .imp φ ψ, _, hlt, hagree => by
    rw [encode_imp] at hlt; obtain ⟨h1, h2⟩ := pair2_lt (by omega) hlt; rw [substTenseCode_eq]
    simp only [encode_imp, Nat.unpair_pair, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff,
      subst_imp, substTenseCode_eq_encode_of_agree h1 hagree,
      substTenseCode_eq_encode_of_agree h2 hagree]
  | .box0 φ, _, hlt, hagree => by
    rw [encode_box0] at hlt; rw [substTenseCode_eq]; simp [encode_box0,
      substTenseCode_eq_encode_of_agree (lt_trans (lt_pair_of_pos (by omega)) hlt) hagree]
  | .box1 φ, _, hlt, hagree => by
    rw [encode_box1] at hlt; rw [substTenseCode_eq]; simp [encode_box1,
      substTenseCode_eq_encode_of_agree (lt_trans (lt_pair_of_pos (by omega)) hlt) hagree]

private lemma exists_tenseSubst_of_validTenseSubstEnc {σEnc : ℕ} (hσ : ValidTenseSubstEnc σEnc) :
    ∃ σ : ℕ → TenseFormula ℕ, ∀ φ : TenseFormula ℕ,
      substTenseCode σEnc (TenseFormula.encode φ) = TenseFormula.encode (φ.subst σ) := by
  classical
  let l := tenseDecodeNatList σEnc
  let σ : ℕ → TenseFormula ℕ := fun p ↦
    if hp : p < l.length then ((validTenseCode_eq_true_iff _).mp (hσ p hp)).choose else .var p
  refine ⟨σ, fun φ ↦ substTenseCode_eq_encode_of_agree (Nat.lt_succ_self _) fun p _ ↦ ?_⟩
  by_cases hp : p < l.length
  · simpa [σ, l, hp, List.getD, List.getElem?_eq_getElem hp] using
      ((validTenseCode_eq_true_iff _).mp (hσ p hp)).choose_spec.symm
  · simp [σ, hp, List.getD, l]

private lemma exists_validTenseSubstEnc_of_tenseSubst (σ : ℕ → TenseFormula ℕ)
    (φ : TenseFormula ℕ) :
    ∃ σEnc : ℕ, ValidTenseSubstEnc σEnc ∧
      substTenseCode σEnc (TenseFormula.encode φ) = TenseFormula.encode (φ.subst σ) := by
  let l : List ℕ :=
    (List.range (TenseFormula.encode φ + 1)).map fun p ↦ TenseFormula.encode (σ p)
  refine ⟨Encodable.encode l, fun j hj ↦ ?_,
    substTenseCode_eq_encode_of_agree (Nat.lt_succ_self _)
      fun p hp ↦ by rw [tenseDecodeNatList_encode]; simp [l, List.getD, hp]⟩
  rw [tenseDecodeNatList_encode] at hj ⊢; simp only [l, List.length_map, List.length_range] at hj
  exact (validTenseCode_eq_true_iff _).mpr ⟨σ j, by simp [l, List.getD, hj]⟩

/-- Cantor-space coding of a set `L : Set (TenseFormula ℕ)` via `TenseFormula.encode`. -/
noncomputable def encodeTenseLogic (L : Set (TenseFormula ℕ)) : ℕ → Bool :=
  realOfSet (TenseFormula.encode '' L)

/-- Definitional unfolding of `encodeTenseLogic`. -/
lemma encodeTenseLogic_def (L : Set (TenseFormula ℕ)) :
    encodeTenseLogic L = realOfSet (TenseFormula.encode '' L) := by rw [encodeTenseLogic]

/-- `encodeTenseLogic L c = true` iff `c` is the Gödel code of some formula in `L`. -/
lemma encodeTenseLogic_apply_eq_true (L : Set (TenseFormula ℕ)) (c : ℕ) :
    encodeTenseLogic L c = true ↔ ∃ φ ∈ L, TenseFormula.encode φ = c := by
  simp [encodeTenseLogic]

/-- `encodeTenseLogic L` evaluates to `true` at `TenseFormula.encode φ` iff `φ ∈ L`. -/
@[simp, grind =]
lemma encodeTenseLogic_encode (L : Set (TenseFormula ℕ)) (φ : TenseFormula ℕ) :
    encodeTenseLogic L (TenseFormula.encode φ) = true ↔ φ ∈ L := by
  simp [encodeTenseLogic, TenseFormula.encode_injective.eq_iff]

/-- `encodeTenseLogic` is injective on `Set (TenseFormula ℕ)`. -/
theorem encodeTenseLogic_injective : Function.Injective encodeTenseLogic := fun L₁ L₂ h ↦
  TenseFormula.encode_injective.image_injective
    (by simpa [encodeTenseLogic] using congrArg realSet h)

/-- Cantor-space coded lattice of normal tense extensions of `L`. -/
noncomputable def codedNExtTense (L : Set (TenseFormula ℕ)) : Set (ℕ → Bool) :=
  encodeTenseLogic '' {L' | IsNormal L' ∧ L ⊆ L'}

/-- Definitional unfolding of `codedNExtTense`. -/
lemma codedNExtTense_def (L : Set (TenseFormula ℕ)) :
    codedNExtTense L = encodeTenseLogic '' {L' | IsNormal L' ∧ L ⊆ L'} := by rw [codedNExtTense]

/-- The eleven fixed Hilbert axioms of minimal tense logic `Kt`. -/
def fixedTenseAxioms : List (TenseFormula ℕ) :=
  [axiomK, axiomS, axiomDNE, axiomEFQ, axiomAnd1, axiomAnd2, axiomAnd3,
   axiomK0, axiomK1, axiomT0, axiomT1]

/-- Definitional unfolding of `fixedTenseAxioms`. -/
lemma fixedTenseAxioms_def : fixedTenseAxioms =
    [axiomK, axiomS, axiomDNE, axiomEFQ, axiomAnd1, axiomAnd2, axiomAnd3,
     axiomK0, axiomK1, axiomT0, axiomT1] := by rw [fixedTenseAxioms]

private theorem mem_codedNExtTense_iff (L : Set (TenseFormula ℕ)) (x : ℕ → Bool) :
    x ∈ codedNExtTense L ↔
      (∀ k : ℕ, x k = true → validTenseCode k = true) ∧
      (∀ a ∈ fixedTenseAxioms, x (TenseFormula.encode a) = true) ∧
      (∀ p : ℕ, x (Nat.pair 3 p) = true → x p.unpair.1 = true → x p.unpair.2 = true) ∧
      (∀ i : ℕ, x i = true → x (Nat.pair 4 i) = true) ∧
      (∀ i : ℕ, x i = true → x (Nat.pair 5 i) = true) ∧
      (∀ p : ℕ, x p.unpair.1 = true → ValidTenseSubstEnc p.unpair.2 →
        x (substTenseCode p.unpair.2 p.unpair.1) = true) ∧
      (∀ k : ℕ, encodeTenseLogic L k = true → x k = true) := by
  constructor
  · rintro ⟨L', ⟨hnorm, hsub⟩, rfl⟩
    obtain ⟨hK, hS, hDNE, hEFQ, hA1, hA2, hA3, hK0, hK1, hT0, hT1, hmp, hn0, hn1, hsubst⟩ :=
      (isNormal_iff_hilbert L').mp hnorm
    refine ⟨fun k hk ↦ ?_, fun a ha ↦ ?_, fun p h3 h1 ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_,
      fun p hp1 hv ↦ ?_, fun k hk ↦ ?_⟩
    · obtain ⟨φ, _, rfl⟩ := (encodeTenseLogic_apply_eq_true L' k).mp hk
      exact (validTenseCode_eq_true_iff _).mpr ⟨φ, rfl⟩
    · simp only [fixedTenseAxioms, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals exact (encodeTenseLogic_encode L' _).mpr (by assumption)
    · obtain ⟨χ, hχL', hχeq⟩ := (encodeTenseLogic_apply_eq_true L' (Nat.pair 3 p)).mp h3
      cases χ with
      | imp φ ψ =>
        simp only [encode_imp, Nat.pair_eq_pair, true_and] at hχeq; subst hχeq
        simp only [Nat.unpair_pair, encodeTenseLogic_encode] at h1 ⊢; exact hmp φ ψ hχL' h1
      | var _ | bot | and _ _ | box0 _ | box1 _ =>
        simp only [encode_var, encode_bot, encode_and, encode_box0, encode_box1,
          Nat.pair_eq_pair] at hχeq; omega
    · obtain ⟨φ, hφL', rfl⟩ := (encodeTenseLogic_apply_eq_true L' i).mp hi
      rw [← encode_box0]; exact (encodeTenseLogic_encode L' φ.box0).mpr (hn0 φ hφL')
    · obtain ⟨φ, hφL', rfl⟩ := (encodeTenseLogic_apply_eq_true L' i).mp hi
      rw [← encode_box1]; exact (encodeTenseLogic_encode L' φ.box1).mpr (hn1 φ hφL')
    · obtain ⟨φ, hφL', hφeq⟩ := (encodeTenseLogic_apply_eq_true L' p.unpair.1).mp hp1
      obtain ⟨σ, hσ⟩ := exists_tenseSubst_of_validTenseSubstEnc hv
      rw [← hφeq, hσ φ, encodeTenseLogic_encode]; exact hsubst φ σ hφL'
    · obtain ⟨φ, hφ, rfl⟩ := (encodeTenseLogic_apply_eq_true L k).mp hk
      exact (encodeTenseLogic_encode L' φ).mpr (hsub hφ)
  · rintro ⟨hval, hAx, hmp, hn0, hn1, hsubst, hext⟩
    let L' : Set (TenseFormula ℕ) := {φ | x (TenseFormula.encode φ) = true}
    have hAx' (a : TenseFormula ℕ) (ha : a ∈ fixedTenseAxioms := by simp [fixedTenseAxioms]) :
        a ∈ L' := hAx a ha
    refine ⟨L', ⟨(isNormal_iff_hilbert L').mpr ⟨hAx' _, hAx' _, hAx' _, hAx' _, hAx' _, hAx' _,
        hAx' _, hAx' _, hAx' _, hAx' _, hAx' _, fun φ ψ h1 h2 ↦ ?_,
        fun φ hφ ↦ ?_, fun φ hφ ↦ ?_, fun φ σ hφ ↦ ?_⟩,
      fun φ hφ ↦ hext (TenseFormula.encode φ) ((encodeTenseLogic_encode L φ).mpr hφ)⟩, ?_⟩
    · simpa [L'] using hmp (Nat.pair φ.encode ψ.encode)
        (by simpa [L', encode_imp] using h1) (by simpa [L'] using h2)
    · simpa [L', encode_box0] using hn0 _ hφ
    · simpa [L', encode_box1] using hn1 _ hφ
    · obtain ⟨σEnc, hσval, hσeq⟩ := exists_validTenseSubstEnc_of_tenseSubst σ φ
      have h := hsubst (Nat.pair φ.encode σEnc); simp only [Nat.unpair_pair] at h
      change x (φ.subst σ).encode = true; rw [← hσeq]; exact h hφ hσval
    · funext k; apply Bool.eq_iff_iff.mpr
      simp only [encodeTenseLogic_apply_eq_true, Set.mem_ofPred_eq, L']
      exact ⟨fun ⟨_, hφ, h⟩ ↦ h ▸ hφ,
        fun hxk ↦ let ⟨φ, h⟩ := (validTenseCode_eq_true_iff k).mp (hval k hxk); ⟨φ, h ▸ hxk, h⟩⟩

/-- The coded normal extension lattice `codedNExtTense L` is $\Pi^0_1(L)$. -/
theorem codedNExtTense_isPi0In_one (L : Set (TenseFormula ℕ)) :
    IsPi0In 1 (encodeTenseLogic L) (codedNExtTense L) := by
  let a₀ := encodeTenseLogic L
  let qL {g : ℕ → ℕ} (hg : Primrec g) := isRecFam_query_left a₀ hg
  let pPred {Q : ℕ → Prop} (hQ : PrimrecPred Q) := isRecFam_of_primrecPred a₀ hQ
  have hp1 : Primrec fun p : ℕ ↦ p.unpair.1 := Primrec.fst.comp Primrec.unpair
  have hp2 : Primrec fun p : ℕ ↦ p.unpair.2 := Primrec.snd.comp Primrec.unpair
  have h1 : IsPi0In 1 a₀ {x : ℕ → Bool | ∀ k, x k = true → validTenseCode k = true} :=
    isPi0In_one_iff.mpr ⟨_, (qL Primrec.id).himp
      (pPred (Primrec.eq.comp primrec_validTenseCode (Primrec.const true))),
      by ext x; simp [imp_iff_not_or]⟩
  have hlist : ∀ l : List (TenseFormula ℕ),
      IsPi0In 1 a₀ {x : ℕ → Bool | ∀ a ∈ l, x (TenseFormula.encode a) = true} := by
    intro l
    induction l with
    | nil =>
      exact isPi0In_one_iff.mpr
        ⟨_, pPred (Primrec.eq.comp (Primrec.const 0) (Primrec.const 0)), by ext x; simp⟩
    | cons a _ ih =>
      convert (isPi0In_one_iff.mpr ⟨_, qL (Primrec.const a.encode), by ext x; simp⟩ :
        IsPi0In 1 a₀ {x : ℕ → Bool | x a.encode = true}).inter_one ih using 1; ext x; simp
  have h3 : IsPi0In 1 a₀ {x : ℕ → Bool |
      ∀ p : ℕ, x (Nat.pair 3 p) = true → x p.unpair.1 = true → x p.unpair.2 = true} :=
    isPi0In_one_iff.mpr ⟨_, ((qL (Primrec₂.natPair.comp (Primrec.const 3) Primrec.id)).inter
      (qL hp1)).himp (qL hp2), by ext x; simp [imp_iff_not_or, or_assoc]⟩
  have hBox : ∀ k : ℕ, IsPi0In 1 a₀
      {x : ℕ → Bool | ∀ i : ℕ, x i = true → x (Nat.pair k i) = true} := fun k ↦
    isPi0In_one_iff.mpr ⟨_, (qL Primrec.id).himp
      (qL (Primrec₂.natPair.comp (Primrec.const k) Primrec.id)), by ext x; simp [imp_iff_not_or]⟩
  have h6 : IsPi0In 1 a₀ {x : ℕ → Bool | ∀ p : ℕ, x p.unpair.1 = true →
      ValidTenseSubstEnc p.unpair.2 → x (substTenseCode p.unpair.2 p.unpair.1) = true} :=
    isPi0In_one_iff.mpr ⟨_, ((qL hp1).inter
      (pPred (primrecPred_validTenseSubstEnc.comp hp2))).himp
      (qL (primrec₂_substTenseCode.comp hp2 hp1)), by ext x; simp [imp_iff_not_or, or_assoc]⟩
  have h7 : IsPi0In 1 a₀ {x : ℕ → Bool | ∀ k : ℕ, a₀ k = true → x k = true} :=
    isPi0In_one_iff.mpr ⟨_, (isRecFam_query_right a₀ Primrec.id).himp (qL Primrec.id),
      by ext x; simp [imp_iff_not_or]⟩
  convert h1.inter_one ((hlist fixedTenseAxioms).inter_one (h3.inter_one ((hBox 4).inter_one
    ((hBox 5).inter_one (h6.inter_one h7))))) using 1
  ext x; simpa only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
    using mem_codedNExtTense_iff L x

/-- Boolean decision check whether `c : ℕ` is the Gödel code of one of the 11 fixed Hilbert
axioms of minimal tense logic `Kt`. -/
def isFixedTenseAxiomCode (c : ℕ) : Bool :=
  fixedTenseAxioms.any fun a ↦ c == TenseFormula.encode a

/-- Definitional unfolding of `isFixedTenseAxiomCode`. -/
lemma isFixedTenseAxiomCode_def (c : ℕ) : isFixedTenseAxiomCode c =
    fixedTenseAxioms.any fun a ↦ c == TenseFormula.encode a := by rw [isFixedTenseAxiomCode]

private lemma primrec_isFixedTenseAxiomCode : Primrec isFixedTenseAxiomCode := by
  have aux : ∀ l : List (TenseFormula ℕ),
      Primrec fun c ↦ l.any fun a ↦ c == TenseFormula.encode a := by
    intro l
    induction l with
    | nil => simpa using Primrec.const false
    | cons a _ ih =>
      simpa [List.any_cons] using Primrec.or.comp
        (Primrec.beq.comp Primrec.id (Primrec.const (TenseFormula.encode a))) ih
  exact aux fixedTenseAxioms

/-- Single-step Hilbert proof validity predicate for `tenseProofFam` using relative backward
offsets `d` (`0 < d ∧ d ≤ idx`). -/
def tenseProofStepValid (x : ℕ → Bool) (i : ℕ) (steps : List ℕ) (idx : ℕ) : Prop :=
  let entry := steps.getD idx 0
  let c := entry.unpair.1; let just := entry.unpair.2
  let tag := just.unpair.1; let arg := just.unpair.2
  validTenseCode c = true ∧
  ((tag = 0 ∧ isFixedTenseAxiomCode c = true) ∨ (tag = 1 ∧ c = i) ∨ (tag = 2 ∧ x c = true) ∨
   (tag = 3 ∧ 0 < arg.unpair.1 ∧ arg.unpair.1 ≤ idx ∧ 0 < arg.unpair.2 ∧ arg.unpair.2 ≤ idx ∧
     (steps.getD (idx - arg.unpair.1) 0).unpair.1 =
       Nat.pair 3 (Nat.pair (steps.getD (idx - arg.unpair.2) 0).unpair.1 c)) ∨
   (tag = 4 ∧ 0 < arg ∧ arg ≤ idx ∧ c = Nat.pair 4 (steps.getD (idx - arg) 0).unpair.1) ∨
   (tag = 5 ∧ 0 < arg ∧ arg ≤ idx ∧ c = Nat.pair 5 (steps.getD (idx - arg) 0).unpair.1) ∨
   (tag = 6 ∧ 0 < arg.unpair.1 ∧ arg.unpair.1 ≤ idx ∧ ValidTenseSubstEnc arg.unpair.2 ∧
     c = substTenseCode arg.unpair.2 (steps.getD (idx - arg.unpair.1) 0).unpair.1))

/-- Definitional unfolding of `tenseProofStepValid`. -/
lemma tenseProofStepValid_def (x : ℕ → Bool) (i : ℕ) (steps : List ℕ) (idx : ℕ) :
    tenseProofStepValid x i steps idx =
      (let entry := steps.getD idx 0
       let c := entry.unpair.1; let just := entry.unpair.2
       let tag := just.unpair.1; let arg := just.unpair.2
       validTenseCode c = true ∧
       ((tag = 0 ∧ isFixedTenseAxiomCode c = true) ∨ (tag = 1 ∧ c = i) ∨
        (tag = 2 ∧ x c = true) ∨
        (tag = 3 ∧ 0 < arg.unpair.1 ∧ arg.unpair.1 ≤ idx ∧ 0 < arg.unpair.2 ∧
          arg.unpair.2 ≤ idx ∧ (steps.getD (idx - arg.unpair.1) 0).unpair.1 =
            Nat.pair 3 (Nat.pair (steps.getD (idx - arg.unpair.2) 0).unpair.1 c)) ∨
        (tag = 4 ∧ 0 < arg ∧ arg ≤ idx ∧ c = Nat.pair 4 (steps.getD (idx - arg) 0).unpair.1) ∨
        (tag = 5 ∧ 0 < arg ∧ arg ≤ idx ∧ c = Nat.pair 5 (steps.getD (idx - arg) 0).unpair.1) ∨
        (tag = 6 ∧ 0 < arg.unpair.1 ∧ arg.unpair.1 ≤ idx ∧ ValidTenseSubstEnc arg.unpair.2 ∧
          c = substTenseCode arg.unpair.2 (steps.getD (idx - arg.unpair.1) 0).unpair.1))) := by
  rw [tenseProofStepValid]

/-- Coded Hilbert proof family: for `m = Nat.pair i (Nat.pair p j)`, `tenseProofFam m` is the
set of reals `x : ℕ → Bool` such that `p` codes a valid Hilbert derivation of formula `j` from
`L_x + φ_i`. -/
def tenseProofFam (m : ℕ) : Set (ℕ → Bool) :=
  let i := m.unpair.1; let p := m.unpair.2.unpair.1; let j := m.unpair.2.unpair.2
  let steps := tenseDecodeNatList p
  {x : ℕ → Bool | 0 < steps.length ∧ validTenseCode i = true ∧
    (steps.getD (steps.length - 1) 0).unpair.1 = j ∧
    ∀ idx < steps.length, tenseProofStepValid x i steps idx}

/-- Definitional unfolding of `tenseProofFam`. -/
lemma tenseProofFam_def (m : ℕ) : tenseProofFam m =
    (let i := m.unpair.1; let p := m.unpair.2.unpair.1; let j := m.unpair.2.unpair.2
     let steps := tenseDecodeNatList p
     {x : ℕ → Bool | 0 < steps.length ∧ validTenseCode i = true ∧
       (steps.getD (steps.length - 1) 0).unpair.1 = j ∧
       ∀ idx < steps.length, tenseProofStepValid x i steps idx}) := by rw [tenseProofFam]

/-- Membership characterization of `tenseProofFam`. -/
@[simp, grind =]
lemma mem_tenseProofFam_iff (m : ℕ) (x : ℕ → Bool) : x ∈ tenseProofFam m ↔
    let i := m.unpair.1; let p := m.unpair.2.unpair.1; let j := m.unpair.2.unpair.2
    let steps := tenseDecodeNatList p
    0 < steps.length ∧ validTenseCode i = true ∧
    (steps.getD (steps.length - 1) 0).unpair.1 = j ∧
    ∀ idx < steps.length, tenseProofStepValid x i steps idx := by rw [tenseProofFam_def]; rfl

/-- The coded Hilbert proof family `tenseProofFam` is recursive in any oracle parameter `a`. -/
theorem tenseProofFam_isRecFam (a : ℕ → Bool) : IsRecFam a tenseProofFam := by
  have hP1 : Primrec fun n : ℕ ↦ n.unpair.1 := Primrec.fst.comp Primrec.unpair
  have hP2 : Primrec fun n : ℕ ↦ n.unpair.2 := Primrec.snd.comp Primrec.unpair
  let pPred {Q : ℕ → Prop} (hQ : PrimrecPred Q) := isRecFam_of_primrecPred a hQ
  let getSteps : ℕ → List ℕ := fun q ↦ tenseDecodeNatList q.unpair.1.unpair.2.unpair.1
  let getEntry : ℕ → ℕ := fun q ↦ (getSteps q).getD q.unpair.2 0
  let getC : ℕ → ℕ := fun q ↦ (getEntry q).unpair.1
  let getTag : ℕ → ℕ := fun q ↦ (getEntry q).unpair.2.unpair.1
  let getArg : ℕ → ℕ := fun q ↦ (getEntry q).unpair.2.unpair.2
  let getBack : (ℕ → ℕ) → ℕ → ℕ := fun d q ↦ ((getSteps q).getD (q.unpair.2 - d q) 0).unpair.1
  have hgetSteps : Primrec getSteps := primrec_tenseDecodeNatList.comp (hP1.comp (hP2.comp hP1))
  have hgetEntry : Primrec getEntry := (Primrec.list_getD 0).comp hgetSteps hP2
  have hgetC : Primrec getC := hP1.comp hgetEntry
  have hgetTag : Primrec getTag := hP1.comp (hP2.comp hgetEntry)
  have hgetArg : Primrec getArg := hP2.comp (hP2.comp hgetEntry)
  have hgetArg1 : Primrec (fun q ↦ (getArg q).unpair.1) := hP1.comp hgetArg
  have hgetArg2 : Primrec (fun q ↦ (getArg q).unpair.2) := hP2.comp hgetArg
  have hgetBack : ∀ {d}, Primrec d → Primrec (getBack d) :=
    fun hd ↦ hP1.comp ((Primrec.list_getD 0).comp hgetSteps (Primrec.nat_sub.comp hP2 hd))
  have hBackAnd : ∀ {d : ℕ → ℕ} {P : ℕ → Prop}, Primrec d → PrimrecPred P →
      PrimrecPred fun q : ℕ ↦ 0 < d q ∧ d q ≤ q.unpair.2 ∧ P q := fun hd hP ↦
    (Primrec.nat_lt.comp (Primrec.const 0) hd).and ((Primrec.nat_le.comp hd hP2).and hP)
  let stepCore : ℕ → Prop := fun q ↦
    (getTag q = 0 ∧ isFixedTenseAxiomCode (getC q) = true) ∨
    (getTag q = 1 ∧ getC q = q.unpair.1.unpair.1) ∨
    ((getTag q = 3 ∧ 0 < (getArg q).unpair.1 ∧ (getArg q).unpair.1 ≤ q.unpair.2 ∧
      0 < (getArg q).unpair.2 ∧ (getArg q).unpair.2 ≤ q.unpair.2 ∧
      getBack (fun r ↦ (getArg r).unpair.1) q =
        Nat.pair 3 (Nat.pair (getBack (fun r ↦ (getArg r).unpair.2) q) (getC q))) ∨
     (getTag q = 4 ∧ 0 < getArg q ∧ getArg q ≤ q.unpair.2 ∧
       getC q = Nat.pair 4 (getBack getArg q)) ∨
     (getTag q = 5 ∧ 0 < getArg q ∧ getArg q ≤ q.unpair.2 ∧
       getC q = Nat.pair 5 (getBack getArg q)) ∨
     (getTag q = 6 ∧ 0 < (getArg q).unpair.1 ∧ (getArg q).unpair.1 ≤ q.unpair.2 ∧
       ValidTenseSubstEnc (getArg q).unpair.2 ∧
       getC q = substTenseCode (getArg q).unpair.2 (getBack (fun r ↦ (getArg r).unpair.1) q)))
  have hstepCore : PrimrecPred stepCore := by
    have hBox : ∀ k : ℕ, PrimrecPred fun q ↦ getTag q = k ∧ 0 < getArg q ∧
        getArg q ≤ q.unpair.2 ∧ getC q = Nat.pair k (getBack getArg q) := fun k ↦
      (Primrec.eq.comp hgetTag (Primrec.const k)).and (hBackAnd hgetArg
        (Primrec.eq.comp hgetC (Primrec₂.natPair.comp (Primrec.const k) (hgetBack hgetArg))))
    exact ((Primrec.eq.comp hgetTag (Primrec.const 0)).and
        (Primrec.eq.comp (primrec_isFixedTenseAxiomCode.comp hgetC) (Primrec.const true))).or
      (((Primrec.eq.comp hgetTag (Primrec.const 1)).and (Primrec.eq.comp hgetC (hP1.comp hP1))).or
      (((Primrec.eq.comp hgetTag (Primrec.const 3)).and (hBackAnd hgetArg1 (hBackAnd hgetArg2
        (Primrec.eq.comp (hgetBack hgetArg1) (Primrec₂.natPair.comp (Primrec.const 3)
          (Primrec₂.natPair.comp (hgetBack hgetArg2) hgetC)))))).or
      ((hBox 4).or ((hBox 5).or ((Primrec.eq.comp hgetTag (Primrec.const 6)).and
        (hBackAnd hgetArg1 ((primrecPred_validTenseSubstEnc.comp hgetArg2).and
          (Primrec.eq.comp hgetC (primrec₂_substTenseCode.comp hgetArg2
            (hgetBack hgetArg1))))))))))
  have hstepFam : IsRecFam a fun q ↦ (Set.ofPred fun _ ↦ validTenseCode (getC q) = true) ∩
      ((Set.ofPred fun _ ↦ stepCore q) ∪
        ((Set.ofPred fun _ ↦ getTag q = 2) ∩ {x : ℕ → Bool | x (getC q) = true})) :=
    (pPred (Primrec.eq.comp (primrec_validTenseCode.comp hgetC) (Primrec.const true))).inter
      ((pPred hstepCore).union ((pPred (Primrec.eq.comp hgetTag (Primrec.const 2))).inter
        (isRecFam_query_left a hgetC)))
  let mLen : ℕ → ℕ := fun m ↦ (tenseDecodeNatList m.unpair.2.unpair.1).length
  have hmLen : Primrec mLen :=
    Primrec.list_length.comp (primrec_tenseDecodeNatList.comp (hP1.comp hP2))
  let hdrPred : ℕ → Prop := fun m ↦
    let steps := tenseDecodeNatList m.unpair.2.unpair.1
    0 < steps.length ∧ validTenseCode m.unpair.1 = true ∧
      (steps.getD (steps.length - 1) 0).unpair.1 = m.unpair.2.unpair.2
  have hhdrPred : PrimrecPred hdrPred :=
    (Primrec.nat_lt.comp (Primrec.const 0) hmLen).and ((Primrec.eq.comp
      (primrec_validTenseCode.comp hP1) (Primrec.const true)).and (Primrec.eq.comp (hP1.comp
        ((Primrec.list_getD 0).comp (primrec_tenseDecodeNatList.comp (hP1.comp hP2))
          (Primrec.pred.comp hmLen))) (hP2.comp hP2)))
  convert (pPred hhdrPred).inter (hstepFam.ball_lt hmLen) using 1
  funext m; ext x
  simp only [mem_tenseProofFam_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter,
    Set.mem_union, tenseProofStepValid_def]
  dsimp only [getSteps, getEntry, getC, getTag, getArg, getBack, stepCore, hdrPred, mLen]
  simp only [Nat.unpair_pair]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2, h3⟩, fun idx hi ↦ ⟨(h4 idx hi).1, ?_⟩⟩,
    fun ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, fun idx hi ↦ ⟨(h4 idx hi).1, ?_⟩⟩⟩
  · rcases (h4 idx hi).2 with h | h | ⟨ht, hx⟩ | h
    exacts [Or.inl (Or.inl h), Or.inl (Or.inr (Or.inl h)),
      Or.inr ⟨ht, hx⟩, Or.inl (Or.inr (Or.inr h))]
  · rcases (h4 idx hi).2 with (h | h | h) | ⟨ht, hx⟩
    exacts [Or.inl h, Or.inr (Or.inl h),
      Or.inr (Or.inr (Or.inr h)), Or.inr (Or.inr (Or.inl ⟨ht, hx⟩))]

private lemma list_getD_append_left {α : Type*} (l₁ l₂ : List α) (d : α) {k : ℕ}
    (hk : k < l₁.length) : (l₁ ++ l₂).getD k d = l₁.getD k d := by
  simp [List.getD, List.getElem?_append_left hk]

private lemma list_getD_append_right {α : Type*} (l₁ l₂ : List α) (d : α) {k : ℕ}
    (hk : l₁.length ≤ k) : (l₁ ++ l₂).getD k d = l₂.getD (k - l₁.length) d := by
  simp [List.getD, List.getElem?_append_right hk]

private lemma list_getD_concat_len {α : Type*} (l : List α) (a d : α) :
    (l ++ [a]).getD l.length d = a := by simp [List.getD]

private lemma list_getD_concat_last {α : Type*} (l : List α) (a d : α) :
    (l ++ [a]).getD ((l ++ [a]).length - 1) d = a := by
  rw [List.length_append, List.length_singleton, Nat.add_sub_cancel, list_getD_concat_len]

private lemma tenseProofStepValid_congr {x : ℕ → Bool} {i : ℕ} {s₁ s₂ : List ℕ} {idx₁ idx₂ : ℕ}
    (h : tenseProofStepValid x i s₁ idx₁) (he : s₂.getD idx₂ 0 = s₁.getD idx₁ 0)
    (hback : ∀ d : ℕ, 0 < d → d ≤ idx₁ →
      d ≤ idx₂ ∧ s₂.getD (idx₂ - d) 0 = s₁.getD (idx₁ - d) 0) :
    tenseProofStepValid x i s₂ idx₂ := by
  rw [tenseProofStepValid_def] at h ⊢; dsimp only at h ⊢; rw [he]; refine ⟨h.1, ?_⟩
  rcases h.2 with h0 | h1 | h2 | ⟨ht, hp1, hl1, hp2, hl2, heq⟩ | ⟨ht, hp, hl, heq⟩ |
      ⟨ht, hp, hl, heq⟩ | ⟨ht, hp, hl, hv, heq⟩
  exacts [Or.inl h0, Or.inr (Or.inl h1), Or.inr (Or.inr (Or.inl h2)),
    let ⟨hl1', hb1⟩ := hback _ hp1 hl1; let ⟨hl2', hb2⟩ := hback _ hp2 hl2
    Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨ht, hp1, hl1', hp2, hl2', by rw [hb1, hb2]; exact heq⟩,
    let ⟨hl', hb⟩ := hback _ hp hl; Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨ht, hp, hl', by rw [hb]; exact heq⟩,
    let ⟨hl', hb⟩ := hback _ hp hl; Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨ht, hp, hl', by rw [hb]; exact heq⟩,
    let ⟨hl', hb⟩ := hback _ hp hl; Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
      ⟨ht, hp, hl', hv, by rw [hb]; exact heq⟩]

private lemma validProofSteps_append {x : ℕ → Bool} {i : ℕ} {s₁ s₂ : List ℕ}
    (h₁ : ∀ idx < s₁.length, tenseProofStepValid x i s₁ idx)
    (h₂ : ∀ idx < s₂.length, tenseProofStepValid x i s₂ idx) :
    ∀ idx < (s₁ ++ s₂).length, tenseProofStepValid x i (s₁ ++ s₂) idx := by
  intro idx hidx; rw [List.length_append] at hidx
  by_cases hlt : idx < s₁.length
  · exact tenseProofStepValid_congr (h₁ idx hlt) (list_getD_append_left _ _ _ hlt)
      fun _ _ hd ↦ ⟨hd, list_getD_append_left _ _ _ (by omega)⟩
  · have hle : s₁.length ≤ idx := not_lt.mp hlt
    refine tenseProofStepValid_congr (h₂ (idx - s₁.length) (by omega))
      (list_getD_append_right _ _ _ hle) fun d _ hd ↦ ⟨by omega, ?_⟩
    rw [list_getD_append_right _ _ _ (by omega),
      show idx - d - s₁.length = idx - s₁.length - d by omega]

private lemma validProofSteps_concat {x : ℕ → Bool} {i : ℕ} {s : List ℕ} {e : ℕ}
    (hs : ∀ idx < s.length, tenseProofStepValid x i s idx)
    (he : tenseProofStepValid x i (s ++ [e]) s.length) :
    ∀ idx < (s ++ [e]).length, tenseProofStepValid x i (s ++ [e]) idx := fun idx hidx ↦
  (Nat.lt_succ_iff_lt_or_eq.mp (by simpa using hidx)).elim
    (fun h ↦ tenseProofStepValid_congr (hs idx h) (list_getD_append_left _ _ _ h)
      fun _ _ hd ↦ ⟨hd, list_getD_append_left _ _ _ (by omega)⟩)
    (fun h ↦ h ▸ he)

private lemma derives_of_isFixedTenseAxiomCode {Γ : Set (TenseFormula ℕ)}
    {χ : TenseFormula ℕ} (hax : isFixedTenseAxiomCode (TenseFormula.encode χ) = true) :
    Derives Γ χ := by
  simp only [isFixedTenseAxiomCode_def, fixedTenseAxioms, List.any_cons, List.any_nil,
    Bool.or_false, Bool.or_eq_true, beq_iff_eq, TenseFormula.encode_injective.eq_iff] at hax
  rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact .axK | exact .axS | exact .axDNE | exact .axEFQ | exact .axAnd1 |
    exact .axAnd2 | exact .axAnd3 | exact .axK0 | exact .axK1 | exact .axT0 | exact .axT1

/-- **Soundness of `tenseProofFam`**: any coded proof witness yields membership in
`closure (insert φ L')`. -/
theorem mem_closure_insert_of_mem_tenseProofFam {L' : Set (TenseFormula ℕ)}
    {φ ψ : TenseFormula ℕ} {p : ℕ}
    (hp : encodeTenseLogic L' ∈
      tenseProofFam (Nat.pair (TenseFormula.encode φ) (Nat.pair p (TenseFormula.encode ψ)))) :
    ψ ∈ closure (insert φ L') := by
  rw [mem_tenseProofFam_iff] at hp; simp only [Nat.unpair_pair] at hp
  rcases hp with ⟨hlen, _, hlast, hsteps⟩
  let steps := tenseDecodeNatList p
  have hall : ∀ idx < steps.length,
      ∃ χ, Derives (insert φ L') χ ∧ TenseFormula.encode χ = (steps.getD idx 0).unpair.1 := by
    intro idx; induction idx using Nat.strong_induction_on with
    | ind idx ih =>
      intro hidx
      have ih_back : ∀ {d}, 0 < d → d ≤ idx → ∃ χ',
          Derives (insert φ L') χ' ∧ χ'.encode = (steps.getD (idx - d) 0).unpair.1 :=
        fun hp hl ↦ ih _ (Nat.sub_lt_of_pos_le hp hl) (lt_of_le_of_lt (Nat.sub_le _ _) hidx)
      have hstep := hsteps idx hidx; rw [tenseProofStepValid_def] at hstep; dsimp only at hstep
      obtain ⟨χ, hχ⟩ := (validTenseCode_eq_true_iff _).mp hstep.1; refine ⟨χ, ?_, hχ⟩
      rcases hstep.2 with ⟨_, hax⟩ | ⟨_, hc⟩ | ⟨_, hx⟩ | ⟨_, hp1, hl1, hp2, hl2, heq⟩ |
          ⟨_, hp, hl, heq⟩ | ⟨_, hp, hl, heq⟩ | ⟨_, hp, hl, hv, heq⟩
      · rw [← hχ] at hax; exact derives_of_isFixedTenseAxiomCode hax
      · rw [← TenseFormula.encode_injective (hc.symm.trans hχ.symm)]
        exact .hyp (Set.mem_insert φ L')
      · rw [← hχ, encodeTenseLogic_encode] at hx; exact .hyp (Set.mem_insert_of_mem φ hx)
      · obtain ⟨χ₁, hχ₁, heq₁⟩ := ih_back hp1 hl1; obtain ⟨χ₂, hχ₂, heq₂⟩ := ih_back hp2 hl2
        exact .mp ((TenseFormula.encode_injective
          (by rw [heq₁, encode_imp, heq₂, hχ]; exact heq) : χ₁ = χ₂.imp χ) ▸ hχ₁) hχ₂
      · obtain ⟨χ₀, hχ₀, heq₀⟩ := ih_back hp hl
        exact (TenseFormula.encode_injective
          (by rw [hχ, encode_box0, heq₀]; exact heq) : χ = χ₀.box0) ▸ .nec0 hχ₀
      · obtain ⟨χ₀, hχ₀, heq₀⟩ := ih_back hp hl
        exact (TenseFormula.encode_injective
          (by rw [hχ, encode_box1, heq₀]; exact heq) : χ = χ₀.box1) ▸ .nec1 hχ₀
      · obtain ⟨χ₀, hχ₀, heq₀⟩ := ih_back hp hl
        obtain ⟨σ, hσ⟩ := exists_tenseSubst_of_validTenseSubstEnc hv
        exact (TenseFormula.encode_injective
          (by rw [hχ, ← hσ, heq₀]; exact heq) : χ = χ₀.subst σ) ▸ .subst σ hχ₀
  obtain ⟨χ, hχ, heq⟩ := hall (steps.length - 1) (Nat.sub_lt hlen Nat.one_pos)
  rw [← TenseFormula.encode_injective (heq.trans hlast), TenseLogic.mem_closure_iff]; exact hχ

/-- **Completeness of `tenseProofFam`**: every formula in `closure (insert φ L')` has a coded
Hilbert proof witness in `tenseProofFam`. -/
theorem exists_mem_tenseProofFam_of_mem_closure_insert {L' : Set (TenseFormula ℕ)}
    {φ ψ : TenseFormula ℕ} (hψ : ψ ∈ closure (insert φ L')) :
    ∃ p : ℕ, encodeTenseLogic L' ∈
      tenseProofFam (Nat.pair (TenseFormula.encode φ) (Nat.pair p (TenseFormula.encode ψ))) := by
  let ok : TenseFormula ℕ → List ℕ → Prop := fun χ s ↦ 0 < s.length ∧
    (s.getD (s.length - 1) 0).unpair.1 = TenseFormula.encode χ ∧
    ∀ idx < s.length, tenseProofStepValid (encodeTenseLogic L') (TenseFormula.encode φ) s idx
  have hsing : ∀ (α : TenseFormula ℕ) (tag : ℕ),
      (tag = 0 ∧ isFixedTenseAxiomCode α.encode = true) ∨ (tag = 1 ∧ α.encode = φ.encode) ∨
      (tag = 2 ∧ encodeTenseLogic L' α.encode = true) → ∃ s, ok α s := fun α tag htag ↦ by
    refine ⟨[Nat.pair α.encode (Nat.pair tag 0)], by simp, by simp, fun idx hi ↦ ?_⟩
    obtain rfl : idx = 0 := Nat.lt_one_iff.mp (by simpa using hi)
    rw [tenseProofStepValid_def]; dsimp only
    simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, Nat.unpair_pair]
    refine ⟨(validTenseCode_eq_true_iff _).mpr ⟨α, rfl⟩, ?_⟩
    rcases htag with ⟨rfl, hax⟩ | ⟨rfl, hc⟩ | ⟨rfl, hx⟩
    exacts [Or.inl ⟨rfl, hax⟩, Or.inr (Or.inl ⟨rfl, hc⟩), Or.inr (Or.inr (Or.inl ⟨rfl, hx⟩))]
  have hunary : ∀ {α χ : TenseFormula ℕ} (tag arg : ℕ), (∃ s, ok α s) →
      ((tag = 4 ∧ arg = 1 ∧ χ = α.box0) ∨ (tag = 5 ∧ arg = 1 ∧ χ = α.box1) ∨
        (tag = 6 ∧ arg.unpair.1 = 1 ∧ ValidTenseSubstEnc arg.unpair.2 ∧
          χ.encode = substTenseCode arg.unpair.2 α.encode)) →
      ∃ s, ok χ s := by
    rintro α χ tag arg ⟨s, hl, hlast, hs⟩ hrule
    refine ⟨s ++ [Nat.pair χ.encode (Nat.pair tag arg)], by simp,
      by rw [list_getD_concat_last, Nat.unpair_pair], validProofSteps_concat hs ?_⟩
    rw [tenseProofStepValid_def]; dsimp only
    rw [list_getD_concat_len, Nat.unpair_pair, Nat.unpair_pair]
    refine ⟨(validTenseCode_eq_true_iff _).mpr ⟨χ, rfl⟩, ?_⟩
    have hprev := list_getD_append_left s [Nat.pair χ.encode (Nat.pair tag arg)] 0
      (Nat.sub_lt hl Nat.one_pos)
    rcases hrule with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, ha1, hv, heq⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨rfl, Nat.one_pos, hl, by rw [hprev, hlast, encode_box0]⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨rfl, Nat.one_pos, hl, by rw [hprev, hlast, encode_box1]⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
        ⟨rfl, ha1.symm ▸ Nat.one_pos, ha1.symm ▸ hl, hv, by rw [ha1, hprev, hlast, heq]⟩
  have hder : ∀ {χ : TenseFormula ℕ}, Derives (insert φ L') χ → ∃ s, ok χ s := by
    intro χ hχ; induction hχ with
    | @hyp γ hγ =>
      rcases Set.mem_insert_iff.mp hγ with rfl | hγL'
      · exact hsing γ 1 (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact hsing γ 2 (Or.inr (Or.inr ⟨rfl, (encodeTenseLogic_encode L' γ).mpr hγL'⟩))
    | axK | axS | axDNE | axEFQ | axAnd1 | axAnd2 | axAnd3 | axK0 | axK1 | axT0 | axT1 =>
      exact hsing _ 0 (Or.inl ⟨rfl, by simp [isFixedTenseAxiomCode_def, fixedTenseAxioms]⟩)
    | @mp α β _ _ ih1 ih2 =>
      obtain ⟨s₁, hl1, hlast1, hs1⟩ := ih1; obtain ⟨s₂, hl2, hlast2, hs2⟩ := ih2
      let e := Nat.pair β.encode (Nat.pair 3 (Nat.pair (s₂.length + 1) 1))
      refine ⟨(s₁ ++ s₂) ++ [e], by simp, by rw [list_getD_concat_last, Nat.unpair_pair],
        validProofSteps_concat (validProofSteps_append hs1 hs2) ?_⟩
      have hlen12 : (s₁ ++ s₂).length = s₁.length + s₂.length := List.length_append
      have hg1 : (((s₁ ++ s₂) ++ [e]).getD ((s₁ ++ s₂).length - (s₂.length + 1)) 0).unpair.1 =
          Nat.pair 3 (Nat.pair α.encode β.encode) := by
        rw [list_getD_append_left _ _ _ (by omega), list_getD_append_left _ _ _ (by omega),
          show (s₁ ++ s₂).length - (s₂.length + 1) = s₁.length - 1 by omega]
        exact hlast1.trans (encode_imp α β)
      have hg2 : (((s₁ ++ s₂) ++ [e]).getD ((s₁ ++ s₂).length - 1) 0).unpair.1 = α.encode := by
        rw [list_getD_append_left _ _ _ (by omega), list_getD_append_right _ _ _ (by omega),
          show (s₁ ++ s₂).length - 1 - s₁.length = s₂.length - 1 by omega]
        exact hlast2
      rw [tenseProofStepValid_def]; dsimp only [e]
      rw [list_getD_concat_len, Nat.unpair_pair, Nat.unpair_pair, Nat.unpair_pair]
      exact ⟨(validTenseCode_eq_true_iff _).mpr ⟨β, rfl⟩, Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨rfl, Nat.succ_pos _, by omega, Nat.one_pos, by omega, by rw [hg1, hg2]⟩⟩
    | @nec0 α _ ih => exact hunary 4 1 ih (Or.inl ⟨rfl, rfl, rfl⟩)
    | @nec1 α _ ih => exact hunary 5 1 ih (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    | @subst α σ _ ih =>
      obtain ⟨σEnc, hσval, hσeq⟩ := exists_validTenseSubstEnc_of_tenseSubst σ α
      exact hunary 6 (Nat.pair 1 σEnc) ih (Or.inr (Or.inr ⟨rfl, by simp,
        by simpa only [Nat.unpair_pair] using hσval,
        by simpa only [Nat.unpair_pair] using hσeq.symm⟩))
  obtain ⟨s, hl, hlast, hs⟩ := hder ((TenseLogic.mem_closure_iff (insert φ L') ψ).mp hψ)
  exact ⟨Encodable.encode s, by
    rw [mem_tenseProofFam_iff]; simp only [Nat.unpair_pair, tenseDecodeNatList_encode]
    exact ⟨hl, (validTenseCode_eq_true_iff _).mpr ⟨φ, rfl⟩, hlast, hs⟩⟩

/-- Equivalence between Hilbert derivability in `closure (insert φ L')` and the coded proof
predicate `tenseProofFam`. -/
theorem mem_closure_insert_iff_exists_tenseProofFam (L' : Set (TenseFormula ℕ))
    (φ ψ : TenseFormula ℕ) :
    ψ ∈ closure (insert φ L') ↔ ∃ p : ℕ, encodeTenseLogic L' ∈
      tenseProofFam (Nat.pair (TenseFormula.encode φ) (Nat.pair p (TenseFormula.encode ψ))) :=
  ⟨exists_mem_tenseProofFam_of_mem_closure_insert, fun ⟨_, hp⟩ ↦
    mem_closure_insert_of_mem_tenseProofFam hp⟩

end TenseCodingAndProofs

/-! ### Lemma 3.13 and Theorem 3.14: $\Pi^0_2$ complexity and cardinality dichotomy -/

section PretabularDichotomy

private lemma isConsistent_of_not_mem_tabFormula {L' : Set (TenseFormula ℕ)}
    (hnorm : IsNormal L') (hntab : ∀ k : ℕ, tabFormula k ∉ L') : IsConsistent L' := by
  rw [isConsistent_iff]; intro hbot
  have hef : (TenseFormula.bot.imp (tabFormula 0)).IsPropTautology := by
    rw [isPropTautology_iff]; intro v hvb _ himp; simp [himp, hvb]
  exact hntab 0 (((isNormal_iff L').mp hnorm).2.2.2.2.2.1 _ _
    (((isNormal_iff L').mp hnorm).1 _ hef) hbot)

/-- Exact characterization of `tensePTAB L` from `main.tex:481`:
a tense logic `L'` is a pretabular extension of `L` iff `L'` is a normal extension of `L`
omitting all tabularity formulas `tabFormula k` such that every formula `φ` either lies in `L'`
or extends `L'` to a tabular or inconsistent logic. -/
theorem mem_tensePTAB_iff_char (L L' : Set (TenseFormula ℕ)) :
    L' ∈ tensePTAB L ↔ IsNormal L' ∧ L ⊆ L' ∧
      (∀ k : ℕ, tabFormula k ∉ L') ∧ ∀ φ : TenseFormula ℕ,
        φ ∈ L' ∨ (∃ k : ℕ, tabFormula k ∈ closure (insert φ L')) ∨
          TenseFormula.bot ∈ closure (insert φ L') := by
  constructor
  · rintro ⟨hsub, hpret⟩
    obtain ⟨hnorm, hcons, _, _⟩ := (isPretabular_iff _).mp hpret
    have hfin := (tense_isPretabular_iff_fin_ax hnorm hcons).mp hpret
    refine ⟨hnorm, hsub,
      fun k htab ↦ hfin.1 (isTabular_of_tabFormula_mem hnorm hcons htab), fun φ ↦ ?_⟩
    by_cases hφ : φ ∈ L'; · exact Or.inl hφ
    by_cases hMc : IsConsistent (closure (insert φ L'))
    · exact Or.inr (Or.inl ((isTabular_iff_exists_tabFormula_mem (isNormal_closure _) hMc).mp
        (hfin.2 φ hφ hMc)))
    · rw [isConsistent_iff, not_not] at hMc; exact Or.inr (Or.inr hMc)
  · rintro ⟨hnorm, hsub, hntab, hcond⟩
    have hcons : IsConsistent L' := isConsistent_of_not_mem_tabFormula hnorm hntab
    refine ⟨hsub, (tense_isPretabular_iff_fin_ax hnorm hcons).mpr
      ⟨fun ht ↦ ?_, fun φ hφ hMc ↦ ?_⟩⟩
    · obtain ⟨k, hk⟩ := (isTabular_iff_exists_tabFormula_mem hnorm hcons).mp ht; exact hntab k hk
    · rcases hcond φ with hmem | ⟨k, hk⟩ | hbot
      exacts [(hφ hmem).elim, isTabular_of_tabFormula_mem (isNormal_closure _) hMc hk,
        ((isConsistent_iff _).mp hMc hbot).elim]

/-- Cantor-space coded set of pretabular extensions of `L`. -/
noncomputable def codedTensePTAB (L : Set (TenseFormula ℕ)) : Set (ℕ → Bool) :=
  encodeTenseLogic '' tensePTAB L

/-- Definitional unfolding of `codedTensePTAB`. -/
lemma codedTensePTAB_def (L : Set (TenseFormula ℕ)) :
    codedTensePTAB L = encodeTenseLogic '' tensePTAB L := by rw [codedTensePTAB]

/-- Membership characterization of `codedTensePTAB`. -/
@[simp, grind =]
lemma mem_codedTensePTAB_iff {L : Set (TenseFormula ℕ)} {x : ℕ → Bool} :
    x ∈ codedTensePTAB L ↔ ∃ L' ∈ tensePTAB L, encodeTenseLogic L' = x := by
  rw [codedTensePTAB_def]; rfl

/-- **Lemma 3.13**: for any tense logic `L`, the coded set
`codedTensePTAB L` of pretabular extensions of `L` is $\Pi^0_2(L)$ in Cantor space. -/
theorem tensePTAB_isPi0In_two (L : Set (TenseFormula ℕ)) :
    IsPi0In 2 (encodeTenseLogic L) (codedTensePTAB L) := by
  let a₀ := encodeTenseLogic L
  let botC := TenseFormula.encode (.bot : TenseFormula ℕ)
  have hNonTab : IsPi0In 1 a₀ {x | ∀ k, x (TenseFormula.encode (tabFormula k)) = false} :=
    isPi0In_one_iff.mpr
      ⟨_, (isRecFam_query_left a₀ primrec_encode_tabFormula).compl, by ext x; simp⟩
  have hBase := ((codedNExtTense_isPi0In_one L).inter_one hNonTab).one_to_two
  have hgetI : Primrec fun m : ℕ ↦ m.unpair.1 := Primrec.fst.comp Primrec.unpair
  have hgetM2 : Primrec fun m : ℕ ↦ m.unpair.2 := Primrec.snd.comp Primrec.unpair
  let tabIdx : ℕ → ℕ := fun m ↦ Nat.pair m.unpair.1
    (Nat.pair m.unpair.2.unpair.1 (TenseFormula.encode (tabFormula m.unpair.2.unpair.2)))
  let botIdx : ℕ → ℕ := fun m ↦ Nat.pair m.unpair.1 (Nat.pair m.unpair.2 botC)
  have hQ : IsRecFam a₀ fun m ↦ (Set.ofPred fun _ ↦ validTenseCode m.unpair.1 = false) ∪
      {x : ℕ → Bool | x m.unpair.1 = true} ∪ tenseProofFam (tabIdx m) ∪
      tenseProofFam (botIdx m) := by
    have htabIdx : Primrec tabIdx := Primrec₂.natPair.comp hgetI
      (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.unpair.comp hgetM2))
        (primrec_encode_tabFormula.comp (Primrec.snd.comp (Primrec.unpair.comp hgetM2))))
    exact ((isRecFam_of_primrecPred a₀ (Primrec.eq.comp (primrec_validTenseCode.comp hgetI)
        (Primrec.const false))).union (isRecFam_query_left a₀ hgetI)).union
      ((tenseProofFam_isRecFam a₀).comp_primrec htabIdx) |>.union
        ((tenseProofFam_isRecFam a₀).comp_primrec
          (Primrec₂.natPair.comp hgetI (Primrec₂.natPair.comp hgetM2 (Primrec.const botC))))
  convert hBase.inter_two (isPi0In_two_iff.mpr ⟨_, hQ, rfl⟩) using 1
  ext x; simp only [mem_codedTensePTAB_iff, codedNExtTense_def, Set.mem_image, Set.mem_ofPred_eq,
    Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion, Set.mem_union, tabIdx, botIdx,
    Nat.unpair_pair]
  refine ⟨?_, ?_⟩
  · rintro ⟨L', hL', rfl⟩
    obtain ⟨hnorm, hsub, hntab, hcond⟩ := (mem_tensePTAB_iff_char L L').mp hL'
    refine ⟨⟨⟨L', ⟨hnorm, hsub⟩, rfl⟩, fun k ↦ Bool.eq_false_iff.mpr fun h ↦
        hntab k ((encodeTenseLogic_encode L' (tabFormula k)).mp h)⟩, fun i ↦ ?_⟩
    by_cases hval : validTenseCode i = true
    · obtain ⟨φ, rfl⟩ := (validTenseCode_eq_true_iff i).mp hval
      rcases hcond φ with hmem | ⟨k, hk⟩ | hbot
      · exact ⟨0, Or.inl (Or.inl (Or.inr ((encodeTenseLogic_encode L' φ).mpr hmem)))⟩
      · obtain ⟨p, hp⟩ := exists_mem_tenseProofFam_of_mem_closure_insert hk
        exact ⟨Nat.pair p k, Or.inl (Or.inr (by simpa only [Nat.unpair_pair] using hp))⟩
      · obtain ⟨p, hp⟩ := exists_mem_tenseProofFam_of_mem_closure_insert hbot
        exact ⟨p, Or.inr hp⟩
    · exact ⟨0, Or.inl (Or.inl (Or.inl (Bool.eq_false_iff.mpr hval)))⟩
  · rintro ⟨⟨⟨L', ⟨hnorm, hsub⟩, rfl⟩, hntab⟩, hall⟩
    refine ⟨L', (mem_tensePTAB_iff_char L L').mpr ⟨hnorm, hsub,
      fun k hk ↦ Bool.noConfusion
        ((encodeTenseLogic_encode L' (tabFormula k)).mpr hk ▸ hntab k),
      fun φ ↦ ?_⟩, rfl⟩
    obtain ⟨m₂, ((hvf | hmem) | htabP) | hbotP⟩ := hall (TenseFormula.encode φ)
    · exact absurd ((validTenseCode_eq_true_iff _).mpr ⟨φ, rfl⟩) (Bool.eq_false_iff.mp hvf)
    · exact Or.inl ((encodeTenseLogic_encode L' φ).mp hmem)
    · exact Or.inr (Or.inl ⟨m₂.unpair.2, mem_closure_insert_of_mem_tenseProofFam htabP⟩)
    · exact Or.inr (Or.inr (mem_closure_insert_of_mem_tenseProofFam hbotP))

/-- **Theorem 3.14 (`\label{Thm tense pretab}`, `main.tex:485`)**: for any tense logic `L`, the
cardinality of the set of pretabular extensions of `L` is either `≤ ℵ₀` or `2 ^ ℵ₀`. -/
theorem tense_ptab_card_dichotomy (L : Set (TenseFormula ℕ)) :
    #(tensePTAB L) ≤ ℵ₀ ∨ #(tensePTAB L) = 2 ^ ℵ₀ := by
  simpa [codedTensePTAB_def, Cardinal.mk_image_eq encodeTenseLogic_injective] using
    (tensePTAB_isPi0In_two L).card_dichotomy

/-- **Theorem 3.14 (non-vacuous form for `ktLogic`)**: `tensePTAB ktLogic` has cardinality at
least `1` and either `≤ ℵ₀` or `2 ^ ℵ₀`. -/
theorem tense_ptab_card_dichotomy_ktLogic :
    1 ≤ #(tensePTAB ktLogic) ∧ (#(tensePTAB ktLogic) ≤ ℵ₀ ∨ #(tensePTAB ktLogic) = 2 ^ ℵ₀) :=
  ⟨Cardinal.one_le_iff_ne_zero.mpr
      (Cardinal.mk_ne_zero_iff.mpr tensePTAB_ktLogic_nonempty.to_subtype),
    tense_ptab_card_dichotomy ktLogic⟩

end PretabularDichotomy

end Papers.arxiv_2603_27203
