module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Arkle, Andrew Polonsky, "A
   Formalization of Abstract Rewriting in Agda", arXiv:2603.10936 (v1),
   https://arxiv.org/abs/2603.10936. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10936.Defs
public import Papers.arxiv_2603_10936.SequenceDefs

import PaperLib.Meta.Linter.ForbidAxioms

/-!
# Counterexamples for the ARS Implication Hierarchy

Formalizes all nine counterexamples (`CE-1`–`CE-9`, where `CE-9` is labeled `CE:11` in `.tex`)
from Figure 1, Tables 1 and 2, and the remarks of Arkle–Polonsky (`arXiv:2603.10936v1`)
constructively (`@[constructive_zf]`).

## Main declarations & source correspondence

* `Papers.arxiv_2603_10936.ce1Rel`–`ce8Rel`, `ce11Rel`: Figure 1 counterexamples `CE-1`–`CE-8`
  and `CE-9` (labeled `CE:11` in `.tex`, `Implications.tex:212-358`).
* `Papers.arxiv_2603_10936.ce5_hasUniqueNormalFormRed_not_conv`: `UN^→ ⇏ UN^=`
  (`Definitions.tex:113-115`).
* `Papers.arxiv_2603_10936.ce4_sm_wn_not_sn`: local `SM ∩ WN ⊈ SN` (`Implications.tex:127`).
* `Papers.arxiv_2603_10936.ce4_local_wcr_wn_un_not_cr`: local `WCR ∧ WN ∧ UN^→ ⇏ CR`
  (`Remark 4.5`, item 3, `Implications.tex:366`).
* `Papers.arxiv_2603_10936.ce7_not_locallyConfluent_and_not_confluent`,
  `ce6_repairs_table2_cr_wn_cell`: refutation of `CE-7` for Table 2 `(gCR, gWN)`
  (`Implications.tex:196`) and sharp repair via `CE-6`.
* `Papers.arxiv_2603_10936.table1_counterexamples`, `table2_counterexamples`: Tables 1 and 2
  (`Implications.tex:138-200`).
-/

public section

namespace Papers.arxiv_2603_10936

section Helpers

@[constructive_zf] private lemma rtg_inv {α : Type*} {r : α → α → Prop} (P : α → Prop)
    (hs : ∀ x y, P x → r x y → P y) {x y : α} (hxy : Relation.ReflTransGen r x y)
    (hx : P x) : P y := by
  induction hxy with | refl => exact hx | tail _ hyz ih => exact hs _ _ ih hyz
@[constructive_zf] private lemma nf_mf {α : Type*} {r : α → α → Prop} {x : α}
    (hx : Relation.IsNormalForm r x) : IsMinimalForm r x := by
  rw [isMinimalForm_iff]; exact fun _ hxy ↦ (isNormalForm_reflTransGen_eq hx hxy) ▸ .refl
@[constructive_zf] private lemma mf_of_fix {α : Type*} {r : α → α → Prop} {a : α}
    (h : ∀ y, r a y → y = a) : IsMinimalForm r a := by
  rw [isMinimalForm_iff]; intro y hy
  exact (rtg_inv (· = a) (fun _ _ hu hvy ↦ h _ (hu ▸ hvy)) hy rfl) ▸ .refl
@[constructive_zf] private lemma not_sn_step {α : Type*} {r : α → α → Prop} (P : α → Prop)
    (hs : ∀ x, P x → ∃ y, r x y ∧ P y) {x : α} (hx : P x) : ¬ IsStronglyNormalizingAt r x := by
  rw [isStronglyNormalizingAt_iff]; intro hacc
  have go : ∀ a, Acc (flip r) a → P a → False := fun a ha ↦ by
    induction ha with
    | intro _ _ ih => intro hu; obtain ⟨v, huv, hv⟩ := hs _ hu; exact ih v huv hv
  exact go x hacc hx
@[constructive_zf] private lemma not_sm_step {α : Type*} {r : α → α → Prop} (P : α → Prop)
    (hs : ∀ x, P x → ¬ IsMinimalForm r x ∧ ∃ y, r x y ∧ P y) {x : α} (hx : P x) :
    ¬ IsStronglyMinimalizing r x := by
  intro hsm
  have go : ∀ a, IsStronglyMinimalizing r a → P a → False := fun a ha ↦ by
    induction ha with
    | minimal h => intro hu; exact (hs _ hu).1 h
    | step _ ih => intro hu; obtain ⟨_, v, huv, hv⟩ := hs _ hu; exact ih v huv hv
  exact go x hsm hx
@[constructive_zf] private lemma not_join_inv {α : Type*} {r : α → α → Prop} (P Q : α → Prop)
    (hP : ∀ u v, P u → r u v → P v) (hQ : ∀ u v, Q u → r u v → Q v)
    (hd : ∀ z, P z → Q z → False) {x y : α} (hx : P x) (hy : Q y) :
    ¬ Relation.Joinable r x y := by
  rintro ⟨d, hxd, hyd⟩; exact hd d (rtg_inv P hP hxd hx) (rtg_inv Q hQ hyd hy)
@[constructive_zf] private lemma not_join_fix {α : Type*} {r : α → α → Prop} {a b : α}
    (ha : ∀ y, r a y → y = a) (hb : ∀ y, r b y → y = b) (hne : a ≠ b) :
    ¬ Relation.Joinable r a b :=
  not_join_inv (· = a) (· = b) (fun _ _ hu h ↦ ha _ (hu ▸ h)) (fun _ _ hu h ↦ hb _ (hu ▸ h))
    (fun _ h1 h2 ↦ hne (h1.symm.trans h2)) rfl rfl
@[constructive_zf] private lemma sink_props {α : Type*} {r : α → α → Prop} (s : α)
    (hs : Relation.IsNormalForm r s) (hr : ∀ x, Relation.ReflTransGen r x s) :
    Relation.IsConfluent r ∧ Relation.IsLocallyConfluent r ∧ HasMinimalFormProp r ∧
      HasRedNormalFormProp r ∧ HasUniqueNormalFormRed r ∧ IsWeaklyNormalizing r ∧
      IsWeaklyMinimalizingGlobal r := by
  have hcr : Relation.IsConfluent r := by
    rw [Relation.isConfluent_iff]; exact fun _ b c _ _ ↦ ⟨s, hr b, hr c⟩
  refine ⟨hcr, hcr.isLocallyConfluent, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hasMinimalFormProp_iff]; intro a; rw [hasMinimalFormPropAt_iff]
    exact fun c b hb _ _ ↦ (hr c).trans (isMinimalForm_iff.mp hb s (hr b))
  · rw [hasRedNormalFormProp_iff]; intro a; rw [hasRedNormalFormPropAt_iff]
    exact fun b c hb _ _ ↦ (hr c).trans ((isNormalForm_reflTransGen_eq hb (hr b)) ▸ .refl)
  · rw [hasUniqueNormalFormRed_iff]; intro a; rw [hasUniqueNormalFormRedAt_iff]
    exact fun b c hb hc _ _ ↦
      (isNormalForm_reflTransGen_eq hb (hr b)).trans (isNormalForm_reflTransGen_eq hc (hr c)).symm
  · rw [isWeaklyNormalizing_iff]; intro x; rw [isWeaklyNormalizingAt_iff]; exact ⟨s, hr x, hs⟩
  · rw [isWeaklyMinimalizingGlobal_iff]; intro x; rw [isWeaklyMinimalizing_iff]
    exact ⟨s, hr x, nf_mf hs⟩
@[constructive_zf] private lemma local_of_global {α : Type*} {r : α → α → Prop} (a : α)
    (h : Relation.IsConfluent r ∧ Relation.IsLocallyConfluent r ∧ HasMinimalFormProp r ∧
      HasRedNormalFormProp r ∧ HasUniqueNormalFormRed r ∧ IsWeaklyMinimalizingGlobal r) :
    IsConfluentAt r a ∧ IsLocallyConfluentAt r a ∧ HasMinimalFormPropAt r a ∧
      HasRedNormalFormPropAt r a ∧ HasUniqueNormalFormRedAt r a ∧ IsWeaklyMinimalizing r a :=
  ⟨isConfluent_iff_forall_at.mp h.1 a, isLocallyConfluent_iff_forall_at.mp h.2.1 a,
    hasMinimalFormProp_iff.mp h.2.2.1 a, hasRedNormalFormProp_iff.mp h.2.2.2.1 a,
    hasUniqueNormalFormRed_iff.mp h.2.2.2.2.1 a, isWeaklyMinimalizingGlobal_iff.mp h.2.2.2.2.2 a⟩
@[constructive_zf] private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ x : Fin 3, P x
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2
  | ⟨k + 3, hk⟩ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 k) hk)
@[constructive_zf] private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (h3 : P 3) : ∀ x : Fin 4, P x
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3
  | ⟨k + 4, hk⟩ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 4 k) hk)
@[constructive_zf] private lemma fin6_cases {P : Fin 6 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (h3 : P 3) (h4 : P 4) (h5 : P 5) : ∀ x : Fin 6, P x
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3 | ⟨4, _⟩ => h4 | ⟨5, _⟩ => h5
  | ⟨k + 6, hk⟩ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 6 k) hk)
@[constructive_zf] private lemma fin4_chain_common {r : Fin 4 → Fin 4 → Prop} {l0 l3 : Prop}
    (hr : ∀ x y, r x y ↔ (l0 ∧ x = 0 ∧ y = 0) ∨ (x = 1 ∧ (y = 0 ∨ y = 2)) ∨
      (x = 2 ∧ (y = 1 ∨ y = 3)) ∨ (l3 ∧ x = 3 ∧ y = 3)) :
    Relation.IsLocallyConfluent r ∧ IsWeaklyMinimalizingGlobal r ∧ ¬ IsConfluentAt r 1 ∧
      ¬ Relation.IsConfluent r ∧ ¬ HasMinimalFormProp r ∧ ¬ IsStronglyMinimalizingGlobal r ∧
      ¬ Relation.IsTerminating r := by
  have r12 : r 1 2 := (hr 1 2).mpr (.inr (.inl ⟨rfl, .inr rfl⟩))
  have r21 : r 2 1 := (hr 2 1).mpr (.inr (.inr (.inl ⟨rfl, .inl rfl⟩)))
  have h10 : Relation.ReflTransGen r 1 0 := .single ((hr 1 0).mpr (.inr (.inl ⟨rfl, .inl rfl⟩)))
  have h20 : Relation.ReflTransGen r 2 0 := .head r21 h10
  have h23 : Relation.ReflTransGen r 2 3 :=
    .single ((hr 2 3).mpr (.inr (.inr (.inl ⟨rfl, .inr rfl⟩))))
  have h13 : Relation.ReflTransGen r 1 3 := .head r12 h23
  have hfix0 : ∀ y, r 0 y → y = 0 := fun y hy ↦ by
    rcases (hr 0 y).mp hy with ⟨_, _, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ <;>
      first | rfl | (exfalso; revert h; decide)
  have hfix3 : ∀ y, r 3 y → y = 3 := fun y hy ↦ by
    rcases (hr 3 y).mp hy with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, rfl⟩ <;>
      first | rfl | (exfalso; revert h; decide)
  have hdisj : ¬ Relation.Joinable r 0 3 := not_join_fix hfix0 hfix3 (by decide)
  have hncr1 : ¬ IsConfluentAt r 1 := fun hcr ↦ hdisj (isConfluentAt_iff.mp hcr 3 0 h10 h13)
  refine ⟨?_, ?_, hncr1, fun h ↦ hncr1 (isConfluent_iff_forall_at.mp h 1), ?_, ?_, ?_⟩
  · rw [Relation.isLocallyConfluent_iff]; intro a b c hab hac; rw [hr] at hab hac
    rcases hab with ⟨_, rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨_, rfl, rfl⟩ <;>
      rcases hac with ⟨_, h, rfl⟩ | ⟨h, rfl | rfl⟩ | ⟨h, rfl | rfl⟩ | ⟨_, h, rfl⟩ <;>
      first | exact Relation.Joinable.refl _ _ | exact ⟨0, .refl, h20⟩ |
        exact ⟨0, h20, .refl⟩ | exact ⟨3, h13, .refl⟩ | exact ⟨3, .refl, h13⟩ |
        (exfalso; revert h; decide)
  · rw [isWeaklyMinimalizingGlobal_iff]
    refine fin4_cases ?_ ?_ ?_ ?_ <;> rw [isWeaklyMinimalizing_iff]
    exacts [⟨0, .refl, mf_of_fix hfix0⟩, ⟨0, h10, mf_of_fix hfix0⟩,
      ⟨3, h23, mf_of_fix hfix3⟩, ⟨3, .refl, mf_of_fix hfix3⟩]
  · intro hmp; rw [hasMinimalFormProp_iff] at hmp
    exact hdisj ⟨0, .refl, (hasMinimalFormPropAt_iff.mp (hmp 1)) 3 0 (mf_of_fix hfix0) h13 h10⟩
  · intro hsm; refine not_sm_step (fun x : Fin 4 ↦ x = 1 ∨ x = 2) ?_ (.inl rfl)
      (isStronglyMinimalizingGlobal_iff.mp hsm 1)
    rintro x (rfl | rfl)
    · refine ⟨fun hm ↦ (by decide : (1 : Fin 4) ≠ 0) ?_, 2, r12, .inr rfl⟩
      exact rtg_inv (· = 0) (fun _ _ hu hv ↦ hfix0 _ (hu ▸ hv))
        (isMinimalForm_iff.mp hm 0 h10) rfl
    · refine ⟨fun hm ↦ (by decide : (2 : Fin 4) ≠ 3) ?_, 1, r21, .inl rfl⟩
      exact rtg_inv (· = 3) (fun _ _ hu hv ↦ hfix3 _ (hu ▸ hv))
        (isMinimalForm_iff.mp hm 3 h23) rfl
  · intro hsn; refine not_sn_step (fun x : Fin 4 ↦ x = 1 ∨ x = 2) ?_ (.inl rfl)
      (forall_isStronglyNormalizingAt_iff_isTerminating.mpr hsn 1)
    rintro x (rfl | rfl); exacts [⟨2, r12, .inr rfl⟩, ⟨1, r21, .inl rfl⟩]

end Helpers

/-- Four-element ARS `a ← b ↔ c → d` (`0 = a`, `1 = b`, `2 = c`, `3 = d`) on `Fin 4`. -/
def ce1Rel (x y : Fin 4) : Prop := (x = 1 ∧ (y = 0 ∨ y = 2)) ∨ (x = 2 ∧ (y = 1 ∨ y = 3))
/-- Definitional unfolding of `ce1Rel`. -/
@[constructive_zf] theorem ce1Rel_def : ce1Rel = fun x y : Fin 4 ↦
    (x = 1 ∧ (y = 0 ∨ y = 2)) ∨ (x = 2 ∧ (y = 1 ∨ y = 3)) := by funext x y; rw [ce1Rel]
/-- Characterization of `ce1Rel`. -/
@[simp, grind =, constructive_zf] theorem ce1Rel_iff {x y : Fin 4} :
    ce1Rel x y ↔ (x = 1 ∧ (y = 0 ∨ y = 2)) ∨ (x = 2 ∧ (y = 1 ∨ y = 3)) := by rw [ce1Rel_def]
/-- `ce1Rel` satisfies global `WCR`, `WN`, `WM`, yet fails `CR`, `MP`, `NP^→`, `UN^→`, `SM`,
and `SN`. -/
@[constructive_zf] theorem ce1_properties :
    Relation.IsLocallyConfluent ce1Rel ∧ IsWeaklyNormalizing ce1Rel ∧
      IsWeaklyMinimalizingGlobal ce1Rel ∧ ¬ Relation.IsConfluent ce1Rel ∧
      ¬ HasMinimalFormProp ce1Rel ∧ ¬ HasRedNormalFormProp ce1Rel ∧
      ¬ HasUniqueNormalFormRed ce1Rel ∧ ¬ IsStronglyMinimalizingGlobal ce1Rel ∧
      ¬ Relation.IsTerminating ce1Rel := by
  rcases fin4_chain_common (r := ce1Rel) (l0 := False) (l3 := False)
    (fun x y ↦ by simp only [ce1Rel_iff, false_and, false_or, or_false]) with
    ⟨hwcr, hwm, _, hncr, hnmp, hnsm, hnsn⟩
  have nf0 : Relation.IsNormalForm ce1Rel 0 := by
    rw [Relation.isNormalForm_iff]; simp only [ce1Rel_iff]; decide
  have nf3 : Relation.IsNormalForm ce1Rel 3 := by
    rw [Relation.isNormalForm_iff]; simp only [ce1Rel_iff]; decide
  have h10 : Relation.ReflTransGen ce1Rel 1 0 := .single (by simp)
  have h23 : Relation.ReflTransGen ce1Rel 2 3 := .single (by simp)
  have h13 : Relation.ReflTransGen ce1Rel 1 3 := .head (by simp) h23
  refine ⟨hwcr, ?_, hwm, hncr, hnmp, ?_, ?_, hnsm, hnsn⟩
  · rw [isWeaklyNormalizing_iff]; refine fin4_cases ?_ ?_ ?_ ?_ <;> rw [isWeaklyNormalizingAt_iff]
    exacts [⟨0, .refl, nf0⟩, ⟨0, h10, nf0⟩, ⟨3, h23, nf3⟩, ⟨3, .refl, nf3⟩]
  · intro hnp; rw [hasRedNormalFormProp_iff] at hnp; exact (by decide : (3 : Fin 4) ≠ 0)
      (isNormalForm_reflTransGen_eq nf3 ((hasRedNormalFormPropAt_iff.mp (hnp 1)) 0 3 nf0 h13 h10))
  · intro hun; rw [hasUniqueNormalFormRed_iff] at hun
    exact (by decide : (0 : Fin 4) ≠ 3)
      ((hasUniqueNormalFormRedAt_iff.mp (hun 1)) 0 3 nf0 nf3 h13 h10)

/-- Four-element ARS `a ← b ↔ c → d ↻` (`0 = a`, `1 = b`, `2 = c`, `3 = d`) on `Fin 4`. -/
def ce2Rel (x y : Fin 4) : Prop :=
  (x = 1 ∧ (y = 0 ∨ y = 2)) ∨ (x = 2 ∧ (y = 1 ∨ y = 3)) ∨ (x = 3 ∧ y = 3)
/-- Definitional unfolding of `ce2Rel`. -/
@[constructive_zf] theorem ce2Rel_def : ce2Rel = fun x y : Fin 4 ↦
    (x = 1 ∧ (y = 0 ∨ y = 2)) ∨ (x = 2 ∧ (y = 1 ∨ y = 3)) ∨ (x = 3 ∧ y = 3) := by
  funext x y; rw [ce2Rel]
/-- Characterization of `ce2Rel`. -/
@[simp, grind =, constructive_zf] theorem ce2Rel_iff {x y : Fin 4} :
    ce2Rel x y ↔ (x = 1 ∧ (y = 0 ∨ y = 2)) ∨ (x = 2 ∧ (y = 1 ∨ y = 3)) ∨ (x = 3 ∧ y = 3) := by
  rw [ce2Rel_def]
/-- `ce2Rel` satisfies global `WCR`, `UN^→`, `WM`, yet fails `CR`, `MP`, `NP^→`, `WN`, `SM`,
and `SN`. -/
@[constructive_zf] theorem ce2_properties :
    Relation.IsLocallyConfluent ce2Rel ∧ HasUniqueNormalFormRed ce2Rel ∧
      IsWeaklyMinimalizingGlobal ce2Rel ∧ ¬ Relation.IsConfluent ce2Rel ∧
      ¬ HasMinimalFormProp ce2Rel ∧ ¬ HasRedNormalFormProp ce2Rel ∧
      ¬ IsWeaklyNormalizing ce2Rel ∧ ¬ IsStronglyMinimalizingGlobal ce2Rel ∧
      ¬ Relation.IsTerminating ce2Rel := by
  rcases fin4_chain_common (r := ce2Rel) (l0 := False) (l3 := True)
    (fun x y ↦ by simp only [ce2Rel_iff, false_and, false_or, true_and]) with
    ⟨hwcr, hwm, _, hncr, hnmp, hnsm, hnsn⟩
  have nf0 : Relation.IsNormalForm ce2Rel 0 := by
    rw [Relation.isNormalForm_iff]; simp only [ce2Rel_iff]; decide
  have hnf0 : ∀ x : Fin 4, Relation.IsNormalForm ce2Rel x → x = 0 := by
    simp only [Relation.isNormalForm_iff, ce2Rel_iff]; decide
  have h20 : Relation.ReflTransGen ce2Rel 2 0 := .head (b := 1) (by simp) (.single (by simp))
  have h23 : Relation.ReflTransGen ce2Rel 2 3 := .single (by simp)
  have hfix3 : ∀ y : Fin 4, ce2Rel 3 y → y = 3 := by simp only [ce2Rel_iff]; decide
  refine ⟨hwcr, ?_, hwm, hncr, hnmp, ?_, ?_, hnsm, hnsn⟩
  · rw [hasUniqueNormalFormRed_iff]; intro a; rw [hasUniqueNormalFormRedAt_iff]
    exact fun b c hb hc _ _ ↦ (hnf0 b hb).trans (hnf0 c hc).symm
  · intro hnp; rw [hasRedNormalFormProp_iff] at hnp
    exact (by decide : (0 : Fin 4) ≠ 3) (rtg_inv (· = 3) (fun _ _ hu h ↦ hfix3 _ (hu ▸ h))
      ((hasRedNormalFormPropAt_iff.mp (hnp 2)) 0 3 nf0 h23 h20) rfl)
  · intro hwn
    obtain ⟨b, h3b, hbnf⟩ := isWeaklyNormalizingAt_iff.mp (isWeaklyNormalizing_iff.mp hwn 3)
    exact (by decide : (0 : Fin 4) ≠ 3)
      ((hnf0 b hbnf).symm.trans (rtg_inv (· = 3) (fun _ _ hu h ↦ hfix3 _ (hu ▸ h)) h3b rfl))

/-- Four-element ARS `↻ a ← b ↔ c → d ↻` (`0 = a`, `1 = b`, `2 = c`, `3 = d`) on `Fin 4`. -/
def ce3Rel (x y : Fin 4) : Prop :=
  (x = 0 ∧ y = 0) ∨ (x = 1 ∧ (y = 0 ∨ y = 2)) ∨ (x = 2 ∧ (y = 1 ∨ y = 3)) ∨ (x = 3 ∧ y = 3)
/-- Definitional unfolding of `ce3Rel`. -/
@[constructive_zf] theorem ce3Rel_def : ce3Rel = fun x y : Fin 4 ↦
    (x = 0 ∧ y = 0) ∨ (x = 1 ∧ (y = 0 ∨ y = 2)) ∨
      (x = 2 ∧ (y = 1 ∨ y = 3)) ∨ (x = 3 ∧ y = 3) := by funext x y; rw [ce3Rel]
/-- Characterization of `ce3Rel`. -/
@[simp, grind =, constructive_zf] theorem ce3Rel_iff {x y : Fin 4} :
    ce3Rel x y ↔ (x = 0 ∧ y = 0) ∨ (x = 1 ∧ (y = 0 ∨ y = 2)) ∨
      (x = 2 ∧ (y = 1 ∨ y = 3)) ∨ (x = 3 ∧ y = 3) := by rw [ce3Rel_def]
/-- `ce3Rel` satisfies global `WCR`, `NP^→`, `UN^→`, `WM`, yet fails `MP`, `CR` (at `1`),
`WN`, `SM`, and `SN`. -/
@[constructive_zf] theorem ce3_properties :
    Relation.IsLocallyConfluent ce3Rel ∧ HasRedNormalFormProp ce3Rel ∧
      HasUniqueNormalFormRed ce3Rel ∧ IsWeaklyMinimalizingGlobal ce3Rel ∧
      ¬ HasMinimalFormProp ce3Rel ∧ ¬ IsConfluentAt ce3Rel 1 ∧
      ¬ Relation.IsConfluent ce3Rel ∧ ¬ IsWeaklyNormalizing ce3Rel ∧
      ¬ IsStronglyMinimalizingGlobal ce3Rel ∧ ¬ Relation.IsTerminating ce3Rel := by
  rcases fin4_chain_common (r := ce3Rel) (l0 := True) (l3 := True)
    (fun x y ↦ by simp only [ce3Rel_iff, true_and]) with
    ⟨hwcr, hwm, hncr1, hncr, hnmp, hnsm, hnsn⟩
  have no_nf : ∀ x : Fin 4, ¬ Relation.IsNormalForm ce3Rel x := by
    simp only [Relation.isNormalForm_iff, ce3Rel_iff]; decide
  refine ⟨hwcr, ?_, ?_, hwm, hnmp, hncr1, hncr, ?_, hnsm, hnsn⟩
  · rw [hasRedNormalFormProp_iff]; intro a; rw [hasRedNormalFormPropAt_iff]
    exact fun b _ hb _ _ ↦ False.elim (no_nf b hb)
  · rw [hasUniqueNormalFormRed_iff]; intro a; rw [hasUniqueNormalFormRedAt_iff]
    exact fun b _ hb _ _ _ ↦ False.elim (no_nf b hb)
  · intro hwn
    obtain ⟨b, _, hbnf⟩ := isWeaklyNormalizingAt_iff.mp (isWeaklyNormalizing_iff.mp hwn 0)
    exact no_nf b hbnf

/-- Five-element ARS `a → e`, `a → b`, `b → e`, `b → c ↔ d` (`0 = a`, `1 = b`, `2 = c`, `3 = d`,
`4 = e`) on `Fin 5`. -/
def ce4Rel (x y : Fin 5) : Prop :=
  (x = 0 ∧ (y = 1 ∨ y = 4)) ∨ (x = 1 ∧ (y = 2 ∨ y = 4)) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2)
/-- Definitional unfolding of `ce4Rel`. -/
@[constructive_zf] theorem ce4Rel_def : ce4Rel = fun x y : Fin 5 ↦
    (x = 0 ∧ (y = 1 ∨ y = 4)) ∨ (x = 1 ∧ (y = 2 ∨ y = 4)) ∨
      (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) := by funext x y; rw [ce4Rel]
/-- Characterization of `ce4Rel`. -/
@[simp, grind =, constructive_zf] theorem ce4Rel_iff {x y : Fin 5} :
    ce4Rel x y ↔ (x = 0 ∧ (y = 1 ∨ y = 4)) ∨ (x = 1 ∧ (y = 2 ∨ y = 4)) ∨
      (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) := by rw [ce4Rel_def]
/-- At `0` (`a`), `ce4Rel` satisfies local `WCR`, `UN^→`, `SM`, `WN`, `WM`, yet fails local `CR`,
`MP`, `NP^→`, `SN`, and global `WCR`. -/
@[constructive_zf] theorem ce4_properties :
    IsLocallyConfluentAt ce4Rel 0 ∧ HasUniqueNormalFormRedAt ce4Rel 0 ∧
      IsStronglyMinimalizing ce4Rel 0 ∧ IsWeaklyNormalizingAt ce4Rel 0 ∧
      IsWeaklyMinimalizing ce4Rel 0 ∧ ¬ IsConfluentAt ce4Rel 0 ∧
      ¬ HasMinimalFormPropAt ce4Rel 0 ∧ ¬ HasRedNormalFormPropAt ce4Rel 0 ∧
      ¬ IsStronglyNormalizingAt ce4Rel 0 ∧ ¬ Relation.IsLocallyConfluent ce4Rel := by
  have h23 : ∀ u v : Fin 5, (u = 2 ∨ u = 3) → ce4Rel u v → (v = 2 ∨ v = 3) := by
    simp only [ce4Rel_iff]; decide
  have nf4 : Relation.IsNormalForm ce4Rel 4 := by
    rw [Relation.isNormalForm_iff]; simp only [ce4Rel_iff]; decide
  have h04 : Relation.ReflTransGen ce4Rel 0 4 := .single (by simp)
  have h02 : Relation.ReflTransGen ce4Rel 0 2 := .head (b := 1) (by simp) (.single (by simp))
  have hwcr0 : IsLocallyConfluentAt ce4Rel 0 := by
    rw [isLocallyConfluentAt_iff]; intro b c hac hab; rw [ce4Rel_iff] at hac hab
    rcases hac with ⟨_, rfl | rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> try (exfalso; revert h; decide)
    all_goals rcases hab with ⟨_, rfl | rfl⟩ | ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩ <;>
      try (exfalso; revert k; decide)
    exacts [.refl _ 1, ⟨4, .single (by simp), .refl⟩, ⟨4, .refl, .single (by simp)⟩, .refl _ 4]
  have hnf4 : ∀ x : Fin 5, Relation.IsNormalForm ce4Rel x → x = 4 := by
    simp only [Relation.isNormalForm_iff, ce4Rel_iff]; decide
  have hmf2 : IsMinimalForm ce4Rel 2 := by
    rw [isMinimalForm_iff]; intro b h2b
    rcases rtg_inv (fun u ↦ u = 2 ∨ u = 3) h23 h2b (.inl rfl) with rfl | rfl
    exacts [.refl, .single (by simp)]
  have hsm0 : IsStronglyMinimalizing ce4Rel 0 := .step fun b h0b ↦ by
    rw [ce4Rel_iff] at h0b; rcases h0b with ⟨_, rfl | rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      first | exact .minimal (nf_mf nf4) | (exfalso; revert h; decide) |
        refine .step fun d h1d ↦ ?_
    rw [ce4Rel_iff] at h1d; rcases h1d with ⟨h, _⟩ | ⟨_, rfl | rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      first | exact .minimal hmf2 | exact .minimal (nf_mf nf4) | (exfalso; revert h; decide)
  have hdisj : ¬ Relation.Joinable ce4Rel 4 2 :=
    not_join_inv (· = 4) (fun u ↦ u = 2 ∨ u = 3) (fun _ v hu h ↦ False.elim (nf4 v (hu ▸ h)))
      h23 (by rintro z rfl (h | h) <;> revert h <;> decide) rfl (.inl rfl)
  refine ⟨hwcr0,
    hasUniqueNormalFormRedAt_iff.mpr (fun b c hb hc _ _ ↦ (hnf4 b hb).trans (hnf4 c hc).symm),
    hsm0, isWeaklyNormalizingAt_iff.mpr ⟨4, h04, nf4⟩,
    isWeaklyMinimalizing_iff.mpr ⟨4, h04, nf_mf nf4⟩,
    fun hcr ↦ hdisj (isConfluentAt_iff.mp hcr 2 4 h04 h02),
    fun hmp ↦ hdisj ⟨4, .refl, hasMinimalFormPropAt_iff.mp hmp 2 4 (nf_mf nf4) h02 h04⟩,
    fun hnp ↦ hdisj ⟨4, .refl, hasRedNormalFormPropAt_iff.mp hnp 4 2 nf4 h02 h04⟩, ?_,
    fun hwcr ↦ hdisj (Relation.isLocallyConfluent_iff.mp hwcr 1 4 2 (by simp) (by simp))⟩
  refine not_sn_step (fun x : Fin 5 ↦ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) ?_ (.inl rfl)
  rintro x (rfl | rfl | rfl | rfl)
  exacts [⟨1, by simp, .inr (.inl rfl)⟩, ⟨2, by simp, .inr (.inr (.inl rfl))⟩,
    ⟨3, by simp, .inr (.inr (.inr rfl))⟩, ⟨2, by simp, .inr (.inr (.inl rfl))⟩]
/-- Local separation `SM ∩ WN ⊈ SN`, witnessed by `ce4Rel` at `0`. -/
@[constructive_zf] theorem ce4_sm_wn_not_sn :
    IsStronglyMinimalizing ce4Rel 0 ∧ IsWeaklyNormalizingAt ce4Rel 0 ∧
      ¬ IsStronglyNormalizingAt ce4Rel 0 :=
  ⟨ce4_properties.2.2.1, ce4_properties.2.2.2.1, ce4_properties.2.2.2.2.2.2.2.2.1⟩
/-- Local separation `WCR ∧ WN ∧ UN^→ ⇏ CR`, witnessed by `ce4Rel` at `0`. -/
@[constructive_zf] theorem ce4_local_wcr_wn_un_not_cr :
    IsLocallyConfluentAt ce4Rel 0 ∧ IsWeaklyNormalizingAt ce4Rel 0 ∧
      HasUniqueNormalFormRedAt ce4Rel 0 ∧ ¬ IsConfluentAt ce4Rel 0 :=
  ⟨ce4_properties.1, ce4_properties.2.2.2.1, ce4_properties.2.1, ce4_properties.2.2.2.2.2.1⟩

/-- Six-element ARS `n ← c → a ↔ b ← d → m` (`0 = a`, `1 = b`, `2 = c`, `3 = d`, `4 = m`,
`5 = n`) on `Fin 6`. -/
def ce5Rel (x y : Fin 6) : Prop :=
  (x = 2 ∧ (y = 5 ∨ y = 0)) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 3 ∧ (y = 1 ∨ y = 4))
/-- Definitional unfolding of `ce5Rel`. -/
@[constructive_zf] theorem ce5Rel_def : ce5Rel = fun x y : Fin 6 ↦
    (x = 2 ∧ (y = 5 ∨ y = 0)) ∨ (x = 0 ∧ y = 1) ∨
      (x = 1 ∧ y = 0) ∨ (x = 3 ∧ (y = 1 ∨ y = 4)) := by funext x y; rw [ce5Rel]
/-- Characterization of `ce5Rel`. -/
@[simp, grind =, constructive_zf] theorem ce5Rel_iff {x y : Fin 6} :
    ce5Rel x y ↔ (x = 2 ∧ (y = 5 ∨ y = 0)) ∨ (x = 0 ∧ y = 1) ∨
      (x = 1 ∧ y = 0) ∨ (x = 3 ∧ (y = 1 ∨ y = 4)) := by rw [ce5Rel_def]
@[constructive_zf]
private lemma ce5_side {x y : Fin 6} (hxy : Relation.ReflTransGen ce5Rel x y) :
    ((x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 5) → y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 5) ∧
    ((x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 4) → y = 0 ∨ y = 1 ∨ y = 3 ∨ y = 4) :=
  ⟨rtg_inv (fun u ↦ u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 5) (by simp only [ce5Rel_iff]; decide) hxy,
    rtg_inv (fun u ↦ u = 0 ∨ u = 1 ∨ u = 3 ∨ u = 4) (by simp only [ce5Rel_iff]; decide) hxy⟩
/-- Full property profile of `ce5Rel`: satisfies `UN^→`, `SM`, `WM`, yet fails `UN^=`, `WCR`,
`CR`, `MP`, `NP^→`, `WN`, and `SN`. -/
@[constructive_zf] theorem ce5_properties :
    HasUniqueNormalFormRed ce5Rel ∧ IsStronglyMinimalizingGlobal ce5Rel ∧
      IsWeaklyMinimalizingGlobal ce5Rel ∧ ¬ HasUniqueNormalFormConv ce5Rel ∧
      ¬ Relation.IsLocallyConfluent ce5Rel ∧ ¬ Relation.IsConfluent ce5Rel ∧
      ¬ HasMinimalFormProp ce5Rel ∧ ¬ HasRedNormalFormProp ce5Rel ∧
      ¬ IsWeaklyNormalizing ce5Rel ∧ ¬ Relation.IsTerminating ce5Rel := by
  have nf4 : Relation.IsNormalForm ce5Rel 4 := by
    rw [Relation.isNormalForm_iff]; simp only [ce5Rel_iff]; decide
  have nf5 : Relation.IsNormalForm ce5Rel 5 := by
    rw [Relation.isNormalForm_iff]; simp only [ce5Rel_iff]; decide
  have hnf : ∀ z : Fin 6, Relation.IsNormalForm ce5Rel z → z = 4 ∨ z = 5 := by
    simp only [Relation.isNormalForm_iff, ce5Rel_iff]; decide
  have h01 : ∀ u v : Fin 6, (u = 0 ∨ u = 1) → ce5Rel u v → (v = 0 ∨ v = 1) := by
    simp only [ce5Rel_iff]; decide
  have hb4 : ¬ (4 = (0 : Fin 6) ∨ 4 = (1 : Fin 6) ∨ 4 = (2 : Fin 6) ∨ 4 = (5 : Fin 6)) := by
    decide
  have hb5 : ¬ (5 = (0 : Fin 6) ∨ 5 = (1 : Fin 6) ∨ 5 = (3 : Fin 6) ∨ 5 = (4 : Fin 6)) := by
    decide
  have hnot_both : ∀ x : Fin 6, Relation.ReflTransGen ce5Rel x 4 →
      Relation.ReflTransGen ce5Rel x 5 → False := by
    refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h4 h5
    exacts [hb4 ((ce5_side h4).1 (.inl rfl)), hb4 ((ce5_side h4).1 (.inr (.inl rfl))),
      hb4 ((ce5_side h4).1 (.inr (.inr (.inl rfl)))),
      hb5 ((ce5_side h5).2 (.inr (.inr (.inl rfl)))),
      (by decide : (4 : Fin 6) ≠ 5) (isNormalForm_reflTransGen_eq nf4 h5),
      (by decide : (5 : Fin 6) ≠ 4) (isNormalForm_reflTransGen_eq nf5 h4)]
  have hmf01 : ∀ x : Fin 6, x = 0 ∨ x = 1 → IsMinimalForm ce5Rel x := fun x hx ↦ by
    rw [isMinimalForm_iff]; intro y hxy
    rcases rtg_inv (fun u ↦ u = 0 ∨ u = 1) h01 hxy hx with rfl | rfl <;> rcases hx with rfl | rfl
    exacts [.refl, .single (by simp), .single (by simp), .refl]
  have hmf0 := hmf01 0 (.inl rfl); have hmf1 := hmf01 1 (.inr rfl)
  have h25 : Relation.ReflTransGen ce5Rel 2 5 := .single (by simp)
  have h20 : Relation.ReflTransGen ce5Rel 2 0 := .single (by simp)
  have hnwcr : ¬ Relation.IsLocallyConfluent ce5Rel := fun hwcr ↦ by
    obtain ⟨d, h5d, h0d⟩ := Relation.isLocallyConfluent_iff.mp hwcr 2 5 0 (by simp) (by simp)
    have hd5 := (isNormalForm_reflTransGen_eq nf5 h5d).symm; subst hd5
    exact hb5 ((ce5_side h0d).2 (.inl rfl))
  have hnot05 : ¬ Relation.ReflTransGen ce5Rel 0 5 := fun h ↦ hb5 ((ce5_side h).2 (.inl rfl))
  refine ⟨?_, ?_, ?_, ?_, hnwcr, fun hcr ↦ hnwcr hcr.isLocallyConfluent, ?_, ?_, ?_, ?_⟩
  · rw [hasUniqueNormalFormRed_iff]; intro a; rw [hasUniqueNormalFormRedAt_iff]
    intro b c hb hc hac hab; rcases hnf b hb with rfl | rfl <;> rcases hnf c hc with rfl | rfl
    exacts [rfl, False.elim (hnot_both a hab hac), False.elim (hnot_both a hac hab), rfl]
  · rw [isStronglyMinimalizingGlobal_iff]
    refine fin6_cases (.minimal hmf0) (.minimal hmf1) (.step fun y hy ↦ ?_) (.step fun y hy ↦ ?_)
      (.minimal (nf_mf nf4)) (.minimal (nf_mf nf5)) <;> rw [ce5Rel_iff] at hy
    · rcases hy with ⟨_, rfl | rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
        first | exact .minimal (nf_mf nf5) | exact .minimal hmf0 | (exfalso; revert h; decide)
    · rcases hy with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl | rfl⟩ <;>
        first | exact .minimal hmf1 | exact .minimal (nf_mf nf4) | (exfalso; revert h; decide)
  · rw [isWeaklyMinimalizingGlobal_iff]
    refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [isWeaklyMinimalizing_iff]
    exacts [⟨0, .refl, hmf0⟩, ⟨1, .refl, hmf1⟩, ⟨5, h25, nf_mf nf5⟩,
      ⟨4, .single (by simp), nf_mf nf4⟩, ⟨4, .refl, nf_mf nf4⟩, ⟨5, .refl, nf_mf nf5⟩]
  · intro hunc; rw [hasUniqueNormalFormConv_iff] at hunc
    have heqv : Relation.EqvGen ce5Rel 5 4 :=
      .trans 5 2 4 (.symm 2 5 (.rel 2 5 (by simp))) (.trans 2 0 4 (.rel 2 0 (by simp))
        (.trans 0 1 4 (.rel 0 1 (by simp))
          (.trans 1 3 4 (.symm 3 1 (.rel 3 1 (by simp))) (.rel 3 4 (by simp)))))
    exact (by decide : (5 : Fin 6) ≠ 4)
      ((hasUniqueNormalFormConvAt_iff.mp (hunc 5)) nf5 4 nf4 heqv)
  · exact fun hmp ↦ hnot05 (hasMinimalFormPropAt_iff.mp (hasMinimalFormProp_iff.mp hmp 2)
      0 5 (nf_mf nf5) h20 h25)
  · exact fun hnp ↦ hnot05 (hasRedNormalFormPropAt_iff.mp (hasRedNormalFormProp_iff.mp hnp 2)
      5 0 nf5 h20 h25)
  · intro hwn
    obtain ⟨b, h0b, hbnf⟩ := isWeaklyNormalizingAt_iff.mp (isWeaklyNormalizing_iff.mp hwn 0)
    rcases rtg_inv (fun u ↦ u = 0 ∨ u = 1) h01 h0b (.inl rfl) with rfl | rfl <;>
      exact absurd hbnf (by simp only [Relation.isNormalForm_iff, ce5Rel_iff]; decide)
  · intro hsn; refine not_sn_step (fun u : Fin 6 ↦ u = 0 ∨ u = 1) ?_ (.inl rfl)
      (forall_isStronglyNormalizingAt_iff_isTerminating.mpr hsn 0)
    rintro u (rfl | rfl); exacts [⟨1, by simp, .inr rfl⟩, ⟨0, by simp, .inl rfl⟩]
/-- Global separation `UN^→ ⇏ UN^=`, witnessed by `ce5Rel`. -/
@[constructive_zf] theorem ce5_hasUniqueNormalFormRed_not_conv :
    HasUniqueNormalFormRed ce5Rel ∧ ¬ HasUniqueNormalFormConv ce5Rel :=
  ⟨ce5_properties.1, ce5_properties.2.2.2.1⟩
/-- `ce5Rel` fails local confluence at `2` (`c → n` and `c → a` are not joinable). -/
@[constructive_zf] theorem ce5_not_isLocallyConfluent : ¬ Relation.IsLocallyConfluent ce5Rel :=
  ce5_properties.2.2.2.2.1

/-- Countable ARS `f_k → f_{k+1}` and `f_k → n` on `Option ℕ`. -/
def ce6Rel (x y : Option ℕ) : Prop := ∃ k : ℕ, x = some k ∧ (y = some (k + 1) ∨ y = none)
/-- Definitional unfolding of `ce6Rel`. -/
@[constructive_zf] theorem ce6Rel_def : ce6Rel = fun x y : Option ℕ ↦
    ∃ k : ℕ, x = some k ∧ (y = some (k + 1) ∨ y = none) := by funext x y; rw [ce6Rel]
/-- Characterization of `ce6Rel`. -/
@[simp, grind =, constructive_zf] theorem ce6Rel_iff {x y : Option ℕ} :
    ce6Rel x y ↔ ∃ k : ℕ, x = some k ∧ (y = some (k + 1) ∨ y = none) := by rw [ce6Rel_def]
/-- `ce6Rel` satisfies global `CR`, `WCR`, `MP`, `NP^→`, `UN^→`, `WN`, `WM`, yet fails `SM` at
every `some k` and fails global `SN`. -/
@[constructive_zf] theorem ce6_properties (k : ℕ) :
    (Relation.IsConfluent ce6Rel ∧ Relation.IsLocallyConfluent ce6Rel ∧
      HasMinimalFormProp ce6Rel ∧ HasRedNormalFormProp ce6Rel ∧
      HasUniqueNormalFormRed ce6Rel ∧ IsWeaklyNormalizing ce6Rel ∧
      IsWeaklyMinimalizingGlobal ce6Rel) ∧
    (¬ IsStronglyMinimalizing ce6Rel (some k) ∧ ¬ IsStronglyMinimalizingGlobal ce6Rel ∧
      ¬ IsStronglyNormalizingAt ce6Rel (some k) ∧ ¬ Relation.IsTerminating ce6Rel) := by
  have nf_none : Relation.IsNormalForm ce6Rel none := by
    rw [Relation.isNormalForm_iff]; rintro _ h; rw [ce6Rel_iff] at h
    rcases h with ⟨_, h, _⟩; cases h
  have hreach : ∀ x : Option ℕ, Relation.ReflTransGen ce6Rel x none := by
    rintro (_ | k); exacts [.refl, .single (ce6Rel_iff.mpr ⟨k, rfl, .inr rfl⟩)]
  have hnsm : ¬ IsStronglyMinimalizing ce6Rel (some k) := by
    refine not_sm_step (fun x : Option ℕ ↦ ∃ m, x = some m) ?_ ⟨k, rfl⟩
    rintro _ ⟨m, rfl⟩
    refine ⟨fun hmf ↦ ?_, some (m + 1), ce6Rel_iff.mpr ⟨m, rfl, .inl rfl⟩, ⟨m + 1, rfl⟩⟩
    cases isNormalForm_reflTransGen_eq nf_none (isMinimalForm_iff.mp hmf none (hreach (some m)))
  have hnsn : ¬ IsStronglyNormalizingAt ce6Rel (some k) := by
    refine not_sn_step (fun x : Option ℕ ↦ ∃ m, x = some m) ?_ ⟨k, rfl⟩
    rintro _ ⟨m, rfl⟩; exact ⟨some (m + 1), ce6Rel_iff.mpr ⟨m, rfl, .inl rfl⟩, ⟨m + 1, rfl⟩⟩
  exact ⟨sink_props none nf_none hreach, hnsm,
    fun h ↦ hnsm (isStronglyMinimalizingGlobal_iff.mp h (some k)), hnsn,
    fun h ↦ hnsn (forall_isStronglyNormalizingAt_iff_isTerminating.mpr h (some k))⟩
/-- Sharp global witness: `ce6Rel` satisfies `gWCR`, `gCR`, and `gWN`, while failing `gSM` and
`gSN`. -/
@[constructive_zf] theorem ce6_repairs_table2_cr_wn_cell :
    Relation.IsLocallyConfluent ce6Rel ∧ Relation.IsConfluent ce6Rel ∧
      IsWeaklyNormalizing ce6Rel ∧ ¬ IsStronglyMinimalizingGlobal ce6Rel ∧
      ¬ Relation.IsTerminating ce6Rel :=
  ⟨(ce6_properties 0).1.2.1, (ce6_properties 0).1.1,
    (ce6_properties 0).1.2.2.2.2.2.1, (ce6_properties 0).2.2.1, (ce6_properties 0).2.2.2.2⟩

/-- Countable ARS `f_k → f_{k+1}` and `f_k → n_k` on `Bool × ℕ`. -/
def ce7Rel (x y : Bool × ℕ) : Prop :=
  ∃ k : ℕ, x = (false, k) ∧ (y = (false, k + 1) ∨ y = (true, k))
/-- Definitional unfolding of `ce7Rel`. -/
@[constructive_zf] theorem ce7Rel_def : ce7Rel = fun x y : Bool × ℕ ↦
    ∃ k : ℕ, x = (false, k) ∧ (y = (false, k + 1) ∨ y = (true, k)) := by funext x y; rw [ce7Rel]
/-- Characterization of `ce7Rel`. -/
@[simp, grind =, constructive_zf] theorem ce7Rel_iff {x y : Bool × ℕ} :
    ce7Rel x y ↔ ∃ k : ℕ, x = (false, k) ∧ (y = (false, k + 1) ∨ y = (true, k)) := by
  rw [ce7Rel_def]
@[constructive_zf] private lemma ce7_nf (k : ℕ) : Relation.IsNormalForm ce7Rel (true, k) := by
  rw [Relation.isNormalForm_iff]; rintro _ h; rw [ce7Rel_iff] at h; rcases h with ⟨_, h, _⟩
  exact Bool.noConfusion (congrArg Prod.fst h)
@[constructive_zf] private lemma ce7_hf0 : Relation.ReflTransGen ce7Rel (false, 0) (true, 0) :=
  .single (ce7Rel_iff.mpr ⟨0, rfl, .inr rfl⟩)
@[constructive_zf] private lemma ce7_hf1 : Relation.ReflTransGen ce7Rel (false, 0) (true, 1) :=
  .head (ce7Rel_iff.mpr ⟨0, rfl, .inl rfl⟩) (.single (ce7Rel_iff.mpr ⟨1, rfl, .inr rfl⟩))
/-- Refutation of `ce7Rel` as a confluent witness: `ce7Rel` satisfies `gWN`, yet fails `gWCR`,
`gCR`, and `gUN^→`. -/
@[constructive_zf] theorem ce7_not_locallyConfluent_and_not_confluent :
    IsWeaklyNormalizing ce7Rel ∧ ¬ Relation.IsLocallyConfluent ce7Rel ∧
      ¬ Relation.IsConfluent ce7Rel ∧ ¬ HasUniqueNormalFormRed ce7Rel := by
  have hwn : IsWeaklyNormalizing ce7Rel := by
    rw [isWeaklyNormalizing_iff]; rintro ⟨_ | _, k⟩ <;> rw [isWeaklyNormalizingAt_iff]
    exacts [⟨(true, k), .single (ce7Rel_iff.mpr ⟨k, rfl, .inr rfl⟩), ce7_nf k⟩,
      ⟨(true, k), .refl, ce7_nf k⟩]
  have hdisj : ¬ Relation.Joinable ce7Rel (true, 0) (false, 1) := by
    refine not_join_inv (fun z ↦ z = (true, 0)) (fun z ↦ 1 ≤ z.2) ?_ ?_
      (by rintro z rfl h1; exact Nat.not_succ_le_zero 0 h1) rfl (Nat.le_refl 1)
    · rintro _ v rfl h; exact False.elim (ce7_nf 0 v h)
    · rintro _ _ hu h; rw [ce7Rel_iff] at h
      rcases h with ⟨m, rfl, rfl | rfl⟩; exacts [Nat.le_trans hu (Nat.le_succ m), hu]
  have hnwcr : ¬ Relation.IsLocallyConfluent ce7Rel := fun hwcr ↦
    hdisj (Relation.isLocallyConfluent_iff.mp hwcr (false, 0) (true, 0) (false, 1)
      (ce7Rel_iff.mpr ⟨0, rfl, .inr rfl⟩) (ce7Rel_iff.mpr ⟨0, rfl, .inl rfl⟩))
  exact ⟨hwn, hnwcr, fun hcr ↦ hnwcr hcr.isLocallyConfluent, fun hun ↦ Nat.zero_ne_one
    (congrArg Prod.snd (hasUniqueNormalFormRedAt_iff.mp
      (hasUniqueNormalFormRed_iff.mp hun (false, 0))
      (true, 0) (true, 1) (ce7_nf 0) (ce7_nf 1) ce7_hf1 ce7_hf0))⟩
/-- `ce7Rel` also satisfies `gWM` and fails `gNP^→`, `gMP`, `gSM`, and `gSN`. -/
@[constructive_zf] theorem ce7_extra_properties :
    IsWeaklyMinimalizingGlobal ce7Rel ∧ ¬ HasRedNormalFormProp ce7Rel ∧
      ¬ HasMinimalFormProp ce7Rel ∧ ¬ IsStronglyMinimalizingGlobal ce7Rel ∧
      ¬ Relation.IsTerminating ce7Rel := by
  have hwm : IsWeaklyMinimalizingGlobal ce7Rel := by
    rw [isWeaklyMinimalizingGlobal_iff]; intro x
    obtain ⟨y, hy⟩ := isWeaklyNormalizingAt_iff.mp
      (isWeaklyNormalizing_iff.mp ce7_not_locallyConfluent_and_not_confluent.1 x)
    rw [isWeaklyMinimalizing_iff]; exact ⟨y, hy.1, nf_mf hy.2⟩
  have hnsm : ¬ IsStronglyMinimalizing ce7Rel (false, 0) := by
    refine not_sm_step (fun x : Bool × ℕ ↦ x.1 = false) ?_ rfl
    rintro ⟨_ | _, m⟩ hb
    · refine ⟨fun hmf ↦ ?_, (false, m + 1), ce7Rel_iff.mpr ⟨m, rfl, .inl rfl⟩, rfl⟩
      exact Bool.noConfusion (congrArg Prod.fst (isNormalForm_reflTransGen_eq (ce7_nf m)
        (isMinimalForm_iff.mp hmf (true, m) (.single (ce7Rel_iff.mpr ⟨m, rfl, .inr rfl⟩)))))
    · cases hb
  have hnsn : ¬ IsStronglyNormalizingAt ce7Rel (false, 0) := by
    refine not_sn_step (fun x : Bool × ℕ ↦ x.1 = false) ?_ rfl
    rintro ⟨_ | _, m⟩ hb
    · exact ⟨(false, m + 1), ce7Rel_iff.mpr ⟨m, rfl, .inl rfl⟩, rfl⟩
    · cases hb
  exact ⟨hwm,
    fun hnp ↦ Nat.one_ne_zero (congrArg Prod.snd (isNormalForm_reflTransGen_eq (ce7_nf 1)
      (hasRedNormalFormPropAt_iff.mp (hasRedNormalFormProp_iff.mp hnp (false, 0))
        (true, 0) (true, 1) (ce7_nf 0) ce7_hf1 ce7_hf0))),
    fun hmp ↦ Nat.one_ne_zero (congrArg Prod.snd (isNormalForm_reflTransGen_eq (ce7_nf 1)
      (hasMinimalFormPropAt_iff.mp (hasMinimalFormProp_iff.mp hmp (false, 0))
        (true, 1) (true, 0) (nf_mf (ce7_nf 0)) ce7_hf1 ce7_hf0))),
    fun hsm ↦ hnsm (isStronglyMinimalizingGlobal_iff.mp hsm (false, 0)),
    fun hsn ↦ hnsn (forall_isStronglyNormalizingAt_iff_isTerminating.mpr hsn (false, 0))⟩

/-- Symmetric two-element cycle `a ↔ b` on `Bool` (`true = a`, `false = b`). -/
def ce8Rel (x y : Bool) : Prop := (x = true ∧ y = false) ∨ (x = false ∧ y = true)
/-- Definitional unfolding of `ce8Rel`. -/
@[constructive_zf] theorem ce8Rel_def : ce8Rel = fun x y : Bool ↦
    (x = true ∧ y = false) ∨ (x = false ∧ y = true) := by funext x y; rw [ce8Rel]
/-- Characterization of `ce8Rel`. -/
@[simp, grind =, constructive_zf] theorem ce8Rel_iff {x y : Bool} :
    ce8Rel x y ↔ (x = true ∧ y = false) ∨ (x = false ∧ y = true) := by rw [ce8Rel_def]
/-- `ce8Rel` satisfies global `CR`, `WCR`, `MP`, `NP^→`, `UN^→`, `SM`, `WM`, yet fails `WN` and
`SN` everywhere. -/
@[constructive_zf] theorem ce8_properties (x : Bool) :
    (Relation.IsConfluent ce8Rel ∧ Relation.IsLocallyConfluent ce8Rel ∧
      HasMinimalFormProp ce8Rel ∧ HasRedNormalFormProp ce8Rel ∧
      HasUniqueNormalFormRed ce8Rel ∧ IsStronglyMinimalizingGlobal ce8Rel ∧
      IsWeaklyMinimalizingGlobal ce8Rel) ∧
    (¬ IsWeaklyNormalizingAt ce8Rel x ∧ ¬ IsWeaklyNormalizing ce8Rel ∧
      ¬ IsStronglyNormalizingAt ce8Rel x ∧ ¬ Relation.IsTerminating ce8Rel) := by
  have reach : ∀ a b : Bool, Relation.ReflTransGen ce8Rel a b
    | false, false | true, true => .refl | false, true | true, false => .single (by simp)
  have hcr : Relation.IsConfluent ce8Rel := by
    rw [Relation.isConfluent_iff]; exact fun _ b c _ _ ↦ ⟨true, reach b true, reach c true⟩
  have hmf : ∀ z, IsMinimalForm ce8Rel z := fun z ↦ by
    rw [isMinimalForm_iff]; exact fun y _ ↦ reach y z
  have hno_nf : ∀ z, ¬ Relation.IsNormalForm ce8Rel z := fun z hnf ↦ by
    rw [Relation.isNormalForm_iff] at hnf
    cases z with | true => exact hnf false (by simp) | false => exact hnf true (by simp)
  have hnwn : ¬ IsWeaklyNormalizingAt ce8Rel x := by
    rw [isWeaklyNormalizingAt_iff]; rintro ⟨y, _, hynf⟩; exact hno_nf y hynf
  have hnsn : ¬ IsStronglyNormalizingAt ce8Rel x := by
    refine not_sn_step (fun _ : Bool ↦ True) ?_ trivial
    rintro (_ | _) _; exacts [⟨true, by simp, trivial⟩, ⟨false, by simp, trivial⟩]
  exact ⟨⟨hcr, hcr.isLocallyConfluent,
      hasMinimalFormProp_iff.mpr (fun _ ↦ hasMinimalFormPropAt_iff.mpr fun c b _ _ _ ↦ reach c b),
      hasRedNormalFormProp_iff.mpr
        (fun _ ↦ hasRedNormalFormPropAt_iff.mpr fun b _ hb _ _ ↦ False.elim (hno_nf b hb)),
      hasUniqueNormalFormRed_iff.mpr
        (fun _ ↦ hasUniqueNormalFormRedAt_iff.mpr fun b _ hb _ _ _ ↦ False.elim (hno_nf b hb)),
      isStronglyMinimalizingGlobal_iff.mpr (fun z ↦ .minimal (hmf z)),
      isWeaklyMinimalizingGlobal_iff.mpr
        (fun z ↦ isWeaklyMinimalizing_iff.mpr ⟨z, .refl, hmf z⟩)⟩,
    hnwn, fun h ↦ hnwn (isWeaklyNormalizing_iff.mp h x), hnsn,
    fun h ↦ hnsn (forall_isStronglyNormalizingAt_iff_isTerminating.mpr h x)⟩

/-- Three-element ARS `c ← a ↔ b` (`0 = a`, `1 = b`, `2 = c`) on `Fin 3`. -/
def ce11Rel (x y : Fin 3) : Prop := (x = 0 ∧ (y = 1 ∨ y = 2)) ∨ (x = 1 ∧ y = 0)
/-- Definitional unfolding of `ce11Rel`. -/
@[constructive_zf] theorem ce11Rel_def : ce11Rel = fun x y : Fin 3 ↦
    (x = 0 ∧ (y = 1 ∨ y = 2)) ∨ (x = 1 ∧ y = 0) := by funext x y; rw [ce11Rel]
/-- Characterization of `ce11Rel`. -/
@[simp, grind =, constructive_zf] theorem ce11Rel_iff {x y : Fin 3} :
    ce11Rel x y ↔ (x = 0 ∧ (y = 1 ∨ y = 2)) ∨ (x = 1 ∧ y = 0) := by rw [ce11Rel_def]
/-- `ce11Rel` satisfies global `CR`, `WCR`, `MP`, `NP^→`, `UN^→`, `WN`, `WM`, yet at `0` fails
`SM` and `SN` (and hence global `SM` and `SN`). -/
@[constructive_zf] theorem ce11_properties :
    (Relation.IsConfluent ce11Rel ∧ Relation.IsLocallyConfluent ce11Rel ∧
      HasMinimalFormProp ce11Rel ∧ HasRedNormalFormProp ce11Rel ∧
      HasUniqueNormalFormRed ce11Rel ∧ IsWeaklyNormalizing ce11Rel ∧
      IsWeaklyMinimalizingGlobal ce11Rel) ∧
    (¬ IsStronglyMinimalizing ce11Rel 0 ∧ ¬ IsStronglyMinimalizingGlobal ce11Rel ∧
      ¬ IsStronglyNormalizingAt ce11Rel 0 ∧ ¬ Relation.IsTerminating ce11Rel) := by
  have nf2 : Relation.IsNormalForm ce11Rel 2 := by
    rw [Relation.isNormalForm_iff]; simp only [ce11Rel_iff]; decide
  have h02 : Relation.ReflTransGen ce11Rel 0 2 := .single (by simp)
  have h12 : Relation.ReflTransGen ce11Rel 1 2 := .head (by simp) h02
  have hnsm : ¬ IsStronglyMinimalizing ce11Rel 0 := by
    refine not_sm_step (fun x : Fin 3 ↦ x = 0 ∨ x = 1) ?_ (.inl rfl)
    rintro x (rfl | rfl)
    · exact ⟨fun hm ↦ (by decide : (2 : Fin 3) ≠ 0)
        (isNormalForm_reflTransGen_eq nf2 (isMinimalForm_iff.mp hm 2 h02)), 1, by simp, .inr rfl⟩
    · exact ⟨fun hm ↦ (by decide : (2 : Fin 3) ≠ 1)
        (isNormalForm_reflTransGen_eq nf2 (isMinimalForm_iff.mp hm 2 h12)), 0, by simp, .inl rfl⟩
  have hnsn : ¬ IsStronglyNormalizingAt ce11Rel 0 := by
    refine not_sn_step (fun x : Fin 3 ↦ x = 0 ∨ x = 1) ?_ (.inl rfl)
    rintro x (rfl | rfl); exacts [⟨1, by simp, .inr rfl⟩, ⟨0, by simp, .inl rfl⟩]
  exact ⟨sink_props 2 nf2 (fin3_cases h02 h12 .refl), hnsm,
    fun h ↦ hnsm (isStronglyMinimalizingGlobal_iff.mp h 0), hnsn,
    fun h ↦ hnsn (forall_isStronglyNormalizingAt_iff_isTerminating.mpr h 0)⟩
/-- Local profile of `ce11Rel` at `0` (`a`): holds `CR`, `WCR`, `MP`, `NP^→`, `UN^→`, `WN`, `WM`,
while failing `SM` and `SN`. -/
@[constructive_zf] theorem ce11_local_at_zero :
    IsConfluentAt ce11Rel 0 ∧ IsLocallyConfluentAt ce11Rel 0 ∧ HasMinimalFormPropAt ce11Rel 0 ∧
      HasRedNormalFormPropAt ce11Rel 0 ∧ HasUniqueNormalFormRedAt ce11Rel 0 ∧
      IsWeaklyNormalizingAt ce11Rel 0 ∧ IsWeaklyMinimalizing ce11Rel 0 ∧
      ¬ IsStronglyMinimalizing ce11Rel 0 ∧ ¬ IsStronglyNormalizingAt ce11Rel 0 := by
  rcases ce11_properties with ⟨⟨cr, wcr, mp, np, un, wn, wm⟩, nsm, _, nsn, _⟩
  rcases local_of_global 0 ⟨cr, wcr, mp, np, un, wm⟩ with ⟨cr0, wcr0, mp0, np0, un0, wm0⟩
  exact ⟨cr0, wcr0, mp0, np0, un0, isWeaklyNormalizing_iff.mp wn 0, wm0, nsm, nsn⟩

/-- Summary covering all sixteen local counterexample cells across the confluence-hierarchy rows
`UN^→`, `NP^→`, `MP`, and `CR`. -/
@[constructive_zf] theorem table1_counterexamples :
    ((IsLocallyConfluentAt ce4Rel 0 ∧ HasUniqueNormalFormRedAt ce4Rel 0 ∧
        IsWeaklyMinimalizing ce4Rel 0 ∧ ¬ IsConfluentAt ce4Rel 0) ∧
      (IsLocallyConfluentAt ce11Rel 0 ∧ HasUniqueNormalFormRedAt ce11Rel 0 ∧
        IsWeaklyMinimalizing ce11Rel 0 ∧ ¬ IsStronglyNormalizingAt ce11Rel 0) ∧
      (IsLocallyConfluentAt ce4Rel 0 ∧ HasUniqueNormalFormRedAt ce4Rel 0 ∧
        IsWeaklyNormalizingAt ce4Rel 0 ∧ ¬ IsConfluentAt ce4Rel 0) ∧
      (IsLocallyConfluentAt ce6Rel (some 0) ∧ HasUniqueNormalFormRedAt ce6Rel (some 0) ∧
        IsWeaklyNormalizingAt ce6Rel (some 0) ∧ ¬ IsStronglyNormalizingAt ce6Rel (some 0)) ∧
      (IsLocallyConfluentAt ce8Rel true ∧ HasUniqueNormalFormRedAt ce8Rel true ∧
        IsStronglyMinimalizing ce8Rel true ∧ ¬ IsStronglyNormalizingAt ce8Rel true) ∧
      (IsLocallyConfluentAt ce4Rel 0 ∧ HasUniqueNormalFormRedAt ce4Rel 0 ∧
        IsStronglyMinimalizing ce4Rel 0 ∧ IsWeaklyNormalizingAt ce4Rel 0 ∧
        ¬ IsStronglyNormalizingAt ce4Rel 0)) ∧
    ((IsLocallyConfluentAt ce3Rel 1 ∧ HasRedNormalFormPropAt ce3Rel 1 ∧
        IsWeaklyMinimalizing ce3Rel 1 ∧ ¬ IsConfluentAt ce3Rel 1) ∧
      (IsLocallyConfluentAt ce8Rel true ∧ HasRedNormalFormPropAt ce8Rel true ∧
        IsWeaklyMinimalizing ce8Rel true ∧ ¬ IsStronglyNormalizingAt ce8Rel true) ∧
      (IsLocallyConfluentAt ce6Rel (some 0) ∧ HasRedNormalFormPropAt ce6Rel (some 0) ∧
        IsWeaklyNormalizingAt ce6Rel (some 0) ∧ ¬ IsStronglyNormalizingAt ce6Rel (some 0)) ∧
      (IsLocallyConfluentAt ce8Rel true ∧ HasRedNormalFormPropAt ce8Rel true ∧
        IsStronglyMinimalizing ce8Rel true ∧ ¬ IsStronglyNormalizingAt ce8Rel true)) ∧
    ((IsLocallyConfluentAt ce8Rel true ∧ HasMinimalFormPropAt ce8Rel true ∧
        IsWeaklyMinimalizing ce8Rel true ∧ ¬ IsStronglyNormalizingAt ce8Rel true) ∧
      (IsLocallyConfluentAt ce6Rel (some 0) ∧ HasMinimalFormPropAt ce6Rel (some 0) ∧
        IsWeaklyNormalizingAt ce6Rel (some 0) ∧ ¬ IsStronglyNormalizingAt ce6Rel (some 0)) ∧
      (IsLocallyConfluentAt ce8Rel true ∧ HasMinimalFormPropAt ce8Rel true ∧
        IsStronglyMinimalizing ce8Rel true ∧ ¬ IsStronglyNormalizingAt ce8Rel true)) ∧
    ((IsLocallyConfluentAt ce8Rel true ∧ IsConfluentAt ce8Rel true ∧
        IsWeaklyMinimalizing ce8Rel true ∧ ¬ IsStronglyNormalizingAt ce8Rel true) ∧
      (IsLocallyConfluentAt ce6Rel (some 0) ∧ IsConfluentAt ce6Rel (some 0) ∧
        IsWeaklyNormalizingAt ce6Rel (some 0) ∧ ¬ IsStronglyNormalizingAt ce6Rel (some 0)) ∧
      (IsLocallyConfluentAt ce8Rel true ∧ IsConfluentAt ce8Rel true ∧
        IsStronglyMinimalizing ce8Rel true ∧ ¬ IsStronglyNormalizingAt ce8Rel true)) := by
  rcases ce6_properties 0 with ⟨⟨cr6, wcr6, mp6, np6, un6, wn6, wm6⟩, _, _, nsn6, _⟩
  rcases local_of_global (some 0) ⟨cr6, wcr6, mp6, np6, un6, wm6⟩ with
    ⟨cr6', wcr6', mp6', np6', un6', _⟩
  rcases ce8_properties true with ⟨⟨cr8, wcr8, mp8, np8, un8, sm8, wm8⟩, _, _, nsn8, _⟩
  rcases local_of_global true ⟨cr8, wcr8, mp8, np8, un8, wm8⟩ with
    ⟨cr8', wcr8', mp8', np8', un8', wm8'⟩
  rcases ce11_local_at_zero with ⟨_, wcr11, _, _, un11, _, wm11, _, nsn11⟩
  have ⟨wcr4, un4, sm4, wn4, wm4, ncr4, _, _, nsn4, _⟩ := ce4_properties
  have wn6' := isWeaklyNormalizing_iff.mp wn6 (some 0)
  have sm8' := isStronglyMinimalizingGlobal_iff.mp sm8 true
  exact ⟨⟨⟨wcr4, un4, wm4, ncr4⟩, ⟨wcr11, un11, wm11, nsn11⟩, ⟨wcr4, un4, wn4, ncr4⟩,
      ⟨wcr6', un6', wn6', nsn6⟩, ⟨wcr8', un8', sm8', nsn8⟩, ⟨wcr4, un4, sm4, wn4, nsn4⟩⟩,
    ⟨⟨isLocallyConfluent_iff_forall_at.mp ce3_properties.1 1,
        hasRedNormalFormProp_iff.mp ce3_properties.2.1 1,
        isWeaklyMinimalizingGlobal_iff.mp ce3_properties.2.2.2.1 1, ce3_properties.2.2.2.2.2.1⟩,
      ⟨wcr8', np8', wm8', nsn8⟩, ⟨wcr6', np6', wn6', nsn6⟩, ⟨wcr8', np8', sm8', nsn8⟩⟩,
    ⟨⟨wcr8', mp8', wm8', nsn8⟩, ⟨wcr6', mp6', wn6', nsn6⟩, ⟨wcr8', mp8', sm8', nsn8⟩⟩,
    ⟨⟨wcr8', cr8', wm8', nsn8⟩, ⟨wcr6', cr6', wn6', nsn6⟩, ⟨wcr8', cr8', sm8', nsn8⟩⟩⟩

/-- Summary covering all fourteen global counterexample cells across the confluence-hierarchy rows
`gUN^→`, `gNP^→`, `gMP`, and `gCR`, using `ce6Rel` for the repaired `(gCR, gWN)` termination cell.
-/
@[constructive_zf] theorem table2_counterexamples :
    ((Relation.IsLocallyConfluent ce2Rel ∧ HasUniqueNormalFormRed ce2Rel ∧
        IsWeaklyMinimalizingGlobal ce2Rel ∧ ¬ Relation.IsConfluent ce2Rel) ∧
      (Relation.IsLocallyConfluent ce8Rel ∧ HasUniqueNormalFormRed ce8Rel ∧
        IsWeaklyMinimalizingGlobal ce8Rel ∧ ¬ Relation.IsTerminating ce8Rel) ∧
      (Relation.IsLocallyConfluent ce6Rel ∧ HasUniqueNormalFormRed ce6Rel ∧
        IsWeaklyNormalizing ce6Rel ∧ ¬ Relation.IsTerminating ce6Rel) ∧
      (Relation.IsLocallyConfluent ce8Rel ∧ HasUniqueNormalFormRed ce8Rel ∧
        IsStronglyMinimalizingGlobal ce8Rel ∧ ¬ Relation.IsTerminating ce8Rel)) ∧
    ((Relation.IsLocallyConfluent ce3Rel ∧ HasRedNormalFormProp ce3Rel ∧
        IsWeaklyMinimalizingGlobal ce3Rel ∧ ¬ Relation.IsConfluent ce3Rel) ∧
      (Relation.IsLocallyConfluent ce8Rel ∧ HasRedNormalFormProp ce8Rel ∧
        IsWeaklyMinimalizingGlobal ce8Rel ∧ ¬ Relation.IsTerminating ce8Rel) ∧
      (Relation.IsLocallyConfluent ce6Rel ∧ HasRedNormalFormProp ce6Rel ∧
        IsWeaklyNormalizing ce6Rel ∧ ¬ Relation.IsTerminating ce6Rel) ∧
      (Relation.IsLocallyConfluent ce8Rel ∧ HasRedNormalFormProp ce8Rel ∧
        IsStronglyMinimalizingGlobal ce8Rel ∧ ¬ Relation.IsTerminating ce8Rel)) ∧
    ((Relation.IsLocallyConfluent ce8Rel ∧ HasMinimalFormProp ce8Rel ∧
        IsWeaklyMinimalizingGlobal ce8Rel ∧ ¬ Relation.IsTerminating ce8Rel) ∧
      (Relation.IsLocallyConfluent ce6Rel ∧ HasMinimalFormProp ce6Rel ∧
        IsWeaklyNormalizing ce6Rel ∧ ¬ Relation.IsTerminating ce6Rel) ∧
      (Relation.IsLocallyConfluent ce8Rel ∧ HasMinimalFormProp ce8Rel ∧
        IsStronglyMinimalizingGlobal ce8Rel ∧ ¬ Relation.IsTerminating ce8Rel)) ∧
    ((Relation.IsLocallyConfluent ce8Rel ∧ Relation.IsConfluent ce8Rel ∧
        IsWeaklyMinimalizingGlobal ce8Rel ∧ ¬ Relation.IsTerminating ce8Rel) ∧
      (Relation.IsLocallyConfluent ce6Rel ∧ Relation.IsConfluent ce6Rel ∧
        IsWeaklyNormalizing ce6Rel ∧ ¬ Relation.IsTerminating ce6Rel) ∧
      (Relation.IsLocallyConfluent ce8Rel ∧ Relation.IsConfluent ce8Rel ∧
        IsStronglyMinimalizingGlobal ce8Rel ∧ ¬ Relation.IsTerminating ce8Rel)) := by
  rcases ce6_properties 0 with ⟨⟨cr6, wcr6, mp6, np6, un6, wn6, _⟩, ⟨_, _, _, nsn6⟩⟩
  rcases ce8_properties true with ⟨⟨cr8, wcr8, mp8, np8, un8, sm8, wm8⟩, ⟨_, _, _, nsn8⟩⟩
  exact ⟨⟨⟨ce2_properties.1, ce2_properties.2.1, ce2_properties.2.2.1, ce2_properties.2.2.2.1⟩,
      ⟨wcr8, un8, wm8, nsn8⟩, ⟨wcr6, un6, wn6, nsn6⟩, ⟨wcr8, un8, sm8, nsn8⟩⟩,
    ⟨⟨ce3_properties.1, ce3_properties.2.1, ce3_properties.2.2.2.1,
        ce3_properties.2.2.2.2.2.2.1⟩,
      ⟨wcr8, np8, wm8, nsn8⟩, ⟨wcr6, np6, wn6, nsn6⟩, ⟨wcr8, np8, sm8, nsn8⟩⟩,
    ⟨⟨wcr8, mp8, wm8, nsn8⟩, ⟨wcr6, mp6, wn6, nsn6⟩, ⟨wcr8, mp8, sm8, nsn8⟩⟩,
    ⟨⟨wcr8, cr8, wm8, nsn8⟩, ⟨wcr6, cr6, wn6, nsn6⟩, ⟨wcr8, cr8, sm8, nsn8⟩⟩⟩

end Papers.arxiv_2603_10936
