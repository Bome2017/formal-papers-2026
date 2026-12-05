module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Qiang Chen, Quan-Hui Yang, "On a
   problem of Erdős and Nathanson related to minimal asymptotic bases of order $h$",
   arXiv:2609.08706, https://arxiv.org/abs/2609.08706. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08706.CounterexampleStages

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stage Specifications and Prefix Invariants for the Literal Lemma 1 Counterexample

Proves `StageEntrySpec r` (`stageEntry_spec`) capturing all size, coprimality, lacunarity,
modular, `preB`, and `midB` properties of `stageEntry r`, together with exact membership and
prefix stabilization properties of `(stageState r).allB`, supporting the counterexample
refuting literal Lemma 1 of `arXiv:2609.08706`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_08706.StageEntrySpec`, `Papers.arxiv_2609_08706.stageEntry_spec`.
* `Papers.arxiv_2609_08706.stageState_allB_eq_append`,
  `Papers.arxiv_2609_08706.stageState_entries_eq_map`,
  `Papers.arxiv_2609_08706.mem_stageState_allB_iff`,
  `Papers.arxiv_2609_08706.stageState_allB_length_ge`,
  `Papers.arxiv_2609_08706.stageState_allB_prefix`,
  `Papers.arxiv_2609_08706.stageEntry_U_le_next_T`,
  `Papers.arxiv_2609_08706.stageEntry_U_lt_next_T`,
  `Papers.arxiv_2609_08706.stageEntry_Q_sq_le_next_T`,
  `Papers.arxiv_2609_08706.stageEntry_U_le_T_of_lt`.

## Source correspondence

Supports `Papers.arxiv_2609_08706.exists_counterexample_erdos_nathanson`
(`Chenyang20260908.tex:122–169`, `arXiv:2609.08706`).

## Formalization Notes

See `README.md#formalization-notes` for the cofinality omission in Lemma 1 (`line 149`).
-/

@[expose] public section

namespace Papers.arxiv_2609_08706

/-! ### 1. Arithmetic and Modular Helpers -/

section Helpers

private lemma crt_mod_of_dvd {Q x y m : ℕ} (hm : m ∣ Q) (hxy : x % Q = y % Q) :
    x % m = y % m := by
  rw [← Nat.mod_mod_of_dvd x hm, hxy, Nat.mod_mod_of_dvd y hm]

private lemma le_of_four_mul_lt {a x : ℕ} (h : 4 * a < x) : a ≤ x := by omega

private lemma mod_sub_132_39 {c : ℕ} (hc : 132 ≤ c) (hm : c % 39 = 30) :
    (c - 132) % 39 = 15 := by
  have hd := Nat.div_add_mod c 39
  rw [hm] at hd
  have hq : 3 ≤ c / 39 := by omega
  rw [show c - 132 = 39 * (c / 39 - 3) + 15 by omega,
    Nat.mul_add_mod, Nat.mod_eq_of_lt (by decide)]

private lemma mod_sub_132_48001 {c : ℕ} (hc : 132 ≤ c) (hm : c % 48001 = 39851) :
    (c - 132) % 48001 = 39719 := by
  have hd := Nat.div_add_mod c 48001
  rw [hm] at hd
  rw [show c - 132 = 48001 * (c / 48001) + 39719 by omega,
    Nat.mul_add_mod, Nat.mod_eq_of_lt (by decide)]

private lemma mod_sub_132_R {c S : ℕ} (hS : 100 ≤ S) (hc : 132 ≤ c)
    (hm : c % (48 * S + 1) = 40 * S + 1) :
    (c - 132) % (48 * S + 1) = 40 * S - 131 := by
  have hd := Nat.div_add_mod c (48 * S + 1)
  rw [hm] at hd
  rw [show c - 132 = (48 * S + 1) * (c / (48 * S + 1)) + (40 * S - 131) by omega,
    Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

private lemma mod_sub_132_R_lt {c S : ℕ} (hc : 132 ≤ c)
    (hm : c % (48 * S + 1) = 132) :
    (c - 132) % (48 * S + 1) = 0 := by
  have hd := Nat.div_add_mod c (48 * S + 1)
  rw [hm] at hd
  rw [show c - 132 = (48 * S + 1) * (c / (48 * S + 1)) by omega, Nat.mul_mod_right]

private lemma mem_appendMidCond4List_mod {Q : ℕ} {crtFn : ℕ → ℕ} (hQ : 0 < Q)
    {ps : List (ℕ × ℕ)} {prev U x : ℕ} (hx : x ∈ (appendMidCond4List Q crtFn ps prev U).1) :
    ∃ q ∈ ps, x % Q = crtFn q.1 % Q ∨ x % Q = crtFn q.2 % Q := by
  induction ps generalizing prev with
  | nil =>
    change x ∈ ([] : List ℕ) at hx
    simp at hx
  | cons p rest ih =>
    rcases p with ⟨r1, r2⟩
    let g1 := shiftAbove (max (5 * prev) U) Q (crtFn r1)
    let g2 := shiftAbove (4 * g1 + 1) Q (crtFn r2)
    change x ∈ g1 :: g2 :: (appendMidCond4List Q crtFn rest g2 U).1 at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨(r1, r2), List.mem_cons_self, Or.inl (shiftAbove_mod hQ)⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨(r1, r2), List.mem_cons_self, Or.inr (shiftAbove_mod hQ)⟩
      · obtain ⟨q, hq, hqm⟩ := ih hx
        exact ⟨q, List.mem_cons_of_mem _ hq, hqm⟩

private lemma mem_appendMidSingleList_mod {Q : ℕ} {crtFn : ℕ → ℕ} (hQ : 0 < Q)
    {xs : List ℕ} {prev x : ℕ} (hx : x ∈ (appendMidSingleList Q crtFn xs prev).1) :
    ∃ a ∈ xs, x % Q = crtFn a % Q := by
  induction xs generalizing prev with
  | nil =>
    change x ∈ ([] : List ℕ) at hx
    simp at hx
  | cons a rest ih =>
    let g := shiftAbove (5 * prev) Q (crtFn a)
    change x ∈ g :: (appendMidSingleList Q crtFn rest g).1 at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨a, List.mem_cons_self, shiftAbove_mod hQ⟩
    · obtain ⟨b, hb, hbm⟩ := ih hx
      exact ⟨b, List.mem_cons_of_mem _ hb, hbm⟩

private lemma list_getLast?_append_of_ne_nil {α : Type*} (l₁ l₂ : List α) (h₂ : l₂ ≠ []) :
    (l₁ ++ l₂).getLast? = l₂.getLast? :=
  List.getLast?_append_of_ne_nil l₁ h₂

end Helpers

/-! ### 2. Full Stage Entry Specification -/

section StageSpec

/-- Full specification of stage `r` (`stageEntry r`). -/
structure StageEntrySpec (r : ℕ) : Prop where
  T_1000 : 1000 ≤ (stageEntry r).T
  T_two20 : 2 ^ 20 ≤ (stageEntry r).T
  T_Uprev : 100 * (stageState r).Uprev ≤ (stageEntry r).T
  T_lastB : 100 * (stageState r).lastB ≤ (stageEntry r).T
  T_Qprev_sq : (1000 * (stageState r).Qprev) ^ 2 ≤ (stageEntry r).T
  S_100 : 100 ≤ (stageEntry r).S
  S_100T : 100 * (stageEntry r).T ≤ (stageEntry r).S
  R_eq : (stageEntry r).R = 48 * (stageEntry r).S + 1
  R_pos : 0 < (stageEntry r).R
  Q_eq : (stageEntry r).Q = (stageState r).Qprev * (stageEntry r).R
  Q_pos : 0 < (stageEntry r).Q
  U_two20 : 2 ^ 20 ≤ (stageEntry r).U
  U_Q_sq : (1000 * (stageEntry r).Q) ^ 2 ≤ (stageEntry r).U
  T_le_U : (stageEntry r).T ≤ (stageEntry r).U
  cStar_ge : 100 * (stageEntry r).U + 132 ≤ (stageEntry r).cStar
  cStar_eq : (stageEntry r).cStar = (stageEntry r).g2 + 132
  g2_ge_U : 100 * (stageEntry r).U ≤ (stageEntry r).g2
  cStar_mod39 : (stageEntry r).cStar % 39 = 30
  cStar_mod48 : (stageEntry r).cStar % 48001 = 39851
  cStar_modR : (stageEntry r).cStar % (stageEntry r).R = 40 * (stageEntry r).S + 1
  cStar_modR_lt : ∀ j < r, (stageEntry r).cStar % (stageEntry j).R = 132
  g2_mod39 : (stageEntry r).g2 % 39 = 15
  g2_mod48 : (stageEntry r).g2 % 48001 = 39719
  g2_modR : (stageEntry r).g2 % (stageEntry r).R = 40 * (stageEntry r).S - 131
  g2_modR_lt : ∀ j < r, (stageEntry r).g2 % (stageEntry j).R = 0
  bStar_ge : 5 * (stageEntry r).cStar ≤ (stageEntry r).bStar
  bStar_mod39 : (stageEntry r).bStar % 39 = 6
  bStar_mod48 : (stageEntry r).bStar % 48001 = 32151
  bStar_modR : (stageEntry r).bStar % (stageEntry r).R = 32 * (stageEntry r).S + 1
  bStar_modR_lt : ∀ j < r, (stageEntry r).bStar % (stageEntry j).R = 0
  seg_nonempty : stageBBlock r ≠ [] ∧ (stageEntry r).preB ≠ [] ∧ (stageEntry r).midB ≠ []
  seg_bounds : ∀ x ∈ stageBBlock r,
    (stageEntry r).T ≤ x ∧ x ≤ (stageState (r + 1)).lastB
  seg_chain : List.IsChain (fun a b ↦ 4 * a < b) (stageBBlock r)
  preB_props : ∀ x ∈ (stageEntry r).preB,
    4 * (stageEntry r).T < x ∧ 100 * x ≤ (stageEntry r).U ∧ isBaseRG x ∧
      ((isFixRG x ∧ ∀ j ≤ r, isStageRG_R (stageEntry j).S x ∨
          x % (stageEntry j).R = 6 * (stageEntry j).S + 17) ∨
       (x % 48001 = 6017 ∧ ∀ j ≤ r, isStageRG_R (stageEntry j).S x))
  preB_find : ∀ g : ℕ, isBaseRG g →
    ((isFixRG g ∧ ∀ j ≤ r, isStageRG_R (stageEntry j).S g ∨
        g % (stageEntry j).R = 6 * (stageEntry j).S + 17) ∨
     (g % 48001 = 6017 ∧ ∀ j ≤ r, isStageRG_R (stageEntry j).S g)) →
    ∃ sub : List ℕ, sub.length = 2 * (r + 10) ∧
      (∀ x ∈ sub, x ∈ (stageEntry r).preB ∧ 4 * (stageEntry r).T < x ∧
        100 * x ≤ (stageEntry r).U ∧ x % (stageEntry r).Q = g % (stageEntry r).Q) ∧
      List.IsChain (fun a b ↦ 4 * a < b) sub
  midB_props : ∀ x ∈ (stageEntry r).midB,
    4 * (stageEntry r).bStar < x ∧ isBaseRG x ∧
      ((x % 48001 = 0 ∧ ∀ j ≤ r, x % (stageEntry j).R = 0) ∨
       (∃ a ≤ r, x % 48001 = 40000 ∧
         x % (stageEntry a).R = 40 * (stageEntry a).S ∧
         ∀ j ≤ r, j ≠ a → x % (stageEntry j).R = 0))
  midB_cond4 : ∀ b : ℕ, (isBaseRG b ∨ b % 39 = 15) →
    ∃ g₁ ∈ (stageEntry r).midB, ∃ g₂ ∈ (stageEntry r).midB,
      4 * g₁ < g₂ ∧ g₂ ≤ 4 * g₁ + 1 + (stageEntry r).Q ∧
      isBaseRG g₁ ∧ isBaseRG g₂ ∧ (b + g₁ + g₂) % 39 = 29 ∧
      g₁ % 48001 = 0 ∧ g₂ % 48001 = 0 ∧
      ∀ j ≤ r, g₁ % (stageEntry j).R = 0 ∧ g₂ % (stageEntry j).R = 0
  midB_cond3 : ∀ c : ℕ, isBaseCRes c →
    ∃ g ∈ (stageEntry r).midB, isBaseRG g ∧ (2 * g + c) % 39 = 29 ∧
      g % 48001 = 0 ∧ ∀ j ≤ r, g % (stageEntry j).R = 0
  midB_gw : ∀ j ≤ r,
    ∃ g ∈ (stageEntry r).midB, g % 39 = 0 ∧ g % 48001 = 40000 ∧
      g % (stageEntry j).R = 40 * (stageEntry j).S ∧
      ∀ k ≤ r, k ≠ j → g % (stageEntry k).R = 0

private lemma stageEntry_R_dvd_Q (r : ℕ) :
    39 ∣ (stageEntry r).Q ∧ 48001 ∣ (stageEntry r).Q ∧
      (stageEntry r).R ∣ (stageEntry r).Q ∧
      ∀ j < r, (stageEntry j).R ∣ (stageEntry r).Q := by
  have hd := stageModQ_dvd r
  exact ⟨hd.1, hd.2.1, hd.2.2 r le_rfl, fun j hj ↦ hd.2.2 j (le_of_lt hj)⟩

private lemma stageEntry_pre_valid_0 (r : ℕ) :
    let st := stageState r
    let T := max 1000 (max (100 * st.lastB) (max (100 * st.Uprev) (max (2 ^ 20)
      ((1000 * st.Qprev) ^ 2))))
    let S := max 100 (100 * T) * (13 * 48001 * st.Pprod)
    let R := 48 * S + 1
    let Q := st.Qprev * R
    ((List.range Q).filter (stageValidPre st S R)) ≠ [] := by
  have ih := stageStateInv r
  let st := stageState r
  let T := max 1000 (max (100 * st.lastB) (max (100 * st.Uprev) (max (2 ^ 20)
    ((1000 * st.Qprev) ^ 2))))
  let S := max 100 (100 * T) * (13 * 48001 * st.Pprod)
  let R := 48 * S + 1
  let Q := st.Qprev * R
  have hQprev_prod : st.Qprev = 39 * 48001 * (st.entries.map StageEntry.R).prod :=
    ih.Qprev_eq.trans (congrArg (39 * 48001 * ·) ih.Pprod_eq)
  have hS_dvd : 13 * 48001 * st.Pprod ∣ S := dvd_mul_left _ _
  have hQr : st.Qprev.Coprime R := by
    rw [ih.Qprev_eq]
    exact (coprime_stageR_base hS_dvd).symm
  let g0 := stageCRT st.entries R 0 0 (fun _ ↦ 0)
  have hg0 := stageCRT_spec hQprev_prod ih.co (by omega : 0 < R) hQr 0 0 (fun _ ↦ 0)
  have hg0_valid : stageValidPre st S R g0 = true := by
    rw [show st = stageState r from rfl, stageValidPre_iff]
    refine ⟨isBaseRG_of_modEq hg0.2.1 (by rw [isBaseRG_iff]; simp),
      Or.inl ⟨isFixRG_of_modEq hg0.2.2.1 (by rw [isFixRG_iff]; simp), fun j hj ↦ ?_, ?_⟩⟩
    · left
      have hmod := hg0.2.2.2.1 j (ih.len.symm ▸ hj)
      rw [ih.entries_eq j hj] at hmod
      exact isStageRG_R_of_modEq ((ih.entry_S j hj).1 ▸ hmod) (by rw [isStageRG_R_iff]; simp)
    · exact Or.inl (isStageRG_R_of_modEq hg0.2.2.2.2 (by rw [isStageRG_R_iff]; simp))
  exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr hg0.1, hg0_valid⟩)

private structure StageSpecRaw (r : ℕ) (e : StageEntry) : Prop where
  T_1000 : 1000 ≤ e.T
  T_two20 : 2 ^ 20 ≤ e.T
  T_Uprev : 100 * (stageState r).Uprev ≤ e.T
  T_lastB : 100 * (stageState r).lastB ≤ e.T
  T_Qprev_sq : (1000 * (stageState r).Qprev) ^ 2 ≤ e.T
  S_100 : 100 ≤ e.S
  S_100T : 100 * e.T ≤ e.S
  R_eq : e.R = 48 * e.S + 1
  R_pos : 0 < e.R
  Q_eq : e.Q = (stageState r).Qprev * e.R
  Q_pos : 0 < e.Q
  U_two20 : 2 ^ 20 ≤ e.U
  U_Q_sq : (1000 * e.Q) ^ 2 ≤ e.U
  T_le_U : e.T ≤ e.U
  cStar_ge : 100 * e.U + 132 ≤ e.cStar
  cStar_eq : e.cStar = e.g2 + 132
  g2_ge_U : 100 * e.U ≤ e.g2
  cStar_mod39 : e.cStar % 39 = 30
  cStar_mod48 : e.cStar % 48001 = 39851
  cStar_modR : e.cStar % e.R = 40 * e.S + 1
  cStar_modR_lt : ∀ j < r, e.cStar % (stageEntry j).R = 132
  g2_mod39 : e.g2 % 39 = 15
  g2_mod48 : e.g2 % 48001 = 39719
  g2_modR : e.g2 % e.R = 40 * e.S - 131
  g2_modR_lt : ∀ j < r, e.g2 % (stageEntry j).R = 0
  bStar_ge : 5 * e.cStar ≤ e.bStar
  bStar_mod39 : e.bStar % 39 = 6
  bStar_mod48 : e.bStar % 48001 = 32151
  bStar_modR : e.bStar % e.R = 32 * e.S + 1
  bStar_modR_lt : ∀ j < r, e.bStar % (stageEntry j).R = 0
  pre_ne : e.preB ≠ []
  mid_ne : e.midB ≠ []
  seg_chain : List.IsChain (fun a b ↦ 4 * a < b) (e.preB ++ [e.g2, e.bStar] ++ e.midB)
  preB_props : ∀ x ∈ e.preB,
    4 * e.T < x ∧ 100 * x ≤ e.U ∧ isBaseRG x ∧
      ((isFixRG x ∧ (∀ j < r, isStageRG_R (stageEntry j).S x ∨
          x % (stageEntry j).R = 6 * (stageEntry j).S + 17) ∧
          (isStageRG_R e.S x ∨ x % e.R = 6 * e.S + 17)) ∨
       (x % 48001 = 6017 ∧ (∀ j < r, isStageRG_R (stageEntry j).S x) ∧
          isStageRG_R e.S x))
  preB_find : ∀ g : ℕ, isBaseRG g →
    ((isFixRG g ∧ (∀ j < r, isStageRG_R (stageEntry j).S g ∨
        g % (stageEntry j).R = 6 * (stageEntry j).S + 17) ∧
        (isStageRG_R e.S g ∨ g % e.R = 6 * e.S + 17)) ∨
     (g % 48001 = 6017 ∧ (∀ j < r, isStageRG_R (stageEntry j).S g) ∧
        isStageRG_R e.S g)) →
    ∃ sub : List ℕ, sub.length = 2 * (r + 10) ∧
      (∀ x ∈ sub, x ∈ e.preB ∧ 4 * e.T < x ∧
        100 * x ≤ e.U ∧ x % e.Q = g % e.Q) ∧
      List.IsChain (fun a b ↦ 4 * a < b) sub
  midB_props : ∀ x ∈ e.midB,
    4 * e.bStar < x ∧ isBaseRG x ∧
      ((x % 48001 = 0 ∧ (∀ j < r, x % (stageEntry j).R = 0) ∧ x % e.R = 0) ∨
       (∃ a ≤ r, x % 48001 = 40000 ∧
         (a < r → x % (stageEntry a).R = 40 * (stageEntry a).S) ∧
         (a = r → x % e.R = 40 * e.S) ∧
         (∀ j < r, j ≠ a → x % (stageEntry j).R = 0) ∧
         (a ≠ r → x % e.R = 0)))
  midB_cond4 : ∀ b : ℕ, (isBaseRG b ∨ b % 39 = 15) →
    ∃ g₁ ∈ e.midB, ∃ g₂ ∈ e.midB,
      4 * g₁ < g₂ ∧ g₂ ≤ 4 * g₁ + 1 + e.Q ∧
      isBaseRG g₁ ∧ isBaseRG g₂ ∧ (b + g₁ + g₂) % 39 = 29 ∧
      g₁ % 48001 = 0 ∧ g₂ % 48001 = 0 ∧
      (∀ j < r, g₁ % (stageEntry j).R = 0 ∧ g₂ % (stageEntry j).R = 0) ∧
      g₁ % e.R = 0 ∧ g₂ % e.R = 0
  midB_cond3 : ∀ c : ℕ, isBaseCRes c →
    ∃ g ∈ e.midB, isBaseRG g ∧ (2 * g + c) % 39 = 29 ∧
      g % 48001 = 0 ∧ (∀ j < r, g % (stageEntry j).R = 0) ∧ g % e.R = 0
  midB_gw : ∀ j ≤ r,
    ∃ g ∈ e.midB, g % 39 = 0 ∧ g % 48001 = 40000 ∧
      (j < r → g % (stageEntry j).R = 40 * (stageEntry j).S) ∧
      (j = r → g % e.R = 40 * e.S) ∧
      (∀ k < r, k ≠ j → g % (stageEntry k).R = 0) ∧
      (j ≠ r → g % e.R = 0)

private lemma stageSpecRaw_entry (r : ℕ) : StageSpecRaw r (stageEntry r) := by
  have ih := stageStateInv r
  let st := stageState r
  let Knext : ℕ := r + 10
  let T := max 1000 (max (100 * st.lastB) (max (100 * st.Uprev) (max (2 ^ 20)
    ((1000 * st.Qprev) ^ 2))))
  let S := max 100 (100 * T) * (13 * 48001 * st.Pprod)
  let R := 48 * S + 1
  let Q := st.Qprev * R
  let validList := (List.range Q).filter (stageValidPre st S R)
  let preOut := appendPreList (2 * Knext) Q validList T
  let preB := preOut.1
  let U := max (100 * preOut.2) (max (2 ^ 20) ((1000 * Q) ^ 2))
  let cStarRaw := stageCRT st.entries R 30 39851
    (fun j ↦ if j = r then 40 * S + 1 else 132)
  let cStar := shiftAbove (100 * U + 132) Q cStarRaw
  let g2 := cStar - 132
  let bStarRaw := stageCRT st.entries R 6 32151
    (fun j ↦ if j = r then 32 * S + 1 else 0)
  let bStar := shiftAbove (5 * cStar) Q bStarRaw
  let crt39Zero : ℕ → ℕ := fun g39 ↦ stageCRT st.entries R g39 0 (fun _ ↦ 0)
  let mid4 := appendMidCond4List Q crt39Zero baseCond4PairList bStar bStar
  let mid3 := appendMidSingleList Q crt39Zero baseRGResidues mid4.2
  let crtGw : ℕ → ℕ := fun j ↦
    stageCRT st.entries R 0 40000
      (fun k ↦ if k = j then
        (if h : k < st.entries.length then 40 * st.entries[k].S else 40 * S) else 0)
  let midGw := appendMidSingleList Q crtGw (List.range (r + 1)) mid3.2
  let midB := mid4.1 ++ mid3.1 ++ midGw.1
  have hentry_eq : stageEntry r = ⟨T, S, R, U, cStar, g2, bStar, preB, midB, Q⟩ := by
    rw [stageEntry_def, stageStep_def]
    exact list_getLast!_append_singleton st.entries _
  have hT_1000 : 1000 ≤ T := le_max_left _ _
  have hT_lastB : 100 * st.lastB ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hT_Uprev : 100 * st.Uprev ≤ T :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hT_two20 : 2 ^ 20 ≤ T :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have hT_Qprev_sq : (1000 * st.Qprev) ^ 2 ≤ T :=
    (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have hT_pos : 1 ≤ T := by linarith
  have hQprev_pos : 0 < st.Qprev := by
    have hp := ih.Pprod_pos
    rw [ih.Qprev_eq]
    exact Nat.mul_pos (by decide) hp
  have hS_dvd : 13 * 48001 * st.Pprod ∣ S := dvd_mul_left _ _
  have hQr : st.Qprev.Coprime R := by
    rw [show st.Qprev = 39 * 48001 * st.Pprod from ih.Qprev_eq]
    exact (coprime_stageR_base hS_dvd).symm
  have h13_ge1 : 1 ≤ 13 * 48001 * st.Pprod := by have := ih.Pprod_pos; nlinarith
  have hS_100T : 100 * T ≤ S := by
    have h1 : 100 * T ≤ max 100 (100 * T) := le_max_right _ _
    exact calc 100 * T ≤ max 100 (100 * T) * 1 := by linarith
      _ ≤ max 100 (100 * T) * (13 * 48001 * st.Pprod) := Nat.mul_le_mul_left _ h13_ge1
  have hS_100 : 100 ≤ S := by linarith
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  have hQ_pos : 0 < Q := Nat.mul_pos hQprev_pos hR_pos
  have hU_two20 : 2 ^ 20 ≤ U := (le_max_left _ _).trans (le_max_right _ _)
  have hU_Q_sq : (1000 * Q) ^ 2 ≤ U := (le_max_right _ _).trans (le_max_right _ _)
  have hQprev_prod : st.Qprev = 39 * 48001 * (st.entries.map StageEntry.R).prod :=
    ih.Qprev_eq.trans (congrArg (39 * 48001 * ·) ih.Pprod_eq)
  have hdvd_39 : 39 ∣ Q := dvd_mul_of_dvd_left
    (by rw [ih.Qprev_eq]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have hdvd_48 : 48001 ∣ Q := dvd_mul_of_dvd_left
    (by rw [ih.Qprev_eq]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hdvd_Rr : R ∣ Q := dvd_mul_left R _
  have hdvd_Rj : ∀ j < r, (stageEntry j).R ∣ Q := fun j hj ↦ by
    have := (stageEntry_R_dvd_Q r).2.2.2 j hj
    rwa [congrArg StageEntry.Q hentry_eq] at this
  have hvalid_ne : validList ≠ [] := stageEntry_pre_valid_0 r
  have hvalid_lt : ∀ g ∈ validList, g < Q := fun g hg ↦
    List.mem_range.mp (List.mem_filter.mp hg).1
  have hpre := appendPreList_spec hQ_pos (by dsimp only [Knext]; omega : 0 < 2 * Knext)
    validList hvalid_lt hT_pos
  rcases hpre with ⟨hpre_le, hpre_ne, hpre_mem, hpre_ch, _, hpre_sub⟩
  have hpre_ne_props := hpre_ne hvalid_ne
  have h100pre_le_U : 100 * preOut.2 ≤ U := le_max_left _ _
  have hTU_le : T ≤ U := by
    have h1 : T ≤ preOut.2 := le_of_lt hpre_ne_props.1
    linarith
  have hcStar_ge : 100 * U + 132 ≤ cStar := le_shiftAbove _ _ _
  have hg2_ge_U : 100 * U ≤ g2 := by dsimp only [g2]; exact Nat.le_sub_of_add_le hcStar_ge
  have hg2_gt_pre : 4 * preOut.2 < g2 := by
    have h1 : T ≤ preOut.2 := le_of_lt hpre_ne_props.1
    linarith
  have hcStar_eq : cStar = g2 + 132 := by
    dsimp only [g2]
    exact (Nat.sub_add_cancel (by linarith)).symm
  have hbStar_ge : 5 * cStar ≤ bStar := le_shiftAbove _ _ _
  have hbStar_gt_g2 : 4 * g2 < bStar := by linarith
  have hbStar_pos : 1 ≤ bStar := by linarith
  have hcStar_spec := stageCRT_spec hQprev_prod ih.co hR_pos hQr 30 39851
    (fun j ↦ if j = r then 40 * S + 1 else 132)
  have hcStar_modQ : cStar % Q = cStarRaw % Q := shiftAbove_mod hQ_pos
  have hcStar_mod39 : cStar % 39 = 30 :=
    (crt_mod_of_dvd hdvd_39 hcStar_modQ).trans hcStar_spec.2.1
  have hcStar_mod48 : cStar % 48001 = 39851 :=
    (crt_mod_of_dvd hdvd_48 hcStar_modQ).trans hcStar_spec.2.2.1
  have hcStar_modR : cStar % R = 40 * S + 1 := by
    have h1 := (crt_mod_of_dvd hdvd_Rr hcStar_modQ).trans hcStar_spec.2.2.2.2
    rw [ih.len] at h1
    simp only [↓reduceIte] at h1
    exact h1.trans (Nat.mod_eq_of_lt (by dsimp only [R]; linarith))
  have hcStar_modR_lt : ∀ j < r, cStar % (stageEntry j).R = 132 := by
    intro j hj
    have h1 := crt_mod_of_dvd (hdvd_Rj j hj) hcStar_modQ
    have h2 := hcStar_spec.2.2.2.1 j (ih.len.symm ▸ hj)
    rw [ih.entries_eq j hj] at h2
    have h3 := h1.trans h2
    simp only [ne_of_lt hj, ↓reduceIte] at h3
    have hSj := (ih.entry_S j hj).1
    have hSj100 := (ih.entry_S j hj).2.1
    exact h3.trans (Nat.mod_eq_of_lt (by rw [hSj]; linarith))
  have hg2_mod39 : g2 % 39 = 15 := mod_sub_132_39 (by linarith) hcStar_mod39
  have hg2_mod48 : g2 % 48001 = 39719 := mod_sub_132_48001 (by linarith) hcStar_mod48
  have hg2_modR : g2 % R = 40 * S - 131 := mod_sub_132_R hS_100 (by linarith) hcStar_modR
  have hg2_modR_lt : ∀ j < r, g2 % (stageEntry j).R = 0 := by
    intro j hj
    have hSj := (ih.entry_S j hj).1
    have hm := hcStar_modR_lt j hj
    rw [hSj] at hm ⊢
    exact mod_sub_132_R_lt (by linarith) hm
  have hbStar_spec := stageCRT_spec hQprev_prod ih.co hR_pos hQr 6 32151
    (fun j ↦ if j = r then 32 * S + 1 else 0)
  have hbStar_modQ : bStar % Q = bStarRaw % Q := shiftAbove_mod hQ_pos
  have hbStar_mod39 : bStar % 39 = 6 :=
    (crt_mod_of_dvd hdvd_39 hbStar_modQ).trans hbStar_spec.2.1
  have hbStar_mod48 : bStar % 48001 = 32151 :=
    (crt_mod_of_dvd hdvd_48 hbStar_modQ).trans hbStar_spec.2.2.1
  have hbStar_modR : bStar % R = 32 * S + 1 := by
    have h1 := (crt_mod_of_dvd hdvd_Rr hbStar_modQ).trans hbStar_spec.2.2.2.2
    rw [ih.len] at h1
    simp only [↓reduceIte] at h1
    exact h1.trans (Nat.mod_eq_of_lt (by dsimp only [R]; linarith))
  have hbStar_modR_lt : ∀ j < r, bStar % (stageEntry j).R = 0 := by
    intro j hj
    have h1 := crt_mod_of_dvd (hdvd_Rj j hj) hbStar_modQ
    have h2 := hbStar_spec.2.2.2.1 j (ih.len.symm ▸ hj)
    rw [ih.entries_eq j hj] at h2
    have h3 := h1.trans h2
    simp only [ne_of_lt hj, ↓reduceIte] at h3
    exact h3.trans (Nat.zero_mod _)
  have hmid4 := appendMidCond4List_spec Q crt39Zero baseCond4PairList bStar bStar hQ_pos hbStar_pos
  rcases hmid4 with ⟨hmid4_le, hmid4_mem, hmid4_ch, hmid4_hd, hmid4_last, hmid4_pairs⟩
  obtain ⟨last4, hlast4_mem, hlast4_eq, hlast4_val⟩ := hmid4_last baseCond4PairList_ne_nil
  have hmid4_pos : 1 ≤ mid4.2 := hbStar_pos.trans hmid4_le
  have hmid3 := appendMidSingleList_spec Q crt39Zero baseRGResidues mid4.2 hQ_pos hmid4_pos
  rcases hmid3 with ⟨hmid3_le, hmid3_mem, hmid3_ch, hmid3_hd, hmid3_last, hmid3_all⟩
  obtain ⟨last3, hlast3_mem, hlast3_eq, hlast3_val⟩ := hmid3_last baseRGResidues_ne_nil
  have hmid3_pos : 1 ≤ mid3.2 := hmid4_pos.trans hmid3_le
  have hmidGw := appendMidSingleList_spec Q crtGw (List.range (r + 1)) mid3.2 hQ_pos hmid3_pos
  rcases hmidGw with ⟨_, hmidGw_mem, hmidGw_ch, hmidGw_hd, hmidGw_last, hmidGw_all⟩
  obtain ⟨lastGw, hlastGw_mem, _, _⟩ := hmidGw_last (by simp)
  have hpre_ne_nil : preB ≠ [] := fun h ↦ by
    have h2 : preB.getLast? = some preOut.2 := hpre_ne_props.2
    rw [h, List.getLast?_nil] at h2
    cases h2
  have hmid4_ne : mid4.1 ≠ [] := fun h ↦ by rw [h] at hlast4_mem; simp at hlast4_mem
  have hmid3_ne : mid3.1 ≠ [] := fun h ↦ by rw [h] at hlast3_mem; simp at hlast3_mem
  have hmidGw_ne : midGw.1 ≠ [] := fun h ↦ by rw [h] at hlastGw_mem; simp at hlastGw_mem
  have hmidB_ne : midB ≠ [] := by simp [midB, hmidGw_ne]
  have hmidB_hd : ∀ x ∈ midB.head?, 4 * bStar < x := by
    intro x hx
    cases hm4 : mid4.1 with
    | nil => exact absurd hm4 hmid4_ne
    | cons a l =>
      have hhd : midB.head? = some a := by simp [midB, hm4]
      rw [hhd, Option.mem_some_iff] at hx
      subst hx
      exact hmid4_hd a (by rw [hm4]; simp)
  have hmidB_ch : List.IsChain (fun a b ↦ 4 * a < b) midB := by
    have h43 : List.IsChain (fun a b ↦ 4 * a < b) (mid4.1 ++ mid3.1) := by
      rw [List.isChain_append]
      refine ⟨hmid4_ch, hmid3_ch, fun a ha b hb ↦ ?_⟩
      rw [hlast4_eq, Option.mem_some_iff] at ha
      subst ha
      rw [hlast4_val]
      exact hmid3_hd b hb
    have h43_last : (mid4.1 ++ mid3.1).getLast? = some mid3.2 := by
      rw [list_getLast?_append_of_ne_nil _ _ hmid3_ne, hlast3_eq, hlast3_val]
    rw [show midB = (mid4.1 ++ mid3.1) ++ midGw.1 from rfl, List.isChain_append]
    refine ⟨h43, hmidGw_ch, fun a ha b hb ↦ ?_⟩
    rw [h43_last, Option.mem_some_iff] at ha
    subst ha
    exact hmidGw_hd b hb
  have hseg_ch : List.IsChain (fun a b ↦ 4 * a < b) (preB ++ [g2, bStar] ++ midB) := by
    have hpre_gb : List.IsChain (fun a b ↦ 4 * a < b) (preB ++ [g2, bStar]) := by
      rw [List.isChain_append]
      refine ⟨hpre_ch, by simp [hbStar_gt_g2], fun a ha b hb ↦ ?_⟩
      rw [hpre_ne_props.2, Option.mem_some_iff] at ha
      subst ha
      simp only [List.head?_cons, Option.mem_some_iff] at hb
      subst hb
      exact hg2_gt_pre
    have hpre_gb_last : (preB ++ [g2, bStar]).getLast? = some bStar := by
      rw [list_getLast?_append_of_ne_nil _ _ (by simp)]
      rfl
    rw [List.isChain_append]
    refine ⟨hpre_gb, hmidB_ch, fun a ha b hb ↦ ?_⟩
    rw [hpre_gb_last, Option.mem_some_iff] at ha
    subst ha
    exact hmidB_hd b hb
  have hmod_of_crt39Zero : ∀ a x : ℕ, isBaseRG a → x % Q = crt39Zero a % Q →
      isBaseRG x ∧ x % 48001 = 0 ∧ (∀ j < r, x % (stageEntry j).R = 0) ∧ x % R = 0 := by
    intro a x ha hx
    have hs := stageCRT_spec hQprev_prod ih.co hR_pos hQr a 0 (fun _ ↦ 0)
    refine ⟨isBaseRG_of_modEq ((crt_mod_of_dvd hdvd_39 hx).trans hs.2.1) ha,
      (crt_mod_of_dvd hdvd_48 hx).trans hs.2.2.1, fun j hj ↦ ?_,
      ((crt_mod_of_dvd hdvd_Rr hx).trans hs.2.2.2.2).trans (Nat.zero_mod _)⟩
    have h1 := crt_mod_of_dvd (hdvd_Rj j hj) hx
    have h2 := hs.2.2.2.1 j (ih.len.symm ▸ hj)
    rw [ih.entries_eq j hj] at h2
    exact (h1.trans h2).trans (Nat.zero_mod _)
  have hmod_of_crtGw : ∀ (a x : ℕ), a ≤ r → x % Q = crtGw a % Q →
      x % 39 = 0 ∧ x % 48001 = 40000 ∧
      (a < r → x % (stageEntry a).R = 40 * (stageEntry a).S) ∧
      (a = r → x % R = 40 * S) ∧
      (∀ j < r, j ≠ a → x % (stageEntry j).R = 0) ∧
      (a ≠ r → x % R = 0) := by
    intro a x har hx
    let tgtR : ℕ → ℕ := fun k ↦ if k = a then
      (if h : k < st.entries.length then 40 * st.entries[k].S else 40 * S) else 0
    have hs := stageCRT_spec hQprev_prod ih.co hR_pos hQr 0 40000 tgtR
    have hx39 : x % 39 = 0 := (crt_mod_of_dvd hdvd_39 hx).trans hs.2.1
    have hx48 : x % 48001 = 40000 := (crt_mod_of_dvd hdvd_48 hx).trans hs.2.2.1
    have hj_val : ∀ j < r, x % (stageEntry j).R = tgtR j % (stageEntry j).R := fun j hj ↦ by
      have h1 := crt_mod_of_dvd (hdvd_Rj j hj) hx
      have h2 := hs.2.2.2.1 j (ih.len.symm ▸ hj)
      rw [ih.entries_eq j hj] at h2
      exact h1.trans h2
    have hR_val : x % R = tgtR r % R := by
      have h1 := (crt_mod_of_dvd hdvd_Rr hx).trans hs.2.2.2.2
      rwa [ih.len] at h1
    refine ⟨hx39, hx48, fun har' ↦ ?_, fun ha_eq ↦ ?_, fun j hj hja ↦ ?_, fun hne ↦ ?_⟩
    · have h1 := hj_val a har'
      dsimp only [tgtR] at h1
      simp only [↓reduceIte] at h1
      split_ifs at h1 with hk
      · rw [ih.entries_eq a har'] at h1
        have hSa := (ih.entry_S a har').1
        have hSa100 := (ih.entry_S a har').2.1
        rw [hSa] at h1 ⊢
        exact h1.trans (Nat.mod_eq_of_lt (by linarith))
      · exact absurd (ih.len.symm ▸ har') hk
    · subst ha_eq
      have h1 := hR_val
      dsimp only [tgtR] at h1
      simp only [↓reduceIte] at h1
      split_ifs at h1 with hk
      · exact absurd (ih.len ▸ hk) (Nat.lt_irrefl a)
      · exact h1.trans (Nat.mod_eq_of_lt (by dsimp only [R]; linarith))
    · have h1 := hj_val j hj
      dsimp only [tgtR] at h1
      simp only [hja, ↓reduceIte] at h1
      exact h1
    · have h1 := hR_val
      dsimp only [tgtR] at h1
      simp only [hne.symm, ↓reduceIte] at h1
      exact h1
  rw [hentry_eq]
  refine ⟨hT_1000, hT_two20, hT_Uprev, hT_lastB, hT_Qprev_sq, hS_100, hS_100T, rfl, hR_pos, rfl,
    hQ_pos, hU_two20, hU_Q_sq, hTU_le, hcStar_ge, hcStar_eq, hg2_ge_U, hcStar_mod39,
    hcStar_mod48, hcStar_modR, hcStar_modR_lt, hg2_mod39, hg2_mod48, hg2_modR, hg2_modR_lt,
    hbStar_ge, hbStar_mod39, hbStar_mod48, hbStar_modR, hbStar_modR_lt, hpre_ne_nil, hmidB_ne,
    hseg_ch, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hm, hgt, hle⟩ := hpre_mem x hx
    have hval := (List.mem_filter.mp hm).2
    rw [show st = stageState r from rfl, stageValidPre_iff] at hval
    refine ⟨hgt, (Nat.mul_le_mul_left 100 hle).trans h100pre_le_U,
      isBaseRG_of_modEq ((Nat.mod_modEq x Q).symm.of_dvd hdvd_39) hval.1, ?_⟩
    rcases hval.2 with ⟨hfix, hprev, hcur⟩ | ⟨hgex, hprev, hcur⟩
    · refine Or.inl ⟨isFixRG_of_modEq ((Nat.mod_modEq x Q).symm.of_dvd hdvd_48) hfix,
        fun j hj ↦ ?_, ?_⟩
      · rcases hprev j hj with h1 | h2
        · exact Or.inl (isStageRG_R_of_modEq
            ((ih.entry_S j hj).1 ▸ (Nat.mod_modEq x Q).symm.of_dvd (hdvd_Rj j hj)) h1)
        · exact Or.inr ((Nat.mod_mod_of_dvd x (hdvd_Rj j hj)).symm.trans h2)
      · rcases hcur with h1 | h2
        · exact Or.inl (isStageRG_R_of_modEq ((Nat.mod_modEq x Q).symm.of_dvd hdvd_Rr) h1)
        · exact Or.inr ((Nat.mod_mod_of_dvd x hdvd_Rr).symm.trans h2)
    · refine Or.inr ⟨(Nat.mod_mod_of_dvd x hdvd_48).symm.trans hgex, fun j hj ↦ ?_, ?_⟩
      · exact isStageRG_R_of_modEq
          ((ih.entry_S j hj).1 ▸ (Nat.mod_modEq x Q).symm.of_dvd (hdvd_Rj j hj)) (hprev j hj)
      · exact isStageRG_R_of_modEq ((Nat.mod_modEq x Q).symm.of_dvd hdvd_Rr) hcur
  · intro g hg39 hdisj
    have hgQ_mem : g % Q ∈ validList := by
      refine List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ hQ_pos), ?_⟩
      rw [show st = stageState r from rfl, stageValidPre_iff]
      refine ⟨isBaseRG_of_modEq ((Nat.mod_modEq g Q).of_dvd hdvd_39) hg39, ?_⟩
      rcases hdisj with ⟨hfix, hprev, hcur⟩ | ⟨hgex, hprev, hcur⟩
      · refine Or.inl ⟨isFixRG_of_modEq ((Nat.mod_modEq g Q).of_dvd hdvd_48) hfix,
          fun j hj ↦ ?_, ?_⟩
        · rcases hprev j hj with h1 | h2
          · exact Or.inl (isStageRG_R_of_modEq
              ((ih.entry_S j hj).1 ▸ (Nat.mod_modEq g Q).of_dvd (hdvd_Rj j hj)) h1)
          · exact Or.inr ((Nat.mod_mod_of_dvd g (hdvd_Rj j hj)).trans h2)
        · rcases hcur with h1 | h2
          · exact Or.inl (isStageRG_R_of_modEq ((Nat.mod_modEq g Q).of_dvd hdvd_Rr) h1)
          · exact Or.inr ((Nat.mod_mod_of_dvd g hdvd_Rr).trans h2)
      · refine Or.inr ⟨(Nat.mod_mod_of_dvd g hdvd_48).trans hgex, fun j hj ↦ ?_, ?_⟩
        · exact isStageRG_R_of_modEq
            ((ih.entry_S j hj).1 ▸ (Nat.mod_modEq g Q).of_dvd (hdvd_Rj j hj)) (hprev j hj)
        · exact isStageRG_R_of_modEq ((Nat.mod_modEq g Q).of_dvd hdvd_Rr) hcur
    obtain ⟨sub, hlen, hsub, hch⟩ := hpre_sub (g % Q) hgQ_mem
    refine ⟨sub, hlen, fun x hx ↦ ?_, hch⟩
    obtain ⟨hx_mem, hx_mod⟩ := hsub x hx
    obtain ⟨_, hx_gt, hx_le⟩ := hpre_mem x hx_mem
    exact ⟨hx_mem, hx_gt, (Nat.mul_le_mul_left 100 hx_le).trans h100pre_le_U, hx_mod⟩
  · intro x hx
    dsimp only [midB] at hx
    rcases List.mem_append.mp hx with hx43 | hx_gw
    · rcases List.mem_append.mp hx43 with hx4 | hx3
      · obtain ⟨_, hx_gt, _⟩ := hmid4_mem x hx4
        obtain ⟨q, hq, hqm⟩ := mem_appendMidCond4List_mod hQ_pos hx4
        have hq_rg := baseCond4PairList_isBaseRG hq
        have hm : isBaseRG x ∧ x % 48001 = 0 ∧ (∀ j < r, x % (stageEntry j).R = 0) ∧ x % R = 0 := by
          rcases hqm with hq1 | hq2
          · exact hmod_of_crt39Zero q.1 x hq_rg.1 hq1
          · exact hmod_of_crt39Zero q.2 x hq_rg.2 hq2
        exact ⟨hx_gt, hm.1, Or.inl hm.2⟩
      · obtain ⟨hxgt, _⟩ := hmid3_mem x hx3
        have hx_gt : 4 * bStar < x := lt_of_le_of_lt (Nat.mul_le_mul_left 4 hmid4_le) hxgt
        obtain ⟨a, ha, hxa⟩ := mem_appendMidSingleList_mod hQ_pos hx3
        have hm := hmod_of_crt39Zero a x (baseRGResidues_spec ha) hxa
        exact ⟨hx_gt, hm.1, Or.inl hm.2⟩
    · obtain ⟨hxgt, _⟩ := hmidGw_mem x hx_gw
      have hx_gt : 4 * bStar < x :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 4 (hmid4_le.trans hmid3_le)) hxgt
      obtain ⟨a, ha_rng, hxa⟩ := mem_appendMidSingleList_mod hQ_pos hx_gw
      have har : a ≤ r := Nat.lt_succ_iff.mp (List.mem_range.mp ha_rng)
      obtain ⟨h39, h48, hlt, heq, hne, hneR⟩ := hmod_of_crtGw a x har hxa
      exact ⟨hx_gt, by rw [isBaseRG_iff, h39]; left; rfl, Or.inr ⟨a, har, h48, hlt, heq, hne, hneR⟩⟩
  · intro b hb
    obtain ⟨hp_mem, hp1, hp2, hsum39⟩ := baseCond4Pair_spec hb
    obtain ⟨g₁, hg₁_mem, g₂, hg₂_mem, h4lt, _, hm₁, hm₂, hbd⟩ :=
      hmid4_pairs (baseCond4Pair b) hp_mem
    have hg₁_midB : g₁ ∈ midB := List.mem_append_left _ (List.mem_append_left _ hg₁_mem)
    have hg₂_midB : g₂ ∈ midB := List.mem_append_left _ (List.mem_append_left _ hg₂_mem)
    obtain ⟨hg₁_rg, hg₁_48, hg₁_j, hg₁_R⟩ := hmod_of_crt39Zero (baseCond4Pair b).1 g₁ hp1 hm₁
    obtain ⟨hg₂_rg, hg₂_48, hg₂_j, hg₂_R⟩ := hmod_of_crt39Zero (baseCond4Pair b).2 g₂ hp2 hm₂
    have hs1 := stageCRT_spec hQprev_prod ih.co hR_pos hQr (baseCond4Pair b).1 0 (fun _ ↦ 0)
    have hs2 := stageCRT_spec hQprev_prod ih.co hR_pos hQr (baseCond4Pair b).2 0 (fun _ ↦ 0)
    have hg₁_39 : g₁ % 39 = (baseCond4Pair b).1 % 39 :=
      (crt_mod_of_dvd hdvd_39 hm₁).trans hs1.2.1
    have hg₂_39 : g₂ % 39 = (baseCond4Pair b).2 % 39 :=
      (crt_mod_of_dvd hdvd_39 hm₂).trans hs2.2.1
    have hsum : (b + g₁ + g₂) % 39 = 29 := by
      calc (b + g₁ + g₂) % 39
          = (b % 39 + g₁ % 39 + g₂ % 39) % 39 := by simp only [Nat.add_mod, Nat.mod_mod]
        _ = (b % 39 + (baseCond4Pair b).1 % 39 + (baseCond4Pair b).2 % 39) % 39 := by
            rw [hg₁_39, hg₂_39]
        _ = (b + (baseCond4Pair b).1 + (baseCond4Pair b).2) % 39 := by
            simp only [Nat.add_mod, Nat.mod_mod]
        _ = 29 := hsum39
    refine ⟨g₁, hg₁_midB, g₂, hg₂_midB, h4lt, by dsimp only; exact hbd, hg₁_rg, hg₂_rg, hsum,
      hg₁_48, hg₂_48, fun j hj ↦ ⟨hg₁_j j hj, hg₂_j j hj⟩, hg₁_R, hg₂_R⟩
  · intro c hc
    obtain ⟨a, ha39, ha_rg, hsum39⟩ := base_cond3 hc
    obtain ⟨g, hg_mem, hm⟩ := hmid3_all a (mem_baseRGResidues_of_isBaseRG ha_rg ha39)
    have hg_midB : g ∈ midB := List.mem_append_left _ (List.mem_append_right _ hg_mem)
    obtain ⟨hg_rg, hg_48, hg_j, hg_R⟩ := hmod_of_crt39Zero a g ha_rg hm
    have hs := stageCRT_spec hQprev_prod ih.co hR_pos hQr a 0 (fun _ ↦ 0)
    have hg_39 : g % 39 = a % 39 := (crt_mod_of_dvd hdvd_39 hm).trans hs.2.1
    have hsum : (2 * g + c) % 39 = 29 := by
      calc (2 * g + c) % 39
          = (2 * (g % 39) + c % 39) % 39 := by simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
        _ = (2 * (a % 39) + c % 39) % 39 := by rw [hg_39]
        _ = (2 * a + c) % 39 := by simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
        _ = 29 := hsum39
    exact ⟨g, hg_midB, hg_rg, hsum, hg_48, hg_j, hg_R⟩
  · intro j hj
    obtain ⟨g, hg_mem, hm⟩ := hmidGw_all j (List.mem_range.mpr (Nat.lt_succ_of_le hj))
    exact ⟨g, List.mem_append_right _ hg_mem, hmod_of_crtGw j g hj hm⟩

/-- Complete verification of `StageEntrySpec r` for every stage `r`. -/
theorem stageEntry_spec (r : ℕ) : StageEntrySpec r := by
  have hraw : StageSpecRaw r (stageEntry r) := stageSpecRaw_entry r
  have ih1 := stageStateInv (r + 1)
  refine ⟨hraw.T_1000, hraw.T_two20, hraw.T_Uprev, hraw.T_lastB, hraw.T_Qprev_sq,
    hraw.S_100, hraw.S_100T, hraw.R_eq, hraw.R_pos, hraw.Q_eq, hraw.Q_pos, hraw.U_two20,
    hraw.U_Q_sq, hraw.T_le_U, hraw.cStar_ge, hraw.cStar_eq, hraw.g2_ge_U, hraw.cStar_mod39,
    hraw.cStar_mod48, hraw.cStar_modR, hraw.cStar_modR_lt, hraw.g2_mod39, hraw.g2_mod48,
    hraw.g2_modR, hraw.g2_modR_lt, hraw.bStar_ge, hraw.bStar_mod39, hraw.bStar_mod48,
    hraw.bStar_modR, hraw.bStar_modR_lt, ?_, ?_, hraw.seg_chain, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, hraw.pre_ne, hraw.mid_ne⟩
    rw [stageBBlock_def]
    simp [hraw.pre_ne]
  · intro x hx
    obtain ⟨tail, hsp, htail⟩ := ih1.allB_split r (Nat.lt_succ_self r)
    rw [stageState_allB_succ] at hsp
    have htail_eq : tail = stageBBlock r := List.append_cancel_left hsp.symm
    rw [htail_eq] at htail
    have hx_mem : x ∈ (stageState (r + 1)).allB := by
      rw [stageState_allB_succ]
      exact List.mem_append_right _ hx
    exact ⟨htail x hx, (ih1.allB_mem x hx_mem).2⟩
  · intro x hx
    obtain ⟨h1, h2, h3, h4⟩ := hraw.preB_props x hx
    refine ⟨h1, h2, h3, ?_⟩
    rcases h4 with ⟨hf, hp, hc⟩ | ⟨hg, hp, hc⟩
    · refine Or.inl ⟨hf, fun j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hj) with hlt | rfl
      · exact hp j hlt
      · exact hc
    · refine Or.inr ⟨hg, fun j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hj) with hlt | rfl
      · exact hp j hlt
      · exact hc
  · intro g hg39 hdisj
    refine hraw.preB_find g hg39 ?_
    rcases hdisj with ⟨hf, hall⟩ | ⟨hg, hall⟩
    · exact Or.inl ⟨hf, fun j hj ↦ hall j (le_of_lt hj), hall r le_rfl⟩
    · exact Or.inr ⟨hg, fun j hj ↦ hall j (le_of_lt hj), hall r le_rfl⟩
  · intro x hx
    obtain ⟨h1, h2, h3⟩ := hraw.midB_props x hx
    refine ⟨h1, h2, ?_⟩
    rcases h3 with ⟨h48, hj, hr⟩ | ⟨a, har, h48, hlt, heq, hne, hneR⟩
    · refine Or.inl ⟨h48, fun j hjle ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hjle) with h | rfl
      · exact hj j h
      · exact hr
    · refine Or.inr ⟨a, har, h48, ?_, fun j hjle hja ↦ ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le har) with h | rfl
        · exact hlt h
        · exact heq rfl
      · rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hjle) with h | rfl
        · exact hne j h hja
        · exact hneR (Ne.symm hja)
  · intro b hb
    obtain ⟨g₁, hg₁, g₂, hg₂, h4, hbd, r₁, r₂, hs, z₁, z₂, hj, hr₁, hr₂⟩ := hraw.midB_cond4 b hb
    refine ⟨g₁, hg₁, g₂, hg₂, h4, hbd, r₁, r₂, hs, z₁, z₂, fun j hjle ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hjle) with h | rfl
    · exact hj j h
    · exact ⟨hr₁, hr₂⟩
  · intro c hc
    obtain ⟨g, hg, hrg, hs, h48, hj, hr⟩ := hraw.midB_cond3 c hc
    refine ⟨g, hg, hrg, hs, h48, fun j hjle ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hjle) with h | rfl
    · exact hj j h
    · exact hr
  · intro j hj
    obtain ⟨g, hg, h39, h48, hlt, heq, hne, hneR⟩ := hraw.midB_gw j hj
    refine ⟨g, hg, h39, h48, ?_, fun k hk hkj ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hj) with h | rfl
      · exact hlt h
      · exact heq rfl
    · rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hk) with h | rfl
      · exact hne k h hkj
      · exact hneR hkj.symm

end StageSpec

/-! ### 3. Cumulative `B`-List Prefix and Monotonicity API -/

section StagePropsAPI

/-- Explicit form of `(stageState r).allB` as `[19, 85]` followed by the concatenation of
`stageBBlock j` for `j < r`. -/
theorem stageState_allB_eq_append (r : ℕ) :
    (stageState r).allB = [19, 85] ++ (List.range r).flatMap stageBBlock := by
  induction r with
  | zero => simp [stageState_zero]
  | succ r ih =>
    rw [stageState_allB_succ, ih, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.append_assoc]

/-- Explicit form of `(stageState r).entries` as `(List.range r).map stageEntry`. -/
theorem stageState_entries_eq_map (r : ℕ) :
    (stageState r).entries = (List.range r).map stageEntry := by
  induction r with
  | zero => simp [stageState_zero]
  | succ r ih =>
    rw [stageState_entries_succ, ih, List.range_succ, List.map_append, List.map_singleton]

/-- Exact membership characterization of `(stageState r).allB`. -/
theorem mem_stageState_allB_iff (r x : ℕ) :
    x ∈ (stageState r).allB ↔ x = 19 ∨ x = 85 ∨ ∃ j < r, x ∈ stageBBlock j := by
  rw [stageState_allB_eq_append, List.mem_append, List.mem_cons, List.mem_cons,
    List.mem_nil_iff, or_false, List.mem_flatMap]
  simp only [List.mem_range]
  tauto

/-- Length lower bound `(stageState r).allB.length ≥ r + 2`. -/
theorem stageState_allB_length_ge (r : ℕ) : r + 2 ≤ (stageState r).allB.length := by
  induction r with
  | zero => simp [stageState_zero]
  | succ r ih =>
    rw [stageState_allB_succ, List.length_append]
    have hne : stageBBlock r ≠ [] := (stageEntry_spec r).seg_nonempty.1
    have hpos : 0 < (stageBBlock r).length := List.length_pos_of_ne_nil hne
    omega

private lemma stageState_allB_length_le_add (r k : ℕ) :
    (stageState r).allB.length ≤ (stageState (r + k)).allB.length := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [← add_assoc, stageState_allB_succ, List.length_append]
    exact ih.trans (Nat.le_add_right _ _)

private lemma stageState_allB_prefix_add (r k i : ℕ) (hi : i < (stageState r).allB.length) :
    ((stageState (r + k)).allB)[i]'(Nat.lt_of_lt_of_le hi (stageState_allB_length_le_add r k)) =
      ((stageState r).allB)[i]'hi := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hi_mid : i < (stageState (r + k)).allB.length :=
      Nat.lt_of_lt_of_le hi (stageState_allB_length_le_add r k)
    have hsucc : (stageState (r + (k + 1))).allB =
        (stageState (r + k)).allB ++ stageBBlock (r + k) := by
      rw [← add_assoc, stageState_allB_succ]
    rw [List.getElem_of_eq hsucc, List.getElem_append_left hi_mid]
    exact ih

/-- Prefix stabilization of `(stageState r).allB`: indices `< (stageState r).allB.length` agree
in all later `(stageState s).allB` (`r ≤ s`). -/
theorem stageState_allB_prefix {r s : ℕ} (hrs : r ≤ s) (i : ℕ)
    (hi : i < (stageState r).allB.length) :
    ((stageState s).allB)[i]'(Nat.lt_of_lt_of_le hi (by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrs
      exact stageState_allB_length_le_add r k)) =
      ((stageState r).allB)[i]'hi := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrs
  exact stageState_allB_prefix_add r k i hi

/-- `100 * (stageEntry r).U ≤ (stageEntry (r + 1)).T`. -/
theorem stageEntry_U_le_next_T (r : ℕ) :
    100 * (stageEntry r).U ≤ (stageEntry (r + 1)).T := by
  have hUprev := (stageStateInv (r + 1)).Uprev_eq.2 r rfl
  have hT := (stageEntry_spec (r + 1)).T_Uprev
  rw [hUprev.1] at hT
  exact hT

/-- Strict growth `stageEntry r |>.U < stageEntry (r + 1) |>.T`. -/
theorem stageEntry_U_lt_next_T (r : ℕ) :
    (stageEntry r).U < (stageEntry (r + 1)).T := by
  have h1 := stageEntry_U_le_next_T r
  have h2 := (stageEntry_spec r).U_two20
  omega

/-- `(1000 * (stageEntry r).Q) ^ 2 ≤ (stageEntry (r + 1)).T`. -/
theorem stageEntry_Q_sq_le_next_T (r : ℕ) :
    (1000 * (stageEntry r).Q) ^ 2 ≤ (stageEntry (r + 1)).T := by
  have hQprev := stageState_Qprev_succ r
  have hT := (stageEntry_spec (r + 1)).T_Qprev_sq
  rw [hQprev] at hT
  exact hT

/-- Monotonicity `100 * (stageEntry j).U ≤ (stageEntry k).T` for all `j < k`. -/
theorem stageEntry_U_le_T_of_lt {j k : ℕ} (hjk : j < k) :
    100 * (stageEntry j).U ≤ (stageEntry k).T := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | rfl
    · have h1 := ih hlt
      have h2 := (stageEntry_spec k).T_le_U
      have h3 := stageEntry_U_le_next_T k
      omega
    · exact stageEntry_U_le_next_T j

end StagePropsAPI

end Papers.arxiv_2609_08706

end
