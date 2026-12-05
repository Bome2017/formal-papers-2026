module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Kutrib, Matthias Wendlandt,
   "Subregular Expressions and Their Expressive Power", arXiv:2608.24244,
   https://arxiv.org/abs/2608.24244, DOI: https://doi.org/10.4204/EPTCS.451.2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24244.Defs

import Cslib.Computability.Languages.RegularLanguage
import Mathlib.Computability.RegularExpressions
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic

/-!
# Structural Characterizations of Two-Operation Classes (Theorems 4–7)

This module formalizes the structural characterizations of `ℒ_{(·, *)}`, `ℒ_{(·, ᶜ)}`,
`ℒ_{(*, ᶜ)}`, and `ℒ_{(∩, *)}` in Section 3 (`main.tex:392-513`) of Martin Kutrib and
Matthias Wendlandt, *Subregular Expressions and Their Expressive Power* (`arXiv:2608.24244`).

## Main results

* `kstar_list_eq_prod_kstar`, `pow_union_pow_notMem_concatStar`,
  `isRegular_eq_finite_union_concatStar`: union-free structural results
  (`main.tex:136-137, 422-435, 910-911`).
* `sameEndLang_notMem_concatCompl`, `concatCompl_ssubset_starFree`: Theorem 4
  (`main.tex:443-454`), `ℒ_{(·, ᶜ)} ⊂ IsStarFree` over finite alphabets of size at least 2.
* `kstar_compl_seven_eq_three`, `starCompl_normalForm`, `starCompl_atMost_three_ops`,
  `starCompl_dichotomy`: Theorem 5 (`main.tex:468-473`), every language in `ℒ_{(*, ᶜ)}` is
  denoted by an expression with at most three stars and three complements.
* `mem_interStar_iff`, `kstar_eq_self_of_infinite_mem_interStar`: Theorem 6 (`main.tex:488-496`),
  normal form for `ℒ_{(∩, *)}`.
* `unary_submonoid_finitely_generated`, `mem_interStar_unary_iff`: Theorem 7
  (`main.tex:504-509`), unary normal form for `ℒ_{(∩, *)}`.
-/

public section

open scoped Computability

namespace Papers.arxiv_2608_24244

universe u

/-! ### Section 3: Union-Free Structural Results (`main.tex:422-435, 910-911`) -/

section UnionFree

variable {α : Type u}

private lemma nil_mem_prod_kstar (S : List (Language α)) :
    [] ∈ (S.map fun N => N∗).prod := by
  induction S with
  | nil => exact Language.nil_mem_one
  | cons N Ns ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Language.append_mem_mul (Language.nil_mem_kstar N) ih

/-- A starred finite list of words can be represented union-freely as
`({w_0}* · ... · {w_k}*)*` (`main.tex:422-428`). -/
theorem kstar_list_eq_prod_kstar (ws : List (List α)) :
    (show Language α from { w : List α | w ∈ ws })∗ =
      ((ws.map fun w => ({w} : Language α)∗).prod)∗ := by
  apply le_antisymm
  · refine kstar_mono ?_
    intro x hx
    induction ws with
    | nil => cases hx
    | cons u us ih =>
      have hx' : x ∈ u :: us := hx
      change x ∈ ({u} : Language α)∗ * (us.map fun w => ({w} : Language α)∗).prod
      rcases List.mem_cons.mp hx' with rfl | hmem
      · have hnil : [] ∈ (us.map fun w => ({w} : Language α)∗).prod := by
          have := nil_mem_prod_kstar (us.map fun w => ({w} : Language α))
          simpa only [List.map_map, Function.comp_def] using this
        have hmem_x : x ++ [] ∈ ({x} : Language α)∗ * (us.map fun w => ({w} : Language α)∗).prod :=
          Language.append_mem_mul (mem_kstar_of_mem (rfl : x ∈ ({x} : Language α))) hnil
        simpa only [List.append_nil] using hmem_x
      · rw [← List.nil_append x]
        exact Language.append_mem_mul (Language.nil_mem_kstar ({u} : Language α)) (ih hmem)
  · refine kstar_le_kstar_iff.mpr ?_
    induction ws with
    | nil =>
      simp only [List.map_nil, List.prod_nil]
      exact one_le_kstar
    | cons u us ih =>
      simp only [List.map_cons, List.prod_cons]
      let Lu : Language α := { w : List α | w ∈ u :: us }
      change ({u} : Language α)∗ * (us.map fun w => ({w} : Language α)∗).prod ≤ Lu∗
      have h1 : ({u} : Language α)∗ ≤ Lu∗ :=
        kstar_mono fun x hx => by
          have hx' : x = u := hx
          rw [hx']
          exact List.mem_cons_self ..
      have h2 : (us.map fun w => ({w} : Language α)∗).prod ≤ Lu∗ :=
        le_trans ih (kstar_mono fun x hx => List.mem_cons_of_mem u hx)
      exact le_trans (mul_le_mul' h1 h2) (by
        intro x hx
        obtain ⟨p, hp, q, hq, rfl⟩ := Language.mem_mul.mp hx
        exact (kstar_eq_self_iff.mp (kstar_idem Lu)).2 p hp q hq)

/-- For distinct `a ≠ b` and every `k ≥ 1`, the language `{a^(km) | m ≥ 0} ∪ {b^(kn) | n ≥ 0}`
is not in `ℒ_{(·, *)}` (`main.tex:432`, Table 1 Row 1 `main.tex:693`). -/
theorem pow_union_pow_notMem_concatStar {a b : α} (hab : a ≠ b) {k : ℕ} (hk : 1 ≤ k) :
    ({List.replicate k a}∗ + {List.replicate k b}∗ : Language α) ∉
      langClass α {Op.concat, Op.star} := by
  let L : Language α := {List.replicate k a}∗ + {List.replicate k b}∗
  have hmem_a : ∀ m : ℕ, List.replicate (k * m) a ∈ L := fun m => by
    left
    rw [replicate_mul_eq_flatten_replicate a k m]
    exact flatten_replicate_mem_kstar rfl m
  have hmem_b : ∀ n : ℕ, List.replicate (k * n) b ∈ L := fun n => by
    right
    rw [replicate_mul_eq_flatten_replicate b k n]
    exact flatten_replicate_mem_kstar rfl n
  have h_only : ∀ w ∈ L, (∀ c ∈ w, c = a) ∨ (∀ c ∈ w, c = b) := by
    intro w hw
    rcases hw with hw | hw
    · left
      obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp hw
      intro c hc
      obtain ⟨y, hy, hcy⟩ := List.mem_flatten.mp hc
      have hy' : y = List.replicate k a := hS y hy
      rw [hy'] at hcy
      exact List.eq_of_mem_replicate hcy
    · right
      obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp hw
      intro c hc
      obtain ⟨y, hy, hcy⟩ := List.mem_flatten.mp hc
      have hy' : y = List.replicate k b := hS y hy
      rw [hy'] at hcy
      exact List.eq_of_mem_replicate hcy
  have hinf : ¬ Set.Finite (L : Set (List α)) := by
    intro hfin
    have hinj : Function.Injective (fun m : ℕ => List.replicate (k * m) a) := by
      intro m n h
      have := congrArg List.length h
      simp only [List.length_replicate] at this
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    exact Set.infinite_range_of_injective hinj
      (hfin.subset (by rintro _ ⟨m, rfl⟩; exact hmem_a m))
  intro hL
  obtain ⟨e, he⟩ := mem_langClass_iff.mp hL
  change e.eval = L at he
  induction e with
  | lit F =>
    rw [SubregularExpr.eval_lit] at he
    exact hinf (he ▸ F.finite_toSet)
  | union h => exact absurd h (by simp)
  | inter h => exact absurd h (by simp)
  | compl h => exact absurd h (by simp)
  | star _ e₁ _ =>
    rw [SubregularExpr.eval_star] at he
    have ha : List.replicate k a ∈ e₁.eval∗ := by
      rw [he]; simpa only [mul_one] using hmem_a 1
    have hb : List.replicate k b ∈ e₁.eval∗ := by
      rw [he]; simpa only [mul_one] using hmem_b 1
    have hab_mem : List.replicate k a ++ List.replicate k b ∈ L := by
      rw [← he]
      exact (kstar_eq_self_iff.mp (kstar_idem e₁.eval)).2 _ ha _ hb
    rcases h_only _ hab_mem with h | h
    · have hb_in : b ∈ List.replicate k a ++ List.replicate k b :=
        List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega, rfl⟩)
      exact hab (h b hb_in).symm
    · have ha_in : a ∈ List.replicate k a ++ List.replicate k b :=
        List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega, rfl⟩)
      exact hab (h a ha_in)
  | concat _ e₁ e₂ ih₁ ih₂ =>
    rw [SubregularExpr.eval_concat] at he
    have hnil : [] ∈ e₁.eval * e₂.eval := by
      rw [he]; exact Or.inl (Language.nil_mem_kstar _)
    obtain ⟨u0, hu0, v0, hv0, huv0⟩ := Language.mem_mul.mp hnil
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp huv0
    have hsub₁ : e₁.eval ≤ L := fun x hx =>
      he ▸ (List.append_nil x ▸ Language.append_mem_mul hx hv0)
    have hsub₂ : e₂.eval ≤ L := fun y hy =>
      he ▸ (List.nil_append y ▸ Language.append_mem_mul hu0 hy)
    have hno_mix : ∀ x ∈ e₁.eval, ∀ y ∈ e₂.eval,
        (a ∈ x → b ∉ y) ∧ (b ∈ x → a ∉ y) := by
      intro x hx y hy
      have hxy : x ++ y ∈ L := he ▸ Language.append_mem_mul hx hy
      rcases h_only _ hxy with h | h
      · exact ⟨fun _ hby => hab (h b (List.mem_append_right x hby)).symm,
          fun hbx _ => hab (h b (List.mem_append_left y hbx)).symm⟩
      · exact ⟨fun hax _ => hab (h a (List.mem_append_left y hax)),
          fun _ hay => hab (h a (List.mem_append_right x hay))⟩
    by_cases h₁a : ∃ x ∈ e₁.eval, a ∈ x
    · by_cases h₁b : ∃ x ∈ e₁.eval, b ∈ x
      · obtain ⟨x₁, hx₁, ha₁⟩ := h₁a
        obtain ⟨x₂, hx₂, hb₂⟩ := h₁b
        have he₂_one : e₂.eval = 1 := by
          ext y
          rw [Language.mem_one]
          refine ⟨fun hy => ?_, fun hy => hy ▸ hv0⟩
          cases y with
          | nil => rfl
          | cons c cs =>
            rcases h_only _ (hsub₂ hy) with h | h
            · exact absurd (List.mem_cons_self ..)
                (h c (List.mem_cons_self ..) ▸ (hno_mix x₂ hx₂ (c :: cs) hy).2 hb₂)
            · exact absurd (List.mem_cons_self ..)
                (h c (List.mem_cons_self ..) ▸ (hno_mix x₁ hx₁ (c :: cs) hy).1 ha₁)
        exact ih₁ (by rw [← mul_one e₁.eval, ← he₂_one]; exact he)
      · obtain ⟨x₁, hx₁, ha₁⟩ := h₁a
        have h₂b : ∀ y ∈ e₂.eval, b ∉ y := fun y hy => (hno_mix x₁ hx₁ y hy).1 ha₁
        have hbL : List.replicate k b ∈ e₁.eval * e₂.eval := by
          rw [he]; simpa only [mul_one] using hmem_b 1
        obtain ⟨x, hx, y, hy, hxy⟩ := Language.mem_mul.mp hbL
        have hb_in : b ∈ x ++ y := hxy ▸ List.mem_replicate.mpr ⟨by omega, rfl⟩
        rcases List.mem_append.mp hb_in with hbx | hby
        · exact h₁b ⟨x, hx, hbx⟩
        · exact h₂b y hy hby
    · by_cases h₁b : ∃ x ∈ e₁.eval, b ∈ x
      · obtain ⟨x₂, hx₂, hb₂⟩ := h₁b
        have h₂a : ∀ y ∈ e₂.eval, a ∉ y := fun y hy => (hno_mix x₂ hx₂ y hy).2 hb₂
        have haL : List.replicate k a ∈ e₁.eval * e₂.eval := by
          rw [he]; simpa only [mul_one] using hmem_a 1
        obtain ⟨x, hx, y, hy, hxy⟩ := Language.mem_mul.mp haL
        have ha_in : a ∈ x ++ y := hxy ▸ List.mem_replicate.mpr ⟨by omega, rfl⟩
        rcases List.mem_append.mp ha_in with hax | hay
        · exact h₁a ⟨x, hx, hax⟩
        · exact h₂a y hy hay
      · have he₁_one : e₁.eval = 1 := by
          ext x
          rw [Language.mem_one]
          refine ⟨fun hx => ?_, fun hx => hx ▸ hu0⟩
          cases x with
          | nil => rfl
          | cons c cs =>
            rcases h_only _ (hsub₁ hx) with h | h
            · exact absurd ⟨c :: cs, hx, h c (List.mem_cons_self ..) ▸ List.mem_cons_self ..⟩ h₁a
            · exact absurd ⟨c :: cs, hx, h c (List.mem_cons_self ..) ▸ List.mem_cons_self ..⟩ h₁b
        exact ih₂ (by rw [← one_mul e₂.eval, ← he₁_one]; exact he)

private lemma iSup_le_prod_kstar (S : List (Language α)) :
    (⨆ i : Fin S.length, S[i]) ≤ (S.map fun N => N∗).prod := by
  induction S with
  | nil =>
    intro x hx
    obtain ⟨i, _⟩ := Language.mem_iSup.mp (show x ∈ ⨆ i : Fin [].length, [][i] from hx)
    exact Fin.elim0 i
  | cons M Ms ih =>
    intro x hx
    obtain ⟨i, hi⟩ := Language.mem_iSup.mp
      (show x ∈ ⨆ i : Fin (M :: Ms).length, (M :: Ms)[i] from hx)
    change x ∈ M∗ * (Ms.map fun N => N∗).prod
    refine Fin.cases ?_ (fun j => ?_) i hi
    · intro hM
      have hM' : x ∈ M := hM
      rw [← List.append_nil x]
      exact Language.append_mem_mul (mem_kstar_of_mem hM') (nil_mem_prod_kstar Ms)
    · intro hMs
      have hMs' : x ∈ Ms[j] := hMs
      rw [← List.nil_append x]
      exact Language.append_mem_mul (Language.nil_mem_kstar M)
        (ih (Language.mem_iSup.mpr ⟨j, hMs'⟩))

private lemma prod_kstar_le_iSup_kstar (S : List (Language α)) :
    (S.map fun N => N∗).prod ≤ (⨆ i : Fin S.length, S[i])∗ := by
  induction S with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    exact one_le_kstar
  | cons M Ms ih =>
    simp only [List.map_cons, List.prod_cons]
    have h1 : M∗ ≤ (⨆ i : Fin (M :: Ms).length, (M :: Ms)[i])∗ :=
      kstar_mono fun x hx => Language.mem_iSup.mpr ⟨⟨0, Nat.zero_lt_succ _⟩, hx⟩
    have h2 : (Ms.map fun N => N∗).prod ≤ (⨆ i : Fin (M :: Ms).length, (M :: Ms)[i])∗ :=
      le_trans ih (kstar_mono fun x hx => by
        obtain ⟨j, hj⟩ := Language.mem_iSup.mp hx
        exact Language.mem_iSup.mpr ⟨⟨j.1 + 1, Nat.succ_lt_succ j.2⟩, hj⟩)
    exact le_trans (mul_le_mul' h1 h2) (by
      intro x hx
      obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.mp hx
      exact (kstar_eq_self_iff.mp (kstar_idem _)).2 u hu v hv)

/-- Every regular language over a finite alphabet is a finite union of languages in `ℒ_{(·, *)}`
(`main.tex:136-137, 910-911`). -/
theorem isRegular_eq_finite_union_concatStar [Finite α] {L : Language α} (hL : L.IsRegular) :
    ∃ (k : ℕ) (M : Fin k → Language α),
      (∀ i, M i ∈ langClass α {Op.concat, Op.star}) ∧ L = ⨆ i, M i := by
  obtain ⟨r, rfl⟩ := Cslib.Language.IsRegular.iff_regex.mp hL
  suffices ∀ r : RegularExpression α, ∃ S : List (Language α),
      (∀ M ∈ S, M ∈ langClass α {Op.concat, Op.star}) ∧
      r.matches' = ⨆ i : Fin S.length, S[i] by
    obtain ⟨S, hS, hr⟩ := this r
    exact ⟨S.length, fun i => S[i], fun i => hS S[i] (List.getElem_mem i.2), hr⟩
  intro r
  induction r with
  | zero =>
    refine ⟨[], fun _ h => (List.not_mem_nil h).elim, ?_⟩
    ext x
    simp only [RegularExpression.zero_def, RegularExpression.matches'_zero, Language.notMem_zero,
      Language.mem_iSup, List.length_nil, IsEmpty.exists_iff]
  | epsilon =>
    refine ⟨[1], fun M hM => (List.mem_singleton.mp hM) ▸ one_mem_langClass, ?_⟩
    ext x
    simp only [RegularExpression.one_def, RegularExpression.matches'_epsilon, Language.mem_iSup,
      List.length_singleton, Fin.exists_fin_one, Fin.isValue]
    rfl
  | char a =>
    refine ⟨[{[a]}], fun M hM => (List.mem_singleton.mp hM) ▸ singleton_mem_langClass [a], ?_⟩
    ext x
    simp only [RegularExpression.matches'_char, Language.mem_iSup, List.length_singleton,
      Fin.exists_fin_one, Fin.isValue]
    rfl
  | plus r₁ r₂ ih₁ ih₂ =>
    obtain ⟨S₁, hS₁, hr₁⟩ := ih₁
    obtain ⟨S₂, hS₂, hr₂⟩ := ih₂
    refine ⟨S₁ ++ S₂, fun M hM => (List.mem_append.mp hM).elim (hS₁ M) (hS₂ M), ?_⟩
    rw [RegularExpression.plus_def, RegularExpression.matches'_add, hr₁, hr₂]
    ext x
    simp only [Language.mem_add, Language.mem_iSup]
    constructor
    · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
      · refine ⟨⟨i.1, by rw [List.length_append]; omega⟩, ?_⟩
        change x ∈ (S₁ ++ S₂)[i.1]'(by rw [List.length_append]; omega)
        rwa [List.getElem_append_left i.2]
      · refine ⟨⟨S₁.length + j.1, by rw [List.length_append]; omega⟩, ?_⟩
        change x ∈ (S₁ ++ S₂)[S₁.length + j.1]'(by rw [List.length_append]; omega)
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simp only [Nat.add_sub_cancel_left]
        exact hj
    · rintro ⟨i, hi⟩
      by_cases hlt : i.1 < S₁.length
      · left
        refine ⟨⟨i.1, hlt⟩, ?_⟩
        change x ∈ (S₁ ++ S₂)[i.1]'i.2 at hi
        rwa [List.getElem_append_left hlt] at hi
      · right
        have hle : S₁.length ≤ i.1 := by omega
        have hlti : i.1 < S₁.length + S₂.length := by
          simpa only [List.length_append] using i.2
        refine ⟨⟨i.1 - S₁.length, by omega⟩, ?_⟩
        change x ∈ (S₁ ++ S₂)[i.1]'i.2 at hi
        rwa [List.getElem_append_right hle] at hi
  | comp r₁ r₂ ih₁ ih₂ =>
    obtain ⟨S₁, hS₁, hr₁⟩ := ih₁
    obtain ⟨S₂, hS₂, hr₂⟩ := ih₂
    let S := S₁.flatMap fun A => S₂.map fun B => A * B
    refine ⟨S, fun M hM => ?_, ?_⟩
    · obtain ⟨A, hA, hM'⟩ := List.mem_flatMap.mp hM
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hM'
      exact mem_langClass_concat (by simp) (hS₁ A hA) (hS₂ B hB)
    · rw [RegularExpression.comp_def, RegularExpression.matches'_mul, hr₁, hr₂]
      ext x
      simp only [Language.mem_mul, Language.mem_iSup]
      constructor
      · rintro ⟨u, ⟨i, hi⟩, v, ⟨j, hj⟩, rfl⟩
        have hmem : S₁[i] * S₂[j] ∈ S :=
          List.mem_flatMap.mpr ⟨S₁[i], List.getElem_mem i.2,
            List.mem_map.mpr ⟨S₂[j], List.getElem_mem j.2, rfl⟩⟩
        obtain ⟨k, hk⟩ := List.getElem_of_mem hmem
        exact ⟨⟨k, hk.1⟩, hk.2.symm ▸ Language.append_mem_mul hi hj⟩
      · rintro ⟨k, hk⟩
        have hmem : S[k] ∈ S := List.getElem_mem k.2
        obtain ⟨A, hA, hM'⟩ := List.mem_flatMap.mp hmem
        obtain ⟨B, hB, hAB⟩ := List.mem_map.mp hM'
        rw [← hAB] at hk
        obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.mp hk
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hA
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hB
        exact ⟨u, ⟨⟨i, hi⟩, hu⟩, v, ⟨⟨j, hj⟩, hv⟩, rfl⟩
  | star r ih =>
    obtain ⟨S, hS, hr⟩ := ih
    let P : Language α := ((S.map fun M => M∗).prod)∗
    have hP_mem : P ∈ langClass α {Op.concat, Op.star} := by
      refine mem_langClass_star (by simp) ?_
      clear hr
      induction S with
      | nil => exact one_mem_langClass
      | cons M Ms ihs =>
        simp only [List.map_cons, List.prod_cons]
        exact mem_langClass_concat (by simp)
          (mem_langClass_star (by simp) (hS M (List.mem_cons_self ..)))
          (ihs fun N hN => hS N (List.mem_cons_of_mem M hN))
    have hP_eq : (⨆ i : Fin S.length, S[i])∗ = P :=
      le_antisymm (kstar_mono (iSup_le_prod_kstar S))
        (kstar_le_kstar_iff.mpr (prod_kstar_le_iSup_kstar S))
    refine ⟨[P], fun M hM => (List.mem_singleton.mp hM) ▸ hP_mem, ?_⟩
    rw [RegularExpression.matches'_star, hr, hP_eq]
    ext x
    simp only [Language.mem_iSup, List.length_singleton, Fin.exists_fin_one, Fin.isValue]
    rfl

end UnionFree

/-! ### Section 3: `ℒ_{(·, ᶜ)} ⊂ IsStarFree` (Theorem 4, `main.tex:443-454`) -/

section ConcatCompl

variable {α : Type u}

/-- The witness language `W_Σ = ⋃_{c ∈ Σ} c Σ* c` of words of length `≥ 2` whose first and last
symbols coincide. For `Σ = {a, b}`, this is `(a Σ* a) ∪ (b Σ* b)` (`main.tex:451`). -/
def sameEndLang (α : Type u) : Language α :=
  { w : List α | ∃ c : α, ∃ u : List α, w = c :: (u ++ [c]) }

/-- Membership characterization of `sameEndLang`. -/
theorem mem_sameEndLang {w : List α} :
    w ∈ sameEndLang α ↔ ∃ c : α, ∃ u : List α, w = c :: (u ++ [c]) := by
  rfl

/-- Explicit binary specialization of `sameEndLang`: `(a Σ* a) ∪ (b Σ* b)` (`main.tex:451`). -/
theorem sameEndLang_bool_eq :
    sameEndLang Bool =
      {[false]} * ⊤ * {[false]} + {[true]} * ⊤ * {[true]} := by
  ext w
  simp only [sameEndLang, Language.mem_add, Language.mem_mul,
    mem_lang_singleton, mem_lang_top, true_and]
  constructor
  · rintro ⟨c, u, rfl⟩
    cases c
    · left
      exact ⟨false :: u, ⟨[false], rfl, u, rfl⟩, [false], rfl, rfl⟩
    · right
      exact ⟨true :: u, ⟨[true], rfl, u, rfl⟩, [true], rfl, rfl⟩
  · rintro (⟨_, ⟨_, rfl, u, rfl⟩, _, rfl, rfl⟩ | ⟨_, ⟨_, rfl, u, rfl⟩, _, rfl, rfl⟩)
    · exact ⟨false, u, rfl⟩
    · exact ⟨true, u, rfl⟩

/-- `sameEndLang α` is star-free over every finite alphabet `α`. -/
theorem sameEndLang_mem_starFree [Finite α] :
    Cslib.Language.IsStarFree (sameEndLang α) := by
  have heq : sameEndLang α = ⨆ c : α, {[c]} * ⊤ * {[c]} := by
    ext w
    simp only [sameEndLang, Language.mem_iSup, Language.mem_mul,
      mem_lang_singleton, mem_lang_top, true_and]
    constructor
    · rintro ⟨c, u, rfl⟩
      exact ⟨c, c :: u, ⟨[c], rfl, u, rfl⟩, [c], rfl, rfl⟩
    · rintro ⟨c, _, ⟨_, rfl, u, rfl⟩, _, rfl, rfl⟩
      exact ⟨c, u, rfl⟩
  rw [heq]
  exact Cslib.Language.IsStarFree.iSup fun c =>
    ((Cslib.Language.IsStarFree.char c).mul Cslib.Language.IsStarFree.top).mul
      (Cslib.Language.IsStarFree.char c)

/-- `sameEndLang α` cannot be factored nontrivially as `A * B`. -/
theorem sameEndLang_mul_trivial [Nontrivial α] {A B : Language α}
    (h : A * B = sameEndLang α) : A = 1 ∨ B = 1 := by
  have hnil : [] ∉ sameEndLang α := by
    rintro ⟨c, u, h'⟩
    simp only [reduceCtorEq] at h'
  have hnotboth : ¬ ([] ∈ A ∧ [] ∈ B) := fun ⟨hA, hB⟩ =>
    hnil (h ▸ (List.nil_append [] ▸ Language.append_mem_mul hA hB))
  by_cases hA0 : [] ∈ A
  · have hB0 : [] ∉ B := fun hB => hnotboth ⟨hA0, hB⟩
    have hB_end : ∀ c : α, ∃ y ∈ B, ∃ v : List α, y = v ++ [c] := by
      intro c
      have hcc : [c, c] ∈ A * B := h.symm ▸ ⟨c, [], rfl⟩
      obtain ⟨x, _, y, hy, hxy⟩ := Language.mem_mul.mp hcc
      cases y with
      | nil => exact absurd hy hB0
      | cons d ds =>
        have hne : d :: ds ≠ [] := List.cons_ne_nil d ds
        have hlast : (d :: ds).getLast hne = c := by
          have h1 : (x ++ d :: ds).getLast (List.append_ne_nil_of_right_ne_nil x hne) = c := by
            simp only [hxy, List.getLast_cons_cons, List.getLast_singleton]
          rwa [List.getLast_append_of_ne_nil _ hne] at h1
        refine ⟨d :: ds, hy, (d :: ds).dropLast, ?_⟩
        rw [← hlast, List.dropLast_append_getLast hne]
    left
    ext x
    rw [Language.mem_one]
    refine ⟨fun hx => ?_, fun hx => hx ▸ hA0⟩
    cases x with
    | nil => rfl
    | cons a as =>
      obtain ⟨b, hab⟩ := exists_ne a
      obtain ⟨y, hy, v, rfl⟩ := hB_end b
      have hmem : (a :: as) ++ (v ++ [b]) ∈ sameEndLang α := h ▸ Language.append_mem_mul hx hy
      obtain ⟨c, u, hcu⟩ := hmem
      have hhead : c = a := by
        have := congrArg List.head? hcu
        simpa only [List.cons_append, List.head?_cons, Option.some.injEq] using this.symm
      have hlast : c = b := by
        have hcu' : a :: ((as ++ v) ++ [b]) = c :: (u ++ [c]) := by
          simpa only [List.cons_append, List.append_assoc] using hcu
        have := congrArg List.getLast? hcu'
        rw [getLast?_cons_append_singleton, getLast?_cons_append_singleton,
          Option.some.injEq] at this
        exact this.symm
      exact absurd (hhead.symm.trans hlast) hab.symm
  · by_cases hB0 : [] ∈ B
    · have hA_start : ∀ c : α, ∃ x ∈ A, ∃ u : List α, x = c :: u := by
        intro c
        have hcc : [c, c] ∈ A * B := h.symm ▸ ⟨c, [], rfl⟩
        obtain ⟨x, hx, y, _, hxy⟩ := Language.mem_mul.mp hcc
        cases x with
        | nil => exact absurd hx hA0
        | cons d ds =>
          have hd : d = c := by
            have := congrArg List.head? hxy
            simpa only [List.cons_append, List.head?_cons, Option.some.injEq] using this
          exact ⟨d :: ds, hx, ds, hd ▸ rfl⟩
      right
      ext y
      rw [Language.mem_one]
      refine ⟨fun hy => ?_, fun hy => hy ▸ hB0⟩
      cases y with
      | nil => rfl
      | cons d ds =>
        let b := (d :: ds).getLast (List.cons_ne_nil d ds)
        obtain ⟨a, hab⟩ := exists_ne b
        obtain ⟨x, hx, u, rfl⟩ := hA_start a
        have hmem : (a :: u) ++ (d :: ds) ∈ sameEndLang α := h ▸ Language.append_mem_mul hx hy
        obtain ⟨c, w, hcw⟩ := hmem
        have hhead : c = a := by
          have := congrArg List.head? hcw
          simpa only [List.cons_append, List.head?_cons, Option.some.injEq] using this.symm
        have hlast : c = b := by
          have := congrArg List.getLast? hcw
          have h1 : ((a :: u) ++ (d :: ds)).getLast? = some b := by
            rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil d ds),
              List.getLast?_eq_some_getLast (List.cons_ne_nil d ds)]
          rw [h1, getLast?_cons_append_singleton, Option.some.injEq] at this
          exact this.symm
        exact absurd (hhead.symm.trans hlast) hab
    · exfalso
      obtain ⟨a, b, hab⟩ := exists_pair_ne α
      have haa : [a, a] ∈ A * B := h.symm ▸ ⟨a, [], rfl⟩
      obtain ⟨x₁, hx₁, y₁, hy₁, hxy₁⟩ := Language.mem_mul.mp haa
      have hx₁a : x₁ = [a] := by
        cases x₁ with
        | nil => exact absurd hx₁ hA0
        | cons c cs =>
          cases cs with
          | nil =>
            have hc : c = a := by
              have := congrArg List.head? hxy₁
              simpa only [List.cons_append, List.head?_cons, Option.some.injEq] using this
            rw [hc]
          | cons d ds =>
            have hlen := congrArg List.length hxy₁
            simp only [List.length_append, List.length_cons, List.length_nil] at hlen
            cases y₁ with
            | nil => exact absurd hy₁ hB0
            | cons _ _ => simp only [List.length_cons] at hlen; omega
      have hbb : [b, b] ∈ A * B := h.symm ▸ ⟨b, [], rfl⟩
      obtain ⟨x₂, hx₂, y₂, hy₂, hxy₂⟩ := Language.mem_mul.mp hbb
      have hy₂b : y₂ = [b] := by
        cases y₂ with
        | nil => exact absurd hy₂ hB0
        | cons c cs =>
          cases cs with
          | nil =>
            have hc : c = b := by
              have := congrArg List.getLast? hxy₂
              rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil c [])] at this
              simpa only [List.getLast?_singleton, List.getLast?_cons_cons,
                Option.some.injEq] using this
            rw [hc]
          | cons d ds =>
            have hlen := congrArg List.length hxy₂
            simp only [List.length_append, List.length_cons, List.length_nil] at hlen
            cases x₂ with
            | nil => exact absurd hx₂ hA0
            | cons _ _ => simp only [List.length_cons] at hlen; omega
      have hab_mem : [a, b] ∈ sameEndLang α := by
        have : x₁ ++ y₂ = [a, b] := by rw [hx₁a, hy₂b]; rfl
        exact h ▸ (this ▸ Language.append_mem_mul hx₁ hy₂)
      obtain ⟨c, u, hcu⟩ := hab_mem
      have hlen := congrArg List.length hcu
      simp only [List.length_cons, List.length_append, List.length_nil] at hlen
      have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hu
      simp only [List.nil_append, List.cons.injEq, and_true] at hcu
      exact hab (hcu.1.trans hcu.2.symm)

/-- The complement `(sameEndLang α)ᶜ` cannot be factored nontrivially as `A * B`. -/
theorem compl_sameEndLang_mul_trivial {A B : Language α}
    (h : A * B = (sameEndLang α)ᶜ) : A = 1 ∨ B = 1 := by
  have hnil : [] ∈ A * B := by
    rw [h]
    rintro ⟨c, u, h'⟩
    simp only [reduceCtorEq] at h'
  obtain ⟨u0, hu0, v0, hv0, huv0⟩ := Language.mem_mul.mp hnil
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp huv0
  have hletter : ∀ c : α, ([c] ∈ A ∨ [c] ∈ B) ∧ ¬ ([c] ∈ A ∧ [c] ∈ B) := by
    intro c
    constructor
    · have hc : [c] ∈ A * B := by
        rw [h]
        rintro ⟨d, u, h'⟩
        have := congrArg List.length h'
        simp only [List.length_cons, List.length_append, List.length_nil] at this
        omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Language.mem_mul.mp hc
      cases x with
      | nil => right; simpa only [List.nil_append] using hxy ▸ hy
      | cons d ds =>
        have hlen := congrArg List.length hxy
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        have hds : ds = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hy0 : y = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hds; subst hy0
        left; simpa only [List.append_nil] using hxy ▸ hx
    · rintro ⟨hA, hB⟩
      have hcc : [c, c] ∈ (sameEndLang α)ᶜ := h ▸ Language.append_mem_mul hA hB
      exact hcc ⟨c, [], rfl⟩
  by_cases hAllA : ∀ c : α, [c] ∈ A
  · right
    ext y
    rw [Language.mem_one]
    refine ⟨fun hy => ?_, fun hy => hy ▸ hv0⟩
    cases y with
    | nil => rfl
    | cons d ds =>
      let c := (d :: ds).getLast (List.cons_ne_nil d ds)
      have hmem : [c] ++ (d :: ds) ∈ (sameEndLang α)ᶜ :=
        h ▸ Language.append_mem_mul (hAllA c) hy
      apply False.elim (hmem ⟨c, (d :: ds).dropLast, ?_⟩)
      simp only [List.singleton_append]
      congr 1
      exact (List.dropLast_append_getLast (List.cons_ne_nil d ds)).symm
  · by_cases hAllB : ∀ c : α, [c] ∈ B
    · left
      ext x
      rw [Language.mem_one]
      refine ⟨fun hx => ?_, fun hx => hx ▸ hu0⟩
      cases x with
      | nil => rfl
      | cons c cs =>
        have hmem : (c :: cs) ++ [c] ∈ (sameEndLang α)ᶜ :=
          h ▸ Language.append_mem_mul hx (hAllB c)
        exact False.elim (hmem ⟨c, cs, rfl⟩)
    · exfalso
      push Not at hAllA hAllB
      obtain ⟨b, hbA⟩ := hAllA
      obtain ⟨a, haB⟩ := hAllB
      have haA : [a] ∈ A := (hletter a).1.resolve_right haB
      have hbB : [b] ∈ B := (hletter b).1.resolve_left hbA
      have hab : a ≠ b := fun hEq => hbA (hEq ▸ haA)
      have hba : [b, a] ∈ A * B := by
        rw [h]
        rintro ⟨c, u, hcu⟩
        have hlen := congrArg List.length hcu
        simp only [List.length_cons, List.length_append, List.length_nil] at hlen
        have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hu
        simp only [List.nil_append, List.cons.injEq, and_true] at hcu
        exact hab (hcu.2.trans hcu.1.symm)
      obtain ⟨x, hx, y, hy, hxy⟩ := Language.mem_mul.mp hba
      cases x with
      | nil =>
        have hyba : y = [b, a] := by simpa only [List.nil_append] using hxy
        have haba : [a] ++ y ∈ (sameEndLang α)ᶜ := h ▸ Language.append_mem_mul haA hy
        rw [hyba] at haba
        exact haba ⟨a, [b], rfl⟩
      | cons c cs =>
        cases cs with
        | nil =>
          have hc : c = b := by
            have := congrArg List.head? hxy
            simpa only [List.cons_append, List.head?_cons, Option.some.injEq] using this
          exact hbA (hc ▸ hx)
        | cons d ds =>
          have hlen := congrArg List.length hxy
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen
          have hds : ds = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hy0 : y = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hds; subst hy0
          have hxba : [c, d] = [b, a] := by simpa only [List.append_nil] using hxy
          have hbab : [c, d] ++ [b] ∈ (sameEndLang α)ᶜ := h ▸ Language.append_mem_mul hx hbB
          rw [hxba] at hbab
          exact hbab ⟨b, [a], rfl⟩

/-- `sameEndLang α` is not in `ℒ_{(·, ᶜ)}` whenever `|α| ≥ 2` (`main.tex:443-454`). -/
theorem sameEndLang_notMem_concatCompl [Nontrivial α] :
    sameEndLang α ∉ langClass α {Op.concat, Op.compl} := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have hinfW : ¬ Set.Finite (sameEndLang α : Set (List α)) := by
    intro hfin
    let f : ℕ → List α := fun n => a :: (List.replicate n a ++ [a])
    have hinj : Function.Injective f := by
      intro m n h
      have := congrArg List.length h
      simp only [f, List.length_cons, List.length_append, List.length_replicate,
        List.length_nil] at this
      omega
    exact Set.infinite_range_of_injective hinj
      (hfin.subset (by rintro _ ⟨n, rfl⟩; exact ⟨a, List.replicate n a, rfl⟩))
  have hinfC : ¬ Set.Finite ((sameEndLang α)ᶜ : Set (List α)) := by
    intro hfin
    let f : ℕ → List α := fun n => a :: (List.replicate n a ++ [b])
    have hinj : Function.Injective f := by
      intro m n h
      have := congrArg List.length h
      simp only [f, List.length_cons, List.length_append, List.length_replicate,
        List.length_nil] at this
      omega
    refine Set.infinite_range_of_injective hinj (hfin.subset ?_)
    rintro _ ⟨n, rfl⟩ ⟨c, u, hcu⟩
    have hhead : c = a := by
      have := congrArg List.head? hcu
      simpa only [f, List.head?_cons, Option.some.injEq] using this.symm
    have hlast : c = b := by
      have := congrArg List.getLast? hcu
      simp only [f] at this
      rw [getLast?_cons_append_singleton, getLast?_cons_append_singleton,
        Option.some.injEq] at this
      exact this.symm
    exact hab (hhead.symm.trans hlast)
  intro hmem
  obtain ⟨e, he⟩ := mem_langClass_iff.mp hmem
  have hboth : ∀ e : SubregularExpr α {Op.concat, Op.compl},
      e.eval ≠ sameEndLang α ∧ e.eval ≠ (sameEndLang α)ᶜ := by
    intro e
    induction e with
    | lit F =>
      rw [SubregularExpr.eval_lit]
      exact ⟨fun h => hinfW (h ▸ F.finite_toSet), fun h => hinfC (h ▸ F.finite_toSet)⟩
    | union h => exact absurd h (by simp)
    | inter h => exact absurd h (by simp)
    | star h => exact absurd h (by simp)
    | compl _ e₁ ih =>
      rw [SubregularExpr.eval_compl]
      refine ⟨fun h => ih.2 ?_, fun h => ih.1 ?_⟩
      · rw [← Language.compl_compl e₁.eval, h]
      · rw [← Language.compl_compl e₁.eval, h, Language.compl_compl]
    | concat _ e₁ e₂ ih₁ ih₂ =>
      rw [SubregularExpr.eval_concat]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases sameEndLang_mul_trivial h with h1 | h2
        · exact ih₂.1 (by rw [← one_mul e₂.eval, ← h1]; exact h)
        · exact ih₁.1 (by rw [← mul_one e₁.eval, ← h2]; exact h)
      · rcases compl_sameEndLang_mul_trivial h with h1 | h2
        · exact ih₂.2 (by rw [← one_mul e₂.eval, ← h1]; exact h)
        · exact ih₁.2 (by rw [← mul_one e₁.eval, ← h2]; exact h)
  exact (hboth e).1 he

/-- **Theorem 4 (`main.tex:443-447`)**: over any finite alphabet of size at least 2,
`ℒ_{(·, ᶜ)}` is a proper subclass of the star-free languages `Cslib.Language.IsStarFree`. -/
theorem concatCompl_ssubset_starFree [Finite α] [Nontrivial α] :
    langClass α {Op.concat, Op.compl} ⊂ { L : Language α | Cslib.Language.IsStarFree L } := by
  rw [← langClass_union_concat_compl_eq_starFree]
  refine Set.ssubset_iff_subset_ne.mpr
    ⟨langClass_mono (by intro x hx; simp at hx ⊢; tauto), ?_⟩
  intro hEq
  have hmem : sameEndLang α ∈ langClass α {Op.concat, Op.compl} := by
    rw [hEq, langClass_union_concat_compl_eq_starFree]
    exact sameEndLang_mem_starFree
  exact sameEndLang_notMem_concatCompl hmem

end ConcatCompl

/-! ### Section 3: `ℒ_{(*, ᶜ)}` Collapse to at Most 3 Stars and 3 Complements (Theorem 5) -/

section StarCompl

variable {α : Type u}

/-- Kuratowski closure-complement identity for Kleene star:
`((((((L*)ᶜ)*)ᶜ)*)ᶜ)* = ((L*)ᶜ)*` for every language `L`. -/
theorem kstar_compl_seven_eq_three (L : Language α) :
    ((((((L∗)ᶜ)∗)ᶜ)∗)ᶜ)∗ = ((L∗)ᶜ)∗ := by
  let M : Language α := L∗
  let N : Language α := Mᶜ∗
  let K : Language α := Nᶜ
  let M' : Language α := K∗
  have hKM : K ≤ M := by
    have h1 : Mᶜ ≤ N := le_kstar
    have h2 : Nᶜ ≤ Mᶜᶜ := compl_le_compl h1
    simpa only [Language.compl_compl] using h2
  have hM'M : M' ≤ M := by
    have h1 : K∗ ≤ M∗ := kstar_mono hKM
    simpa only [M, kstar_idem] using h1
  apply le_antisymm
  · refine kstar_le_kstar_iff.mpr ?_
    have h1 : K ≤ M' := le_kstar
    have h2 : M'ᶜ ≤ Kᶜ := compl_le_compl h1
    simpa only [K, Language.compl_compl] using h2
  · exact kstar_mono (compl_le_compl hM'M)

/-- Exact 8-form classification of `ℒ_{(*, ᶜ)}`: every language in `ℒ_{(*, ᶜ)}` is one of
`F`, `Fᶜ`, `F∗`, `(F∗)ᶜ`, `((F∗)ᶜ)∗`, `(((F∗)ᶜ)∗)ᶜ`, `((((F∗)ᶜ)∗)ᶜ)∗`, or `(((((F∗)ᶜ)∗)ᶜ)∗)ᶜ`
for some finite language `F`. -/
theorem starCompl_normalForm {L : Language α}
    (hL : L ∈ langClass α {Op.star, Op.compl}) :
    ∃ F : Language α, Set.Finite (F : Set (List α)) ∧
      (L = F ∨ L = Fᶜ ∨ L = F∗ ∨ L = (F∗)ᶜ ∨ L = ((F∗)ᶜ)∗ ∨ L = (((F∗)ᶜ)∗)ᶜ ∨
        L = ((((F∗)ᶜ)∗)ᶜ)∗ ∨ L = (((((F∗)ᶜ)∗)ᶜ)∗)ᶜ) := by
  let P : Language α → Prop := fun M =>
    ∃ F : Language α, Set.Finite (F : Set (List α)) ∧
      (M = F ∨ M = Fᶜ ∨ M = F∗ ∨ M = (F∗)ᶜ ∨ M = ((F∗)ᶜ)∗ ∨ M = (((F∗)ᶜ)∗)ᶜ ∨
        M = ((((F∗)ᶜ)∗)ᶜ)∗ ∨ M = (((((F∗)ᶜ)∗)ᶜ)∗)ᶜ)
  refine langClass_induction (P := P)
    (fun M hM => ⟨M, hM, Or.inl rfl⟩)
    (fun h => by simp at h)
    (fun h => by simp at h)
    (fun _ M ⟨F, hF, hcase⟩ => by
      rcases hcase with hEq | hEq | hEq | hEq | hEq | hEq | hEq | hEq
      · exact ⟨F, hF, Or.inr (Or.inl (hEq ▸ rfl))⟩
      · exact ⟨F, hF, Or.inl (by rw [hEq, Language.compl_compl])⟩
      · exact ⟨F, hF, Or.inr (Or.inr (Or.inr (Or.inl (hEq ▸ rfl))))⟩
      · exact ⟨F, hF, Or.inr (Or.inr (Or.inl (by rw [hEq, Language.compl_compl])))⟩
      · exact ⟨F, hF, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hEq ▸ rfl))))))⟩
      · exact ⟨F, hF, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (by rw [hEq, Language.compl_compl])))))⟩
      · exact ⟨F, hF, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hEq ▸ rfl)))))))⟩
      · exact ⟨F, hF, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (by rw [hEq, Language.compl_compl])))))))⟩)
    (fun h => by simp at h)
    (fun _ M ⟨F, hF, hcase⟩ => by
      rcases hcase with hEq | hEq | hEq | hEq | hEq | hEq | hEq | hEq
      · exact ⟨F, hF, Or.inr (Or.inr (Or.inl (hEq ▸ rfl)))⟩
      · rw [hEq]
        let G : Language α := ((Fᶜ)∗)ᶜ
        have hsub : Set.Subset (G : Set (List α)) (F : Set (List α)) := by
          intro w hw
          by_contra hwF
          exact hw (mem_kstar_of_mem (L := Fᶜ) hwF)
        exact ⟨G, hF.subset hsub, Or.inr (Or.inl (Language.compl_compl _).symm)⟩
      · exact ⟨F, hF, Or.inr (Or.inr (Or.inl (by rw [hEq, kstar_idem])))⟩
      · exact ⟨F, hF, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hEq ▸ rfl)))))⟩
      · exact ⟨F, hF, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hEq, kstar_idem])))))⟩
      · exact ⟨F, hF, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hEq ▸ rfl)))))))⟩
      · exact ⟨F, hF, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (by rw [hEq, kstar_idem])))))))⟩
      · exact ⟨F, hF, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (by rw [hEq]; exact kstar_compl_seven_eq_three F)))))⟩)
    hL

/-- **Theorem 5 (`main.tex:468-473`)**: every language in `ℒ_{(*, ᶜ)}` can be represented by an
expression containing at most three applications of Kleene star and three applications of
complementation. -/
theorem starCompl_atMost_three_ops {L : Language α}
    (hL : L ∈ langClass α {Op.star, Op.compl}) :
    ∃ e : SubregularExpr α {Op.star, Op.compl},
      e.starCount ≤ 3 ∧ e.complCount ≤ 3 ∧ e.eval = L := by
  obtain ⟨F, hF, hcase⟩ := starCompl_normalForm hL
  let eF : SubregularExpr α {Op.star, Op.compl} := SubregularExpr.lit hF.toFinset
  have heF : eF.eval = F := by
    rw [SubregularExpr.eval_lit]
    exact Set.Finite.coe_toFinset hF
  have hs : Op.star ∈ ({Op.star, Op.compl} : Set Op) := by simp
  have hc : Op.compl ∈ ({Op.star, Op.compl} : Set Op) := by simp
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨eF, by simp [eF], by simp [eF], heF⟩
  · exact ⟨SubregularExpr.compl hc eF, by simp [eF], by simp [eF], by simp [heF]⟩
  · exact ⟨SubregularExpr.star hs eF, by simp [eF], by simp [eF], by simp [heF]⟩
  · exact ⟨SubregularExpr.compl hc (SubregularExpr.star hs eF),
      by simp [eF], by simp [eF], by simp [heF]⟩
  · exact ⟨SubregularExpr.star hs (SubregularExpr.compl hc (SubregularExpr.star hs eF)),
      by simp [eF], by simp [eF], by simp [heF]⟩
  · exact ⟨SubregularExpr.compl hc
      (SubregularExpr.star hs (SubregularExpr.compl hc (SubregularExpr.star hs eF))),
      by simp [eF], by simp [eF], by simp [heF]⟩
  · exact ⟨SubregularExpr.star hs (SubregularExpr.compl hc
      (SubregularExpr.star hs (SubregularExpr.compl hc (SubregularExpr.star hs eF)))),
      by simp [eF], by simp [eF], by simp [heF]⟩
  · exact ⟨SubregularExpr.compl hc (SubregularExpr.star hs (SubregularExpr.compl hc
      (SubregularExpr.star hs (SubregularExpr.compl hc (SubregularExpr.star hs eF))))),
      by simp [eF], by simp [eF], by simp [heF]⟩

/-- Structural corollary of `starCompl_normalForm`: every language in `ℒ_{(*, ᶜ)}` is finite,
cofinite, a submonoid (`L∗ = L`), or the complement of a submonoid (`(Lᶜ)∗ = Lᶜ`). -/
theorem starCompl_dichotomy {L : Language α}
    (hL : L ∈ langClass α {Op.star, Op.compl}) :
    Set.Finite (L : Set (List α)) ∨ Set.Finite (Lᶜ : Set (List α)) ∨
      L∗ = L ∨ (Lᶜ)∗ = Lᶜ := by
  obtain ⟨F, hF, hcase⟩ := starCompl_normalForm hL
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl hF
  · exact Or.inr (Or.inl (by
      have hcc : ((Fᶜ : Language α)ᶜ : Set (List α)) = (F : Set (List α)) :=
        Language.compl_compl F
      rw [hcc]; exact hF))
  · exact Or.inr (Or.inr (Or.inl (kstar_idem F)))
  · exact Or.inr (Or.inr (Or.inr (by rw [Language.compl_compl, kstar_idem])))
  · exact Or.inr (Or.inr (Or.inl (kstar_idem _)))
  · exact Or.inr (Or.inr (Or.inr (by rw [Language.compl_compl, kstar_idem])))
  · exact Or.inr (Or.inr (Or.inl (kstar_idem _)))
  · exact Or.inr (Or.inr (Or.inr (by rw [Language.compl_compl, kstar_idem])))

end StarCompl

/-! ### Section 3: `ℒ_{(∩, *)}` Normal Forms (Theorems 6 and 7) -/

section InterStar

variable {α : Type u}

/-- Every indexed intersection of starred languages is closed under Kleene star. -/
theorem iInf_kstar_kstar {ι : Type*} (L : ι → Language α) :
    (⨅ i, (L i)∗)∗ = ⨅ i, (L i)∗ := by
  rw [kstar_eq_self_iff]
  refine ⟨?_, fun x hx y hy => ?_⟩
  · rw [mem_lang_iInf]
    exact fun i => Language.nil_mem_kstar (L i)
  · rw [mem_lang_iInf] at hx hy ⊢
    intro i
    exact (kstar_eq_self_iff.mp (kstar_idem (L i))).2 x (hx i) y (hy i)

/-- **Theorem 6 (`main.tex:488-496`)**: every language in `ℒ_{(∩, *)}` is either finite or can be
represented as `⨅ i : Fin k, (F i)∗` with `k ≥ 1` and each `F i` finite. -/
theorem mem_interStar_iff {L : Language α} :
    L ∈ langClass α {Op.inter, Op.star} ↔
      Set.Finite (L : Set (List α)) ∨
        ∃ (k : ℕ), 0 < k ∧ ∃ F : Fin k → Language α,
          (∀ i, Set.Finite (F i : Set (List α))) ∧ L = ⨅ i, (F i)∗ := by
  constructor
  · intro hL
    let P : Language α → Prop := fun M =>
      Set.Finite (M : Set (List α)) ∨
        ∃ (k : ℕ), 0 < k ∧ ∃ F : Fin k → Language α,
          (∀ i, Set.Finite (F i : Set (List α))) ∧ M = ⨅ i, (F i)∗
    refine langClass_induction (P := P)
      (fun M hM => Or.inl hM)
      (fun h => by simp at h)
      (fun _ M₁ M₂ ih₁ ih₂ => by
        rcases ih₁ with h₁ | ⟨k₁, hk₁, F₁, hF₁, rfl⟩
        · exact Or.inl (h₁.subset Set.inter_subset_left)
        · rcases ih₂ with h₂ | ⟨k₂, hk₂, F₂, hF₂, rfl⟩
          · exact Or.inl (h₂.subset Set.inter_subset_right)
          · refine Or.inr ⟨k₁ + k₂, by omega, Fin.append F₁ F₂, ?_, ?_⟩
            · intro i
              refine Fin.addCases (fun j => ?_) (fun j => ?_) i
              · simpa only [Fin.append_left] using hF₁ j
              · simpa only [Fin.append_right] using hF₂ j
            · ext x
              simp only [Language.mem_inf, mem_lang_iInf]
              constructor
              · rintro ⟨h1, h2⟩ i
                refine Fin.addCases (fun j => ?_) (fun j => ?_) i
                · simpa only [Fin.append_left] using h1 j
                · simpa only [Fin.append_right] using h2 j
              · intro h
                exact ⟨fun j => by simpa only [Fin.append_left] using h (Fin.castAdd k₂ j),
                  fun j => by simpa only [Fin.append_right] using h (Fin.natAdd k₁ j)⟩)
      (fun h => by simp at h)
      (fun h => by simp at h)
      (fun _ M ih => by
        rcases ih with hM | ⟨k, hk, F, hF, rfl⟩
        · refine Or.inr ⟨1, Nat.zero_lt_one, fun _ => M, fun _ => hM, ?_⟩
          ext x
          rw [mem_lang_iInf]
          exact ⟨fun hx _ => hx, fun hx => hx 0⟩
        · exact Or.inr ⟨k, hk, F, hF, iInf_kstar_kstar F⟩)
      hL
  · rintro (hfin | ⟨k, hk, F, hF, rfl⟩)
    · exact mem_langClass_of_finite hfin
    · cases k with
      | zero => omega
      | succ k =>
        clear hk
        induction k with
        | zero =>
          have heq : (⨅ i : Fin 1, (F i)∗) = (F 0)∗ := by
            ext x
            rw [mem_lang_iInf]
            exact ⟨fun h => h 0, fun h i => Subsingleton.elim i 0 ▸ h⟩
          rw [heq]
          exact mem_langClass_star (by simp) (mem_langClass_of_finite (hF 0))
        | succ k ih =>
          have heq : (⨅ i : Fin (k + 2), (F i)∗) =
              (⨅ i : Fin (k + 1), (F i.castSucc)∗) ⊓ (F (Fin.last (k + 1)))∗ := by
            ext x
            simp only [Language.mem_inf, mem_lang_iInf]
            constructor
            · intro h
              exact ⟨fun i => h i.castSucc, h (Fin.last (k + 1))⟩
            · rintro ⟨h1, h2⟩ i
              refine Fin.lastCases ?_ (fun j => h1 j) i
              exact h2
          rw [heq]
          exact mem_langClass_inter (by simp)
            (ih (fun i => F i.castSucc) (fun i => hF i.castSucc))
            (mem_langClass_star (by simp) (mem_langClass_of_finite (hF (Fin.last (k + 1)))))

/-- Every infinite language in `ℒ_{(∩, *)}` is a submonoid (`L∗ = L`), hence contains `[]`. -/
theorem kstar_eq_self_of_infinite_mem_interStar {L : Language α}
    (hL : L ∈ langClass α {Op.inter, Op.star}) (hinf : ¬ Set.Finite (L : Set (List α))) :
    L∗ = L := by
  rcases mem_interStar_iff.mp hL with hfin | ⟨_, _, F, _, rfl⟩
  · exact absurd hfin hinf
  · exact iInf_kstar_kstar F

/-- Every submonoid of a unary free monoid `List α` (`[Unique α]`) is finitely generated:
`L∗ = L → ∃ F finite, L = F∗`. -/
theorem unary_submonoid_finitely_generated [Unique α] {L : Language α} (hL : L∗ = L) :
    ∃ F : Language α, Set.Finite (F : Set (List α)) ∧ L = F∗ := by
  classical
  let a : α := default
  have hrep : ∀ w : List α, w = List.replicate w.length a := fun w => by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.getElem_replicate]
    exact Subsingleton.elim _ _
  let S : Set ℕ := { n | List.replicate n a ∈ L }
  by_cases hpos : ∃ d ∈ S, 0 < d
  · obtain ⟨d, hdS, hdpos⟩ := hpos
    let pick : Fin d → Option ℕ := fun r =>
      if h : ∃ n ∈ S, n % d = r.1 then some (Nat.find h) else none
    let gens : Set ℕ := {d} ∪ { m | ∃ r : Fin d, pick r = some m }
    have hgens_fin : gens.Finite := by
      refine (Set.finite_singleton d).union ?_
      have hsub : { m | ∃ r : Fin d, pick r = some m } ⊆
          (fun r : Fin d => (pick r).getD 0) '' Set.univ := by
        rintro m ⟨r, hr⟩
        exact ⟨r, trivial, by simp [hr]⟩
      exact (Set.finite_univ.image _).subset hsub
    have hgens_sub : gens ⊆ S := by
      rintro m (rfl | ⟨r, hr⟩)
      · exact hdS
      · simp only [pick] at hr
        split_ifs at hr with hex
        have hm : Nat.find hex = m := Option.some.inj hr
        exact hm ▸ (Nat.find_spec hex).1
    let F : Language α := (fun n => List.replicate n a) '' gens
    refine ⟨F, hgens_fin.image _, le_antisymm ?_ ?_⟩
    · intro w hw
      have hn : w.length ∈ S := by
        change List.replicate w.length a ∈ L
        rwa [← hrep w]
      rw [hrep w]
      have hr : w.length % d < d := Nat.mod_lt _ hdpos
      let r : Fin d := ⟨w.length % d, hr⟩
      have hex : ∃ n ∈ S, n % d = r.1 := ⟨w.length, hn, rfl⟩
      let m := Nat.find hex
      have hm_spec := Nat.find_spec hex
      have hm_le : m ≤ w.length := Nat.find_min' hex ⟨hn, rfl⟩
      have hm_gen : m ∈ gens := Or.inr ⟨r, by simp [pick, hex, m]⟩
      have hdvd : d ∣ (w.length - m) :=
        (Nat.modEq_iff_dvd' hm_le).mp hm_spec.2
      obtain ⟨q, hq⟩ := hdvd
      have hlen_eq : w.length = m + d * q := by omega
      rw [hlen_eq, List.replicate_add]
      have hm_mem : List.replicate m a ∈ F∗ := mem_kstar_of_mem ⟨m, hm_gen, rfl⟩
      have hq_mem : List.replicate (d * q) a ∈ F∗ := by
        have hd_mem : List.replicate d a ∈ F := ⟨d, Or.inl rfl, rfl⟩
        rw [replicate_mul_eq_flatten_replicate a d q]
        exact flatten_replicate_mem_kstar hd_mem q
      exact (kstar_eq_self_iff.mp (kstar_idem F)).2 _ hm_mem _ hq_mem
    · rw [← hL]
      refine kstar_mono ?_
      rintro _ ⟨m, hm, rfl⟩
      exact hgens_sub hm
  · refine ⟨0, Set.finite_empty, ?_⟩
    ext w
    rw [hrep w]
    constructor
    · intro hw
      have hw0 : w.length = 0 := by
        by_contra hne
        exact hpos ⟨w.length, hrep w ▸ hw, by omega⟩
      rw [hw0, List.replicate_zero]
      exact Language.nil_mem_kstar 0
    · intro hw
      obtain ⟨T, hT, hTmem⟩ := Language.mem_kstar.mp hw
      have hTnil : T = [] := by
        cases T with
        | nil => rfl
        | cons x _ => exact absurd (hTmem x (List.mem_cons_self ..)) (Language.notMem_zero x)
      rw [hTnil, List.flatten_nil] at hT
      rw [hT]
      exact hL ▸ Language.nil_mem_kstar L

/-- **Theorem 7 (`main.tex:504-509`)**: every unary language in `ℒ_{(∩, *)}` is either finite or
can be represented as `F∗` for some finite language `F`. -/
theorem mem_interStar_unary_iff [Unique α] {L : Language α} :
    L ∈ langClass α {Op.inter, Op.star} ↔
      Set.Finite (L : Set (List α)) ∨
        ∃ F : Language α, Set.Finite (F : Set (List α)) ∧ L = F∗ := by
  constructor
  · intro hL
    by_cases hfin : Set.Finite (L : Set (List α))
    · exact Or.inl hfin
    · exact Or.inr (unary_submonoid_finitely_generated
        (kstar_eq_self_of_infinite_mem_interStar hL hfin))
  · rintro (hfin | ⟨F, hF, rfl⟩)
    · exact mem_langClass_of_finite hfin
    · exact mem_langClass_star (by simp) (mem_langClass_of_finite hF)

end InterStar

end Papers.arxiv_2608_24244
