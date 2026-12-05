module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Zhicong Lin, Yongzhou Wen, Sherry H. F. Yan, "Bijective proofs of several conjectures on
   Jacobi permutations", arXiv:2608.11771, https://arxiv.org/abs/2608.11771. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2608_11771.FoataHanBijection
public import Papers.arxiv_2608_11771.KppForestBijection
public import Papers.arxiv_2608_11771.MainBijectionOmega
public import Papers.arxiv_2608_11771.SimsunPsiBijection

import Mathlib.Data.List.TakeWhile

/-!
# Foata–Han Bijection `Γ = h ∘ g` and André–Entringer Equidistribution (`arXiv:2608.11771`)

Formalization of the recursive Foata–Han bijection `h` (`foataHanH`) and its explicit inverse
`foataHanHInv` between André I and André II permutations, the composite bijection `Γ = h ∘ g`
(`gammaBijection`), its statistic-tracking identities (`prop_Gamma`), the first and combined
bivariate André–Entringer equidistributions (`eq_equidistribution_first`, `thm_main2`,
`thm_main2_all_pos`), the Euler-number cardinalities of André I, André II, and Simsun
permutations, and the refined André–Entringer counting corollary in Zhicong Lin, Yongzhou Wen, and
Sherry H. F. Yan, *Bijective proofs of several conjectures on Jacobi permutations*
(`Jacobi-V0804.tex`, Section 1 lines 291–306, 381–389 and
Section 4.2 lines 2856–2956), proved under standard Lean axioms.

## Main declarations

- **Foata–Han recursive bijection `h`**: `foataHanHAux`, `foataHanH`, `foataHanHInvAux`,
  `foataHanHInv`, `foataHanH_example_eleven`, `foataHanH_mem_andreIIPerms`,
  `foataHanHInv_mem_andreIPerms`, `foataHanHInv_foataHanH`, `foataHanH_foataHanHInv`,
  `foataHanHEquiv`, `foataHanHEquiv_apply_coe`, `foataHanHEquiv_symm_apply_coe`,
  `foataHanH_ne_nil`, `lastLetter_foataHanH`, `des_foataHanH`.
- **Composite bijection `Γ = h ∘ g` and `prop:Gamma`**: `gammaBijection`, `gammaBijectionInv`,
  `gammaBijection_example_eleven`, `gammaBijectionEquiv`, `gammaBijectionEquiv_apply_coe`,
  `gammaBijectionEquiv_symm_apply_coe`, `prop_Gamma`, `sub_lastLetter_gammaBijectionEquiv`.
- **André–Entringer equidistributions and Euler cardinalities**: `eq_equidistribution_first`,
  `eq_equidistribution_first_mvPoly`, `thm_main2`, `thm_main2_mvPolynomial`, `thm_main2_all_pos`,
  `card_andreIPermsN_eq_eulerZigzag`, `card_andreIIPermsN_eq_eulerZigzag`,
  `card_simsunPerms_eq_eulerZigzag_succ`, `aDesFirst_eq_card_andreIIPermsN`,
  `andre_entringer_equidistribution`.

## Source correspondence

`Jacobi-V0804.tex`:
- Section 1, lines 291–306 (Euler-number cardinalities of André I, André II, and Simsun
  permutations): `card_andreIPermsN_eq_eulerZigzag`, `card_andreIIPermsN_eq_eulerZigzag`,
  `card_simsunPerms_eq_eulerZigzag_succ`.
- Section 1, lines 381–389 (`thm-main2`, `eq-equidistribution`, and André–Entringer statistics):
  `eq_equidistribution_first`, `eq_equidistribution_first_mvPoly`, `thm_main2`,
  `thm_main2_mvPolynomial`, `thm_main2_all_pos`, `aDesFirst_eq_card_andreIIPermsN`,
  `andre_entringer_equidistribution`.
- Section 4.2, lines 2856–2891, 2912, 2931–2955 (recursive map $h$, $n = 11$ example, inverse, and
  statistics): `foataHanH`, `foataHanHInv`, `foataHanH_example_eleven`, `foataHanHEquiv`,
  `lastLetter_foataHanH`, `des_foataHanH`.
- Section 4.2, lines 2901–2923 (`prop:Gamma`): `gammaBijection`, `gammaBijectionEquiv`,
  `gammaBijection_example_eleven`, `prop_Gamma`, `sub_lastLetter_gammaBijectionEquiv`.

## Formalization Notes

None. (See `SimsunPsiBijection` for the `n ≥ 2` domain note on the second identity of
`eq-equidistribution`; both the guarded `2 ≤ n` statement `thm_main2` and the totalized `1 ≤ n`
statement `thm_main2_all_pos` are proved here.)
-/

public section

namespace Papers.arxiv_2608_11771

private lemma subtype_val_eq {P : List ℕ → Prop} {x y : Subtype P} (h : x.1 = y.1) : x = y :=
  Subtype.ext h

/-! ### 1. Recursive Bijection `foataHanH` (`Jacobi-V0804.tex`, lines 2856–2891, 2912, 2931–2955) -/

section FoataHanH

/-- Single recursive step for `foataHanH`. -/
@[expose] def foataHanHStep (w : List ℕ) (f : List ℕ → List ℕ) : List ℕ :=
  if hw3 : 3 ≤ w.length then
    have hw : w ≠ [] := List.ne_nil_of_length_pos (by omega)
    let sp := splitMin w hw
    have hrem : sp.1 ++ sp.2.2 ≠ [] := List.ne_nil_of_length_pos (by
      have h' := congrArg List.length (splitMin_append w hw)
      simp only [List.length_append, List.length_singleton] at h'
      change 0 < ((splitMin w hw).1 ++ (splitMin w hw).2.2).length
      rw [List.length_append]; omega)
    let a₂ := (splitMin (sp.1 ++ sp.2.2) hrem).2.1
    if ha₂ : a₂ ∈ sp.2.2 then
      let spβ := splitMin sp.2.2 (List.ne_nil_of_mem ha₂)
      f spβ.1 ++ [sp.2.1] ++ f (sp.1 ++ [spβ.2.1] ++ spβ.2.2)
    else f sp.2.2 ++ [sp.2.1] ++ f sp.1
  else w

/-- Fuel-bounded recursive helper for `foataHanH`, enabling direct kernel reduction. -/
@[expose] def foataHanHAux : ℕ → List ℕ → List ℕ
  | 0, w => w
  | fuel + 1, w => foataHanHStep w (foataHanHAux fuel)

/-- Foata–Han recursive bijection `h` from André I permutations to André II permutations. -/
@[expose] def foataHanH (w : List ℕ) : List ℕ := foataHanHAux w.length w

/-- Single recursive step for `foataHanHInv`. -/
@[expose] def foataHanHInvStep (u v₁ z : List ℕ) : List ℕ :=
  if hu3 : 3 ≤ u.length then
    let sp := splitMin u (List.ne_nil_of_length_pos (by omega))
    if sp.2.2 = [] then u else if hz : z = [] then u else
      let spz := splitMin z hz
      if v₁.foldr max 0 < z.foldr max 0 then spz.1 ++ [sp.2.1] ++ v₁ ++ [spz.2.1] ++ spz.2.2
      else z ++ [sp.2.1] ++ v₁
  else u

/-- Fuel-bounded recursive helper for the explicit inverse `foataHanHInv`. -/
@[expose] def foataHanHInvAux : ℕ → List ℕ → List ℕ
  | 0, u => u
  | fuel + 1, u =>
    if _ : 3 ≤ u.length then
      let sp := splitMin u (List.ne_nil_of_length_pos (by omega))
      foataHanHInvStep u (foataHanHInvAux fuel sp.1) (foataHanHInvAux fuel sp.2.2)
    else u

/-- Explicit inverse `h⁻¹` from André II permutations to André I permutations. -/
@[expose] def foataHanHInv (u : List ℕ) : List ℕ := foataHanHInvAux u.length u

/-- Concrete evaluations of `foataHanH` on the `n = 11` example and its recursive subwords. -/
theorem foataHanH_example_eleven :
    foataHanH [6, 2, 5, 4, 7] = [5, 2, 7, 4, 6] ∧
      foataHanH [8, 3, 10, 9, 11] = [11, 9, 10, 3, 8] ∧
      foataHanH [6, 2, 5, 4, 7, 1, 8, 3, 10, 9, 11] =
        [11, 9, 10, 3, 8, 1, 5, 2, 7, 4, 6] ∧
      [11, 9, 10, 3, 8, 1, 5, 2, 7, 4, 6] ∈ andreIIPermsN 11 := by
  simp only [mem_andreIIPermsN_iff]; decide

private lemma splitMin_len_sum {w : List ℕ} (hw : w ≠ []) :
    (splitMin w hw).1.length + 1 + (splitMin w hw).2.2.length = w.length := by
  have h := congrArg List.length (splitMin_append w hw); simp at h; omega

private lemma foataHanHAux_succ_of_le :
    ∀ {f : ℕ} {w : List ℕ}, w.length ≤ f → foataHanHAux (f + 1) w = foataHanHAux f w
  | 0, w, hf => by
    dsimp [foataHanHAux, foataHanHStep]; rw [dite_eq_right_of_eq_false (eq_false (by omega))]
  | f + 1, w, hf => by
    rw [foataHanHAux, foataHanHAux]; by_cases hw3 : 3 ≤ w.length
    · rw [foataHanHStep, dite_eq_left_of_eq_true (eq_true hw3)]
      conv_rhs => rw [foataHanHStep, dite_eq_left_of_eq_true (eq_true hw3)]
      have hw : w ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hlen_sp := splitMin_len_sum hw; dsimp only; split_ifs with ha₂
      · have hβ : (splitMin w hw).2.2 ≠ [] := List.ne_nil_of_mem ha₂
        have hlen_spβ := splitMin_len_sum hβ
        rw [foataHanHAux_succ_of_le (by omega), foataHanHAux_succ_of_le (by simp; omega)]
      · have hl := splitMin_length_left_lt w hw; have hr := splitMin_length_right_lt w hw
        rw [foataHanHAux_succ_of_le (by omega), foataHanHAux_succ_of_le (by omega)]
    · rw [foataHanHStep, dite_eq_right_of_eq_false (eq_false hw3)]
      conv_rhs => rw [foataHanHStep, dite_eq_right_of_eq_false (eq_false hw3)]

private lemma aux_eq_of_le (F : ℕ → List ℕ → List ℕ)
    (hstep : ∀ {f : ℕ} {w : List ℕ}, w.length ≤ f → F (f + 1) w = F f w)
    {f₁ f₂ : ℕ} {w : List ℕ} (h₁ : w.length ≤ f₁) (h₂ : w.length ≤ f₂) : F f₁ w = F f₂ w := by
  have aux : ∀ (d f : ℕ), w.length ≤ f → F (f + d) w = F f w := fun d ↦ by
    induction d with
    | zero => intro _ _; rfl
    | succ d ih => intro f hwf; rw [← Nat.add_assoc, hstep (by omega), ih f hwf]
  rcases le_total f₁ f₂ with hle | hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle; exact (aux d f₁ h₁).symm
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle; exact aux d f₂ h₂

private lemma foataHanH_of_length_le_two {w : List ℕ} (h : w.length ≤ 2) : foataHanH w = w := by
  rw [foataHanH]; cases hf : w.length with
  | zero => rfl
  | succ _ => rw [foataHanHAux, foataHanHStep, dite_eq_right_of_eq_false (eq_false (by omega))]

private lemma foataHanH_of_three_le {w : List ℕ} (hw3 : 3 ≤ w.length) :
    foataHanH w = foataHanHStep w foataHanH := by
  obtain ⟨fuel, hf⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w.length ≠ 0)
  conv_lhs =>
    rw [foataHanH, hf, foataHanHAux, foataHanHStep, dite_eq_left_of_eq_true (eq_true hw3)]
  conv_rhs => rw [foataHanHStep, dite_eq_left_of_eq_true (eq_true hw3)]
  have hw : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlen_sp := splitMin_len_sum hw; dsimp only; split_ifs with ha₂
  · have hβ : (splitMin w hw).2.2 ≠ [] := List.ne_nil_of_mem ha₂
    have hlen_spβ := splitMin_len_sum hβ
    exact congrArg₂ (fun x y ↦ x ++ [(splitMin w hw).2.1] ++ y)
      (aux_eq_of_le foataHanHAux foataHanHAux_succ_of_le (by omega) le_rfl)
      (aux_eq_of_le foataHanHAux foataHanHAux_succ_of_le (by simp; omega) le_rfl)
  · have hl := splitMin_length_left_lt w hw; have hr := splitMin_length_right_lt w hw
    exact congrArg₂ (fun x y ↦ x ++ [(splitMin w hw).2.1] ++ y)
      (aux_eq_of_le foataHanHAux foataHanHAux_succ_of_le (by omega) le_rfl)
      (aux_eq_of_le foataHanHAux foataHanHAux_succ_of_le (by omega) le_rfl)

private lemma perm_rearrange_case_one (α v₁ v₂ : List ℕ) (a₁ b : ℕ) :
    List.Perm (v₁ ++ [a₁] ++ (α ++ [b] ++ v₂)) (α ++ [a₁] ++ (v₁ ++ [b] ++ v₂)) :=
  List.perm_iff_count.mpr fun _ ↦ by simp only [List.count_append, List.count_singleton]; omega

private lemma perm_rearrange_case_two (α β : List ℕ) (a₁ : ℕ) :
    List.Perm (β ++ [a₁] ++ α) (α ++ [a₁] ++ β) :=
  List.perm_iff_count.mpr fun _ ↦ by simp only [List.count_append]; omega

private lemma foataHanH_perm (w : List ℕ) : List.Perm (foataHanH w) w := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind _ ih =>
    subst hn; by_cases hw3 : 3 ≤ w.length
    · rw [foataHanH_of_three_le hw3, foataHanHStep, dite_eq_left_of_eq_true (eq_true hw3)]
      have hw : w ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hlen_sp := splitMin_len_sum hw; dsimp only; split_ifs with ha₂
      · have hβ : (splitMin w hw).2.2 ≠ [] := List.ne_nil_of_mem ha₂
        have hlen_spβ := splitMin_len_sum hβ
        exact ((((ih _ (by omega) _ rfl).append (.refl _)).append
          (ih _ (by simp; omega) _ rfl)).trans (perm_rearrange_case_one _ _ _ _ _)).trans
          (by rw [splitMin_append _ hβ, splitMin_append w hw])
      · exact ((((ih _ (by omega) _ rfl).append (.refl _)).append
          (ih _ (by omega) _ rfl)).trans (perm_rearrange_case_two _ _ _)).trans
          (by rw [splitMin_append w hw])
    · rw [foataHanH_of_length_le_two (by omega)]

/-- `foataHanH` preserves nonemptiness. -/
theorem foataHanH_ne_nil {w : List ℕ} (hne : w ≠ []) : foataHanH w ≠ [] :=
  fun h ↦ hne (by have hp := foataHanH_perm w; rw [h] at hp; exact hp.symm.eq_nil)

private lemma foataHanH_eq_nil_iff {w : List ℕ} : foataHanH w = [] ↔ w = [] :=
  ⟨fun h ↦ by have hp := foataHanH_perm w; rw [h] at hp; exact hp.symm.eq_nil,
   fun h ↦ by rw [h, foataHanH_of_length_le_two (by simp)]⟩

private lemma foataHanHInvAux_succ_of_le :
    ∀ {f : ℕ} {u : List ℕ}, u.length ≤ f → foataHanHInvAux (f + 1) u = foataHanHInvAux f u
  | 0, u, hf => by dsimp [foataHanHInvAux]; exact dite_eq_right_of_eq_false (eq_false (by omega))
  | f + 1, u, hf => by
    rw [foataHanHInvAux, foataHanHInvAux]; by_cases hu3 : 3 ≤ u.length
    · rw [dite_eq_left_of_eq_true (eq_true hu3), dite_eq_left_of_eq_true (eq_true hu3)]
      have hu : u ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hl := splitMin_length_left_lt u hu; have hr := splitMin_length_right_lt u hu
      dsimp only
      rw [foataHanHInvAux_succ_of_le (by omega), foataHanHInvAux_succ_of_le (by omega)]
    · rw [dite_eq_right_of_eq_false (eq_false hu3), dite_eq_right_of_eq_false (eq_false hu3)]

private lemma foataHanHInv_of_length_le_two {u : List ℕ} (h : u.length ≤ 2) :
    foataHanHInv u = u := by
  rw [foataHanHInv]; cases hf : u.length with
  | zero => rfl
  | succ _ => rw [foataHanHInvAux, dite_eq_right_of_eq_false (eq_false (by omega))]

private lemma foataHanHInv_of_three_le {u : List ℕ} (hu3 : 3 ≤ u.length) :
    foataHanHInv u =
      let sp := splitMin u (List.ne_nil_of_length_pos (by omega))
      foataHanHInvStep u (foataHanHInv sp.1) (foataHanHInv sp.2.2) := by
  obtain ⟨fuel, hf⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u.length ≠ 0)
  conv_lhs => rw [foataHanHInv, hf, foataHanHInvAux, dite_eq_left_of_eq_true (eq_true hu3)]
  have hu : u ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hl := splitMin_length_left_lt u hu; have hr := splitMin_length_right_lt u hu
  exact congrArg₂ (foataHanHInvStep u)
    (aux_eq_of_le foataHanHInvAux foataHanHInvAux_succ_of_le (by omega) le_rfl)
    (aux_eq_of_le foataHanHInvAux foataHanHInvAux_succ_of_le (by omega) le_rfl)

private lemma split_perm_rearrange (v₀ v₁ v₂ : List ℕ) (a₁ a₂ : ℕ) :
    List.Perm (v₀ ++ [a₁] ++ v₁ ++ [a₂] ++ v₂) (v₁ ++ [a₁] ++ (v₀ ++ [a₂] ++ v₂)) :=
  List.perm_iff_count.mpr fun _ ↦ by simp only [List.count_append, List.count_singleton]; omega

private lemma foataHanHInv_perm (u : List ℕ) : List.Perm (foataHanHInv u) u := by
  induction hn : u.length using Nat.strong_induction_on generalizing u with
  | ind _ ih =>
    subst hn; by_cases hu3 : 3 ≤ u.length
    · rw [foataHanHInv_of_three_le hu3, foataHanHInvStep, dite_eq_left_of_eq_true (eq_true hu3)]
      have hu : u ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hl := splitMin_length_left_lt u hu; have hr := splitMin_length_right_lt u hu
      dsimp only; split_ifs with _ hz _
      · exact .refl u
      · exact .refl u
      · refine (split_perm_rearrange _ _ _ _ _).trans ?_; rw [splitMin_append _ hz]
        exact (((ih _ hl _ rfl).append (.refl _)).append (ih _ hr _ rfl)).trans
          (by rw [splitMin_append u hu])
      · exact ((((ih _ hr _ rfl).append (.refl _)).append (ih _ hl _ rfl)).trans
          (perm_rearrange_case_two _ _ _)).trans (by rw [splitMin_append u hu])
    · rw [foataHanHInv_of_length_le_two (by omega)]

private lemma foldr_max_mem : ∀ {l : List ℕ}, l ≠ [] → l.foldr max 0 ∈ l
  | [], h => absurd rfl h
  | [_], _ => by simp
  | x :: y :: ys, _ => by
    rw [List.foldr_cons]; rcases max_choice x ((y :: ys).foldr max 0) with h | h <;> rw [h]
    exacts [List.mem_cons_self, List.mem_cons_of_mem x (foldr_max_mem (List.cons_ne_nil y ys))]

private lemma le_foldr_max : ∀ {l : List ℕ} {x : ℕ}, x ∈ l → x ≤ l.foldr max 0
  | [], _, hx => by simp at hx
  | _ :: _, _, hx => by
    rw [List.foldr_cons]; rcases List.mem_cons.mp hx with rfl | hx'
    exacts [le_max_left _ _, (le_foldr_max hx').trans (le_max_right _ _)]

private lemma isAndreI_iff_isAndreII_of_length_le_two {w : List ℕ}
    (hnd : w.Nodup) (hw2 : w.length ≤ 2) : IsAndreIPerm w ↔ IsAndreIIPerm w := by
  by_cases hw1 : w.length ≤ 1
  · simp [isAndreIPerm_def, isAndreIIPerm_def, isAndreWith_of_length_le_one _ hw1]
  · have hw : w ≠ [] := List.ne_nil_of_length_pos (by omega)
    let sp := splitMin w hw
    have happ : w = sp.1 ++ [sp.2.1] ++ sp.2.2 := (splitMin_append w hw).symm
    have hlen := splitMin_len_sum hw; change sp.1.length + 1 + sp.2.2.length = w.length at hlen
    rw [isAndreIPerm_split_iff (by omega) hnd happ (fun _ ha ↦ splitMin_lt_left hw ha)
        (fun _ hb ↦ splitMin_lt_right hw hnd hb),
      isAndreIIPerm_split_iff (by omega) hnd happ (fun _ ha ↦ splitMin_lt_left hw ha)
        (fun _ hb ↦ splitMin_lt_right hw hnd hb)]
    simp only [isAndreIPerm_def, isAndreIIPerm_def,
      isAndreWith_of_length_le_one _ (by omega : sp.1.length ≤ 1),
      isAndreWith_of_length_le_one _ (by omega : sp.2.2.length ≤ 1), true_and]
    constructor <;> rintro ⟨hβne, _⟩ <;> refine ⟨hβne, fun _ ha ↦ ?_⟩ <;>
      · have := List.length_pos_of_ne_nil hβne
        rw [List.eq_nil_of_length_eq_zero (by omega : sp.1.length = 0)] at ha; simp at ha

private lemma takeWhile_append_cons_of_false (p : ℕ → Bool) :
    ∀ (cs : List ℕ) (m : ℕ) (β : List ℕ),
      p m = false → (cs ++ m :: β).takeWhile p = cs.takeWhile p
  | [], _, _, hm => by simp [hm]
  | c :: cs, m, β, hm => by
    simp only [List.cons_append, List.takeWhile_cons]
    split_ifs <;> [exact congrArg (c :: ·) (takeWhile_append_cons_of_false p cs m β hm); rfl]

private lemma spike_cons_eq_getLast (c : ℕ) (rest : List ℕ) :
    spike (c :: rest) (List.cons_ne_nil c rest) =
      (c :: (rest.span (fun x ↦ decide (c ≤ x))).1).getLast (List.cons_ne_nil _ _) := by
  rw [spike_eq_lastLetter_head_ltrFactor, lastLetter_def]
  exact (by rintro _ _ _ rfl; rfl : ∀ (l : List (List ℕ)) (hl : l ≠ []) (hne : l.head hl ≠ []),
    l = (c :: (rest.span (fun x ↦ decide (c ≤ x))).1) ::
      ltrFactor (rest.span (fun x ↦ decide (c ≤ x))).2 →
    (l.head hl).getLast hne =
      (c :: (rest.span (fun x ↦ decide (c ≤ x))).1).getLast (List.cons_ne_nil _ _))
    _ _ _ (ltrFactor_cons c rest)

private lemma spike_append_cons_of_lt {α β : List ℕ} {m : ℕ}
    (hα : α ≠ []) (hlt : m < firstLetter α hα) (hne : α ++ m :: β ≠ []) :
    spike (α ++ m :: β) hne = spike α hα := by
  cases α with
  | nil => exact absurd rfl hα
  | cons c cs =>
    simp only [firstLetter_cons] at hlt
    rw [show spike ((c :: cs) ++ m :: β) hne = spike (c :: (cs ++ m :: β)) (List.cons_ne_nil _ _)
        from rfl, spike_cons_eq_getLast, spike_cons_eq_getLast,
      List.span_eq_takeWhile_dropWhile, List.span_eq_takeWhile_dropWhile]
    exact (by rintro _ rfl; rfl : ∀ l, l = cs.takeWhile (fun x ↦ decide (c ≤ x)) →
      (c :: l).getLast (List.cons_ne_nil c l) =
        (c :: cs.takeWhile (fun x ↦ decide (c ≤ x))).getLast (List.cons_ne_nil _ _)) _
      (takeWhile_append_cons_of_false (fun x ↦ decide (c ≤ x)) cs m β
        (decide_eq_false (not_le_of_gt hlt)))

private lemma spike_cons_of_forall_le {m : ℕ} {β : List ℕ} (hβ : β ≠ [])
    (hle : ∀ x ∈ β, m ≤ x) : spike (m :: β) (List.cons_ne_nil m β) = lastLetter β hβ := by
  rw [spike_cons_eq_getLast, List.span_eq_takeWhile_dropWhile]
  exact (by rintro _ rfl; rw [lastLetter_def, List.getLast_cons hβ] :
    ∀ l, l = β → (m :: l).getLast (List.cons_ne_nil m l) = lastLetter β hβ) _
    (List.takeWhile_eq_self_iff.mpr fun x hx ↦ decide_eq_true (hle x hx))

private lemma lastLetter_append_of_ne_nil {u v : List ℕ} (hv : v ≠ []) (huv : u ++ v ≠ []) :
    lastLetter (u ++ v) huv = lastLetter v hv := by
  simp [lastLetter_def, List.getLast_append_of_ne_nil _ hv]

private lemma lastLetter_eq_of_eq {l₁ l₂ : List ℕ} {h₁ : l₁ ≠ []} {h₂ : l₂ ≠ []} (h : l₁ = l₂) :
    lastLetter l₁ h₁ = lastLetter l₂ h₂ := by subst h; rfl

private lemma spike_eq_of_eq {l₁ l₂ : List ℕ} {h₁ : l₁ ≠ []} {h₂ : l₂ ≠ []} (h : l₁ = l₂) :
    spike l₁ h₁ = spike l₂ h₂ := by subst h; rfl

private lemma splitMin_eq_of_eq {l₁ l₂ : List ℕ} {h₁ : l₁ ≠ []} {h₂ : l₂ ≠ []} (h : l₁ = l₂) :
    splitMin l₁ h₁ = splitMin l₂ h₂ := by subst h; rfl

private def desPosH : List ℕ → ℕ
  | [] | [_] => 0
  | a :: b :: rest => (if b < a then 1 else 0) + desPosH (b :: rest)

private lemma des_eq_desPosH_of_nodup : ∀ {w : List ℕ}, w.Nodup → des w = desPosH w
  | [], _ | [_], _ => rfl
  | a :: b :: rest, hnd => by
    have hnd_tail := (List.nodup_cons.mp hnd).2
    have hb_not_des : b ∉ desbot (b :: rest) := fun hb ↦ by
      obtain ⟨i, hi, hmem, _⟩ := (mem_desbot_iff (b :: rest) b).mp hb
      simp only [List.length_cons, List.getElem_cons_succ] at hi hmem
      exact (List.nodup_cons.mp hnd_tail).1 (hmem ▸ List.getElem_mem (by omega))
    rw [des_def, desPosH, ← des_eq_desPosH_of_nodup hnd_tail, des_def]
    change (if b < a then insert b (desbot (b :: rest)) else desbot (b :: rest)).card =
      (if b < a then 1 else 0) + (desbot (b :: rest)).card
    split_ifs <;> simp [hb_not_des, Nat.add_comm]

private lemma desPosH_append_min_cons :
    ∀ (A : List ℕ) {c : ℕ} {B : List ℕ}, B ≠ [] → (∀ x ∈ A, c < x) → (∀ y ∈ B, c < y) →
      desPosH (A ++ c :: B) = desPosH A + desPosH B + (if A = [] then 0 else 1)
  | [], c, B, hB, _, hcB => by
    cases B with
    | nil => exact absurd rfl hB
    | cons b _ => simp [desPosH, not_lt_of_gt (hcB b List.mem_cons_self)]
  | [a], c, B, hB, hcA, hcB => by
    have h0 := desPosH_append_min_cons [] hB (by simp) hcB
    simp only [List.nil_append, desPosH, ↓reduceIte, Nat.zero_add, Nat.add_zero] at h0
    change (if c < a then 1 else 0) + desPosH (c :: B) = 0 + desPosH B + 1
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hcA a List.mem_cons_self) h), h0]; omega
  | a₁ :: a₂ :: as, c, B, hB, hcA, hcB => by
    have hih := desPosH_append_min_cons (a₂ :: as) hB
      (fun x hx ↦ hcA x (List.mem_cons_of_mem a₁ hx)) hcB
    simp only [List.cons_ne_nil, ↓reduceIte] at hih ⊢
    change (if a₂ < a₁ then 1 else 0) + desPosH ((a₂ :: as) ++ c :: B) =
      ((if a₂ < a₁ then 1 else 0) + desPosH (a₂ :: as)) + desPosH B + 1
    rw [hih]; omega

private lemma des_append_min_cons {A B : List ℕ} {c : ℕ} (hnd : (A ++ c :: B).Nodup) (hB : B ≠ [])
    (hcA : ∀ x ∈ A, c < x) (hcB : ∀ y ∈ B, c < y) :
    des (A ++ [c] ++ B) = des A + des B + (if A = [] then 0 else 1) := by
  have hndB := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).2
  rw [show A ++ [c] ++ B = A ++ c :: B by simp, des_eq_desPosH_of_nodup hnd,
    des_eq_desPosH_of_nodup (List.nodup_append.mp hnd).1, des_eq_desPosH_of_nodup hndB,
    desPosH_append_min_cons A hB hcA hcB]

private lemma length_eq_one_splitMin {l v₁ v₂ : List ℕ} {b : ℕ}
    (happ : l = v₁ ++ [b] ++ v₂) (hlt : ¬ 2 ≤ l.length) : v₁ = [] ∧ v₂ = [] := by
  have hl := congrArg List.length happ; simp at hl
  exact ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩

private lemma splitMin_rem_eq {w L R : List ℕ} {a₁ a₂ : ℕ} {hw : w ≠ []}
    (hsp : splitMin w hw = (L, a₁, R)) (hrem : (splitMin w hw).1 ++ (splitMin w hw).2.2 ≠ [])
    (ha₂ : a₂ ∈ L ++ R) (hall : ∀ x ∈ L ++ R, a₂ ≤ x) :
    (splitMin ((splitMin w hw).1 ++ (splitMin w hw).2.2) hrem).2.1 = a₂ :=
  le_antisymm (splitMin_le_of_mem hrem (hsp ▸ ha₂))
    (hall _ (by simpa [hsp] using splitMin_min_mem _ hrem))

private lemma foataHanH_step_fwd_pos {w L R : List ℕ} {a₁ a₂ : ℕ} (hnd : w.Nodup)
    (hw_len3 : 3 ≤ w.length) (hw_eq : w = L ++ [a₁] ++ R) (hL : ∀ x ∈ L, a₁ < x)
    (hR : ∀ x ∈ R, a₁ < x) {v₁ v₂ : List ℕ} (hR_eq : R = v₁ ++ [a₂] ++ v₂)
    (hv₁ : ∀ x ∈ v₁, a₂ < x) (hv₂ : ∀ x ∈ v₂, a₂ < x) (hL₂ : ∀ x ∈ L, a₂ < x) :
    foataHanH w = foataHanH v₁ ++ [a₁] ++ foataHanH (L ++ [a₂] ++ v₂) := by
  have hw_ne := List.ne_nil_of_length_pos (by omega : 0 < w.length)
  have hR_ne : R ≠ [] := by rw [hR_eq]; simp
  have hR_nd : R.Nodup := by
    have h1 := hnd; rw [hw_eq, List.append_assoc, List.singleton_append] at h1
    exact (List.nodup_cons.mp (List.nodup_append.mp h1).2.1).2
  have hsp := (splitMin_eq_iff hw_ne hnd).mpr ⟨hw_eq, hL, hR⟩
  have hrem : (splitMin w hw_ne).1 ++ (splitMin w hw_ne).2.2 ≠ [] := by rw [hsp]; simp [hR_ne]
  have hmin := splitMin_rem_eq hsp hrem (a₂ := a₂) (by simp [hR_eq]) fun x hx ↦ by
    simp only [hR_eq, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx₀ | (hx₁ | rfl) | hx₂
    exacts [(hL₂ x hx₀).le, (hv₁ x hx₁).le, le_rfl, (hv₂ x hx₂).le]
  have ha₂ : (splitMin ((splitMin w hw_ne).1 ++ (splitMin w hw_ne).2.2) hrem).2.1 ∈
      (splitMin w hw_ne).2.2 := by rw [hmin, hsp]; simp [hR_eq]
  rw [foataHanH_of_three_le hw_len3, foataHanHStep, dite_eq_left_of_eq_true (eq_true hw_len3)]
  dsimp only; rw [dite_eq_left_of_eq_true (eq_true ha₂),
    splitMin_eq_of_eq (h₂ := hR_ne) (congrArg (·.2.2) hsp),
    (splitMin_eq_iff hR_ne hR_nd).mpr ⟨hR_eq, hv₁, hv₂⟩,
    congrArg Prod.fst hsp, congrArg (·.2.1) hsp]

private lemma foataHanH_step_fwd_neg {w L R : List ℕ} {a₁ a₂ : ℕ} (hnd : w.Nodup)
    (hw_len3 : 3 ≤ w.length) (hw_eq : w = L ++ [a₁] ++ R) (hL : ∀ x ∈ L, a₁ < x)
    (hR : ∀ x ∈ R, a₁ < x) (hL_ne : L ≠ []) (ha₂L : a₂ ∈ L) (hL₂ : ∀ x ∈ L, a₂ ≤ x)
    (hR₂ : ∀ x ∈ R, a₂ < x) :
    foataHanH w = foataHanH R ++ [a₁] ++ foataHanH L := by
  have hw_ne := List.ne_nil_of_length_pos (by omega : 0 < w.length)
  have hsp := (splitMin_eq_iff hw_ne hnd).mpr ⟨hw_eq, hL, hR⟩
  have hrem : (splitMin w hw_ne).1 ++ (splitMin w hw_ne).2.2 ≠ [] := by rw [hsp]; simp [hL_ne]
  have hmin := splitMin_rem_eq hsp hrem (List.mem_append_left R ha₂L) fun x hx ↦ by
    rcases List.mem_append.mp hx with hxL | hxR
    exacts [hL₂ x hxL, (hR₂ x hxR).le]
  have ha₂ : (splitMin ((splitMin w hw_ne).1 ++ (splitMin w hw_ne).2.2) hrem).2.1 ∉
      (splitMin w hw_ne).2.2 := by rw [hmin, hsp]; exact fun hm ↦ lt_irrefl a₂ (hR₂ a₂ hm)
  rw [foataHanH_of_three_le hw_len3, foataHanHStep, dite_eq_left_of_eq_true (eq_true hw_len3)]
  dsimp only; rw [dite_eq_right_of_eq_false (eq_false ha₂), congrArg Prod.fst hsp,
    congrArg (·.2.2) hsp, congrArg (·.2.1) hsp]

private lemma foataHanH_step_inv_bridge {u L R : List ℕ} {a₁ : ℕ}
    (hu_eq : u = L ++ [a₁] ++ R) (hu_nd : u.Nodup) (hu_len3 : 3 ≤ u.length)
    (hL_lt : ∀ x ∈ L, a₁ < x) (hR_lt : ∀ x ∈ R, a₁ < x) (hR_ne : R ≠ [])
    {invL invR : List ℕ} (hinvL : foataHanHInv L = invL) (hinvR : foataHanHInv R = invR)
    (hinvR_ne : invR ≠ []) :
    foataHanHInv u =
      let spz := splitMin invR hinvR_ne
      if invL.foldr max 0 < invR.foldr max 0 then
        spz.1 ++ [a₁] ++ invL ++ [spz.2.1] ++ spz.2.2
      else invR ++ [a₁] ++ invL := by
  have hu_ne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hinvR' : foataHanHInv R ≠ [] := hinvR ▸ hinvR_ne
  rw [foataHanHInv_of_three_le hu_len3, foataHanHInvStep, dite_eq_left_of_eq_true (eq_true hu_len3)]
  dsimp only; rw [(splitMin_eq_iff hu_ne hu_nd).mpr ⟨hu_eq, hL_lt, hR_lt⟩]; dsimp only
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hR_ne), dite_eq_right_of_eq_false (eq_false hinvR')]
  subst hinvL hinvR; rfl

/-- Unified induction proving that `foataHanH` maps duplicate-free André I words to André II words,
is left-inverted by `foataHanHInv`, sends `spike` to `lastLetter`, and preserves `des`. -/
private lemma foataHanH_props_aux {w : List ℕ} (hnd : w.Nodup) (hA : IsAndreIPerm w) :
    IsAndreIIPerm (foataHanH w) ∧ foataHanHInv (foataHanH w) = w ∧
      (∀ hne : w ≠ [], lastLetter (foataHanH w) (foataHanH_ne_nil hne) = spike w hne) ∧
      des (foataHanH w) = des w := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind _ ih =>
    subst hn; by_cases hw3 : 3 ≤ w.length
    · have hw : w ≠ [] := List.ne_nil_of_length_pos (by omega)
      let sp := splitMin w hw; let α := sp.1; let a₁ := sp.2.1; let β := sp.2.2
      have happ : w = α ++ [a₁] ++ β := (splitMin_append w hw).symm
      have happ' : w = α ++ a₁ :: β := by simpa using happ
      have hα_lt : ∀ x ∈ α, a₁ < x := fun _ hx ↦ splitMin_lt_left hw hx
      have hβ_lt : ∀ x ∈ β, a₁ < x := fun _ hx ↦ splitMin_lt_right hw hnd hx
      have hnd_sp : (α ++ a₁ :: β).Nodup := happ' ▸ hnd
      have hdisj_αβ : ∀ x ∈ α, x ∉ β := fun x hx hxβ ↦
        (List.nodup_append.mp hnd_sp).2.2 x hx x (List.mem_cons_of_mem a₁ hxβ) rfl
      obtain ⟨hAα, hAβ, hβne, hrel⟩ :=
        (isAndreIPerm_split_iff (by omega) hnd happ hα_lt hβ_lt).mp hA
      have hlen_sp := splitMin_len_sum hw; change α.length + 1 + β.length = w.length at hlen_sp
      have hrem : α ++ β ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
      let a₂ := (splitMin (α ++ β) hrem).2.1
      have ha₂_le : ∀ x ∈ α ++ β, a₂ ≤ x := fun _ hx ↦ splitMin_le_of_mem hrem hx
      have hnd_rem : (α ++ β).Nodup := List.nodup_append.mpr ⟨splitMin_nodup_left hw hnd,
        splitMin_nodup_right hw hnd, fun x hx _ hy hxy ↦ hdisj_αβ x hx (hxy ▸ hy)⟩
      have hdes_w : des w = des α + des β + (if α = [] then 0 else 1) := by
        rw [happ]; exact des_append_min_cons hnd_sp hβne hα_lt hβ_lt
      by_cases ha₂_β : a₂ ∈ β
      · let spβ := splitMin β hβne; let v₁ := spβ.1; let b := spβ.2.1; let v₂ := spβ.2.2
        have hβ_app : β = v₁ ++ [b] ++ v₂ := (splitMin_append β hβne).symm
        have hb_eq : b = a₂ := le_antisymm (splitMin_le_of_mem hβne ha₂_β)
          (ha₂_le b (List.mem_append_right α (splitMin_min_mem β hβne)))
        have hv₁_lt : ∀ x ∈ v₁, a₂ < x := fun _ hx ↦ hb_eq ▸ splitMin_lt_left hβne hx
        have hv₂_lt : ∀ x ∈ v₂, a₂ < x :=
          fun _ hx ↦ hb_eq ▸ splitMin_lt_right hβne (splitMin_nodup_right hw hnd) hx
        have hα_a₂ : ∀ x ∈ α, a₂ < x := fun x hx ↦
          lt_of_le_of_ne (ha₂_le x (List.mem_append_left β hx)) (fun e ↦ hdisj_αβ x hx (e ▸ ha₂_β))
        have hβ_len2 : 2 ≤ β.length := by
          by_contra hlt2; obtain ⟨hv1, hv2⟩ := length_eq_one_splitMin hβ_app hlt2
          have hβ1 : β = [a₂] := by rw [hβ_app, hv1, hv2, hb_eq]; simp
          have hαne : α ≠ [] :=
            List.ne_nil_of_length_pos (by rw [hβ1] at hlen_sp; simp at hlen_sp; omega)
          obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil α hαne
          obtain ⟨y, hy, hxy⟩ := hrel x hx; rw [hβ1, List.mem_singleton] at hy; subst hy
          exact absurd hxy (not_lt_of_gt (hα_a₂ x hx))
        obtain ⟨hAv₁, hAv₂, hv₂ne, hrel_β⟩ := (isAndreIPerm_split_iff hβ_len2
          (splitMin_nodup_right hw hnd) (hb_eq ▸ hβ_app) hv₁_lt hv₂_lt).mp hAβ
        let z := α ++ [b] ++ v₂; have hz_eq : z = α ++ [a₂] ++ v₂ := by simp [z, hb_eq]
        have hz_nd : z.Nodup := by
          have hpz : List.Perm (v₁ ++ z) (α ++ β) := by
            rw [hβ_app]; exact List.perm_iff_count.mpr fun _ ↦ by
              simp only [z, List.count_append]; omega
          exact (List.nodup_append.mp (hpz.nodup_iff.mpr hnd_rem)).2.1
        have hz_len2 : 2 ≤ z.length := by have := List.length_pos_of_ne_nil hv₂ne; simp [z]; omega
        have hz_ne : z ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hAz : IsAndreIPerm z := by
          rw [hz_eq]; refine (isAndreIPerm_split_iff (hz_eq ▸ hz_len2) (hz_eq ▸ hz_nd) rfl
            hα_a₂ hv₂_lt).mpr ⟨hAα, hAv₂, hv₂ne, fun x hx ↦ ?_⟩
          obtain ⟨y₀, hy₀, hxy₀⟩ := hrel x hx; rw [hβ_app, hb_eq] at hy₀
          simp only [List.mem_append, List.mem_singleton] at hy₀
          rcases hy₀ with (hy₁ | rfl) | hy₂
          · obtain ⟨y, hy, hy₀y⟩ := hrel_β y₀ hy₁; exact ⟨y, hy, lt_trans hxy₀ hy₀y⟩
          · exact absurd hxy₀ (not_lt_of_gt (hα_a₂ x hx))
          · exact ⟨y₀, hy₂, hxy₀⟩
        have hlen_β_eq := splitMin_len_sum hβne
        change v₁.length + 1 + v₂.length = β.length at hlen_β_eq
        obtain ⟨hII_u₁, hinv_u₁, _, hdes_u₁⟩ := ih v₁.length (by omega)
          (splitMin_nodup_left hβne (splitMin_nodup_right hw hnd)) hAv₁ rfl
        obtain ⟨hII_u₂, hinv_u₂, hlast_u₂, hdes_u₂⟩ :=
          ih z.length (by simp [z]; omega) hz_nd hAz rfl
        let u := foataHanH v₁ ++ [a₁] ++ foataHanH z
        have h_fw : foataHanH w = u := by
          simpa [u, z, hb_eq] using foataHanH_step_fwd_pos hnd hw3 happ hα_lt hβ_lt
            (hb_eq ▸ hβ_app) hv₁_lt hv₂_lt hα_a₂
        have hu_perm : List.Perm u w := h_fw ▸ foataHanH_perm w
        have hu_nd : u.Nodup := hu_perm.nodup_iff.mpr hnd
        have hu_len3 : 3 ≤ u.length := hu_perm.length_eq.symm ▸ hw3
        have hu₁_lt : ∀ x ∈ foataHanH v₁, a₁ < x :=
          fun _ hx ↦ hβ_lt _ (by rw [hβ_app]; simp [(foataHanH_perm v₁).mem_iff.mp hx])
        have hu₂_lt : ∀ x ∈ foataHanH z, a₁ < x := fun x hx ↦ by
          rcases (by simpa [z] using (foataHanH_perm z).mem_iff.mp hx :
            x ∈ α ∨ x = b ∨ x ∈ v₂) with hxα | rfl | hxv₂
          exacts [hα_lt x hxα, hβ_lt b (splitMin_min_mem β hβne),
            hβ_lt x (by rw [hβ_app]; simp [hxv₂])]
        have hu₂_ne : foataHanH z ≠ [] := foataHanH_ne_nil hz_ne
        have hII_u : IsAndreIIPerm u :=
          (isAndreIIPerm_split_iff (by omega) hu_nd rfl hu₁_lt hu₂_lt).mpr
            ⟨hII_u₁, hII_u₂, hu₂_ne, fun x hx ↦ ⟨a₂, (foataHanH_perm z).mem_iff.mpr
              (by simp [hz_eq]), hv₁_lt x ((foataHanH_perm v₁).mem_iff.mp hx)⟩⟩
        refine ⟨h_fw ▸ hII_u, ?_, ?_, ?_⟩
        · rw [h_fw, foataHanH_step_inv_bridge rfl hu_nd hu_len3 hu₁_lt hu₂_lt hu₂_ne hinv_u₁
            hinv_u₂ hz_ne]
          have hlt_max : v₁.foldr max 0 < z.foldr max 0 := by
            obtain ⟨y₀, hy₀⟩ := List.exists_mem_of_ne_nil v₂ hv₂ne
            by_cases hv₁_ne : v₁ = []
            · rw [hv₁_ne]; have hy₀_pos : 0 < y₀ := by have := hv₂_lt y₀ hy₀; omega
              exact lt_of_lt_of_le hy₀_pos (le_foldr_max (by simp [z, hy₀]))
            · obtain ⟨y, hy, hmy⟩ := hrel_β _ (foldr_max_mem hv₁_ne)
              exact lt_of_lt_of_le hmy (le_foldr_max (by simp [z, hy]))
          dsimp only; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt_max h)]
          have hspz : splitMin z hz_ne = (α, b, v₂) := (splitMin_eq_iff hz_ne hz_nd).mpr
            ⟨rfl, fun x hx ↦ hb_eq ▸ hα_a₂ x hx, fun x hx ↦ hb_eq ▸ hv₂_lt x hx⟩
          rw [hspz]; change α ++ [a₁] ++ v₁ ++ [b] ++ v₂ = w; rw [happ, hβ_app]
          simp [List.append_assoc]
        · intro hne
          have huv : (foataHanH v₁ ++ [a₁]) ++ foataHanH z ≠ [] := by simp
          rw [lastLetter_eq_of_eq (h₂ := huv) (by simpa [u, List.append_assoc] using h_fw),
            lastLetter_append_of_ne_nil hu₂_ne huv, hlast_u₂ hz_ne]
          by_cases hαne : α = []
          · have h1 := (spike_eq_of_eq (h₁ := hz_ne) (by simp [hz_eq, hαne])).trans
              (spike_cons_of_forall_le hv₂ne fun x hx ↦ (hv₂_lt x hx).le)
            have h2 := (spike_eq_of_eq (h₁ := hne) (by simp [happ', hαne])).trans
              (spike_cons_of_forall_le hβne fun x hx ↦ (hβ_lt x hx).le)
            have hβ_ne' : (v₁ ++ [b]) ++ v₂ ≠ [] := by simp
            rw [h1, h2, lastLetter_eq_of_eq (h₁ := hβne) (h₂ := hβ_ne')
              (by simpa [List.append_assoc] using hβ_app), lastLetter_append_of_ne_nil hv₂ne hβ_ne']
          · have hz_ne' : α ++ a₂ :: v₂ ≠ [] := List.append_ne_nil_of_left_ne_nil hαne _
            have hw_ne' : α ++ a₁ :: β ≠ [] := List.append_ne_nil_of_left_ne_nil hαne _
            rw [spike_eq_of_eq (h₂ := hz_ne') (by simpa using hz_eq),
              spike_append_cons_of_lt hαne (hα_a₂ _ (List.head_mem hαne)) hz_ne',
              spike_eq_of_eq (h₂ := hw_ne') happ',
              spike_append_cons_of_lt hαne (hα_lt _ (List.head_mem hαne)) hw_ne']
        · have hβ_nd : (v₁ ++ b :: v₂).Nodup := by
            have h2 : β.Nodup := splitMin_nodup_right hw hnd; rw [hβ_app] at h2; simpa using h2
          have hdes_β : des β = des v₁ + des v₂ + (if v₁ = [] then 0 else 1) := by
            conv_lhs => rw [hβ_app]
            exact des_append_min_cons hβ_nd hv₂ne
              (fun x hx ↦ hb_eq ▸ hv₁_lt x hx) (fun x hx ↦ hb_eq ▸ hv₂_lt x hx)
          have hdes_z : des z = des α + des v₂ + (if α = [] then 0 else 1) :=
            des_append_min_cons (by simpa [z] using hz_nd) hv₂ne
              (fun x hx ↦ hb_eq ▸ hα_a₂ x hx) (fun x hx ↦ hb_eq ▸ hv₂_lt x hx)
          have hdes_u := des_append_min_cons (by simpa [u] using hu_nd) hu₂_ne hu₁_lt hu₂_lt
          rw [h_fw, hdes_u]; dsimp only [v₁, spβ] at *; rw [hdes_u₁, hdes_u₂]
          simp only [foataHanH_eq_nil_iff, hdes_z, hdes_w, hdes_β]; omega
      · have ha₂_α : a₂ ∈ α := (List.mem_append.mp (splitMin_min_mem _ hrem)).resolve_right ha₂_β
        have hαne : α ≠ [] := List.ne_nil_of_mem ha₂_α
        have hβ_a₂ : ∀ x ∈ β, a₂ < x := fun x hx ↦
          lt_of_le_of_ne (ha₂_le x (List.mem_append_right α hx)) (fun e ↦ ha₂_β (e ▸ hx))
        let u := foataHanH β ++ [a₁] ++ foataHanH α
        have h_fw : foataHanH w = u := foataHanH_step_fwd_neg hnd hw3 happ hα_lt hβ_lt hαne ha₂_α
          (fun _ hx ↦ ha₂_le _ (List.mem_append_left β hx)) hβ_a₂
        obtain ⟨hII_u₁, hinv_u₁, _, hdes_u₁⟩ :=
          ih β.length (splitMin_length_right_lt w hw) (splitMin_nodup_right hw hnd) hAβ rfl
        obtain ⟨hII_u₂, hinv_u₂, hlast_u₂, hdes_u₂⟩ :=
          ih α.length (splitMin_length_left_lt w hw) (splitMin_nodup_left hw hnd) hAα rfl
        have hu_perm : List.Perm u w := h_fw ▸ foataHanH_perm w
        have hu_nd : u.Nodup := hu_perm.nodup_iff.mpr hnd
        have hu_len3 : 3 ≤ u.length := hu_perm.length_eq.symm ▸ hw3
        have hu₁_lt : ∀ x ∈ foataHanH β, a₁ < x :=
          fun _ hx ↦ hβ_lt _ ((foataHanH_perm β).mem_iff.mp hx)
        have hu₂_lt : ∀ x ∈ foataHanH α, a₁ < x :=
          fun _ hx ↦ hα_lt _ ((foataHanH_perm α).mem_iff.mp hx)
        have hu₂_ne : foataHanH α ≠ [] := foataHanH_ne_nil hαne
        have hII_u : IsAndreIIPerm u :=
          (isAndreIIPerm_split_iff (by omega) hu_nd rfl hu₁_lt hu₂_lt).mpr
            ⟨hII_u₁, hII_u₂, hu₂_ne, fun x hx ↦ ⟨a₂, (foataHanH_perm α).mem_iff.mpr ha₂_α,
              hβ_a₂ x ((foataHanH_perm β).mem_iff.mp hx)⟩⟩
        refine ⟨h_fw ▸ hII_u, ?_, ?_, ?_⟩
        · rw [h_fw, foataHanH_step_inv_bridge rfl hu_nd hu_len3 hu₁_lt hu₂_lt hu₂_ne hinv_u₁
            hinv_u₂ hαne]
          have hnot_lt : ¬ β.foldr max 0 < α.foldr max 0 := by
            obtain ⟨y, hy, hmy⟩ := hrel _ (foldr_max_mem hαne)
            exact not_lt_of_ge (le_trans hmy.le (le_foldr_max hy))
          dsimp only; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_lt)]
          exact splitMin_append w hw
        · have huv : (foataHanH β ++ [a₁]) ++ foataHanH α ≠ [] := by simp
          have hw_ne' : α ++ a₁ :: β ≠ [] := List.append_ne_nil_of_left_ne_nil hαne _
          intro _
          rw [lastLetter_eq_of_eq (h₂ := huv) (by simpa [u, List.append_assoc] using h_fw),
            lastLetter_append_of_ne_nil hu₂_ne huv, hlast_u₂ hαne,
            spike_eq_of_eq (h₂ := hw_ne') happ',
            spike_append_cons_of_lt hαne (hα_lt _ (List.head_mem hαne)) hw_ne']
        · have hdes_u := des_append_min_cons (by simpa [u] using hu_nd) hu₂_ne hu₁_lt hu₂_lt
          rw [h_fw, hdes_u]; dsimp only [α, β, sp] at *; rw [hdes_u₁, hdes_u₂]
          simp only [foataHanH_eq_nil_iff, hdes_w]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hβne),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hαne)]; omega
    · have hlen2 : w.length ≤ 2 := by omega
      have hfw : foataHanH w = w := foataHanH_of_length_le_two hlen2
      refine ⟨?_, by rw [hfw, foataHanHInv_of_length_le_two hlen2], fun hne ↦ ?_, by rw [hfw]⟩
      · rw [hfw]; exact (isAndreI_iff_isAndreII_of_length_le_two hnd hlen2).mp hA
      · rw [lastLetter_eq_of_eq (h₂ := hne) hfw]
        exact (by
          rintro z hz rfl hz_nd hz_A hz_len; rcases z with _ | ⟨x, _ | ⟨y, ys⟩⟩
          · exact absurd rfl hne
          · symm; rw [spike_cons_eq_getLast]; rfl
          · obtain rfl : ys = [] :=
              List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hz_len; omega)
            have hxy : x < y := by
              by_contra hnot
              have hne_xy : x ≠ y := fun e ↦ (List.nodup_cons.mp hz_nd).1 (by simp [e])
              have hsp : splitMin [x, y] (List.cons_ne_nil x [y]) = ([x], y, []) :=
                (splitMin_eq_iff (List.cons_ne_nil x [y]) hz_nd).mpr ⟨rfl, fun a ha ↦ by
                  simp only [List.mem_singleton] at ha
                  exact ha ▸ lt_of_le_of_ne (not_lt.mp hnot) hne_xy.symm, by simp⟩
              rw [isAndreIPerm_def, isAndreWith_iff_of_two_le _ (by simp)] at hz_A
              dsimp only at hz_A; rw [hsp] at hz_A; exact hz_A.2.2.1 rfl
            exact (spike_cons_of_forall_le (List.cons_ne_nil y [])
              (fun z hz ↦ by simp at hz; omega)).symm :
          ∀ (z : List ℕ) (hz : z ≠ []), z = w → z.Nodup → IsAndreIPerm z → z.length ≤ 2 →
            lastLetter z hz = spike w hne) w hne rfl hnd hA hlen2

private lemma isAndreIPerm_foataHanHInv_and_rightInv {u : List ℕ}
    (hnd : u.Nodup) (hII : IsAndreIIPerm u) :
    IsAndreIPerm (foataHanHInv u) ∧ foataHanH (foataHanHInv u) = u := by
  induction hn : u.length using Nat.strong_induction_on generalizing u with
  | ind _ ih =>
    subst hn; by_cases hu3 : 3 ≤ u.length
    · have hu : u ≠ [] := List.ne_nil_of_length_pos (by omega)
      let sp := splitMin u hu; let α' := sp.1; let a₁ := sp.2.1; let β' := sp.2.2
      have happ : u = α' ++ [a₁] ++ β' := (splitMin_append u hu).symm
      have hα'_lt : ∀ x ∈ α', a₁ < x := fun _ hx ↦ splitMin_lt_left hu hx
      have hβ'_lt : ∀ x ∈ β', a₁ < x := fun _ hx ↦ splitMin_lt_right hu hnd hx
      obtain ⟨hIIα', hIIβ', hβ'ne, hrel_II⟩ :=
        (isAndreIIPerm_split_iff (by omega) hnd happ hα'_lt hβ'_lt).mp hII
      obtain ⟨hAv₁, hfv₁⟩ :=
        ih α'.length (splitMin_length_left_lt u hu) (splitMin_nodup_left hu hnd) hIIα' rfl
      obtain ⟨hAz, hfz⟩ :=
        ih β'.length (splitMin_length_right_lt u hu) (splitMin_nodup_right hu hnd) hIIβ' rfl
      let v₁ := foataHanHInv α'; let z := foataHanHInv β'
      have pv₁ : List.Perm v₁ α' := foataHanHInv_perm α'
      have pz : List.Perm z β' := foataHanHInv_perm β'
      have hz_ne : z ≠ [] := fun h0 ↦ hβ'ne (by rw [h0] at pz; exact pz.symm.eq_nil)
      have hz_nd : z.Nodup := pz.nodup_iff.mpr (splitMin_nodup_right hu hnd)
      have hv₁_a₁ : ∀ x ∈ v₁, a₁ < x := fun _ hx ↦ hα'_lt _ (pv₁.mem_iff.mp hx)
      have hz_a₁ : ∀ x ∈ z, a₁ < x := fun _ hx ↦ hβ'_lt _ (pz.mem_iff.mp hx)
      let spz := splitMin z hz_ne; let v₀ := spz.1; let a₂ := spz.2.1; let v₂ := spz.2.2
      have hz_app : z = v₀ ++ [a₂] ++ v₂ := (splitMin_append z hz_ne).symm
      have hv₀_a₂ : ∀ x ∈ v₀, a₂ < x := fun _ hx ↦ splitMin_lt_left hz_ne hx
      have hv₂_a₂ : ∀ x ∈ v₂, a₂ < x := fun _ hx ↦ splitMin_lt_right hz_ne hz_nd hx
      have hv₁_a₂ : ∀ x ∈ v₁, a₂ < x := fun x hx ↦ by
        obtain ⟨y, hy, hyx⟩ := hrel_II x (pv₁.mem_iff.mp hx)
        exact lt_of_le_of_lt (splitMin_le_of_mem hz_ne (pz.mem_iff.mpr hy)) hyx
      have hnd_sp : (α' ++ a₁ :: β').Nodup := by have h := hnd; rw [happ] at h; simpa using h
      have hdisj_v₁z : ∀ x ∈ v₁, x ∉ z := fun x hx hxz ↦
        (List.nodup_append.mp hnd_sp).2.2 x (pv₁.mem_iff.mp hx) x
          (List.mem_cons_of_mem a₁ (pz.mem_iff.mp hxz)) rfl
      rw [foataHanHInv_of_three_le hu3, foataHanHInvStep, dite_eq_left_of_eq_true (eq_true hu3)]
      dsimp only; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hβ'ne),
        dite_eq_right_of_eq_false (eq_false hz_ne)]
      by_cases hlt : v₁.foldr max 0 < z.foldr max 0
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
        let w := v₀ ++ [a₁] ++ v₁ ++ [a₂] ++ v₂; let β := v₁ ++ [a₂] ++ v₂
        have hw_eq : w = v₀ ++ [a₁] ++ β := by simp [w, β, List.append_assoc]
        have hw_perm : List.Perm w u := (hz_app ▸ split_perm_rearrange v₀ v₁ v₂ a₁ a₂).trans
          (((pv₁.append (.refl [a₁])).append pz).trans (happ ▸ .refl _))
        have hw_nd : w.Nodup := hw_perm.nodup_iff.mpr hnd
        have hw_len3 : 3 ≤ w.length := hw_perm.length_eq.symm ▸ hu3
        have hz_len2 : 2 ≤ z.length := by
          by_contra hlt2; obtain ⟨hv0, hv2⟩ := length_eq_one_splitMin hz_app hlt2
          have hz1 : z = [a₂] := by rw [hz_app, hv0, hv2]; simp
          have hv₁_ne : v₁ ≠ [] := by
            have hl := splitMin_len_sum hu; change α'.length + 1 + β'.length = u.length at hl
            have h1 := pv₁.length_eq; have h2 := pz.length_eq
            have hzl : z.length = 1 := by rw [hz1]; rfl
            exact List.ne_nil_of_length_pos (by omega)
          obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil v₁ hv₁_ne
          have hzx : z.foldr max 0 < v₁.foldr max 0 := by
            rw [hz1]; simp only [List.foldr_cons, List.foldr_nil, Nat.max_zero]
            exact lt_of_lt_of_le (hv₁_a₂ x hx) (le_foldr_max hx)
          exact absurd hlt (not_lt_of_gt hzx)
        obtain ⟨hAv₀, hAv₂, hv₂ne, hrel_z⟩ :=
          (isAndreIPerm_split_iff hz_len2 hz_nd hz_app hv₀_a₂ hv₂_a₂).mp hAz
        have hβ_nd : β.Nodup := by
          have h1 := hw_nd; rw [hw_eq, List.append_assoc, List.singleton_append] at h1
          exact (List.nodup_cons.mp (List.nodup_append.mp h1).2.1).2
        have hβ_len2 : 2 ≤ β.length := by have := List.length_pos_of_ne_nil hv₂ne; simp [β]; omega
        have hβ_ne : β ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hz_max_v₂ : z.foldr max 0 ∈ v₂ := by
          have hm' : z.foldr max 0 ∈ v₀ ++ [a₂] ++ v₂ := hz_app ▸ foldr_max_mem hz_ne
          simp only [List.mem_append, List.mem_singleton] at hm'
          rcases hm' with (hm₀ | hm_eq) | hm₂
          · obtain ⟨_, hy, hmy⟩ := hrel_z _ hm₀
            exact absurd (le_foldr_max (by rw [hz_app]; simp [hy])) (not_le_of_gt hmy)
          · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil v₂ hv₂ne
            exact absurd (hm_eq ▸ le_foldr_max (by rw [hz_app]; simp [hy]))
              (not_le_of_gt (hv₂_a₂ y hy))
          · exact hm₂
        have hAβ : IsAndreIPerm β := (isAndreIPerm_split_iff hβ_len2 hβ_nd rfl hv₁_a₂ hv₂_a₂).mpr
          ⟨hAv₁, hAv₂, hv₂ne, fun _ hx ↦ ⟨z.foldr max 0, hz_max_v₂,
            lt_of_le_of_lt (le_foldr_max hx) hlt⟩⟩
        have hv₀_a₁ : ∀ x ∈ v₀, a₁ < x := fun x hx ↦ hz_a₁ x (by rw [hz_app]; simp [hx])
        have hβ_a₁ : ∀ x ∈ β, a₁ < x := fun x hx ↦ by
          rcases (by simpa [β] using hx : x ∈ v₁ ∨ x = a₂ ∨ x ∈ v₂) with hx₁ | rfl | hx₂
          exacts [hv₁_a₁ x hx₁, hz_a₁ a₂ (splitMin_min_mem z hz_ne),
            hz_a₁ x (by rw [hz_app]; simp [hx₂])]
        have hAw : IsAndreIPerm w := by
          have hlen_w : 2 ≤ (v₀ ++ [a₁] ++ β).length := by rw [← hw_eq]; omega
          rw [hw_eq]; refine (isAndreIPerm_split_iff hlen_w (hw_eq ▸ hw_nd) rfl hv₀_a₁ hβ_a₁).mpr
            ⟨hAv₀, hAβ, hβ_ne, fun x hx ↦ ?_⟩
          obtain ⟨y, hy, hxy⟩ := hrel_z x hx; exact ⟨y, by simp [β, hy], hxy⟩
        exact ⟨hAw, by
          rw [foataHanH_step_fwd_pos hw_nd hw_len3 hw_eq hv₀_a₁ hβ_a₁ rfl hv₁_a₂ hv₂_a₂ hv₀_a₂,
            ← hz_app, hfv₁, hfz]; exact happ.symm⟩
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)]
        let w := z ++ [a₁] ++ v₁
        have hw_perm : List.Perm w u := (((pz.append (.refl [a₁])).append pv₁).trans
          (perm_rearrange_case_two α' β' a₁)).trans (happ ▸ .refl _)
        have hw_nd : w.Nodup := hw_perm.nodup_iff.mpr hnd
        have hw_len3 : 3 ≤ w.length := hw_perm.length_eq.symm ▸ hu3
        have hv₁_ne : v₁ ≠ [] := by
          intro hv₁0; rw [hv₁0] at hlt; simp only [List.foldr_nil, not_lt, Nat.le_zero] at hlt
          have hz2 : 2 ≤ z.length := by
            have hl := splitMin_len_sum hu; change α'.length + 1 + β'.length = u.length at hl
            have h1 := pv₁.length_eq; have h2 := pz.length_eq
            have hvl : v₁.length = 0 := by rw [hv₁0]; rfl
            omega
          rcases z with _ | ⟨c, _ | ⟨d, ds⟩⟩
          · simp at hz2
          · simp at hz2
          · have hcd : c ≠ d := fun e ↦ (List.nodup_cons.mp hz_nd).1 (e ▸ List.mem_cons_self)
            have hc0 : c ≤ 0 := hlt ▸ le_foldr_max List.mem_cons_self
            have hd0 : d ≤ 0 := hlt ▸ le_foldr_max (List.mem_cons_of_mem c List.mem_cons_self)
            omega
        have hAw : IsAndreIPerm w :=
          (isAndreIPerm_split_iff (by omega) hw_nd rfl hz_a₁ hv₁_a₁).mpr
            ⟨hAz, hAv₁, hv₁_ne, fun x hx ↦ by
              have hm₁ := foldr_max_mem hv₁_ne
              exact ⟨v₁.foldr max 0, hm₁, lt_of_le_of_ne ((le_foldr_max hx).trans (not_lt.mp hlt))
                (fun e ↦ hdisj_v₁z _ hm₁ (e ▸ hx))⟩⟩
        exact ⟨hAw, by
          rw [foataHanH_step_fwd_neg hw_nd hw_len3 rfl hz_a₁ hv₁_a₁ hz_ne
              (splitMin_min_mem z hz_ne) (fun _ hx ↦ splitMin_le_of_mem hz_ne hx) hv₁_a₂,
            hfv₁, hfz]; exact happ.symm⟩
    · rw [foataHanHInv_of_length_le_two (by omega), foataHanH_of_length_le_two (by omega)]
      exact ⟨(isAndreI_iff_isAndreII_of_length_le_two hnd (by omega)).mpr hII, rfl⟩

/-- `foataHanH` maps `andreIPerms S` into `andreIIPerms S`. -/
theorem foataHanH_mem_andreIIPerms {S : Finset ℕ} {w : List ℕ} (hw : w ∈ andreIPerms S) :
    foataHanH w ∈ andreIIPerms S := by
  obtain ⟨hw_perm, hA⟩ := mem_andreIPerms_iff.mp hw; have hp := foataHanH_perm w
  refine mem_andreIIPerms_iff.mpr ⟨⟨hp.nodup_iff.mpr hw_perm.nodup, ?_⟩,
    (foataHanH_props_aux hw_perm.nodup hA).1⟩
  ext x; rw [List.mem_toFinset, hp.mem_iff, ← List.mem_toFinset, hw_perm.toFinset_eq]

/-- `foataHanHInv` maps `andreIIPerms S` into `andreIPerms S`. -/
theorem foataHanHInv_mem_andreIPerms {S : Finset ℕ} {u : List ℕ} (hu : u ∈ andreIIPerms S) :
    foataHanHInv u ∈ andreIPerms S := by
  obtain ⟨hu_perm, hII⟩ := mem_andreIIPerms_iff.mp hu; have hp := foataHanHInv_perm u
  refine mem_andreIPerms_iff.mpr ⟨⟨hp.nodup_iff.mpr hu_perm.nodup, ?_⟩,
    (isAndreIPerm_foataHanHInv_and_rightInv hu_perm.nodup hII).1⟩
  ext x; rw [List.mem_toFinset, hp.mem_iff, ← List.mem_toFinset, hu_perm.toFinset_eq]

/-- `foataHanHInv` is a left inverse to `foataHanH` on `andreIPerms S`. -/
theorem foataHanHInv_foataHanH {S : Finset ℕ} {w : List ℕ} (hw : w ∈ andreIPerms S) :
    foataHanHInv (foataHanH w) = w :=
  (foataHanH_props_aux (mem_andreIPerms_iff.mp hw).1.nodup (mem_andreIPerms_iff.mp hw).2).2.1

/-- `foataHanHInv` is a right inverse to `foataHanH` on `andreIIPerms S`. -/
theorem foataHanH_foataHanHInv {S : Finset ℕ} {u : List ℕ} (hu : u ∈ andreIIPerms S) :
    foataHanH (foataHanHInv u) = u :=
  (isAndreIPerm_foataHanHInv_and_rightInv (mem_andreIIPerms_iff.mp hu).1.nodup
    (mem_andreIIPerms_iff.mp hu).2).2

/-- Bijection between `andreIPerms S` and `andreIIPerms S` induced by `foataHanH` and
`foataHanHInv`. -/
def foataHanHEquiv (S : Finset ℕ) :
    { w : List ℕ // w ∈ andreIPerms S } ≃ { u : List ℕ // u ∈ andreIIPerms S } where
  toFun w := ⟨foataHanH w.1, foataHanH_mem_andreIIPerms w.2⟩
  invFun u := ⟨foataHanHInv u.1, foataHanHInv_mem_andreIPerms u.2⟩
  left_inv w := subtype_val_eq (foataHanHInv_foataHanH w.2)
  right_inv u := subtype_val_eq (foataHanH_foataHanHInv u.2)

@[simp] theorem foataHanHEquiv_apply_coe (S : Finset ℕ)
    (w : { w : List ℕ // w ∈ andreIPerms S }) : (foataHanHEquiv S w).1 = foataHanH w.1 := by
  rw [foataHanHEquiv]; rfl

@[simp] theorem foataHanHEquiv_symm_apply_coe (S : Finset ℕ)
    (u : { u : List ℕ // u ∈ andreIIPerms S }) :
    ((foataHanHEquiv S).symm u).1 = foataHanHInv u.1 := by rw [foataHanHEquiv]; rfl

/-- For any nonempty `w ∈ andreIPerms S`, `lastLetter (foataHanH w)` equals `spike w`. -/
theorem lastLetter_foataHanH {S : Finset ℕ} {w : List ℕ} (hw : w ∈ andreIPerms S) (hne : w ≠ []) :
    lastLetter (foataHanH w) (foataHanH_ne_nil hne) = spike w hne :=
  (foataHanH_props_aux (mem_andreIPerms_iff.mp hw).1.nodup (mem_andreIPerms_iff.mp hw).2).2.2.1 hne

/-- `foataHanH` preserves the descent statistic `des` on `andreIPerms S`. -/
theorem des_foataHanH {S : Finset ℕ} {w : List ℕ} (hw : w ∈ andreIPerms S) :
    des (foataHanH w) = des w :=
  (foataHanH_props_aux (mem_andreIPerms_iff.mp hw).1.nodup (mem_andreIPerms_iff.mp hw).2).2.2.2

end FoataHanH

/-! ### 2. Composite Bijection `Γ = h ∘ g`, `prop:Gamma`, and Theorem `thm-main2` -/

section GammaAndEquidistribution

/-- Foata–Han composite bijection `Γ = h ∘ g` mapping `andreIPermsN n` to `andreIIPermsN n`. -/
@[expose] def gammaBijection (n : ℕ) (w : List ℕ) : List ℕ := foataHanH (foataHanG n w)

/-- Explicit inverse `Γ⁻¹ = g ∘ h⁻¹` mapping `andreIIPermsN n` to `andreIPermsN n`. -/
@[expose] def gammaBijectionInv (n : ℕ) (u : List ℕ) : List ℕ := foataHanG n (foataHanHInv u)

/-- Concrete evaluation of `gammaBijection 11` on `[6, 5, 8, 7, 10, 1, 3, 2, 9, 4, 11]`. -/
theorem gammaBijection_example_eleven :
    let π := [6, 5, 8, 7, 10, 1, 3, 2, 9, 4, 11]
    π ∈ andreIPermsN 11 ∧ gammaBijection 11 π = [11, 9, 10, 3, 8, 1, 5, 2, 7, 4, 6] ∧
      gammaBijection 11 π ∈ andreIIPermsN 11 ∧ des (gammaBijection 11 π) = des π := by
  dsimp only; rw [gammaBijection, foataHanG_example_eleven.2.2.1, foataHanH_example_eleven.2.2.1]
  simp only [mem_andreIPermsN_iff, mem_andreIIPermsN_iff]; decide

/-- Bijection between `andreIPermsN n` and `andreIIPermsN n` induced by `Γ = h ∘ g`. -/
def gammaBijectionEquiv (n : ℕ) :
    { w : List ℕ // w ∈ andreIPermsN n } ≃ { u : List ℕ // u ∈ andreIIPermsN n } :=
  ((foataHanGEquiv n).trans (Equiv.subtypeEquivRight fun _ ↦ by rw [andreIPermsN_def])).trans
    ((foataHanHEquiv (posRange n)).trans
      (Equiv.subtypeEquivRight fun _ ↦ by rw [← andreIIPermsN_def]))

@[simp] theorem gammaBijectionEquiv_apply_coe (n : ℕ)
    (w : { w : List ℕ // w ∈ andreIPermsN n }) :
    (gammaBijectionEquiv n w).1 = gammaBijection n w.1 := by
  simp [gammaBijectionEquiv, gammaBijection]

@[simp] theorem gammaBijectionEquiv_symm_apply_coe (n : ℕ)
    (u : { u : List ℕ // u ∈ andreIIPermsN n }) :
    ((gammaBijectionEquiv n).symm u).1 = gammaBijectionInv n u.1 := by
  simp [gammaBijectionEquiv, gammaBijectionInv]

/-- Statistic-tracking identity for `Γ = h ∘ g`: for `1 ≤ n` and any `w ∈ andreIPermsN n`,
`lastLetter (Γ(w)) = n + 1 - firstLetter w` and `des (Γ(w)) = des w`. -/
theorem prop_Gamma {n : ℕ} (hn : 1 ≤ n) (w : { w : List ℕ // w ∈ andreIPermsN n }) :
    lastLetter (gammaBijectionEquiv n w).1
        (ne_nil_of_mem_andreIIPermsN hn (gammaBijectionEquiv n w).2) =
      n + 1 - firstLetter w.1 (ne_nil_of_mem_andreIPermsN hn w.2) ∧
      des (gammaBijectionEquiv n w).1 = des w.1 := by
  have hg_mem : foataHanG n w.1 ∈ andreIPerms (posRange n) := by
    rw [← andreIPermsN_def]; exact foataHanG_mem_andreIPermsN w.2
  have hg_ne := ne_nil_of_mem_andreIPermsN hn (foataHanG_mem_andreIPermsN w.2)
  refine ⟨?_, ?_⟩
  · rw [lastLetter_eq_of_eq (h₂ := foataHanH_ne_nil hg_ne) (gammaBijectionEquiv_apply_coe n w),
      lastLetter_foataHanH hg_mem hg_ne, spike_foataHanG hn w.2]
  · rw [gammaBijectionEquiv_apply_coe, gammaBijection, des_foataHanH hg_mem, des_foataHanG w.2]

/-- Complementary form of the first identity in `prop_Gamma`:
`n + 1 - lastLetter (Γ(w)) = firstLetter w` for `1 ≤ n`. -/
theorem sub_lastLetter_gammaBijectionEquiv {n : ℕ} (hn : 1 ≤ n)
    (w : { w : List ℕ // w ∈ andreIPermsN n }) :
    n + 1 - lastLetter (gammaBijectionEquiv n w).1
        (ne_nil_of_mem_andreIIPermsN hn (gammaBijectionEquiv n w).2) =
      firstLetter w.1 (ne_nil_of_mem_andreIPermsN hn w.2) := by
  rw [(prop_Gamma hn w).1]
  have hmem := mem_posRange_iff.mp (((mem_andreIPermsN_iff.mp w.2).1.mem_iff _).mp
    (List.head_mem (ne_nil_of_mem_andreIPermsN hn w.2)))
  rw [firstLetter_def]; omega

/-- First bivariate equidistribution identity: for `1 ≤ n` and any commutative semiring `R` with
`q, t : R`, the sum of `q ^ des w * t ^ firstLetter w` over `andreIPermsN n` equals the sum of
`q ^ des u * t ^ (n + 1 - lastLetter u)` over `andreIIPermsN n`. -/
theorem eq_equidistribution_first {R : Type*} [CommSemiring R] (q t : R) {n : ℕ} (hn : 1 ≤ n) :
    ∑ w ∈ (andreIPermsN n).attach,
        q ^ des w.1 * t ^ firstLetter w.1 (ne_nil_of_mem_andreIPermsN hn w.2) =
      ∑ u ∈ (andreIIPermsN n).attach,
        q ^ des u.1 * t ^ (n + 1 - lastLetter u.1 (ne_nil_of_mem_andreIIPermsN hn u.2)) := by
  refine Finset.sum_bij (fun w _ ↦ gammaBijectionEquiv n w) (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ (gammaBijectionEquiv n).injective h)
    (fun u _ ↦ ⟨(gammaBijectionEquiv n).symm u, Finset.mem_attach _ _,
      (gammaBijectionEquiv n).apply_symm_apply u⟩) fun w _ ↦ ?_
  rw [(prop_Gamma hn w).2, sub_lastLetter_gammaBijectionEquiv hn w]

/-- Specialization of `eq_equidistribution_first` to `MvPolynomial (Fin 2) ℤ` for all `1 ≤ n`. -/
theorem eq_equidistribution_first_mvPoly {n : ℕ} (hn : 1 ≤ n) :
    ∑ w ∈ (andreIPermsN n).attach,
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ des w.1 *
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ^
            firstLetter w.1 (ne_nil_of_mem_andreIPermsN hn w.2) =
      ∑ u ∈ (andreIIPermsN n).attach,
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ des u.1 *
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ^
            (n + 1 - lastLetter u.1 (ne_nil_of_mem_andreIIPermsN hn u.2)) :=
  eq_equidistribution_first (MvPolynomial.X 0) (MvPolynomial.X 1) hn

/-- Combined André–Entringer bivariate equidistribution over any commutative semiring `R` for all
`2 ≤ n`, equating `(des, firstLetter)` on `andreIPermsN n`, `(des, n + 1 - lastLetter)` on
`andreIIPermsN n`, and `(des, n - lastLetter)` on `simsunPerms (n - 1)`. -/
theorem thm_main2 {R : Type*} [CommSemiring R] (q t : R) {n : ℕ} (hn : 2 ≤ n) :
    (∑ w ∈ (andreIPermsN n).attach,
        q ^ des w.1 * t ^ firstLetter w.1 (ne_nil_of_mem_andreIPermsN (by omega) w.2) =
      ∑ u ∈ (andreIIPermsN n).attach,
        q ^ des u.1 *
          t ^ (n + 1 - lastLetter u.1 (ne_nil_of_mem_andreIIPermsN (by omega) u.2))) ∧
    (∑ u ∈ (andreIIPermsN n).attach,
        q ^ des u.1 *
          t ^ (n + 1 - lastLetter u.1 (ne_nil_of_mem_andreIIPermsN (by omega) u.2)) =
      ∑ u ∈ (simsunPerms (n - 1)).attach,
        q ^ des u.1 *
          t ^ (n - lastLetter u.1 (ne_nil_of_mem_simsunPerms (by omega) u.2))) :=
  ⟨eq_equidistribution_first q t (by omega), eq_equidistribution_second q t hn⟩

/-- Specialization of `thm_main2` to `MvPolynomial (Fin 2) ℤ` for all `2 ≤ n`. -/
theorem thm_main2_mvPolynomial {n : ℕ} (hn : 2 ≤ n) :
    (∑ w ∈ (andreIPermsN n).attach,
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ des w.1 *
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ^
            firstLetter w.1 (ne_nil_of_mem_andreIPermsN (by omega) w.2) =
      ∑ u ∈ (andreIIPermsN n).attach,
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ des u.1 *
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ^
            (n + 1 - lastLetter u.1 (ne_nil_of_mem_andreIIPermsN (by omega) u.2))) ∧
    (∑ u ∈ (andreIIPermsN n).attach,
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ des u.1 *
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ^
            (n + 1 - lastLetter u.1 (ne_nil_of_mem_andreIIPermsN (by omega) u.2)) =
      ∑ u ∈ (simsunPerms (n - 1)).attach,
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ des u.1 *
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ^
            (n - lastLetter u.1 (ne_nil_of_mem_simsunPerms (by omega) u.2))) :=
  thm_main2 (MvPolynomial.X 0) (MvPolynomial.X 1) hn

/-- Combined André–Entringer bivariate equidistribution for all `1 ≤ n` using the empty-word
convention `(last? u).getD 0 = 0` on `simsunPerms (n - 1)` (where all three sums equal `t` at
`n = 1` and agree identically with `thm_main2` for all `2 ≤ n`). -/
theorem thm_main2_all_pos {R : Type*} [CommSemiring R] (q t : R) {n : ℕ} (hn : 1 ≤ n) :
    (∑ w ∈ (andreIPermsN n).attach,
        q ^ des w.1 * t ^ firstLetter w.1 (ne_nil_of_mem_andreIPermsN hn w.2) =
      ∑ u ∈ (andreIIPermsN n).attach,
        q ^ des u.1 * t ^ (n + 1 - lastLetter u.1 (ne_nil_of_mem_andreIIPermsN hn u.2))) ∧
    (∑ u ∈ (andreIIPermsN n).attach,
        q ^ des u.1 * t ^ (n + 1 - lastLetter u.1 (ne_nil_of_mem_andreIIPermsN hn u.2)) =
      ∑ u ∈ simsunPerms (n - 1), q ^ des u * t ^ (n - (last? u).getD 0)) := by
  refine ⟨eq_equidistribution_first q t hn, ?_⟩
  by_cases hn2 : 2 ≤ n
  · rw [eq_equidistribution_second q t hn2, ← Finset.sum_attach (simsunPerms (n - 1))]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [last?_eq_some_lastLetter (ne_nil_of_mem_simsunPerms (by omega) u.2), Option.getD_some]
  · obtain rfl : n = 1 := by omega
    have hA2 : andreIIPermsN 1 = {[1]} := base_perms_eval.2.2.2.2.1
    rw [base_perms_eval.2.2.2.2.2, Finset.sum_singleton]
    have h1 : ∀ u ∈ (andreIIPermsN 1).attach,
        q ^ des u.1 * t ^ (1 + 1 - lastLetter u.1 (ne_nil_of_mem_andreIIPermsN hn u.2)) =
          q ^ des [1] * t ^ (1 + 1 - lastLetter [1] (List.cons_ne_nil 1 [])) := fun u _ ↦
      (by rintro _ _ rfl; rfl : ∀ (z : List ℕ) (hz : z ≠ []), z = [1] →
        q ^ des z * t ^ (1 + 1 - lastLetter z hz) =
          q ^ des [1] * t ^ (1 + 1 - lastLetter [1] (List.cons_ne_nil 1 [])))
        u.1 _ (Finset.mem_singleton.mp (hA2 ▸ u.2))
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_attach, hA2,
      Finset.card_singleton, one_nsmul]; simp

end GammaAndEquidistribution

/-! ### 3. Euler-Number Cardinalities and André–Entringer Counting Corollary -/

section EulerCardinalities

private lemma card_filter_attach_equiv {A B : Finset (List ℕ)}
    (e : { x : List ℕ // x ∈ A } ≃ { y : List ℕ // y ∈ B })
    (P : { x : List ℕ // x ∈ A } → Prop) [DecidablePred P]
    (Q : { y : List ℕ // y ∈ B } → Prop) [DecidablePred Q] (hPQ : ∀ x, P x ↔ Q (e x)) :
    (A.attach.filter P).card = (B.attach.filter Q).card :=
  Finset.card_bij (fun x _ ↦ e x)
    (fun _ hx ↦
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (hPQ _).mp (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun y hy ↦ ⟨e.symm y, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
      (hPQ _).mpr (by simpa using (Finset.mem_filter.mp hy).2)⟩, e.apply_symm_apply y⟩)

/-- For every `n : ℕ`, the number of André I permutations of `{1, ..., n}` equals the Euler zigzag
number `Nat.eulerZigzag n`. -/
theorem card_andreIPermsN_eq_eulerZigzag (n : ℕ) : (andreIPermsN n).card = Nat.eulerZigzag n := by
  rw [← card_jacobiPermsN_eq_eulerZigzag, andreIPermsN_def, jacobiPermsN_def,
    ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (omegaMainEquiv (posRange n)).symm

/-- For every `n : ℕ`, the number of André II permutations of `{1, ..., n}` equals the Euler zigzag
number `Nat.eulerZigzag n`. -/
theorem card_andreIIPermsN_eq_eulerZigzag (n : ℕ) : (andreIIPermsN n).card = Nat.eulerZigzag n := by
  rw [← card_andreIPermsN_eq_eulerZigzag, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (gammaBijectionEquiv n).symm

/-- For every `n : ℕ`, the number of Simsun permutations of `{1, ..., n}` equals the shifted Euler
zigzag number `Nat.eulerZigzag (n + 1)`. -/
theorem card_simsunPerms_eq_eulerZigzag_succ (n : ℕ) :
    (simsunPerms n).card = Nat.eulerZigzag (n + 1) := by
  have hcard := (card_andreIIPermsN_eq_card_simsunPerms (Nat.succ_pos n)).symm
  rw [Nat.succ_sub_one] at hcard; exact hcard.trans (card_andreIIPermsN_eq_eulerZigzag (n + 1))

/-- For `1 ≤ n`, `aDesFirst n i k` equals the number of André II permutations `u ∈ andreIIPermsN n`
with `des u = i` and `n + 1 - lastLetter u = k`. -/
theorem aDesFirst_eq_card_andreIIPermsN {n : ℕ} (hn : 1 ≤ n) (i k : ℕ) :
    aDesFirst n i k = ((andreIIPermsN n).attach.filter fun u ↦
      des u.1 = i ∧ n + 1 - lastLetter u.1 (ne_nil_of_mem_andreIIPermsN hn u.2) = k).card := by
  have hL : aDesFirst n i k = ((andreIPermsN n).attach.filter fun w ↦
      des w.1 = i ∧ firstLetter w.1 (ne_nil_of_mem_andreIPermsN hn w.2) = k).card := by
    rw [aDesFirst_def]
    refine Finset.card_bij (fun w hw ↦ ⟨w, (Finset.mem_filter.mp hw).1⟩)
      (fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
        (Finset.mem_filter.mp hw).2.1, Option.some.inj (by
          simpa [first?_eq_some_firstLetter
            (ne_nil_of_mem_andreIPermsN hn (Finset.mem_filter.mp hw).1)] using
            (Finset.mem_filter.mp hw).2.2)⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h) fun w hw ↦
        ⟨w.1, Finset.mem_filter.mpr ⟨w.2, (Finset.mem_filter.mp hw).2.1, by
          rw [first?_eq_some_firstLetter (ne_nil_of_mem_andreIPermsN hn w.2),
            (Finset.mem_filter.mp hw).2.2]⟩, subtype_val_eq rfl⟩
  rw [hL]; exact card_filter_attach_equiv (gammaBijectionEquiv n) _ _ fun w ↦ by
    simp only [(prop_Gamma hn w).2, sub_lastLetter_gammaBijectionEquiv hn w]

/-- Full André–Entringer counting corollary for `2 ≤ n`: `(asc, last)` on `jacobiPermsN n`,
`(des, first)` on `andreIPermsN n`, `(des, n + 1 - last)` on `andreIIPermsN n`, and
`(des, n - last)` on `simsunPerms (n - 1)` all share the same joint distribution. -/
theorem andre_entringer_equidistribution {n : ℕ} (hn : 2 ≤ n) (i k : ℕ) :
    jAscLast n i k = aDesFirst n i k ∧
      aDesFirst n i k = ((andreIIPermsN n).attach.filter fun u ↦
        des u.1 = i ∧
          n + 1 - lastLetter u.1 (ne_nil_of_mem_andreIIPermsN (by omega) u.2) = k).card ∧
      ((andreIIPermsN n).attach.filter fun u ↦
        des u.1 = i ∧
          n + 1 - lastLetter u.1 (ne_nil_of_mem_andreIIPermsN (by omega) u.2) = k).card =
        ((simsunPerms (n - 1)).attach.filter fun u ↦ des u.1 = i ∧
          n - lastLetter u.1 (ne_nil_of_mem_simsunPerms (by omega) u.2) = k).card :=
  ⟨conjecture_3 n i k, aDesFirst_eq_card_andreIIPermsN (by omega) i k,
    card_filter_attach_equiv (thetaSimsunEquiv (by omega)) _ _ fun u ↦ by
      obtain ⟨_, hsub, _, hdes_eq⟩ := thetaSimsun_stats hn u
      simp only [hdes_eq, hsub]⟩

end EulerCardinalities

end Papers.arxiv_2608_11771
