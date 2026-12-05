module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungkon Chang, "Generalized Zeckendorf
   expansions of the 2nd order", arXiv:2609.06795, https://arxiv.org/abs/2609.06795. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06795.Defs
public import Mathlib.Data.Nat.Digits.Defs

import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.WellFounded
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Lexicographic Order, Block Decomposition, Base-`B` Bijection, and Least Upper Bounds

Section 3 and structural expansion rules of Section 2 (`arXiv:2609.06795`) on `Colex (ℕ →₀ ℕ)`,
`Nat.digits`, and `Nat.ofDigits`: semi-proper block concatenation, disjointness of `Ep`/`Em`,
infinitude, base-`h`/Zeckendorf characterizations, `Colex` block comparison (`lem:block-decomp`),
base-`B` bijection `evalB` (`thm:well-ordered`, `thm:finiteness`, `cor:well-ordered`), and the
immediate successor `lub` (`def:imm-succ`, `lem:find-lub`, `exm:lub`, `lem:add-Gn`).
-/

public section

namespace Papers.arxiv_2609_06795

/-! ### Structural lemmas on `IsEpList`, `Ep`, `Em`, and `E` -/

theorem IsEpList.append_zero_iff {g h : ℕ} (hg : 0 < g) {l : List ℕ} :
    IsEpList g h (l ++ [0]) ↔ IsEpList g h l := by
  refine ⟨fun hEp ↦ ?_, fun hl ↦ .snoc_single hl hg⟩
  generalize hL : l ++ [0] = L at hEp; cases hEp with
  | nil => exact absurd hL (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil 0 []))
  | snoc_single hl' _ => rwa [← List.append_inj_left' hL (by simp)] at hl'
  | snoc_pair _ _ => have := congrArg List.getLast? hL; simp at this; omega

theorem ofList_append_zero (l : List ℕ) : ofList (l ++ [0]) = ofList l := by
  ext i; simp only [ofList_apply, List.getD_eq_getElem?_getD]
  rcases lt_trichotomy i l.length with hi | rfl | hi
  · simp [List.getElem?_append_left hi]
  · simp
  · simp [List.getElem?_append_right hi.le, List.getElem?_eq_none hi.le,
      List.getElem?_eq_none (by simp; omega : [0].length ≤ i - l.length)]

theorem ofList_append_replicate_zero (l : List ℕ) :
    ∀ k : ℕ, ofList (l ++ List.replicate k 0) = ofList l
  | 0 => by simp
  | k + 1 => by rw [List.replicate_succ', ← List.append_assoc, ofList_append_zero,
      ofList_append_replicate_zero l k]

theorem toList_ofList_of_getLast_ne_zero {l : List ℕ}
    (hne : ∀ h : l ≠ [], l.getLast h ≠ 0) : toList (ofList l) = l := by
  cases l using List.reverseRecOn with
  | nil => simp
  | append_singleton l' a =>
    have ha : a ≠ 0 := by simpa using hne (List.append_ne_nil_of_right_ne_nil _ (by simp))
    have hord : ord (ofList (l' ++ [a])) = l'.length + 1 := le_antisymm
      (by simpa using ord_ofList_le (l' ++ [a]))
      (Nat.succ_le_of_lt (lt_ord_of_ne_zero (by simp [ha])))
    refine List.ext_getElem (by rw [length_toList, hord]; simp) fun i _ hi2 ↦ ?_
    simp [toList_def, ofList_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]

theorem isEpList_toList_ofList_iff {g h : ℕ} (hg : 0 < g) (l : List ℕ) :
    IsEpList g h (toList (ofList l)) ↔ IsEpList g h l := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l' a ih =>
    by_cases ha : a = 0
    · subst ha; rwa [ofList_append_zero, IsEpList.append_zero_iff hg]
    · rw [toList_ofList_of_getLast_ne_zero fun _ ↦ by simpa using ha]

theorem ofList_mem_ep_iff {g h : ℕ} (hg : 0 < g) (hh : 0 < h) (l : List ℕ) :
    ofList l ∈ Ep g h ↔ IsEpList g h l := by
  rw [mem_ep_def, isEpList_toList_ofList_iff hg]
  exact ⟨fun ⟨_, _, hl⟩ ↦ hl, fun hl ↦ ⟨hg, hh, hl⟩⟩

theorem IsEpList.concat {g h : ℕ} {l₁ l₂ : List ℕ}
    (h1 : IsEpList g h l₁) (h2 : IsEpList g h l₂) : IsEpList g h (l₁ ++ l₂) := by
  induction h2 with
  | nil => simpa using h1
  | snoc_single _ hc ih => rw [← List.append_assoc]; exact .snoc_single ih hc
  | snoc_pair _ hc ih => rw [← List.append_assoc]; exact .snoc_pair ih hc

theorem toList_getD (ε : ℕ →₀ ℕ) (k : ℕ) : (toList ε).getD k 0 = ε k := by
  rw [← ofList_apply, ofList_toList]

private theorem ofList_append_eq_prependList (u v : List ℕ) :
    ofList (u ++ v) = prependList u (ofList v) := by
  ext i; rw [ofList_apply, prependList_apply]
  by_cases hi : i < u.length
  · simp [hi, List.getD_eq_getElem?_getD, List.getElem?_append_left]
  · simp [hi, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_not_lt hi)]

theorem ofList_append_toList (v : List ℕ) (w : ℕ →₀ ℕ) :
    ofList (v ++ toList w) = prependList v w := by
  rw [ofList_append_eq_prependList, ofList_toList]

theorem prependList_mem_ep {g h : ℕ} {v : List ℕ} {w : ℕ →₀ ℕ}
    (hv : IsEpList g h v) (hw : w ∈ Ep g h) : prependList v w ∈ Ep g h := by
  rcases mem_ep_def.mp hw with ⟨hg, hh, hwl⟩
  rw [← ofList_append_toList, ofList_mem_ep_iff hg hh]; exact hv.concat hwl

theorem prependList_mem_em {g h : ℕ} {w : ℕ →₀ ℕ} (hw : w ∈ Ep g h) :
    prependList [g] w ∈ Em g h := by
  rcases mem_ep_def.mp hw with ⟨hg, hh, _⟩; exact mem_em_def.mpr ⟨hg, hh, by simp, by simpa⟩

theorem prependList_mem_e_of_isEList {g h : ℕ} {v : List ℕ} {w : ℕ →₀ ℕ}
    (hv : IsEList g h v) (hw : w ∈ Ep g h) : prependList v w ∈ E g h := by
  rw [isEList_def] at hv; rw [mem_e_iff]
  rcases hv with hEp | ⟨v', rfl, hv'⟩
  · exact .inl (prependList_mem_ep hEp hw)
  · rw [show g :: v' = [g] ++ v' from rfl, prependList_append]
    exact .inr (prependList_mem_em (prependList_mem_ep hv' hw))

theorem isEpList_left_cases {g h : ℕ} {l : List ℕ} (hl : IsEpList g h l) :
    l = [] ∨ (∃ c < g, ∃ l', l = c :: l' ∧ IsEpList g h l') ∨
      (∃ c < h, ∃ l', l = c :: g :: l' ∧ IsEpList g h l') := by
  induction hl with
  | nil => exact .inl rfl
  | @snoc_single _ c _ hc ih =>
    rcases ih with rfl | ⟨c0, hc0, l', rfl, hl'⟩ | ⟨c0, hc0, l', rfl, hl'⟩ <;>
      [exact .inr (.inl ⟨c, hc, [], rfl, .nil⟩);
       exact .inr (.inl ⟨c0, hc0, l' ++ [c], rfl, .snoc_single hl' hc⟩);
       exact .inr (.inr ⟨c0, hc0, l' ++ [c], rfl, .snoc_single hl' hc⟩)]
  | @snoc_pair _ c _ hc ih =>
    rcases ih with rfl | ⟨c0, hc0, l', rfl, hl'⟩ | ⟨c0, hc0, l', rfl, hl'⟩ <;>
      [exact .inr (.inr ⟨c, hc, [], rfl, .nil⟩);
       exact .inr (.inl ⟨c0, hc0, l' ++ [c, g], rfl, .snoc_pair hl' hc⟩);
       exact .inr (.inr ⟨c0, hc0, l' ++ [c, g], rfl, .snoc_pair hl' hc⟩)]

theorem isEpList_cons_single {g h c : ℕ} {l : List ℕ}
    (hc : c < g) (hl : IsEpList g h l) : IsEpList g h (c :: l) := by
  simpa using IsEpList.concat (.snoc_single .nil hc) hl

theorem isEpList_cons_pair {g h c : ℕ} {l : List ℕ}
    (hc : c < h) (hl : IsEpList g h l) : IsEpList g h (c :: g :: l) := by
  simpa using IsEpList.concat (.snoc_pair .nil hc) hl

theorem isEpList_not_cons_g {g h : ℕ} {l : List ℕ} (hl : IsEpList g h l) :
    ¬ IsEpList g h (g :: l) := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | ind _ ih =>
    intro hgl; rcases isEpList_left_cases hgl with h0 | ⟨_, _, _, h1, _⟩ | ⟨_, _, l', h1, hl'⟩
    · simp at h0
    · simp only [List.cons.injEq] at h1; omega
    · simp only [List.cons.injEq] at h1
      exact ih l'.length (by rw [← hn, h1.2]; simp) hl' rfl (h1.2 ▸ hl)

theorem toList_prependList_cons {a : ℕ} {w : ℕ →₀ ℕ} (ha : a ≠ 0 ∨ w ≠ 0) :
    toList (prependList [a] w) = a :: toList w := by
  rw [← ofList_append_toList [a] w]
  refine toList_ofList_of_getLast_ne_zero fun _ ↦ ?_
  rcases eq_or_ne w 0 with rfl | hwne
  · simpa using ha.resolve_right (fun h0 ↦ h0 rfl)
  · have hnil : toList w ≠ [] := List.ne_nil_of_length_pos (by simp [ord_pos_iff.mpr hwne])
    rw [List.getLast_append_of_ne_nil _ hnil, List.getLast_eq_getElem]
    simp [toList_def, ne_zero_ord_sub_one hwne]

private theorem ord_prependList_cons {a : ℕ} {w : ℕ →₀ ℕ} (ha : a ≠ 0 ∨ w ≠ 0) :
    ord (prependList [a] w) = ord w + 1 := by
  rw [← length_toList, toList_prependList_cons ha, List.length_cons, length_toList]

theorem toList_cons_shiftLeft {ε : ℕ →₀ ℕ} (hε : ε ≠ 0) :
    toList ε = ε 0 :: toList (shiftLeft ε) := by
  have ha : ε 0 ≠ 0 ∨ shiftLeft ε ≠ 0 := by
    by_contra h; push Not at h; apply hε; ext k
    cases k with | zero => exact h.1 | succ k => simpa using DFunLike.congr_fun h.2 k
  conv_lhs => rw [← prependList_head_shiftLeft ε]
  exact toList_prependList_cons ha

theorem ep_disjoint_em (g h : ℕ) : Disjoint (Ep g h) (Em g h) := by
  rw [Set.disjoint_left]; intro ε hEp hEm
  rcases mem_ep_def.mp hEp with ⟨_, _, hEpl⟩
  rcases mem_em_def.mp hEm with ⟨_, _, h0, hsh⟩
  rw [toList_cons_shiftLeft (fun hz ↦ by rw [hz] at h0; simp at h0; omega), h0] at hEpl
  exact isEpList_not_cons_g (mem_ep_def.mp hsh).2.2 hEpl

theorem ep_cases_left {g h : ℕ} {ε : ℕ →₀ ℕ} (hε : ε ∈ Ep g h) :
    ε = 0 ∨ (∃ c < g, ∃ w ∈ Ep g h, ε = prependList [c] w) ∨
      (∃ c < h, ∃ w ∈ Ep g h, ε = prependList [c, g] w) := by
  rcases eq_or_ne ε 0 with rfl | hne
  · exact .inl rfl
  · rcases mem_ep_def.mp hε with ⟨hg, hh, hl⟩
    rcases isEpList_left_cases hl with h0 | ⟨c, hc, l', h1, hl'⟩ | ⟨c, hc, l', h1, hl'⟩
    · exact absurd (toList_injective (by simp [h0])) hne
    · exact .inr (.inl ⟨c, hc, ofList l', (ofList_mem_ep_iff hg hh l').mpr hl',
        by rw [← ofList_toList ε, h1]; exact ofList_append_eq_prependList [c] l'⟩)
    · exact .inr (.inr ⟨c, hc, ofList l', (ofList_mem_ep_iff hg hh l').mpr hl',
        by rw [← ofList_toList ε, h1]; exact ofList_append_eq_prependList [c, g] l'⟩)

theorem prependList_single_ne_prependList_pair_g {g h c₁ c₂ : ℕ} {w₁ w₂ : ℕ →₀ ℕ}
    (_hc₁ : c₁ < g) (hw₁ : w₁ ∈ Ep g h) (hw₂ : w₂ ∈ Ep g h) :
    prependList [c₁] w₁ ≠ prependList [c₂, g] w₂ := fun heq ↦ by
  have hsh := congrArg shiftLeft heq
  simp only [shiftLeft_prependList_cons, prependList_nil] at hsh
  exact Set.disjoint_left.mp (ep_disjoint_em g h) (hsh ▸ hw₁) (prependList_mem_em hw₂)

theorem e_cases_left {g h : ℕ} {ε : ℕ →₀ ℕ} (hε : ε ∈ E g h) :
    ε ∈ Ep g h ∨ (∃ w ∈ Ep g h, ε = prependList [g] w) := by
  rcases mem_e_iff.mp hε with hEp | hEm
  · exact .inl hEp
  · rcases mem_em_def.mp hEm with ⟨_, _, h0, hsh⟩
    exact .inr ⟨shiftLeft ε, hsh, by rw [← h0, prependList_head_shiftLeft]⟩

theorem shiftLeft_mem_e {g h : ℕ} {ε : ℕ →₀ ℕ} (hε : ε ∈ E g h) : shiftLeft ε ∈ E g h := by
  rw [mem_e_iff]
  rcases mem_e_iff.mp hε with hEp | hEm
  · rcases ep_cases_left hEp with rfl | ⟨_, _, w, hw, rfl⟩ | ⟨_, _, w, hw, rfl⟩
    · rw [shiftLeft_zero]; exact .inl hEp
    · simp only [shiftLeft_prependList_cons, prependList_nil]; exact .inl hw
    · rw [show [_, g] = [_] ++ [g] from rfl, prependList_append, shiftLeft_prependList_cons,
        prependList_nil]; exact .inr (prependList_mem_em hw)
  · exact .inl (mem_em_def.mp hEm).2.2.2

private theorem isEpList_replicate_zero (g h : ℕ) (hg : 0 < g) :
    ∀ k : ℕ, IsEpList g h (List.replicate k 0)
  | 0 => .nil
  | k + 1 => by
    rw [List.replicate_succ']; exact .snoc_single (isEpList_replicate_zero g h hg k) hg

private theorem single_eq_ofList_replicate (k c : ℕ) :
    Finsupp.single k c = ofList (List.replicate k 0 ++ [c]) := by
  ext i; rw [ofList_append_eq_prependList, prependList_apply, List.length_replicate,
    Finsupp.single_apply]
  rcases lt_trichotomy i k with hi | rfl | hi <;> [simp [hi, show k ≠ i by omega]; simp;
    simp [show ¬ i < k by omega, show k ≠ i by omega, ofList_apply, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simp; omega : [c].length ≤ i - k)]]

theorem mem_ep_single {g h k c : ℕ} (hg : 0 < g) (hh : 0 < h) (hc : c < g) :
    Finsupp.single k c ∈ Ep g h := by
  rw [single_eq_ofList_replicate, ofList_mem_ep_iff hg hh]
  exact .snoc_single (isEpList_replicate_zero g h hg k) hc

theorem mem_ep_single_succ_one {g h k : ℕ} (hg : 0 < g) (hh : 0 < h) :
    Finsupp.single (k + 1) 1 ∈ Ep g h := by
  by_cases hg1 : 1 < g
  · exact mem_ep_single hg hh hg1
  · obtain rfl : g = 1 := by omega
    rw [single_eq_ofList_replicate, List.replicate_succ', List.append_assoc,
      List.singleton_append, ofList_mem_ep_iff hg hh]
    exact .snoc_pair (isEpList_replicate_zero 1 h hg k) hh

theorem mem_e_single {g h k : ℕ} (hg : 0 < g) (hh : 0 < h) :
    Finsupp.single k 1 ∈ E g h := by
  rw [mem_e_iff]; rcases k with _ | k
  · by_cases hg1 : 1 < g
    · exact .inl (mem_ep_single hg hh hg1)
    · obtain rfl : g = 1 := by omega
      exact .inr (mem_em_def.mpr ⟨hg, hh, by simp, mem_ep_def.mpr ⟨hg, hh, by
        rw [show shiftLeft (Finsupp.single 0 1) = 0 by ext; simp, toList_zero]; exact .nil⟩⟩)
  · exact .inl (mem_ep_single_succ_one hg hh)

theorem eo_infinite {g h : ℕ} (hg : 0 < g) (hh : 0 < h) : (Eo g h).Infinite :=
  Set.infinite_of_injective_forall_mem
    (fun _ _ h12 ↦ Nat.succ.inj (Finsupp.single_left_injective (by norm_num : (1 : ℕ) ≠ 0) h12))
    fun _ ↦ by rw [mem_eo_iff, mem_e_iff]; exact ⟨.inl (mem_ep_single_succ_one hg hh), by simp⟩

theorem ep_infinite {g h : ℕ} (hg : 0 < g) (hh : 0 < h) : (Ep g h).Infinite :=
  (eo_infinite hg hh).mono fun _ hε ↦ (mem_e_iff.mp (mem_eo_iff.mp hε).1).resolve_right fun hEm ↦
    by have h0 := (mem_em_def.mp hEm).2.2.1; have h0' := (mem_eo_iff.mp hε).2; omega

theorem e_infinite {g h : ℕ} (hg : 0 < g) (hh : 0 < h) : (E g h).Infinite :=
  (ep_infinite hg hh).mono fun _ hε ↦ mem_e_iff.mpr (.inl hε)

/-! ### Base-`h` and Zeckendorf examples (`exm:cE-base-h` and `exm:cE-g-golden`) -/

private theorem isEList_of_le_base_h {g : ℕ} :
    ∀ l : List ℕ, (∀ x ∈ l, x ≤ g) →
      IsEpList g (g + 1) l ∨ ∃ l', l = g :: l' ∧ IsEpList g (g + 1) l'
  | [], _ => .inl .nil
  | a :: l, hl =>
    match isEList_of_le_base_h l fun x hx ↦ hl x (List.mem_cons_of_mem a hx) with
    | .inl hEp => (Nat.lt_or_eq_of_le (hl a List.mem_cons_self)).elim
        (fun h ↦ .inl (isEpList_cons_single h hEp)) fun h ↦ .inr ⟨l, h ▸ rfl, hEp⟩
    | .inr ⟨_, h', hEp'⟩ =>
      .inl (h' ▸ isEpList_cons_pair (Nat.lt_succ_of_le (hl a List.mem_cons_self)) hEp')

theorem mem_e_base_h_iff {h : ℕ} (hh : 2 ≤ h) {ε : ℕ →₀ ℕ} :
    ε ∈ E (h - 1) h ↔ ∀ k, ε k ≤ h - 1 := by
  refine ⟨fun hE k ↦ ?_, fun hle ↦ ?_⟩
  · have := mem_nnb_iff.mp (mem_e_mem_nnb hE) k; rw [baseBound_def] at this; omega
  · have hg : 0 < h - 1 := by omega
    have hlist : ∀ x ∈ toList ε, x ≤ h - 1 := fun x hx ↦ by
      rw [toList_def, List.mem_ofFn] at hx; rcases hx with ⟨i, rfl⟩; exact hle i.val
    rw [mem_e_iff, show h = (h - 1) + 1 by omega]
    rcases isEList_of_le_base_h (toList ε) hlist with hEp | ⟨l', hl', hEp'⟩
    · exact .inl (mem_ep_def.mpr ⟨hg, by omega, hEp⟩)
    · have hcons := toList_cons_shiftLeft (ε := ε) (fun h0 ↦ by simp [h0] at hl')
      rw [hl', List.cons.injEq] at hcons
      exact .inr (mem_em_def.mpr ⟨hg, by omega, hcons.1.symm,
        mem_ep_def.mpr ⟨hg, by omega, hcons.2 ▸ hEp'⟩⟩)

private theorem isEpList_golden_props {l : List ℕ} (hl : IsEpList 1 1 l) :
    l.getD 0 0 = 0 ∧ ∀ k, l.getD k 0 = 1 → l.getD (k + 1) 0 = 0 := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | ind _ ih =>
    rcases isEpList_left_cases hl with rfl | ⟨c, hc, l', rfl, hl'⟩ | ⟨c, hc, l', rfl, hl'⟩
    · simp
    · obtain rfl : c = 0 := by omega
      obtain ⟨_, h2⟩ := ih l'.length (by rw [← hn]; simp) hl' rfl
      exact ⟨by simp, fun k hk ↦ by cases k with | zero => simp_all | succ k => exact h2 k hk⟩
    · obtain rfl : c = 0 := by omega
      obtain ⟨h1, h2⟩ := ih l'.length (by rw [← hn]; simp) hl' rfl
      exact ⟨by simp, fun k hk ↦ by
        rcases k with _ | _ | k
        · simp at hk
        · simpa using h1
        · exact h2 k (by simpa using hk)⟩

private theorem isEpList_golden_of_head_zero {l : List ℕ} (h0 : l.getD 0 0 = 0)
    (hle : ∀ x ∈ l, x ≤ 1) (hadj : ∀ k, l.getD k 0 = 1 → l.getD (k + 1) 0 = 0) :
    IsEpList 1 1 l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | ind _ ih =>
    rcases l with _ | ⟨a, l'⟩; · exact .nil
    obtain rfl : a = 0 := by simpa using h0
    by_cases h1 : l'.getD 0 0 = 0
    · exact isEpList_cons_single Nat.zero_lt_one <| ih l'.length (by rw [← hn]; simp) h1
        (fun x hx ↦ hle x (by simp [hx])) (fun k hk ↦ hadj (k + 1) (by simpa using hk)) rfl
    · rcases l' with _ | ⟨b, l''⟩; · simp at h1
      obtain rfl : b = 1 := by have := hle b (by simp); simp at h1; omega
      exact isEpList_cons_pair Nat.zero_lt_one <| ih l''.length (by rw [← hn]; simp)
        (by simpa using hadj 1 (by simp)) (fun x hx ↦ hle x (by simp [hx]))
        (fun k hk ↦ hadj (k + 2) (by simpa using hk)) rfl

private theorem isEpList_golden_of_fun {f : ℕ →₀ ℕ} (h0 : f 0 = 0)
    (hle : ∀ k, f k ≤ 1) (hadj : ∀ k, f k = 1 → f (k + 1) = 0) : IsEpList 1 1 (toList f) :=
  isEpList_golden_of_head_zero (by rw [toList_getD]; exact h0)
    (fun _ hx ↦ by rw [toList_def, List.mem_ofFn] at hx; rcases hx with ⟨i, rfl⟩; exact hle i.val)
    (fun k hk ↦ by rw [toList_getD] at hk ⊢; exact hadj k hk)

theorem mem_e_golden_iff {ε : ℕ →₀ ℕ} :
    ε ∈ E 1 1 ↔ (∀ k, ε k ≤ 1) ∧ (∀ k, ε k = 1 → ε (k + 1) = 0) := by
  refine ⟨fun hE ↦ ⟨fun k ↦ ?_, fun k hk ↦ ?_⟩, fun ⟨hle, hadj⟩ ↦ ?_⟩
  · have := mem_nnb_iff.mp (mem_e_mem_nnb hE) k; rw [baseBound_def] at this; omega
  · rcases mem_e_iff.mp hE with hEp | hEm
    · have hp := (isEpList_golden_props (mem_ep_def.mp hEp).2.2).2 k
      rw [toList_getD, toList_getD] at hp; exact hp hk
    · have hp := isEpList_golden_props (mem_ep_def.mp (mem_em_def.mp hEm).2.2.2).2.2
      rcases k with _ | k
      · have h1 := hp.1; rwa [toList_getD, shiftLeft_apply] at h1
      · have h1 := hp.2 k; rw [toList_getD, toList_getD, shiftLeft_apply, shiftLeft_apply] at h1
        exact h1 hk
  · have h1 := Nat.zero_lt_one; rw [mem_e_iff]; by_cases h0 : ε 0 = 0
    · exact .inl (mem_ep_def.mpr ⟨h1, h1, isEpList_golden_of_fun h0 hle hadj⟩)
    · have hε0 : ε 0 = 1 := by have := hle 0; omega
      exact .inr (mem_em_def.mpr ⟨h1, h1, hε0, mem_ep_def.mpr ⟨h1, h1, isEpList_golden_of_fun
        (by rw [shiftLeft_apply]; exact hadj 0 hε0)
        (fun k ↦ by rw [shiftLeft_apply]; exact hle (k + 1))
        (fun k hk ↦ by rw [shiftLeft_apply] at hk ⊢; exact hadj (k + 1) hk)⟩⟩)

/-! ### Lexicographic (`Colex`) order and block decomposition (`sec:lex-order`) -/

theorem toColex_lt_iff {ε δ : ℕ →₀ ℕ} :
    toColex ε < toColex δ ↔ ∃ m, ε m < δ m ∧ ∀ k, m < k → ε k = δ k := by
  rw [Finsupp.Colex.lt_iff]
  exact ⟨fun ⟨m, hm1, hm2⟩ ↦ ⟨m, hm2, hm1⟩, fun ⟨m, hm1, hm2⟩ ↦ ⟨m, hm2, hm1⟩⟩

theorem toColex_lt_of_ord_lt {ε δ : ℕ →₀ ℕ} (h : ord ε < ord δ) : toColex ε < toColex δ := by
  have hne : δ ≠ 0 := ord_pos_iff.mp (by omega)
  refine toColex_lt_iff.mpr ⟨ord δ - 1, ?_, fun k hk ↦ ?_⟩
  · rw [eq_zero_of_ord_le (by omega : ord ε ≤ ord δ - 1)]
    exact Nat.pos_of_ne_zero (ne_zero_ord_sub_one hne)
  · rw [eq_zero_of_ord_le (by omega : ord ε ≤ k), eq_zero_of_ord_le (by omega : ord δ ≤ k)]

theorem ord_le_of_toColex_le {ε δ : ℕ →₀ ℕ} (h : toColex ε ≤ toColex δ) : ord ε ≤ ord δ := by
  by_contra hlt; exact absurd (toColex_lt_of_ord_lt (Nat.lt_of_not_le hlt)) (not_lt_of_ge h)

private theorem toColex_prependList_lt_of_length_eq {v₁ v₂ : List ℕ} {w₁ w₂ : ℕ →₀ ℕ}
    (hv : v₁.length = v₂.length) (h : toColex w₁ < toColex w₂) :
    toColex (prependList v₁ w₁) < toColex (prependList v₂ w₂) := by
  rcases toColex_lt_iff.mp h with ⟨m, hm, hgt⟩
  refine toColex_lt_iff.mpr ⟨m + v₁.length, ?_, fun k hk ↦ ?_⟩
  · simpa [prependList_apply, hv, show ¬ m + v₂.length < v₂.length by omega] using hm
  · rw [prependList_apply, prependList_apply, hv, ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega)]
    exact hgt (k - v₂.length) (by omega)

theorem toColex_prependList_lt_right {v : List ℕ} {w₁ w₂ : ℕ →₀ ℕ} (h : toColex w₁ < toColex w₂) :
    toColex (prependList v w₁) < toColex (prependList v w₂) :=
  toColex_prependList_lt_of_length_eq rfl h

private theorem toColex_prependList_le_right {v : List ℕ} {w₁ w₂ : ℕ →₀ ℕ}
    (h : toColex w₁ ≤ toColex w₂) : toColex (prependList v w₁) ≤ toColex (prependList v w₂) :=
  (eq_or_lt_of_le h).elim (fun e ↦ by rw [toColex.injective e])
    fun lt ↦ le_of_lt (toColex_prependList_lt_right lt)

/-- Right-to-left semi-proper block decomposition on reversed lists. -/
def blockDecompRev (g : ℕ) : List ℕ → List (List ℕ)
  | [] => []
  | c :: r => if c < g then [c] :: blockDecompRev g r else match r with
    | b :: r' => [b, c] :: blockDecompRev g r'
    | [] => [[c]]

/-- Canonical semi-proper block decomposition of a finite tuple `l : List ℕ`
(allowing a leading `[g]` block when `l` represents a tuple in `Em`). -/
def blockDecompList (g _h : ℕ) (l : List ℕ) : List (List ℕ) :=
  (blockDecompRev g l.reverse).reverse

/-- Unfolding equation for `blockDecompList`. -/
theorem blockDecompList_def (g h : ℕ) (l : List ℕ) :
    blockDecompList g h l = (blockDecompRev g l.reverse).reverse := by rfl

private theorem blockDecompRev_flatten_reverse (g : ℕ) (r : List ℕ) :
    (blockDecompRev g r).reverse.flatten = r.reverse := by
  induction hn : r.length using Nat.strong_induction_on generalizing r with
  | ind _ ih =>
    rcases r with _ | ⟨c, r'⟩; · rfl
    rw [blockDecompRev.eq_def]
    by_cases hc : c < g
    · simp [hc, ih r'.length (by rw [← hn]; simp) r' rfl]
    · rcases r' with _ | ⟨b, r''⟩
      · simp [hc]
      · simp [hc, ih r''.length (by rw [← hn]; simp) r'' rfl]

theorem blockDecompList_flatten (g h : ℕ) (l : List ℕ) : (blockDecompList g h l).flatten = l := by
  rw [blockDecompList_def, blockDecompRev_flatten_reverse, List.reverse_reverse]

theorem blockDecompList_append_single {g h c : ℕ} (hc : c < g) (l : List ℕ) :
    blockDecompList g h (l ++ [c]) = blockDecompList g h l ++ [[c]] := by
  rw [blockDecompList_def, List.reverse_append, List.reverse_singleton, List.singleton_append,
    blockDecompRev.eq_def]; simp [hc, blockDecompList_def]

theorem blockDecompList_append_pair {g h b c : ℕ} (hc : ¬ c < g) (l : List ℕ) :
    blockDecompList g h (l ++ [b, c]) = blockDecompList g h l ++ [[b, c]] := by
  simp only [blockDecompList_def, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append]
  rw [blockDecompRev.eq_def]; simp [hc]

theorem blockDecompList_of_isEpList {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {l : List ℕ}
    (hl : IsEpList g h l) : ∀ b ∈ blockDecompList g h l, IsSemiProperBlock g h b := by
  induction hl with
  | nil => simp [blockDecompList_def, blockDecompRev.eq_def]
  | @snoc_single _ c _ hc ih =>
    simp only [blockDecompList_append_single hc, List.mem_append, List.mem_singleton]
    rintro b (hb | rfl) <;>
      [exact ih b hb; exact (isSemiProperBlock_def g h [c]).mpr ⟨hg, hh, .inl ⟨c, hc, rfl⟩⟩]
  | @snoc_pair _ c _ hc ih =>
    simp only [blockDecompList_append_pair (lt_irrefl g), List.mem_append, List.mem_singleton]
    rintro b (hb | rfl) <;>
      [exact ih b hb; exact (isSemiProperBlock_def g h [c, g]).mpr ⟨hg, hh, .inr ⟨c, hc, rfl⟩⟩]

theorem blockDecompList_cons_g_of_isEpList {g h : ℕ} {l : List ℕ} (hl : IsEpList g h l) :
    blockDecompList g h (g :: l) = [g] :: blockDecompList g h l := by
  induction hl with
  | nil => simp [blockDecompList_def, blockDecompRev.eq_def]
  | @snoc_single l c _ hc ih =>
    rw [show g :: (l ++ [c]) = (g :: l) ++ [c] from rfl,
      blockDecompList_append_single hc, blockDecompList_append_single hc, ih, List.cons_append]
  | @snoc_pair l c _ _ ih =>
    rw [show g :: (l ++ [c, g]) = (g :: l) ++ [c, g] from rfl,
      blockDecompList_append_pair (lt_irrefl g), blockDecompList_append_pair (lt_irrefl g), ih,
      List.cons_append]

private def IsEBlocks (g h : ℕ) (bs : List (List ℕ)) : Prop :=
  0 < g ∧ 0 < h ∧
    ((∀ b ∈ bs, IsSemiProperBlock g h b) ∨
      ∃ bs', bs = [g] :: bs' ∧ ∀ b ∈ bs', IsSemiProperBlock g h b)

private theorem isEBlocks_of_blockDecompList_isEList {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {l : List ℕ} (hl : IsEList g h l) : IsEBlocks g h (blockDecompList g h l) := by
  rw [isEList_def] at hl
  rcases hl with hEp | ⟨l', rfl, hEp'⟩
  · exact ⟨hg, hh, .inl (blockDecompList_of_isEpList hg hh hEp)⟩
  · rw [blockDecompList_cons_g_of_isEpList hEp']
    exact ⟨hg, hh, .inr ⟨blockDecompList g h l', rfl, blockDecompList_of_isEpList hg hh hEp'⟩⟩

private theorem isSemiProperBlock_ne_nil {g h : ℕ} {b : List ℕ}
    (hb : IsSemiProperBlock g h b) : b ≠ [] := by
  rcases (isSemiProperBlock_def g h b).mp hb with ⟨_, _, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ <;> simp

private theorem flatten_ne_nil_of_isEBlocks_ne_nil {g h : ℕ} {bs : List (List ℕ)}
    (hbs : IsEBlocks g h bs) (hne : bs ≠ []) : bs.flatten ≠ [] := by
  rcases hbs with ⟨_, _, hsp | ⟨_, rfl, _⟩⟩
  · rcases bs with _ | ⟨b, _⟩; · exact absurd rfl hne
    have hb := isSemiProperBlock_ne_nil (hsp b List.mem_cons_self)
    intro hfl; simp only [List.flatten_cons, List.append_eq_nil_iff] at hfl; exact hb hfl.1
  · simp

private theorem isEBlocks_dropLast_cases {g h : ℕ} {bs : List (List ℕ)} {b : List ℕ}
    (hbs : IsEBlocks g h (bs ++ [b])) :
    IsEBlocks g h bs ∧
      ((∃ c < g, b = [c]) ∨ (∃ c < h, b = [c, g]) ∨ (bs = [] ∧ b = [g])) := by
  rcases hbs with ⟨hg, hh, hsp | ⟨bs', heq, hsp'⟩⟩
  · exact ⟨⟨hg, hh, .inl fun x hx ↦ hsp x (List.mem_append_left [b] hx)⟩,
      ((isSemiProperBlock_def g h b).mp (hsp b (by simp))).2.2.elim .inl (.inr ∘ .inl)⟩
  · rcases bs with _ | ⟨_, bs0⟩
    · simp only [List.nil_append, List.cons.injEq] at heq
      exact ⟨⟨hg, hh, .inl (by simp)⟩, .inr (.inr ⟨rfl, heq.1⟩)⟩
    · simp only [List.cons_append, List.cons.injEq] at heq; rcases heq with ⟨rfl, hbs'⟩
      exact ⟨⟨hg, hh, .inr ⟨bs0, rfl, fun x hx ↦ hsp' x (by rw [← hbs']; simp [hx])⟩⟩,
        ((isSemiProperBlock_def g h b).mp (hsp' b (by rw [← hbs']; simp))).2.2.elim
          .inl (.inr ∘ .inl)⟩

private theorem eBlocks_last_eq {g h : ℕ} {bs₁ bs₂ : List (List ℕ)} {b₁ b₂ : List ℕ}
    (h1 : IsEBlocks g h (bs₁ ++ [b₁])) (h2 : IsEBlocks g h (bs₂ ++ [b₂]))
    (hfl : (bs₁ ++ [b₁]).flatten = (bs₂ ++ [b₂]).flatten) :
    b₁ = b₂ ∧ bs₁.flatten = bs₂.flatten := by
  rcases isEBlocks_dropLast_cases h1 with ⟨_, hc1⟩
  rcases isEBlocks_dropLast_cases h2 with ⟨_, hc2⟩
  have hflat : bs₁.flatten ++ b₁ = bs₂.flatten ++ b₂ := by simpa [List.flatten_append] using hfl
  have hlast := congrArg List.getLast? hflat; have hlen := congrArg List.length hflat
  have hblk : b₁ = b₂ := by
    rcases hc1 with ⟨c₁, hc₁, rfl⟩ | ⟨c₁, _, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hc2 with ⟨c₂, hc₂, rfl⟩ | ⟨c₂, _, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton, List.getLast?_cons_cons, Option.some.injEq, List.flatten_nil,
        List.nil_append, List.length_append, List.length_cons, List.length_nil] at hlast hlen
    all_goals first | omega | rw [hlast] | exact (List.append_inj hflat (by omega)).2
  exact ⟨hblk, List.append_cancel_right (hblk ▸ hflat)⟩

private theorem eBlocks_flatten_unique_aux {g h : ℕ} (bs₁ bs₂ : List (List ℕ))
    (h1 : IsEBlocks g h bs₁) (h2 : IsEBlocks g h bs₂) (hfl : bs₁.flatten = bs₂.flatten) :
    bs₁ = bs₂ := by
  induction bs₁ using List.reverseRecOn generalizing bs₂ with
  | nil =>
    by_contra hne
    exact flatten_ne_nil_of_isEBlocks_ne_nil h2 (Ne.symm hne) (by simpa using hfl.symm)
  | append_singleton bs₁' b₁ ih =>
    cases bs₂ using List.reverseRecOn with
    | nil => exact absurd hfl (flatten_ne_nil_of_isEBlocks_ne_nil h1 (by simp))
    | append_singleton bs₂' b₂ =>
      rcases eBlocks_last_eq h1 h2 hfl with ⟨rfl, hflat'⟩
      rw [ih bs₂' (isEBlocks_dropLast_cases h1).1 (isEBlocks_dropLast_cases h2).1 hflat']

theorem blocks_flatten_unique {g h : ℕ} (bs₁ bs₂ : List (List ℕ))
    (h1 : ∀ b ∈ bs₁, IsSemiProperBlock g h b) (h2 : ∀ b ∈ bs₂, IsSemiProperBlock g h b)
    (hfl : bs₁.flatten = bs₂.flatten) : bs₁ = bs₂ := by
  rcases bs₁ with _ | ⟨b₁, bs₁'⟩
  · rcases bs₂ with _ | ⟨b₂, _⟩; · rfl
    have hb := isSemiProperBlock_ne_nil (h2 b₂ List.mem_cons_self)
    simp only [List.flatten_nil, List.flatten_cons, List.nil_eq, List.append_eq_nil_iff] at hfl
    exact absurd hfl.1 hb
  · rcases (isSemiProperBlock_def g h b₁).mp (h1 b₁ List.mem_cons_self) with ⟨hg, hh, _⟩
    exact eBlocks_flatten_unique_aux (b₁ :: bs₁') bs₂ ⟨hg, hh, .inl h1⟩ ⟨hg, hh, .inl h2⟩ hfl

theorem eBlocks_flatten_unique {g h : ℕ} (hg : 0 < g) (hh : 0 < h) (bs₁ bs₂ : List (List ℕ))
    (h1 : (∀ b ∈ bs₁, IsSemiProperBlock g h b) ∨
      ∃ bs', bs₁ = [g] :: bs' ∧ ∀ b ∈ bs', IsSemiProperBlock g h b)
    (h2 : (∀ b ∈ bs₂, IsSemiProperBlock g h b) ∨
      ∃ bs', bs₂ = [g] :: bs' ∧ ∀ b ∈ bs', IsSemiProperBlock g h b)
    (hfl : bs₁.flatten = bs₂.flatten) : bs₁ = bs₂ :=
  eBlocks_flatten_unique_aux bs₁ bs₂ ⟨hg, hh, h1⟩ ⟨hg, hh, h2⟩ hfl

private theorem toColex_ofList_append_eq_right {u₁ u₂ b : List ℕ} (hlen : u₁.length = u₂.length) :
    toColex (ofList (u₁ ++ b)) < toColex (ofList (u₂ ++ b)) ↔
      toColex (ofList u₁) < toColex (ofList u₂) := by
  rw [ofList_append_eq_prependList u₁ b, ofList_append_eq_prependList u₂ b]
  simp only [toColex_lt_iff, prependList_apply, ofList_apply]
  constructor <;> rintro ⟨m, hm, hgt⟩
  · have hm_lt : m < u₁.length := by
      by_contra hge; simp only [↓reduceIte, show ¬ m < u₂.length by omega, hlen] at hm
      exact lt_irrefl _ hm
    refine ⟨m, by simpa [hm_lt, show m < u₂.length by omega] using hm, fun k hk ↦ ?_⟩
    by_cases hk1 : k < u₁.length
    · simpa [hk1, show k < u₂.length by omega] using hgt k hk
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : u₁.length ≤ k),
        List.getElem?_eq_none (by omega : u₂.length ≤ k)]
  · have hm_lt : m < u₂.length := by
      by_contra hge
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hm
    refine ⟨m, by simpa [show m < u₁.length by omega, hm_lt] using hm, fun k hk ↦ ?_⟩
    by_cases hk1 : k < u₁.length
    · simpa [hk1, show k < u₂.length by omega] using hgt k hk
    · simp [show ¬ k < u₂.length by omega, hlen]

private theorem toColex_ofList_append_lt_of_len_eq {u₁ u₂ b₁ b₂ : List ℕ}
    (hu : u₁.length = u₂.length) (hb : b₁.length = b₂.length) (hne : b₁ ≠ b₂) :
    toColex (ofList (u₁ ++ b₁)) < toColex (ofList (u₂ ++ b₂)) ↔
      toColex (ofList b₁) < toColex (ofList b₂) := by
  have hof : ofList b₁ ≠ ofList b₂ := fun h ↦ hne (List.ext_getElem hb fun i h1 h2 ↦ by
    simpa [ofList_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2] using congrArg (fun f : ℕ →₀ ℕ ↦ f i) h)
  have hfwd : ∀ {x₁ x₂ y₁ y₂ : List ℕ}, x₁.length = x₂.length →
      toColex (ofList y₁) < toColex (ofList y₂) →
      toColex (ofList (x₁ ++ y₁)) < toColex (ofList (x₂ ++ y₂)) := fun hx hlt ↦ by
    rw [ofList_append_eq_prependList, ofList_append_eq_prependList]
    exact toColex_prependList_lt_of_length_eq hx hlt
  rcases lt_trichotomy (toColex (ofList b₁)) (toColex (ofList b₂)) with h | h | h
  · exact iff_of_true (hfwd hu h) h
  · exact absurd (toColex.injective h) hof
  · exact iff_of_false (asymm (hfwd hu.symm h)) (asymm h)

private theorem toColex_ofList_pair_lt {g : ℕ} {u₁ u₂ : List ℕ} {c₁ c₂ : ℕ}
    (hg : 0 < g) (hc₁ : c₁ < g) (hu : u₁.length + 1 = u₂.length + 2) :
    toColex (ofList (u₁ ++ [c₁])) < toColex (ofList (u₂ ++ [c₂, g])) ∧
      toColex (ofList [c₁]) < toColex (ofList [c₂, g]) := by
  have hz : ∀ l : List ℕ, ∀ k, l.length ≤ k → ofList l k = 0 :=
    fun l k hk ↦ eq_zero_of_ord_le ((ord_ofList_le l).trans hk)
  refine ⟨toColex_lt_iff.mpr ⟨u₁.length, ?_, fun k hk ↦ by
      rw [hz _ k (by simp; omega), hz _ k (by simp; omega)]⟩,
    toColex_lt_iff.mpr ⟨1, by simp [ofList_apply, hg], fun k hk ↦ by
      rw [hz _ k (by simp; omega), hz _ k (by simp; omega)]⟩⟩
  simp [ofList_apply, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega : u₂.length ≤ u₁.length),
    show u₁.length - u₂.length = 1 by omega, hc₁]

private theorem toColex_ofList_block_lt_aux {g h : ℕ} (r₁ r₂ : List (List ℕ))
    (h1 : IsEBlocks g h r₁.reverse) (h2 : IsEBlocks g h r₂.reverse)
    (hlen : r₁.reverse.flatten.length = r₂.reverse.flatten.length) :
    toColex (ofList r₁.reverse.flatten) < toColex (ofList r₂.reverse.flatten) ↔
      ∃ (p : ℕ) (hp₁ : p < r₁.length) (hp₂ : p < r₂.length),
        (∀ k < p, r₁[k]? = r₂[k]?) ∧ toColex (ofList r₁[p]) < toColex (ofList r₂[p]) := by
  induction r₁ generalizing r₂ with
  | nil =>
    rcases r₂ with _ | ⟨b₂, r₂'⟩; · simp
    exact absurd (List.eq_nil_of_length_eq_zero (by simpa using hlen.symm))
      (flatten_ne_nil_of_isEBlocks_ne_nil h2 (by simp))
  | cons b₁ r₁' ih =>
    rcases r₂ with _ | ⟨b₂, r₂'⟩
    · exact absurd (List.eq_nil_of_length_eq_zero (by simpa using hlen))
        (flatten_ne_nil_of_isEBlocks_ne_nil h1 (by simp))
    · simp only [List.reverse_cons] at h1 h2 hlen ⊢
      rcases isEBlocks_dropLast_cases h1 with ⟨hd1, hc1⟩
      rcases isEBlocks_dropLast_cases h2 with ⟨hd2, hc2⟩
      have hlen' : r₁'.reverse.flatten.length + b₁.length =
          r₂'.reverse.flatten.length + b₂.length := by
        simpa [List.flatten_append, List.flatten_singleton] using hlen
      by_cases hbeq : b₁ = b₂
      · subst hbeq; have hu : r₁'.reverse.flatten.length = r₂'.reverse.flatten.length := by omega
        simp only [List.flatten_append, List.flatten_singleton]
        rw [toColex_ofList_append_eq_right hu, ih r₂' hd1 hd2 hu]
        refine ⟨fun ⟨p, hp1, hp2, hp, hl⟩ ↦ ⟨p + 1, by simp [hp1], by simp [hp2],
            fun k hk ↦ by rcases k with _ | k <;> [simp; exact hp k (by omega)],
            by simpa using hl⟩, fun ⟨p, hp1, hp2, hp, hl⟩ ↦ by
          rcases p with _ | p; · exact absurd hl (lt_irrefl _)
          exact ⟨p, by simp at hp1; omega, by simp at hp2; omega,
            fun k hk ↦ hp (k + 1) (by omega), by simpa using hl⟩⟩
      · have hrhs : (∃ (p : ℕ) (hp₁ : p < (b₁ :: r₁').length) (hp₂ : p < (b₂ :: r₂').length),
            (∀ k < p, (b₁ :: r₁')[k]? = (b₂ :: r₂')[k]?) ∧
            toColex (ofList (b₁ :: r₁')[p]) < toColex (ofList (b₂ :: r₂')[p])) ↔
            toColex (ofList b₁) < toColex (ofList b₂) := ⟨fun ⟨p, _, _, hp, hl⟩ ↦ by
          rcases p with _ | p; · simpa using hl
          exact absurd (by simpa using hp 0 (Nat.succ_pos p)) hbeq,
          fun hl ↦ ⟨0, by simp, by simp, fun _ hk ↦ absurd hk (by omega), by simpa using hl⟩⟩
        rw [hrhs]; simp only [List.flatten_append, List.flatten_singleton]
        by_cases hbl : b₁.length = b₂.length
        · exact toColex_ofList_append_lt_of_len_eq (by omega) hbl hbeq
        · have hg := hd1.1
          rcases hc1 with ⟨c₁, hc₁, rfl⟩ | ⟨c₁, _, rfl⟩ | ⟨hr1, rfl⟩ <;>
            rcases hc2 with ⟨c₂, hc₂, rfl⟩ | ⟨c₂, _, rfl⟩ | ⟨hr2, rfl⟩ <;>
            simp only [List.length_cons, List.length_nil] at hbl hlen'
          all_goals try contradiction
          · have hp := toColex_ofList_pair_lt hg hc₁ hlen' (c₂ := c₂); exact iff_of_true hp.1 hp.2
          · have hp := toColex_ofList_pair_lt hg hc₂ hlen'.symm (c₂ := c₁)
            exact iff_of_false (asymm hp.1) (asymm hp.2)
          · simp [hr2] at hlen'
          · simp [hr1] at hlen'

private theorem isEList_append_replicate_zero {g h : ℕ} (hg : 0 < g) (k : ℕ)
    {l : List ℕ} (hl : IsEList g h l) : IsEList g h (l ++ List.replicate k 0) := by
  rw [isEList_def] at hl ⊢
  rcases hl with hEp | ⟨l', rfl, hEp'⟩
  · exact .inl (hEp.concat (isEpList_replicate_zero g h hg k))
  · exact .inr ⟨l' ++ List.replicate k 0, rfl, hEp'.concat (isEpList_replicate_zero g h hg k)⟩

private theorem isEList_toList_of_mem_e {g h : ℕ} {ε : ℕ →₀ ℕ} (hε : ε ∈ E g h) :
    0 < g ∧ 0 < h ∧ IsEList g h (toList ε) := by
  rcases mem_e_iff.mp hε with hEp | hEm
  · rcases mem_ep_def.mp hEp with ⟨hg, hh, hEpl⟩
    exact ⟨hg, hh, (isEList_def g h _).mpr (.inl hEpl)⟩
  · rcases mem_em_def.mp hEm with ⟨hg, hh, h0, hsh⟩
    have hcons := toList_cons_shiftLeft (ε := ε) (fun hz ↦ by rw [hz] at h0; simp at h0; omega)
    rw [h0] at hcons
    exact ⟨hg, hh, (isEList_def g h _).mpr (.inr ⟨_, hcons, (mem_ep_def.mp hsh).2.2⟩)⟩

theorem blockDecompList_lt_iff {g h : ℕ} {ε δ : ℕ →₀ ℕ} (hε : ε ∈ E g h) (hδ : δ ∈ E g h)
    (hord : ord ε ≤ ord δ) :
    let r₁ := (blockDecompList g h (toList ε ++ List.replicate (ord δ - ord ε) 0)).reverse
    let r₂ := (blockDecompList g h (toList δ)).reverse
    toColex ε < toColex δ ↔
      ∃ (p : ℕ) (hp₁ : p < r₁.length) (hp₂ : p < r₂.length),
        (∀ k < p, r₁[k]? = r₂[k]?) ∧ toColex (ofList r₁[p]) < toColex (ofList r₂[p]) := by
  intro r₁ r₂
  rcases isEList_toList_of_mem_e hε with ⟨hg, hh, hl1⟩
  have hfl1 : r₁.reverse.flatten = toList ε ++ List.replicate (ord δ - ord ε) 0 := by
    simp [r₁, blockDecompList_flatten]
  have hfl2 : r₂.reverse.flatten = toList δ := by simp [r₂, blockDecompList_flatten]
  rw [show ε = ofList r₁.reverse.flatten by
      rw [hfl1, ofList_append_replicate_zero, ofList_toList],
    show δ = ofList r₂.reverse.flatten by rw [hfl2, ofList_toList]]
  exact toColex_ofList_block_lt_aux r₁ r₂
    (by simpa [r₁] using isEBlocks_of_blockDecompList_isEList hg hh
          (isEList_append_replicate_zero hg (ord δ - ord ε) hl1))
    (by simpa [r₂] using isEBlocks_of_blockDecompList_isEList hg hh
          (isEList_toList_of_mem_e hδ).2.2)
    (by rw [hfl1, hfl2]; simp; omega)

/-! ### Base-`B` bijection, finiteness, and well-orderedness (`thm:well-ordered`,
`thm:finiteness`) -/

/-- Base-`B` evaluation `ε · Q = ∑ k, ε k * B ^ k`. -/
def evalB (B : ℕ) (ε : ℕ →₀ ℕ) : ℕ := evalSeq (fun k ↦ B ^ k) ε

/-- Unfolding equation for `evalB`. -/
theorem evalB_def (B : ℕ) (ε : ℕ →₀ ℕ) : evalB B ε = evalSeq (fun k ↦ B ^ k) ε := by rfl

theorem evalB_apply (B : ℕ) (ε : ℕ →₀ ℕ) : evalB B ε = ε.sum fun k c ↦ c * B ^ k := by
  rw [evalB_def, evalSeq_def]

@[simp]
theorem evalB_zero (B : ℕ) : evalB B 0 = 0 := by rw [evalB_def, evalSeq_zero]

private theorem list_sum_mapIdx_eq_range (B : ℕ) (l : List ℕ) :
    (l.mapIdx fun i a ↦ a * B ^ i).sum = ∑ i ∈ Finset.range l.length, l.getD i 0 * B ^ i := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.mapIdx_append, List.sum_append, ih, List.length_append, List.length_singleton,
      Finset.sum_range_succ]; simp only [List.mapIdx_cons, List.mapIdx_nil, Nat.zero_add,
      List.sum_cons, List.sum_nil, add_zero]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi ↦ by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (Finset.mem_range.mp hi)])
      (by simp [List.getD_eq_getElem?_getD])

theorem evalB_ofList (B : ℕ) (l : List ℕ) : evalB B (ofList l) = Nat.ofDigits B l := by
  rw [evalB_def, evalSeq_eq_sum_range (ord_ofList_le l), Nat.ofDigits_eq_sum_mapIdx,
    list_sum_mapIdx_eq_range]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [ofList_apply]

theorem evalB_eq_ofDigits (B : ℕ) (ε : ℕ →₀ ℕ) : evalB B ε = Nat.ofDigits B (toList ε) := by
  have h := evalB_ofList B (toList ε); rwa [ofList_toList] at h

theorem digits_evalB {B : ℕ} (hB : 1 < B) {ε : ℕ →₀ ℕ} (hε : ε ∈ NNB B) :
    Nat.digits B (evalB B ε) = toList ε := by
  rw [evalB_eq_ofDigits]; apply Nat.digits_ofDigits B hB
  · intro d hd; rw [toList_def, List.mem_ofFn] at hd; rcases hd with ⟨i, rfl⟩
    exact mem_nnb_iff.mp hε i.val
  · intro hne
    rw [List.getLast_eq_getElem]; simp [toList_def, ne_zero_ord_sub_one
      (ord_pos_iff.mp (by rw [← length_toList]; exact List.length_pos_of_ne_nil hne))]

theorem ofList_digits_mem_nnb {B : ℕ} (hB : 1 < B) (n : ℕ) :
    ofList (Nat.digits B n) ∈ NNB B := by
  rw [mem_nnb_iff]; intro k; rw [ofList_apply, List.getD_eq_getElem?_getD]
  cases h : (Nat.digits B n)[k]? with
  | none => simp only [Option.getD_none]; omega
  | some _ => exact Nat.digits_lt_base hB (List.mem_of_getElem? h)

theorem evalB_ofList_digits (B n : ℕ) : evalB B (ofList (Nat.digits B n)) = n := by
  rw [evalB_ofList, Nat.ofDigits_digits]

private theorem sum_range_lt_pow {B : ℕ} {ε : ℕ →₀ ℕ} (hε : ε ∈ NNB B) :
    ∀ m : ℕ, ∑ k ∈ Finset.range m, ε k * B ^ k < B ^ m
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, pow_succ']
    calc ∑ k ∈ Finset.range m, ε k * B ^ k + ε m * B ^ m
        < B ^ m + ε m * B ^ m := Nat.add_lt_add_right (sum_range_lt_pow hε m) _
      _ = (ε m + 1) * B ^ m := by ring
      _ ≤ B * B ^ m := Nat.mul_le_mul_right _ (mem_nnb_iff.mp hε m)

theorem evalB_lt_of_toColex_lt {B : ℕ} {ε δ : ℕ →₀ ℕ}
    (hε : ε ∈ NNB B) (h : toColex ε < toColex δ) : evalB B ε < evalB B δ := by
  rcases toColex_lt_iff.mp h with ⟨m, hm, hgt⟩
  let N := max (ord ε) (ord δ)
  have hm_lt : m < N := lt_of_lt_of_le (lt_ord_of_ne_zero (by omega)) (le_max_right _ _)
  rw [evalB_def, evalSeq_eq_sum_range (le_max_left (ord ε) (ord δ)),
    evalB_def, evalSeq_eq_sum_range (le_max_right (ord ε) (ord δ))]
  have hsplit : ∀ f : ℕ →₀ ℕ, ∑ k ∈ Finset.range N, f k * B ^ k =
      (∑ k ∈ Finset.range m, f k * B ^ k) + f m * B ^ m +
        ∑ k ∈ Finset.Ico (m + 1) N, f k * B ^ k := fun f ↦ by
    rw [← Finset.sum_range_add_sum_Ico _ hm_lt, Finset.sum_range_succ]
  rw [hsplit ε, hsplit δ, Finset.sum_congr (s₁ := Finset.Ico (m + 1) N) rfl
    fun k hk ↦ by rw [hgt k (Finset.mem_Ico.mp hk).1]]
  refine Nat.add_lt_add_right (lt_of_lt_of_le (Nat.add_lt_add_right (sum_range_lt_pow hε m) _)
    ((by rw [add_mul, one_mul, add_comm] : B ^ m + ε m * B ^ m = (ε m + 1) * B ^ m) ▸
      (Nat.mul_le_mul_right _ hm).trans (Nat.le_add_left _ _))) _

theorem toColex_lt_iff_evalB_lt {B : ℕ} {ε δ : ℕ →₀ ℕ} (hε : ε ∈ NNB B) (hδ : δ ∈ NNB B) :
    toColex ε < toColex δ ↔ evalB B ε < evalB B δ := by
  refine ⟨evalB_lt_of_toColex_lt hε, fun hlt ↦ ?_⟩
  rcases lt_trichotomy (toColex ε) (toColex δ) with h | h | h
  · exact h
  · exact absurd hlt (by rw [toColex.injective h]; exact lt_irrefl _)
  · exact absurd (evalB_lt_of_toColex_lt hδ h) (asymm hlt)

theorem toColex_le_iff_evalB_le {B : ℕ} {ε δ : ℕ →₀ ℕ} (hε : ε ∈ NNB B) (hδ : δ ∈ NNB B) :
    toColex ε ≤ toColex δ ↔ evalB B ε ≤ evalB B δ := by
  rw [← not_lt, toColex_lt_iff_evalB_lt hδ hε, not_lt]

theorem evalB_strictMonoOn_nnb (B : ℕ) :
    StrictMonoOn (fun x : Colex (ℕ →₀ ℕ) ↦ evalB B (ofColex x)) {x | ofColex x ∈ NNB B} :=
  fun _ hx _ _ hxy ↦ evalB_lt_of_toColex_lt hx (by simpa using hxy)

theorem evalB_injOn_nnb (B : ℕ) : Set.InjOn (evalB B) (NNB B) := fun _ hε _ hδ heq ↦
  toColex.injective (le_antisymm ((toColex_le_iff_evalB_le hε hδ).mpr heq.le)
    ((toColex_le_iff_evalB_le hδ hε).mpr heq.ge))

theorem evalB_bijOn_nnb {B : ℕ} (hB : 1 < B) : Set.BijOn (evalB B) (NNB B) Set.univ :=
  ⟨fun _ _ ↦ Set.mem_univ _, evalB_injOn_nnb B,
    fun n _ ↦ ⟨ofList (Nat.digits B n), ofList_digits_mem_nnb hB n, evalB_ofList_digits B n⟩⟩

theorem finite_nnb_le (B : ℕ) (ε : ℕ →₀ ℕ) : {τ ∈ NNB B | toColex τ ≤ toColex ε}.Finite :=
  ((Set.finite_Iio (B ^ ord ε)).subset fun _ h ↦ by
    rcases h with ⟨τ, ⟨hτ_nnb, hτ_le⟩, rfl⟩
    rw [Set.mem_Iio, evalB_def, evalSeq_eq_sum_range (ord_le_of_toColex_le hτ_le)]
    exact sum_range_lt_pow hτ_nnb (ord ε)).of_finite_image
    ((evalB_injOn_nnb B).mono fun _ hτ ↦ hτ.1)

theorem exists_least_colex {T : Set (ℕ →₀ ℕ)} (hT : T.Nonempty) :
    ∃ ε ∈ T, ∀ δ ∈ T, toColex ε ≤ toColex δ := by
  rcases WellFounded.min_mem wellFounded_lt (toColex '' T) (hT.image _) with ⟨ε, hεT, hεm⟩
  exact ⟨ε, hεT, fun δ hδT ↦ hεm ▸ le_of_not_gt
    (WellFounded.not_lt_min wellFounded_lt (toColex '' T) ⟨δ, hδT, rfl⟩)⟩

theorem exists_least_nnb {B : ℕ} {T : Set (ℕ →₀ ℕ)} (_hTB : T ⊆ NNB B) (hT : T.Nonempty) :
    ∃ ε ∈ T, ∀ δ ∈ T, toColex ε ≤ toColex δ := exists_least_colex hT

/-! ### Immediate successor `lub`, `lem:find-lub`, `lem:add-Gn`, and `exm:lub` -/

/-- Least upper bound `lub_T(ε)` of `ε` in `T`, i.e., the smallest element of `T` strictly
greater than `ε` in `Colex` order (defaulting to `ε` if the upper set is empty). -/
noncomputable def lub (T : Set (ℕ →₀ ℕ)) (ε : ℕ →₀ ℕ) : ℕ →₀ ℕ := by
  classical
  exact if h : (toColex '' {δ ∈ T | toColex ε < toColex δ}).Nonempty then
    ofColex (WellFounded.min wellFounded_lt _ h) else ε

private theorem lub_def (T : Set (ℕ →₀ ℕ)) (ε : ℕ →₀ ℕ) : lub T ε = by
    classical
    exact if h : (toColex '' {δ ∈ T | toColex ε < toColex δ}).Nonempty then
      ofColex (WellFounded.min wellFounded_lt _ h) else ε := by rfl

private theorem upperSet_nonempty_of_infinite {B : ℕ} {T : Set (ℕ →₀ ℕ)}
    (hTB : T ⊆ NNB B) (hT : T.Infinite) (ε : ℕ →₀ ℕ) :
    {δ ∈ T | toColex ε < toColex δ}.Nonempty := by
  rcases (hT.sdiff (finite_nnb_le B ε)).nonempty with ⟨δ, hδT, hδn⟩
  exact ⟨δ, hδT, not_le.mp fun hle ↦ hδn ⟨hTB hδT, hle⟩⟩

private theorem lub_spec_of_nonempty {T : Set (ℕ →₀ ℕ)} {ε : ℕ →₀ ℕ}
    (hU : {δ ∈ T | toColex ε < toColex δ}.Nonempty) :
    lub T ε ∈ T ∧ toColex ε < toColex (lub T ε) ∧
      ∀ δ ∈ T, toColex ε < toColex δ → toColex (lub T ε) ≤ toColex δ := by
  let U : Set (Colex (ℕ →₀ ℕ)) := toColex '' {δ ∈ T | toColex ε < toColex δ}
  rw [lub_def]; split_ifs with hU'
  · rcases WellFounded.min_mem wellFounded_lt U hU' with ⟨τ, ⟨hτT, hετ⟩, hτm⟩
    have hmin : ofColex (WellFounded.min wellFounded_lt U hU') = τ :=
      toColex.injective (by simpa using hτm.symm)
    exact ⟨hmin ▸ hτT, hmin ▸ hετ, fun δ hδT hεδ ↦ by
      simpa using le_of_not_gt (WellFounded.not_lt_min wellFounded_lt U ⟨δ, ⟨hδT, hεδ⟩, rfl⟩)⟩
  · exact absurd (hU.image _) hU'

theorem lub_eq_self {T : Set (ℕ →₀ ℕ)} {ε : ℕ →₀ ℕ}
    (h : ¬ ∃ δ ∈ T, toColex ε < toColex δ) : lub T ε = ε := by
  rw [lub_def]; split_ifs with hU
  · rcases hU with ⟨_, ⟨δ, ⟨hδT, hεδ⟩, _⟩⟩; exact absurd ⟨δ, hδT, hεδ⟩ h
  · rfl

theorem lub_mem {B : ℕ} {T : Set (ℕ →₀ ℕ)} (hTB : T ⊆ NNB B) (hT : T.Infinite)
    (ε : ℕ →₀ ℕ) : lub T ε ∈ T :=
  (lub_spec_of_nonempty (upperSet_nonempty_of_infinite hTB hT ε)).1

theorem lt_lub {B : ℕ} {T : Set (ℕ →₀ ℕ)} (hTB : T ⊆ NNB B) (hT : T.Infinite)
    (ε : ℕ →₀ ℕ) : toColex ε < toColex (lub T ε) :=
  (lub_spec_of_nonempty (upperSet_nonempty_of_infinite hTB hT ε)).2.1

theorem lub_le {T : Set (ℕ →₀ ℕ)} {ε δ : ℕ →₀ ℕ} (hδ : δ ∈ T)
    (hlt : toColex ε < toColex δ) : toColex (lub T ε) ≤ toColex δ :=
  (lub_spec_of_nonempty ⟨δ, hδ, hlt⟩).2.2 δ hδ hlt

theorem lub_lt_lub_of_lt {B : ℕ} {T : Set (ℕ →₀ ℕ)} (hTB : T ⊆ NNB B) (hT : T.Infinite)
    {ε₁ ε₂ : ℕ →₀ ℕ} (h₂ : ε₂ ∈ T) (h12 : toColex ε₁ < toColex ε₂) :
    toColex (lub T ε₁) < toColex (lub T ε₂) :=
  lt_of_le_of_lt (lub_le h₂ h12) (lt_lub hTB hT ε₂)

theorem lub_strictMonoOn {B : ℕ} {T : Set (ℕ →₀ ℕ)} (hTB : T ⊆ NNB B) (hT : T.Infinite) :
    StrictMonoOn (fun x : Colex (ℕ →₀ ℕ) ↦ toColex (lub T (ofColex x))) (toColex '' T) :=
  fun _ _ _ ⟨_, hε₂T, rfl⟩ hxy ↦ lub_lt_lub_of_lt hTB hT hε₂T (by simpa using hxy)

theorem nnb_infinite {B : ℕ} (hB : 1 < B) : (NNB B).Infinite :=
  Set.infinite_of_injective_forall_mem (fun _ _ hmn ↦ by
    have h := congrArg (evalB B) hmn; rwa [evalB_ofList_digits, evalB_ofList_digits] at h)
    (ofList_digits_mem_nnb hB)

theorem lub_nnb_mem {B : ℕ} (hB : 1 < B) (ε : ℕ →₀ ℕ) : lub (NNB B) ε ∈ NNB B :=
  lub_mem .rfl (nnb_infinite hB) ε

theorem evalB_lub_nnb {B : ℕ} (hB : 1 < B) {ε : ℕ →₀ ℕ} (hε : ε ∈ NNB B) :
    evalB B (lub (NNB B) ε) = evalB B ε + 1 := by
  let τ := ofList (Nat.digits B (evalB B ε + 1))
  have hτ : τ ∈ NNB B := ofList_digits_mem_nnb hB _
  have hlt := (toColex_lt_iff_evalB_lt hε (lub_nnb_mem hB ε)).mp (lt_lub .rfl (nnb_infinite hB) ε)
  have hle : evalB B (lub (NNB B) ε) ≤ evalB B ε + 1 := by
    rw [← evalB_ofList_digits B (evalB B ε + 1), ← toColex_le_iff_evalB_le (lub_nnb_mem hB ε) hτ]
    exact lub_le hτ ((toColex_lt_iff_evalB_lt hε hτ).mpr (by rw [evalB_ofList_digits]; omega))
  omega

theorem iterate_lub_nnb_mem {B : ℕ} (hB : 1 < B) {ε : ℕ →₀ ℕ} (hε : ε ∈ NNB B) :
    ∀ n : ℕ, (lub (NNB B))^[n] ε ∈ NNB B
  | 0 => hε
  | n + 1 => by rw [Function.iterate_succ_apply']; exact lub_nnb_mem hB _

theorem evalB_iterate_lub_nnb {B : ℕ} (hB : 1 < B) {ε : ℕ →₀ ℕ} (hε : ε ∈ NNB B) :
    ∀ n : ℕ, evalB B ((lub (NNB B))^[n] ε) = evalB B ε + n
  | 0 => by simp
  | n + 1 => by
    rw [Function.iterate_succ_apply', evalB_lub_nnb hB (iterate_lub_nnb_mem hB hε n),
      evalB_iterate_lub_nnb hB hε n]; omega

theorem exists_iterate_lub_nnb_eq_lub {B : ℕ} {T : Set (ℕ →₀ ℕ)} (hB : 1 < B)
    (hTB : T ⊆ NNB B) (hT : T.Infinite) {ε : ℕ →₀ ℕ} (hε : ε ∈ NNB B) :
    ∃ n : ℕ, 0 < n ∧ (lub (NNB B))^[n] ε ∈ T ∧
      (∀ k, 0 < k → k < n → (lub (NNB B))^[k] ε ∉ T) ∧ lub T ε = (lub (NNB B))^[n] ε := by
  classical
  have hlub : lub T ε ∈ NNB B := hTB (lub_mem hTB hT ε)
  have hev := (toColex_lt_iff_evalB_lt hε hlub).mp (lt_lub hTB hT ε)
  let m := evalB B (lub T ε) - evalB B ε
  have hm_eq : (lub (NNB B))^[m] ε = lub T ε := evalB_injOn_nnb B
    (iterate_lub_nnb_mem hB hε m) hlub (by rw [evalB_iterate_lub_nnb hB hε m]; omega)
  have hex : ∃ n, 0 < n ∧ (lub (NNB B))^[n] ε ∈ T := ⟨m, by omega, hm_eq ▸ lub_mem hTB hT ε⟩
  let n := Nat.find hex; have ⟨hn1, hn2⟩ := Nat.find_spec hex
  have hle : toColex ((lub (NNB B))^[n] ε) ≤ toColex (lub T ε) := by
    rw [toColex_le_iff_evalB_le (iterate_lub_nnb_mem hB hε n) hlub, evalB_iterate_lub_nnb hB hε n]
    have := Nat.find_min' hex ⟨by omega, hm_eq ▸ lub_mem hTB hT ε⟩; omega
  exact ⟨n, hn1, hn2, fun k hp hl hT ↦ Nat.find_min hex hl ⟨hp, hT⟩,
    toColex.injective (le_antisymm
      (lub_le hn2 ((toColex_lt_iff_evalB_lt hε (iterate_lub_nnb_mem hB hε n)).mpr
        (by rw [evalB_iterate_lub_nnb hB hε n]; omega))) hle)⟩

theorem e_subset_nnb (g h : ℕ) : E g h ⊆ NNB (baseBound g h) := fun _ hε ↦ mem_e_mem_nnb hε

theorem one_lt_baseBound {g : ℕ} (hg : 0 < g) (h : ℕ) : 1 < baseBound g h := by
  rw [baseBound_def]; omega

private theorem toColex_lub_eq_of_mem_le {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {ε τ : ℕ →₀ ℕ} (hτ : τ ∈ E g h) (hετ : toColex ε < toColex τ)
    (hmin : ∀ δ ∈ E g h, toColex ε < toColex δ → toColex τ ≤ toColex δ) :
    lub (E g h) ε = τ :=
  toColex.injective (le_antisymm (lub_le hτ hετ) (hmin _
    (lub_mem (e_subset_nnb g h) (e_infinite hg hh) ε)
    (lt_lub (e_subset_nnb g h) (e_infinite hg hh) ε)))

private theorem toColex_prependList_succ_head_le {a : ℕ} {u : List ℕ} {w δ : ℕ →₀ ℕ}
    (hlt : toColex (prependList (a :: u) w) < toColex δ) :
    toColex (prependList ((a + 1) :: u) w) ≤ toColex δ := by
  rcases toColex_lt_iff.mp hlt with ⟨_ | m, hm, hgt⟩
  · simp at hm
    by_cases hδ0 : a + 1 = δ 0
    · rw [show prependList ((a + 1) :: u) w = δ by
        ext k; cases k <;> [simpa using hδ0; simpa using hgt _ (Nat.succ_pos _)]]
    · exact le_of_lt (toColex_lt_iff.mpr ⟨0, by simp; omega,
        fun k hk ↦ by cases k <;> [omega; simpa using hgt _ hk]⟩)
  · exact le_of_lt (toColex_lt_iff.mpr ⟨m + 1, by simpa using hm,
      fun k hk ↦ by cases k <;> [omega; simpa using hgt _ hk]⟩)

private theorem toColex_prependList_zeros_shiftLeft_le_one (δ : ℕ →₀ ℕ) :
    toColex (prependList [0] (shiftLeft δ)) ≤ toColex δ := by
  by_cases h0 : δ 0 = 0
  · rw [show prependList [0] (shiftLeft δ) = δ by ext k; cases k <;> simp [h0, shiftLeft_apply]]
  · exact le_of_lt (toColex_lt_iff.mpr ⟨0, by simp [Nat.pos_of_ne_zero h0],
      fun k _ ↦ by cases k with | zero => omega | succ k => simp [shiftLeft_apply]⟩)

private theorem toColex_prependList_zeros_shiftLeft_le_two (δ : ℕ →₀ ℕ) :
    toColex (prependList [0, 0] (shiftLeft (shiftLeft δ))) ≤ toColex δ := by
  rw [show [0, 0] = [0] ++ [0] from rfl, prependList_append]
  exact le_trans (toColex_prependList_le_right (toColex_prependList_zeros_shiftLeft_le_one _))
    (toColex_prependList_zeros_shiftLeft_le_one δ)

theorem lub_e_prepend_single {g h c : ℕ} (hg : 0 < g) (hh : 0 < h)
    (hc : c < g) {w : ℕ →₀ ℕ} (hw : w ∈ Ep g h) :
    lub (E g h) (prependList [c] w) = prependList [c + 1] w := by
  have hmem : prependList [c + 1] w ∈ E g h := by
    rw [mem_e_iff]; rcases Nat.lt_or_eq_of_le hc with hlt | heq
    · exact .inl (prependList_mem_ep (isEpList_cons_single hlt .nil) hw)
    · rw [show [c + 1] = [g] from congrArg List.singleton heq]; exact .inr (prependList_mem_em hw)
  exact toColex_lub_eq_of_mem_le hg hh hmem
    (toColex_lt_iff.mpr ⟨0, by simp, fun k hk ↦ by cases k with | zero => omega | succ k => simp⟩)
    fun _ _ hlt ↦ toColex_prependList_succ_head_le hlt

theorem lub_e_zero {g h : ℕ} (hg : 0 < g) (hh : 0 < h) :
    lub (E g h) 0 = Finsupp.single 0 1 := by
  rw [show (0 : ℕ →₀ ℕ) = prependList [0] 0 by ext k; cases k <;> simp,
    show Finsupp.single 0 1 = prependList [1] 0 by ext k; cases k <;> simp,
    lub_e_prepend_single hg hh hg (mem_ep_def.mpr ⟨hg, hh, by rw [toList_zero]; exact .nil⟩)]

theorem lub_e_prepend_pair_lt {g h c : ℕ} (hg : 0 < g) (hh : 0 < h)
    (hc : c + 1 < h) {w : ℕ →₀ ℕ} (hw : w ∈ Ep g h) :
    lub (E g h) (prependList [c, g] w) = prependList [c + 1, g] w :=
  toColex_lub_eq_of_mem_le hg hh
    (mem_e_iff.mpr (.inl (prependList_mem_ep (isEpList_cons_pair hc .nil) hw)))
    (toColex_lt_iff.mpr ⟨0, by simp, fun k hk ↦ by rcases k with _ | _ | k <;> simp at hk ⊢⟩)
    fun _ _ hlt ↦ toColex_prependList_succ_head_le hlt

private theorem head_lt_of_shiftLeft_mem_ep {g h : ℕ} {u : ℕ →₀ ℕ}
    (hu : u ∈ Ep g h) (hsh : shiftLeft u ∈ Ep g h) : u 0 < g := by
  rcases ep_cases_left hu with rfl | ⟨_, hb, _, _, rfl⟩ | ⟨_, _, v, hv, rfl⟩
  · simp [(mem_ep_def.mp hu).1]
  · simpa using hb
  · rw [show [_, g] = [_] ++ [g] from rfl, prependList_append,
      shiftLeft_prependList_cons, prependList_nil] at hsh
    exact absurd (prependList_mem_em hv) (Set.disjoint_left.mp (ep_disjoint_em g h) hsh)

private theorem prependList_zeros_mem_ep {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {u : ℕ →₀ ℕ} (hu : u ∈ E g h) : prependList [0] u ∈ Ep g h := by
  rcases e_cases_left hu with hEp | ⟨v, hv, rfl⟩
  · exact prependList_mem_ep (isEpList_cons_single hg .nil) hEp
  · rw [← prependList_append]; exact prependList_mem_ep (isEpList_cons_pair hh .nil) hv

theorem lub_e_prepend_pair_max {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {w : ℕ →₀ ℕ} (hw : w ∈ Ep g h) :
    lub (E g h) (prependList [h - 1, g] w) = prependList [0, 0] (lub (E g h) w) := by
  have hlub_w := lub_mem (e_subset_nnb g h) (e_infinite hg hh) w
  refine toColex_lub_eq_of_mem_le hg hh (mem_e_iff.mpr (.inl (prependList_append [0] [0] _ ▸
      prependList_mem_ep (isEpList_cons_single hg .nil) (prependList_zeros_mem_ep hg hh hlub_w))))
    (toColex_prependList_lt_of_length_eq rfl (lt_lub (e_subset_nnb g h) (e_infinite hg hh) w))
    fun δ hδ hδlt ↦ ?_
  rcases toColex_lt_iff.mp hδlt with ⟨m, hm, hgt⟩
  have hm2 : 2 ≤ m := by
    by_contra hm_lt
    have hsh : shiftLeft (shiftLeft δ) = w := by
      ext k; simpa [shiftLeft_apply] using (hgt (k + 2) (by omega)).symm
    have hchk : δ 1 < g ∨ (δ 1 = g ∧ δ 0 < h) := by
      rcases e_cases_left hδ with hEp | ⟨u, hu, rfl⟩
      · rcases ep_cases_left hEp with rfl | ⟨_, _, u, hu, rfl⟩ | ⟨_, ha, _, _, rfl⟩
        · exact .inl (by simp [(mem_ep_def.mp hw).1])
        · exact .inl (by simpa using head_lt_of_shiftLeft_mem_ep hu (by simpa [← hsh] using hw))
        · exact .inr ⟨by simp, by simpa using ha⟩
      · exact .inl (by simpa using head_lt_of_shiftLeft_mem_ep hu (by simpa [← hsh] using hw))
    rcases hchk with _ | ⟨_, _⟩ <;> rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · have := hgt 1 (Nat.succ_pos 0); simp at this; omega
    all_goals simp at hm; omega
  have hsh_lt : toColex w < toColex (shiftLeft (shiftLeft δ)) := toColex_lt_iff.mpr
    ⟨m - 2, by simpa [show ¬ m < 2 by omega, show m - 2 + 2 = m by omega] using hm,
      fun k hk ↦ by simpa using hgt (k + 2) (by omega)⟩
  exact le_trans (toColex_prependList_le_right
      (lub_le (shiftLeft_mem_e (shiftLeft_mem_e hδ)) hsh_lt))
    (toColex_prependList_zeros_shiftLeft_le_two δ)

theorem lub_em_eq {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {w : ℕ →₀ ℕ} (hw : w ∈ Ep g h) :
    lub (E g h) (prependList [g] w) = prependList [0] (lub (E g h) w) := by
  have hlub_w := lub_mem (e_subset_nnb g h) (e_infinite hg hh) w
  refine toColex_lub_eq_of_mem_le hg hh
    (mem_e_iff.mpr (.inl (prependList_zeros_mem_ep hg hh hlub_w)))
    (toColex_prependList_lt_of_length_eq rfl (lt_lub (e_subset_nnb g h) (e_infinite hg hh) w))
    fun δ hδ hδlt ↦ ?_
  rcases toColex_lt_iff.mp hδlt with ⟨m, hm, hgt⟩
  have hm1 : 1 ≤ m := by
    by_contra hm0; obtain rfl : m = 0 := by omega
    simp at hm
    have hsh : shiftLeft δ = w := by
      ext k; simpa [shiftLeft_apply] using (hgt (k + 1) (Nat.succ_pos k)).symm
    rcases e_cases_left hδ with hEp | ⟨_, _, rfl⟩
    · rcases ep_cases_left hEp with rfl | ⟨_, _, _, _, rfl⟩ | ⟨_, _, v, hv, rfl⟩
      · simp at hm
      · simp at hm; omega
      · refine Set.disjoint_left.mp (ep_disjoint_em g h) hw ?_
        rw [show w = prependList [g] v by rw [← hsh]; ext k; simp]; exact prependList_mem_em hv
    · simp at hm
  have hsh_lt : toColex w < toColex (shiftLeft δ) := toColex_lt_iff.mpr
    ⟨m - 1, by simpa [show ¬ m < 1 by omega, show m - 1 + 1 = m by omega] using hm,
      fun k hk ↦ by simpa using hgt (k + 1) (by omega)⟩
  exact le_trans (toColex_prependList_le_right (lub_le (shiftLeft_mem_e hδ) hsh_lt))
    (toColex_prependList_zeros_shiftLeft_le_one δ)

theorem lub_ep_eq {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {w : ℕ →₀ ℕ} (hw : w ∈ Ep g h) :
    (w = 0 ∧ lub (E g h) w = Finsupp.single 0 1) ∨
      (∃ c < g, ∃ v ∈ Ep g h, w = prependList [c] v ∧
        lub (E g h) w = prependList [c + 1] v) ∨
      (∃ c, c + 1 < h ∧ ∃ v ∈ Ep g h, w = prependList [c, g] v ∧
        lub (E g h) w = prependList [c + 1, g] v) ∨
      (∃ v ∈ Ep g h, w = prependList [h - 1, g] v ∧
        lub (E g h) w = prependList [0, 0] (lub (E g h) v)) := by
  rcases ep_cases_left hw with rfl | ⟨c, hc, v, hv, rfl⟩ | ⟨c, hc, v, hv, rfl⟩
  · exact .inl ⟨rfl, lub_e_zero hg hh⟩
  · exact .inr (.inl ⟨c, hc, v, hv, rfl, lub_e_prepend_single hg hh hc hv⟩)
  · rcases Nat.lt_or_eq_of_le (by omega : c ≤ h - 1) with hlt | rfl
    · exact .inr (.inr (.inl ⟨c, by omega, v, hv, rfl,
        lub_e_prepend_pair_lt hg hh (by omega) hv⟩))
    · exact .inr (.inr (.inr ⟨v, hv, rfl, lub_e_prepend_pair_max hg hh hv⟩))

private theorem evalSeq_cons_pair (G : ℕ → ℕ) (a b : ℕ) (w : ℕ →₀ ℕ) :
    evalSeq G (prependList [a, b] w) = a * G 0 + b * G 1 + evalSeq (fun k ↦ G (k + 2)) w := by
  rw [show [a, b] = [a] ++ [b] from rfl, prependList_append, evalSeq_cons, evalSeq_cons,
    ← Nat.add_assoc]

theorem evalSeq_lub_ep {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {G : ℕ → ℕ}
    (hG : IsRecurrenceSeq g h G) {w : ℕ →₀ ℕ} (hw : w ∈ Ep g h) :
    evalSeq G (lub (E g h) w) = G 0 + evalSeq G w := by
  induction hn : ord w using Nat.strong_induction_on generalizing w G with
  | ind _ ih =>
    rcases ep_cases_left hw with rfl | ⟨c, hc, v, hv, rfl⟩ | ⟨c, hc, v, hv, rfl⟩
    · rw [lub_e_zero hg hh, evalSeq_single, evalSeq_zero]; ring
    · rw [lub_e_prepend_single hg hh hc hv, evalSeq_cons, evalSeq_cons]; ring
    · rcases Nat.lt_or_eq_of_le (by omega : c ≤ h - 1) with hlt | rfl
      · rw [lub_e_prepend_pair_lt hg hh (by omega) hv, evalSeq_cons_pair, evalSeq_cons_pair]; ring
      · rw [lub_e_prepend_pair_max hg hh hv]
        have hord_v : ord v < ord (prependList [h - 1, g] v) := by
          rw [show [h - 1, g] = [h - 1] ++ [g] from rfl, prependList_append,
            ord_prependList_cons (Or.inr fun h0 ↦ hg.ne' (by simpa using congrArg (· 0) h0)),
            ord_prependList_cons (Or.inl hg.ne')]; omega
        have ih_v := ih (ord v) (hn ▸ hord_v) (G := fun k ↦ G (k + 2))
          (isRecurrenceSeq_iff.mpr fun k ↦ isRecurrenceSeq_iff.mp hG (k + 2)) hv rfl
        have hh1 : h * G 0 = G 0 + (h - 1) * G 0 := by
          conv_lhs => rw [show h = 1 + (h - 1) by omega, add_mul, one_mul]
        rw [evalSeq_cons_pair, evalSeq_cons_pair, ih_v, show (0 : ℕ) + 2 = 2 from rfl,
          show G 2 = g * G 1 + h * G 0 by simpa using isRecurrenceSeq_iff.mp hG 0, hh1]; ring

theorem add_gn_prepend_zeros {g h n : ℕ} (hg : 0 < g) (hh : 0 < h) {G : ℕ → ℕ}
    (hG : IsRecurrenceSeq g h G) {w : ℕ →₀ ℕ} (hw : w ∈ Ep g h) :
    G n + evalSeq G (prependList (List.replicate n 0) w) =
      evalSeq G (prependList (List.replicate n 0) (lub (E g h) w)) := by
  have hGn : IsRecurrenceSeq g h (fun k ↦ G (k + n)) := isRecurrenceSeq_iff.mpr fun k ↦ by
    simpa [Nat.add_assoc, Nat.add_comm 2 n, Nat.add_comm 1 n]
      using isRecurrenceSeq_iff.mp hG (k + n)
  rw [evalSeq_prependList, evalSeq_prependList,
    show ofList (List.replicate n 0) = 0 by simpa using ofList_append_replicate_zero [] n,
    evalSeq_zero, zero_add, zero_add, List.length_replicate, evalSeq_lub_ep hg hh hGn hw]; simp

theorem add_gn_prepend_zeros_lt {g h n c : ℕ} (hg : 0 < g) (hh : 0 < h) {G : ℕ → ℕ}
    (hG : IsRecurrenceSeq g h G) (hc : c < g - 1) {v : ℕ →₀ ℕ} (hv : v ∈ Ep g h) :
    G n + evalSeq G (prependList (List.replicate n 0) (prependList [c] v)) =
        evalSeq G (prependList (List.replicate n 0) (lub (E g h) (prependList [c] v))) ∧
      lub (E g h) (prependList [c] v) ∈ Ep g h :=
  ⟨add_gn_prepend_zeros hg hh hG (prependList_mem_ep (isEpList_cons_single (by omega) .nil) hv),
    by rw [lub_e_prepend_single hg hh (by omega) hv]
       exact prependList_mem_ep (isEpList_cons_single (by omega) .nil) hv⟩

theorem add_gn_prepend_zeros_eq {g h m : ℕ} (hg : 0 < g) (hh : 0 < h) {G : ℕ → ℕ}
    (hG : IsRecurrenceSeq g h G) {v : ℕ →₀ ℕ} (hv : v ∈ Ep g h) :
    prependList (List.replicate (m + 1) 0) (lub (E g h) (prependList [g - 1] v)) =
        prependList (List.replicate m 0) (prependList [0, g] v) ∧
      prependList [0, g] v ∈ Ep g h ∧
      G (m + 1) + evalSeq G (prependList (List.replicate (m + 1) 0) (prependList [g - 1] v)) =
        evalSeq G (prependList (List.replicate m 0) (prependList [0, g] v)) := by
  have heq : prependList (List.replicate (m + 1) 0) (lub (E g h) (prependList [g - 1] v)) =
      prependList (List.replicate m 0) (prependList [0, g] v) := by
    rw [lub_e_prepend_single hg hh (by omega) hv, show g - 1 + 1 = g by omega,
      List.replicate_succ', prependList_append, ← prependList_append [0] [g] v,
      List.singleton_append]
  have hadd := add_gn_prepend_zeros (n := m + 1) hg hh hG
    (prependList_mem_ep (isEpList_cons_single (by omega : g - 1 < g) .nil) hv)
  exact ⟨heq, prependList_mem_ep (isEpList_cons_pair hh .nil) hv, heq ▸ hadd⟩

theorem example_lub_2_1 :
    let ε := ofList [2, 0, 2, 0, 2, 0, 1, 1]
    let δ := ofList [0, 0, 2, 0, 2, 0, 1, 1]
    let τ := ofList [0, 0, 0, 0, 0, 1, 1, 1]
    lub (NNB 3) ε = ofList [0, 1, 2, 0, 2, 0, 1, 1] ∧
      (lub (NNB 3))^[3] ε = ofList [2, 1, 2, 0, 2, 0, 1, 1] ∧
      (lub (NNB 3))^[4] ε = ofList [0, 2, 2, 0, 2, 0, 1, 1] ∧
      (lub (NNB 3))^[60] ε = ofList [2, 2, 2, 2, 2, 0, 1, 1] ∧
      (lub (NNB 3))^[61] ε = τ ∧ lub (E 2 1) ε = τ ∧
      (∀ k, 0 < k → k < 61 → (lub (NNB 3))^[k] ε ∉ E 2 1) ∧
      lub (E 2 1) δ = ofList [1, 0, 2, 0, 2, 0, 1, 1] ∧
      (lub (E 2 1))^[2] δ = ε ∧ (lub (E 2 1))^[3] δ = τ := by
  intro ε δ τ; have h2 := Nat.zero_lt_two; have h1 := Nat.zero_lt_one
  have hnnb (l : List ℕ) (hl : ∀ x ∈ l, x < 3) : ofList l ∈ NNB 3 := mem_nnb_iff.mpr fun k ↦ by
    rw [ofList_apply, List.getD_eq_getElem?_getD]
    cases h : l[k]? <;> [simp; exact hl _ (List.mem_of_getElem? h)]
  have hε : ε ∈ NNB 3 := hnnb _ (by decide)
  have hev (k l) (hl : ∀ x ∈ l, x < 3)
      (he : Nat.ofDigits 3 l = Nat.ofDigits 3 [2, 0, 2, 0, 2, 0, 1, 1] + k) :
      (lub (NNB 3))^[k] ε = ofList l := evalB_injOn_nnb 3
    (iterate_lub_nnb_mem (by omega) hε k) (hnnb l hl)
    (by rw [evalB_iterate_lub_nnb (by omega) hε k, evalB_ofList, evalB_ofList]; exact he.symm)
  have hprep (a l) : ofList (a :: l) = prependList [a] (ofList l) :=
    ofList_append_eq_prependList [a] l
  have h11 : ofList [1, 1] ∈ Ep 2 1 := (ofList_mem_ep_iff h2 h1 _).mpr
    (isEpList_cons_single Nat.one_lt_two (isEpList_cons_single Nat.one_lt_two .nil))
  have hw0 : ofList [0, 1, 1] ∈ Ep 2 1 :=
    hprep 0 [1, 1] ▸ prependList_mem_ep (isEpList_cons_single h2 .nil) h11
  have h02 {w} (hw : w ∈ Ep 2 1) := prependList_mem_ep (isEpList_cons_pair h1 .nil) hw
  have hsuf : ofList [0, 2, 0, 2, 0, 1, 1] ∈ Ep 2 1 := by
    simpa only [← ofList_append_eq_prependList, List.cons_append, List.nil_append]
      using h02 (h02 hw0)
  have hlub_ε : lub (E 2 1) ε = τ := by
    rw [show ε = prependList [2] (prependList [0, 2] (prependList [0, 2] (ofList [0, 1, 1]))) by
        simp only [ε, ← ofList_append_eq_prependList]; rfl,
      lub_em_eq h2 h1 (h02 (h02 hw0)), lub_e_prepend_pair_max h2 h1 (h02 hw0),
      lub_e_prepend_pair_max h2 h1 hw0, hprep 0 [1, 1], lub_e_prepend_single h2 h1 h2 h11,
      ← hprep 1 [1, 1]]; simp only [τ, ← ofList_append_eq_prependList]; rfl
  rcases exists_iterate_lub_nnb_eq_lub (by omega)
      ((by rw [baseBound_def]; simp : baseBound 2 1 = 3) ▸ e_subset_nnb 2 1)
      (e_infinite h2 h1) hε with ⟨n, _, _, hmin, hnlub⟩
  have hn_eq : n = 61 := by
    have he1 := congrArg (evalB 3) hnlub
    rw [hlub_ε, evalB_iterate_lub_nnb (by omega) hε n,
      (by simp only [ε, τ, evalB_ofList]; decide : evalB 3 τ = evalB 3 ε + 61)] at he1; omega
  have hδ1 : lub (E 2 1) δ = ofList [1, 0, 2, 0, 2, 0, 1, 1] := by
    rw [show δ = prependList [0] (ofList [0, 2, 0, 2, 0, 1, 1]) from hprep 0 _,
      lub_e_prepend_single h2 h1 h2 hsuf, ← hprep 1 _]
  have hδ2 : (lub (E 2 1))^[2] δ = ε := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hδ1, hprep 1 _,
      lub_e_prepend_single h2 h1 Nat.one_lt_two hsuf, ← hprep 2 _]
  refine ⟨by simpa using hev 1 [0, 1, 2, 0, 2, 0, 1, 1] (by decide) (by decide),
    hev 3 _ (by decide) (by decide), hev 4 _ (by decide) (by decide),
    hev 60 _ (by decide) (by decide), hev 61 _ (by decide) (by decide), hlub_ε,
    fun k hk1 hk2 ↦ hmin k hk1 (hn_eq ▸ hk2), hδ1, hδ2,
    by rw [Function.iterate_succ_apply', hδ2, hlub_ε]⟩

end Papers.arxiv_2609_06795
