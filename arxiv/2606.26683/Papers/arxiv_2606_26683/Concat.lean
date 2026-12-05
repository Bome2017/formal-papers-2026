module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Kutrib, Andreas Malcher, Matthias
   Wendlandt, "On some Open Problems for Finite Automata with Translucent Input Letters",
   arXiv:2606.26683, https://arxiv.org/abs/2606.26683, DOI: https://doi.org/10.4204/EPTCS.446.5.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26683.LangC

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Basic
import Mathlib.Tactic.Linarith

/-!
# Non-Closure under Concatenation (Section 3.1)

This module formalizes Lemma 2 (`lem:lc-not-nrnfawtl`) and Theorem 3
(`theo:nr-not-closed-concat`) of Kutrib, Malcher, and Wendlandt (`arXiv:2606.26683`),
together with the `LcSpec` verification for `(L'_c)*` used by Theorem 4.

## Main definitions

* `Papers.arxiv_2606_26683.langC1`: `L_{c,1} = { a^n #^n a^n | n ≥ 0 }`.
* `Papers.arxiv_2606_26683.langC2`: `L_{c,2} = { # v | v ∈ {a, b}^+, |v|_a = |v|_b }`.
* `Papers.arxiv_2606_26683.langC`: `L_c = L_{c,1} · L_{c,2}`.
* `Papers.arxiv_2606_26683.langCPrime`: `L'_c = L_{c,1} ∪ L_{c,2}`.

## Main results

* `langC_not_isNRNFAwtlLanguage`: **Lemma 2** (`lem:lc-not-nrnfawtl`), `L_c ∉ ℒ(nrNFAwtl)`.
* `nrdfawtl_not_closed_concat`, `nrnfawtl_not_closed_concat`:
  **Theorem 3** (`theo:nr-not-closed-concat`).
* `langCPrime_kstar_not_isNRNFAwtlLanguage`: `(L'_c)* ∉ ℒ(nrNFAwtl)`.
-/

namespace Papers.arxiv_2606_26683

public section

/-- Witness component `L_{c,1} = { a^n #^n a^n | n ≥ 0 }`. -/
def langC1 : Language ABHash :=
  { w | ∃ n : ℕ, w = List.replicate n .a ++ List.replicate n .hash ++ List.replicate n .a }

/-- Membership characterization of `langC1`. -/
theorem mem_langC1_iff {w : List ABHash} :
    w ∈ langC1 ↔
      ∃ n : ℕ, w = List.replicate n .a ++ List.replicate n .hash ++ List.replicate n .a :=
  Iff.rfl

/-- Witness component `L_{c,2} = { # v | v ∈ {a, b}^+, |v|_a = |v|_b }`. -/
def langC2 : Language ABHash :=
  { w | ∃ v : List ABHash,
      w = .hash :: v ∧ v ≠ [] ∧ (∀ c ∈ v, c ≠ .hash) ∧ v.count .a = v.count .b }

/-- Membership characterization of `langC2`. -/
theorem mem_langC2_iff {w : List ABHash} :
    w ∈ langC2 ↔
      ∃ v : List ABHash,
        w = .hash :: v ∧ v ≠ [] ∧ (∀ c ∈ v, c ≠ .hash) ∧ v.count .a = v.count .b :=
  Iff.rfl

/-- Concatenation witness language `L_c = L_{c,1} · L_{c,2}`. -/
def langC : Language ABHash := langC1 * langC2

/-- Union witness language `L'_c = L_{c,1} ∪ L_{c,2}`. -/
def langCPrime : Language ABHash := langC1 + langC2

/-- Membership characterization of `langC`. -/
theorem mem_langC_iff {w : List ABHash} :
    w ∈ langC ↔ ∃ u ∈ langC1, ∃ v ∈ langC2, u ++ v = w :=
  Language.mem_mul

/-- Membership characterization of `langCPrime`. -/
theorem mem_langCPrime_iff {w : List ABHash} :
    w ∈ langCPrime ↔ w ∈ langC1 ∨ w ∈ langC2 :=
  Iff.rfl

/-- `L_c ⊆ (L'_c)*`. -/
theorem langC_subset_kstar_langCPrime {w : List ABHash} (hw : w ∈ langC) :
    w ∈ KStar.kstar langCPrime := by
  rw [mem_langC_iff] at hw
  obtain ⟨u, hu, v, hv, rfl⟩ := hw
  rw [Language.mem_kstar]
  refine ⟨[u, v], by simp, ?_⟩
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact Or.inl hu
  · exact Or.inr hv

/-! ### `LcSpec` verification for `(L'_c)*` and `L_c` -/

private theorem replicate_eq_prefix_of_ne_head {α : Type} {a : α} {k m : ℕ} {s t : List α}
    (hs : ∀ x xs, s = x :: xs → x ≠ a) (ht : ∀ x xs, t = x :: xs → x ≠ a)
    (heq : List.replicate k a ++ s = List.replicate m a ++ t) : k = m ∧ s = t := by
  induction k generalizing m with
  | zero =>
    cases m with
    | zero => exact ⟨rfl, by simpa using heq⟩
    | succ m' =>
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ] at heq
      exact absurd rfl (hs a (List.replicate m' a ++ t) heq)
  | succ k' ih =>
    cases m with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ] at heq
      exact absurd rfl (ht a (List.replicate k' a ++ s) heq.symm)
    | succ m' =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at heq
      obtain ⟨hk, hst⟩ := ih heq.2
      exact ⟨congrArg Nat.succ hk, hst⟩

private theorem filter_nonempty_flatten {α : Type} (L : List (List α)) :
    (L.filter (fun u => !u.isEmpty)).flatten = L.flatten := by
  induction L with
  | nil => rfl
  | cons u us ih =>
    cases u with
    | nil => simpa using ih
    | cons a as => simpa using congrArg ((a :: as) ++ ·) ih

private theorem kstar_langCPrime_head_a {A H : ℕ} {tail : List ABHash}
    (hA : 1 ≤ A) (hH : 1 ≤ H)
    (htail : ∀ t, tail = .hash :: t → False)
    (hmem : List.replicate A .a ++ List.replicate H .hash ++ tail ∈ KStar.kstar langCPrime) :
    A = H ∧ ∃ rest, tail = List.replicate A .a ++ rest ∧ rest ∈ KStar.kstar langCPrime := by
  rw [Language.mem_kstar] at hmem
  obtain ⟨L, hflat, hL⟩ := hmem
  let L' := L.filter (fun u => !u.isEmpty)
  have hflat' : L'.flatten = List.replicate A .a ++ List.replicate H .hash ++ tail := by
    rw [filter_nonempty_flatten, ← hflat]
  have hL' : ∀ u ∈ L', u ≠ [] ∧ u ∈ langCPrime := by
    intro u hu
    simp only [L', List.mem_filter, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hu
    exact ⟨hu.2, hL u hu.1⟩
  cases hL'_eq : L' with
  | nil =>
    rw [hL'_eq, List.flatten_nil] at hflat'
    have hA' : A = (A - 1) + 1 := by omega
    rw [hA', List.replicate_succ] at hflat'
    simp at hflat'
  | cons u us =>
    have ⟨hu_ne, hu_mem⟩ := hL' u (by rw [hL'_eq]; simp)
    have hus_mem : us.flatten ∈ KStar.kstar langCPrime := by
      rw [Language.mem_kstar]
      exact ⟨us, rfl, fun x hx => (hL' x (by rw [hL'_eq]; exact List.mem_cons_of_mem _ hx)).2⟩
    rw [hL'_eq, List.flatten_cons] at hflat'
    rcases hu_mem with ⟨k, rfl⟩ | ⟨v, rfl, _, _, _⟩
    · have hk : 1 ≤ k := by
        cases k with
        | zero => exact absurd rfl hu_ne
        | succ _ => omega
      have h1 : List.replicate k ABHash.a ++
          (List.replicate k .hash ++ (List.replicate k .a ++ us.flatten)) =
          List.replicate A .a ++ (List.replicate H .hash ++ tail) := by
        simpa [List.append_assoc] using hflat'
      have hne_hash : ∀ (m : ℕ) (r : List ABHash), 1 ≤ m →
          ∀ x xs, List.replicate m ABHash.hash ++ r = x :: xs → x ≠ .a := by
        intro m r hm x xs heq
        have hm' : m = (m - 1) + 1 := by omega
        rw [hm', List.replicate_succ, List.cons_append, List.cons.injEq] at heq
        rw [← heq.1]; decide
      obtain ⟨hkA, h2⟩ := replicate_eq_prefix_of_ne_head (hne_hash k _ hk) (hne_hash H _ hH) h1
      subst hkA
      have hne_a : ∀ (r : List ABHash),
          ∀ x xs, List.replicate k ABHash.a ++ r = x :: xs → x ≠ .hash := by
        intro r x xs heq
        have hk' : k = (k - 1) + 1 := by omega
        rw [hk', List.replicate_succ, List.cons_append, List.cons.injEq] at heq
        rw [← heq.1]; decide
      obtain ⟨hkH, h3⟩ := replicate_eq_prefix_of_ne_head (hne_a us.flatten)
        (fun x xs heq hxh => htail xs (hxh ▸ heq)) h2
      exact ⟨hkH, us.flatten, h3.symm, hus_mem⟩
    · have hA' : A = (A - 1) + 1 := by omega
      rw [hA', List.replicate_succ] at hflat'
      simp at hflat'

private theorem kstar_langCPrime_single_hash {v : List ABHash}
    (hv : ∀ c ∈ v, c ≠ .hash) (hmem : .hash :: v ∈ KStar.kstar langCPrime) :
    .hash :: v ∈ langC2 := by
  rw [Language.mem_kstar] at hmem
  obtain ⟨L, hflat, hL⟩ := hmem
  let L' := L.filter (fun u => !u.isEmpty)
  have hflat' : L'.flatten = .hash :: v := by rw [filter_nonempty_flatten, ← hflat]
  have hL' : ∀ u ∈ L', u ≠ [] ∧ u ∈ langCPrime := by
    intro u hu
    simp only [L', List.mem_filter, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hu
    exact ⟨hu.2, hL u hu.1⟩
  cases hL'_eq : L' with
  | nil => rw [hL'_eq] at hflat'; simp at hflat'
  | cons u us =>
    have ⟨hu_ne, hu_mem⟩ := hL' u (by rw [hL'_eq]; simp)
    rw [hL'_eq, List.flatten_cons] at hflat'
    rcases hu_mem with ⟨k, rfl⟩ | ⟨v₁, rfl, hv₁_ne, hv₁_nh, hv₁_cnt⟩
    · cases k with
      | zero => exact absurd rfl hu_ne
      | succ k' => simp [List.replicate_succ] at hflat'
    · simp only [List.cons_append, List.cons.injEq, true_and] at hflat'
      cases us with
      | nil =>
        simp only [List.flatten_nil, List.append_nil] at hflat'
        subst hflat'
        exact ⟨v₁, rfl, hv₁_ne, hv₁_nh, hv₁_cnt⟩
      | cons u₂ us₂ =>
        have ⟨hu₂_ne, hu₂_mem⟩ := hL' u₂ (by rw [hL'_eq]; simp)
        have hhash_u₂ : ABHash.hash ∈ u₂ := by
          rcases hu₂_mem with ⟨k, rfl⟩ | ⟨v₂, rfl, _, _, _⟩
          · cases k with
            | zero => exact absurd rfl hu₂_ne
            | succ k' => simp [List.replicate_succ]
          · simp
        have hhash_v : ABHash.hash ∈ v := by
          rw [← hflat']; exact List.mem_append_right _ (by simp [hhash_u₂])
        exact absurd rfl (hv .hash hhash_v)

private theorem replicate_a_prefix_of_cons_hash {k z : ℕ} {suf rest : List ABHash}
    (heq : List.replicate z ABHash.a ++ .hash :: suf = List.replicate k .a ++ rest) :
    z ≤ k → z = k ∧ .hash :: suf = rest := by
  intro hle
  have h1 : k = z + (k - z) := by omega
  rw [h1, List.replicate_add, List.append_assoc] at heq
  have h2 := List.append_cancel_left heq
  cases hkz : k - z with
  | zero =>
    rw [hkz, List.replicate_zero, List.nil_append] at h2
    exact ⟨by omega, h2⟩
  | succ d =>
    rw [hkz, List.replicate_succ] at h2
    simp at h2

private theorem replicate_a_not_gt_prefix_hash {k z : ℕ} {suf rest : List ABHash}
    (heq : List.replicate z ABHash.a ++ .hash :: suf = List.replicate k .a ++ rest) :
    z < k → False := by
  intro hlt
  have h1 := replicate_a_prefix_of_cons_hash heq (Nat.le_of_lt hlt)
  omega

/-- The Kleene star `(L'_c)*` satisfies `LcSpec`. -/
theorem langCPrime_kstar_lcSpec : LcSpec (KStar.kstar langCPrime) where
  mem_base n m hn hm := by
    apply langC_subset_kstar_langCPrime
    rw [mem_langC_iff]
    refine ⟨List.replicate n .a ++ List.replicate n .hash ++ List.replicate n .a, ⟨n, rfl⟩,
      .hash :: (List.replicate m .a ++ List.replicate m .b),
      ⟨List.replicate m .a ++ List.replicate m .b, rfl, ?_, ?_, ?_⟩, ?_⟩
    · intro h
      have hlen := congrArg List.length h
      simp at hlen; omega
    · intro c hc
      simp only [List.mem_append, List.mem_replicate] at hc
      rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    · simp [List.count_append, List.count_replicate]
    · simp [List.append_assoc]
  not_mem_prefix_suffix n m d e hn hm hdn hem hde hmem := by
    have htail : ∀ t, List.replicate n ABHash.a ++
        .hash :: (List.replicate m .a ++ List.replicate (m - e) .b) = .hash :: t → False := by
      intro t heq
      have hn' : n = (n - 1) + 1 := by omega
      rw [hn', List.replicate_succ] at heq; simp at heq
    have hmem' : List.replicate (n - d) .a ++ List.replicate n .hash ++
        (List.replicate n .a ++ .hash :: (List.replicate m .a ++ List.replicate (m - e) .b)) ∈
        KStar.kstar langCPrime := by simpa [List.append_assoc] using hmem
    obtain ⟨heq_d, rest, hrest_eq, hrest_mem⟩ :=
      kstar_langCPrime_head_a (by omega) hn htail hmem'
    have hd0 : d = 0 := by omega
    subst hd0
    have hepos : 0 < e := by omega
    rw [Nat.sub_zero] at hrest_eq
    have hrest_val : .hash :: (List.replicate m .a ++ List.replicate (m - e) .b) = rest :=
      List.append_cancel_left hrest_eq
    rw [← hrest_val] at hrest_mem
    have hc2 := kstar_langCPrime_single_hash (fun c hc => by
      simp only [List.mem_append, List.mem_replicate] at hc
      rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide) hrest_mem
    obtain ⟨v, hv_eq, _, _, hcnt⟩ := hc2
    injection hv_eq with _ hv'
    rw [← hv'] at hcnt
    simp [List.count_append, List.count_replicate] at hcnt
    omega
  not_mem_prefix_succ n m hn hm hmem := by
    have htail : ∀ t, List.replicate n ABHash.a ++
        .hash :: (List.replicate m .a ++ List.replicate m .b) = .hash :: t → False := by
      intro t heq
      have hn' : n = (n - 1) + 1 := by omega
      rw [hn', List.replicate_succ] at heq; simp at heq
    have hmem' : List.replicate (n + 1) .a ++ List.replicate n .hash ++
        (List.replicate n .a ++ .hash :: (List.replicate m .a ++ List.replicate m .b)) ∈
        KStar.kstar langCPrime := by simpa [List.append_assoc] using hmem
    obtain ⟨heq, _⟩ := kstar_langCPrime_head_a (by omega) hn htail hmem'
    omega
  not_mem_hash_short n m d hn hm hd hdn hmem := by
    have htail : ∀ t, List.replicate n ABHash.a ++
        .hash :: (List.replicate m .a ++ List.replicate m .b) = .hash :: t → False := by
      intro t heq
      have hn' : n = (n - 1) + 1 := by omega
      rw [hn', List.replicate_succ] at heq; simp at heq
    have hmem' : List.replicate n .a ++ List.replicate (n - d) .hash ++
        (List.replicate n .a ++ .hash :: (List.replicate m .a ++ List.replicate m .b)) ∈
        KStar.kstar langCPrime := by simpa [List.append_assoc] using hmem
    obtain ⟨heq, _⟩ := kstar_langCPrime_head_a hn (by omega) htail hmem'
    omega
  not_mem_midA_short n m d hn hm hd hdn hmem := by
    have htail : ∀ t, List.replicate (n - d) ABHash.a ++
        .hash :: (List.replicate m .a ++ List.replicate m .b) = .hash :: t → False := by
      intro t heq
      have h1 : n - d = (n - d - 1) + 1 := by omega
      rw [h1, List.replicate_succ] at heq; simp at heq
    have hmem' : List.replicate n .a ++ List.replicate n .hash ++
        (List.replicate (n - d) .a ++ .hash :: (List.replicate m .a ++ List.replicate m .b)) ∈
        KStar.kstar langCPrime := by simpa [List.append_assoc] using hmem
    obtain ⟨_, rest, hrest_eq, _⟩ := kstar_langCPrime_head_a hn hn htail hmem'
    exact replicate_a_not_gt_prefix_hash hrest_eq (by omega)
  not_mem_am_short n m d hn hm hd hdm hmem := by
    have htail : ∀ t, List.replicate n ABHash.a ++
        .hash :: (List.replicate (m - d) .a ++ List.replicate m .b) = .hash :: t → False := by
      intro t heq
      have hn' : n = (n - 1) + 1 := by omega
      rw [hn', List.replicate_succ] at heq; simp at heq
    have hmem' : List.replicate n .a ++ List.replicate n .hash ++
        (List.replicate n .a ++ .hash :: (List.replicate (m - d) .a ++ List.replicate m .b)) ∈
        KStar.kstar langCPrime := by simpa [List.append_assoc] using hmem
    obtain ⟨_, rest, hrest_eq, hrest_mem⟩ := kstar_langCPrime_head_a hn hn htail hmem'
    have hrest_val : .hash :: (List.replicate (m - d) .a ++ List.replicate m .b) = rest :=
      List.append_cancel_left hrest_eq
    rw [← hrest_val] at hrest_mem
    have hc2 := kstar_langCPrime_single_hash (fun c hc => by
      simp only [List.mem_append, List.mem_replicate] at hc
      rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide) hrest_mem
    obtain ⟨v, hv_eq, _, _, hcnt⟩ := hc2
    injection hv_eq with _ hv'
    rw [← hv'] at hcnt
    simp [List.count_append, List.count_replicate] at hcnt
    omega
  not_mem_case111 n m z hn hm hz hzn hmem := by
    have htail : ∀ t, List.replicate z ABHash.a ++
        .hash :: (List.replicate (m + n - z) .a ++ List.replicate m .b) = .hash :: t → False := by
      intro t heq
      have hz' : z = (z - 1) + 1 := by omega
      rw [hz', List.replicate_succ] at heq; simp at heq
    have hmem' : List.replicate n .a ++ List.replicate n .hash ++
        (List.replicate z .a ++ .hash :: (List.replicate (m + n - z) .a ++ List.replicate m .b)) ∈
        KStar.kstar langCPrime := by simpa [List.append_assoc] using hmem
    obtain ⟨_, rest, hrest_eq, _⟩ := kstar_langCPrime_head_a hn hn htail hmem'
    exact replicate_a_not_gt_prefix_hash hrest_eq hzn
  not_mem_case112 n m z hn hm hz hzn hmem := by
    have htail : ∀ t, List.replicate z ABHash.a ++
        .hash :: (List.replicate (n - z) .a ++
          .hash :: (List.replicate m .a ++ List.replicate m .b)) = .hash :: t → False := by
      intro t heq
      have hz' : z = (z - 1) + 1 := by omega
      rw [hz', List.replicate_succ] at heq; simp at heq
    have hmem' : List.replicate n .a ++ List.replicate (n - 1) .hash ++
        (List.replicate z .a ++ .hash :: (List.replicate (n - z) .a ++
          .hash :: (List.replicate m .a ++ List.replicate m .b))) ∈
        KStar.kstar langCPrime := by simpa [List.append_assoc] using hmem
    obtain ⟨heq, _⟩ := kstar_langCPrime_head_a (by omega) (by omega) htail hmem'
    omega
  not_mem_case12 n m y hn hm hy hyn hmem := by
    have htail : ∀ t, ABHash.a :: (List.replicate (n - y) .hash ++ List.replicate n .a ++
        .hash :: (List.replicate m .a ++ List.replicate m .b)) = .hash :: t → False := by
      intro t heq; simp at heq
    have hmem' : List.replicate (n - 1) .a ++ List.replicate y .hash ++
        (.a :: (List.replicate (n - y) .hash ++ List.replicate n .a ++
          .hash :: (List.replicate m .a ++ List.replicate m .b))) ∈
        KStar.kstar langCPrime := by simpa [List.append_assoc] using hmem
    obtain ⟨heq, _⟩ := kstar_langCPrime_head_a (by omega) hy htail hmem'
    omega

/-- `L_c = L_{c,1} · L_{c,2}` satisfies `LcSpec`. -/
theorem langC_lcSpec : LcSpec langC where
  mem_base n m hn hm := by
    rw [mem_langC_iff]
    refine ⟨List.replicate n .a ++ List.replicate n .hash ++ List.replicate n .a, ⟨n, rfl⟩,
      .hash :: (List.replicate m .a ++ List.replicate m .b),
      ⟨List.replicate m .a ++ List.replicate m .b, rfl, ?_, ?_, ?_⟩, ?_⟩
    · intro h; have hlen := congrArg List.length h; simp at hlen; omega
    · intro c hc
      simp only [List.mem_append, List.mem_replicate] at hc
      rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    · simp [List.count_append, List.count_replicate]
    · simp [List.append_assoc]
  not_mem_prefix_suffix n m d e hn hm hdn hem hde hw :=
    langCPrime_kstar_lcSpec.not_mem_prefix_suffix n m d e hn hm hdn hem hde
      (langC_subset_kstar_langCPrime hw)
  not_mem_prefix_succ n m hn hm hw :=
    langCPrime_kstar_lcSpec.not_mem_prefix_succ n m hn hm (langC_subset_kstar_langCPrime hw)
  not_mem_hash_short n m d hn hm hd hdn hw :=
    langCPrime_kstar_lcSpec.not_mem_hash_short n m d hn hm hd hdn (langC_subset_kstar_langCPrime hw)
  not_mem_midA_short n m d hn hm hd hdn hw :=
    langCPrime_kstar_lcSpec.not_mem_midA_short n m d hn hm hd hdn (langC_subset_kstar_langCPrime hw)
  not_mem_am_short n m d hn hm hd hdm hw :=
    langCPrime_kstar_lcSpec.not_mem_am_short n m d hn hm hd hdm (langC_subset_kstar_langCPrime hw)
  not_mem_case111 n m z hn hm hz hzn hw :=
    langCPrime_kstar_lcSpec.not_mem_case111 n m z hn hm hz hzn (langC_subset_kstar_langCPrime hw)
  not_mem_case112 n m z hn hm hz hzn hw :=
    langCPrime_kstar_lcSpec.not_mem_case112 n m z hn hm hz hzn (langC_subset_kstar_langCPrime hw)
  not_mem_case12 n m y hn hm hy hyn hw :=
    langCPrime_kstar_lcSpec.not_mem_case12 n m y hn hm hy hyn (langC_subset_kstar_langCPrime hw)

/-- **Lemma 2** (`lem:lc-not-nrnfawtl`): `L_c` is not accepted by any `nrNFAwtl`. -/
theorem langC_not_isNRNFAwtlLanguage : ¬ IsNRNFAwtlLanguage langC :=
  not_isNRNFAwtlLanguage_of_lcSpec langC_lcSpec

/-- The Kleene star `(L'_c)*` is not accepted by any `nrNFAwtl`. -/
theorem langCPrime_kstar_not_isNRNFAwtlLanguage : ¬ IsNRNFAwtlLanguage (KStar.kstar langCPrime) :=
  not_isNRNFAwtlLanguage_of_lcSpec langCPrime_kstar_lcSpec

/-! ### Positive `nrDFAwtl` / `DFAwtl` constructions for `L_{c,1}` and `L_{c,2}` -/

/-- Four-state set for the `nrDFAwtl` accepting `L_{c,1} = { a^n #^n a^n | n ≥ 0 }`. -/
inductive C1State : Type where
  /-- Sweep-start / accepting state. -/
  | p0
  /-- After reading a leading `a`, scanning across `a`s for `#`. -/
  | pa
  /-- After reading `#`, scanning across `#`s for the second block's `a`. -/
  | ph
  /-- Returning state scanning across trailing `a`s to `◁`. -/
  | r2
  deriving DecidableEq

/-- `Fintype` instance for `C1State`. -/
instance instFintypeC1State : Fintype C1State :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun
        | ⟨0, _⟩ => .p0
        | ⟨1, _⟩ => .pa
        | ⟨2, _⟩ => .ph
        | ⟨3, _⟩ => .r2
      invFun := fun | .p0 => 0 | .pa => 1 | .ph => 2 | .r2 => 3
      left_inv := fun ⟨i, hi⟩ => by
        match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
      right_inv := fun s => by cases s <;> rfl }

/-- Explicit 4-state `nrDFAwtl` accepting `L_{c,1}`. -/
def autC1 : TranslucentNFA C1State ABHash where
  start := .p0
  translucent
    | .p0 => ∅
    | .pa => {.a}
    | .ph => {.hash}
    | .r2 => {.a}
  step s c :=
    match s, c with
    | .p0, .a => {.pa}
    | .pa, .hash => {.ph}
    | .ph, .a => {.r2}
    | _, _ => ∅
  endStep
    | .p0 => .accept
    | .r2 => .returnTo {.p0}
    | .pa => .returnTo ∅
    | .ph => .returnTo ∅

/-- Translucency relation of `autC1`. -/
theorem autC1_translucent (s : C1State) :
    autC1.translucent s = match s with
      | .p0 => ∅ | .pa => {.a} | .ph => {.hash} | .r2 => {.a} :=
  by cases s <;> rfl

/-- Letter transitions of `autC1`. -/
theorem autC1_step (s : C1State) (c : ABHash) :
    autC1.step s c = match s, c with
      | .p0, .a => {.pa} | .pa, .hash => {.ph} | .ph, .a => {.r2} | _, _ => ∅ :=
  by cases s <;> cases c <;> rfl

/-- Endmarker transitions of `autC1`. -/
theorem autC1_endStep (s : C1State) :
    autC1.endStep s = match s with
      | .p0 => .accept | .r2 => .returnTo {.p0} | .pa => .returnTo ∅ | .ph => .returnTo ∅ :=
  by cases s <;> rfl

private theorem autC1_det : autC1.IsDeterministic := by
  rw [TranslucentNFA.isDeterministic_iff]
  refine ⟨fun s c => ?_, fun s => ?_⟩
  · cases s <;> cases c <;> simp [autC1, Set.subsingleton_singleton, Set.subsingleton_empty]
  · cases s <;> simp [autC1, Set.subsingleton_singleton, Set.subsingleton_empty]

private theorem replicate_eq_all_eq {α : Type} {c : α} {l : List α} (h : ∀ z ∈ l, z = c) :
    l = List.replicate l.length c := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have ha : a = c := h a List.mem_cons_self
    subst ha
    rw [List.length_cons, List.replicate_succ]
    exact congrArg (a :: ·) (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)))

/-- Exact acceptance characterization of `autC1`. -/
theorem autC1_accept_iff (w : List ABHash) :
    NRStepsPlus autC1 (.running [] .p0 w) .accept ↔ w ∈ langC1 := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind len ih =>
    constructor
    · intro hacc
      rcases TranslucentNFA.nrStepsPlus_cases_head hacc with h1 | ⟨cfg₁, h1, hrest⟩
      · rcases TranslucentNFA.nrStep_running_cases h1 with
          ⟨_, _, _, _, _, hc_eq, _, _, _⟩ |
          ⟨_, _, hc_eq, _, _, _⟩ |
          ⟨_, hvt, _⟩
        · cases hc_eq
        · cases hc_eq
        · cases w with
          | nil => exact ⟨0, rfl⟩
          | cons d ds => exact absurd (hvt d List.mem_cons_self) (by simp [autC1])
      · rcases TranslucentNFA.nrStep_running_cases h1 with
          ⟨q₁, x₁, c₁, y₁, hv₁, hc1_eq, hx₁, _, hq₁⟩ |
          ⟨_, _, _, _, hend, _⟩ |
          ⟨hc1_eq, _, _⟩
        · have hx₁_nil : x₁ = [] := by
            cases x₁ with
            | nil => rfl
            | cons d ds => exact absurd (hx₁ d List.mem_cons_self) (by simp [autC1])
          subst hx₁_nil
          have hc₁_a : c₁ = .a ∧ q₁ = .pa := by
            cases c₁ with
            | a => exact ⟨rfl, hq₁⟩
            | _ => cases hq₁
          obtain ⟨rfl, rfl⟩ := hc₁_a
          rw [hc1_eq] at hrest
          rcases TranslucentNFA.nrStepsPlus_cases_head hrest with h2 | ⟨cfg₂, h2, hrest₂⟩
          · rcases TranslucentNFA.nrStep_running_cases h2 with
              ⟨_, _, _, _, _, hc_eq, _, _, _⟩ | ⟨_, _, hc_eq, _, _, _⟩ | ⟨_, _, hend⟩
            · cases hc_eq
            · cases hc_eq
            · simp [autC1] at hend
          · rcases TranslucentNFA.nrStep_running_cases h2 with
              ⟨q₂, x₂, c₂, y₂, hv₂, hc2_eq, hx₂, _, hq₂⟩ |
              ⟨_, _, _, _, hend, hr⟩ |
              ⟨_, _, hend⟩
            · have hx₂_a : x₂ = List.replicate x₂.length .a :=
                replicate_eq_all_eq (fun z hz => by simpa [autC1] using hx₂ z hz)
              have hc₂_h : c₂ = .hash ∧ q₂ = .ph := by
                cases c₂ with
                | hash => exact ⟨rfl, hq₂⟩
                | _ => cases hq₂
              obtain ⟨rfl, rfl⟩ := hc₂_h
              rw [hc2_eq] at hrest₂
              rcases TranslucentNFA.nrStepsPlus_cases_head hrest₂ with h3 | ⟨cfg₃, h3, hrest₃⟩
              · rcases TranslucentNFA.nrStep_running_cases h3 with
                  ⟨_, _, _, _, _, hc_eq, _, _, _⟩ | ⟨_, _, hc_eq, _, _, _⟩ | ⟨_, _, hend⟩
                · cases hc_eq
                · cases hc_eq
                · simp [autC1] at hend
              · rcases TranslucentNFA.nrStep_running_cases h3 with
                  ⟨q₃, x₃, c₃, y₃, hv₃, hc3_eq, hx₃, _, hq₃⟩ |
                  ⟨_, _, _, _, hend, hr⟩ |
                  ⟨_, _, hend⟩
                · have hx₃_h : x₃ = List.replicate x₃.length .hash :=
                    replicate_eq_all_eq (fun z hz => by simpa [autC1] using hx₃ z hz)
                  have hc₃_a : c₃ = .a ∧ q₃ = .r2 := by
                    cases c₃ with
                    | a => exact ⟨rfl, hq₃⟩
                    | _ => cases hq₃
                  obtain ⟨rfl, rfl⟩ := hc₃_a
                  rw [hc3_eq] at hrest₃
                  rcases TranslucentNFA.nrStepsPlus_cases_head hrest₃ with h4 | ⟨cfg₄, h4, hrest₄⟩
                  · rcases TranslucentNFA.nrStep_running_cases h4 with
                      ⟨_, _, _, _, _, hc_eq, _, _, _⟩ | ⟨_, _, hc_eq, _, _, _⟩ | ⟨_, _, hend⟩
                    · cases hc_eq
                    · cases hc_eq
                    · simp [autC1] at hend
                  · rcases TranslucentNFA.nrStep_running_cases h4 with
                      ⟨_, _, c₄, _, _, _, _, _, hq₄⟩ |
                      ⟨r, targets, hc4_eq, hvt₄, hend₄, hr₄⟩ |
                      ⟨_, _, hend₄⟩
                    · cases c₄ <;> simp [autC1] at hq₄
                    · simp only [autC1, EndTransition.returnTo.injEq] at hend₄
                      subst hend₄
                      simp only [Set.mem_singleton_iff] at hr₄
                      subst hr₄
                      have hy₃_a : y₃ = List.replicate y₃.length .a :=
                        replicate_eq_all_eq (fun z hz => by simpa [autC1] using hvt₄ z hz)
                      rw [hc4_eq, List.nil_append] at hrest₄
                      have hlen_lt : (x₂ ++ x₃ ++ y₃).length < len := by
                        rw [← hn, hv₁, List.nil_append, hv₂, hv₃]
                        simp; omega
                      have hsub : x₂ ++ x₃ ++ y₃ ∈ langC1 :=
                        (ih _ hlen_lt (x₂ ++ x₃ ++ y₃) rfl).1
                          (by simpa [List.append_assoc] using hrest₄)
                      obtain ⟨k, hk_eq⟩ := hsub
                      have hxyz : List.replicate x₂.length ABHash.a ++
                          List.replicate x₃.length .hash ++ List.replicate y₃.length .a =
                          List.replicate k .a ++ List.replicate k .hash ++ List.replicate k .a := by
                        rw [← hx₂_a, ← hx₃_h, ← hy₃_a]; exact hk_eq
                      have hx₂_k : x₂.length = k ∧ x₃.length = k ∧ y₃.length = k := by
                        cases k with
                        | zero =>
                          have hlen0 : x₂.length + x₃.length + y₃.length = 0 := by
                            have h := congrArg List.length hxyz
                            simp only [List.length_append, List.length_replicate,
                              Nat.add_zero] at h
                            exact h
                          exact ⟨by omega, by omega, by omega⟩
                        | succ k' =>
                          have hne_h : ∀ (m : ℕ) (r : List ABHash), 1 ≤ m →
                              ∀ z zs, List.replicate m ABHash.hash ++ r = z :: zs → z ≠ .a := by
                            intro m r hm z zs heq
                            have hm' : m = (m - 1) + 1 := by omega
                            rw [hm', List.replicate_succ, List.cons_append, List.cons.injEq] at heq
                            rw [← heq.1]; decide
                          have hx₃_pos : 1 ≤ x₃.length := by
                            by_contra h0
                            have h0' : x₃.length = 0 := by omega
                            have hmem_h : ABHash.hash ∈ List.replicate (k' + 1) .a ++
                                List.replicate (k' + 1) .hash ++ List.replicate (k' + 1) .a := by
                              simp [List.replicate_succ]
                            rw [← hxyz, h0', List.replicate_zero, List.append_nil] at hmem_h
                            simp [List.mem_replicate] at hmem_h
                          have hxyz' : List.replicate x₂.length ABHash.a ++
                              (List.replicate x₃.length .hash ++ List.replicate y₃.length .a) =
                              List.replicate (k' + 1) .a ++
                                (List.replicate (k' + 1) .hash ++ List.replicate (k' + 1) .a) := by
                            simpa [List.append_assoc] using hxyz
                          obtain ⟨h1, hrest_eq⟩ := replicate_eq_prefix_of_ne_head
                            (hne_h _ _ hx₃_pos) (hne_h _ _ (Nat.succ_pos _)) hxyz'
                          have hne_a : ∀ (m : ℕ),
                              ∀ z zs, List.replicate m ABHash.a = z :: zs → z ≠ .hash := by
                            intro m z zs heq
                            have hm : z ∈ List.replicate m ABHash.a := by rw [heq]; simp
                            rw [(List.mem_replicate.1 hm).2]; decide
                          obtain ⟨h2, h3⟩ := replicate_eq_prefix_of_ne_head
                            (hne_a y₃.length) (hne_a (k' + 1)) hrest_eq
                          have h3' : y₃.length = k' + 1 := by
                            simpa using congrArg List.length h3
                          exact ⟨h1, h2, h3'⟩
                      refine ⟨k + 1, ?_⟩
                      rw [hv₁, List.nil_append, hv₂, hv₃, hx₂_a, hx₃_h, hy₃_a,
                        hx₂_k.1, hx₂_k.2.1, hx₂_k.2.2]
                      simp [List.replicate_succ, List.append_assoc]
                    · simp [autC1] at hend₄
                · simp only [autC1, EndTransition.returnTo.injEq] at hend
                  subst hend; exact absurd hr (Set.notMem_empty _)
                · simp [autC1] at hend
            · simp only [autC1, EndTransition.returnTo.injEq] at hend
              subst hend; exact absurd hr (Set.notMem_empty _)
            · simp [autC1] at hend
        · simp [autC1] at hend
        · subst hc1_eq
          rcases TranslucentNFA.nrStepsPlus_cases_head hrest with hb | ⟨_, hb, _⟩ <;> cases hb
    · rintro ⟨k, rfl⟩
      cases k with
      | zero =>
        exact Relation.TransGen.single
          (NRStep.acceptEnd (M := autC1) [] .p0 [] (fun _ h => by cases h) rfl)
      | succ k' =>
        have hsub : NRStepsPlus autC1
            (.running [] .p0
              (List.replicate k' .a ++ List.replicate k' .hash ++ List.replicate k' .a)) .accept :=
          (ih (3 * k') (by rw [← hn]; simp; omega) _ (by simp; omega)).2 ⟨k', rfl⟩
        have s1 : NRStep autC1
            (.running [] .p0
              (List.replicate (k' + 1) .a ++ List.replicate (k' + 1) .hash ++
                List.replicate (k' + 1) .a))
            (.running [] .pa
              (List.replicate k' .a ++ List.replicate (k' + 1) .hash ++
                List.replicate (k' + 1) .a)) := by
          have h1 : List.replicate (k' + 1) ABHash.a ++ List.replicate (k' + 1) .hash ++
              List.replicate (k' + 1) .a =
              .a :: (List.replicate k' .a ++ List.replicate (k' + 1) .hash ++
                List.replicate (k' + 1) .a) := by
            conv_lhs => arg 1; arg 1; rw [List.replicate_succ]
            rfl
          rw [h1]
          exact NRStep.consume (M := autC1) [] .p0 .pa [] .a
            (List.replicate k' .a ++ List.replicate (k' + 1) .hash ++ List.replicate (k' + 1) .a)
            (fun _ h => by cases h) (by simp [autC1]) (by simp [autC1])
        have s2 : NRStep autC1
            (.running [] .pa
              (List.replicate k' .a ++ List.replicate (k' + 1) .hash ++
                List.replicate (k' + 1) .a))
            (.running (List.replicate k' .a) .ph
              (List.replicate k' .hash ++ List.replicate (k' + 1) .a)) := by
          simpa [List.replicate_succ, List.append_assoc] using
            NRStep.consume (M := autC1) [] .pa .ph (List.replicate k' .a) .hash
              (List.replicate k' .hash ++ List.replicate (k' + 1) .a)
              (fun z hz => by simp [autC1, (List.mem_replicate.1 hz).2])
              (by simp [autC1]) (by simp [autC1])
        have s3 : NRStep autC1
            (.running (List.replicate k' .a) .ph
              (List.replicate k' .hash ++ List.replicate (k' + 1) .a))
            (.running (List.replicate k' .a ++ List.replicate k' .hash) .r2
              (List.replicate k' .a)) := by
          simpa [List.replicate_succ, List.append_assoc] using
            NRStep.consume (M := autC1) (List.replicate k' .a) .ph .r2
              (List.replicate k' .hash) .a (List.replicate k' .a)
              (fun z hz => by simp [autC1, (List.mem_replicate.1 hz).2])
              (by simp [autC1]) (by simp [autC1])
        have s4 : NRStep autC1
            (.running (List.replicate k' .a ++ List.replicate k' .hash) .r2
              (List.replicate k' .a))
            (.running [] .p0
              (List.replicate k' .a ++ List.replicate k' .hash ++ List.replicate k' .a)) :=
          NRStep.returnEnd (M := autC1) _ .r2 .p0 _ {.p0}
            (fun z hz => by simp [autC1, (List.mem_replicate.1 hz).2]) rfl rfl
        exact Relation.TransGen.head s1
          (Relation.TransGen.head s2 (Relation.TransGen.head s3 (Relation.TransGen.head s4 hsub)))

/-- `L_{c,1}` is accepted by an `nrDFAwtl`. -/
theorem langC1_isNRDFAwtlLanguage : IsNRDFAwtlLanguage langC1 := by
  rw [isNRDFAwtlLanguage_iff]
  refine ⟨C1State, inferInstance, autC1, autC1_det, ?_⟩
  ext w
  rw [TranslucentNFA.mem_nrLanguage_iff]
  exact autC1_accept_iff w

private inductive C2State : Type where
  | s0 | sInit | sEq | sa | sb
  deriving DecidableEq

private instance : Fintype C2State :=
  Fintype.ofEquiv (Fin 5)
    { toFun := fun
        | ⟨0, _⟩ => .s0
        | ⟨1, _⟩ => .sInit
        | ⟨2, _⟩ => .sEq
        | ⟨3, _⟩ => .sa
        | ⟨4, _⟩ => .sb
      invFun := fun | .s0 => 0 | .sInit => 1 | .sEq => 2 | .sa => 3 | .sb => 4
      left_inv := fun ⟨i, hi⟩ => by
        match i, hi with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
      right_inv := fun s => by cases s <;> rfl }

private def autC2 : TranslucentNFA C2State ABHash where
  start := .s0
  translucent
    | .s0 | .sInit | .sEq => ∅
    | .sa => {.a}
    | .sb => {.b}
  step s c :=
    match s, c with
    | .s0, .hash => {.sInit}
    | .sInit, .a => {.sa}
    | .sInit, .b => {.sb}
    | .sEq, .a => {.sa}
    | .sEq, .b => {.sb}
    | .sa, .b => {.sEq}
    | .sb, .a => {.sEq}
    | _, _ => ∅
  endStep
    | .sEq => .accept
    | _ => .returnTo ∅

private theorem autC2_det : autC2.IsDeterministic := by
  rw [TranslucentNFA.isDeterministic_iff]
  refine ⟨fun s c => ?_, fun s => ?_⟩
  · cases s <;> cases c <;> simp [autC2, Set.subsingleton_singleton, Set.subsingleton_empty]
  · cases s <;> simp [autC2, Set.subsingleton_empty]

/-- Split a list at its first element different from `a`. -/
theorem exists_first_neq {α : Type} (a : α) :
    ∀ (l : List α), (∃ c ∈ l, c ≠ a) →
      ∃ x c y, l = x ++ c :: y ∧ (∀ z ∈ x, z = a) ∧ c ≠ a := by
  classical
  intro l h
  induction l with
  | nil => obtain ⟨_, hmem, _⟩ := h; cases hmem
  | cons d ds ih =>
    by_cases hda : d = a
    · subst hda
      have hds : ∃ c ∈ ds, c ≠ d := by
        obtain ⟨c, hc, hne⟩ := h
        rcases List.mem_cons.1 hc with rfl | hc
        · exact absurd rfl hne
        · exact ⟨c, hc, hne⟩
      obtain ⟨x, c, y, rfl, hx, hne⟩ := ih hds
      refine ⟨d :: x, c, y, rfl, fun z hz => ?_, hne⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · rfl
      · exact hx z hz
    · exact ⟨[], d, ds, rfl, (fun _ hz => by cases hz), hda⟩

private theorem autC2_sEq_iff (v : List ABHash) :
    RetStepsPlus autC2 (.running .sEq v) .accept ↔
      (∀ c ∈ v, c ≠ .hash) ∧ v.count .a = v.count .b := by
  induction hn : v.length using Nat.strong_induction_on generalizing v with
  | ind len ih =>
    constructor
    · intro hacc
      rcases TranslucentNFA.retStepsPlus_cases_head hacc with h1 | ⟨cfg₁, h1, hrest⟩
      · rcases TranslucentNFA.retStep_running_cases h1 with
          ⟨_, _, _, _, _, hc_eq, _, _, _⟩ | ⟨_, _, hc_eq, _, _, _⟩ | ⟨_, hvt, _⟩
        · cases hc_eq
        · cases hc_eq
        · cases v with
          | nil => exact ⟨(fun _ h => by cases h), rfl⟩
          | cons d ds => exact absurd (hvt d List.mem_cons_self) (by simp [autC2])
      · rcases TranslucentNFA.retStep_running_cases h1 with
          ⟨q₁, x₁, c₁, y₁, hv₁, hc1_eq, hx₁, _, hq₁⟩ |
          ⟨_, _, _, _, hend, _⟩ |
          ⟨hc1_eq, _, _⟩
        · have hx₁_nil : x₁ = [] := by
            cases x₁ with
            | nil => rfl
            | cons d ds => exact absurd (hx₁ d List.mem_cons_self) (by simp [autC2])
          subst hx₁_nil; rw [List.nil_append] at hv₁; subst hv₁
          rw [hc1_eq, List.nil_append] at hrest
          cases c₁ with
          | hash => simp [autC2] at hq₁
          | a =>
            simp only [autC2, Set.mem_singleton_iff] at hq₁; subst hq₁
            rcases TranslucentNFA.retStepsPlus_cases_head hrest with h2 | ⟨cfg₂, h2, hrest₂⟩
            · rcases TranslucentNFA.retStep_running_cases h2 with
                ⟨_, _, _, _, _, hc_eq, _, _, _⟩ | ⟨_, _, hc_eq, _, _, _⟩ | ⟨_, _, hend⟩
              · cases hc_eq
              · cases hc_eq
              · simp [autC2] at hend
            · rcases TranslucentNFA.retStep_running_cases h2 with
                ⟨q₂, x₂, c₂, y₂, hv₂, hc2_eq, hx₂, _, hq₂⟩ |
                ⟨_, _, _, _, hend, hr⟩ | ⟨_, _, hend⟩
              · have hc₂_b : c₂ = .b ∧ q₂ = .sEq := by
                  cases c₂ with
                  | b => exact ⟨rfl, hq₂⟩
                  | _ => cases hq₂
                obtain ⟨rfl, rfl⟩ := hc₂_b
                rw [hc2_eq] at hrest₂
                have hlen_lt : (x₂ ++ y₂).length < len := by
                  rw [← hn, hv₂]; simp; omega
                obtain ⟨hnh, hcnt⟩ := (ih _ hlen_lt (x₂ ++ y₂) rfl).1 hrest₂
                have hx₂_a : ∀ z ∈ x₂, z = .a := fun z hz => by simpa [autC2] using hx₂ z hz
                refine ⟨fun z hz => ?_, ?_⟩
                · rw [hv₂] at hz
                  simp only [List.mem_cons, List.mem_append] at hz
                  rcases hz with rfl | (hz | (rfl | hz))
                  · decide
                  · rw [hx₂_a z hz]; decide
                  · decide
                  · exact hnh z (List.mem_append_right _ hz)
                · rw [hv₂]
                  simp at hcnt ⊢
                  omega
              · simp only [autC2, EndTransition.returnTo.injEq] at hend
                subst hend; exact absurd hr (Set.notMem_empty _)
              · simp [autC2] at hend
          | b =>
            simp only [autC2, Set.mem_singleton_iff] at hq₁; subst hq₁
            rcases TranslucentNFA.retStepsPlus_cases_head hrest with h2 | ⟨cfg₂, h2, hrest₂⟩
            · rcases TranslucentNFA.retStep_running_cases h2 with
                ⟨_, _, _, _, _, hc_eq, _, _, _⟩ | ⟨_, _, hc_eq, _, _, _⟩ | ⟨_, _, hend⟩
              · cases hc_eq
              · cases hc_eq
              · simp [autC2] at hend
            · rcases TranslucentNFA.retStep_running_cases h2 with
                ⟨q₂, x₂, c₂, y₂, hv₂, hc2_eq, hx₂, _, hq₂⟩ |
                ⟨_, _, _, _, hend, hr⟩ | ⟨_, _, hend⟩
              · have hc₂_a : c₂ = .a ∧ q₂ = .sEq := by
                  cases c₂ with
                  | a => exact ⟨rfl, hq₂⟩
                  | _ => cases hq₂
                obtain ⟨rfl, rfl⟩ := hc₂_a
                rw [hc2_eq] at hrest₂
                have hlen_lt : (x₂ ++ y₂).length < len := by
                  rw [← hn, hv₂]; simp; omega
                obtain ⟨hnh, hcnt⟩ := (ih _ hlen_lt (x₂ ++ y₂) rfl).1 hrest₂
                have hx₂_b : ∀ z ∈ x₂, z = .b := fun z hz => by simpa [autC2] using hx₂ z hz
                refine ⟨fun z hz => ?_, ?_⟩
                · rw [hv₂] at hz
                  simp only [List.mem_cons, List.mem_append] at hz
                  rcases hz with rfl | (hz | (rfl | hz))
                  · decide
                  · rw [hx₂_b z hz]; decide
                  · decide
                  · exact hnh z (List.mem_append_right _ hz)
                · rw [hv₂]
                  simp at hcnt ⊢
                  omega
              · simp only [autC2, EndTransition.returnTo.injEq] at hend
                subst hend; exact absurd hr (Set.notMem_empty _)
              · simp [autC2] at hend
        · simp [autC2] at hend
        · subst hc1_eq
          rcases TranslucentNFA.retStepsPlus_cases_head hrest with hb | ⟨_, hb, _⟩ <;> cases hb
    · rintro ⟨hnh, hcnt⟩
      cases v with
      | nil =>
        exact Relation.TransGen.single
          (RetStep.acceptEnd (M := autC2) .sEq [] (fun _ h => by cases h) rfl)
      | cons d ds =>
        cases d with
        | hash => exact absurd rfl (hnh .hash List.mem_cons_self)
        | a =>
          have hb_mem : ABHash.b ∈ ds := by
            by_contra hnb
            have hcb : ds.count .b = 0 := List.count_eq_zero.2 hnb
            simp [hcb] at hcnt
          obtain ⟨x, c, y, rfl, hx, hne⟩ := exists_first_neq .a ds ⟨.b, hb_mem, by decide⟩
          have hc_b : c = .b := by
            cases c with
            | a => exact absurd rfl hne
            | b => rfl
            | hash => exact absurd rfl (hnh .hash (by simp))
          subst hc_b
          have hsub : RetStepsPlus autC2 (.running .sEq (x ++ y)) .accept := by
            refine (ih (x ++ y).length (by rw [← hn]; simp; omega) (x ++ y) rfl).2 ⟨?_, ?_⟩
            · intro z hz
              rcases List.mem_append.1 hz with hz | hz
              · exact hnh z (by simp [hz])
              · exact hnh z (by simp [hz])
            · simp at hcnt ⊢
              omega
          have s1 : RetStep autC2 (.running .sEq (.a :: (x ++ .b :: y)))
              (.running .sa (x ++ .b :: y)) :=
            RetStep.consume (M := autC2) .sEq .sa [] .a (x ++ .b :: y)
              (fun _ h => by cases h) (by simp [autC2]) (by simp [autC2])
          have s2 : RetStep autC2 (.running .sa (x ++ .b :: y)) (.running .sEq (x ++ y)) :=
            RetStep.consume (M := autC2) .sa .sEq x .b y
              (fun z hz => by simp [autC2, hx z hz]) (by simp [autC2]) (by simp [autC2])
          exact Relation.TransGen.head s1 (Relation.TransGen.head s2 hsub)
        | b =>
          have ha_mem : ABHash.a ∈ ds := by
            by_contra hna
            have hca : ds.count .a = 0 := List.count_eq_zero.2 hna
            simp [hca] at hcnt
          obtain ⟨x, c, y, rfl, hx, hne⟩ := exists_first_neq .b ds ⟨.a, ha_mem, by decide⟩
          have hc_a : c = .a := by
            cases c with
            | b => exact absurd rfl hne
            | a => rfl
            | hash => exact absurd rfl (hnh .hash (by simp))
          subst hc_a
          have hsub : RetStepsPlus autC2 (.running .sEq (x ++ y)) .accept := by
            refine (ih (x ++ y).length (by rw [← hn]; simp; omega) (x ++ y) rfl).2 ⟨?_, ?_⟩
            · intro z hz
              rcases List.mem_append.1 hz with hz | hz
              · exact hnh z (by simp [hz])
              · exact hnh z (by simp [hz])
            · simp at hcnt ⊢
              omega
          have s1 : RetStep autC2 (.running .sEq (.b :: (x ++ .a :: y)))
              (.running .sb (x ++ .a :: y)) :=
            RetStep.consume (M := autC2) .sEq .sb [] .b (x ++ .a :: y)
              (fun _ h => by cases h) (by simp [autC2]) (by simp [autC2])
          have s2 : RetStep autC2 (.running .sb (x ++ .a :: y)) (.running .sEq (x ++ y)) :=
            RetStep.consume (M := autC2) .sb .sEq x .a y
              (fun z hz => by simp [autC2, hx z hz]) (by simp [autC2]) (by simp [autC2])
          exact Relation.TransGen.head s1 (Relation.TransGen.head s2 hsub)

/-- `L_{c,2}` is accepted by a `DFAwtl` (and hence by an `nrDFAwtl`). -/
theorem langC2_isDFAwtlLanguage : IsDFAwtlLanguage langC2 := by
  rw [isDFAwtlLanguage_iff]
  refine ⟨C2State, inferInstance, autC2, autC2_det, ?_⟩
  ext w
  rw [TranslucentNFA.mem_retLanguage_iff, mem_langC2_iff]
  constructor
  · intro hacc
    rcases TranslucentNFA.retStepsPlus_cases_head hacc with h1 | ⟨cfg₁, h1, hrest⟩
    · rcases TranslucentNFA.retStep_running_cases h1 with
        ⟨_, _, _, _, _, hc_eq, _, _, _⟩ | ⟨_, _, hc_eq, _, _, _⟩ | ⟨_, _, hend⟩
      · cases hc_eq
      · cases hc_eq
      · simp [autC2] at hend
    · rcases TranslucentNFA.retStep_running_cases h1 with
        ⟨q₁, x₁, c₁, y₁, hv₁, hc1_eq, hx₁, _, hq₁⟩ |
        ⟨_, _, _, _, hend, hr⟩ | ⟨hc1_eq, _, _⟩
      · have hx₁_nil : x₁ = [] := by
          cases x₁ with
          | nil => rfl
          | cons d ds => exact absurd (hx₁ d List.mem_cons_self) (by simp [autC2])
        subst hx₁_nil; rw [List.nil_append] at hv₁; subst hv₁
        have hc₁_h : c₁ = .hash ∧ q₁ = .sInit := by
          cases c₁ with
          | hash => exact ⟨rfl, hq₁⟩
          | _ => cases hq₁
        obtain ⟨rfl, rfl⟩ := hc₁_h
        rw [hc1_eq, List.nil_append] at hrest
        rcases TranslucentNFA.retStepsPlus_cases_head hrest with h2 | ⟨cfg₂, h2, hrest₂⟩
        · rcases TranslucentNFA.retStep_running_cases h2 with
            ⟨_, _, _, _, _, hc_eq, _, _, _⟩ | ⟨_, _, hc_eq, _, _, _⟩ | ⟨_, _, hend⟩
          · cases hc_eq
          · cases hc_eq
          · simp [autC2] at hend
        · rcases TranslucentNFA.retStep_running_cases h2 with
            ⟨q₂, x₂, c₂, y₂, hv₂, hc2_eq, hx₂, hc₂, hq₂⟩ |
            ⟨_, _, _, _, hend, hr⟩ | ⟨_, _, hend⟩
          · have hx₂_nil : x₂ = [] := by
              cases x₂ with
              | nil => rfl
              | cons d ds => exact absurd (hx₂ d List.mem_cons_self) (by simp [autC2])
            subst hx₂_nil; rw [List.nil_append] at hv₂; subst hv₂
            have hstep_eq : RetStep autC2 (.running .sEq (c₂ :: y₂)) cfg₂ := by
              have hq₂' : q₂ ∈ autC2.step .sEq c₂ := by
                cases c₂ <;> exact hq₂
              rw [hc2_eq]
              exact RetStep.consume (M := autC2) .sEq q₂ [] c₂ y₂
                (fun _ h => by cases h) (by simp [autC2]) hq₂'
            obtain ⟨hnh, hcnt⟩ :=
              (autC2_sEq_iff (c₂ :: y₂)).1 (Relation.TransGen.head hstep_eq hrest₂)
            exact ⟨c₂ :: y₂, rfl, List.cons_ne_nil _ _, hnh, hcnt⟩
          · simp only [autC2, EndTransition.returnTo.injEq] at hend
            subst hend; exact absurd hr (Set.notMem_empty _)
          · simp [autC2] at hend
      · simp only [autC2, EndTransition.returnTo.injEq] at hend
        subst hend; exact absurd hr (Set.notMem_empty _)
      · subst hc1_eq
        rcases TranslucentNFA.retStepsPlus_cases_head hrest with hb | ⟨_, hb, _⟩ <;> cases hb
  · rintro ⟨v, rfl, hv_ne, hnh, hcnt⟩
    have hacc_eq : RetStepsPlus autC2 (.running .sEq v) .accept := (autC2_sEq_iff v).2 ⟨hnh, hcnt⟩
    rcases TranslucentNFA.retStepsPlus_cases_head hacc_eq with h1 | ⟨cfg₁, h1, hrest⟩
    · rcases TranslucentNFA.retStep_running_cases h1 with
        ⟨_, _, _, _, _, hc_eq, _, _, _⟩ | ⟨_, _, hc_eq, _, _, _⟩ | ⟨_, hvt, _⟩
      · cases hc_eq
      · cases hc_eq
      · cases v with
        | nil => exact absurd rfl hv_ne
        | cons d ds => exact absurd (hvt d List.mem_cons_self) (by simp [autC2])
    · rcases TranslucentNFA.retStep_running_cases h1 with
        ⟨q₁, x₁, c₁, y₁, hv₁, hc1_eq, hx₁, _, hq₁⟩ |
        ⟨_, _, _, _, hend, _⟩ | ⟨hc1_eq, _, _⟩
      · have hx₁_nil : x₁ = [] := by
          cases x₁ with
          | nil => rfl
          | cons d ds => exact absurd (hx₁ d List.mem_cons_self) (by simp [autC2])
        subst hx₁_nil; rw [List.nil_append] at hv₁; subst hv₁
        have s0 : RetStep autC2 (.running .s0 (.hash :: c₁ :: y₁)) (.running .sInit (c₁ :: y₁)) :=
          RetStep.consume (M := autC2) .s0 .sInit [] .hash (c₁ :: y₁)
            (fun _ h => by cases h) (by simp [autC2]) (by simp [autC2])
        have s1 : RetStep autC2 (.running .sInit (c₁ :: y₁)) cfg₁ := by
          have hq₁' : q₁ ∈ autC2.step .sInit c₁ := by
            cases c₁ <;> exact hq₁
          rw [hc1_eq]
          exact RetStep.consume (M := autC2) .sInit q₁ [] c₁ y₁
            (fun _ h => by cases h) (by simp [autC2]) hq₁'
        exact Relation.TransGen.head s0 (Relation.TransGen.head s1 hrest)
      · simp [autC2] at hend
      · subst hc1_eq
        rcases TranslucentNFA.retStepsPlus_cases_head hrest with hb | ⟨_, hb, _⟩ <;> cases hb

/-- `L_{c,2}` is accepted by an `nrDFAwtl`. -/
theorem langC2_isNRDFAwtlLanguage : IsNRDFAwtlLanguage langC2 :=
  isNRDFAwtlLanguage_of_isDFAwtlLanguage langC2_isDFAwtlLanguage

/-- **Theorem 3** (`theo:nr-not-closed-concat`, deterministic part): `ℒ(nrDFAwtl)` is not closed
under concatenation. -/
theorem nrdfawtl_not_closed_concat :
    ∃ L₁ L₂ : Language ABHash,
      IsNRDFAwtlLanguage L₁ ∧ IsNRDFAwtlLanguage L₂ ∧ ¬ IsNRDFAwtlLanguage (L₁ * L₂) :=
  ⟨langC1, langC2, langC1_isNRDFAwtlLanguage, langC2_isNRDFAwtlLanguage,
    fun h => langC_not_isNRNFAwtlLanguage (isNRNFAwtlLanguage_of_isNRDFAwtlLanguage h)⟩

/-- **Theorem 3** (`theo:nr-not-closed-concat`, nondeterministic part): `ℒ(nrNFAwtl)` is not
closed under concatenation. -/
theorem nrnfawtl_not_closed_concat :
    ∃ L₁ L₂ : Language ABHash,
      IsNRNFAwtlLanguage L₁ ∧ IsNRNFAwtlLanguage L₂ ∧ ¬ IsNRNFAwtlLanguage (L₁ * L₂) :=
  ⟨langC1, langC2, isNRNFAwtlLanguage_of_isNRDFAwtlLanguage langC1_isNRDFAwtlLanguage,
    isNRNFAwtlLanguage_of_isNRDFAwtlLanguage langC2_isNRDFAwtlLanguage,
    langC_not_isNRNFAwtlLanguage⟩


end

end Papers.arxiv_2606_26683
