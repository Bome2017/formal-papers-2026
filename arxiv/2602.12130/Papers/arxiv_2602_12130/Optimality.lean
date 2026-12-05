module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Testart, "On minimal
   pattern-containing inversion sequences", arXiv:2602.12130, https://arxiv.org/abs/2602.12130.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12130.Basic
public import Papers.arxiv_2602_12130.MinimalStructure

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Optimality of Length Bounds for Minimal Inversion Sequences

This module formalizes Section 4 of Benjamin Testart,
*On minimal pattern-containing inversion sequences* (`arXiv:2602.12130`), using standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `isMinimalInvSeq_replicate_zero_append`, `exists_minimalInvSeq_length_add_mdd`: tightness of
  the lower bound `|ρ| + mdd(ρ)` via `0^(mdd ρ) ++ ρ`.
- `doublePrefix`: the doubled prefix `[0, 0, 1, 1, ..., m - 1, m - 1]`.
- `prop_tight_ub`: tightness of the upper bound `k + 2 * mdd(ρ)` whenever `ρ` has length `k ≥ 2`
  and contains `0` at a position beyond the first.
- `isMinimalInvSeq_head_eq_sub_one`, `exists_minimalInvSeq_length_three_mul_sub_two`: tightness
  of the upper bound `3 * k - 2` for every length `k ≥ 1`.
- `minimalInvSeq_021_iff`, `forall_minimalInvSeq_021_length_lt`,
  `exists_minimalInvSeq_tight_ub_of_length_le_two`: `[0, 2, 1]` is a smallest pattern whose
  minimal inversion sequences all have length strictly less than `|ρ| + 2 * mdd(ρ)`.
- `prop_min_max_length`, `prop_min_max_length_add`: every nonempty pattern `ρ` admits a
  `ρ`-minimal inversion sequence of length at least `|ρ| + 2 * mdd(ρ) - 2`, together with the
  worked example `example_01165342_minimal`.
- `mdd_013542`, `exists_minimalInvSeq_013542_len_8`, `minimalInvSeq_013542_length_eq_8`,
  `card_minimalInvSeq_013542`: sharpness of Proposition 9 via `[0, 1, 3, 5, 4, 2]`, whose 34
  minimal inversion sequences all have length `8`.
-/

public section

namespace Papers.arxiv_2602_12130

/-! ### Internal Helpers -/

private lemma count_eq_card_filter_fin (L : List ℕ) (v : ℕ) :
    L.count v = (Finset.univ.filter fun i : Fin L.length ↦ L[i.1] = v).card := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.count_cons, ih]
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter, List.length_cons, Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    by_cases hav : a = v <;> simp [hav, Nat.add_comm]

private lemma two_le_count_of_ne {L : List ℕ} {v i j : ℕ} (hi : i < L.length)
    (hj : j < L.length) (hij : i ≠ j) (hvi : L[i] = v) (hvj : L[j] = v) : 2 ≤ L.count v := by
  rw [count_eq_card_filter_fin]
  have hne : (⟨i, hi⟩ : Fin L.length) ≠ ⟨j, hj⟩ := fun h ↦ hij (congrArg Fin.val h)
  calc 2 = ({⟨i, hi⟩, ⟨j, hj⟩} : Finset (Fin L.length)).card := (Finset.card_pair hne).symm
    _ ≤ _ := Finset.card_le_card fun t ht ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases ht with rfl | rfl <;> assumption

private lemma strictMono_val_lt {k n : ℕ} (r : Fin k ↪o Fin n) {i j : ℕ}
    (hi : i < k) (hj : j < k) (hij : i < j) : (r ⟨i, hi⟩).1 < (r ⟨j, hj⟩).1 :=
  r.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr hij)

private lemma strictMono_add_le {k n : ℕ} (r : Fin k ↪o Fin n) {a b : Fin k} (hab : a.1 ≤ b.1) :
    (r a).1 + (b.1 - a.1) ≤ (r b).1 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  induction d generalizing b with
  | zero => rw [show b = a from Fin.ext (by omega)]; omega
  | succ d ih =>
    have h1 := ih (b := ⟨a.1 + d, by have := b.2; omega⟩) (by dsimp; omega) (by dsimp)
    have h2 : (r ⟨a.1 + d, by have := b.2; omega⟩).1 < (r b).1 :=
      r.lt_iff_lt.mpr (Fin.lt_def.mpr (by dsimp; omega))
    dsimp at h1; omega

private lemma forced_suffix_eq {k n : ℕ} (r : Fin k ↪o Fin n) {a d : ℕ} (ha : a < k)
    (hge : a + d ≤ (r ⟨a, ha⟩).1) (hlen : n = k + d) {j : Fin k} (hj : a ≤ j.1) :
    (r j).1 = j.1 + d := by
  have h1 := strictMono_add_le r (a := ⟨a, ha⟩) (b := j) (by dsimp; omega)
  have h2 := strictMono_add_le r (a := j) (b := ⟨k - 1, by omega⟩) (by dsimp; have := j.2; omega)
  have h3 : (r ⟨k - 1, by omega⟩).1 < n := (r ⟨k - 1, by omega⟩).2
  dsimp at h1 h2; omega

private lemma mem_range_of_forced_sat {ρ σ : List ℕ} (hρ_ne : ρ ≠ []) (hρσ : ContainsPattern ρ σ)
    (r : Fin ρ.length ↪o Fin σ.length) {a d s : ℕ} (hs_lt : s + d < σ.length) (has : a ≤ s)
    (hsat : (⟨s + d, hs_lt⟩ : Fin σ.length) ∈ satPositions σ)
    (hr_eq : ∀ j : Fin ρ.length, a ≤ j.1 → (r j).1 = j.1 + d) (hlen : σ.length = ρ.length + d)
    {i : Fin σ.length} (hi : ((satPositions σ).max' (satPositions_nonempty
      (ne_nil_of_containsPattern hρ_ne hρσ))).1 ≤ i.1) : i ∈ Set.range r := by
  have hmax : s + d ≤ ((satPositions σ).max'
      (satPositions_nonempty (ne_nil_of_containsPattern hρ_ne hρσ))).1 :=
    Fin.le_def.mp (Finset.le_max' (satPositions σ) _ hsat)
  refine ⟨⟨i.1 - d, by have := i.2; omega⟩, Fin.ext ?_⟩
  rw [hr_eq _ (by dsimp; omega)]; dsimp; omega

private lemma count_le_one_of_unique {σ : List ℕ} {v k : ℕ}
    (h : ∀ t : Fin σ.length, σ[t.1] = v → t.1 = k) : σ.count v ≤ 1 := by
  rw [count_eq_card_filter_fin]
  by_cases hk : k < σ.length
  · exact (Finset.card_le_card (t := {⟨k, hk⟩}) fun t ht ↦
      Finset.mem_singleton.mpr (Fin.ext (h t (Finset.mem_filter.mp ht).2))).trans (by simp)
  · suffices (Finset.univ.filter fun t : Fin σ.length ↦ σ[t.1] = v) = ∅ by simp [this]
    exact Finset.filter_eq_empty_iff.mpr fun t _ htv ↦ hk (h t htv ▸ t.2)

private lemma hasPat_of_fn {ρ σ : List ℕ} (f : Fin ρ.length → Fin σ.length) (hf : StrictMono f)
    (hocc : ∀ i j : Fin ρ.length, ρ[i.1] < ρ[j.1] ↔ σ[(f i).1] < σ[(f j).1]) :
    ContainsPattern ρ σ :=
  (containsPattern_def ρ σ).mpr ⟨OrderEmbedding.ofStrictMono f hf,
    (isPatternOccurrence_def ρ σ _).mpr hocc⟩

private lemma isMinimalInvSeq_of_length_eq_add_mdd {ρ σ : List ℕ}
    (hρ_ne : ρ ≠ []) (hρ : IsCayleyPerm ρ) (hσ : σ ∈ IPSet ρ)
    (hlen : σ.length = ρ.length + mdd ρ) : IsMinimalInvSeq ρ σ := by
  refine (isMinimalInvSeq_def ρ σ).mpr ⟨hσ, fun τ hτ hτσ ↦ ?_⟩
  have hτ' := (mem_ipSet_iff).mp hτ
  obtain ⟨τ₀, hmin₀, hτ₀τ⟩ := (containsPattern_iff_exists_minimal hτ'.1).mp hτ'.2.2
  have h1 := (corol_length hρ_ne hρ hmin₀).1
  have h2 := length_le_of_containsPattern hτ₀τ
  have h3 := length_le_of_containsPattern hτσ
  exact eq_of_containsPattern_of_length_eq hτ'.2.1 ((mem_ipSet_iff).mp hσ).2.1 hτσ (by omega)

/-! ### Lower Bound Tightness -/

/-- For any nonempty Cayley permutation `ρ`, prefixing `mdd ρ` zeros yields a `ρ`-minimal
inversion sequence of length `ρ.length + mdd ρ`. -/
theorem isMinimalInvSeq_replicate_zero_append {ρ : List ℕ} (hρ_ne : ρ ≠ [])
    (hρ : IsCayleyPerm ρ) :
    IsMinimalInvSeq ρ (List.replicate (mdd ρ) 0 ++ ρ) :=
  isMinimalInvSeq_append_of_invSeq_mdd hρ_ne hρ
    ⟨List.replicate (mdd ρ) 0, List.length_replicate, (isInvSeq_def _).mpr (by simp)⟩

/-- Tightness of the lower length bound: every nonempty pattern `ρ` admits a `ρ`-minimal inversion
sequence of length `ρ.length + mdd ρ`. -/
theorem exists_minimalInvSeq_length_add_mdd {ρ : List ℕ} (hρ_ne : ρ ≠ [])
    (hρ : IsCayleyPerm ρ) :
    ∃ σ : List ℕ, IsMinimalInvSeq ρ σ ∧ σ.length = ρ.length + mdd ρ :=
  ⟨List.replicate (mdd ρ) 0 ++ ρ, isMinimalInvSeq_replicate_zero_append hρ_ne hρ,
    by simp [Nat.add_comm]⟩

/-! ### Doubled and Palindromic Prefixes -/

/-- The doubled prefix `[0, 0, 1, 1, ..., m - 1, m - 1]` of length `2 * m`. -/
def doublePrefix (m : ℕ) : List ℕ :=
  List.ofFn fun i : Fin (2 * m) ↦ i.1 / 2

theorem doublePrefix_def (m : ℕ) :
    doublePrefix m = List.ofFn fun i : Fin (2 * m) ↦ i.1 / 2 := by
  rfl

@[simp] theorem length_doublePrefix (m : ℕ) : (doublePrefix m).length = 2 * m := by
  rw [doublePrefix_def, List.length_ofFn]

@[simp] theorem getElem_doublePrefix (m : ℕ) {i : ℕ} (hi : i < (doublePrefix m).length) :
    (doublePrefix m)[i] = i / 2 := by
  simp only [doublePrefix_def, List.getElem_ofFn]

private lemma mem_doublePrefix_iff (m v : ℕ) : v ∈ doublePrefix m ↔ v < m := by
  rw [List.mem_iff_getElem]
  refine ⟨?_, fun hv ↦ ⟨2 * v, by rw [length_doublePrefix]; omega,
    by rw [getElem_doublePrefix]; omega⟩⟩
  rintro ⟨i, hi, rfl⟩
  rw [length_doublePrefix] at hi; rw [getElem_doublePrefix]; omega

private lemma two_le_count_doublePrefix {m v : ℕ} (hv : v < m) :
    2 ≤ (doublePrefix m).count v :=
  two_le_count_of_ne (i := 2 * v) (j := 2 * v + 1)
    (by rw [length_doublePrefix]; omega) (by rw [length_doublePrefix]; omega) (by omega)
    (by rw [getElem_doublePrefix]; omega) (by rw [getElem_doublePrefix]; omega)

/-- The palindromic prefix `[0, 1, ..., m - 1, m, m, m - 1, ..., 1, 0]` of length `2 * m + 2`. -/
private def palindromePrefix (m : ℕ) : List ℕ :=
  List.ofFn fun i : Fin (2 * m + 2) ↦ if i.1 ≤ m then i.1 else 2 * m + 1 - i.1

private lemma length_palindromePrefix (m : ℕ) : (palindromePrefix m).length = 2 * m + 2 := by
  simp [palindromePrefix]

private lemma getElem_palindromePrefix (m : ℕ) {i : ℕ} (hi : i < (palindromePrefix m).length) :
    (palindromePrefix m)[i] = if i ≤ m then i else 2 * m + 1 - i := by
  simp only [palindromePrefix, List.getElem_ofFn]

private lemma mem_palindromePrefix_iff (m v : ℕ) : v ∈ palindromePrefix m ↔ v ≤ m := by
  rw [List.mem_iff_getElem]
  refine ⟨?_, fun hv ↦ ⟨v, by rw [length_palindromePrefix]; omega,
    by rw [getElem_palindromePrefix, ite_eq_left_iff.mpr (fun h ↦ absurd hv h)]⟩⟩
  rintro ⟨i, hi, rfl⟩
  rw [length_palindromePrefix] at hi; rw [getElem_palindromePrefix]; split_ifs <;> omega

private lemma two_le_count_palindromePrefix {m v : ℕ} (hv : v ≤ m) :
    2 ≤ (palindromePrefix m).count v :=
  two_le_count_of_ne (i := v) (j := 2 * m + 1 - v)
    (by rw [length_palindromePrefix]; omega) (by rw [length_palindromePrefix]; omega) (by omega)
    (by rw [getElem_palindromePrefix, ite_eq_left_iff.mpr (fun h ↦ absurd hv h)])
    (by rw [getElem_palindromePrefix, ite_eq_right_iff.mpr (fun h ↦ by omega)]; omega)

/-! ### Proposition 8: Tightness of `k + 2 * mdd(ρ)` and `3 * k - 2` -/

/-- Tight upper-bound construction (first case): if `ρ[0] ≠ 0` or `ρ[z] = 0` for some `z ≥ 2`,
then `doublePrefix (mdd ρ) ++ ρ.map (· + mdd ρ)` is a `ρ`-minimal inversion sequence. -/
private lemma isMinimalInvSeq_doublePrefix_append {ρ : List ℕ} (hρ_ne : ρ ≠ [])
    (hρ : IsCayleyPerm ρ)
    (hcond : ρ[0]'(List.length_pos_of_ne_nil hρ_ne) ≠ 0 ∨
      ∃ z, 2 ≤ z ∧ ∃ hz : z < ρ.length, ρ[z] = 0) :
    IsMinimalInvSeq ρ (doublePrefix (mdd ρ) ++ ρ.map (· + mdd ρ)) := by
  set m := mdd ρ
  set σ := doublePrefix m ++ ρ.map (· + m)
  have hlen_σ : σ.length = 2 * m + ρ.length := by simp [σ]
  have hget_lt : ∀ {i : ℕ} (hi : i < σ.length), i < 2 * m → σ[i] = i / 2 := by
    intro i hi hlt
    have hlt' : i < (doublePrefix m).length := by simpa using hlt
    simp [σ, List.getElem_append_left hlt']
  have hget_ge : ∀ {i : ℕ} (hi : i < σ.length), (hle : 2 * m ≤ i) →
      σ[i] = ρ[i - 2 * m]'(by omega) + m := by
    intro i hi hle
    have hle' : (doublePrefix m).length ≤ i := by simpa using hle
    simp [σ, List.getElem_append_right hle']
  have hσ_inv : IsInvSeq σ := (isInvSeq_def σ).mpr fun i hi ↦ by
    by_cases hlt : i < 2 * m
    · rw [hget_lt hi hlt]; omega
    · rw [hget_ge hi (by omega)]
      have := getElem_le_add_mdd ρ (i := i - 2 * m) (by omega); omega
  have hσ_cp : IsCayleyPerm σ := (isCayleyPerm_def σ).mpr fun x hx v hv ↦ by
    by_cases hvm : v < m
    · exact List.mem_append_left _ ((mem_doublePrefix_iff m v).mpr hvm)
    · rcases List.mem_append.mp hx with hx1 | hx2
      · have := (mem_doublePrefix_iff m x).mp hx1; omega
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx2
        exact List.mem_append_right _ (List.mem_map.mpr
          ⟨v - m, (isCayleyPerm_def ρ).mp hρ y hy (v - m) (by omega), by omega⟩)
  have hρσ : ContainsPattern ρ σ := by
    refine hasPat_of_fn (fun i : Fin ρ.length ↦ ⟨2 * m + i.1, by omega⟩)
      (fun _ _ hxy ↦ Fin.mk_lt_mk.mpr (by have : _ < _ := hxy; omega)) fun i j ↦ ?_
    have hi := hget_ge (i := 2 * m + i.1) (by omega) (by omega)
    have hj := hget_ge (i := 2 * m + j.1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel_left] at hi hj
    dsimp only; rw [hi, hj]; omega
  rw [prop_minimal_characterization hρ_ne hσ_inv hσ_cp hρσ]
  intro r hr
  have hpos_ρ : 0 < ρ.length := List.length_pos_of_ne_nil hρ_ne
  have hr_ge : 2 * m ≤ (r ⟨0, hpos_ρ⟩).1 := by
    by_contra hlt; rw [Nat.not_le] at hlt
    have hlt_case : ∀ {p : ℕ} (hp : p < ρ.length), 0 < p → ρ[p] < ρ[0]'hpos_ρ → False := by
      intro p hp hp0 hρlt
      have hr0p := strictMono_val_lt r hpos_ρ hp hp0
      have hvl : σ[(r ⟨p, hp⟩).1] < σ[(r ⟨0, hpos_ρ⟩).1] :=
        ((isPatternOccurrence_def ρ σ r).mp hr ⟨p, hp⟩ ⟨0, hpos_ρ⟩).mp hρlt
      have h0v : σ[(r ⟨0, hpos_ρ⟩).1] < m := by rw [hget_lt _ hlt]; omega
      have hrp : (r ⟨p, hp⟩).1 < 2 * m := by
        by_contra hge; have := hget_ge (r ⟨p, hp⟩).2 (by omega); omega
      rw [hget_lt _ hrp, hget_lt _ hlt] at hvl; omega
    rcases hcond with h0 | ⟨z, hz2, hz_lt, hz0⟩
    · obtain ⟨p, hp_lt, hp0⟩ := List.mem_iff_getElem.mp
        ((isCayleyPerm_def ρ).mp hρ (ρ[0]'hpos_ρ) (List.getElem_mem hpos_ρ) 0 (by omega))
      have hp_pos : 0 < p := by
        by_contra h; have hpz : p = 0 := by omega
        simp only [hpz] at hp0; exact h0 hp0
      exact hlt_case hp_lt hp_pos (by omega)
    · by_cases h0 : ρ[0]'hpos_ρ = 0
      · have hveq : σ[(r ⟨0, hpos_ρ⟩).1] = σ[(r ⟨z, hz_lt⟩).1] :=
          (isPatternOccurrence_eq_iff hr ⟨0, hpos_ρ⟩ ⟨z, hz_lt⟩).mp (by dsimp; omega)
        have hstep := strictMono_add_le r (a := ⟨0, hpos_ρ⟩) (b := ⟨z, hz_lt⟩) (by dsimp; omega)
        have h0v : σ[(r ⟨0, hpos_ρ⟩).1] < m := by rw [hget_lt _ hlt]; omega
        have hrz : (r ⟨z, hz_lt⟩).1 < 2 * m := by
          by_contra hge; have := hget_ge (r ⟨z, hz_lt⟩).2 (by omega); omega
        rw [hget_lt _ hlt, hget_lt _ hrz] at hveq; dsimp at hstep; omega
      · exact hlt_case hz_lt (by omega) (by omega)
  have hr_eq : ∀ j : Fin ρ.length, (r j).1 = j.1 + 2 * m := fun j ↦
    forced_suffix_eq r (a := 0) (d := 2 * m) hpos_ρ (by omega) (by omega) (Nat.zero_le j.1)
  refine ⟨fun i hi ↦ ?_, fun v hv hnotv ↦ ?_⟩
  · obtain ⟨s, hs⟩ := satPositions_nonempty hρ_ne
    have hs_eq : ρ[s.1] = s.1 + m := mem_satPositions_iff.mp hs
    refine mem_range_of_forced_sat hρ_ne hρσ r (a := 0) (d := 2 * m) (s := s.1)
      (by have := s.2; omega) (Nat.zero_le _) ?_ (fun j _ ↦ hr_eq j) (by omega) hi
    rw [mem_satPositions_iff, (mdd_eq_zero_iff_isInvSeq σ).mpr hσ_inv, add_zero]
    have h := hget_ge (i := s.1 + 2 * m) (by have := s.2; omega) (by omega)
    simp only [Nat.add_sub_cancel] at h; dsimp only; omega
  · rcases List.mem_append.mp hv with hv1 | hv2
    · calc 2 ≤ (doublePrefix m).count v :=
          two_le_count_doublePrefix ((mem_doublePrefix_iff m v).mp hv1)
        _ ≤ σ.count v := by rw [List.count_append]; omega
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv2
      obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hy
      exfalso; apply hnotv ⟨j, hj_lt⟩
      have hrj := hr_eq ⟨j, hj_lt⟩
      have hge := hget_ge (r ⟨j, hj_lt⟩).2 (by omega)
      rw [hge]; simp only [hrj, Nat.add_sub_cancel]

/-- Tight upper-bound construction (second case): for `k ≥ 3` with `ρ[0] = ρ[1] = 0` and
`ρ[i] > 0` for all `i ≥ 2`, `palindromePrefix (mdd ρ) ++ (ρ.drop 2).map (· + mdd ρ)` is
`ρ`-minimal. -/
private lemma isMinimalInvSeq_palindromePrefix_append {ρ : List ℕ} (hk : 3 ≤ ρ.length)
    (hρ : IsCayleyPerm ρ) (h0 : ρ[0]'(by omega) = 0) (h1 : ρ[1]'(by omega) = 0)
    (hpos : ∀ i, 2 ≤ i → (hi : i < ρ.length) → 0 < ρ[i]) :
    IsMinimalInvSeq ρ (palindromePrefix (mdd ρ) ++ (ρ.drop 2).map (· + mdd ρ)) := by
  have hρ_ne : ρ ≠ [] := by intro h; simp [h] at hk
  set m := mdd ρ
  set τ := palindromePrefix m ++ (ρ.drop 2).map (· + m)
  have hlen_τ : τ.length = 2 * m + ρ.length := by simp [τ, length_palindromePrefix]; omega
  have hget_lt : ∀ {i : ℕ} (hi : i < τ.length), i < 2 * m + 2 →
      τ[i] = if i ≤ m then i else 2 * m + 1 - i := by
    intro i hi hlt
    have hlt' : i < (palindromePrefix m).length := by rw [length_palindromePrefix]; exact hlt
    rw [show τ[i] = (palindromePrefix m)[i] from List.getElem_append_left hlt']
    exact getElem_palindromePrefix m hlt'
  have hget_ge : ∀ {i : ℕ} (hi : i < τ.length), (hle : 2 * m + 2 ≤ i) →
      τ[i] = ρ[i - 2 * m]'(by omega) + m := by
    intro i hi hle
    have hle' : (palindromePrefix m).length ≤ i := by rw [length_palindromePrefix]; exact hle
    have hidx : 2 + (i - (2 * m + 2)) = i - 2 * m := by omega
    simp only [τ, List.getElem_append_right hle', length_palindromePrefix, List.getElem_map,
      List.getElem_drop, hidx]
  have hτ_inv : IsInvSeq τ := (isInvSeq_def τ).mpr fun i hi ↦ by
    by_cases hlt : i < 2 * m + 2
    · rw [hget_lt hi hlt]; split_ifs <;> omega
    · rw [hget_ge hi (by omega)]
      have := getElem_le_add_mdd ρ (i := i - 2 * m) (by omega); omega
  have hτ_cp : IsCayleyPerm τ := (isCayleyPerm_def τ).mpr fun x hx v hv ↦ by
    by_cases hvm : v ≤ m
    · exact List.mem_append_left _ ((mem_palindromePrefix_iff m v).mpr hvm)
    · rcases List.mem_append.mp hx with hx1 | hx2
      · have := (mem_palindromePrefix_iff m x).mp hx1; omega
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx2
        obtain ⟨t, ht_lt, ht_eq⟩ := List.mem_iff_getElem.mp
          ((isCayleyPerm_def ρ).mp hρ y (List.mem_of_mem_drop hy) (v - m) (by omega))
        have ht2 : 2 ≤ t := by
          by_contra h; rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> omega
        have hdrop : v - m ∈ ρ.drop 2 := List.mem_iff_getElem.mpr
          ⟨t - 2, by simp; omega, by simp only [List.getElem_drop,
            show 2 + (t - 2) = t by omega, ht_eq]⟩
        exact List.mem_append_right _ (List.mem_map.mpr ⟨v - m, hdrop, by omega⟩)
  have hρτ : ContainsPattern ρ τ := by
    let f : Fin ρ.length → Fin τ.length := fun i ↦
      if i.1 = 0 then ⟨0, by omega⟩
      else if i.1 = 1 then ⟨2 * m + 1, by omega⟩
      else ⟨2 * m + i.1, by have := i.2; omega⟩
    refine hasPat_of_fn f (fun x y hxy ↦ by
        rw [Fin.lt_def] at hxy ⊢; dsimp [f]; split_ifs <;> simp <;> omega) fun i j ↦ ?_
    have hval : ∀ t : Fin ρ.length, τ[(f t).1] = if t.1 < 2 then 0 else ρ[t.1] + m := fun t ↦ by
      dsimp [f]
      by_cases ht0 : t.1 = 0
      · simp only [ht0, ↓reduceIte, Nat.zero_lt_two]; rw [hget_lt _ (by omega)]; simp
      · by_cases ht1 : t.1 = 1
        · simp only [ht1, one_ne_zero, ↓reduceIte, Nat.one_lt_two]
          rw [hget_lt _ (by omega)]; split_ifs <;> omega
        · simp only [ht0, ht1, ↓reduceIte, show ¬ (t.1 < 2) by omega]
          simpa using hget_ge (i := 2 * m + t.1) (by have := t.2; omega) (by omega)
    rw [hval i, hval j]
    have hlt2_val : ∀ t : Fin ρ.length, t.1 < 2 → ρ[t.1] = 0 := fun t ht ↦ by
      rcases (by omega : t.1 = 0 ∨ t.1 = 1) with h | h <;> simp [h, h0, h1]
    split_ifs with hi hj hj
    · rw [hlt2_val i hi, hlt2_val j hj]
    · rw [hlt2_val i hi]; have := hpos j.1 (by omega) j.2; omega
    · rw [hlt2_val j hj]; have := hpos i.1 (by omega) i.2; omega
    · omega
  rw [prop_minimal_characterization hρ_ne hτ_inv hτ_cp hρτ]
  intro r hr
  have hr2_ge : 2 * m + 2 ≤ (r ⟨2, by omega⟩).1 := by
    by_contra hlt; rw [Nat.not_le] at hlt
    have h01 := strictMono_val_lt r (i := 0) (j := 1) (by omega) (by omega) (by omega)
    have h12 := strictMono_val_lt r (i := 1) (j := 2) (by omega) (by omega) (by omega)
    have heq01 : τ[(r ⟨0, by omega⟩).1] = τ[(r ⟨1, by omega⟩).1] :=
      (isPatternOccurrence_eq_iff hr ⟨0, by omega⟩ ⟨1, by omega⟩).mp (by dsimp; omega)
    have hlt12 : τ[(r ⟨1, by omega⟩).1] < τ[(r ⟨2, by omega⟩).1] :=
      ((isPatternOccurrence_def ρ τ r).mp hr ⟨1, by omega⟩ ⟨2, by omega⟩).mp
        (by dsimp; have := hpos 2 (le_refl 2) (by omega); omega)
    rw [hget_lt _ (by omega), hget_lt _ (by omega)] at heq01
    rw [hget_lt _ (by omega), hget_lt _ hlt] at hlt12
    split_ifs at heq01 hlt12 <;> omega
  have hr_eq : ∀ j : Fin ρ.length, 2 ≤ j.1 → (r j).1 = j.1 + 2 * m := fun j hj ↦
    forced_suffix_eq r (a := 2) (d := 2 * m) (by omega) (by omega) (by omega) hj
  refine ⟨fun i hi ↦ ?_, fun v hv hnotv ↦ ?_⟩
  · by_cases hm0 : m = 0
    · have hall : ∀ j : Fin ρ.length, (r j).1 = j.1 := fun j ↦ by
        simpa using forced_suffix_eq r (a := 0) (d := 0) (by omega) (by omega) (by omega)
          (Nat.zero_le j.1)
      exact ⟨⟨i.1, by have := i.2; omega⟩, Fin.ext (by rw [hall])⟩
    · obtain ⟨s, hs⟩ := satPositions_nonempty hρ_ne
      have hs_eq : ρ[s.1] = s.1 + m := mem_satPositions_iff.mp hs
      have hs2 : 2 ≤ s.1 := by
        by_contra h; rcases (by omega : s.1 = 0 ∨ s.1 = 1) with h' | h' <;>
          simp [h', h0, h1] at hs_eq <;> omega
      refine mem_range_of_forced_sat hρ_ne hρτ r (a := 2) (d := 2 * m) (s := s.1)
        (by have := s.2; omega) hs2 ?_ hr_eq (by omega) hi
      rw [mem_satPositions_iff, (mdd_eq_zero_iff_isInvSeq τ).mpr hτ_inv, add_zero]
      have h := hget_ge (i := s.1 + 2 * m) (by have := s.2; omega) (by omega)
      simp only [Nat.add_sub_cancel] at h; dsimp only; omega
  · rcases List.mem_append.mp hv with hv1 | hv2
    · calc 2 ≤ (palindromePrefix m).count v :=
          two_le_count_palindromePrefix ((mem_palindromePrefix_iff m v).mp hv1)
        _ ≤ τ.count v := by rw [List.count_append]; omega
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv2
      obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hy
      rw [List.length_drop] at hj_lt; rw [List.getElem_drop] at hj_eq
      exfalso; apply hnotv ⟨2 + j, by omega⟩
      have hrj := hr_eq ⟨2 + j, by omega⟩ (by dsimp; omega)
      have hge := hget_ge (r ⟨2 + j, by omega⟩).2 (by dsimp at hrj; omega)
      rw [hge]; simp only [hrj, Nat.add_sub_cancel, hj_eq]

/-- Tightness of the upper length bound `k + 2 * m`: let `ρ` be a Cayley permutation of length
`k ≥ 2` and `m := mdd ρ`. If `ρ` contains `0` at some index `i ≥ 1` (0-indexed), then there exists
a `ρ`-minimal inversion sequence of length `k + 2 * m`. -/
theorem prop_tight_ub {k : ℕ} (hk : 2 ≤ k) {ρ : List ℕ} (hρ_len : ρ.length = k)
    (hρ : IsCayleyPerm ρ) (hzero : ∃ i, 1 ≤ i ∧ ∃ hi : i < ρ.length, ρ[i] = 0) :
    ∃ σ : List ℕ, IsMinimalInvSeq ρ σ ∧ σ.length = k + 2 * mdd ρ := by
  have hρ_ne : ρ ≠ [] := by intro h; simp [h] at hρ_len; omega
  by_cases hcond : ρ[0]'(by omega) ≠ 0 ∨ ∃ z, 2 ≤ z ∧ ∃ hz : z < ρ.length, ρ[z] = 0
  · exact ⟨doublePrefix (mdd ρ) ++ ρ.map (· + mdd ρ),
      isMinimalInvSeq_doublePrefix_append hρ_ne hρ hcond, by simp [hρ_len]; omega⟩
  · push Not at hcond
    rcases hcond with ⟨h0, hpos⟩
    obtain ⟨i, hi1, hi_lt, hi0⟩ := hzero
    have hi_eq : i = 1 := by by_contra hne; exact hpos i (by omega) hi_lt hi0
    subst hi_eq
    by_cases hk2 : k = 2
    · subst hk2
      have hρ_eq : ρ = [0, 0] := by
        rcases List.length_eq_two.mp hρ_len with ⟨a, b, rfl⟩
        simp at h0 hi0; simp [h0, hi0]
      subst hρ_eq
      refine ⟨[0, 0], ?_, by decide⟩
      simpa [show mdd [0, 0] = 0 by decide] using
        isMinimalInvSeq_replicate_zero_append (ρ := [0, 0]) (by decide) (by decide)
    · exact ⟨palindromePrefix (mdd ρ) ++ (ρ.drop 2).map (· + mdd ρ),
        isMinimalInvSeq_palindromePrefix_append (by omega) hρ h0 hi0
          (fun j hj2 hj_lt ↦ Nat.pos_of_ne_zero (hpos j hj2 hj_lt)),
        by simp [length_palindromePrefix, hρ_len]; omega⟩

/-- Upper-bound `3 * k - 2` construction: if `ρ` is a Cayley permutation of length `k ≥ 1` with
`ρ[0] = k - 1`, then `mdd ρ = k - 1` and `doublePrefix (k - 1) ++ ρ.map (· + (k - 1))` is a
`ρ`-minimal inversion sequence of length `3 * k - 2`. -/
theorem isMinimalInvSeq_head_eq_sub_one {k : ℕ} (hk : 1 ≤ k) {ρ : List ℕ}
    (hρ_len : ρ.length = k) (hρ : IsCayleyPerm ρ) (hhead : ρ[0]'(by omega) = k - 1) :
    mdd ρ = k - 1 ∧
      IsMinimalInvSeq ρ (doublePrefix (k - 1) ++ ρ.map (· + (k - 1))) ∧
      (doublePrefix (k - 1) ++ ρ.map (· + (k - 1))).length = 3 * k - 2 := by
  have hρ_ne : ρ ≠ [] := by intro h; simp [h] at hρ_len; omega
  have hmdd : mdd ρ = k - 1 := le_antisymm
    (by rw [mdd_def, Finset.sup_le_iff]; intro i _
        have := lt_length_of_isCayleyPerm hρ (List.getElem_mem i.2); omega)
    (by have := sub_le_mdd ρ (i := 0) (by omega); omega)
  refine ⟨hmdd, ?_, by simp [hρ_len]; omega⟩
  by_cases hk1 : k = 1
  · subst hk1
    have hρ0 : ρ = [0] := by
      rcases List.length_eq_one_iff.mp hρ_len with ⟨a, rfl⟩
      simp at hhead; simp [hhead]
    subst hρ0
    simpa [doublePrefix_def, show mdd [0] = 0 by decide] using
      isMinimalInvSeq_replicate_zero_append (ρ := [0]) (by decide) (by decide)
  · rw [← hmdd]
    exact isMinimalInvSeq_doublePrefix_append hρ_ne hρ (Or.inl (by omega))

/-- Tightness of the upper bound `3 * k - 2`: for every `k ≥ 1`, the decreasing pattern
`[k - 1, k - 2, ..., 0]` admits a minimal inversion sequence of length `3 * k - 2`. -/
theorem exists_minimalInvSeq_length_three_mul_sub_two (k : ℕ) (hk : 1 ≤ k) :
    ∃ ρ σ : List ℕ, IsCayleyPerm ρ ∧ ρ.length = k ∧
      IsMinimalInvSeq ρ σ ∧ σ.length = 3 * k - 2 := by
  let ρ : List ℕ := List.ofFn fun i : Fin k ↦ k - 1 - i.1
  have hρ_len : ρ.length = k := List.length_ofFn
  have hρ_cp : IsCayleyPerm ρ := (isCayleyPerm_def ρ).mpr fun x hx v hv ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_ofFn] at hi; simp only [ρ, List.getElem_ofFn] at hv
    refine List.mem_iff_getElem.mpr ⟨k - 1 - v, by rw [List.length_ofFn]; omega, ?_⟩
    simp only [ρ, List.getElem_ofFn]; omega
  obtain ⟨_, hmin, hlen⟩ := isMinimalInvSeq_head_eq_sub_one hk hρ_len hρ_cp (by simp [ρ])
  exact ⟨ρ, doublePrefix (k - 1) ++ ρ.map (· + (k - 1)), hρ_cp, hρ_len, hmin, hlen⟩

/-! ### Smallest Pattern Failing `k + 2 * mdd(ρ)`: `[0, 2, 1]` -/

/-- The `[0, 2, 1]`-minimal inversion sequences are exactly `[0, 0, 2, 1]` and `[0, 1, 2, 1]`. -/
theorem minimalInvSeq_021_iff {σ : List ℕ} :
    IsMinimalInvSeq [0, 2, 1] σ ↔ σ = [0, 0, 2, 1] ∨ σ = [0, 1, 2, 1] := by
  have hρ_ne : [0, 2, 1] ≠ [] := by decide
  have hρ_cp : IsCayleyPerm [0, 2, 1] := by decide
  have hmdd : mdd [0, 2, 1] = 1 := by decide
  have h0021 : IsMinimalInvSeq [0, 2, 1] [0, 0, 2, 1] :=
    isMinimalInvSeq_of_length_eq_add_mdd hρ_ne hρ_cp
      ((mem_ipSet_iff).mpr ⟨by decide, by decide, by decide⟩) (by decide)
  have h0121 : IsMinimalInvSeq [0, 2, 1] [0, 1, 2, 1] :=
    isMinimalInvSeq_of_length_eq_add_mdd hρ_ne hρ_cp
      ((mem_ipSet_iff).mpr ⟨by decide, by decide, by decide⟩) (by decide)
  constructor
  · intro hmin
    have hbd := corol_length hρ_ne hρ_cp hmin
    simp only [hmdd, List.length_cons, List.length_nil] at hbd
    have hσ_mem := ((isMinimalInvSeq_def _ _).mp hmin).1
    have hσ_inv := ((mem_ipSet_iff).mp hσ_mem).1
    obtain ⟨r, hr⟩ := (containsPattern_def [0, 2, 1] σ).mp ((mem_ipSet_iff).mp hσ_mem).2.2
    have hsat_ρ : (⟨[0, 2, 1].length - 1 - 1, by decide⟩ : Fin [0, 2, 1].length) ∈
        satPositions [0, 2, 1] := by decide
    have hsp := prop_sat_pattern hρ_ne hρ_cp hσ_inv hmin (l := 1) (by decide) hsat_ρ hr
    have hr1 : (r 1).1 = σ.length - 2 := hsp.2.1 1 (le_refl 1)
    have hr2 : (r 2).1 = σ.length - 1 := hsp.2.1 0 (by omega)
    have hval_sat : σ[σ.length - 2]'(by omega) = σ.length - 2 := by
      have hm := mem_satPositions_iff.mp hsp.2.2
      have hmdd_σ : mdd σ = 0 := (mdd_eq_zero_iff_isInvSeq σ).mpr hσ_inv
      have hidx : σ.length - 1 - 1 = σ.length - 2 := by omega
      simp only [hidx] at hm; omega
    have hlt02 : σ[(r 0).1] < σ[(r 2).1] :=
      ((isPatternOccurrence_def _ _ r).mp hr 0 2).mp (by decide)
    have hlt21 : σ[(r 2).1] < σ[(r 1).1] :=
      ((isPatternOccurrence_def _ _ r).mp hr 2 1).mp (by decide)
    rcases (by omega : σ.length = 4 ∨ σ.length = 5) with h4 | h5
    · rcases List.length_eq_four.mp h4 with ⟨a, b, c, d, rfl⟩
      have ha : a = 0 := Nat.le_zero.mp ((isInvSeq_def _).mp hσ_inv 0 (by simp))
      have hb : b ≤ 1 := (isInvSeq_def _).mp hσ_inv 1 (by simp)
      have hc : c = 2 := by simpa using hval_sat
      have hd_lt : d < 2 := by simp [hr1, hr2, hc] at hlt21; omega
      have hd_pos : 0 < d := by simp [hr2] at hlt02; omega
      have hd : d = 1 := by omega
      subst ha hc hd
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> [left; right] <;> rfl
    · exfalso
      obtain ⟨a, b, c, d, e, rfl⟩ : ∃ a b c d e, σ = [a, b, c, d, e] := by
        match σ, h5 with | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
      have ha : a = 0 := Nat.le_zero.mp ((isInvSeq_def _).mp hσ_inv 0 (by simp))
      have hb : b ≤ 1 := (isInvSeq_def _).mp hσ_inv 1 (by simp)
      have hc : c ≤ 2 := (isInvSeq_def _).mp hσ_inv 2 (by simp)
      have hd : d = 3 := by simpa using hval_sat
      have he_lt : e < 3 := by simp [hr1, hr2, hd] at hlt21; omega
      have he_pos : 0 < e := by simp [hr2] at hlt02; omega
      subst ha hd
      have hnot0021 : ¬ ContainsPattern [0, 0, 2, 1] [0, b, c, 3, e] := fun hp ↦ by
        have := ((isMinimalInvSeq_def _ _).mp hmin).2 [0, 0, 2, 1]
          ((isMinimalInvSeq_def _ _).mp h0021).1 hp; simp at this
      have hnot0121 : ¬ ContainsPattern [0, 1, 2, 1] [0, b, c, 3, e] := fun hp ↦ by
        have := ((isMinimalInvSeq_def _ _).mp hmin).2 [0, 1, 2, 1]
          ((isMinimalInvSeq_def _ _).mp h0121).1 hp; simp at this
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
        rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
        rcases (by omega : e = 1 ∨ e = 2) with rfl | rfl <;>
        first | exact hnot0021 (by decide) | exact hnot0121 (by decide)
  · rintro (rfl | rfl) <;> assumption

/-- Every `[0, 2, 1]`-minimal inversion sequence has length strictly less than
`|[0, 2, 1]| + 2 * mdd [0, 2, 1]`. -/
theorem forall_minimalInvSeq_021_length_lt {σ : List ℕ}
    (hmin : IsMinimalInvSeq [0, 2, 1] σ) :
    σ.length < [0, 2, 1].length + 2 * mdd [0, 2, 1] := by
  have hmdd : mdd [0, 2, 1] = 1 := by decide
  rcases minimalInvSeq_021_iff.mp hmin with rfl | rfl <;> simp [hmdd]

/-- Every nonempty Cayley permutation of length at most `2` attains the upper bound
`ρ.length + 2 * mdd ρ`, confirming that `[0, 2, 1]` has minimal length among patterns failing it. -/
theorem exists_minimalInvSeq_tight_ub_of_length_le_two {ρ : List ℕ} (hρ_ne : ρ ≠ [])
    (hρ : IsCayleyPerm ρ) (hlen : ρ.length ≤ 2) :
    ∃ σ : List ℕ, IsMinimalInvSeq ρ σ ∧ σ.length = ρ.length + 2 * mdd ρ := by
  have hpos : 1 ≤ ρ.length := List.length_pos_of_ne_nil hρ_ne
  rcases (by omega : ρ.length = 1 ∨ ρ.length = 2) with h1 | h2
  · rcases List.length_eq_one_iff.mp h1 with ⟨a, rfl⟩
    have ha : a = 0 := Nat.lt_one_iff.mp (lt_length_of_isCayleyPerm hρ List.mem_cons_self)
    subst ha
    exact ⟨[0], by simpa [show mdd [0] = 0 by decide] using
      isMinimalInvSeq_replicate_zero_append (ρ := [0]) (by decide) (by decide), by decide⟩
  · rcases List.length_eq_two.mp h2 with ⟨a, b, rfl⟩
    have ha : a < 2 := lt_length_of_isCayleyPerm hρ List.mem_cons_self
    have hb : b < 2 := lt_length_of_isCayleyPerm hρ (by simp)
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    · exact ⟨[0, 0], by simpa [show mdd [0, 0] = 0 by decide] using
        isMinimalInvSeq_replicate_zero_append (ρ := [0, 0]) (by decide) (by decide), by decide⟩
    · exact ⟨[0, 1], by simpa [show mdd [0, 1] = 0 by decide] using
        isMinimalInvSeq_replicate_zero_append (ρ := [0, 1]) (by decide) (by decide), by decide⟩
    · exact ⟨[0, 0, 2, 1], minimalInvSeq_10_iff.mpr (Or.inr rfl), by decide⟩
    · exfalso
      have h0 := (isCayleyPerm_def [1, 1]).mp hρ 1 List.mem_cons_self 0 (by decide)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h0; omega

/-! ### Proposition 9: Near-Tightness (`|ρ| + 2 * mdd(ρ) - 2`) -/

/-- Near-optimal length construction when `ρ[1] ≥ 2`, `mdd ρ ≥ 3`, and `ρ[0] = 0` is the unique
zero of `ρ`. -/
private lemma prop_min_max_length_subcase_ge_two {ρ : List ℕ} (hk : 2 ≤ ρ.length)
    (hρ : IsCayleyPerm ρ) (hm3 : 3 ≤ mdd ρ) (h0 : ρ[0]'(by omega) = 0)
    (hpos : ∀ i, 1 ≤ i → (hi : i < ρ.length) → 0 < ρ[i])
    (h1_ge : 2 ≤ ρ[1]'(by omega)) :
    IsMinimalInvSeq ρ (doublePrefix (mdd ρ) ++ (ρ.drop 1).map (· + (mdd ρ - 1))) := by
  have hρ_ne : ρ ≠ [] := by intro h; simp [h] at hk
  set m := mdd ρ
  set τ := doublePrefix m ++ (ρ.drop 1).map (· + (m - 1))
  have hlen_τ : τ.length = 2 * m + ρ.length - 1 := by simp [τ]; omega
  have hget_lt : ∀ {i : ℕ} (hi : i < τ.length), i < 2 * m → τ[i] = i / 2 := by
    intro i hi hlt
    have hlt' : i < (doublePrefix m).length := by simpa using hlt
    simp [τ, List.getElem_append_left hlt']
  have hget_ge : ∀ {i : ℕ} (hi : i < τ.length), (hle : 2 * m ≤ i) →
      τ[i] = ρ[i - 2 * m + 1]'(by omega) + (m - 1) := by
    intro i hi hle
    have hle' : (doublePrefix m).length ≤ i := by simpa using hle
    have hidx : 1 + (i - 2 * m) = i - 2 * m + 1 := by omega
    simp only [τ, List.getElem_append_right hle', length_doublePrefix, List.getElem_map,
      List.getElem_drop, hidx]
  have hτ_inv : IsInvSeq τ := (isInvSeq_def τ).mpr fun i hi ↦ by
    by_cases hlt : i < 2 * m
    · rw [hget_lt hi hlt]; omega
    · rw [hget_ge hi (by omega)]
      have := getElem_le_add_mdd ρ (i := i - 2 * m + 1) (by omega); omega
  have hτ_cp : IsCayleyPerm τ := (isCayleyPerm_def τ).mpr fun x hx v hv ↦ by
    by_cases hvm : v < m
    · exact List.mem_append_left _ ((mem_doublePrefix_iff m v).mpr hvm)
    · rcases List.mem_append.mp hx with hx1 | hx2
      · have := (mem_doublePrefix_iff m x).mp hx1; omega
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx2
        obtain ⟨t, ht_lt, ht_eq⟩ := List.mem_iff_getElem.mp
          ((isCayleyPerm_def ρ).mp hρ y (List.mem_of_mem_drop hy) (v - (m - 1)) (by omega))
        have ht1 : 1 ≤ t := by
          by_contra h; have ht0 : t = 0 := by omega
          simp only [ht0, h0] at ht_eq; omega
        have hdrop : v - (m - 1) ∈ ρ.drop 1 := List.mem_iff_getElem.mpr
          ⟨t - 1, by simp; omega, by simp only [List.getElem_drop,
            show 1 + (t - 1) = t by omega, ht_eq]⟩
        exact List.mem_append_right _ (List.mem_map.mpr ⟨v - (m - 1), hdrop, by omega⟩)
  have hρτ : ContainsPattern ρ τ := by
    let f : Fin ρ.length → Fin τ.length := fun i ↦
      if i.1 = 0 then ⟨0, by omega⟩ else ⟨2 * m + i.1 - 1, by have := i.2; omega⟩
    refine hasPat_of_fn f (fun x y hxy ↦ by
        rw [Fin.lt_def] at hxy ⊢; dsimp [f]; split_ifs <;> simp <;> omega) fun i j ↦ ?_
    have hval : ∀ t : Fin ρ.length,
        τ[(f t).1] = if t.1 = 0 then 0 else ρ[t.1] + (m - 1) := fun t ↦ by
      dsimp [f]
      by_cases ht0 : t.1 = 0
      · simp only [ht0, ↓reduceIte]; rw [hget_lt _ (by omega)]
      · simp only [ht0, ↓reduceIte]
        have hge := hget_ge (i := 2 * m + t.1 - 1) (by have := t.2; omega) (by omega)
        have hidx : 2 * m + t.1 - 1 - 2 * m + 1 = t.1 := by omega
        simpa [hidx] using hge
    rw [hval i, hval j]
    split_ifs with hi hj hj
    · simp [hi, hj]
    · have := hpos j.1 (by omega) j.2; simp [hi, h0]; omega
    · simp [hj, h0]
    · omega
  rw [prop_minimal_characterization hρ_ne hτ_inv hτ_cp hρτ]
  intro r hr
  have hr1_ge : 2 * m ≤ (r ⟨1, by omega⟩).1 := by
    by_contra hlt; rw [Nat.not_le] at hlt
    obtain ⟨p, hp_lt, hp1⟩ := List.mem_iff_getElem.mp
      ((isCayleyPerm_def ρ).mp hρ (ρ[1]'(by omega)) (List.getElem_mem (by omega)) 1 (by omega))
    have hp_ge2 : 2 ≤ p := by
      by_contra h; rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> omega
    have hr1p := strictMono_val_lt r (i := 1) (j := p) (by omega) hp_lt (by omega)
    have hvl : τ[(r ⟨p, hp_lt⟩).1] < τ[(r ⟨1, by omega⟩).1] :=
      ((isPatternOccurrence_def ρ τ r).mp hr ⟨p, hp_lt⟩ ⟨1, by omega⟩).mp (by dsimp; omega)
    have h1v : τ[(r ⟨1, by omega⟩).1] < m := by rw [hget_lt _ hlt]; omega
    have hrp_lt : (r ⟨p, hp_lt⟩).1 < 2 * m := by
      by_contra hge
      have := hget_ge (r ⟨p, hp_lt⟩).2 (by omega)
      have := hpos ((r ⟨p, hp_lt⟩).1 - 2 * m + 1) (by omega) (by have := (r ⟨p, hp_lt⟩).2; omega)
      omega
    rw [hget_lt _ hrp_lt, hget_lt _ hlt] at hvl; omega
  have hr_eq : ∀ j : Fin ρ.length, 1 ≤ j.1 → (r j).1 = j.1 + (2 * m - 1) := fun j hj ↦
    forced_suffix_eq r (a := 1) (d := 2 * m - 1) (by omega) (by omega) (by omega) hj
  refine ⟨fun i hi ↦ ?_, fun v hv hnotv ↦ ?_⟩
  · obtain ⟨s, hs⟩ := satPositions_nonempty hρ_ne
    have hs_eq : ρ[s.1] = s.1 + m := mem_satPositions_iff.mp hs
    have hs1 : 1 ≤ s.1 := by
      by_contra h; have hs0 : s.1 = 0 := by omega
      simp only [hs0, h0] at hs_eq; omega
    refine mem_range_of_forced_sat hρ_ne hρτ r (a := 1) (d := 2 * m - 1) (s := s.1)
      (by have := s.2; omega) hs1 ?_ hr_eq (by omega) hi
    rw [mem_satPositions_iff, (mdd_eq_zero_iff_isInvSeq τ).mpr hτ_inv, add_zero]
    have h := hget_ge (i := s.1 + (2 * m - 1)) (by have := s.2; omega) (by omega)
    have hidx : s.1 + (2 * m - 1) - 2 * m + 1 = s.1 := by omega
    simp only [hidx] at h; dsimp only; omega
  · rcases List.mem_append.mp hv with hv1 | hv2
    · calc 2 ≤ (doublePrefix m).count v :=
          two_le_count_doublePrefix ((mem_doublePrefix_iff m v).mp hv1)
        _ ≤ τ.count v := by rw [List.count_append]; omega
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv2
      obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hy
      rw [List.length_drop] at hj_lt; rw [List.getElem_drop] at hj_eq
      exfalso; apply hnotv ⟨1 + j, by omega⟩
      have hrj := hr_eq ⟨1 + j, by omega⟩ (by dsimp; omega)
      have hge := hget_ge (r ⟨1 + j, by omega⟩).2 (by dsimp at hrj; omega)
      have hidx : 1 + j + (2 * m - 1) - 2 * m + 1 = 1 + j := by omega
      rw [hge]; simp only [hrj, hidx, hj_eq]

/-- Sequence `[0, 0] ++ α ++ β ++ γ` constructed for patterns with `ρ[0] = 0`, `ρ[1] = 1`, and
longest inversion-sequence prefix of length `ℓ`. -/
private def minMaxSeq (ρ : List ℕ) (m ℓ : ℕ) : List ℕ :=
  let α := ρ.take (ℓ - 1)
  let β := List.ofFn fun i : Fin (2 * (m - 2)) ↦ ℓ + 1 + i.1 / 2
  let γ := (ρ.drop (ℓ - 1)).map fun v ↦ if v ≤ ℓ then v else v + (m - 2)
  [0, 0] ++ α ++ β ++ γ

/-- Near-optimal length construction when `ρ[1] = 1`, `mdd ρ ≥ 3`, and `ρ[0] = 0` is the unique
zero of `ρ`. -/
private lemma prop_min_max_length_subcase_eq_one {ρ : List ℕ} {ℓ : ℕ} (hρ : IsCayleyPerm ρ)
    (hm3 : 3 ≤ mdd ρ) (hℓ_ge : 2 ≤ ℓ) (hℓ_lt : ℓ < ρ.length)
    (h0 : ρ[0]'(by omega) = 0) (h1 : ρ[1]'(by omega) = 1)
    (hpref : ∀ i, (hi : i < ℓ) → ρ[i]'(by omega) ≤ i) (hgt : ℓ < ρ[ℓ]'hℓ_lt) :
    IsMinimalInvSeq ρ (minMaxSeq ρ (mdd ρ) ℓ) ∧
      (minMaxSeq ρ (mdd ρ) ℓ).length = ρ.length + 2 * mdd ρ - 2 := by
  have hρ_ne : ρ ≠ [] := by intro h; simp [h] at hℓ_lt
  set m := mdd ρ
  let shift : ℕ → ℕ := fun v ↦ if v ≤ ℓ then v else v + (m - 2)
  have hshift_lt : ∀ u v, u < v ↔ shift u < shift v := fun u v ↦ by
    dsimp [shift]; split_ifs <;> omega
  let α := ρ.take (ℓ - 1)
  let β := List.ofFn fun i : Fin (2 * (m - 2)) ↦ ℓ + 1 + i.1 / 2
  let γ := (ρ.drop (ℓ - 1)).map shift
  set σ := minMaxSeq ρ m ℓ
  have hσ_eq : σ = [0, 0] ++ α ++ β ++ γ := rfl
  have hα_len : α.length = ℓ - 1 := List.length_take_of_le (by omega)
  have hβ_len : β.length = 2 * (m - 2) := List.length_ofFn
  have hγ_len : γ.length = ρ.length - (ℓ - 1) := by simp [γ]
  set b := 2 * m + ℓ - 3
  have hb_eq : ([0, 0] ++ α ++ β).length = b := by simp [hα_len, hβ_len]; omega
  have hσ_len : σ.length = ρ.length + 2 * m - 2 := by
    rw [hσ_eq]; simp [hα_len, hβ_len, hγ_len]; omega
  have hget_01 : ∀ {i : ℕ} (hi : i < σ.length), i < 2 → σ[i] = 0 := by
    intro i hi hlt
    have h1' : i < ([0, 0] ++ α ++ β).length := by omega
    have h2' : i < ([0, 0] ++ α).length := by simp [hα_len]; omega
    have h3' : i < ([0, 0] : List ℕ).length := by simp; omega
    simp only [hσ_eq, List.getElem_append_left h1', List.getElem_append_left h2',
      List.getElem_append_left h3']
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl
  have hget_α : ∀ {i : ℕ} (hi : i < σ.length), (h2 : 2 ≤ i) → (hle : i ≤ ℓ) →
      σ[i] = ρ[i - 2]'(by omega) := by
    intro i hi h2 hle
    have h1' : i < ([0, 0] ++ α ++ β).length := by omega
    have h2' : i < ([0, 0] ++ α).length := by simp [hα_len]; omega
    have h3' : ([0, 0] : List ℕ).length ≤ i := by simpa using h2
    simp only [hσ_eq, List.getElem_append_left h1', List.getElem_append_left h2',
      List.getElem_append_right h3', List.length_cons, List.length_nil, α, List.getElem_take]
  have hget_β : ∀ {i : ℕ} (hi : i < σ.length), ℓ + 1 ≤ i → i < b →
      σ[i] = ℓ + 1 + (i - (ℓ + 1)) / 2 := by
    intro i hi hlo hhi
    have h1' : i < ([0, 0] ++ α ++ β).length := by omega
    have h2' : ([0, 0] ++ α).length ≤ i := by simp [hα_len]; omega
    simp only [hσ_eq, List.getElem_append_left h1', List.getElem_append_right h2',
      List.length_append, List.length_cons, List.length_nil, hα_len, β, List.getElem_ofFn]
    rw [show i - (2 + (ℓ - 1)) = i - (ℓ + 1) by omega]
  have hget_γ : ∀ {i : ℕ} (hi : i < σ.length), (hge : b ≤ i) →
      σ[i] = shift (ρ[i - (2 * m - 2)]'(by omega)) := by
    intro i hi hge
    have hge' : ([0, 0] ++ α ++ β).length ≤ i := by omega
    have hidx : ℓ - 1 + (i - ([0, 0] ++ α ++ β).length) = i - (2 * m - 2) := by omega
    simp only [hσ_eq, List.getElem_append_right hge', γ, List.getElem_map, List.getElem_drop, hidx]
  have hσ_inv : IsInvSeq σ := (isInvSeq_def σ).mpr fun i hi ↦ by
    by_cases h1' : i < 2
    · rw [hget_01 hi h1']; omega
    · by_cases h2' : i ≤ ℓ
      · rw [hget_α hi (by omega) h2']; have := hpref (i - 2) (by omega); omega
      · by_cases h3' : i < b
        · rw [hget_β hi (by omega) h3']; omega
        · rw [hget_γ hi (by omega)]; dsimp [shift]; split_ifs
          · omega
          · have := getElem_le_add_mdd ρ (i := i - (2 * m - 2)) (by omega); omega
  have hcnt_β : ∀ v, ℓ + 1 ≤ v → v ≤ ℓ + m - 2 → 2 ≤ β.count v := fun v hlo hhi ↦
    two_le_count_of_ne (i := 2 * (v - (ℓ + 1))) (j := 2 * (v - (ℓ + 1)) + 1)
      (by rw [hβ_len]; omega) (by rw [hβ_len]; omega) (by omega)
      (by simp only [β, List.getElem_ofFn]; omega) (by simp only [β, List.getElem_ofFn]; omega)
  have hσ_cp : IsCayleyPerm σ := (isCayleyPerm_def σ).mpr fun x hx v hv ↦ by
    by_cases hvℓ : v ≤ ℓ
    · obtain ⟨t, ht_lt, ht_eq⟩ := List.mem_iff_getElem.mp
        ((isCayleyPerm_def ρ).mp hρ (ρ[ℓ]'hℓ_lt) (List.getElem_mem hℓ_lt) v (by omega))
      by_cases ht : t < ℓ - 1
      · rw [hσ_eq]; exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_iff_getElem.mpr
            ⟨t, by omega, by simp [α, List.getElem_take, ht_eq]⟩)))
      · rw [hσ_eq]; exact List.mem_append_right _ (List.mem_map.mpr
          ⟨v, List.mem_iff_getElem.mpr ⟨t - (ℓ - 1), by simp; omega,
            by simp only [List.getElem_drop, show ℓ - 1 + (t - (ℓ - 1)) = t by omega, ht_eq]⟩,
            by simp [shift, hvℓ]⟩)
    · by_cases hvm : v ≤ ℓ + m - 2
      · rw [hσ_eq]
        exact List.mem_append_left _ (List.mem_append_right _
          (List.count_pos_iff.mp (by have := hcnt_β v (by omega) hvm; omega)))
      · have hxγ : x ∈ γ := by
          rw [hσ_eq] at hx
          rcases List.mem_append.mp hx with hx1 | hx2
          · exfalso
            rcases List.mem_append.mp hx1 with hx11 | hxβ
            · rcases List.mem_append.mp hx11 with hx0 | hxα
              · simp at hx0; omega
              · obtain ⟨t, ht_lt, ht_eq⟩ := List.mem_iff_getElem.mp hxα
                rw [hα_len] at ht_lt; simp only [α, List.getElem_take] at ht_eq
                have := hpref t (by omega); omega
            · obtain ⟨t, ht_lt, ht_eq⟩ := List.mem_iff_getElem.mp hxβ
              rw [hβ_len] at ht_lt; simp only [β, List.getElem_ofFn] at ht_eq; omega
          · exact hx2
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hxγ
        have hy_gt : ℓ < y := by by_contra h; simp [shift, Nat.le_of_not_lt h] at hv; omega
        rw [show shift y = y + (m - 2) by simp [shift, Nat.not_le.mpr hy_gt]] at hv
        obtain ⟨t, ht_lt, ht_eq⟩ := List.mem_iff_getElem.mp
          ((isCayleyPerm_def ρ).mp hρ y (List.mem_of_mem_drop hy) (v - (m - 2)) (by omega))
        have ht_ge : ℓ ≤ t := by by_contra h; have := hpref t (by omega); omega
        rw [hσ_eq]; exact List.mem_append_right _ (List.mem_map.mpr
          ⟨v - (m - 2), List.mem_iff_getElem.mpr ⟨t - (ℓ - 1), by simp; omega,
            by simp only [List.getElem_drop, show ℓ - 1 + (t - (ℓ - 1)) = t by omega, ht_eq]⟩,
            by dsimp [shift]; split_ifs <;> omega⟩)
  have hρσ : ContainsPattern ρ σ := by
    let f : Fin ρ.length → Fin σ.length := fun i ↦
      if i.1 < ℓ - 1 then ⟨i.1 + 2, by omega⟩ else ⟨i.1 + (2 * m - 2), by have := i.2; omega⟩
    refine hasPat_of_fn f (fun x y hxy ↦ by
        rw [Fin.lt_def] at hxy ⊢; dsimp [f]; split_ifs <;> simp <;> omega) fun i j ↦ ?_
    have hval : ∀ t : Fin ρ.length, σ[(f t).1] = shift (ρ[t.1]) := fun t ↦ by
      dsimp [f]; split_ifs with ht
      · have hα := hget_α (i := t.1 + 2) (by omega) (by omega) (by omega)
        have hlt := hpref t.1 (by omega)
        simp only [Nat.add_sub_cancel] at hα; rw [hα]; dsimp [shift]; split_ifs <;> omega
      · simpa using hget_γ (i := t.1 + (2 * m - 2)) (by have := t.2; omega) (by omega)
    rw [hval i, hval j]; exact hshift_lt _ _
  refine ⟨?_, hσ_len⟩
  rw [prop_minimal_characterization hρ_ne hσ_inv hσ_cp hρσ]
  intro r hr
  obtain ⟨q, hq_lt, hq_eq⟩ := List.mem_iff_getElem.mp
    ((isCayleyPerm_def ρ).mp hρ (ρ[ℓ]'hℓ_lt) (List.getElem_mem hℓ_lt) ℓ hgt)
  have hq_ge : ℓ + 1 ≤ q := by
    by_contra h; by_cases hqℓ : q = ℓ
    · subst hqℓ; omega
    · have := hpref q (by omega); omega
  have hr1_ge : 3 ≤ (r ⟨1, by omega⟩).1 := by
    have hσ01 : σ[(r ⟨0, by omega⟩).1] < σ[(r ⟨1, by omega⟩).1] :=
      ((isPatternOccurrence_def ρ σ r).mp hr ⟨0, by omega⟩ ⟨1, by omega⟩).mp (by dsimp; omega)
    by_contra hlt
    have hval0 : σ[(r ⟨1, by omega⟩).1] = 0 := by
      rcases (by omega : (r ⟨1, by omega⟩).1 < 2 ∨ (r ⟨1, by omega⟩).1 = 2) with h2 | h2
      · exact hget_01 _ h2
      · have := hget_α (r ⟨1, by omega⟩).2 (by omega) (by omega); simpa [h2, h0] using this
    omega
  have hr_ge_add2 : ∀ j : Fin ρ.length, 1 ≤ j.1 → j.1 + 2 ≤ (r j).1 := fun j hj ↦ by
    have := strictMono_add_le r (a := ⟨1, by omega⟩) (b := j) (by dsimp; omega)
    dsimp at this; omega
  have hr_lm1_ge_b : b ≤ (r ⟨ℓ - 1, by omega⟩).1 := by
    by_contra hlt_b; rw [Nat.not_le] at hlt_b
    have hr_lm1_lo : ℓ + 1 ≤ (r ⟨ℓ - 1, by omega⟩).1 := by
      have := hr_ge_add2 ⟨ℓ - 1, by omega⟩ (by dsimp; omega); dsimp at this; omega
    by_cases hr_l_ge : b ≤ (r ⟨ℓ, hℓ_lt⟩).1
    · have hσ_lm1_gt : ℓ < σ[(r ⟨ℓ - 1, by omega⟩).1] := by rw [hget_β _ hr_lm1_lo hlt_b]; omega
      have hσ_q_gt : ℓ < σ[(r ⟨q, hq_lt⟩).1] := by
        have := ((isPatternOccurrence_def ρ σ r).mp hr ⟨ℓ - 1, by omega⟩ ⟨q, hq_lt⟩).mp
          (by dsimp; have := hpref (ℓ - 1) (by omega); omega)
        omega
      let S₁ : Finset (Fin ρ.length) := Finset.univ.filter fun i ↦ ℓ ≤ ρ[i.1]
      let S₂ : Finset (Fin γ.length) := Finset.univ.filter fun j ↦ ℓ < γ[j.1]
      let S₃ : Finset (Fin ρ.length) := Finset.univ.filter fun i ↦ ℓ < ρ[i.1]
      have hri_b : ∀ i ∈ S₁, b ≤ (r i).1 := fun i hi ↦ by
        have hi_ge : ℓ ≤ ρ[i.1] := (Finset.mem_filter.mp hi).2
        have hi_idx : ℓ ≤ i.1 := by by_contra h; have := hpref i.1 (by omega); omega
        exact le_trans hr_l_ge (Fin.le_def.mp (r.le_iff_le.mpr (Fin.mk_le_mk.mpr hi_idx)))
      have hcard_12 : S₁.card ≤ S₂.card := by
        refine Finset.card_le_card_of_injOn
          (fun i : Fin ρ.length ↦ ⟨(r i).1 - b, by have := (r i).2; omega⟩) (fun i hi ↦ ?_)
          (fun i₁ hi₁ i₂ hi₂ heq ↦ r.injective (Fin.ext (by
            have := hri_b i₁ hi₁; have := hri_b i₂ hi₂
            have := congrArg Fin.val heq; dsimp at this; omega)))
        have hi_ge : ℓ ≤ ρ[i.1] := (Finset.mem_filter.mp hi).2
        have hσi_ge : σ[(r ⟨q, hq_lt⟩).1] ≤ σ[(r i).1] :=
          (isPatternOccurrence_le_iff hr ⟨q, hq_lt⟩ i).mp (by dsimp; omega)
        have hγ_val : γ[(r i).1 - b]'(by have := (r i).2; omega) = σ[(r i).1] := by
          have h1' := hget_γ (r i).2 (hri_b i hi)
          have hidx : ℓ - 1 + ((r i).1 - b) = (r i).1 - (2 * m - 2) := by
            have := hri_b i hi; omega
          simp only [γ, List.getElem_map, List.getElem_drop, hidx]; exact h1'.symm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hγ_val]; omega⟩
      have hcard_23 : S₂.card ≤ S₃.card := by
        refine Finset.card_le_card_of_injOn
          (fun j : Fin γ.length ↦ ⟨ℓ - 1 + j.1, by have := j.2; omega⟩) (fun j hj ↦ ?_)
          (fun _ _ _ _ heq ↦ Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
        have hgtγ : ℓ < γ[j.1] := (Finset.mem_filter.mp hj).2
        simp only [γ, List.getElem_map, List.getElem_drop, shift] at hgtγ
        split_ifs at hgtγ with hle
        · omega
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      have hcard_31 : S₃.card < S₁.card := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, le_of_lt (Finset.mem_filter.mp hi).2⟩, fun heq ↦ by
          have hq1 : (⟨q, hq_lt⟩ : Fin ρ.length) ∈ S₁ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
          rw [← heq] at hq1; have := (Finset.mem_filter.mp hq1).2; dsimp at this; omega⟩)
      omega
    · rw [Nat.not_le] at hr_l_ge
      have hlt_1 := strictMono_val_lt r (i := ℓ - 1) (j := ℓ) (by omega) hℓ_lt (by omega)
      have hlt_2 := strictMono_val_lt r (i := ℓ) (j := q) hℓ_lt hq_lt (by omega)
      have hσ_lo : σ[(r ⟨ℓ - 1, by omega⟩).1] < σ[(r ⟨q, hq_lt⟩).1] :=
        ((isPatternOccurrence_def ρ σ r).mp hr ⟨ℓ - 1, by omega⟩ ⟨q, hq_lt⟩).mp
          (by dsimp; have := hpref (ℓ - 1) (by omega); omega)
      have hσ_hi : σ[(r ⟨q, hq_lt⟩).1] < σ[(r ⟨ℓ, hℓ_lt⟩).1] :=
        ((isPatternOccurrence_def ρ σ r).mp hr ⟨q, hq_lt⟩ ⟨ℓ, hℓ_lt⟩).mp (by dsimp; omega)
      have hβ_lm1 := hget_β (r ⟨ℓ - 1, by omega⟩).2 hr_lm1_lo hlt_b
      have hβ_l := hget_β (r ⟨ℓ, hℓ_lt⟩).2 (by omega) hr_l_ge
      by_cases hq_b : (r ⟨q, hq_lt⟩).1 < b
      · have hβ_q := hget_β (r ⟨q, hq_lt⟩).2 (by omega) hq_b; omega
      · have hγ_q := hget_γ (r ⟨q, hq_lt⟩).2 (by omega)
        dsimp [shift] at hγ_q; split_ifs at hγ_q <;> omega
  have hr_ge_lm1 : ∀ j : Fin ρ.length, ℓ - 1 ≤ j.1 → (r j).1 = j.1 + (2 * m - 2) := fun j hj ↦
    forced_suffix_eq r (a := ℓ - 1) (d := 2 * m - 2) (by omega) (by omega) (by omega) hj
  have hσ_q_val : σ[(r ⟨q, hq_lt⟩).1] = ℓ := by
    have hrq := hr_ge_lm1 ⟨q, hq_lt⟩ (by dsimp; omega)
    have hγ := hget_γ (r ⟨q, hq_lt⟩).2 (by dsimp at hrq; omega)
    rw [hγ]; simp only [show (r ⟨q, hq_lt⟩).1 - (2 * m - 2) = q by dsimp at hrq; omega,
      hq_eq, shift, le_refl, ↓reduceIte]
  have hr_lt_lm1 : ∀ j : Fin ρ.length, j.1 < ℓ - 1 → (r j).1 ≤ ℓ := fun j hj ↦ by
    have hlt_q : σ[(r j).1] < ℓ :=
      calc σ[(r j).1] < σ[(r ⟨q, hq_lt⟩).1] :=
            ((isPatternOccurrence_def ρ σ r).mp hr j ⟨q, hq_lt⟩).mp
              (by dsimp; have := hpref j.1 (by omega); omega)
        _ = ℓ := hσ_q_val
    have hlt_b : (r j).1 < b := by
      have h1 : (r j).1 < (r ⟨ℓ - 1, by omega⟩).1 := r.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr hj)
      have h2 := hr_ge_lm1 ⟨ℓ - 1, by omega⟩ (le_refl _); dsimp at h2; omega
    by_contra hgt_l; have := hget_β (r j).2 (by omega) hlt_b; omega
  have hr_mid : ∀ j : Fin ρ.length, 1 ≤ j.1 → j.1 < ℓ - 1 → (r j).1 = j.1 + 2 :=
    fun j hj1 hj2 ↦ by
      have hlo := hr_ge_add2 j hj1
      have hstep := strictMono_add_le r (a := j) (b := ⟨ℓ - 2, by omega⟩) (by dsimp; omega)
      have hhi := hr_lt_lm1 ⟨ℓ - 2, by omega⟩ (by dsimp; omega); dsimp at hstep; omega
  have h0_val : σ[(r ⟨0, by omega⟩).1] = 0 := by
    have hr0_le : (r ⟨0, by omega⟩).1 ≤ 2 := by
      by_cases hℓ3 : 3 ≤ ℓ
      · have hlt := strictMono_val_lt r (i := 0) (j := 1) (by omega) (by omega) (by omega)
        have hr1 := hr_mid ⟨1, by omega⟩ (le_refl 1) (by dsimp; omega); dsimp at hr1; omega
      · have := hr_lt_lm1 ⟨0, by omega⟩ (by dsimp; omega); omega
    rcases (by omega : (r ⟨0, by omega⟩).1 < 2 ∨ (r ⟨0, by omega⟩).1 = 2) with h2 | h2
    · exact hget_01 _ h2
    · have := hget_α (r ⟨0, by omega⟩).2 (by omega) (by omega); simpa [h2, h0] using this
  refine ⟨fun i hi ↦ ?_, fun v hv hnotv ↦ ?_⟩
  · obtain ⟨s, hs⟩ := satPositions_nonempty hρ_ne
    have hs_eq : ρ[s.1] = s.1 + m := mem_satPositions_iff.mp hs
    have hs_ge : ℓ ≤ s.1 := by by_contra h; have := hpref s.1 (by omega); omega
    refine mem_range_of_forced_sat hρ_ne hρσ r (a := ℓ - 1) (d := 2 * m - 2) (s := s.1)
      (by have := s.2; omega) (by omega) ?_ hr_ge_lm1 (by omega) hi
    rw [mem_satPositions_iff, (mdd_eq_zero_iff_isInvSeq σ).mpr hσ_inv, add_zero]
    have hγ := hget_γ (i := s.1 + (2 * m - 2)) (by have := s.2; omega) (by omega)
    simp only [Nat.add_sub_cancel] at hγ; dsimp only; rw [hγ]; dsimp [shift]; split_ifs <;> omega
  · obtain ⟨t, ht_lt, rfl⟩ := List.mem_iff_getElem.mp hv
    by_cases h1' : t ≤ 2
    · exfalso; apply hnotv ⟨0, by omega⟩; rw [h0_val]
      rcases (by omega : t < 2 ∨ t = 2) with h2 | rfl
      · exact (hget_01 ht_lt h2).symm
      · have := hget_α ht_lt (by omega) (by omega); simpa [h0] using this.symm
    · by_cases h2' : t ≤ ℓ
      · exfalso; apply hnotv ⟨t - 2, by omega⟩
        have hrm := hr_mid ⟨t - 2, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        simp [show (r ⟨t - 2, by omega⟩).1 = t by dsimp at hrm; omega]
      · by_cases h3' : t < b
        · rw [hget_β ht_lt (by omega) h3']
          calc 2 ≤ β.count (ℓ + 1 + (t - (ℓ + 1)) / 2) := hcnt_β _ (by omega) (by omega)
            _ ≤ σ.count (ℓ + 1 + (t - (ℓ + 1)) / 2) := by
              rw [hσ_eq, List.count_append, List.count_append]; omega
        · exfalso; apply hnotv ⟨t - (2 * m - 2), by omega⟩
          have hrj := hr_ge_lm1 ⟨t - (2 * m - 2), by omega⟩ (by dsimp; omega)
          simp [show (r ⟨t - (2 * m - 2), by omega⟩).1 = t by dsimp at hrj; omega]

/-- Near-optimal maximal length: for any nonempty Cayley permutation `ρ`, there exists a
`ρ`-minimal inversion sequence of length at least `ρ.length + 2 * mdd ρ - 2`. -/
theorem prop_min_max_length {ρ : List ℕ} (hρ_ne : ρ ≠ []) (hρ : IsCayleyPerm ρ) :
    ∃ σ : List ℕ, IsMinimalInvSeq ρ σ ∧ ρ.length + 2 * mdd ρ - 2 ≤ σ.length := by
  by_cases hm : mdd ρ ≤ 2
  · obtain ⟨σ, hmin, hlen⟩ := exists_minimalInvSeq_length_add_mdd hρ_ne hρ
    exact ⟨σ, hmin, by omega⟩
  · have hm3 : 3 ≤ mdd ρ := by omega
    obtain ⟨s, hs⟩ := satPositions_nonempty hρ_ne
    have hs_eq := mem_satPositions_iff.mp hs
    have hk_ge : 4 ≤ ρ.length := by
      have := lt_length_of_isCayleyPerm hρ (List.getElem_mem s.2); omega
    by_cases hzero : ∃ i, 1 ≤ i ∧ ∃ hi : i < ρ.length, ρ[i] = 0
    · obtain ⟨σ, hmin, hlen⟩ := prop_tight_ub (by omega) rfl hρ hzero; exact ⟨σ, hmin, by omega⟩
    · push Not at hzero
      obtain ⟨z, hz_lt, hz0⟩ := List.mem_iff_getElem.mp
        ((isCayleyPerm_def ρ).mp hρ ρ[s.1] (List.getElem_mem s.2) 0 (by omega))
      have hz_eq : z = 0 := by by_contra hne; exact hzero z (by omega) hz_lt hz0
      subst hz_eq
      have hpos : ∀ i, 1 ≤ i → (hi : i < ρ.length) → 0 < ρ[i] := fun i hi1 hilt ↦
        Nat.pos_of_ne_zero (hzero i hi1 hilt)
      by_cases h1 : 2 ≤ ρ[1]'(by omega)
      · exact ⟨doublePrefix (mdd ρ) ++ (ρ.drop 1).map (· + (mdd ρ - 1)),
          prop_min_max_length_subcase_ge_two (by omega) hρ hm3 hz0 hpos h1, by simp; omega⟩
      · have h1_eq : ρ[1]'(by omega) = 1 := by have := hpos 1 (le_refl 1) (by omega); omega
        have hbad_ne : (Finset.univ.filter fun i : Fin ρ.length ↦ i.1 < ρ[i.1]).Nonempty :=
          ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
        let ℓFin := (Finset.univ.filter fun i : Fin ρ.length ↦ i.1 < ρ[i.1]).min' hbad_ne
        have hℓ_gt : ℓFin.1 < ρ[ℓFin.1] :=
          (Finset.mem_filter.mp (Finset.min'_mem _ hbad_ne)).2
        have hℓ_ge : 2 ≤ ℓFin.1 := by
          by_contra h; rcases (by omega : ℓFin.1 = 0 ∨ ℓFin.1 = 1) with h' | h' <;>
            simp [h', hz0, h1_eq] at hℓ_gt
        have hpref : ∀ i, (hi : i < ℓFin.1) → ρ[i]'(by omega) ≤ i := fun i hi ↦ by
          by_contra hgt
          have hmem : (⟨i, by omega⟩ : Fin ρ.length) ∈
              Finset.univ.filter fun j : Fin ρ.length ↦ j.1 < ρ[j.1] :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_ge hgt⟩
          have hle : ℓFin.1 ≤ i := Fin.le_def.mp (Finset.min'_le _ ⟨i, by omega⟩ hmem)
          omega
        obtain ⟨hmin, hlen⟩ :=
          prop_min_max_length_subcase_eq_one hρ hm3 hℓ_ge ℓFin.2 hz0 h1_eq hpref hℓ_gt
        exact ⟨minMaxSeq ρ (mdd ρ) ℓFin.1, hmin, by omega⟩

/-- Subtraction-free form of `prop_min_max_length`: every nonempty Cayley permutation `ρ` admits a
`ρ`-minimal inversion sequence `σ` with `ρ.length + 2 * mdd ρ ≤ σ.length + 2`. -/
theorem prop_min_max_length_add {ρ : List ℕ} (hρ_ne : ρ ≠ []) (hρ : IsCayleyPerm ρ) :
    ∃ σ : List ℕ, IsMinimalInvSeq ρ σ ∧ ρ.length + 2 * mdd ρ ≤ σ.length + 2 := by
  obtain ⟨σ, hmin, hlen⟩ := prop_min_max_length hρ_ne hρ
  exact ⟨σ, hmin, by omega⟩

/-- Worked example for `minMaxSeq`: for `ρ = [0, 1, 1, 6, 5, 3, 4, 2]`, `mdd ρ = 3`, `ℓ = 3`, and
the construction yields the `ρ`-minimal inversion sequence `[0, 0, 0, 1, 4, 4, 1, 7, 6, 3, 5, 2]`.
-/
theorem example_01165342_minimal :
    IsMinimalInvSeq [0, 1, 1, 6, 5, 3, 4, 2] [0, 0, 0, 1, 4, 4, 1, 7, 6, 3, 5, 2] := by
  have hm : mdd [0, 1, 1, 6, 5, 3, 4, 2] = 3 := by decide
  have h := (prop_min_max_length_subcase_eq_one (ρ := [0, 1, 1, 6, 5, 3, 4, 2]) (ℓ := 3)
    (by decide) (by omega) (by decide) (by decide) rfl rfl
    (fun i hi ↦ by rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp)
    (by decide)).1
  have heq : minMaxSeq [0, 1, 1, 6, 5, 3, 4, 2] (mdd [0, 1, 1, 6, 5, 3, 4, 2]) 3 =
      [0, 0, 0, 1, 4, 4, 1, 7, 6, 3, 5, 2] := by rw [hm]; decide
  rwa [heq] at h

/-! ### Sharpness of Proposition 9: Pattern `[0, 1, 3, 5, 4, 2]` -/

/-- The maximum diagonal difference of `[0, 1, 3, 5, 4, 2]` is `2`. -/
theorem mdd_013542 : mdd [0, 1, 3, 5, 4, 2] = 2 := by
  decide

/-- `[0, 0, 0, 1, 3, 5, 4, 2]` is a `[0, 1, 3, 5, 4, 2]`-minimal inversion sequence of
length `8`. -/
theorem exists_minimalInvSeq_013542_len_8 :
    IsMinimalInvSeq [0, 1, 3, 5, 4, 2] [0, 0, 0, 1, 3, 5, 4, 2] ∧
      ([0, 0, 0, 1, 3, 5, 4, 2] : List ℕ).length = 8 := by
  refine ⟨?_, rfl⟩
  have h := isMinimalInvSeq_replicate_zero_append
    (ρ := [0, 1, 3, 5, 4, 2]) (by decide) (by decide)
  simpa [mdd_013542] using h

/-- Shared suffix pinning from `prop_sat_pattern` for any occurrence `r` of `[0, 1, 3, 5, 4, 2]`
in a `[0, 1, 3, 5, 4, 2]`-minimal inversion sequence `σ`. -/
private lemma minimalInvSeq_013542_occ_tail {σ : List ℕ}
    (hmin : IsMinimalInvSeq [0, 1, 3, 5, 4, 2] σ)
    {r : Fin 6 ↪o Fin σ.length} (hr : IsPatternOccurrence [0, 1, 3, 5, 4, 2] σ r) :
    (r 3).1 = σ.length - 3 ∧ (r 4).1 = σ.length - 2 ∧ (r 5).1 = σ.length - 1 ∧
      ∃ h8 : 8 ≤ σ.length, σ[σ.length - 3]'(by omega) = σ.length - 3 := by
  let ρ : List ℕ := [0, 1, 3, 5, 4, 2]
  have hbd := corol_length (by decide : ρ ≠ []) (by decide : IsCayleyPerm ρ) hmin
  simp only [ρ, mdd_013542, List.length_cons, List.length_nil] at hbd
  have hσ_inv := ((mem_ipSet_iff).mp ((isMinimalInvSeq_def ρ σ).mp hmin).1).1
  have hsat_ρ : (⟨ρ.length - 1 - 2, by decide⟩ : Fin ρ.length) ∈ satPositions ρ := by decide
  have hsp := prop_sat_pattern (by decide) (by decide) hσ_inv hmin (l := 2) (by decide) hsat_ρ hr
  have hr3 : (r 3).1 = σ.length - 3 := by
    have : (r 3).1 = σ.length - 1 - 2 := hsp.2.1 2 (le_refl 2); omega
  have hr4 : (r 4).1 = σ.length - 2 := by
    have : (r 4).1 = σ.length - 1 - 1 := hsp.2.1 1 (by omega); omega
  have hr5 : (r 5).1 = σ.length - 1 := by
    have : (r 5).1 = σ.length - 1 - 0 := hsp.2.1 0 (by omega); omega
  refine ⟨hr3, hr4, hr5, by omega, ?_⟩
  have hm := mem_satPositions_iff.mp hsp.2.2
  have hmdd_σ : mdd σ = 0 := (mdd_eq_zero_iff_isInvSeq σ).mpr hσ_inv
  simp only [show σ.length - 1 - 2 = σ.length - 3 by omega] at hm; omega

/-- Structural tail properties of every `[0, 1, 3, 5, 4, 2]`-minimal inversion sequence `σ`. -/
private lemma minimalInvSeq_013542_tail {σ : List ℕ}
    (hmin : IsMinimalInvSeq [0, 1, 3, 5, 4, 2] σ) :
    ∃ h8 : 8 ≤ σ.length, σ.length ≤ 10 ∧
      σ[σ.length - 3]'(by omega) = σ.length - 3 ∧
      σ[σ.length - 2]'(by omega) = σ.length - 4 ∧
      2 ≤ σ[σ.length - 1]'(by omega) ∧
      σ[σ.length - 1]'(by omega) + 2 ≤ σ.length - 4 ∧
      (∀ v, v < σ.length - 2 → v ∈ σ) := by
  let ρ : List ℕ := [0, 1, 3, 5, 4, 2]
  have hbd := corol_length (by decide : ρ ≠ []) (by decide : IsCayleyPerm ρ) hmin
  simp only [ρ, mdd_013542, List.length_cons, List.length_nil] at hbd
  have hσ_mem := ((isMinimalInvSeq_def ρ σ).mp hmin).1
  have hσ_inv := ((mem_ipSet_iff).mp hσ_mem).1
  have hσ_cp := ((mem_ipSet_iff).mp hσ_mem).2.1
  have hσ_pat := ((mem_ipSet_iff).mp hσ_mem).2.2
  obtain ⟨r, hr⟩ := (containsPattern_def ρ σ).mp hσ_pat
  obtain ⟨hr3, hr4, hr5, h8, hval3⟩ := minimalInvSeq_013542_occ_tail hmin hr
  have hmem_all : ∀ v, v < σ.length - 2 → v ∈ σ := fun v hv ↦ by
    by_cases hv3 : v = σ.length - 3
    · rw [hv3, ← hval3]; exact List.getElem_mem (by omega)
    · exact (isCayleyPerm_def σ).mp hσ_cp (σ.length - 3)
        (hval3 ▸ List.getElem_mem (by omega)) v (by omega)
  have h01 : σ[(r 0).1] < σ[(r 1).1] := ((isPatternOccurrence_def ρ σ r).mp hr 0 1).mp (by decide)
  have h15 : σ[(r 1).1] < σ[(r 5).1] := ((isPatternOccurrence_def ρ σ r).mp hr 1 5).mp (by decide)
  have h52 : σ[(r 5).1] < σ[(r 2).1] := ((isPatternOccurrence_def ρ σ r).mp hr 5 2).mp (by decide)
  have h24 : σ[(r 2).1] < σ[(r 4).1] := ((isPatternOccurrence_def ρ σ r).mp hr 2 4).mp (by decide)
  have h43 : σ[(r 4).1] < σ[(r 3).1] := ((isPatternOccurrence_def ρ σ r).mp hr 4 3).mp (by decide)
  have hval4 : σ[σ.length - 2]'(by omega) = σ.length - 4 := by
    by_contra hne
    have hlt4 : σ[σ.length - 2]'(by omega) < σ.length - 4 := by
      simp only [hr3, hr4, hval3] at h43; omega
    have hchar := ((prop_minimal_characterization (by decide)
      hσ_inv hσ_cp hσ_pat).mp hmin r hr).2
    have hnot : ∀ j : Fin 6, σ[(r j).1] ≠ σ.length - 4 := fun j ↦ by
      have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by fin_cases j <;> simp
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [hr3, hr4, hval3] at h24 ⊢ <;> omega
    have hcnt := hchar (σ.length - 4) (hmem_all _ (by omega)) hnot
    have hle1 : σ.count (σ.length - 4) ≤ 1 :=
      count_le_one_of_unique (k := σ.length - 4) fun t htv ↦ by
      have := (isInvSeq_def σ).mp hσ_inv t.1 t.2
      have : t.1 ≠ σ.length - 3 := fun h ↦ by simp [h, hval3] at htv; omega
      have : t.1 ≠ σ.length - 2 := fun h ↦ by simp [h] at htv; omega
      have : t.1 ≠ σ.length - 1 := fun h ↦ by
        simp [h] at htv; simp only [hr4, hr5] at h52 h24; omega
      have := t.2; omega
    omega
  refine ⟨h8, by omega, hval3, hval4, ?_, ?_, hmem_all⟩ <;>
    · simp only [hr3, hr4, hr5, hval3, hval4] at h01 h15 h52 h24 h43; omega

/-- Any valid triple `(i, j, k)` before `σ.length - 3` gives an occurrence of `[0, 1, 3, 5, 4, 2]`,
forcing every omitted value `< σ.length - 2` to appear at least twice in `σ`. -/
private lemma minimalInvSeq_013542_triple_count {σ : List ℕ}
    (hmin : IsMinimalInvSeq [0, 1, 3, 5, 4, 2] σ) (h8 : 8 ≤ σ.length)
    (hval3 : σ[σ.length - 3]'(by omega) = σ.length - 3)
    (hval4 : σ[σ.length - 2]'(by omega) = σ.length - 4)
    (hmem_all : ∀ v, v < σ.length - 2 → v ∈ σ)
    {i j k : ℕ} (hi : i < σ.length - 3) (hj : j < σ.length - 3) (hk : k < σ.length - 3)
    (hij : i < j) (hjk : j < k)
    (hvi : σ[i]'(by omega) < σ[j]'(by omega))
    (hvj : σ[j]'(by omega) < σ[σ.length - 1]'(by omega))
    (hvk1 : σ[σ.length - 1]'(by omega) < σ[k]'(by omega))
    (hvk2 : σ[k]'(by omega) < σ.length - 4)
    {v : ℕ} (hv : v < σ.length - 2)
    (hni : v ≠ σ[i]'(by omega)) (hnj : v ≠ σ[j]'(by omega)) (hnk : v ≠ σ[k]'(by omega))
    (hn3 : v ≠ σ.length - 3) (hn4 : v ≠ σ.length - 4)
    (hn5 : v ≠ σ[σ.length - 1]'(by omega)) :
    2 ≤ σ.count v := by
  let ρ : List ℕ := [0, 1, 3, 5, 4, 2]
  have hσ_mem := ((isMinimalInvSeq_def ρ σ).mp hmin).1
  have hchar := (prop_minimal_characterization (by decide)
    ((mem_ipSet_iff).mp hσ_mem).1 ((mem_ipSet_iff).mp hσ_mem).2.1
    ((mem_ipSet_iff).mp hσ_mem).2.2).mp hmin
  let idx : Fin 6 → ℕ := ![i, j, k, σ.length - 3, σ.length - 2, σ.length - 1]
  let f : Fin 6 → Fin σ.length := fun t ↦ ⟨idx t, by fin_cases t <;> simp [idx] <;> omega⟩
  let emb : Fin 6 ↪o Fin σ.length := OrderEmbedding.ofStrictMono f (fun x y hxy ↦ by
    rw [Fin.lt_def] at hxy ⊢; fin_cases x <;> fin_cases y <;> simp [f, idx] at hxy ⊢ <;> omega)
  have hval : ∀ t : Fin 6, σ[(emb t).1] = ![σ[i]'(by omega), σ[j]'(by omega), σ[k]'(by omega),
      σ.length - 3, σ.length - 4, σ[σ.length - 1]'(by omega)] t := fun t ↦ by
    change σ[(f t).1] = _; fin_cases t <;> simp [f, idx, hval3, hval4]
  have hemb : IsPatternOccurrence ρ σ emb := (isPatternOccurrence_def ρ σ emb).mpr fun x y ↦ by
    rw [hval x, hval y]; fin_cases x <;> fin_cases y <;> simp [ρ] <;> omega
  refine (hchar emb hemb).2 v (hmem_all v hv) fun t ↦ ?_
  rw [hval t]; fin_cases t <;> simp <;> omega

/-- Sharpness of the `|ρ| + 2 * mdd ρ - 2` lower bound on maximal length: every
`[0, 1, 3, 5, 4, 2]`-minimal inversion sequence has length `8` (so the bound cannot be improved
to `|ρ| + 2 * mdd ρ - 1`). -/
theorem minimalInvSeq_013542_length_eq_8 {σ : List ℕ}
    (hmin : IsMinimalInvSeq [0, 1, 3, 5, 4, 2] σ) : σ.length = 8 := by
  let ρ : List ℕ := [0, 1, 3, 5, 4, 2]
  obtain ⟨hge8, hle10, hval3, hval4, ha5_lo, ha5_hi, hmem_all⟩ := minimalInvSeq_013542_tail hmin
  by_contra hne8; have hge9 : 9 ≤ σ.length := by omega
  have hσ_mem := ((isMinimalInvSeq_def ρ σ).mp hmin).1
  have hσ_inv := ((mem_ipSet_iff).mp hσ_mem).1
  have hσ_cp := ((mem_ipSet_iff).mp hσ_mem).2.1
  have hσ_pat := ((mem_ipSet_iff).mp hσ_mem).2.2
  have hchar := (prop_minimal_characterization (by decide)
    hσ_inv hσ_cp hσ_pat).mp hmin
  obtain ⟨r₀, hr₀⟩ := (containsPattern_def ρ σ).mp hσ_pat
  obtain ⟨hr₀3, hr₀4, hr₀5, _, _⟩ := minimalInvSeq_013542_occ_tail hmin hr₀
  have hr₀_01 : (r₀ 0).1 < (r₀ 1).1 := r₀.lt_iff_lt.mpr (by decide)
  have hr₀_12 : (r₀ 1).1 < (r₀ 2).1 := r₀.lt_iff_lt.mpr (by decide)
  have hr₀_23 : (r₀ 2).1 < σ.length - 3 := by
    have : (r₀ 2).1 < (r₀ 3).1 := r₀.lt_iff_lt.mpr (by decide); omega
  have hσ₀_01 : σ[(r₀ 0).1] < σ[(r₀ 1).1] :=
    ((isPatternOccurrence_def ρ σ r₀).mp hr₀ 0 1).mp (by decide)
  have hσ₀_15 : σ[(r₀ 1).1] < σ[σ.length - 1]'(by omega) := by
    simpa [hr₀5] using ((isPatternOccurrence_def ρ σ r₀).mp hr₀ 1 5).mp (by decide)
  have hσ₀_52 : σ[σ.length - 1]'(by omega) < σ[(r₀ 2).1] := by
    simpa [hr₀5] using ((isPatternOccurrence_def ρ σ r₀).mp hr₀ 5 2).mp (by decide)
  have hσ₀_24 : σ[(r₀ 2).1] < σ.length - 4 := by
    rw [← hval4]; simpa [hr₀4] using ((isPatternOccurrence_def ρ σ r₀).mp hr₀ 2 4).mp (by decide)
  let S : Finset (Fin (σ.length - 3)) :=
    Finset.univ.filter fun k ↦ σ[σ.length - 1]'(by omega) < σ[k.1]'(by have := k.2; omega) ∧
      σ[k.1]'(by have := k.2; omega) < σ.length - 4
  have hS_ne : S.Nonempty :=
    ⟨⟨(r₀ 2).1, hr₀_23⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ₀_52, hσ₀_24⟩⟩
  let kStar : Fin (σ.length - 3) := S.max' hS_ne
  have hkStar_mem := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  have hkStar_ge_r2 : (r₀ 2).1 ≤ kStar.1 := Fin.le_def.mp (Finset.le_max' S ⟨(r₀ 2).1, hr₀_23⟩
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ₀_52, hσ₀_24⟩))
  -- Step 1: `σ[kStar] = σ.length - 5` and `σ.length - 5 ≤ kStar`.
  have hkStar_val : σ[kStar.1]'(by have := kStar.2; omega) = σ.length - 5 := by
    by_contra hne5
    have hcnt5 := minimalInvSeq_013542_triple_count hmin hge8 hval3 hval4 hmem_all
      (by omega) (by omega) kStar.2 hr₀_01 (by omega) hσ₀_01 hσ₀_15 hkStar_mem.1 hkStar_mem.2
      (v := σ.length - 5) (by omega) (by omega) (by omega) (Ne.symm hne5)
      (by omega) (by omega) (by omega)
    rw [count_eq_card_filter_fin] at hcnt5
    have hsub : (Finset.univ.filter fun t : Fin σ.length ↦ σ[t.1] = σ.length - 5) ⊆
        {⟨σ.length - 5, by omega⟩, ⟨σ.length - 4, by omega⟩} := fun t ht ↦ by
      have htv : σ[t.1] = σ.length - 5 := (Finset.mem_filter.mp ht).2
      have := (isInvSeq_def σ).mp hσ_inv t.1 t.2
      have : t.1 ≠ σ.length - 3 := fun h ↦ by simp [h, hval3] at htv; omega
      have : t.1 ≠ σ.length - 2 := fun h ↦ by simp [h, hval4] at htv; omega
      have : t.1 ≠ σ.length - 1 := fun h ↦ by simp [h] at htv; omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases (by have := t.2; omega : t.1 = σ.length - 5 ∨ t.1 = σ.length - 4) with h | h
      · exact Or.inl (Fin.ext (by dsimp; exact h))
      · exact Or.inr (Fin.ext (by dsimp; exact h))
    have hcpair : ({⟨σ.length - 5, by omega⟩, ⟨σ.length - 4, by omega⟩} :
        Finset (Fin σ.length)).card = 2 :=
      Finset.card_pair fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    have heq_set := Finset.eq_of_subset_of_card_le hsub (by omega)
    have h4_mem : (⟨σ.length - 4, by omega⟩ : Fin σ.length) ∈
        Finset.univ.filter (fun t : Fin σ.length ↦ σ[t.1] = σ.length - 5) := by rw [heq_set]; simp
    have hσ_n4 : σ[σ.length - 4]'(by omega) = σ.length - 5 := (Finset.mem_filter.mp h4_mem).2
    have hge_n4 : σ.length - 4 ≤ kStar.1 := Fin.le_def.mp (Finset.le_max' S ⟨σ.length - 4, by omega⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩))
    exact hne5 (by simp [show kStar.1 = σ.length - 4 by have := kStar.2; omega, hσ_n4])
  have hkStar_lo : σ.length - 5 ≤ kStar.1 := by
    have := (isInvSeq_def σ).mp hσ_inv kStar.1 (by have := kStar.2; omega); omega
  -- Step 2: Split on `σ[n - 1] + 1 < n - 5` vs `σ[n - 1] = n - 6`.
  by_cases ha5_lt : σ[σ.length - 1]'(by omega) + 1 < σ.length - 5
  · have hcnt6 := minimalInvSeq_013542_triple_count hmin hge8 hval3 hval4 hmem_all
      (by omega) (by omega) kStar.2 hr₀_01 (by omega) hσ₀_01 hσ₀_15 hkStar_mem.1 hkStar_mem.2
      (v := σ.length - 6) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    rw [count_eq_card_filter_fin] at hcnt6
    let F6 : Finset (Fin σ.length) := Finset.univ.filter fun t ↦ σ[t.1] = σ.length - 6
    let T : Finset (Fin σ.length) :=
      {⟨σ.length - 6, by omega⟩, ⟨σ.length - 5, by omega⟩, ⟨σ.length - 4, by omega⟩}
    let kFin : Fin σ.length := ⟨kStar.1, by have := kStar.2; omega⟩
    have hmem_T : ∀ t : Fin σ.length, σ.length - 6 ≤ t.1 → t.1 < σ.length - 3 → t ∈ T :=
      fun t h1 h2 ↦ by
        simp only [T, Finset.mem_insert, Finset.mem_singleton]
        rcases (by omega : t.1 = σ.length - 6 ∨ t.1 = σ.length - 5 ∨ t.1 = σ.length - 4)
          with h | h | h
        · exact Or.inl (Fin.ext (by dsimp; exact h))
        · exact Or.inr (Or.inl (Fin.ext (by dsimp; exact h)))
        · exact Or.inr (Or.inr (Fin.ext (by dsimp; exact h)))
    change 2 ≤ F6.card at hcnt6
    have hF6_sub : F6 ⊆ T.erase kFin := fun t ht ↦ by
      have htv : σ[t.1] = σ.length - 6 := (Finset.mem_filter.mp ht).2
      have := (isInvSeq_def σ).mp hσ_inv t.1 t.2
      have : t.1 ≠ σ.length - 3 := fun h ↦ by simp [h, hval3] at htv; omega
      have : t.1 ≠ σ.length - 2 := fun h ↦ by simp [h, hval4] at htv; omega
      have : t.1 ≠ σ.length - 1 := fun h ↦ by simp [h] at htv; omega
      have htk : t.1 ≠ kStar.1 := fun h ↦ by simp [h, hkStar_val] at htv; omega
      exact Finset.mem_erase.mpr ⟨fun h ↦ htk (congrArg Fin.val h),
        hmem_T t (by omega) (by have := t.2; omega)⟩
    have hT_card : T.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · intro h; have := congrArg Fin.val h; dsimp at this; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
          fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
    have hTe_card : (T.erase kFin).card = 2 := by
      rw [Finset.card_erase_of_mem (hmem_T kFin (by dsimp [kFin]; omega)
        (by dsimp [kFin]; exact kStar.2)), hT_card]
    have hF6_eq : F6 = T.erase kFin := Finset.eq_of_subset_of_card_le hF6_sub (by omega)
    have hσ_n6 : σ[σ.length - 6]'(by omega) = σ.length - 6 := by
      have hm : (⟨σ.length - 6, by omega⟩ : Fin σ.length) ∈ F6 := by
        rw [hF6_eq]; exact Finset.mem_erase.mpr
          ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [kFin] at this; omega, by simp [T]⟩
      exact (Finset.mem_filter.mp hm).2
    have hr1_lt : (r₀ 1).1 < σ.length - 6 := by
      by_contra hge
      by_cases htk : (r₀ 1).1 = kStar.1
      · simp [htk, hkStar_val] at hσ₀_15; omega
      · have hm : r₀ 1 ∈ F6 := by
          rw [hF6_eq]; exact Finset.mem_erase.mpr
            ⟨fun h ↦ htk (congrArg Fin.val h), hmem_T (r₀ 1) (by omega) (by omega)⟩
        have := (Finset.mem_filter.mp hm).2; omega
    have hcnt5 := minimalInvSeq_013542_triple_count hmin hge8 hval3 hval4 hmem_all
      (by omega) (by omega) (by omega : σ.length - 6 < σ.length - 3) hr₀_01 hr1_lt
      hσ₀_01 hσ₀_15 (by rw [hσ_n6]; omega) (by rw [hσ_n6]; omega)
      (v := σ.length - 5) (by omega) (by omega) (by omega) (by rw [hσ_n6]; omega)
      (by omega) (by omega) (by omega)
    have hle1 : σ.count (σ.length - 5) ≤ 1 :=
      count_le_one_of_unique (k := kStar.1) fun t htv ↦ by
      have := (isInvSeq_def σ).mp hσ_inv t.1 t.2
      have : t.1 ≠ σ.length - 3 := fun h ↦ by simp [h, hval3] at htv; omega
      have : t.1 ≠ σ.length - 2 := fun h ↦ by simp [h, hval4] at htv; omega
      have : t.1 ≠ σ.length - 1 := fun h ↦ by simp [h] at htv; omega
      by_contra hne
      have hm : t ∈ F6 := by
        rw [hF6_eq]; exact Finset.mem_erase.mpr
          ⟨fun h ↦ hne (congrArg Fin.val h), hmem_T t (by omega) (by have := t.2; omega)⟩
      have := (Finset.mem_filter.mp hm).2; omega
    omega
  · have ha5_eq : σ[σ.length - 1]'(by omega) = σ.length - 6 := by omega
    have hall_before : ∀ x, x < σ.length - 6 →
        ∃ j, ∃ hj : j < kStar.1, σ[j]'(by have := kStar.2; omega) = x := fun x hx ↦ by
      by_contra hnone; push Not at hnone
      have hnot_r₀ : ∀ t : Fin 6, σ[(r₀ t).1] ≠ x := fun t ↦ by
        fin_cases t
        · exact hnone (r₀ 0).1 (by omega)
        · exact hnone (r₀ 1).1 (by omega)
        · change σ[(r₀ 2).1] ≠ x; omega
        · change σ[(r₀ 3).1] ≠ x; simp [hr₀3, hval3]; omega
        · change σ[(r₀ 4).1] ≠ x; simp [hr₀4, hval4]; omega
        · change σ[(r₀ 5).1] ≠ x; simp [hr₀5, ha5_eq]; omega
      have hcnt_x := (hchar r₀ hr₀).2 x (hmem_all x (by omega)) hnot_r₀
      have hle1 : σ.count x ≤ 1 := count_le_one_of_unique (k := σ.length - 4) fun t htv ↦ by
        have : kStar.1 ≤ t.1 := by by_contra hlt; exact hnone t.1 (by omega) htv
        have : t.1 ≠ kStar.1 := fun h ↦ by simp [h, hkStar_val] at htv; omega
        have : t.1 ≠ σ.length - 3 := fun h ↦ by simp [h, hval3] at htv; omega
        have : t.1 ≠ σ.length - 2 := fun h ↦ by simp [h, hval4] at htv; omega
        have : t.1 ≠ σ.length - 1 := fun h ↦ by simp [h, ha5_eq] at htv; omega
        have := t.2; omega
      omega
    have hex_single : ∃ u, u < σ.length - 6 ∧ σ.count u = 1 := by
      by_contra hall2; push Not at hall2
      have hsum_le : ∑ v ∈ Finset.range (σ.length - 2), σ.count v ≤ σ.length := by
        have heq : ∑ v ∈ Finset.range (σ.length - 2), σ.count v =
            (Finset.univ.filter fun i : Fin σ.length ↦ σ[i.1] < σ.length - 2).card := by
          simp_rw [count_eq_card_filter_fin]
          rw [← Finset.card_biUnion]
          · congr 1; ext i; simp
          · intro u _ v _ huv
            exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ huv (h1.symm.trans h2)
        rw [heq]; exact (Finset.card_le_univ _).trans (by simp)
      let tailSet : Finset ℕ := {σ.length - 6, σ.length - 5, σ.length - 4, σ.length - 3}
      have hsplit : Finset.range (σ.length - 2) = Finset.range (σ.length - 6) ∪ tailSet := by
        ext v; simp only [tailSet, Finset.mem_range, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton]; omega
      have hdisj : Disjoint (Finset.range (σ.length - 6)) tailSet := by
        rw [Finset.disjoint_left]; intro v hv h2
        simp only [Finset.mem_range] at hv
        simp only [tailSet, Finset.mem_insert, Finset.mem_singleton] at h2; omega
      have h1 : 2 * (σ.length - 6) ≤ ∑ v ∈ Finset.range (σ.length - 6), σ.count v :=
        calc 2 * (σ.length - 6) = ∑ _ ∈ Finset.range (σ.length - 6), 2 := by simp [Nat.mul_comm]
          _ ≤ _ := Finset.sum_le_sum fun u hu ↦ by
            have := List.count_pos_iff.mpr (hmem_all u (by have := Finset.mem_range.mp hu; omega))
            have := hall2 u (Finset.mem_range.mp hu); omega
      have h2 : 4 ≤ ∑ v ∈ tailSet, σ.count v := by
        have hc4 : tailSet.card = 4 := by
          simp only [tailSet]
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair] <;>
            simp <;> omega
        calc 4 = ∑ _ ∈ tailSet, 1 := by simp [hc4]
          _ ≤ _ := Finset.sum_le_sum fun v hv ↦ by
            simp only [tailSet, Finset.mem_insert, Finset.mem_singleton] at hv
            exact List.count_pos_iff.mpr (hmem_all v (by omega))
      rw [hsplit, Finset.sum_union hdisj] at hsum_le; omega
    obtain ⟨u, hu_lt, hu_cnt⟩ := hex_single
    have hσ0 : σ[0]'(by omega) = 0 := Nat.le_zero.mp ((isInvSeq_def σ).mp hσ_inv 0 (by omega))
    by_cases hu0 : u = 0
    · subst hu0
      have hσ1 : σ[1]'(by omega) = 1 := by
        have := (isInvSeq_def σ).mp hσ_inv 1 (by omega)
        have hne0 : σ[1]'(by omega) ≠ 0 := fun h10 ↦ by
          have := two_le_count_of_ne (L := σ) (v := 0) (i := 0) (j := 1)
            (by omega) (by omega) (by omega) hσ0 h10; omega
        omega
      obtain ⟨j, hj_lt, hj_val⟩ := hall_before 2 (by omega)
      have hj_gt1 : 1 < j := by
        by_contra h; rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> omega
      have := minimalInvSeq_013542_triple_count hmin hge8 hval3 hval4 hmem_all
        (i := 1) (j := j) (k := kStar.1) (by omega) (by omega) kStar.2 hj_gt1 hj_lt
        (by rw [hσ1, hj_val]; omega) (by rw [hj_val, ha5_eq]; omega) hkStar_mem.1 hkStar_mem.2
        (v := 0) (by omega) (by rw [hσ1]; omega) (by rw [hj_val]; omega)
        (by rw [hkStar_val]; omega) (by omega) (by omega) (by rw [ha5_eq]; omega)
      omega
    · let v : ℕ := if u = 1 then 2 else 1
      have hv_lt : v < σ.length - 6 := by dsimp [v]; split_ifs <;> omega
      have hv_pos : 0 < v := by dsimp [v]; split_ifs <;> omega
      have hv_ne : v ≠ u := by dsimp [v]; split_ifs <;> omega
      obtain ⟨j, hj_lt, hj_val⟩ := hall_before v hv_lt
      have hj_pos : 0 < j := by
        by_contra h
        have hj0 : j = 0 := by omega
        simp only [hj0, hσ0] at hj_val; omega
      have := minimalInvSeq_013542_triple_count hmin hge8 hval3 hval4 hmem_all
        (i := 0) (j := j) (k := kStar.1) (by omega) (by omega) kStar.2 hj_pos hj_lt
        (by rw [hσ0, hj_val]; omega) (by rw [hj_val, ha5_eq]; omega) hkStar_mem.1 hkStar_mem.2
        (v := u) (by omega) (by rw [hσ0]; omega) (by rw [hj_val]; omega)
        (by rw [hkStar_val]; omega) (by omega) (by omega) (by rw [ha5_eq]; omega)
      omega

/-- There are exactly `34` `[0, 1, 3, 5, 4, 2]`-minimal inversion sequences (all of length `8` by
`minimalInvSeq_013542_length_eq_8`). -/
theorem card_minimalInvSeq_013542 :
    {σ : List ℕ | IsMinimalInvSeq [0, 1, 3, 5, 4, 2] σ}.ncard = 34 := by
  classical
  let ρ : List ℕ := [0, 1, 3, 5, 4, 2]
  let P := Fin 2 × Fin 3 × Fin 4 × Fin 5
  let good : P → Bool := fun ⟨b, c, d, e⟩ ↦
    ((b.1 == 1) && (d.1 == 3 || e.1 == 3)) ||
    ((c.1 == 1) && (d.1 == 3 || e.1 == 3)) ||
    ((d.1 == 1) && (e.1 == 3))
  let toList : P → List ℕ := fun ⟨b, c, d, e⟩ ↦ [0, b.1, c.1, d.1, e.1, 5, 4, 2]
  have hcard_good : (Finset.univ.filter fun p : P ↦ good p = true).card = 34 := by decide
  have htoMin : ∀ p : P, good p = true → IsMinimalInvSeq ρ (toList p) := by
    rintro ⟨b, c, d, e⟩ hgp
    have hinv : IsInvSeq (toList ⟨b, c, d, e⟩) := (isInvSeq_def _).mpr fun i hi ↦ by
      simp only [toList, List.length_cons, List.length_nil] at hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [toList] <;> omega
    have h13 : (b.1 = 1 ∧ (d.1 = 3 ∨ e.1 = 3)) ∨ (c.1 = 1 ∧ (d.1 = 3 ∨ e.1 = 3)) ∨
        (d.1 = 1 ∧ e.1 = 3) := by
      simp only [good, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hgp; tauto
    have h1_mem : 1 ∈ toList ⟨b, c, d, e⟩ := by
      simp only [toList, List.mem_cons]; rcases h13 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have h3_mem : 3 ∈ toList ⟨b, c, d, e⟩ := by
      simp only [toList, List.mem_cons]
      rcases h13 with ⟨_, h | h⟩ | ⟨_, h | h⟩ | ⟨_, h⟩ <;> omega
    have hcp : IsCayleyPerm (toList ⟨b, c, d, e⟩) := (isCayleyPerm_def _).mpr fun x hx v hv ↦ by
      have hx5 : x ≤ 5 := by simp [toList] at hx; omega
      rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4) with
        rfl | rfl | rfl | rfl | rfl <;> first | exact h1_mem | exact h3_mem | simp [toList]
    have hpat : ContainsPattern ρ (toList ⟨b, c, d, e⟩) := by
      have hex : ∃ (j k : ℕ) (_ : 0 < j) (_ : j < k) (hk5 : k < 5),
          (toList ⟨b, c, d, e⟩)[j]'(by simp [toList]; omega) = 1 ∧
          (toList ⟨b, c, d, e⟩)[k]'(by simp [toList]; omega) = 3 := by
        rcases h13 with ⟨hb, hd | he⟩ | ⟨hc, hd | he⟩ | ⟨hd, he⟩
        · exact ⟨1, 3, by omega, by omega, by omega, by simp [toList, hb], by simp [toList, hd]⟩
        · exact ⟨1, 4, by omega, by omega, by omega, by simp [toList, hb], by simp [toList, he]⟩
        · exact ⟨2, 3, by omega, by omega, by omega, by simp [toList, hc], by simp [toList, hd]⟩
        · exact ⟨2, 4, by omega, by omega, by omega, by simp [toList, hc], by simp [toList, he]⟩
        · exact ⟨3, 4, by omega, by omega, by omega, by simp [toList, hd], by simp [toList, he]⟩
      obtain ⟨j, k, hj0, hjk, hk5, hvj, hvk⟩ := hex
      let L := toList ⟨b, c, d, e⟩; have hLlen : L.length = 8 := rfl
      let idx : Fin 6 → ℕ := ![0, j, k, 5, 6, 7]
      let f : Fin 6 → Fin L.length :=
        fun t ↦ ⟨idx t, by fin_cases t <;> simp [idx, hLlen] <;> omega⟩
      refine hasPat_of_fn f (fun x y hxy ↦ by
        rw [Fin.lt_def] at hxy ⊢
        fin_cases x <;> fin_cases y <;> simp [f, idx] at hxy ⊢ <;> omega) ?_
      have hval : ∀ t : Fin 6, L[(f t).1] = ![0, 1, 3, 5, 4, 2] t := fun t ↦ by
        fin_cases t <;> simp [f, idx, L, hvj, hvk, toList]
      intro x y; rw [hval x, hval y]; fin_cases x <;> fin_cases y <;> simp [ρ]
    exact isMinimalInvSeq_of_length_eq_add_mdd (by decide) (by decide)
      ((mem_ipSet_iff).mpr ⟨hinv, hcp, hpat⟩) (by simp [toList, ρ, mdd_013542])
  have hset_eq : {σ : List ℕ | IsMinimalInvSeq ρ σ} = toList '' {p : P | good p = true} := by
    ext σ; refine ⟨fun hmin ↦ ?_, by rintro ⟨p, hp, rfl⟩; exact htoMin p hp⟩
    have hlen : σ.length = 8 := minimalInvSeq_013542_length_eq_8 hmin
    have hinv := ((mem_ipSet_iff).mp ((isMinimalInvSeq_def ρ σ).mp hmin).1).1
    have hpat := ((mem_ipSet_iff).mp ((isMinimalInvSeq_def ρ σ).mp hmin).1).2.2
    obtain ⟨_, _, hval3, hval4, ha5_lo, ha5_hi, _⟩ := minimalInvSeq_013542_tail hmin
    have h0 : σ[0]'(by omega) = 0 := Nat.le_zero.mp ((isInvSeq_def _).mp hinv 0 (by omega))
    have hb : σ[1]'(by omega) < 2 := Nat.lt_succ_of_le ((isInvSeq_def _).mp hinv 1 (by omega))
    have hc : σ[2]'(by omega) < 3 := Nat.lt_succ_of_le ((isInvSeq_def _).mp hinv 2 (by omega))
    have hd : σ[3]'(by omega) < 4 := Nat.lt_succ_of_le ((isInvSeq_def _).mp hinv 3 (by omega))
    have he : σ[4]'(by omega) < 5 := Nat.lt_succ_of_le ((isInvSeq_def _).mp hinv 4 (by omega))
    have h5 : σ[5]'(by omega) = 5 := by simpa [hlen] using hval3
    have h6 : σ[6]'(by omega) = 4 := by simpa [hlen] using hval4
    have h7 : σ[7]'(by omega) = 2 := by simp [hlen] at ha5_lo ha5_hi; omega
    refine ⟨(⟨σ[1]'(by omega), hb⟩, ⟨σ[2]'(by omega), hc⟩,
      ⟨σ[3]'(by omega), hd⟩, ⟨σ[4]'(by omega), he⟩), ?_, ?_⟩
    · obtain ⟨r, hr⟩ := (containsPattern_def ρ σ).mp hpat
      obtain ⟨hr3, hr4, hr5, _, _⟩ := minimalInvSeq_013542_occ_tail hmin hr
      have hr3' : (r 3).1 = 5 := by omega
      have hr4' : (r 4).1 = 6 := by omega
      have hr5' : (r 5).1 = 7 := by omega
      have h01 : σ[(r 0).1] < σ[(r 1).1] :=
        ((isPatternOccurrence_def ρ σ r).mp hr 0 1).mp (by decide)
      have h15 : σ[(r 1).1] < 2 := by
        simpa [hr5', h7] using ((isPatternOccurrence_def ρ σ r).mp hr 1 5).mp (by decide)
      have h52 : 2 < σ[(r 2).1] := by
        simpa [hr5', h7] using ((isPatternOccurrence_def ρ σ r).mp hr 5 2).mp (by decide)
      have h24 : σ[(r 2).1] < 4 := by
        simpa [hr4', h6] using ((isPatternOccurrence_def ρ σ r).mp hr 2 4).mp (by decide)
      have hv1 : σ[(r 1).1] = 1 := by omega
      have hv2 : σ[(r 2).1] = 3 := by omega
      have hr1_lt : (r 1).1 < (r 2).1 := r.lt_iff_lt.mpr (by decide)
      have hr2_lt : (r 2).1 < 5 := by
        have : (r 2).1 < (r 3).1 := r.lt_iff_lt.mpr (by decide); omega
      have hr1_ge1 : 1 ≤ (r 1).1 := by have := (isInvSeq_def _).mp hinv (r 1).1 (r 1).2; omega
      have hr2_ge3 : 3 ≤ (r 2).1 := by have := (isInvSeq_def _).mp hinv (r 2).1 (r 2).2; omega
      simp only [Set.mem_ofPred_eq, good, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
      rcases (by omega : (r 1).1 = 1 ∨ (r 1).1 = 2 ∨ (r 1).1 = 3) with h1 | h1 | h1 <;>
        rcases (by omega : (r 2).1 = 3 ∨ (r 2).1 = 4) with h2 | h2 <;>
        simp only [h1, h2] at hv1 hv2 <;> omega
    · refine List.ext_getElem (by simp [toList, hlen]) fun i hi1 _ ↦ ?_
      simp only [toList, List.length_cons, List.length_nil] at hi1
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [toList, h0, h5, h6, h7]
  have hinj : Function.Injective toList := by
    rintro ⟨b₁, c₁, d₁, e₁⟩ ⟨b₂, c₂, d₂, e₂⟩ h
    simp only [toList, List.cons.injEq, and_true, true_and] at h
    rcases h with ⟨hb, hc, hd, he⟩
    exact Prod.ext (Fin.ext hb) (Prod.ext (Fin.ext hc) (Prod.ext (Fin.ext hd) (Fin.ext he)))
  rw [hset_eq, Set.ncard_image_of_injective _ hinj,
    show {p : P | good p = true} = ↑(Finset.univ.filter fun p : P ↦ good p = true) by ext p; simp,
    Set.ncard_coe_finset]
  exact hcard_good

end Papers.arxiv_2602_12130
