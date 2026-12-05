module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kassie Archer, Robert Laudone, "Pattern
   restricted parking functions with limited preferences", arXiv:2610.02489,
   https://arxiv.org/abs/2610.02489. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02489.DoublePatternAdmissible

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

/-!
# Double-Maximum Insertion, Recurrences, and Wilf-Equivalence

Formalization of the double-maximum insertion bijection, refined admissible-position recurrences,
and the Wilf-equivalences $p_n(111,112,122) = p_n(111,112,212) = p_n(111,121,122)$ in
Theorem `\label{thm: 112-122}` (Section 5, `\label{sec:111-double}`) of Kassie Archer and
Robert P. Laudone, *Pattern restricted parking functions with limited preferences*
(`arXiv:2610.02489`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.02489».pAdm_rec`, `Papers.«arxiv-2610.02489».pAdm_diag`: interior and
  diagonal recurrences for $p_{n,k,\ell}$.
- `Papers.«arxiv-2610.02489».pAdm_eq_of_admTriple`,
  `Papers.«arxiv-2610.02489».pAdm_112_212_eq_112_122`,
  `Papers.«arxiv-2610.02489».pAdm_112_212_eq_121_122`: equality of refined counts across the
  three pattern triples.
- `Papers.«arxiv-2610.02489».avoidingCount_112_122_eq_112_212`,
  `Papers.«arxiv-2610.02489».avoidingCount_112_212_eq_121_122`,
  `Papers.«arxiv-2610.02489».avoidingCount_112_122_eq_121_122`: Wilf-equivalences.

## Source correspondence

* `Pattern-restricted-parking-functions.tex`:
  Section 5 (`\label{sec:111-double}`), lines 337–362 (`\label{thm: 112-122}`).
-/

public section

namespace Papers.arxiv_2610_02489

open Combinatorics

/-! ### Double-maximum insertion, recurrences, and Wilf-equivalence -/

section Theorem112_122Rec

private def admOuter (mode : AdmMode) {m : ℕ} (q : Fin (m + 1)) : Fin (m + 2) :=
  match mode with
  | .adj => q.castSucc
  | _ => 0

private lemma admOuter_le_castSucc (mode : AdmMode) {m : ℕ} (q : Fin (m + 1)) :
    (admOuter mode q).1 ≤ q.1 := by cases mode <;> simp [admOuter]

private lemma admOuter_lt_succ (mode : AdmMode) {m : ℕ} (q : Fin (m + 1)) :
    admOuter mode q < q.succ :=
  Fin.lt_def.mpr (by have := admOuter_le_castSucc mode q; simp only [Fin.val_succ]; omega)

private lemma admOuter_succAbove_self (mode : AdmMode) {m : ℕ} (q : Fin (m + 1)) :
    (admOuter mode q).succAbove q = q.succ :=
  Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (admOuter_le_castSucc mode q))

private def admPos (mode : AdmMode) {m : ℕ} (q : Fin (m + 1)) (t : Fin m) : Fin (m + 2) :=
  (admOuter mode q).succAbove (q.succAbove t)

private lemma strictMono_admPos (mode : AdmMode) {m : ℕ} (q : Fin (m + 1)) :
    StrictMono (admPos mode q) :=
  (Fin.strictMono_succAbove _).comp (Fin.strictMono_succAbove _)

private lemma admPos_ne_admOuter (mode : AdmMode) {m : ℕ} (q : Fin (m + 1)) (t : Fin m) :
    admPos mode q t ≠ admOuter mode q := Fin.succAbove_ne _ _

private lemma admPos_ne_succ (mode : AdmMode) {m : ℕ} (q : Fin (m + 1)) (t : Fin m) :
    admPos mode q t ≠ q.succ := fun h ↦
  Fin.succAbove_ne q t
    (Fin.succAbove_right_injective (h.trans (admOuter_succAbove_self mode q).symm))

private lemma admPos_val_lt_succ_iff (mode : AdmMode) {m : ℕ} (q : Fin (m + 1)) (t : Fin m) :
    (admPos mode q t).1 < q.succ.1 ↔ t.1 < q.1 := by
  rw [admPos, ← admOuter_succAbove_self mode q, ← Fin.lt_def,
    (Fin.strictMono_succAbove (admOuter mode q)).lt_iff_lt, Fin.lt_def, succAbove_val_lt_iff]

private lemma exists_admPos_of_ne (mode : AdmMode) {m : ℕ} {q : Fin (m + 1)} {i : Fin (m + 2)}
    (hi1 : i ≠ admOuter mode q) (hi2 : i ≠ q.succ) : ∃ t : Fin m, i = admPos mode q t := by
  obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi1
  obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq fun h ↦
    hi2 ((congrArg _ h).trans (admOuter_succAbove_self mode q))
  exact ⟨t, rfl⟩

private def admPairInsert (mode : AdmMode) {m : ℕ} (q a' : Fin (m + 1)) (y : Fin m → Fin m) :
    Fin (m + 2) → Fin (m + 2) :=
  insertAt (admOuter mode q) (Fin.castSucc a')
    (Fin.castSucc ∘ insertAt q a' (Fin.castSucc ∘ y))

@[simp] private lemma admPairInsert_outer (mode : AdmMode) {m : ℕ} (q a' : Fin (m + 1))
    (y : Fin m → Fin m) : admPairInsert mode q a' y (admOuter mode q) = Fin.castSucc a' :=
  insertAt_apply_same _ _ _

@[simp] private lemma admPairInsert_succ (mode : AdmMode) {m : ℕ} (q a' : Fin (m + 1))
    (y : Fin m → Fin m) : admPairInsert mode q a' y q.succ = Fin.castSucc a' := by
  rw [admPairInsert, ← admOuter_succAbove_self mode q, insertAt_apply_succAbove,
    Function.comp_apply, insertAt_apply_same]

@[simp] private lemma admPairInsert_pos (mode : AdmMode) {m : ℕ} (q a' : Fin (m + 1))
    (y : Fin m → Fin m) (t : Fin m) :
    admPairInsert mode q a' y (admPos mode q t) = Fin.castSucc (Fin.castSucc (y t)) := by
  simp only [admPairInsert, admPos, insertAt_apply_succAbove, Function.comp_apply]

private lemma admPairInsert_lt_of_pos (mode : AdmMode) {m : ℕ} {q a' : Fin (m + 1)}
    {y : Fin m → Fin m} (hy : ∀ t, Fin.castSucc (y t) < a') (t : Fin m) :
    admPairInsert mode q a' y (admPos mode q t) < Fin.castSucc a' := by
  simpa only [admPairInsert_pos] using Fin.castSucc_lt_castSucc_iff.mpr (hy t)

private lemma admPairInsert_eq_a_iff (mode : AdmMode) {m : ℕ} {q a' : Fin (m + 1)}
    {y : Fin m → Fin m} (hy : ∀ t, Fin.castSucc (y t) < a') (i : Fin (m + 2)) :
    admPairInsert mode q a' y i = Fin.castSucc a' ↔ i = admOuter mode q ∨ i = q.succ := by
  by_cases h1 : i = admOuter mode q
  · subst h1; simp
  · by_cases h2 : i = q.succ
    · subst h2; simp [h1]
    · obtain ⟨t, rfl⟩ := exists_admPos_of_ne mode h1 h2
      rw [admPairInsert_pos]; simp only [h1, h2, or_self, iff_false]
      exact (Fin.castSucc_lt_castSucc_iff.mpr (hy t)).ne

private lemma admPairInsert_eq_of_lt (mode : AdmMode) {m : ℕ} {q a' : Fin (m + 1)}
    {y : Fin m → Fin m} (hy : ∀ t, Fin.castSucc (y t) < a') {i j : Fin (m + 2)} (hij : i < j)
    (heq : admPairInsert mode q a' y i = admPairInsert mode q a' y j) :
    (i = admOuter mode q ∧ j = q.succ) ∨
      ∃ t₁ t₂ : Fin m, t₁ < t₂ ∧ i = admPos mode q t₁ ∧ j = admPos mode q t₂ ∧ y t₁ = y t₂ := by
  by_cases hi1 : i = admOuter mode q ∨ i = q.succ
  · have hj1 := (admPairInsert_eq_a_iff mode hy j).mp
      (heq.symm.trans ((admPairInsert_eq_a_iff mode hy i).mpr hi1))
    rcases hi1 with rfl | rfl <;> rcases hj1 with rfl | rfl
    · exact absurd rfl hij.ne
    · exact Or.inl ⟨rfl, rfl⟩
    · exact absurd (lt_trans hij (admOuter_lt_succ mode q)) (lt_irrefl _)
    · exact absurd rfl hij.ne
  · push Not at hi1; obtain ⟨t₁, rfl⟩ := exists_admPos_of_ne mode hi1.1 hi1.2
    have hj1 : ¬ (j = admOuter mode q ∨ j = q.succ) := fun hj ↦
      (admPairInsert_lt_of_pos mode hy t₁).ne
        (heq.trans ((admPairInsert_eq_a_iff mode hy j).mpr hj))
    push Not at hj1; obtain ⟨t₂, rfl⟩ := exists_admPos_of_ne mode hj1.1 hj1.2
    simp only [admPairInsert_pos, Fin.castSucc_inj] at heq
    exact Or.inr ⟨t₁, t₂, (strictMono_admPos mode q).lt_iff_lt.mp hij, rfl, rfl, heq⟩

private lemma admPairInsert_inj (mode : AdmMode) {m : ℕ} {q₁ q₂ a' : Fin (m + 1)}
    {y₁ y₂ : Fin m → Fin m} (hy₁ : ∀ t, Fin.castSucc (y₁ t) < a')
    (hy₂ : ∀ t, Fin.castSucc (y₂ t) < a')
    (heq : admPairInsert mode q₁ a' y₁ = admPairInsert mode q₂ a' y₂) : q₁ = q₂ ∧ y₁ = y₂ := by
  have h1 := (admPairInsert_eq_a_iff mode hy₂ q₁.succ).mp (by rw [← heq, admPairInsert_succ])
  have h2 := (admPairInsert_eq_a_iff mode hy₁ q₂.succ).mp (by rw [heq, admPairInsert_succ])
  have hsucc : q₁.succ = q₂.succ := by
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · exact absurd (lt_trans (h1 ▸ admOuter_lt_succ mode q₁) (h2 ▸ admOuter_lt_succ mode q₂))
          (lt_irrefl _)
      · exact h2.symm
    · exact h1
  obtain rfl : q₁ = q₂ := Fin.succ_injective _ hsucc
  refine ⟨rfl, funext fun t ↦ Fin.castSucc_injective _ (Fin.castSucc_injective _ ?_)⟩
  simpa only [admPairInsert_pos] using congrFun heq (admPos mode q₁ t)

private lemma isPF_admPairInsert (mode : AdmMode) {m : ℕ} (q a' : Fin (m + 1))
    {y : Fin m → Fin m} (hy : IsParkingFunction y) (hle : ∀ t, Fin.castSucc (y t) ≤ a') :
    IsParkingFunction (admPairInsert mode q a' y) := by
  refine isPF_insertAt_le (admOuter mode q) (Fin.castSucc a') (isPF_insertAt_le q a' hy hle) ?_
  intro r; by_cases hr : r = q
  · subst hr; simp
  · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hr
    simpa [insertAt_apply_succAbove] using Fin.castSucc_le_castSucc_iff.mpr (hle t)

private lemma isPF_of_admPairInsert (mode : AdmMode) {m : ℕ} (q a' : Fin (m + 1))
    {x : Fin (m + 2) → Fin (m + 2)} (hx : IsParkingFunction x)
    (hx1 : x (admOuter mode q) = Fin.castSucc a') (hx2 : x q.succ = Fin.castSucc a')
    (hlt : ∀ t : Fin m, x (admPos mode q t) < Fin.castSucc a') :
    ∃ y : Fin m → Fin m, IsParkingFunction y ∧ x = admPairInsert mode q a' y := by
  have hle_all : ∀ i, x i ≤ Fin.castSucc a' := fun i ↦ by
    by_cases h1 : i = admOuter mode q
    · subst h1; exact hx1.le
    · by_cases h2 : i = q.succ
      · subst h2; exact hx2.le
      · obtain ⟨t, rfl⟩ := exists_admPos_of_ne mode h1 h2; exact (hlt t).le
  have hlt_m1 : ∀ r : Fin (m + 1), (x ((admOuter mode q).succAbove r)).1 < m + 1 := fun r ↦
    lt_of_le_of_lt (Fin.le_def.mp (hle_all _)) a'.isLt
  have hz := isPF_of_insertAt (admOuter mode q) (Fin.castSucc a') hx hx1
    (fun r ↦ hle_all _) hlt_m1
  let z : Fin (m + 1) → Fin (m + 1) := fun r ↦ ⟨(x ((admOuter mode q).succAbove r)).1, hlt_m1 r⟩
  have hzq : z q = a' := Fin.ext (by
    change (x ((admOuter mode q).succAbove q)).1 = a'.1; rw [admOuter_succAbove_self, hx2]; rfl)
  have hlt_z : ∀ t : Fin m, z (q.succAbove t) < a' := fun t ↦
    Fin.lt_def.mpr (Fin.lt_def.mp (hlt t))
  have hlt_m : ∀ t : Fin m, (z (q.succAbove t)).1 < m := fun t ↦
    lt_of_lt_of_le (Fin.lt_def.mp (hlt_z t)) (Nat.le_of_lt_succ a'.isLt)
  let y : Fin m → Fin m := fun t ↦ ⟨(z (q.succAbove t)).1, hlt_m t⟩
  refine ⟨y, isPF_of_insertAt q a' hz hzq (fun t ↦ (hlt_z t).le) hlt_m, funext fun i ↦ ?_⟩
  by_cases h1 : i = admOuter mode q
  · subst h1; rw [admPairInsert_outer, hx1]
  · by_cases h2 : i = q.succ
    · subst h2; rw [admPairInsert_succ, hx2]
    · obtain ⟨t, rfl⟩ := exists_admPos_of_ne mode h1 h2; rw [admPairInsert_pos]; exact Fin.ext rfl

private lemma card_val_max_le_one_of_eq {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (_hmax : maxEntry x = n) :
    (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) = n - 1).card ≤ 1 := by
  by_cases hn : n ≤ 1
  · exact le_trans (Finset.card_le_univ _) (by simpa [Fintype.card_fin] using hn)
  · let F := Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) = n - 1
    let j₀ : Fin n := ⟨n - 2, by omega⟩
    have hsub : (Finset.univ.filter fun i : Fin n ↦ x i ≤ j₀) ⊆ Fᶜ := fun i hi ↦ by
      rw [Finset.mem_compl, Finset.mem_filter]
      have hle := Fin.le_def.mp (Finset.mem_filter.mp hi).2; dsimp [j₀] at hle
      intro ⟨_, heq⟩; omega
    have hcard := Finset.card_le_card hsub; rw [Finset.card_compl, Fintype.card_fin] at hcard
    have hpf := isParkingFunction_iff.mp hx j₀
    change (n - 2) + 1 ≤ (Finset.univ.filter fun i : Fin n ↦ x i ≤ j₀).card at hpf
    dsimp only [F] at hcard; omega

private lemma extract_pair_adm (mode : AdmMode) {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m + 1)
    {x : Fin (m + 2) → Fin (m + 2)} (hx : x ∈ avoidingParkingFunctions (m + 2) (admTriple mode))
    (hmax : maxEntry x = k)
    (hcard : (Finset.univ.filter fun i : Fin (m + 2) ↦ (x i : ℕ) = k - 1).card = 2) :
    ∃ q : Fin (m + 1), ∃ y : Fin m → Fin m,
      IsParkingFunction y ∧ maxEntry y < k ∧ x = admPairInsert mode q ⟨k - 1, by omega⟩ y := by
  rw [mem_avoidingParkingFunctions] at hx; rcases hx with ⟨hpf, hav⟩
  let a' : Fin (m + 1) := ⟨k - 1, by omega⟩
  let F := Finset.univ.filter fun i : Fin (m + 2) ↦ (x i : ℕ) = k - 1
  let e := F.orderIsoOfFin hcard; let p₁ := (e 0).1; let p₂ := (e 1).1
  have hp12 : p₁ < p₂ := e.strictMono (by decide : (0 : Fin 2) < 1)
  have hx1 : x p₁ = Fin.castSucc a' := Fin.ext (Finset.mem_filter.mp (e 0).2).2
  have hx2 : x p₂ = Fin.castSucc a' := Fin.ext (Finset.mem_filter.mp (e 1).2).2
  have hF_mem : ∀ i ∈ F, i = p₁ ∨ i = p₂ := fun i hi ↦ by
    obtain ⟨r, hr⟩ : ∃ r : Fin 2, e r = ⟨i, hi⟩ := ⟨e.symm ⟨i, hi⟩, e.apply_symm_apply _⟩
    have hri := congrArg Subtype.val hr
    fin_cases r <;> [exact Or.inl hri.symm; exact Or.inr hri.symm]
  have hm := ((maxEntry_eq_iff (Nat.succ_pos _) x k).mp hmax).2
  have hlt_ne : ∀ i : Fin (m + 2), i ≠ p₁ → i ≠ p₂ → x i < Fin.castSucc a' := fun i hi1 hi2 ↦ by
    have hnot : i ∉ F := fun hi ↦ (hF_mem i hi).elim hi1 hi2
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    have := hm i; exact Fin.lt_def.mpr (by dsimp [a']; omega)
  have hpair : ∃ q : Fin (m + 1), admOuter mode q = p₁ ∧ q.succ = p₂ := by
    cases mode with
    | adj =>
      have h212 := (avoids_pat212_iff x).mp (hav pat212 (by simp))
      have hcon : p₂.1 = p₁.1 + 1 := by
        by_contra hne; have hp12v := Fin.lt_def.mp hp12
        let j : Fin (m + 2) := ⟨p₁.1 + 1, by omega⟩
        exact not_le_of_gt (hx1 ▸ hlt_ne j (Fin.ne_of_val_ne (by dsimp [j]; omega))
          (Fin.ne_of_val_ne (by dsimp [j]; omega))) (h212 p₁ j p₂
            (Fin.lt_def.mpr (by dsimp [j]; omega)) (Fin.lt_def.mpr (by dsimp [j]; omega))
            (hx1.trans hx2.symm))
      exact ⟨⟨p₁.1, by omega⟩, Fin.ext rfl, Fin.ext hcon.symm⟩
    | ends112 | ends121 =>
      have h122 := (avoids_pat122_iff x).mp (hav pat122 (by simp))
      have hp10 : p₁ = 0 := by
        by_contra hne
        exact not_le_of_gt (hx1 ▸ hlt_ne 0 (Ne.symm hne)
          (lt_of_le_of_lt (Fin.zero_le _) hp12).ne) (h122 0 p₁ p₂
            (Fin.pos_of_ne_zero hne) hp12 (hx1.trans hx2.symm))
      have hp12v := Fin.lt_def.mp hp12
      exact ⟨⟨p₂.1 - 1, by omega⟩, Fin.ext (by simp [admOuter, hp10]), Fin.ext (by simp; omega)⟩
  obtain ⟨q, hq1, hq2⟩ := hpair
  obtain ⟨y, hy_pf, hxeq⟩ := isPF_of_admPairInsert mode q a' hpf (hq1 ▸ hx1) (hq2 ▸ hx2)
    fun t ↦ hlt_ne _ (hq1 ▸ admPos_ne_admOuter mode q t) (hq2 ▸ admPos_ne_succ mode q t)
  have hy_max : maxEntry y < k := (maxEntry_lt_iff_forall hk1 y).mpr fun t ↦ by
    have h1 := Fin.lt_def.mp (hlt_ne (admPos mode q t) (hq1 ▸ admPos_ne_admOuter mode q t)
      (hq2 ▸ admPos_ne_succ mode q t))
    rw [hxeq, admPairInsert_pos] at h1; dsimp [a'] at h1; omega
  exact ⟨q, y, hy_pf, hy_max, hxeq⟩

private lemma avoids_admTriple_admPairInsert (mode : AdmMode) {m : ℕ} (q a' : Fin (m + 1))
    (y : Fin m → Fin m) (hy : ∀ t, Fin.castSucc (y t) < a') :
    (∀ τ ∈ admTriple mode, AvoidsList (admPairInsert mode q a' y) τ) ↔
      (∀ τ ∈ admTriple mode, AvoidsList y τ) ∧ IsAdmissiblePos (admTriple mode) y q := by
  refine avoids_admTriple_of_ins mode (admPos mode q) (strictMono_admPos mode q)
    {admOuter mode q, q.succ} q.succ (admPairInsert mode q a' y) y
    (fun t ↦ Fin.castSucc (Fin.castSucc (y t))) (Fin.castSucc a') Finset.card_le_two
    (fun i ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h t ht ↦ h.elim (fun h1 ↦ admPos_ne_admOuter mode q t (h1 ▸ ht.symm))
          (fun h2 ↦ admPos_ne_succ mode q t (h2 ▸ ht.symm)),
        fun h ↦ by_contra fun hne ↦ by
          push Not at hne; obtain ⟨t, ht⟩ := exists_admPos_of_ne mode hne.1 hne.2
          exact h t ht⟩)
    (fun i hi ↦ by
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact admPairInsert_outer mode q a' y
      · rw [Finset.mem_singleton.mp hi]; exact admPairInsert_succ mode q a' y)
    (admPairInsert_pos mode q a' y)
    (fun _ _ ↦ Fin.castSucc_lt_castSucc_iff.trans Fin.castSucc_lt_castSucc_iff)
    (fun _ _ ↦ Fin.castSucc_inj.trans Fin.castSucc_inj)
    (fun t ↦ Fin.castSucc_lt_castSucc_iff.mpr (hy t))
    q (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    (fun i hi ↦ by
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact (admOuter_lt_succ mode q).le
      · exact (Finset.mem_singleton.mp hi).le)
    (admPos_val_lt_succ_iff mode q)
    (fun hm i j k hij hjk hi hk ↦ by
      subst hm; simp only [Finset.mem_insert, Finset.mem_singleton, admOuter] at hi hk
      have h1 := Fin.lt_def.mp hij; have h2 := Fin.lt_def.mp hjk
      rcases hi with rfl | rfl <;> rcases hk with rfl | rfl <;>
        simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2 <;> omega)
    (fun hm i j k hij hjk hj hk ↦ by
      have ho : admOuter mode q = 0 := by cases mode <;> [exact absurd rfl hm; rfl; rfl]
      simp only [Finset.mem_insert, Finset.mem_singleton, ho] at hj hk
      rcases hj with rfl | rfl <;> rcases hk with rfl | rfl
      · exact hjk.ne rfl
      · exact Fin.not_lt_zero _ hij
      · exact Fin.not_lt_zero _ hjk
      · exact hjk.ne rfl)
    (fun hm ↦ by
      subst hm; refine ⟨fun i j k hij hjk hi hk hj ↦ ?_, fun i j hij hj ↦ ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, admOuter] at hi hk hj
        rcases hi with rfl | rfl <;> rcases hk with rfl | rfl
        · exact (lt_trans hij hjk).ne rfl
        · rcases hj with rfl | rfl
          · exact Fin.not_lt_zero _ hij
          · exact hjk.ne rfl
        · exact Fin.not_lt_zero _ (lt_trans hij hjk)
        · exact (lt_trans hij hjk).ne rfl
      · simp only [Finset.mem_insert, Finset.mem_singleton, admOuter] at hj
        rcases hj with rfl | rfl
        · exact absurd hij (Fin.not_lt_zero _)
        · rfl)

private lemma admissiblePosCount_admPairInsert_ne (mode : AdmMode) (hm : mode ≠ .ends121)
    {m : ℕ} {q a' : Fin (m + 1)} {y : Fin m → Fin m} (hy : ∀ t, Fin.castSucc (y t) < a')
    (hadm : IsAdmissiblePos (admTriple mode) y q) :
    admissiblePosCount (admTriple mode) (admPairInsert mode q a' y) = q.1 + 2 := by
  classical
  have hadm' := (isAdmissiblePos_admTriple_ne_iff hm y q).mp hadm
  have hiff : ∀ r : Fin (m + 3),
      IsAdmissiblePos (admTriple mode) (admPairInsert mode q a' y) r ↔ r.1 < q.1 + 2 := fun r ↦ by
    rw [isAdmissiblePos_admTriple_ne_iff hm]
    constructor
    · intro hr; by_contra hge
      have h1 := admOuter_lt_succ mode q
      have hlt2 : q.succ.1 < r.1 := by simp only [Fin.val_succ]; omega
      exact h1.ne (hr (admOuter mode q) q.succ (lt_trans (Fin.lt_def.mp h1) hlt2) hlt2 (by simp))
    · intro hr i j hi hj heq; by_contra hne
      wlog hij : i < j generalizing i j
      · exact this j i hj hi heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hij) (Ne.symm hne))
      rcases admPairInsert_eq_of_lt mode hy hij heq with
        ⟨_, rfl⟩ | ⟨t₁, t₂, h12, rfl, rfl, heq'⟩
      · simp only [Fin.val_succ] at hj; omega
      · have ht2 := (admPos_val_lt_succ_iff mode q t₂).mp (by simp only [Fin.val_succ]; omega)
        exact h12.ne (hadm' t₁ t₂ (lt_trans h12 ht2) ht2 heq')
  rw [admissiblePosCount_eq_card]
  have heq : (Finset.univ.filter fun r : Fin (m + 3) ↦
      IsAdmissiblePos (admTriple mode) (admPairInsert mode q a' y) r) =
      Finset.univ.filter fun r : Fin (m + 3) ↦ r.1 < q.1 + 2 := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff r]
  rw [heq, card_filter_lt (by omega)]

private lemma card_filter_ge_orderIsoOfFin {N : ℕ} (S : Finset (Fin N)) (i : Fin S.card) :
    (S.filter ((S.orderIsoOfFin rfl i).1 ≤ ·)).card = S.card - i.1 := by
  let e := S.orderIsoOfFin rfl
  trans (Finset.univ.filter fun j : Fin S.card ↦ i ≤ j).card
  · refine (Finset.card_bij (fun j _ ↦ (e j).1) (fun j hj ↦ ?_)
      (fun _ _ _ _ h ↦ e.injective (Subtype.ext h)) (fun b hb ↦ ?_)).symm
    · rw [Finset.mem_filter] at hj ⊢
      exact ⟨(e j).2, Subtype.coe_le_coe.mpr (e.map_rel_iff.mpr hj.2)⟩
    · rw [Finset.mem_filter] at hb
      refine ⟨e.symm ⟨b, hb.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        congrArg Subtype.val (e.apply_symm_apply ⟨b, hb.1⟩)⟩
      rw [← e.map_rel_iff]; simp only [e.apply_symm_apply]; exact Subtype.mk_le_mk.mpr hb.2
  · have hcard := card_filter_lt (le_of_lt i.isLt)
    have hcompl : (Finset.univ.filter fun j : Fin S.card ↦ i ≤ j).card +
        (Finset.univ.filter fun j : Fin S.card ↦ ¬ (i ≤ j)).card = S.card := by
      simpa [Fintype.card_fin] using
        Finset.card_filter_add_card_filter_not (fun j : Fin S.card ↦ i ≤ j) (s := Finset.univ)
    have hnot : (Finset.univ.filter fun j : Fin S.card ↦ ¬ (i ≤ j)) =
        Finset.univ.filter fun j : Fin S.card ↦ j.1 < i.1 := by
      ext j; simp only [not_le, Fin.lt_def]
    rw [hnot, hcard] at hcompl; omega

private lemma admPos_ends121_lt_succ_succ_iff {m : ℕ} (q b : Fin (m + 1)) (hqb : q ≤ b)
    (t : Fin m) : (admPos .ends121 q t).1 < b.succ.succ.1 ↔ t.1 < b.1 := by
  have hqb' : q.1 ≤ b.1 := Fin.le_def.mp hqb
  simp only [admPos, admOuter, Fin.succAbove_zero, Fin.val_succ]
  by_cases ht : t.1 < q.1
  · rw [Fin.succAbove_of_castSucc_lt q t (Fin.lt_def.mpr ht)]; simp; omega
  · rw [Fin.succAbove_of_le_castSucc q t (Fin.le_def.mpr (not_lt.mp ht))]; simp

private lemma admissiblePosCount_admPairInsert_ends121 {m : ℕ} (q a' : Fin (m + 1))
    (y : Fin m → Fin m) (hy : ∀ t, Fin.castSucc (y t) < a')
    [DecidablePred fun b : Fin (m + 1) ↦ IsAdmissiblePos (admTriple .ends121) y b] :
    admissiblePosCount (admTriple .ends121) (admPairInsert .ends121 q a' y) =
      1 + ((Finset.univ.filter fun b : Fin (m + 1) ↦
        IsAdmissiblePos (admTriple .ends121) y b).filter (q ≤ ·)).card := by
  classical
  let x := admPairInsert .ends121 q a' y
  let AdmY := Finset.univ.filter fun b : Fin (m + 1) ↦ IsAdmissiblePos (admTriple .ends121) y b
  let AdmX := Finset.univ.filter fun r : Fin (m + 3) ↦ IsAdmissiblePos (admTriple .ends121) x r
  have hadm_succ : ∀ b : Fin (m + 1), q ≤ b →
      (IsAdmissiblePos (admTriple .ends121) x b.succ.succ ↔
        IsAdmissiblePos (admTriple .ends121) y b) := fun b hqb ↦ by
    rw [isAdmissiblePos_admTriple_iff, isAdmissiblePos_admTriple_iff]
    refine ⟨fun h t₁ t₂ ht1 ht2 heq ↦ h (admPos .ends121 q t₁) (admPos .ends121 q t₂)
        ((admPos_ends121_lt_succ_succ_iff q b hqb t₁).mpr ht1)
        (not_lt.mp fun h' ↦ not_le_of_gt
          ((admPos_ends121_lt_succ_succ_iff q b hqb t₂).mp h') ht2)
        (by simp [x, heq]),
      fun h i j hi hj heq ↦ ?_⟩
    have hj_gt : q.succ.1 < j.1 := by
      have hqbv := Fin.le_def.mp hqb; have hjb := hj
      have hbv : b.succ.succ.1 = b.1 + 2 := by simp only [Fin.val_succ]
      have hqv : q.succ.1 = q.1 + 1 := Fin.val_succ q
      omega
    have hj1 : j ≠ admOuter .ends121 q :=
      Fin.ne_of_val_ne (by simp only [admOuter, Fin.val_zero]; omega)
    have hj2 : j ≠ q.succ := Fin.ne_of_val_ne hj_gt.ne'
    obtain ⟨t₂, rfl⟩ := exists_admPos_of_ne .ends121 hj1 hj2
    have hi1 : i ≠ admOuter .ends121 q := fun h' ↦ by
      have h' := h' ▸ heq; dsimp only [x] at h'
      rw [admPairInsert_outer, admPairInsert_pos] at h'
      exact (Fin.castSucc_lt_castSucc_iff.mpr (hy t₂)).ne h'.symm
    have hi2 : i ≠ q.succ := fun h' ↦ by
      have h' := h' ▸ heq; dsimp only [x] at h'
      rw [admPairInsert_succ, admPairInsert_pos] at h'
      exact (Fin.castSucc_lt_castSucc_iff.mpr (hy t₂)).ne h'.symm
    obtain ⟨t₁, rfl⟩ := exists_admPos_of_ne .ends121 hi1 hi2
    simp only [x, admPairInsert_pos, Fin.castSucc_inj] at heq
    exact h t₁ t₂ ((admPos_ends121_lt_succ_succ_iff q b hqb t₁).mp hi)
      (not_lt.mp fun h' ↦ not_le_of_gt ((admPos_ends121_lt_succ_succ_iff q b hqb t₂).mpr h') hj)
      heq
  have hset : AdmX = insert 0 ((AdmY.filter (q ≤ ·)).image fun b ↦ b.succ.succ) := by
    ext r; simp only [AdmX, AdmY, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rcases Nat.eq_zero_or_pos r.1 with hr0 | hrpos
    · have hr' : r = 0 := Fin.ext hr0; subst hr'; simp [isAdmissiblePos_zero]
    · by_cases hrq : r.1 ≤ q.succ.1
      · constructor
        · intro hr; rw [isAdmissiblePos_admTriple_iff] at hr
          have hx0 : x 0 = x q.succ := (admPairInsert_outer .ends121 q a' y).trans
            (admPairInsert_succ .ends121 q a' y).symm
          exact absurd hx0 (hr 0 q.succ hrpos hrq)
        · rintro (rfl | ⟨b, _, hb⟩)
          · simp at hrpos
          · have := congrArg Fin.val hb; simp only [Fin.val_succ] at this hrq; omega
      · have hqv : q.succ.1 = q.1 + 1 := Fin.val_succ q
        have hr2 : 2 ≤ r.1 := by omega
        let b : Fin (m + 1) := ⟨r.1 - 2, by omega⟩
        have hb_eq : b.succ.succ = r := Fin.ext (by simp [b]; omega)
        have hqb : q ≤ b := Fin.le_def.mpr (by simp only [b] at hrq ⊢; omega)
        constructor
        · intro hr; right; refine ⟨b, ⟨(hadm_succ b hqb).mp (hb_eq ▸ hr), hqb⟩, hb_eq⟩
        · rintro (rfl | ⟨b', hb', hb_eq'⟩)
          · simp at hrpos
          · subst hb_eq'; exact (hadm_succ b' hb'.2).mpr hb'.1
  rw [admissiblePosCount_eq_card]
  change AdmX.card = 1 + (AdmY.filter (q ≤ ·)).card
  rw [hset, Finset.card_insert_of_notMem (fun hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨b, _, h⟩
      have := congrArg Fin.val h; simp at this),
    Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.succ_injective _ (Fin.succ_injective _ h))]
  omega

/-- Double-maximum contribution to `pAdm (admTriple mode) (m + 2) k l`. -/
theorem card_doubleMax_pAdm (mode : AdmMode) {m k l : ℕ}
    (hk1 : 1 ≤ k) (hkm : k ≤ m + 1) (hl2 : 2 ≤ l) :
    ((avoidingParkingFunctions (m + 2) (admTriple mode)).filter fun x ↦
        maxEntry x = k ∧ admissiblePosCount (admTriple mode) x = l ∧
          (Finset.univ.filter fun i : Fin (m + 2) ↦ (x i : ℕ) = k - 1).card = 2).card =
      ∑ j ∈ Finset.Icc (l - 1) (m + 2), ∑ r ∈ Finset.range k, pAdm (admTriple mode) m r j := by
  classical
  let a' : Fin (m + 1) := ⟨k - 1, by omega⟩
  let S_y := (avoidingParkingFunctions m (admTriple mode)).filter fun y ↦
    maxEntry y < k ∧ admissiblePosCount (admTriple mode) y ∈ Finset.Icc (l - 1) (m + 2)
  have hS_card : S_y.card = ∑ j ∈ Finset.Icc (l - 1) (m + 2),
      ∑ r ∈ Finset.range k, pAdm (admTriple mode) m r j := by
    rw [Finset.card_eq_sum_card_fiberwise (f := admissiblePosCount (admTriple mode)) (s := S_y)
      (t := Finset.Icc (l - 1) (m + 2)) fun y hy ↦ (Finset.mem_filter.mp hy).2.2]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← card_filter_maxEntry_lt_adm mode m k j]; congr 1; ext y
    simp only [S_y, Finset.mem_filter] at hj ⊢
    exact ⟨fun ⟨⟨hy, hm, _⟩, ha⟩ ↦ ⟨hy, hm, ha⟩, fun ⟨hy, hm, ha⟩ ↦ ⟨⟨hy, hm, ha ▸ hj⟩, ha⟩⟩
  rw [← hS_card]
  let AdmY (y : Fin m → Fin m) : Finset (Fin (m + 1)) :=
    Finset.univ.filter fun q ↦ IsAdmissiblePos (admTriple mode) y q
  have hAdm_card : ∀ y, (AdmY y).card = admissiblePosCount (admTriple mode) y := fun y ↦ by
    rw [admissiblePosCount_eq_card]
  have hAdm_le : ∀ y, (AdmY y).card ≤ m + 1 := fun y ↦ by
    simpa [Fintype.card_fin] using Finset.card_le_univ (AdmY y)
  let pickQ : (Fin m → Fin m) → Fin (m + 1) := fun y ↦
    if h : l - 1 ≤ (AdmY y).card then
      if hm : mode = .ends121 then
        ((AdmY y).orderIsoOfFin rfl ⟨(AdmY y).card - (l - 1), by omega⟩).1
      else ⟨l - 2, by have := hAdm_le y; omega⟩
    else 0
  have hpick_adm : ∀ y, l - 1 ≤ (AdmY y).card → IsAdmissiblePos (admTriple mode) y (pickQ y) := by
    intro y hy_len; dsimp only [pickQ]
    by_cases hm : mode = .ends121
    · rw [dite_eq_left hy_len, dite_eq_left hm]
      exact (Finset.mem_filter.mp ((AdmY y).orderIsoOfFin rfl _).2).2
    · rw [dite_eq_left hy_len, dite_eq_right hm]
      exact (isAdmissiblePos_lt_count_iff mode hm y _).mpr
        (by dsimp; have := hAdm_card y; omega)
  have hlt_of : ∀ y : Fin m → Fin m, maxEntry y < k → ∀ t : Fin m, Fin.castSucc (y t) < a' :=
    fun y hy t ↦ Fin.lt_def.mpr (by
      have := (maxEntry_lt_iff_forall hk1 y).mp hy t; dsimp [a']; omega)
  have hpick_cnt : ∀ y, (∀ t, Fin.castSucc (y t) < a') → l - 1 ≤ (AdmY y).card →
      admissiblePosCount (admTriple mode) (admPairInsert mode (pickQ y) a' y) = l := by
    intro y hy hy_len; have hadm := hpick_adm y hy_len
    dsimp only [pickQ] at hadm ⊢
    by_cases hm : mode = .ends121
    · subst hm; rw [dite_eq_left hy_len, dite_eq_left rfl] at hadm ⊢
      rw [admissiblePosCount_admPairInsert_ends121 _ a' y hy,
        card_filter_ge_orderIsoOfFin (AdmY y) ⟨(AdmY y).card - (l - 1), by omega⟩]
      dsimp; omega
    · rw [dite_eq_left hy_len, dite_eq_right hm] at hadm ⊢
      rw [admissiblePosCount_admPairInsert_ne mode hm hy hadm]; dsimp; omega
  refine (Finset.card_bij (fun y _ ↦ admPairInsert mode (pickQ y) a' y) ?_ ?_ ?_).symm
  · intro y hy
    simp only [S_y, Finset.mem_filter, Finset.mem_Icc, mem_avoidingParkingFunctions] at hy ⊢
    rcases hy with ⟨⟨hpf, hav⟩, hmax, hle_adm, _⟩
    have hlt_y := hlt_of y hmax; have hy_len : l - 1 ≤ (AdmY y).card := hAdm_card y ▸ hle_adm
    refine ⟨⟨isPF_admPairInsert mode (pickQ y) a' hpf fun t ↦ (hlt_y t).le,
        (avoids_admTriple_admPairInsert mode (pickQ y) a' y hlt_y).mpr
          ⟨hav, hpick_adm y hy_len⟩⟩, ?_, hpick_cnt y hlt_y hy_len, ?_⟩
    · refine (maxEntry_eq_iff (Nat.succ_pos _) _ k).mpr
        ⟨⟨admOuter mode (pickQ y), by simp [a']; omega⟩, fun i ↦ ?_⟩
      by_cases h1 : i = admOuter mode (pickQ y)
      · subst h1; simp [a']; omega
      · by_cases h2 : i = (pickQ y).succ
        · subst h2; simp [a']; omega
        · obtain ⟨t, rfl⟩ := exists_admPos_of_ne mode h1 h2
          have := Fin.lt_def.mp (admPairInsert_lt_of_pos mode (q := pickQ y) hlt_y t)
          dsimp [a'] at *; omega
    · have hsub : (Finset.univ.filter fun i : Fin (m + 2) ↦
          (admPairInsert mode (pickQ y) a' y i : ℕ) = k - 1) =
          {admOuter mode (pickQ y), (pickQ y).succ} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rw [← admPairInsert_eq_a_iff mode hlt_y i, Fin.ext_iff]; rfl
      rw [hsub, Finset.card_pair (admOuter_lt_succ mode (pickQ y)).ne]
  · intro y₁ hy1 y₂ hy2 heq
    simp only [S_y, Finset.mem_filter] at hy1 hy2
    exact (admPairInsert_inj mode (hlt_of y₁ hy1.2.1) (hlt_of y₂ hy2.2.1) heq).2
  · intro x hx
    simp only [Finset.mem_filter] at hx
    rcases hx with ⟨hxmem, hmax, hadm_cnt, hcard⟩
    obtain ⟨q, y, hy_pf, hy_max, hxeq⟩ := extract_pair_adm mode hk1 hkm hxmem hmax hcard
    have hlt_y := hlt_of y hy_max
    have hy_adm : (∀ τ ∈ admTriple mode, AvoidsList y τ) ∧ IsAdmissiblePos (admTriple mode) y q :=
      (avoids_admTriple_admPairInsert mode q a' y hlt_y).mp
        (hxeq ▸ (mem_avoidingParkingFunctions.mp hxmem).2)
    have hcnt : admissiblePosCount (admTriple mode) (admPairInsert mode q a' y) = l :=
      hxeq ▸ hadm_cnt
    have huniq : l - 1 ≤ (AdmY y).card ∧ q = pickQ y := by
      by_cases hm : mode = .ends121
      · subst hm; rw [admissiblePosCount_admPairInsert_ends121 q a' y hlt_y] at hcnt
        let e := (AdmY y).orderIsoOfFin rfl
        have hq_mem : q ∈ AdmY y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_adm.2⟩
        let i₀ := e.symm ⟨q, hq_mem⟩
        have hqi : (e i₀).1 = q := congrArg Subtype.val (e.apply_symm_apply ⟨q, hq_mem⟩)
        have hfilt : (AdmY y).filter (q ≤ ·) = (AdmY y).filter ((e i₀).1 ≤ ·) := by rw [hqi]
        rw [hfilt, card_filter_ge_orderIsoOfFin (AdmY y) i₀] at hcnt
        have hi_lt := i₀.isLt; have hy_len : l - 1 ≤ (AdmY y).card := by omega
        refine ⟨hy_len, ?_⟩
        have hi_eq : i₀ = ⟨(AdmY y).card - (l - 1), by omega⟩ := Fin.ext (by dsimp; omega)
        dsimp only [pickQ]; rw [dite_eq_left hy_len, dite_eq_left rfl, ← hqi, hi_eq]
      · rw [admissiblePosCount_admPairInsert_ne mode hm hlt_y hy_adm.2] at hcnt
        have hlt_cnt := (isAdmissiblePos_lt_count_iff mode hm y q).mp hy_adm.2
        have hy_len : l - 1 ≤ (AdmY y).card := by rw [hAdm_card]; omega
        refine ⟨hy_len, ?_⟩; dsimp only [pickQ]; rw [dite_eq_left hy_len, dite_eq_right hm]
        exact Fin.ext (by dsimp; omega)
    have hy_adm_bounds : admissiblePosCount (admTriple mode) y ∈ Finset.Icc (l - 1) (m + 2) :=
      Finset.mem_Icc.mpr ⟨hAdm_card y ▸ huniq.1, by rw [← hAdm_card]; have := hAdm_le y; omega⟩
    refine ⟨y, Finset.mem_filter.mpr
      ⟨mem_avoidingParkingFunctions.mpr ⟨hy_pf, hy_adm.1⟩, hy_max, hy_adm_bounds⟩, ?_⟩
    rw [← huniq.2, hxeq]

private lemma mode_of_admTriple {S : Set (List ℕ)}
    (hS : S ∈ ({ {pat111, pat112, pat212}, {pat111, pat112, pat122},
      {pat111, pat121, pat122} } : Set (Set (List ℕ)))) :
    ∃ mode : AdmMode, S = admTriple mode := by
  rcases hS with rfl | rfl | rfl
  · exact ⟨.adj, admTriple_adj.symm⟩
  · exact ⟨.ends112, admTriple_ends112.symm⟩
  · exact ⟨.ends121, admTriple_ends121.symm⟩

private lemma pAdm_split_one_two (mode : AdmMode) {n k l : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    pAdm (admTriple mode) n k l =
      ((avoidingParkingFunctions n (admTriple mode)).filter fun x ↦
          maxEntry x = k ∧ admissiblePosCount (admTriple mode) x = l ∧
            (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) = k - 1).card = 1).card +
        ((avoidingParkingFunctions n (admTriple mode)).filter fun x ↦
          maxEntry x = k ∧ admissiblePosCount (admTriple mode) x = l ∧
            (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) = k - 1).card = 2).card := by
  classical
  rw [pAdm_eq_card]
  let A := (avoidingParkingFunctions n (admTriple mode)).filter fun x ↦
    maxEntry x = k ∧ admissiblePosCount (admTriple mode) x = l
  have hpart : ∀ x ∈ A, (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) = k - 1).card = 1 ∨
      (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) = k - 1).card = 2 := fun x hx ↦ by
    simp only [A, Finset.mem_filter, mem_avoidingParkingFunctions] at hx
    obtain ⟨⟨_, hav⟩, hmax, _⟩ := hx
    obtain ⟨i₀, hi₀⟩ := ((maxEntry_eq_iff hn x k).mp hmax).1
    have hge : 1 ≤ (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) = k - 1).card :=
      Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
    have hle := card_val_eq_le_two x (hav pat111 (by cases mode <;> simp)) (k - 1)
    omega
  rw [← Finset.card_filter_add_card_filter_not
    (fun x ↦ (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) = k - 1).card = 1) (s := A)]
  congr 1
  · congr 1; ext x; simp only [A, Finset.mem_filter]; tauto
  · congr 1; ext x; simp only [A, Finset.mem_filter]
    exact ⟨fun ⟨hx, hne⟩ ↦ ⟨hx.1, hx.2.1, hx.2.2,
        (hpart x (Finset.mem_filter.mpr hx)).resolve_left hne⟩,
      fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2, h3⟩, by omega⟩⟩

/-- Theorem `\label{thm: 112-122}` (interior recurrence): for $S \in \{\{111,112,212\},
\{111,112,122\}, \{111,121,122\}\}$, $2 \le k < n$, and $2 \le \ell \le n + 1$,
$p_{n,k,\ell}$ satisfies the two-term recurrence. -/
theorem pAdm_rec {S : Set (List ℕ)}
    (hS : S ∈ ({ {pat111, pat112, pat212}, {pat111, pat112, pat122},
      {pat111, pat121, pat122} } : Set (Set (List ℕ))))
    {n k l : ℕ} (hk2 : 2 ≤ k) (hkn : k < n) (hl2 : 2 ≤ l) (_hln : l ≤ n + 1) :
    pAdm S n k l =
      (l - 1) * ∑ m ∈ Finset.range k, pAdm S (n - 1) m (l - 1) +
        ∑ j ∈ Finset.Icc (l - 1) n, ∑ m ∈ Finset.range k, pAdm S (n - 2) m j := by
  obtain ⟨mode, rfl⟩ := mode_of_admTriple hS
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [pAdm_split_one_two mode (by omega) (by omega),
    show m + 2 = (m + 1) + 1 from rfl, card_singleMax_pAdm mode (by omega) (by omega) hl2,
    card_doubleMax_pAdm mode (by omega) (by omega) hl2]
  rfl

/-- Theorem `\label{thm: 112-122}` (diagonal recurrence): for $S \in \{\{111,112,212\},
\{111,112,122\}, \{111,121,122\}\}$, $1 \le n$, and $2 \le \ell \le n + 1$,
$p_{n,n,\ell} = (\ell - 1) \sum_{m < n} p_{n-1,m,\ell-1}$. -/
theorem pAdm_diag {S : Set (List ℕ)}
    (hS : S ∈ ({ {pat111, pat112, pat212}, {pat111, pat112, pat122},
      {pat111, pat121, pat122} } : Set (Set (List ℕ))))
    {n l : ℕ} (hn : 1 ≤ n) (hl2 : 2 ≤ l) (_hln : l ≤ n + 1) :
    pAdm S n n l = (l - 1) * ∑ m ∈ Finset.range n, pAdm S (n - 1) m (l - 1) := by
  classical
  obtain ⟨mode, rfl⟩ := mode_of_admTriple hS
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pAdm_split_one_two mode hn hn, card_singleMax_pAdm mode hn le_rfl hl2]
  have hzero : ((avoidingParkingFunctions (m + 1) (admTriple mode)).filter fun x ↦
      maxEntry x = m + 1 ∧ admissiblePosCount (admTriple mode) x = l ∧
        (Finset.univ.filter fun i : Fin (m + 1) ↦ (x i : ℕ) = m + 1 - 1).card = 2).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx ⟨hmax, _, _⟩
    have hle := card_val_max_le_one_of_eq (mem_avoidingParkingFunctions.mp hx).1 hmax; omega
  rw [hzero, add_zero]; rfl

/-- All three triples `{pat111, pat112, pat212}`, `{pat111, pat112, pat122}`, and
`{pat111, pat121, pat122}` have identical refined counts `pAdm S n k l` for all `n, k, l`. -/
theorem pAdm_eq_of_admTriple {S₁ S₂ : Set (List ℕ)}
    (hS₁ : S₁ ∈ ({ {pat111, pat112, pat212}, {pat111, pat112, pat122},
      {pat111, pat121, pat122} } : Set (Set (List ℕ))))
    (hS₂ : S₂ ∈ ({ {pat111, pat112, pat212}, {pat111, pat112, pat122},
      {pat111, pat121, pat122} } : Set (Set (List ℕ))))
    (n k l : ℕ) : pAdm S₁ n k l = pAdm S₂ n k l := by
  induction n using Nat.strong_induction_on generalizing k l with | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pAdm_at_zero hS₁, pAdm_at_zero hS₂]
    · by_cases hout : k < 1 ∨ n < k ∨ l < 2 ∨ n + 1 < l
      · rw [pAdm_eq_zero_of_outside S₁ hn hout, pAdm_eq_zero_of_outside S₂ hn hout]
      · push Not at hout; rcases hout with ⟨hk1, hkn, hl2, hln⟩
        by_cases hk_eq1 : k = 1
        · subst hk_eq1
          by_cases hnl : n = 1 ∧ l = 2 ∨ n = 2 ∧ l = 2
          · rcases hnl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [pAdm_one_one_two hS₁, pAdm_one_one_two hS₂]
            · rw [pAdm_two_one_two hS₁, pAdm_two_one_two hS₂]
          · rw [pAdm_one_eq_zero hS₁ hn hnl, pAdm_one_eq_zero hS₂ hn hnl]
        · by_cases hkeq : k = n
          · subst hkeq; rw [pAdm_diag hS₁ hn hl2 hln, pAdm_diag hS₂ hn hl2 hln]
            congr 1; exact Finset.sum_congr rfl fun m _ ↦ ih (k - 1) (by omega) m (l - 1)
          · rw [pAdm_rec hS₁ (by omega) (by omega) hl2 hln,
              pAdm_rec hS₂ (by omega) (by omega) hl2 hln]
            congr 1
            · congr 1; exact Finset.sum_congr rfl fun m _ ↦ ih (n - 1) (by omega) m (l - 1)
            · exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦
                ih (n - 2) (by omega) m j

/-- Equality of refined counts $p_{n,k,\ell}$ for `{111, 112, 212}` and `{111, 112, 122}`. -/
theorem pAdm_112_212_eq_112_122 (n k l : ℕ) :
    pAdm {pat111, pat112, pat212} n k l = pAdm {pat111, pat112, pat122} n k l :=
  pAdm_eq_of_admTriple (Or.inl rfl) (Or.inr (Or.inl rfl)) n k l

/-- Equality of refined counts $p_{n,k,\ell}$ for `{111, 112, 212}` and `{111, 121, 122}`. -/
theorem pAdm_112_212_eq_121_122 (n k l : ℕ) :
    pAdm {pat111, pat112, pat212} n k l = pAdm {pat111, pat121, pat122} n k l :=
  pAdm_eq_of_admTriple (Or.inl rfl) (Or.inr (Or.inr rfl)) n k l

private lemma avoidingCount_eq_of_admTriple {S₁ S₂ : Set (List ℕ)}
    (hS₁ : S₁ ∈ ({ {pat111, pat112, pat212}, {pat111, pat112, pat122},
      {pat111, pat121, pat122} } : Set (Set (List ℕ))))
    (hS₂ : S₂ ∈ ({ {pat111, pat112, pat212}, {pat111, pat112, pat122},
      {pat111, pat121, pat122} } : Set (Set (List ℕ))))
    (n : ℕ) : avoidingCount n S₁ = avoidingCount n S₂ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [avoidingCount_zero S₁ (admTriple_ne_nil hS₁),
      avoidingCount_zero S₂ (admTriple_ne_nil hS₂)]
  · rw [avoidingCount_eq_sum_pAdm S₁ hn, avoidingCount_eq_sum_pAdm S₂ hn]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
      pAdm_eq_of_admTriple hS₁ hS₂ n k l

/-- Theorem `\label{thm: 112-122}` (Wilf-equivalence): for all $n$,
$p_n(111, 112, 122) = p_n(111, 112, 212)$. -/
theorem avoidingCount_112_122_eq_112_212 (n : ℕ) :
    avoidingCount n {pat111, pat112, pat122} = avoidingCount n {pat111, pat112, pat212} :=
  avoidingCount_eq_of_admTriple (Or.inr (Or.inl rfl)) (Or.inl rfl) n

/-- Theorem `\label{thm: 112-122}` (Wilf-equivalence): for all $n$,
$p_n(111, 112, 212) = p_n(111, 121, 122)$. -/
theorem avoidingCount_112_212_eq_121_122 (n : ℕ) :
    avoidingCount n {pat111, pat112, pat212} = avoidingCount n {pat111, pat121, pat122} :=
  avoidingCount_eq_of_admTriple (Or.inl rfl) (Or.inr (Or.inr rfl)) n

/-- Theorem `\label{thm: 112-122}` (Wilf-equivalence): for all $n$,
$p_n(111, 112, 122) = p_n(111, 121, 122)$. -/
theorem avoidingCount_112_122_eq_121_122 (n : ℕ) :
    avoidingCount n {pat111, pat112, pat122} = avoidingCount n {pat111, pat121, pat122} :=
  avoidingCount_eq_of_admTriple (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) n

end Theorem112_122Rec

end Papers.arxiv_2610_02489
