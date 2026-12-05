module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Azenhas, "The inverse reduction map of
   a symplectic column by decreasing the rank by one", arXiv:2607.25976,
   https://arxiv.org/abs/2607.25976. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.ReductionComposition
public import Papers.arxiv_2607_25976.SymplecticColumns
public import Papers.arxiv_2607_25976.ReductionSuffix
public import Papers.arxiv_2607_25976.Surjectivity
public import Papers.arxiv_2607_25976.InverseFactorization

/-!
# Main Theorem and Illustrations for Inverse Symplectic Column Reduction

This module formalizes the Main Theorem (`thm:th:main`, including `\eqref{induczeronethm}`,
`\eqref{inducxxthm}`, `\eqref{inducthm}`, all six branches of `\eqref{rankmain}`, and
`\eqref{hat2thm}`), the rank-1 equivalence `\eqref{t=1} = \eqref{inducxx}`, and the Subsection 4.4
illustration at `n = 9, t = 6, l = 10` of Olga Azenhas, *"The inverse reduction map of a
symplectic column by decreasing the rank by one"* (`arXiv:2607.25976`), together with concrete
intended-domain witnesses inhabiting every branch of the Main Theorem.

## Main declarations

- `invRedFinset_card_one_eq_induc`: equivalence between `\eqref{t=1}` and `\eqref{inducxx}`.
- `thm_main_part1`, `thm_main_part2`, `thm_main_part3`, `thm_main_part4_no_suffix`,
  `thm_main_part4_suffix`, `thm_main`: full statement and proof of Theorem `thm:th:main`.
- `ex_illustration_n9_t6_l10`: Subsection 4.4 example `(1, 7, 11, 12, 13, 14)` in `SpT_18(ϖ_6)`
  lifting to `(1, 3, 4, 7, 11, 12, 13, 14, 15, 16)` in `SST_18(ϖ_10)` via both `thm_inversemaps`
  and `thm_main`.
- `nonvacuity_main_theorem_branches`: concrete non-degenerate witnesses inhabiting every branch
  of `thm_main`.
-/

public section

namespace Papers.arxiv_2607_25976

open Finset
open SymplecticTableau
open TauCeti (BoundedSSYT)
open YoungDiagram (vertical)

private theorem paritySwap_of_even {x : ℕ} (hx : Even x) : paritySwap x = x + 1 := by
  rw [paritySwap_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx))]

private theorem paritySwap_of_odd {x : ℕ} (hx : ¬ Even x) : paritySwap x = x - 1 := by
  rw [paritySwap_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hx h))]

private theorem max'_toColFinset_eq {m t : ℕ} (ht : 1 ≤ t) (T : BoundedSSYT m (vertical t))
    (hne : (toColFinset T).Nonempty) : (toColFinset T).max' hne = T.1 (t - 1) 0 := by
  have hcast : ∀ (k : ℕ) (hk : k + 1 = t) (G : BoundedSSYT m (vertical t)),
      (toColFinset G).max' (card_pos.mp (by rw [card_toColFinset G]; omega)) = G.1 k 0 := by
    rintro k rfl G
    exact max'_toColFinset G _
  exact hcast (t - 1) (by omega) T

private theorem colEntry_sub_eq_of_Icc_subset {m t r : ℕ} (hr : r < t)
    (b : BoundedSSYT m (vertical t))
    (hIcc : Icc (b.1 (t - 1) 0 - r) (b.1 (t - 1) 0) ⊆ toColFinset b)
    (hbr : r ≤ b.1 (t - 1) 0) :
    ∀ d, d ≤ r → b.1 (t - 1 - d) 0 = b.1 (t - 1) 0 - d := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d' ih =>
    intro hd'
    have ih' := ih (by omega)
    have hmem : b.1 (t - 1) 0 - (d' + 1) ∈ toColFinset b :=
      hIcc (mem_Icc.mpr ⟨by omega, by omega⟩)
    obtain ⟨j, hj_lt, hj_eq⟩ := (mem_toColFinset b).mp hmem
    have hj_lt_d : j < t - 1 - d' := by
      by_contra! hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · omega
      · have := b.strictMono_colZero hgt hj_lt
        omega
    have hk_lt_d : t - 1 - (d' + 1) < t - 1 - d' := by omega
    have hlt1 := b.strictMono_colZero hk_lt_d (by omega)
    have hj_le : j ≤ t - 1 - (d' + 1) := by omega
    rcases eq_or_lt_of_le hj_le with rfl | hj_lt2
    · exact hj_eq
    · have hlt2 := b.strictMono_colZero hj_lt2 (by omega)
      omega

private theorem invRedCol_toColFinset_erase_max_eq {n l t : ℕ} (h2 : 2 ≤ t)
    {b : BoundedSSYT (2 * n) (vertical t)} (hb : IsSymplectic b) :
    let b_t := b.1 (t - 1) 0
    let B' := (toColFinset b).erase b_t
    let b' : BoundedSSYT (2 * n) (vertical (t - 1)) :=
      ofColFinset B' ((erase_subset _ _).trans (toColFinset_subset_range b))
        (by
          rw [card_erase_of_mem ((mem_toColFinset b).mpr ⟨t - 1, by omega, rfl⟩),
            card_toColFinset b])
    IsSymplectic b' ∧
      (∀ (hl' : l - 1 ≤ 2 * n) (ht' : t - 1 ≤ min (l - 1) (2 * n - (l - 1)))
        (hev' : Even ((l - 1) - (t - 1))) (hb' : IsSymplectic b'),
        toColFinset (invRedCol hl' ht' hev' hb') = invRedFinset n (l - 1) B') := by
  intro b_t B' b'
  have hb'_sym : IsSymplectic b' := by
    rw [isSymplectic_iff_isSymplecticFinset, toColFinset_ofColFinset]
    exact isSymplecticFinset_subset (erase_subset _ _)
      ((isSymplectic_iff_isSymplecticFinset b).mp hb)
  refine ⟨hb'_sym, fun hl' ht' hev' hb' ↦ ?_⟩
  rw [toColFinset_invRedCol, toColFinset_ofColFinset]

/-! ### Part 1: Equivalence of `\eqref{t=1}` and `\eqref{inducxx}` -/

/-- Equivalence between the explicit rank-1 inverse reduction formula `\eqref{t=1}` and the
inductive rank-0 step formulation `\eqref{inducxx}` for `3 ≤ l` and `¬ Even l`. -/
theorem invRedFinset_card_one_eq_induc {n l x : ℕ} (h3 : 3 ≤ l) (hodd : ¬ Even l) :
    let a_hat := invRedFinset n (l - 1) ∅
    a_hat = range (l - 1) ∧
    (a_hat ⊆ range x ∨ (Even x ∧ x ∈ a_hat) ∨ (¬ Even x ∧ x ∈ a_hat)) ∧
    ¬ (a_hat ⊆ range x ∧ x ∈ a_hat) ∧
    (a_hat ⊆ range x → invRedFinset n l {x} = insert x a_hat) ∧
    (Even x ∧ x ∈ a_hat → invRedFinset n l {x} = (a_hat.erase (x + 1)) ∪ {l - 1, l}) ∧
    (¬ Even x ∧ x ∈ a_hat → invRedFinset n l {x} = (a_hat.erase (x - 1)) ∪ {l - 1, l}) := by
  intro a_hat
  have ha_hat : a_hat = range (l - 1) := invRedFinset_empty n (l - 1)
  have hl'_even : Even (l - 1) := by rw [Nat.even_iff] at hodd ⊢; omega
  have hcast : ∀ (l' : ℕ), l' + 1 = l →
      invRedFinset n l {x} =
        let l1 := if ¬ Even x then min (x - 1) (l - 1) else min x (l - 1)
        let l2 := l - 1 - l1
        range l1 ∪ {x} ∪
          if ¬ Even x then Icc (x + 1) (x + l2) else Icc (x + 2) (x + 1 + l2) := by
    rintro l' rfl
    rw [invRedFinset_singleton]
    simp only [Nat.add_sub_cancel]
  have hformula := hcast (l - 1) (by omega)
  have hdisj : ¬ (a_hat ⊆ range x ∧ x ∈ a_hat) := fun ⟨hsub, hmem⟩ ↦
    lt_irrefl x (mem_range.mp (hsub hmem))
  have hpart : a_hat ⊆ range x ∨ (Even x ∧ x ∈ a_hat) ∨ (¬ Even x ∧ x ∈ a_hat) := by
    rw [ha_hat]
    by_cases hlt : x < l - 1
    · by_cases hev : Even x
      · exact Or.inr (Or.inl ⟨hev, mem_range.mpr hlt⟩)
      · exact Or.inr (Or.inr ⟨hev, mem_range.mpr hlt⟩)
    · exact Or.inl (range_mono (by omega))
  refine ⟨ha_hat, hpart, hdisj, ?_, ?_, ?_⟩
  · intro hsub
    rw [ha_hat] at hsub ⊢
    have hl1_le : l - 1 ≤ x := by
      have hm : l - 2 ∈ range (l - 1) := mem_range.mpr (by omega)
      have := mem_range.mp (hsub hm)
      omega
    rw [hformula]
    by_cases hxo : ¬ Even x
    · have hl1_lt : l - 1 < x := by
        rcases eq_or_lt_of_le hl1_le with heq | hlt
        · exact absurd hl'_even (heq ▸ hxo)
        · exact hlt
      have hl1_eq : (if ¬ Even x then min (x - 1) (l - 1) else min x (l - 1)) = l - 1 := by
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxo h), min_eq_right (by omega)]
      rw [hl1_eq]
      dsimp only
      rw [Nat.sub_self, ite_eq_left_iff.mpr (fun h ↦ absurd hxo h), Nat.add_zero,
        Icc_eq_empty (by omega), union_empty, union_comm, ← insert_eq]
    · have hl1_eq : (if ¬ Even x then min (x - 1) (l - 1) else min x (l - 1)) = l - 1 := by
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxo), min_eq_right hl1_le]
      rw [hl1_eq]
      dsimp only
      rw [Nat.sub_self, ite_eq_right_iff.mpr (fun h ↦ absurd h hxo), Nat.add_zero,
        Icc_eq_empty (by omega), union_empty, union_comm, ← insert_eq]
  · rintro ⟨hev, hx_mem⟩
    rw [ha_hat] at hx_mem ⊢
    have hx_lt : x < l - 1 := mem_range.mp hx_mem
    have hx1_lt : x + 1 < l - 1 := by rw [Nat.even_iff] at hev hl'_even; omega
    have hnot_odd : ¬ ¬ Even x := not_not.mpr hev
    rw [hformula]
    have hl1_eq : (if ¬ Even x then min (x - 1) (l - 1) else min x (l - 1)) = x := by
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_odd), min_eq_left hx_lt.le]
    rw [hl1_eq]
    dsimp only
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_odd),
      show x + 1 + (l - 1 - x) = l by omega]
    ext z
    simp only [mem_union, mem_range, mem_singleton, mem_Icc, mem_erase, mem_insert]
    omega
  · rintro ⟨hodd_x, hx_mem⟩
    rw [ha_hat] at hx_mem ⊢
    have hx_lt : x < l - 1 := mem_range.mp hx_mem
    have hx_pos : 1 ≤ x := Nat.pos_of_ne_zero fun h0 ↦ hodd_x (h0 ▸ Even.zero)
    rw [hformula]
    have hl1_eq : (if ¬ Even x then min (x - 1) (l - 1) else min x (l - 1)) = x - 1 := by
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hodd_x h), min_eq_left (by omega)]
    rw [hl1_eq]
    dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hodd_x h),
      show x + (l - 1 - (x - 1)) = l by omega]
    ext z
    simp only [mem_union, mem_range, mem_singleton, mem_Icc, mem_erase, mem_insert]
    omega

/-! ### Part 2: Main Theorem `thm:th:main` -/

/-- Typed identity helper for Part (1) of Theorem `thm:th:main` at `l = 0, t = 0`. -/
theorem thm_main_part1_zero {n : ℕ} (h0 : 0 ≤ 2 * n) (ht0 : 0 ≤ min 0 (2 * n - 0))
    (hev0 : Even (0 - 0)) {b : BoundedSSYT (2 * n) (vertical 0)} (hb : IsSymplectic b) :
    invRedCol h0 ht0 hev0 hb = b := by
  apply toColFinset_injective
  rw [toColFinset_invRedCol]
  have hb0 : toColFinset b = ∅ := card_eq_zero.mp (card_toColFinset b)
  rw [hb0, invRedFinset_empty, range_zero]

/-- Typed identity helper for Part (1) of Theorem `thm:th:main` at `l = 1, t = 1`. -/
theorem thm_main_part1_one {n : ℕ} (h1 : 1 ≤ 2 * n) (ht1 : 1 ≤ min 1 (2 * n - 1))
    (hev1 : Even (1 - 1)) {b : BoundedSSYT (2 * n) (vertical 1)} (hb : IsSymplectic b) :
    invRedCol h1 ht1 hev1 hb = b := by
  have hspec := thm_composition_one b
  exact (invRedCol_eq_of_redCol h1 ht1 hev1 hb hspec.2).symm

/-- Part (1) of Theorem `thm:th:main`: for `l = 0` or `l = 1`, `t = l`, every column is
symplectic, and `invRedCol` is the identity. -/
theorem thm_main_part1 {n l t : ℕ} (hl : l ≤ 2 * n) (ht : t ≤ min l (2 * n - l))
    (hev : Even (l - t)) {b : BoundedSSYT (2 * n) (vertical t)} (hb : IsSymplectic b) :
    (l = 0 → t = 0 ∧ toColFinset (invRedCol hl ht hev hb) = toColFinset b ∧ toColFinset b = ∅) ∧
    (l = 1 → t = 1 ∧ toColFinset (invRedCol hl ht hev hb) = toColFinset b) ∧
    (∀ T : BoundedSSYT (2 * n) (vertical 0), IsSymplectic T) ∧
    (∀ T : BoundedSSYT (2 * n) (vertical 1), IsSymplectic T) := by
  refine ⟨?_, ?_, isSymplectic_vertical_zero, isSymplectic_vertical_one⟩
  · rintro rfl
    have ht0 : t = 0 := by omega
    subst ht0
    have hb0 : toColFinset b = ∅ := card_eq_zero.mp (card_toColFinset b)
    rw [toColFinset_invRedCol, hb0, invRedFinset_empty, range_zero]
    exact ⟨rfl, rfl, rfl⟩
  · rintro rfl
    have ht1 : t = 1 := by
      by_contra hne
      have ht0 : t = 0 := by omega
      subst ht0
      exact absurd hev (by decide)
    subst ht1
    rw [thm_main_part1_one hl ht hev hb]
    exact ⟨rfl, rfl⟩

/-- Typed identity helper for Part (2) of Theorem `thm:th:main` at `l = 2, t = 2`. -/
theorem thm_main_part2_two {n : ℕ} (h2 : 2 ≤ 2 * n) (ht2 : 2 ≤ min 2 (2 * n - 2))
    (hev2 : Even (2 - 2)) {b : BoundedSSYT (2 * n) (vertical 2)} (hb : IsSymplectic b) :
    invRedCol h2 ht2 hev2 hb = b := by
  have hnot : ¬ (b.1 0 0 = 0 ∧ b.1 1 0 = 1) := (isSymplectic_vertical_two_iff b).mp hb
  have hb_ne : toColFinset b ≠ {0, 1} := by
    intro heq
    apply hnot
    have hm0 : b.1 0 0 ∈ ({0, 1} : Finset ℕ) :=
      heq ▸ (mem_toColFinset b).mpr ⟨0, by decide, rfl⟩
    have hm1 : b.1 1 0 ∈ ({0, 1} : Finset ℕ) :=
      heq ▸ (mem_toColFinset b).mpr ⟨1, by decide, rfl⟩
    have hlt := b.strictMono_colZero (by decide : 0 < 1) (by simp)
    simp only [mem_insert, mem_singleton] at hm0 hm1
    omega
  have hcomp := thm_composition_two b
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hb_ne)] at hcomp
  exact (invRedCol_eq_of_redCol h2 ht2 hev2 hb hcomp).symm

/-- Part (2) of Theorem `thm:th:main`: for `l = 2`, either `t = 0` (`invRedCol ∅ = {0, 1}`),
or `t = 2` (`b ≠ {0, 1}` and `invRedCol b = b`). -/
theorem thm_main_part2 {n l t : ℕ} (hl : l ≤ 2 * n) (ht : t ≤ min l (2 * n - l))
    (hev : Even (l - t)) {b : BoundedSSYT (2 * n) (vertical t)} (hb : IsSymplectic b)
    (hl2 : l = 2) :
    (t = 0 ∨ t = 2) ∧
    (t = 0 → toColFinset b = ∅ ∧ toColFinset (invRedCol hl ht hev hb) = {0, 1}) ∧
    (t = 2 → toColFinset b ≠ {0, 1} ∧ toColFinset (invRedCol hl ht hev hb) = toColFinset b) ∧
    (∀ T : BoundedSSYT (2 * n) (vertical 2), IsSymplectic T ↔ toColFinset T ≠ {0, 1}) := by
  subst hl2
  have h_even_t : t = 0 ∨ t = 2 := by
    rcases le_or_gt t 2 with _ | _
    · rcases Nat.lt_trichotomy t 1 with h0 | h1 | h2
      · exact Or.inl (by omega)
      · subst h1; exact absurd hev (by decide)
      · exact Or.inr (by omega)
    · omega
  have h_iff2 : ∀ T : BoundedSSYT (2 * n) (vertical 2),
      IsSymplectic T ↔ toColFinset T ≠ {0, 1} :=
    fun T ↦ by
      rw [isSymplectic_vertical_two_iff T]
      constructor
      · intro hnot heq
        apply hnot
        have hm0 : T.1 0 0 ∈ ({0, 1} : Finset ℕ) :=
          heq ▸ (mem_toColFinset T).mpr ⟨0, by decide, rfl⟩
        have hm1 : T.1 1 0 ∈ ({0, 1} : Finset ℕ) :=
          heq ▸ (mem_toColFinset T).mpr ⟨1, by decide, rfl⟩
        have hlt := T.strictMono_colZero (by decide : 0 < 1) (by simp)
        simp only [mem_insert, mem_singleton] at hm0 hm1
        omega
      · intro hne ⟨h0, h1⟩
        apply hne
        ext z
        simp only [mem_toColFinset, mem_insert, mem_singleton]
        constructor
        · rintro ⟨i, hi, rfl⟩
          rcases i with _ | _ | i <;> [exact Or.inl h0; exact Or.inr h1; omega]
        · rintro (rfl | rfl)
          · exact ⟨0, by decide, h0⟩
          · exact ⟨1, by decide, h1⟩
  refine ⟨h_even_t, ?_, ?_, h_iff2⟩
  · rintro rfl
    have hb0 : toColFinset b = ∅ := card_eq_zero.mp (card_toColFinset b)
    rw [toColFinset_invRedCol, hb0, invRedFinset_empty]
    exact ⟨rfl, by decide⟩
  · rintro rfl
    exact ⟨(h_iff2 b).mp hb, by rw [thm_main_part2_two hl ht hev hb]⟩

/-- Part (3) of Theorem `thm:th:main`: for `3 ≤ l`, handles `t = 0` (`Even l`,
`invRedCol ∅ = range l`) and `t = 1` (`¬ Even l`) via `\eqref{induczeronethm}` and
`\eqref{inducxxthm}`. -/
theorem thm_main_part3 {n l t : ℕ} (h3 : 3 ≤ l) (hl : l ≤ 2 * n) (ht : t ≤ min l (2 * n - l))
    (hev : Even (l - t)) {b : BoundedSSYT (2 * n) (vertical t)} (hb : IsSymplectic b) :
    (t = 0 → Even l ∧ toColFinset b = ∅ ∧ toColFinset (invRedCol hl ht hev hb) = range l) ∧
    (∀ ht1 : t = 1,
      ¬ Even l ∧
      let b0 : BoundedSSYT (2 * n) (vertical 0) := ofColFinset ∅ (empty_subset _) card_empty
      let a_hat := invRedCol (n := n) (l := l - 1) (t := 0) (by omega) (Nat.zero_le _)
        (by rw [Nat.sub_zero]; rw [ht1] at hev; exact hev)
        (isSymplectic_vertical_zero b0)
      let x := b.1 0 0
      (toColFinset a_hat) = range (l - 1) ∧
      (toColFinset a_hat ⊆ range x ∨ (Even x ∧ x ∈ toColFinset a_hat) ∨
        (¬ Even x ∧ x ∈ toColFinset a_hat)) ∧
      (toColFinset a_hat ⊆ range x →
        toColFinset (invRedCol hl ht hev hb) = insert x (toColFinset a_hat)) ∧
      (Even x ∧ x ∈ toColFinset a_hat →
        toColFinset (invRedCol hl ht hev hb) = ((toColFinset a_hat).erase (x + 1)) ∪ {l - 1, l}) ∧
      (¬ Even x ∧ x ∈ toColFinset a_hat →
        toColFinset (invRedCol hl ht hev hb) =
          ((toColFinset a_hat).erase (x - 1)) ∪ {l - 1, l})) := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    have hev_l : Even l := by simpa using hev
    have hb0 : toColFinset b = ∅ := card_eq_zero.mp (card_toColFinset b)
    rw [toColFinset_invRedCol, hb0, invRedFinset_empty]
    exact ⟨hev_l, rfl, rfl⟩
  · rintro rfl
    have hodd : ¬ Even l := by
      have h1 : Even (l - 1) := by simpa using hev
      rw [Nat.even_iff] at h1 ⊢
      omega
    have hb_eq : toColFinset b = {b.1 0 0} := by
      ext z
      rw [mem_toColFinset, mem_singleton]
      constructor
      · rintro ⟨i, hi, rfl⟩
        obtain rfl : i = 0 := by omega
        rfl
      · rintro rfl
        exact ⟨0, by decide, rfl⟩
    have hind := invRedFinset_card_one_eq_induc (n := n) (l := l) (x := b.1 0 0) h3 hodd
    have ha_hat_eq :
        toColFinset (invRedCol (n := n) (l := l - 1) (t := 0) (by omega) (Nat.zero_le _)
          (by rw [Nat.sub_zero]; exact hev) (isSymplectic_vertical_zero
            (ofColFinset ∅ (empty_subset _) card_empty))) =
        invRedFinset n (l - 1) ∅ := by
      rw [toColFinset_invRedCol, toColFinset_ofColFinset]
    rw [toColFinset_invRedCol, hb_eq]
    dsimp only
    rw [ha_hat_eq]
    exact ⟨hodd, hind.1, hind.2.1, hind.2.2.2.1, hind.2.2.2.2.1, hind.2.2.2.2.2⟩

/-- Part (4), first bullet of Theorem `thm:th:main`: for `3 ≤ l`, `2 ≤ t`, and
`¬ hasParityFixedSuffix (toColFinset b)`, `a_hat = invRedCol b'` satisfies `\eqref{inducthm}` and
all six mutually exclusive exhaustive branches of `\eqref{rankmain}`. -/
theorem thm_main_part4_no_suffix {n l t : ℕ} (h3 : 3 ≤ l) (h2 : 2 ≤ t) (hl : l ≤ 2 * n)
    (ht : t ≤ min l (2 * n - l)) (hev : Even (l - t)) {b : BoundedSSYT (2 * n) (vertical t)}
    (hb : IsSymplectic b) (hnotsuf : ¬ hasParityFixedSuffix (toColFinset b)) :
    let b_t := b.1 (t - 1) 0
    let b_prev := b.1 (t - 2) 0
    let b' : BoundedSSYT (2 * n) (vertical (t - 1)) :=
      ofColFinset ((toColFinset b).erase b_t)
        ((erase_subset _ _).trans (toColFinset_subset_range b))
        (by
          rw [card_erase_of_mem ((mem_toColFinset b).mpr ⟨t - 1, by omega, rfl⟩),
            card_toColFinset b])
    ∃ (hl' : l - 1 ≤ 2 * n) (ht' : t - 1 ≤ min (l - 1) (2 * n - (l - 1)))
      (hev' : Even ((l - 1) - (t - 1))) (hb' : IsSymplectic b'),
      let a_hat := invRedCol hl' ht' hev' hb'
      let a := invRedCol hl ht hev hb
      ∃ s : ℕ, Even s ∧
        (toColFinset a_hat =
          if ¬ Even b_prev then
            (toColFinset a_hat).filter (· < b_prev) ∪ {b_prev} ∪ Icc (b_prev + 1) (b_prev + s)
          else
            (toColFinset a_hat).filter (· < b_prev) ∪ {b_prev} ∪
              Icc (b_prev + 2) (b_prev + 1 + s)) ∧
        ((toColFinset a_hat).filter (· ≤ b_prev)).card + s = l - 1 ∧
        ((toColFinset a_hat ⊆ range b_t ∧ Even b_t) ∨
         (b_t ∈ toColFinset a_hat ∧ ¬ Even b_prev ∧ Even b_t) ∨
         (b_t ∈ toColFinset a_hat ∧ Even b_prev ∧ Even b_t) ∨
         (toColFinset a_hat ⊆ range (b_t - 1) ∧ b_prev < b_t - 1 ∧ ¬ Even b_t) ∨
         (paritySwap b_t ∈ toColFinset a_hat ∧ b_prev < b_t - 1 ∧ ¬ Even b_prev ∧ ¬ Even b_t) ∨
         (paritySwap b_t ∈ toColFinset a_hat ∧ b_prev < b_t - 1 ∧ Even b_prev ∧ ¬ Even b_t)) ∧
        (toColFinset a_hat ⊆ range b_t → Even b_t →
          toColFinset a = insert b_t (toColFinset a_hat)) ∧
        (b_t ∈ toColFinset a_hat → ¬ Even b_prev → Even b_t →
          toColFinset a =
            (toColFinset a_hat).erase (paritySwap b_t) ∪ Icc (b_prev + 1 + s) (b_prev + 2 + s)) ∧
        (b_t ∈ toColFinset a_hat → Even b_prev → Even b_t →
          toColFinset a =
            (toColFinset a_hat).erase (paritySwap b_t) ∪ Icc (b_prev + 2 + s) (b_prev + 3 + s)) ∧
        (toColFinset a_hat ⊆ range (b_t - 1) → b_prev < b_t - 1 → ¬ Even b_t →
          toColFinset a = insert b_t (toColFinset a_hat)) ∧
        (paritySwap b_t ∈ toColFinset a_hat → b_prev < b_t - 1 → ¬ Even b_prev → ¬ Even b_t →
          toColFinset a =
            (toColFinset a_hat).erase (paritySwap b_t) ∪ Icc (b_prev + s + 1) (b_prev + s + 2)) ∧
        (paritySwap b_t ∈ toColFinset a_hat → b_prev < b_t - 1 → Even b_prev → ¬ Even b_t →
          toColFinset a =
            (toColFinset a_hat).erase (paritySwap b_t) ∪
              Icc (b_prev + s + 2) (b_prev + s + 3)) := by
  intro b_t b_prev b'
  have hb_helper := invRedCol_toColFinset_erase_max_eq (l := l) h2 hb
  have hl' : l - 1 ≤ 2 * n := by omega
  have ht' : t - 1 ≤ min (l - 1) (2 * n - (l - 1)) := by omega
  have hev' : Even ((l - 1) - (t - 1)) := by rwa [show (l - 1) - (t - 1) = l - t by omega]
  have hb' : IsSymplectic b' := hb_helper.1
  refine ⟨hl', ht', hev', hb', ?_⟩
  have hcast : ∀ (l' : ℕ) (hl'_eq : l' + 1 = l),
      let a_hat := invRedCol hl' ht' hev' hb'
      let a := invRedCol hl ht hev hb
      ∃ s : ℕ, Even s ∧
        (toColFinset a_hat =
          if ¬ Even b_prev then
            (toColFinset a_hat).filter (· < b_prev) ∪ {b_prev} ∪ Icc (b_prev + 1) (b_prev + s)
          else
            (toColFinset a_hat).filter (· < b_prev) ∪ {b_prev} ∪
              Icc (b_prev + 2) (b_prev + 1 + s)) ∧
        ((toColFinset a_hat).filter (· ≤ b_prev)).card + s = l - 1 ∧
        ((toColFinset a_hat ⊆ range b_t ∧ Even b_t) ∨
         (b_t ∈ toColFinset a_hat ∧ ¬ Even b_prev ∧ Even b_t) ∨
         (b_t ∈ toColFinset a_hat ∧ Even b_prev ∧ Even b_t) ∨
         (toColFinset a_hat ⊆ range (b_t - 1) ∧ b_prev < b_t - 1 ∧ ¬ Even b_t) ∨
         (paritySwap b_t ∈ toColFinset a_hat ∧ b_prev < b_t - 1 ∧ ¬ Even b_prev ∧ ¬ Even b_t) ∨
         (paritySwap b_t ∈ toColFinset a_hat ∧ b_prev < b_t - 1 ∧ Even b_prev ∧ ¬ Even b_t)) ∧
        (toColFinset a_hat ⊆ range b_t → Even b_t →
          toColFinset a = insert b_t (toColFinset a_hat)) ∧
        (b_t ∈ toColFinset a_hat → ¬ Even b_prev → Even b_t →
          toColFinset a =
            (toColFinset a_hat).erase (paritySwap b_t) ∪ Icc (b_prev + 1 + s) (b_prev + 2 + s)) ∧
        (b_t ∈ toColFinset a_hat → Even b_prev → Even b_t →
          toColFinset a =
            (toColFinset a_hat).erase (paritySwap b_t) ∪ Icc (b_prev + 2 + s) (b_prev + 3 + s)) ∧
        (toColFinset a_hat ⊆ range (b_t - 1) → b_prev < b_t - 1 → ¬ Even b_t →
          toColFinset a = insert b_t (toColFinset a_hat)) ∧
        (paritySwap b_t ∈ toColFinset a_hat → b_prev < b_t - 1 → ¬ Even b_prev → ¬ Even b_t →
          toColFinset a =
            (toColFinset a_hat).erase (paritySwap b_t) ∪ Icc (b_prev + s + 1) (b_prev + s + 2)) ∧
        (paritySwap b_t ∈ toColFinset a_hat → b_prev < b_t - 1 → Even b_prev → ¬ Even b_t →
          toColFinset a =
            (toColFinset a_hat).erase (paritySwap b_t) ∪
              Icc (b_prev + s + 2) (b_prev + s + 3)) := by
    rintro l' rfl
    have hns := invRedFinset_no_suffix_spec hl (toColFinset_subset_range b)
      ((isSymplectic_iff_isSymplecticFinset b).mp hb) (by rw [card_toColFinset b]; exact h2)
      (by rwa [card_toColFinset b]) (by rwa [card_toColFinset b]) hnotsuf
    have hne : (toColFinset b).Nonempty := card_pos.mp (by rw [card_toColFinset b]; omega)
    have hmax : (toColFinset b).max' hne = b_t := max'_toColFinset_eq (by omega) b hne
    have hne' : ((toColFinset b).erase b_t).Nonempty := card_pos.mp (by
      rw [card_erase_of_mem ((mem_toColFinset b).mpr ⟨t - 1, by omega, rfl⟩),
        card_toColFinset b]
      omega)
    have hmax' : ((toColFinset b).erase b_t).max' hne' = b_prev := by
      refine le_antisymm (max'_le _ _ _ fun z hz ↦ ?_) (le_max' _ _ ?_)
      · obtain ⟨i, hi, rfl⟩ := (mem_toColFinset b).mp (mem_of_mem_erase hz)
        have hne_i : b.1 i 0 ≠ b_t := (mem_erase.mp hz).1
        have hi_lt : i < t - 1 := Nat.lt_of_le_of_ne (by omega) fun heq ↦
          hne_i (by rw [heq])
        have hle : i ≤ t - 2 := by omega
        rcases eq_or_lt_of_le hle with rfl | hlt2
        · exact le_rfl
        · exact (b.strictMono_colZero hlt2 (by omega)).le
      · exact mem_erase.mpr ⟨(b.strictMono_colZero (by omega : t - 2 < t - 1) (by omega)).ne,
          (mem_toColFinset b).mpr ⟨t - 2, by omega, rfl⟩⟩
    have ha_hat_eq : toColFinset (invRedCol hl' ht' hev' hb') =
        invRedFinset n l' ((toColFinset b).erase b_t) := by
      simpa only [Nat.add_sub_cancel] using hb_helper.2 hl' ht' hev' hb'
    have ha_eq : toColFinset (invRedCol hl ht hev hb) =
        invRedFinset n (l' + 1) (toColFinset b) := toColFinset_invRedCol hl ht hev hb
    rcases hns with ⟨_, _, _, s, hs_even, ha_ind, hsum, h_out, h_in, hev_iff⟩
    simp only [hmax, hmax'] at ha_ind hsum h_out h_in hev_iff
    rw [← ha_hat_eq] at ha_ind hsum h_out h_in hev_iff
    rw [← ha_eq] at h_out h_in
    have hlt_prev : b_prev < b_t := b.strictMono_colZero (by omega) (by omega)
    have hpart :
        (toColFinset (invRedCol hl' ht' hev' hb') ⊆ range b_t ∧ Even b_t) ∨
        (b_t ∈ toColFinset (invRedCol hl' ht' hev' hb') ∧ ¬ Even b_prev ∧ Even b_t) ∨
        (b_t ∈ toColFinset (invRedCol hl' ht' hev' hb') ∧ Even b_prev ∧ Even b_t) ∨
        (toColFinset (invRedCol hl' ht' hev' hb') ⊆ range (b_t - 1) ∧
          b_prev < b_t - 1 ∧ ¬ Even b_t) ∨
        (paritySwap b_t ∈ toColFinset (invRedCol hl' ht' hev' hb') ∧ b_prev < b_t - 1 ∧
          ¬ Even b_prev ∧ ¬ Even b_t) ∨
        (paritySwap b_t ∈ toColFinset (invRedCol hl' ht' hev' hb') ∧ b_prev < b_t - 1 ∧
          Even b_prev ∧ ¬ Even b_t) := by
      by_cases hev_bt : Even b_t
      · by_cases hx : paritySwap b_t ∈ toColFinset (invRedCol hl' ht' hev' hb')
        · have hbt_in := (hev_iff hev_bt).mpr hx
          by_cases hp : Even b_prev
          · exact Or.inr (Or.inr (Or.inl ⟨hbt_in, hp, hev_bt⟩))
          · exact Or.inr (Or.inl ⟨hbt_in, hp, hev_bt⟩)
        · exact Or.inl ⟨(h_out hx).2.1 hev_bt, hev_bt⟩
      · have hnot_pred : b_t - 1 ∉ toColFinset b := by
          intro hm
          exact hnotsuf ((hasParityFixedSuffix_iff hne).mpr ⟨hmax ▸ hev_bt, hmax ▸ hm⟩)
        have hprev_mem : b_prev ∈ toColFinset b :=
          (mem_toColFinset b).mpr ⟨t - 2, by omega, rfl⟩
        have hprev_lt : b_prev < b_t - 1 := by
          have hne_pred : b_prev ≠ b_t - 1 := fun h ↦ hnot_pred (h ▸ hprev_mem)
          omega
        by_cases hx : paritySwap b_t ∈ toColFinset (invRedCol hl' ht' hev' hb')
        · by_cases hp : Even b_prev
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx, hprev_lt, hp, hev_bt⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hprev_lt, hp, hev_bt⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(h_out hx).2.2 hev_bt, hprev_lt, hev_bt⟩)))
    refine ⟨s, hs_even, ha_ind, hsum, hpart, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hsub hev_bt
      have hx_not : paritySwap b_t ∉ toColFinset (invRedCol hl' ht' hev' hb') := fun hx ↦
        lt_irrefl b_t (mem_range.mp (hsub ((hev_iff hev_bt).mpr hx)))
      exact (h_out hx_not).1
    · intro hbt_in hodd_p hev_bt
      have hx : paritySwap b_t ∈ toColFinset (invRedCol hl' ht' hev' hb') :=
        (hev_iff hev_bt).mp hbt_in
      have h1 := (h_in hx).1
      rwa [ite_eq_left_iff.mpr (fun h ↦ absurd hodd_p h)] at h1
    · intro hbt_in hev_p hev_bt
      have hx : paritySwap b_t ∈ toColFinset (invRedCol hl' ht' hev' hb') :=
        (hev_iff hev_bt).mp hbt_in
      have h1 := (h_in hx).1
      rwa [ite_eq_right_iff.mpr (fun h ↦ absurd hev_p h)] at h1
    · intro hsub _ hodd_bt
      have hx_not : paritySwap b_t ∉ toColFinset (invRedCol hl' ht' hev' hb') := fun hx ↦ by
        rw [paritySwap_of_odd hodd_bt] at hx
        exact lt_irrefl (b_t - 1) (mem_range.mp (hsub hx))
      exact (h_out hx_not).1
    · intro hx _ hodd_p _
      have h1 := (h_in hx).1
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hodd_p h)] at h1
      simpa only [Nat.add_assoc, Nat.add_comm 1 s, Nat.add_comm 2 s] using h1
    · intro hx _ hev_p _
      have h1 := (h_in hx).1
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd hev_p h)] at h1
      simpa only [Nat.add_assoc, Nat.add_comm 2 s, Nat.add_comm 3 s] using h1
  exact hcast (l - 1) (by omega)

/-- Part (4), second bullet of Theorem `thm:th:main`: for `3 ≤ l`, `2 ≤ t`, and
`hasParityFixedSuffix (toColFinset b)`, `b_bar` is symplectic of rank `t - 1` and `a_bar = invRedCol
b_bar` satisfies `\eqref{hat2thm}`. -/
theorem thm_main_part4_suffix {n l t : ℕ} (h3 : 3 ≤ l) (h2 : 2 ≤ t) (hl : l ≤ 2 * n)
    (ht : t ≤ min l (2 * n - l)) (hev : Even (l - t)) {b : BoundedSSYT (2 * n) (vertical t)}
    (hb : IsSymplectic b) (hsuf : hasParityFixedSuffix (toColFinset b)) :
    let b_t := b.1 (t - 1) 0
    let r := maxSuffixIntervalLen b
    let B_bar := bBarFinset (toColFinset b) b_t r
    1 ≤ r ∧ r < t ∧ ¬ Even b_t ∧ 2 ≤ b_t - r ∧
      Icc (b_t - r) b_t ⊆ toColFinset b ∧ b_t - r - 1 ∉ toColFinset b ∧
      (r + 1 < t →
        b.1 (t - r - 2) 0 < b_t - r - 1 ∧ b_t - r - 1 < b_t - r ∧
          b_t - r = b.1 (t - r - 1) 0) ∧
      B_bar = ((toColFinset b).erase b_t).erase (paritySwap b_t) ∪ {b_t - r - 1} ∧
      B_bar = (toColFinset b).filter (· < b_t - r - 1) ∪ Icc (b_t - r - 1) (b_t - 2) ∧
      ∃ (hb_bar_sub : B_bar ⊆ range (2 * n)) (hb_bar_card : B_bar.card = t - 1),
        let b_bar : BoundedSSYT (2 * n) (vertical (t - 1)) :=
          ofColFinset B_bar hb_bar_sub hb_bar_card
        ∃ (hl' : l - 1 ≤ 2 * n) (ht' : t - 1 ≤ min (l - 1) (2 * n - (l - 1)))
          (hev' : Even ((l - 1) - (t - 1))) (hb_bar : IsSymplectic b_bar),
          let a_bar := invRedCol hl' ht' hev' hb_bar
          let a := invRedCol hl ht hev hb
          ∃ s : ℕ, Even s ∧
            toColFinset a_bar =
              (toColFinset a_bar).filter (· < b_t - r - 1) ∪ Icc (b_t - r - 1) (b_t - 2 + s) ∧
            ((toColFinset a_bar).filter (· < b_t - r - 1)).card + r + s = l - 1 ∧
            toColFinset a =
              ((toColFinset a_bar).erase (b_t - r - 1)) ∪
                Icc (b_t - 2 + s + 1) (b_t - 2 + s + 2) := by
  intro b_t r B_bar
  have hne : (toColFinset b).Nonempty := card_pos.mp (by rw [card_toColFinset b]; omega)
  have hmax : (toColFinset b).max' hne = b_t := max'_toColFinset_eq (by omega) b hne
  have hr_eq : maxSuffixIntervalLenFinset (toColFinset b) = r :=
    maxSuffixIntervalLenFinset_toColFinset (by omega) b
  have hcast : ∀ (l' : ℕ) (hl'_eq : l' + 1 = l),
      1 ≤ r ∧ r < t ∧ ¬ Even b_t ∧ 2 ≤ b_t - r ∧
        Icc (b_t - r) b_t ⊆ toColFinset b ∧ b_t - r - 1 ∉ toColFinset b ∧
        (r + 1 < t →
          b.1 (t - r - 2) 0 < b_t - r - 1 ∧ b_t - r - 1 < b_t - r ∧
            b_t - r = b.1 (t - r - 1) 0) ∧
        B_bar = ((toColFinset b).erase b_t).erase (paritySwap b_t) ∪ {b_t - r - 1} ∧
        B_bar = (toColFinset b).filter (· < b_t - r - 1) ∪ Icc (b_t - r - 1) (b_t - 2) ∧
        ∃ (hb_bar_sub : B_bar ⊆ range (2 * n)) (hb_bar_card : B_bar.card = t - 1),
          let b_bar : BoundedSSYT (2 * n) (vertical (t - 1)) :=
            ofColFinset B_bar hb_bar_sub hb_bar_card
          ∃ (hl' : l - 1 ≤ 2 * n) (ht' : t - 1 ≤ min (l - 1) (2 * n - (l - 1)))
            (hev' : Even ((l - 1) - (t - 1))) (hb_bar : IsSymplectic b_bar),
            let a_bar := invRedCol hl' ht' hev' hb_bar
            let a := invRedCol hl ht hev hb
            ∃ s : ℕ, Even s ∧
              toColFinset a_bar =
                (toColFinset a_bar).filter (· < b_t - r - 1) ∪ Icc (b_t - r - 1) (b_t - 2 + s) ∧
              ((toColFinset a_bar).filter (· < b_t - r - 1)).card + r + s = l - 1 ∧
              toColFinset a =
                ((toColFinset a_bar).erase (b_t - r - 1)) ∪
                  Icc (b_t - 2 + s + 1) (b_t - 2 + s + 2) := by
    rintro l' rfl
    have hs := invRedFinset_suffix_spec hl (toColFinset_subset_range b)
      ((isSymplectic_iff_isSymplecticFinset b).mp hb) (by rw [card_toColFinset b]; exact h2)
      (by rwa [card_toColFinset b]) (by rwa [card_toColFinset b]) hsuf
    simp only [hmax, hr_eq, card_toColFinset b] at hs
    rcases hs with ⟨⟨hr1, hr_lt, hbr, hIcc, hmiss⟩, ⟨hodd_bt, _⟩, _,
      ⟨hB_bar_sub, hB_bar_sym, _, _⟩, _, s, hs_even, ha_bar_eq, ha_bar_sum, ha_eq⟩
    have hB_bar_card : B_bar.card = t - 1 :=
      bBarFinset_card (card_toColFinset b) hr1 hbr hIcc hmiss
    have hIneq : r + 1 < t →
        b.1 (t - r - 2) 0 < b_t - r - 1 ∧ b_t - r - 1 < b_t - r ∧
          b_t - r = b.1 (t - r - 1) 0 := fun hr1t ↦ by
      have h_eq := colEntry_sub_eq_of_Icc_subset hr_lt b hIcc (by omega) r le_rfl
      have h_eq' : b.1 (t - r - 1) 0 = b_t - r := by
        rwa [show t - 1 - r = t - r - 1 by omega] at h_eq
      have hlt_b : b.1 (t - r - 2) 0 < b.1 (t - r - 1) 0 :=
        b.strictMono_colZero (by omega) (by omega)
      have hmem2 : b.1 (t - r - 2) 0 ∈ toColFinset b :=
        (mem_toColFinset b).mpr ⟨t - r - 2, by omega, rfl⟩
      have hne2 : b.1 (t - r - 2) 0 ≠ b_t - r - 1 := fun h ↦ hmiss (h ▸ hmem2)
      exact ⟨by omega, by omega, h_eq'.symm⟩
    have hB_bar_er :
        B_bar = ((toColFinset b).erase b_t).erase (paritySwap b_t) ∪ {b_t - r - 1} := by
      dsimp only [B_bar]
      rw [bBarFinset_def, paritySwap_of_odd hodd_bt, erase_right_comm]
    have hB_bar_flt :
        B_bar = (toColFinset b).filter (· < b_t - r - 1) ∪ Icc (b_t - r - 1) (b_t - 2) :=
      bBarFinset_eq_filter_union_Icc hr1 hbr hIcc hmiss fun z hz ↦
        hmax ▸ le_max' (toColFinset b) z hz
    have hl' : l' ≤ 2 * n := by omega
    have ht' : t - 1 ≤ min l' (2 * n - l') := by omega
    have hev' : Even (l' - (t - 1)) := by rwa [show l' - (t - 1) = l' + 1 - t by omega]
    have hb_bar : IsSymplectic (ofColFinset B_bar hB_bar_sub hB_bar_card) := by
      rwa [isSymplectic_iff_isSymplecticFinset, toColFinset_ofColFinset]
    have ha_bar_set :
        toColFinset (invRedCol hl' ht' hev' hb_bar) = invRedFinset n l' B_bar := by
      rw [toColFinset_invRedCol, toColFinset_ofColFinset]
    have ha_set : toColFinset (invRedCol hl ht hev hb) =
        invRedFinset n (l' + 1) (toColFinset b) := toColFinset_invRedCol hl ht hev hb
    have hpair_eq :
        ({b_t - 2 + s + 1, b_t - 2 + s + 2} : Finset ℕ) =
          Icc (b_t - 2 + s + 1) (b_t - 2 + s + 2) := by
      ext z; simp only [mem_insert, mem_singleton, mem_Icc]; omega
    refine ⟨hr1, hr_lt, hodd_bt, hbr, hIcc, hmiss, hIneq, hB_bar_er, hB_bar_flt,
      hB_bar_sub, hB_bar_card, hl', ht', hev', hb_bar, s, hs_even, ?_, ?_, ?_⟩
    · rwa [ha_bar_set]
    · rwa [ha_bar_set]
    · rw [ha_set, ha_eq, ← ha_bar_set, hpair_eq]
  exact hcast (l - 1) (by omega)

/-- Main Theorem (`thm:th:main`) of `arXiv:2607.25976`: explicit characterization of the inverse
symplectic column reduction map `invRedCol` across `l = 0, 1`, `l = 2`, `l ≥ 3` with `t = 0, 1`,
and `l ≥ 3, t ≥ 2` split into the non-suffix (`\eqref{inducthm}`, `\eqref{rankmain}`) and
parity-fixed suffix (`\eqref{hat2thm}`) regimes. -/
theorem thm_main {n l t : ℕ} (hl : l ≤ 2 * n) (ht : t ≤ min l (2 * n - l))
    (hev : Even (l - t)) {b : BoundedSSYT (2 * n) (vertical t)} (hb : IsSymplectic b) :
    ((l = 0 → t = 0 ∧ toColFinset (invRedCol hl ht hev hb) = toColFinset b ∧ toColFinset b = ∅) ∧
     (l = 1 → t = 1 ∧ toColFinset (invRedCol hl ht hev hb) = toColFinset b) ∧
     (∀ T : BoundedSSYT (2 * n) (vertical 0), IsSymplectic T) ∧
     (∀ T : BoundedSSYT (2 * n) (vertical 1), IsSymplectic T)) ∧
    (l = 2 →
      (t = 0 ∨ t = 2) ∧
      (t = 0 → toColFinset b = ∅ ∧ toColFinset (invRedCol hl ht hev hb) = {0, 1}) ∧
      (t = 2 → toColFinset b ≠ {0, 1} ∧ toColFinset (invRedCol hl ht hev hb) = toColFinset b) ∧
      (∀ T : BoundedSSYT (2 * n) (vertical 2), IsSymplectic T ↔ toColFinset T ≠ {0, 1})) ∧
    (3 ≤ l →
      (t = 0 → Even l ∧ toColFinset b = ∅ ∧ toColFinset (invRedCol hl ht hev hb) = range l) ∧
      (∀ ht1 : t = 1, ¬ Even l ∧
        let b0 : BoundedSSYT (2 * n) (vertical 0) := ofColFinset ∅ (empty_subset _) card_empty
        let a_hat := invRedCol (n := n) (l := l - 1) (t := 0) (by omega) (Nat.zero_le _)
          (by rw [Nat.sub_zero]; rw [ht1] at hev; exact hev)
          (isSymplectic_vertical_zero b0)
        let x := b.1 0 0
        (toColFinset a_hat) = range (l - 1) ∧
        (toColFinset a_hat ⊆ range x ∨ (Even x ∧ x ∈ toColFinset a_hat) ∨
          (¬ Even x ∧ x ∈ toColFinset a_hat)) ∧
        (toColFinset a_hat ⊆ range x →
          toColFinset (invRedCol hl ht hev hb) = insert x (toColFinset a_hat)) ∧
        (Even x ∧ x ∈ toColFinset a_hat →
          toColFinset (invRedCol hl ht hev hb) = ((toColFinset a_hat).erase (x + 1)) ∪ {l - 1, l}) ∧
        (¬ Even x ∧ x ∈ toColFinset a_hat →
          toColFinset (invRedCol hl ht hev hb) =
            ((toColFinset a_hat).erase (x - 1)) ∪ {l - 1, l}))) ∧
    (3 ≤ l → 2 ≤ t →
      (¬ hasParityFixedSuffix (toColFinset b) →
        ∃ (b' : BoundedSSYT (2 * n) (vertical (t - 1))) (hl' : l - 1 ≤ 2 * n)
          (ht' : t - 1 ≤ min (l - 1) (2 * n - (l - 1))) (hev' : Even ((l - 1) - (t - 1)))
          (hb' : IsSymplectic b'),
          toColFinset b' = (toColFinset b).erase (b.1 (t - 1) 0) ∧
          let b_t := b.1 (t - 1) 0
          let b_prev := b.1 (t - 2) 0
          let a_hat := invRedCol hl' ht' hev' hb'
          let a := invRedCol hl ht hev hb
          ∃ s : ℕ, Even s ∧
            (toColFinset a_hat =
              if ¬ Even b_prev then
                (toColFinset a_hat).filter (· < b_prev) ∪ {b_prev} ∪ Icc (b_prev + 1) (b_prev + s)
              else
                (toColFinset a_hat).filter (· < b_prev) ∪ {b_prev} ∪
                  Icc (b_prev + 2) (b_prev + 1 + s)) ∧
            ((toColFinset a_hat).filter (· ≤ b_prev)).card + s = l - 1 ∧
            ((toColFinset a_hat ⊆ range b_t ∧ Even b_t) ∨
             (b_t ∈ toColFinset a_hat ∧ ¬ Even b_prev ∧ Even b_t) ∨
             (b_t ∈ toColFinset a_hat ∧ Even b_prev ∧ Even b_t) ∨
             (toColFinset a_hat ⊆ range (b_t - 1) ∧ b_prev < b_t - 1 ∧ ¬ Even b_t) ∨
             (paritySwap b_t ∈ toColFinset a_hat ∧ b_prev < b_t - 1 ∧
               ¬ Even b_prev ∧ ¬ Even b_t) ∨
             (paritySwap b_t ∈ toColFinset a_hat ∧ b_prev < b_t - 1 ∧
               Even b_prev ∧ ¬ Even b_t)) ∧
            (toColFinset a_hat ⊆ range b_t → Even b_t →
              toColFinset a = insert b_t (toColFinset a_hat)) ∧
            (b_t ∈ toColFinset a_hat → ¬ Even b_prev → Even b_t →
              toColFinset a =
                (toColFinset a_hat).erase (paritySwap b_t) ∪
                  Icc (b_prev + 1 + s) (b_prev + 2 + s)) ∧
            (b_t ∈ toColFinset a_hat → Even b_prev → Even b_t →
              toColFinset a =
                (toColFinset a_hat).erase (paritySwap b_t) ∪
                  Icc (b_prev + 2 + s) (b_prev + 3 + s)) ∧
            (toColFinset a_hat ⊆ range (b_t - 1) → b_prev < b_t - 1 → ¬ Even b_t →
              toColFinset a = insert b_t (toColFinset a_hat)) ∧
            (paritySwap b_t ∈ toColFinset a_hat → b_prev < b_t - 1 → ¬ Even b_prev → ¬ Even b_t →
              toColFinset a =
                (toColFinset a_hat).erase (paritySwap b_t) ∪
                  Icc (b_prev + s + 1) (b_prev + s + 2)) ∧
            (paritySwap b_t ∈ toColFinset a_hat → b_prev < b_t - 1 → Even b_prev → ¬ Even b_t →
              toColFinset a =
                (toColFinset a_hat).erase (paritySwap b_t) ∪
                  Icc (b_prev + s + 2) (b_prev + s + 3))) ∧
      (hasParityFixedSuffix (toColFinset b) →
        let b_t := b.1 (t - 1) 0
        let r := maxSuffixIntervalLen b
        ∃ (b_bar : BoundedSSYT (2 * n) (vertical (t - 1))) (hl' : l - 1 ≤ 2 * n)
          (ht' : t - 1 ≤ min (l - 1) (2 * n - (l - 1))) (hev' : Even ((l - 1) - (t - 1)))
          (hb_bar : IsSymplectic b_bar),
          1 ≤ r ∧ r < t ∧ ¬ Even b_t ∧ 2 ≤ b_t - r ∧
          Icc (b_t - r) b_t ⊆ toColFinset b ∧ b_t - r - 1 ∉ toColFinset b ∧
          (r + 1 < t →
            b.1 (t - r - 2) 0 < b_t - r - 1 ∧ b_t - r - 1 < b_t - r ∧
              b_t - r = b.1 (t - r - 1) 0) ∧
          toColFinset b_bar = ((toColFinset b).erase b_t).erase (paritySwap b_t) ∪ {b_t - r - 1} ∧
          toColFinset b_bar =
            (toColFinset b).filter (· < b_t - r - 1) ∪ Icc (b_t - r - 1) (b_t - 2) ∧
          toColFinset b_bar = bBarFinset (toColFinset b) b_t r ∧
          let a_bar := invRedCol hl' ht' hev' hb_bar
          let a := invRedCol hl ht hev hb
          ∃ s : ℕ, Even s ∧
            toColFinset a_bar =
              (toColFinset a_bar).filter (· < b_t - r - 1) ∪ Icc (b_t - r - 1) (b_t - 2 + s) ∧
            ((toColFinset a_bar).filter (· < b_t - r - 1)).card + r + s = l - 1 ∧
            toColFinset a =
              ((toColFinset a_bar).erase (b_t - r - 1)) ∪
                Icc (b_t - 2 + s + 1) (b_t - 2 + s + 2))) := by
  refine ⟨thm_main_part1 hl ht hev hb, fun hl2 ↦ thm_main_part2 hl ht hev hb hl2,
    fun h3 ↦ thm_main_part3 h3 hl ht hev hb, fun h3 h2 ↦ ⟨fun hnotsuf ↦ ?_, fun hsuf ↦ ?_⟩⟩
  · obtain ⟨hl', ht', hev', hb', s, hs_ev, ha_ind, hsum, hpart, h1, h2, h3, h4, h5, h6⟩ :=
      thm_main_part4_no_suffix h3 h2 hl ht hev hb hnotsuf
    exact ⟨_, hl', ht', hev', hb', toColFinset_ofColFinset _ _ _,
      s, hs_ev, ha_ind, hsum, hpart, h1, h2, h3, h4, h5, h6⟩
  · obtain ⟨hr1, hrt, hodd_bt, hbr, hIcc, hmiss, hIneq, hBer, hBflt, _, _,
        hl', ht', hev', hb_bar, s, hs_ev, hbar_eq, hsum, ha_eq⟩ :=
      thm_main_part4_suffix h3 h2 hl ht hev hb hsuf
    exact ⟨_, hl', ht', hev', hb_bar, hr1, hrt, hodd_bt, hbr, hIcc, hmiss, hIneq,
      (toColFinset_ofColFinset _ _ _).trans hBer, (toColFinset_ofColFinset _ _ _).trans hBflt,
      toColFinset_ofColFinset _ _ _, s, hs_ev, hbar_eq, hsum, ha_eq⟩

/-! ### Part 3: Subsection 4.4 Illustration and Joint Non-Vacuity Witnesses -/

private theorem sort_ge_cons_of_gt {x : ℕ} {s : Finset ℕ} (hx : ∀ z ∈ s, z < x) :
    (insert x s).sort (· ≥ ·) = x :: s.sort (· ≥ ·) :=
  sort_ge_insert_of_gt hx

private theorem remFinset_empty_eq : remFinset (∅ : Finset ℕ) = ∅ := by
  rw [remFinset_def, sort_empty, remRevList_nil]

private theorem redFinset_0236 : redFinset {0, 2, 3, 6} = {0, 6} := by
  have hs6 : ({0, 2, 3, 6} : Finset ℕ).sort (· ≥ ·) = [6, 3, 2, 0] := by
    rw [show ({0, 2, 3, 6} : Finset ℕ) = insert 6 {0, 2, 3} by decide,
      sort_ge_cons_of_gt (by decide)]
    rw [show ({0, 2, 3} : Finset ℕ) = insert 3 {0, 2} by decide,
      sort_ge_cons_of_gt (by decide)]
    rw [show ({0, 2} : Finset ℕ) = insert 2 {0} by decide,
      sort_ge_cons_of_gt (by decide)]
    rw [← insert_empty_eq 0, sort_ge_cons_of_gt (by simp), sort_empty]
  have hrem : remFinset {0, 2, 3, 6} = {2, 3} := by
    rw [remFinset_def, hs6, remRevList_cons_of_even (by decide), remRevList_cons_cons,
      remRevList_singleton]
    decide
  rw [redFinset_def, hrem]
  decide

private theorem redFinset_pair_24 : redFinset {0, 1, 2, 4} = {2, 4} := by
  have hs : ({0, 1, 2, 4} : Finset ℕ).sort (· ≥ ·) = [4, 2, 1, 0] := by
    rw [show ({0, 1, 2, 4} : Finset ℕ) = insert 4 {0, 1, 2} by decide,
      sort_ge_cons_of_gt (by decide)]
    rw [show ({0, 1, 2} : Finset ℕ) = insert 2 {0, 1} by decide,
      sort_ge_cons_of_gt (by decide)]
    rw [show ({0, 1} : Finset ℕ) = insert 1 {0} by decide, sort_ge_cons_of_gt (by decide)]
    rw [← insert_empty_eq 0, sort_ge_cons_of_gt (by simp), sort_empty]
  have hrem : remFinset {0, 1, 2, 4} = {0, 1} := by
    rw [remFinset_def, hs, remRevList_cons_of_even (by decide), remRevList_cons_of_even (by decide),
      remRevList_cons_cons, remRevList_nil]
    decide
  rw [redFinset_def, hrem]
  decide

private theorem redFinset_odd_tail (x y u v : ℕ) (hxy : x < y) (hyu : y < u) (huv : u + 1 = v)
    (hv_odd : ¬ Even v) (hv_lt : v < 6) (h_no : ∀ s : Finset ℕ, s = {x, y} → redFinset s = s) :
    remFinset {x, y, u, v} = {u, v} ∧ redFinset {x, y, u, v} = {x, y} := by
  have hne_xu : x < u := hxy.trans hyu
  have hne_yu : y < u := hyu
  have hne_uv : u < v := by omega
  have h1 : ({x, y, u, v} : Finset ℕ) = insert v {x, y, u} := by
    ext z; simp only [mem_insert, mem_singleton]; omega
  have h2 : ({x, y, u} : Finset ℕ) = insert u {x, y} := by
    ext z; simp only [mem_insert, mem_singleton]; omega
  have h3 : ({x, y} : Finset ℕ) = insert y {x} := by
    ext z; simp only [mem_insert, mem_singleton]; omega
  have hs : ({x, y, u, v} : Finset ℕ).sort (· ≥ ·) = [v, u, y, x] := by
    rw [h1, sort_ge_cons_of_gt (fun z hz ↦ by simp only [mem_insert, mem_singleton] at hz; omega)]
    rw [h2, sort_ge_cons_of_gt (fun z hz ↦ by simp only [mem_insert, mem_singleton] at hz; omega)]
    rw [h3, sort_ge_cons_of_gt (fun z hz ↦ by simp only [mem_singleton] at hz; omega)]
    rw [← insert_empty_eq x, sort_ge_cons_of_gt (by simp), sort_empty]
  have hrem_xy : remRevList [y, x] = ∅ := by
    have hsort : ({x, y} : Finset ℕ).sort (· ≥ ·) = [y, x] := by
      rw [h3, sort_ge_cons_of_gt (fun z hz ↦ by simp only [mem_singleton] at hz; omega)]
      rw [← insert_empty_eq x, sort_ge_cons_of_gt (by simp), sort_empty]
    have hred := h_no {x, y} rfl
    rw [redFinset_def, remFinset_def, hsort] at hred
    have hsub : remRevList [y, x] ⊆ ({x, y} : Finset ℕ) := by
      have := remFinset_subset {x, y}
      rwa [remFinset_def, hsort] at this
    ext z
    simp only [Finset.notMem_empty, iff_false]
    intro hz
    have hzm : z ∈ ({x, y} : Finset ℕ) := hsub hz
    have hnot : z ∉ ({x, y} : Finset ℕ) \ remRevList [y, x] := fun hc ↦ (mem_sdiff.mp hc).2 hz
    rw [hred] at hnot
    exact hnot hzm
  have hrem : remFinset {x, y, u, v} = {u, v} := by
    rw [remFinset_def, hs, remRevList_cons_cons, hrem_xy, card_empty]
    have hcond : ¬ Even v ∧ u + 1 = v ∧ v < 2 * ([y, x].length + 1) - 0 :=
      ⟨hv_odd, huv, by simp; omega⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), insert_empty_eq, pair_comm]
  refine ⟨hrem, ?_⟩
  rw [redFinset_def, hrem]
  ext z
  simp only [mem_sdiff, mem_insert, mem_singleton]
  omega

private theorem redFinset_0235 : redFinset {0, 2, 3, 5} = {0, 5} := by
  have hs : ({0, 2, 3, 5} : Finset ℕ).sort (· ≥ ·) = [5, 3, 2, 0] := by
    rw [show ({0, 2, 3, 5} : Finset ℕ) = insert 5 {0, 2, 3} by decide,
      sort_ge_cons_of_gt (by decide)]
    rw [show ({0, 2, 3} : Finset ℕ) = insert 3 {0, 2} by decide,
      sort_ge_cons_of_gt (by decide)]
    rw [show ({0, 2} : Finset ℕ) = insert 2 {0} by decide,
      sort_ge_cons_of_gt (by decide)]
    rw [← insert_empty_eq 0, sort_ge_cons_of_gt (by simp), sort_empty]
  have hrem : remFinset {0, 2, 3, 5} = {2, 3} := by
    rw [remFinset_def, hs, remRevList_cons_cons]
    have hnot : ¬ (¬ Even 5 ∧ 3 + 1 = 5 ∧ 5 < 2 * ([2, 0].length + 1) - (remRevList [2, 0]).card) :=
      by intro h; omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), remRevList_cons_cons, remRevList_singleton]
    decide
  rw [redFinset_def, hrem]
  decide

private theorem redFinset_invRedCol_of_eq {n l t : ℕ} (hl : l ≤ 2 * n)
    (ht : t ≤ min l (2 * n - l)) (hev : Even (l - t))
    {b : BoundedSSYT (2 * n) (vertical t)} (hb : IsSymplectic b)
    {a : BoundedSSYT (2 * n) (vertical l)} (hred : redFinset (toColFinset a) = toColFinset b) :
    invRedCol hl ht hev hb = a := by
  refine (invRedCol_eq_of_redCol hl ht hev hb ?_).symm
  have hcol : toColFinset (redCol a) = toColFinset b := by rwa [toColFinset_redCol]
  have hlen : redColLen a = t := by
    rw [← card_toColFinset (redCol a), hcol, card_toColFinset b]
  have heq : ∀ (k : ℕ) (hk : k = t) (R : BoundedSSYT (2 * n) (vertical k)),
      toColFinset R = toColFinset b →
      (⟨k, R⟩ : Σ m, BoundedSSYT (2 * n) (vertical m)) = ⟨t, b⟩ := by
    rintro k rfl R hR
    congr 1
    exact toColFinset_injective (2 * n) k hR
  exact heq (redColLen a) hlen (redCol a) hcol

/-- Subsection 4.4 illustration (`n = 9, t = 6, l = 10`): `b = (1, 7, 11, 12, 13, 14)` (0-indexed
`{0, 6, 10, 11, 12, 13}`) has parity-fixed suffix `r = 3`, rank-reduced column
`b_bar = (1, 7, 10, 11, 12)` (`{0, 6, 9, 10, 11}`), intermediate `a_bar = (1, 3, 4, 7, 10..14)`
(`{0, 2, 3, 6, 9, 10, 11, 12, 13}`) with `s = 2`, and `invRedCol b = {0, 2, 3, 6, 10..15}`
(`(1, 3, 4, 7, 11, 12, 13, 14, 15, 16)` in 1-indexed notation), verified via both
`thm_inversemaps` and `thm_main_part4_suffix`. -/
theorem ex_illustration_n9_t6_l10 :
    let b : BoundedSSYT (2 * 9) (vertical 6) :=
      ofColFinset {0, 6, 10, 11, 12, 13} (by decide) (by decide)
    let b_bar : BoundedSSYT (2 * 9) (vertical 5) :=
      ofColFinset {0, 6, 9, 10, 11} (by decide) (by decide)
    let a_bar : BoundedSSYT (2 * 9) (vertical 9) :=
      ofColFinset {0, 2, 3, 6, 9, 10, 11, 12, 13} (by decide) (by decide)
    let a : BoundedSSYT (2 * 9) (vertical 10) :=
      ofColFinset {0, 2, 3, 6, 10, 11, 12, 13, 14, 15} (by decide) (by decide)
    ∃ (hb : IsSymplectic b) (hb_bar : IsSymplectic b_bar),
      hasParityFixedSuffix (toColFinset b) ∧ maxSuffixIntervalLen b = 3 ∧
      toColFinset b_bar = bBarFinset (toColFinset b) 13 3 ∧
      toColFinset (invRedCol (n := 9) (l := 9) (t := 5) (by decide) (by decide) (by decide) hb_bar)
        = toColFinset a_bar ∧
      toColFinset (invRedCol (n := 9) (l := 10) (t := 6) (by decide) (by decide) (by decide) hb)
        = toColFinset a ∧
      toColFinset (opWedgeInv 18 5 b).1.2 = {0, 6, 10, 11, 12} ∧
      columnRMatrixFinset ((range 18).erase 12) {0, 6, 10, 11, 12} =
        (toColFinset b_bar, (range 18).erase 9) ∧
      columnRMatrixFinset (toColFinset a_bar) ((range 18).erase 9) =
        ((range 18).erase 14, {0, 2, 3, 6, 10, 11, 12, 13, 14}) ∧
      toColFinset a_bar = (toColFinset a_bar).filter (· < 9) ∪ Icc 9 13 ∧
      ((toColFinset a_bar).filter (· < 9)).card + 3 + 2 = 9 ∧
      toColFinset a = (toColFinset a_bar).erase 9 ∪ Icc 14 15 := by
  intro b b_bar a_bar a
  have ha_eq : ({0, 2, 3, 6, 10, 11, 12, 13, 14, 15} : Finset ℕ) =
      {0, 2, 3, 6} ∪ Icc 10 15 := by decide
  have ha_red : redFinset {0, 2, 3, 6, 10, 11, 12, 13, 14, 15} = {0, 6, 10, 11, 12, 13} := by
    have h := redFinset_union_Icc (u := {0, 2, 3, 6}) (L := 10) (R := 15)
      (by decide) (by omega) (by decide)
    rw [redFinset_0236] at h
    rw [ha_eq, h]
    decide
  have ha_bar_eq : ({0, 2, 3, 6, 9, 10, 11, 12, 13} : Finset ℕ) =
      {0, 2, 3, 6} ∪ Icc 9 13 := by decide
  have ha_bar_red : redFinset {0, 2, 3, 6, 9, 10, 11, 12, 13} = {0, 6, 9, 10, 11} := by
    have h := redFinset_union_Icc (u := {0, 2, 3, 6}) (L := 9) (R := 13)
      (by decide) (by omega) (by decide)
    rw [redFinset_0236] at h
    rw [ha_bar_eq, h]
    decide
  have hb_sym : IsSymplectic b := by
    rw [isSymplectic_iff_isSymplecticFinset, toColFinset_ofColFinset, ← ha_red]
    exact isSymplecticFinset_redFinset _
  have hb_bar_sym : IsSymplectic b_bar := by
    rw [isSymplectic_iff_isSymplecticFinset, toColFinset_ofColFinset, ← ha_bar_red]
    exact isSymplecticFinset_redFinset _
  have hne : (toColFinset b).Nonempty := card_pos.mp (by rw [card_toColFinset b]; decide)
  have hmax : (toColFinset b).max' hne = 13 := by
    refine le_antisymm (max'_le _ _ _ fun z hz ↦ ?_) (le_max' _ _ ?_)
    · rw [toColFinset_ofColFinset] at hz
      revert z
      decide
    · rw [toColFinset_ofColFinset]
      decide
  have hsuf : hasParityFixedSuffix (toColFinset b) := by
    rw [hasParityFixedSuffix_iff hne, hmax, toColFinset_ofColFinset]
    decide
  have hmax_b : b.1 5 0 = 13 := by
    have h := max'_toColFinset_eq (by decide : 1 ≤ 6) b hne
    rw [← h, hmax]
  have hr : maxSuffixIntervalLen b = 3 := by
    have hu := exists_max_suffix_interval b (by decide) hb_sym (by rw [hmax_b]; decide)
      (by rw [hmax_b, toColFinset_ofColFinset]; decide)
    refine hu.unique ?_ ?_
    · exact maxSuffixIntervalLen_spec b (by decide) hb_sym (by rw [hmax_b]; decide)
        (by rw [hmax_b, toColFinset_ofColFinset]; decide)
    · rw [hmax_b, toColFinset_ofColFinset]
      refine ⟨by decide, by decide, by decide, by decide, by decide⟩
  have hinv_bar : invRedCol (n := 9) (l := 9) (t := 5) (by decide) (by decide) (by decide)
      hb_bar_sym = a_bar := by
    refine redFinset_invRedCol_of_eq _ _ _ _ ?_
    simpa [a_bar, b_bar, toColFinset_ofColFinset] using ha_bar_red
  have hinv_a : invRedCol (n := 9) (l := 10) (t := 6) (by decide) (by decide) (by decide)
      hb_sym = a := by
    refine redFinset_invRedCol_of_eq _ _ _ _ ?_
    simpa [a, b, toColFinset_ofColFinset] using ha_red
  have h_opw : toColFinset (opWedgeInv 18 5 b).1.2 = {0, 6, 10, 11, 12} := by
    rw [toColFinset_opWedgeInv_snd, hmax_b, toColFinset_ofColFinset]
    decide
  have hcam1 : columnRMatrixFinset ((range 18).erase 12) {0, 6, 10, 11, 12} =
      (toColFinset b_bar, (range 18).erase 9) := by
    have hc := columnRMatrixFinset_camel (m := 18) (r := 10) (s := 12) (a := {0, 6})
      (by decide) (by decide) (by decide) (by decide)
    rw [show ({0, 6} : Finset ℕ) ∪ Icc 10 12 = {0, 6, 10, 11, 12} by decide,
      show ({0, 6} : Finset ℕ) ∪ Icc 9 11 = {0, 6, 9, 10, 11} by decide] at hc
    simpa [b_bar, toColFinset_ofColFinset] using hc
  have hcam2 : columnRMatrixFinset (toColFinset a_bar) ((range 18).erase 9) =
      ((range 18).erase 14, {0, 2, 3, 6, 10, 11, 12, 13, 14}) := by
    have hc := columnRMatrixFinset_camel_inv (m := 18) (r := 10) (s := 14) (a := {0, 2, 3, 6})
      (by decide) (by decide) (by decide) (by decide)
    rw [show ({0, 2, 3, 6} : Finset ℕ) ∪ Icc 9 13 = {0, 2, 3, 6, 9, 10, 11, 12, 13} by decide,
      show ({0, 2, 3, 6} : Finset ℕ) ∪ Icc 10 14 = {0, 2, 3, 6, 10, 11, 12, 13, 14} by decide] at hc
    simpa [a_bar, toColFinset_ofColFinset] using hc
  obtain ⟨_, _, _, _, _, _, _, _, _, hb_sub, hb_card, hl', ht', hev', hb_bar', s, _,
      hbar_eq, hsum_eq, ha_eq_suf⟩ :=
    thm_main_part4_suffix (n := 9) (l := 10) (t := 6) (by decide) (by decide)
      (by decide) (by decide) (by decide) hb_sym hsuf
  have hb_bar_eq : toColFinset b_bar = bBarFinset (toColFinset b) 13 3 := by
    rw [toColFinset_ofColFinset, toColFinset_ofColFinset, bBarFinset_def]
    decide
  have hflt9 : ((toColFinset a_bar).filter (· < 9)).card = 4 := by
    rw [toColFinset_ofColFinset]
    decide
  have hb_bar'_col : toColFinset (ofColFinset (bBarFinset (toColFinset b) (b.1 (6 - 1) 0)
      (maxSuffixIntervalLen b)) hb_sub hb_card) = toColFinset b_bar := by
    rw [toColFinset_ofColFinset, hmax_b, hr, ← hb_bar_eq]
  have ha_bar'_eq : toColFinset (invRedCol hl' ht' hev' hb_bar') = toColFinset a_bar := by
    have heq : toColFinset (invRedCol hl' ht' hev' hb_bar') =
        toColFinset (invRedCol (n := 9) (l := 9) (t := 5) (by decide) (by decide) (by decide)
          hb_bar_sym) := by
      rw [toColFinset_invRedCol, toColFinset_invRedCol, hb_bar'_col]
    exact heq.trans (congrArg toColFinset hinv_bar)
  have hs2 : s = 2 := by
    have hsum' := hsum_eq
    rw [ha_bar'_eq, hmax_b, hr, hflt9] at hsum'
    omega
  have hbar_dec : toColFinset a_bar = (toColFinset a_bar).filter (· < 9) ∪ Icc 9 13 := by
    have hbar' := hbar_eq
    rw [ha_bar'_eq, hmax_b, hr, hs2] at hbar'
    exact hbar'
  have hsum_dec : ((toColFinset a_bar).filter (· < 9)).card + 3 + 2 = 9 := by omega
  have ha_dec : toColFinset a = (toColFinset a_bar).erase 9 ∪ Icc 14 15 := by
    have ha' := ha_eq_suf
    rw [ha_bar'_eq, hmax_b, hr, hs2, congrArg toColFinset hinv_a] at ha'
    exact ha'
  exact ⟨hb_sym, hb_bar_sym, hsuf, hr, hb_bar_eq, congrArg toColFinset hinv_bar,
    congrArg toColFinset hinv_a, h_opw, hcam1, hcam2, hbar_dec, hsum_dec, ha_dec⟩

/-- Joint intended-domain non-vacuity check: constructs explicit non-degenerate symplectic column
witnesses inhabiting every branch of `thm_main`, including Parts (1), (2), all subcases of Part (3),
all six non-suffix branches of `\eqref{rankmain}` in Part (4) at `n = 4, l = 4, t = 2`, and the
parity-fixed suffix branch `\eqref{hat2thm}` at `n = 9, l = 10, t = 6`. -/
theorem nonvacuity_main_theorem_branches :
    (∃ (b : BoundedSSYT (2 * 1) (vertical 0)) (hb : IsSymplectic b),
      toColFinset (invRedCol (n := 1) (l := 0) (t := 0) (by decide) (by decide) (by decide) hb)
        = ∅) ∧
    (∃ (b : BoundedSSYT (2 * 1) (vertical 1)) (hb : IsSymplectic b),
      toColFinset (invRedCol (n := 1) (l := 1) (t := 1) (by decide) (by decide) (by decide) hb)
        = {0}) ∧
    (∃ (b : BoundedSSYT (2 * 1) (vertical 0)) (hb : IsSymplectic b),
      toColFinset (invRedCol (n := 1) (l := 2) (t := 0) (by decide) (by decide) (by decide) hb)
        = {0, 1}) ∧
    (∃ (b : BoundedSSYT (2 * 2) (vertical 2)) (hb : IsSymplectic b),
      toColFinset (invRedCol (n := 2) (l := 2) (t := 2) (by decide) (by decide) (by decide) hb)
        = {0, 2}) ∧
    (∃ (b : BoundedSSYT (2 * 2) (vertical 0)) (hb : IsSymplectic b),
      toColFinset (invRedCol (n := 2) (l := 4) (t := 0) (by decide) (by decide) (by decide) hb)
        = {0, 1, 2, 3}) ∧
    (∃ (b : BoundedSSYT (2 * 3) (vertical 1)) (hb : IsSymplectic b),
      range 4 ⊆ range (b.1 0 0) ∧
      toColFinset (invRedCol (n := 3) (l := 5) (t := 1) (by decide) (by decide) (by decide) hb)
        = {0, 1, 2, 3, 4}) ∧
    (∃ (b : BoundedSSYT (2 * 3) (vertical 1)) (hb : IsSymplectic b),
      Even (b.1 0 0) ∧ b.1 0 0 ∈ range 4 ∧
      toColFinset (invRedCol (n := 3) (l := 5) (t := 1) (by decide) (by decide) (by decide) hb)
        = {0, 1, 2, 4, 5}) ∧
    (∃ (b : BoundedSSYT (2 * 3) (vertical 1)) (hb : IsSymplectic b),
      ¬ Even (b.1 0 0) ∧ b.1 0 0 ∈ range 4 ∧
      toColFinset (invRedCol (n := 3) (l := 5) (t := 1) (by decide) (by decide) (by decide) hb)
        = {1, 2, 3, 4, 5}) ∧
    (∃ (b : BoundedSSYT (2 * 4) (vertical 2)) (hb : IsSymplectic b),
      ¬ hasParityFixedSuffix (toColFinset b) ∧
      invRedFinset 4 3 ((toColFinset b).erase (b.1 1 0)) ⊆ range (b.1 1 0) ∧ Even (b.1 1 0) ∧
      toColFinset (invRedCol (n := 4) (l := 4) (t := 2) (by decide) (by decide) (by decide) hb)
        = {0, 1, 2, 4}) ∧
    (∃ (b : BoundedSSYT (2 * 4) (vertical 2)) (hb : IsSymplectic b),
      ¬ hasParityFixedSuffix (toColFinset b) ∧
      b.1 1 0 ∈ invRedFinset 4 3 ((toColFinset b).erase (b.1 1 0)) ∧
      ¬ Even (b.1 0 0) ∧ Even (b.1 1 0) ∧
      toColFinset (invRedCol (n := 4) (l := 4) (t := 2) (by decide) (by decide) (by decide) hb)
        = {1, 2, 4, 5}) ∧
    (∃ (b : BoundedSSYT (2 * 4) (vertical 2)) (hb : IsSymplectic b),
      ¬ hasParityFixedSuffix (toColFinset b) ∧
      b.1 1 0 ∈ invRedFinset 4 3 ((toColFinset b).erase (b.1 1 0)) ∧
      Even (b.1 0 0) ∧ Even (b.1 1 0) ∧
      toColFinset (invRedCol (n := 4) (l := 4) (t := 2) (by decide) (by decide) (by decide) hb)
        = {0, 2, 4, 5}) ∧
    (∃ (b : BoundedSSYT (2 * 4) (vertical 2)) (hb : IsSymplectic b),
      ¬ hasParityFixedSuffix (toColFinset b) ∧
      invRedFinset 4 3 ((toColFinset b).erase (b.1 1 0)) ⊆ range (b.1 1 0 - 1) ∧
      b.1 0 0 < b.1 1 0 - 1 ∧ ¬ Even (b.1 1 0) ∧
      toColFinset (invRedCol (n := 4) (l := 4) (t := 2) (by decide) (by decide) (by decide) hb)
        = {0, 2, 3, 5}) ∧
    (∃ (b : BoundedSSYT (2 * 4) (vertical 2)) (hb : IsSymplectic b),
      ¬ hasParityFixedSuffix (toColFinset b) ∧
      paritySwap (b.1 1 0) ∈ invRedFinset 4 3 ((toColFinset b).erase (b.1 1 0)) ∧
      b.1 0 0 < b.1 1 0 - 1 ∧ ¬ Even (b.1 0 0) ∧ ¬ Even (b.1 1 0) ∧
      toColFinset (invRedCol (n := 4) (l := 4) (t := 2) (by decide) (by decide) (by decide) hb)
        = {1, 3, 4, 5}) ∧
    (∃ (b : BoundedSSYT (2 * 4) (vertical 2)) (hb : IsSymplectic b),
      ¬ hasParityFixedSuffix (toColFinset b) ∧
      paritySwap (b.1 1 0) ∈ invRedFinset 4 3 ((toColFinset b).erase (b.1 1 0)) ∧
      b.1 0 0 < b.1 1 0 - 1 ∧ Even (b.1 0 0) ∧ ¬ Even (b.1 1 0) ∧
      toColFinset (invRedCol (n := 4) (l := 4) (t := 2) (by decide) (by decide) (by decide) hb)
        = {0, 3, 4, 5}) ∧
    (∃ (b : BoundedSSYT (2 * 9) (vertical 6)) (hb : IsSymplectic b),
      hasParityFixedSuffix (toColFinset b) ∧
      toColFinset (invRedCol (n := 9) (l := 10) (t := 6) (by decide) (by decide) (by decide) hb)
        = {0, 2, 3, 6, 10, 11, 12, 13, 14, 15}) := by
  have hb_sym2 : ∀ (x y : ℕ) (hxy : x < y) (hy2 : 2 ≤ y) (hy8 : {x, y} ⊆ range (2 * 4)),
      IsSymplectic (ofColFinset (m := 2 * 4) {x, y} hy8 (card_pair hxy.ne)) := by
    intro x y hxy hy2 hy8
    rw [isSymplectic_ofColFinset_iff, isSymplecticFinset_pair_iff hxy]
    exact hy2
  have hcol_pair : ∀ {m x y : ℕ} (hxy : x < y) (hm : {x, y} ⊆ range m),
      let b := ofColFinset {x, y} hm (card_pair hxy.ne)
      b.1 0 0 = x ∧ b.1 1 0 = y := by
    intro m x y hxy hm b
    have h0 : b.1 0 0 < b.1 1 0 := b.strictMono_colZero (by decide : 0 < 1) (by simp)
    have hm0 : b.1 0 0 ∈ ({x, y} : Finset ℕ) := by
      have h := (mem_toColFinset b).mpr ⟨0, by decide, rfl⟩
      rwa [toColFinset_ofColFinset] at h
    have hm1 : b.1 1 0 ∈ ({x, y} : Finset ℕ) := by
      have h := (mem_toColFinset b).mpr ⟨1, by decide, rfl⟩
      rwa [toColFinset_ofColFinset] at h
    simp only [mem_insert, mem_singleton] at hm0 hm1
    omega
  have h_red_empty_pair : ∀ {x y : ℕ} (s : Finset ℕ), s = {x, y} →
      (x < y ∧ 2 ≤ y) → redFinset s = s := by
    rintro x y s rfl ⟨hxy, hy2⟩
    exact (redFinset_eq_self_iff {x, y}).mpr ((isSymplecticFinset_pair_iff hxy).mpr hy2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · let b : BoundedSSYT (2 * 1) (vertical 0) := ofColFinset ∅ (empty_subset _) card_empty
    refine ⟨b, isSymplectic_vertical_zero b, ?_⟩
    rw [toColFinset_invRedCol, toColFinset_ofColFinset, invRedFinset_empty, range_zero]
  · let b : BoundedSSYT (2 * 1) (vertical 1) := ofColFinset {0} (by decide) (card_singleton 0)
    refine ⟨b, isSymplectic_vertical_one b, ?_⟩
    rw [thm_main_part1_one (n := 1) (by decide) (by decide) (by decide)
        (isSymplectic_vertical_one b), toColFinset_ofColFinset]
  · let b : BoundedSSYT (2 * 1) (vertical 0) := ofColFinset ∅ (empty_subset _) card_empty
    refine ⟨b, isSymplectic_vertical_zero b, ?_⟩
    rw [toColFinset_invRedCol, toColFinset_ofColFinset, invRedFinset_empty]
    decide
  · let b : BoundedSSYT (2 * 2) (vertical 2) := ofColFinset {0, 2} (by decide) (by decide)
    have hb : IsSymplectic b := by
      rw [isSymplectic_ofColFinset_iff, isSymplecticFinset_pair_iff (by decide)]
    refine ⟨b, hb, ?_⟩
    rw [thm_main_part2_two (n := 2) (by decide) (by decide) (by decide) hb, toColFinset_ofColFinset]
  · let b : BoundedSSYT (2 * 2) (vertical 0) := ofColFinset ∅ (empty_subset _) card_empty
    refine ⟨b, isSymplectic_vertical_zero b, ?_⟩
    rw [toColFinset_invRedCol, toColFinset_ofColFinset, invRedFinset_empty]
    decide
  · let b : BoundedSSYT (2 * 3) (vertical 1) := ofColFinset {4} (by decide) (card_singleton 4)
    have hb0 : b.1 0 0 = 4 := by
      have hm := (mem_toColFinset b).mpr ⟨0, by decide, rfl⟩
      rw [toColFinset_ofColFinset] at hm
      exact mem_singleton.mp hm
    refine ⟨b, isSymplectic_vertical_one b, ?_, ?_⟩
    · rw [hb0]
    · rw [toColFinset_invRedCol, toColFinset_ofColFinset, invRedFinset_singleton]
      decide
  · let b : BoundedSSYT (2 * 3) (vertical 1) := ofColFinset {2} (by decide) (card_singleton 2)
    have hb0 : b.1 0 0 = 2 := by
      have hm := (mem_toColFinset b).mpr ⟨0, by decide, rfl⟩
      rw [toColFinset_ofColFinset] at hm
      exact mem_singleton.mp hm
    refine ⟨b, isSymplectic_vertical_one b, ?_, ?_, ?_⟩
    · rw [hb0]; decide
    · rw [hb0]; decide
    · rw [toColFinset_invRedCol, toColFinset_ofColFinset, invRedFinset_singleton]
      decide
  · let b : BoundedSSYT (2 * 3) (vertical 1) := ofColFinset {1} (by decide) (card_singleton 1)
    have hb0 : b.1 0 0 = 1 := by
      have hm := (mem_toColFinset b).mpr ⟨0, by decide, rfl⟩
      rw [toColFinset_ofColFinset] at hm
      exact mem_singleton.mp hm
    refine ⟨b, isSymplectic_vertical_one b, ?_, ?_, ?_⟩
    · rw [hb0]; decide
    · rw [hb0]; decide
    · rw [toColFinset_invRedCol, toColFinset_ofColFinset, invRedFinset_singleton]
      decide
  · let b : BoundedSSYT (2 * 4) (vertical 2) :=
      ofColFinset {2, 4} (by decide) (card_pair (by decide : 2 ≠ 4))
    have hb : IsSymplectic b := hb_sym2 2 4 (by decide) (by decide) (by decide)
    have hbc := hcol_pair (m := 8) (by decide : 2 < 4) (by decide)
    have hne : (toColFinset b).Nonempty := card_pos.mp (by rw [card_toColFinset b]; decide)
    have hmax : (toColFinset b).max' hne = 4 :=
      (max'_toColFinset_eq (by decide) b hne).trans hbc.2
    have hns : ¬ hasParityFixedSuffix (toColFinset b) := by
      rw [hasParityFixedSuffix_iff hne, hmax, toColFinset_ofColFinset]; decide
    let a : BoundedSSYT (2 * 4) (vertical 4) := ofColFinset {0, 1, 2, 4} (by decide) (by decide)
    have ha_inv : invRedCol (n := 4) (l := 4) (t := 2) (by decide) (by decide) (by decide) hb = a
        := by
      refine redFinset_invRedCol_of_eq _ _ _ _ ?_
      rw [toColFinset_ofColFinset, toColFinset_ofColFinset]
      exact redFinset_pair_24
    refine ⟨b, hb, hns, ?_, ?_, ?_⟩
    · rw [toColFinset_ofColFinset, hbc.2, show ({2, 4} : Finset ℕ).erase 4 = {2} by decide,
        invRedFinset_singleton]
      decide
    · rw [hbc.2]; decide
    · rw [ha_inv, toColFinset_ofColFinset]
  · let b : BoundedSSYT (2 * 4) (vertical 2) :=
      ofColFinset {1, 2} (by decide) (card_pair (by decide : 1 ≠ 2))
    have hb : IsSymplectic b := hb_sym2 1 2 (by decide) (by decide) (by decide)
    have hbc := hcol_pair (m := 8) (by decide : 1 < 2) (by decide)
    have hne : (toColFinset b).Nonempty := card_pos.mp (by rw [card_toColFinset b]; decide)
    have hmax : (toColFinset b).max' hne = 2 :=
      (max'_toColFinset_eq (by decide) b hne).trans hbc.2
    have hns : ¬ hasParityFixedSuffix (toColFinset b) := by
      rw [hasParityFixedSuffix_iff hne, hmax, toColFinset_ofColFinset]; decide
    let a : BoundedSSYT (2 * 4) (vertical 4) := ofColFinset {1, 2, 4, 5} (by decide) (by decide)
    have ha_red : redFinset {1, 2, 4, 5} = {1, 2} :=
      (redFinset_odd_tail 1 2 4 5 (by decide) (by decide) rfl (by decide) (by decide)
        (fun s hs ↦ h_red_empty_pair s hs ⟨by decide, by decide⟩)).2
    have ha_inv : invRedCol (n := 4) (l := 4) (t := 2) (by decide) (by decide) (by decide) hb = a
        := by
      refine redFinset_invRedCol_of_eq _ _ _ _ ?_
      rw [toColFinset_ofColFinset, toColFinset_ofColFinset]
      exact ha_red
    refine ⟨b, hb, hns, ?_, ?_, ?_, ?_⟩
    · rw [toColFinset_ofColFinset, hbc.2, show ({1, 2} : Finset ℕ).erase 2 = {1} by decide,
        invRedFinset_singleton]
      decide
    · rw [hbc.1]; decide
    · rw [hbc.2]; decide
    · rw [ha_inv, toColFinset_ofColFinset]
  · let b : BoundedSSYT (2 * 4) (vertical 2) :=
      ofColFinset {0, 2} (by decide) (card_pair (by decide : 0 ≠ 2))
    have hb : IsSymplectic b := hb_sym2 0 2 (by decide) (by decide) (by decide)
    have hbc := hcol_pair (m := 8) (by decide : 0 < 2) (by decide)
    have hne : (toColFinset b).Nonempty := card_pos.mp (by rw [card_toColFinset b]; decide)
    have hmax : (toColFinset b).max' hne = 2 :=
      (max'_toColFinset_eq (by decide) b hne).trans hbc.2
    have hns : ¬ hasParityFixedSuffix (toColFinset b) := by
      rw [hasParityFixedSuffix_iff hne, hmax, toColFinset_ofColFinset]; decide
    let a : BoundedSSYT (2 * 4) (vertical 4) := ofColFinset {0, 2, 4, 5} (by decide) (by decide)
    have ha_red : redFinset {0, 2, 4, 5} = {0, 2} :=
      (redFinset_odd_tail 0 2 4 5 (by decide) (by decide) rfl (by decide) (by decide)
        (fun s hs ↦ h_red_empty_pair s hs ⟨by decide, by decide⟩)).2
    have ha_inv : invRedCol (n := 4) (l := 4) (t := 2) (by decide) (by decide) (by decide) hb = a
        := by
      refine redFinset_invRedCol_of_eq _ _ _ _ ?_
      rw [toColFinset_ofColFinset, toColFinset_ofColFinset]
      exact ha_red
    refine ⟨b, hb, hns, ?_, ?_, ?_, ?_⟩
    · rw [toColFinset_ofColFinset, hbc.2, show ({0, 2} : Finset ℕ).erase 2 = {0} by decide,
        invRedFinset_singleton]
      decide
    · rw [hbc.1]; decide
    · rw [hbc.2]; decide
    · rw [ha_inv, toColFinset_ofColFinset]
  · let b : BoundedSSYT (2 * 4) (vertical 2) :=
      ofColFinset {0, 5} (by decide) (card_pair (by decide : 0 ≠ 5))
    have hb : IsSymplectic b := hb_sym2 0 5 (by decide) (by decide) (by decide)
    have hbc := hcol_pair (m := 8) (by decide : 0 < 5) (by decide)
    have hne : (toColFinset b).Nonempty := card_pos.mp (by rw [card_toColFinset b]; decide)
    have hmax : (toColFinset b).max' hne = 5 :=
      (max'_toColFinset_eq (by decide) b hne).trans hbc.2
    have hns : ¬ hasParityFixedSuffix (toColFinset b) := by
      rw [hasParityFixedSuffix_iff hne, hmax, toColFinset_ofColFinset]; decide
    let a : BoundedSSYT (2 * 4) (vertical 4) := ofColFinset {0, 2, 3, 5} (by decide) (by decide)
    have ha_inv : invRedCol (n := 4) (l := 4) (t := 2) (by decide) (by decide) (by decide) hb = a
        := by
      refine redFinset_invRedCol_of_eq _ _ _ _ ?_
      rw [toColFinset_ofColFinset, toColFinset_ofColFinset]
      exact redFinset_0235
    refine ⟨b, hb, hns, ?_, ?_, ?_, ?_⟩
    · rw [toColFinset_ofColFinset, hbc.2, show ({0, 5} : Finset ℕ).erase 5 = {0} by decide,
        invRedFinset_singleton]
      decide
    · rw [hbc.1, hbc.2]; decide
    · rw [hbc.2]; decide
    · rw [ha_inv, toColFinset_ofColFinset]
  · let b : BoundedSSYT (2 * 4) (vertical 2) :=
      ofColFinset {1, 3} (by decide) (card_pair (by decide : 1 ≠ 3))
    have hb : IsSymplectic b := hb_sym2 1 3 (by decide) (by decide) (by decide)
    have hbc := hcol_pair (m := 8) (by decide : 1 < 3) (by decide)
    have hne : (toColFinset b).Nonempty := card_pos.mp (by rw [card_toColFinset b]; decide)
    have hmax : (toColFinset b).max' hne = 3 :=
      (max'_toColFinset_eq (by decide) b hne).trans hbc.2
    have hns : ¬ hasParityFixedSuffix (toColFinset b) := by
      rw [hasParityFixedSuffix_iff hne, hmax, toColFinset_ofColFinset]; decide
    let a : BoundedSSYT (2 * 4) (vertical 4) := ofColFinset {1, 3, 4, 5} (by decide) (by decide)
    have ha_red : redFinset {1, 3, 4, 5} = {1, 3} :=
      (redFinset_odd_tail 1 3 4 5 (by decide) (by decide) rfl (by decide) (by decide)
        (fun s hs ↦ h_red_empty_pair s hs ⟨by decide, by decide⟩)).2
    have ha_inv : invRedCol (n := 4) (l := 4) (t := 2) (by decide) (by decide) (by decide) hb = a
        := by
      refine redFinset_invRedCol_of_eq _ _ _ _ ?_
      rw [toColFinset_ofColFinset, toColFinset_ofColFinset]
      exact ha_red
    refine ⟨b, hb, hns, ?_, ?_, ?_, ?_, ?_⟩
    · rw [toColFinset_ofColFinset, hbc.2, show ({1, 3} : Finset ℕ).erase 3 = {1} by decide,
        invRedFinset_singleton, paritySwap_of_odd (by decide : ¬ Even 3)]
      decide
    · rw [hbc.1, hbc.2]; decide
    · rw [hbc.1]; decide
    · rw [hbc.2]; decide
    · rw [ha_inv, toColFinset_ofColFinset]
  · let b : BoundedSSYT (2 * 4) (vertical 2) :=
      ofColFinset {0, 3} (by decide) (card_pair (by decide : 0 ≠ 3))
    have hb : IsSymplectic b := hb_sym2 0 3 (by decide) (by decide) (by decide)
    have hbc := hcol_pair (m := 8) (by decide : 0 < 3) (by decide)
    have hne : (toColFinset b).Nonempty := card_pos.mp (by rw [card_toColFinset b]; decide)
    have hmax : (toColFinset b).max' hne = 3 :=
      (max'_toColFinset_eq (by decide) b hne).trans hbc.2
    have hns : ¬ hasParityFixedSuffix (toColFinset b) := by
      rw [hasParityFixedSuffix_iff hne, hmax, toColFinset_ofColFinset]; decide
    let a : BoundedSSYT (2 * 4) (vertical 4) := ofColFinset {0, 3, 4, 5} (by decide) (by decide)
    have ha_red : redFinset {0, 3, 4, 5} = {0, 3} :=
      (redFinset_odd_tail 0 3 4 5 (by decide) (by decide) rfl (by decide) (by decide)
        (fun s hs ↦ h_red_empty_pair s hs ⟨by decide, by decide⟩)).2
    have ha_inv : invRedCol (n := 4) (l := 4) (t := 2) (by decide) (by decide) (by decide) hb = a
        := by
      refine redFinset_invRedCol_of_eq _ _ _ _ ?_
      rw [toColFinset_ofColFinset, toColFinset_ofColFinset]
      exact ha_red
    refine ⟨b, hb, hns, ?_, ?_, ?_, ?_, ?_⟩
    · rw [toColFinset_ofColFinset, hbc.2, show ({0, 3} : Finset ℕ).erase 3 = {0} by decide,
        invRedFinset_singleton, paritySwap_of_odd (by decide : ¬ Even 3)]
      decide
    · rw [hbc.1, hbc.2]; decide
    · rw [hbc.1]; decide
    · rw [hbc.2]; decide
    · rw [ha_inv, toColFinset_ofColFinset]
  · obtain ⟨hb, _, hsuf, _, _, _, ha, _, _, _, _, _, _⟩ := ex_illustration_n9_t6_l10
    exact ⟨_, hb, hsuf, ha.trans (toColFinset_ofColFinset _ _ _)⟩

end Papers.arxiv_2607_25976
