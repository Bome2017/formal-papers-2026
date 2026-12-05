module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxian Dong, Jianxi Mao, "Engel's Interval
   Packing Problem in the Boolean Lattice", arXiv:2607.04794, https://arxiv.org/abs/2607.04794.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_04794/README.md.
-/

public import Papers.arxiv_2607_04794.CriticalCase

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Recursive Construction and Main Interval Packing Theorem

Section 3, Section 1, and Appendix
of Yuxian Dong and Jianxi Mao, *Engel's Interval Packing Problem in the Boolean Lattice*
(`arXiv:2607.04794`).

## Main declarations

- `constructUpper`: the recursive construction of the $(\ell + r)$-element upper endpoint
  $B(n, \ell, r, A) \supseteq A$ from Algorithm 1.
- `constructUpper_spec`, `disjoint_constructUpper_intervals`: correctness (`A ⊆ B` and
  `B.card = ℓ + r`) and pairwise disjointness of $[A, B(n, \ell, r, A)]$ across all
  $A \in \binom{[n]}{\ell}$ whenever $n \ge (\ell + 1) r + \ell$.
- `constructedIntervalFamily`, `isIntervalPacking_constructedIntervalFamily`: the explicit
  $\binom{n}{\ell}$-element interval packing in $\mathcal{P}_{n; \ell, \ell + r}$.
- `intervalPackingNum_eq_choose`: **Theorem 1.2**, proving
  $\nu_{n; \ell, \ell + r} = \binom{n}{\ell}$ whenever $n \ge (\ell + 1) r + \ell$.
- `engel_problem_affirmative`, `intervalPackingNum_eq_choose_iff`: affirmative settlement of
  Engel's Problem 1 and exact iff characterization for $\ell \le u \le n$.

## Source correspondence

- `Engel_s_interval_packing_problems.tex` (`arXiv:2607.04794`):
  - Problem 1 `\label{engp}` (Section 1, lines 116–121): `engel_problem_affirmative`.
  - Main Theorem `\label{thm:main}` (Section 1, lines 127–133; Section 3, lines 561–631):
    `disjoint_constructUpper_intervals`, `isIntervalPacking_constructedIntervalFamily`,
    `intervalPackingNum_eq_choose`, `intervalPackingNum_eq_choose_of_fintype`.
  - Algorithm 1 `\label{alg:construction}` (Appendix, lines 910–970): `constructUpper`,
    `constructUpper_spec`, `constructedIntervalFamily`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_04794

section RecursiveConstruction

/-- Restricts a subset `A : Finset (Fin (m + 1))` to `Fin m` via `Fin.castSucc`. -/
def restrictInit {m : ℕ} (A : Finset (Fin (m + 1))) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦ i.castSucc ∈ A

/-- Definitional unfolding of `restrictInit`. -/
theorem restrictInit_def {m : ℕ} (A : Finset (Fin (m + 1))) :
    restrictInit A = Finset.univ.filter fun i : Fin m ↦ i.castSucc ∈ A := by
  rfl

/-- Membership characterization for `restrictInit`. -/
@[simp]
theorem mem_restrictInit {m : ℕ} {A : Finset (Fin (m + 1))} {i : Fin m} :
    i ∈ restrictInit A ↔ i.castSucc ∈ A := by
  simp [restrictInit]

/-- Mapping `restrictInit A` back via `Fin.castSuccEmb` recovers `A` when `Fin.last m ∉ A`. -/
theorem map_castSucc_restrictInit_of_notMem {m : ℕ} {A : Finset (Fin (m + 1))}
    (hlast : Fin.last m ∉ A) :
    (restrictInit A).map Fin.castSuccEmb = A := by
  ext x
  simp only [Finset.mem_map, mem_restrictInit, Fin.coe_castSuccEmb]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro hx
    rcases Fin.eq_castSucc_or_eq_last x with ⟨i, rfl⟩ | rfl
    · exact ⟨i, hx, rfl⟩
    · exact False.elim (hlast hx)

/-- Inserting `Fin.last m` into `(restrictInit A).map Fin.castSuccEmb` recovers `A` when
`Fin.last m ∈ A`. -/
theorem insert_last_map_castSucc_restrictInit_of_mem {m : ℕ} {A : Finset (Fin (m + 1))}
    (hlast : Fin.last m ∈ A) :
    insert (Fin.last m) ((restrictInit A).map Fin.castSuccEmb) = A := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_map, mem_restrictInit, Fin.coe_castSuccEmb]
  constructor
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact hlast
    · exact hi
  · intro hx
    rcases Fin.eq_castSucc_or_eq_last x with ⟨i, rfl⟩ | rfl
    · exact Or.inr ⟨i, hx, rfl⟩
    · exact Or.inl rfl

/-- Cardinality of `restrictInit A` when `Fin.last m ∉ A`. -/
theorem card_restrictInit_of_notMem {m : ℕ} {A : Finset (Fin (m + 1))}
    (hlast : Fin.last m ∉ A) :
    (restrictInit A).card = A.card := by
  have := congrArg Finset.card (map_castSucc_restrictInit_of_notMem hlast)
  simpa using this

/-- Cardinality of `restrictInit A` when `Fin.last m ∈ A`. -/
theorem card_restrictInit_of_mem {m : ℕ} {A : Finset (Fin (m + 1))}
    (hlast : Fin.last m ∈ A) :
    (restrictInit A).card + 1 = A.card := by
  have hnot : Fin.last m ∉ (restrictInit A).map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Fin.coe_castSuccEmb, not_exists, not_and]
    intro i _ h
    exact Fin.castSucc_ne_last i h
  have := congrArg Finset.card (insert_last_map_castSucc_restrictInit_of_mem hlast)
  rwa [Finset.card_insert_of_notMem hnot, Finset.card_map] at this

/-- Monotonicity of `restrictInit`. -/
theorem restrictInit_mono {m : ℕ} {A B : Finset (Fin (m + 1))} (hAB : A ⊆ B) :
    restrictInit A ⊆ restrictInit B := by
  intro i hi
  exact mem_restrictInit.mpr (hAB (mem_restrictInit.mp hi))

/-- Recursive construction of an `(ℓ + r)`-element superset `B ⊇ A` in `Fin n` for
`(ℓ + 1) * r + ℓ ≤ n` and `A.card = ℓ`. -/
noncomputable def constructUpper : (n ℓ r : ℕ) → Finset (Fin n) → Finset (Fin n)
  | 0, _, _, A => A
  | m + 1, ℓ, r, A =>
    if r = 0 then A
    else if ℓ = 0 then Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 < r)
    else if m + 1 = (ℓ + 1) * r + ℓ then A ∪ childrenSet r A
    else if Fin.last m ∉ A then
      (constructUpper m ℓ r (restrictInit A)).map Fin.castSuccEmb
    else
      insert (Fin.last m) ((constructUpper m (ℓ - 1) r (restrictInit A)).map Fin.castSuccEmb)

/-- Base case `r = 0` of `constructUpper`. -/
@[simp]
theorem constructUpper_zero_right (n ℓ : ℕ) (A : Finset (Fin n)) :
    constructUpper n ℓ 0 A = A := by
  cases n <;> simp [constructUpper]

/-- Base case `ℓ = 0` (with `r ≠ 0`, `n = m + 1`) of `constructUpper`: returns `{0, …, r - 1}`. -/
theorem constructUpper_zero_mid {m r : ℕ} (hr : r ≠ 0) (A : Finset (Fin (m + 1))) :
    constructUpper (m + 1) 0 r A = Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 < r) := by
  simp [constructUpper, hr]

/-- Critical branch `n = (ℓ + 1) * r + ℓ` (with `ℓ ≠ 0`, `r ≠ 0`) of `constructUpper`. -/
theorem constructUpper_critical {n ℓ r : ℕ} (hℓ : ℓ ≠ 0) (hr : r ≠ 0)
    (hn : n = (ℓ + 1) * r + ℓ) (A : Finset (Fin n)) :
    constructUpper n ℓ r A = A ∪ childrenSet r A := by
  cases n with
  | zero => omega
  | succ m => simp [constructUpper, hℓ, hr, hn]

/-- Inductive branch `n = m + 1 > (ℓ + 1) * r + ℓ` avoiding `Fin.last m`. -/
theorem constructUpper_gt_of_notMem {m ℓ r : ℕ} (hℓ : ℓ ≠ 0) (hr : r ≠ 0)
    (hgt : (ℓ + 1) * r + ℓ < m + 1) {A : Finset (Fin (m + 1))} (hlast : Fin.last m ∉ A) :
    constructUpper (m + 1) ℓ r A =
      (constructUpper m ℓ r (restrictInit A)).map Fin.castSuccEmb := by
  have hne : m + 1 ≠ (ℓ + 1) * r + ℓ := by omega
  simp [constructUpper, hℓ, hr, hne, hlast]

/-- Inductive branch `n = m + 1 > (ℓ + 1) * r + ℓ` containing `Fin.last m`. -/
theorem constructUpper_gt_of_mem {m ℓ r : ℕ} (hℓ : ℓ ≠ 0) (hr : r ≠ 0)
    (hgt : (ℓ + 1) * r + ℓ < m + 1) {A : Finset (Fin (m + 1))} (hlast : Fin.last m ∈ A) :
    constructUpper (m + 1) ℓ r A =
      insert (Fin.last m)
        ((constructUpper m (ℓ - 1) r (restrictInit A)).map Fin.castSuccEmb) := by
  have hne : m + 1 ≠ (ℓ + 1) * r + ℓ := by omega
  simp [constructUpper, hℓ, hr, hne, hlast]

/-- Correctness of `constructUpper`: whenever `(ℓ + 1) * r + ℓ ≤ n` and `A : Finset (Fin n)` has
`A.card = ℓ`, `B := constructUpper n ℓ r A` satisfies `A ⊆ B` and `B.card = ℓ + r`. -/
theorem constructUpper_spec :
    ∀ {n ℓ r : ℕ}, (ℓ + 1) * r + ℓ ≤ n →
      ∀ {A : Finset (Fin n)}, A.card = ℓ →
        A ⊆ constructUpper n ℓ r A ∧ (constructUpper n ℓ r A).card = ℓ + r := by
  intro n
  induction n with
  | zero =>
    intro ℓ r hn A hA
    have hℓ0 : ℓ = 0 := by omega
    have hr0 : r = 0 := by
      subst hℓ0
      omega
    subst hℓ0 hr0
    exact ⟨le_rfl, by simpa using hA⟩
  | succ m ih =>
    intro ℓ r hn A hA
    by_cases hr : r = 0
    · subst hr
      simp [hA]
    · by_cases hℓ : ℓ = 0
      · subst hℓ
        rw [constructUpper_zero_mid hr A]
        have hAempty : A = ∅ := Finset.card_eq_zero.mp hA
        rw [hAempty]
        refine ⟨Finset.empty_subset _, ?_⟩
        have hr_le : r ≤ m + 1 := by simpa using hn
        have hbij :
            (Finset.univ.filter fun i : Fin (m + 1) ↦ i.1 < r) =
              (Finset.univ : Finset (Fin r)).map (Fin.castLEOrderEmb hr_le).toEmbedding := by
          ext i
          rw [Finset.mem_filter, Finset.mem_map]
          constructor
          · rintro ⟨_, hi⟩
            exact ⟨⟨i.1, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · rintro ⟨j, _, rfl⟩
            exact ⟨Finset.mem_univ _, j.isLt⟩
        rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin, zero_add]
      · rcases eq_or_lt_of_le hn with heq | hgt
        · rw [constructUpper_critical hℓ hr heq.symm A]
          refine ⟨Finset.subset_union_left, ?_⟩
          rw [Finset.card_union_of_disjoint (disjoint_childrenSet r A), hA,
            card_childrenSet (Nat.pos_of_ne_zero hr) heq.symm hA]
        · by_cases hlast : Fin.last m ∈ A
          · rw [constructUpper_gt_of_mem hℓ hr hgt hlast]
            have hcard' : (restrictInit A).card = ℓ - 1 := by
              have := card_restrictInit_of_mem hlast
              omega
            have hbound' : (ℓ - 1 + 1) * r + (ℓ - 1) ≤ m := by
              have hℓ1 : ℓ - 1 + 1 = ℓ := by omega
              rw [hℓ1]
              have hmul : (ℓ + 1) * r = ℓ * r + r := Nat.succ_mul ℓ r
              omega
            obtain ⟨hsub', hc'⟩ := ih hbound' hcard'
            have hnotMem_map :
                Fin.last m ∉
                  (constructUpper m (ℓ - 1) r (restrictInit A)).map Fin.castSuccEmb := by
              simp only [Finset.mem_map, Fin.coe_castSuccEmb, not_exists, not_and]
              intro i _ hi
              exact Fin.castSucc_ne_last i hi
            refine ⟨?_, ?_⟩
            · calc A
                _ = insert (Fin.last m) ((restrictInit A).map Fin.castSuccEmb) :=
                    (insert_last_map_castSucc_restrictInit_of_mem hlast).symm
                _ ⊆ insert (Fin.last m)
                      ((constructUpper m (ℓ - 1) r (restrictInit A)).map Fin.castSuccEmb) :=
                    Finset.insert_subset_insert (Fin.last m) (Finset.map_subset_map.mpr hsub')
            · rw [Finset.card_insert_of_notMem hnotMem_map, Finset.card_map, hc']
              omega
          · rw [constructUpper_gt_of_notMem hℓ hr hgt hlast]
            have hcard' : (restrictInit A).card = ℓ := by
              rw [card_restrictInit_of_notMem hlast, hA]
            have hbound' : (ℓ + 1) * r + ℓ ≤ m := by omega
            obtain ⟨hsub', hc'⟩ := ih hbound' hcard'
            refine ⟨?_, ?_⟩
            · calc A
                _ = (restrictInit A).map Fin.castSuccEmb :=
                    (map_castSucc_restrictInit_of_notMem hlast).symm
                _ ⊆ (constructUpper m ℓ r (restrictInit A)).map Fin.castSuccEmb :=
                    Finset.map_subset_map.mpr hsub'
            · rw [Finset.card_map, hc']

/-- Pairwise disjointness of the intervals `[A, constructUpper n ℓ r A]` across distinct `ℓ`-sets
`A₁ ≠ A₂` when `(ℓ + 1) * r + ℓ ≤ n`. -/
theorem disjoint_constructUpper_intervals :
    ∀ {n ℓ r : ℕ}, (ℓ + 1) * r + ℓ ≤ n →
      ∀ {A₁ A₂ : Finset (Fin n)}, A₁.card = ℓ → A₂.card = ℓ → A₁ ≠ A₂ →
        Disjoint (Finset.Icc A₁ (constructUpper n ℓ r A₁))
          (Finset.Icc A₂ (constructUpper n ℓ r A₂)) := by
  intro n
  induction n with
  | zero =>
    intro ℓ r _ A₁ A₂ _ _ hne
    exfalso
    exact hne (Subsingleton.elim A₁ A₂)
  | succ m ih =>
    intro ℓ r hn A₁ A₂ hA₁ hA₂ hne
    by_cases hr : r = 0
    · subst hr
      simp only [constructUpper_zero_right, Finset.Icc_self]
      exact Finset.disjoint_singleton.mpr hne
    · by_cases hℓ : ℓ = 0
      · subst hℓ
        exfalso
        exact hne ((Finset.card_eq_zero.mp hA₁).trans (Finset.card_eq_zero.mp hA₂).symm)
      · rcases eq_or_lt_of_le hn with heq | hgt
        · rw [constructUpper_critical hℓ hr heq.symm A₁,
            constructUpper_critical hℓ hr heq.symm A₂]
          exact disjoint_critical_intervals heq.symm hA₁ hA₂ hne
        · by_cases hl₁ : Fin.last m ∈ A₁ <;> by_cases hl₂ : Fin.last m ∈ A₂
          · rw [constructUpper_gt_of_mem hℓ hr hgt hl₁,
              constructUpper_gt_of_mem hℓ hr hgt hl₂]
            have hc₁ : (restrictInit A₁).card = ℓ - 1 := by
              have := card_restrictInit_of_mem hl₁
              omega
            have hc₂ : (restrictInit A₂).card = ℓ - 1 := by
              have := card_restrictInit_of_mem hl₂
              omega
            have hne' : restrictInit A₁ ≠ restrictInit A₂ := by
              intro hEq
              apply hne
              rw [← insert_last_map_castSucc_restrictInit_of_mem hl₁,
                ← insert_last_map_castSucc_restrictInit_of_mem hl₂, hEq]
            have hbound' : (ℓ - 1 + 1) * r + (ℓ - 1) ≤ m := by
              have hℓ1 : ℓ - 1 + 1 = ℓ := by omega
              rw [hℓ1]
              have hmul : (ℓ + 1) * r = ℓ * r + r := Nat.succ_mul ℓ r
              omega
            have hdisj' := ih hbound' hc₁ hc₂ hne'
            rw [Finset.disjoint_left]
            intro H hH₁ hH₂
            rw [Finset.mem_Icc] at hH₁ hH₂
            have h_in₁ : restrictInit H ∈
                Finset.Icc (restrictInit A₁)
                  (constructUpper m (ℓ - 1) r (restrictInit A₁)) := by
              rw [Finset.mem_Icc]
              refine ⟨restrictInit_mono hH₁.1, fun i hi ↦ ?_⟩
              have hiH : i.castSucc ∈ H := mem_restrictInit.mp hi
              have hmem := hH₁.2 hiH
              rw [Finset.mem_insert, Finset.mem_map] at hmem
              rcases hmem with hlast_eq | ⟨j, hj, hjeq⟩
              · exact False.elim (Fin.castSucc_ne_last i hlast_eq)
              · exact Fin.castSuccEmb.injective hjeq ▸ hj
            have h_in₂ : restrictInit H ∈
                Finset.Icc (restrictInit A₂)
                  (constructUpper m (ℓ - 1) r (restrictInit A₂)) := by
              rw [Finset.mem_Icc]
              refine ⟨restrictInit_mono hH₂.1, fun i hi ↦ ?_⟩
              have hiH : i.castSucc ∈ H := mem_restrictInit.mp hi
              have hmem := hH₂.2 hiH
              rw [Finset.mem_insert, Finset.mem_map] at hmem
              rcases hmem with hlast_eq | ⟨j, hj, hjeq⟩
              · exact False.elim (Fin.castSucc_ne_last i hlast_eq)
              · exact Fin.castSuccEmb.injective hjeq ▸ hj
            exact Finset.disjoint_left.mp hdisj' h_in₁ h_in₂
          · rw [constructUpper_gt_of_mem hℓ hr hgt hl₁,
              constructUpper_gt_of_notMem hℓ hr hgt hl₂, Finset.disjoint_left]
            intro H hH₁ hH₂
            rw [Finset.mem_Icc] at hH₁ hH₂
            have hlastH : Fin.last m ∈ H := hH₁.1 hl₁
            have hmem := hH₂.2 hlastH
            rw [Finset.mem_map] at hmem
            rcases hmem with ⟨i, _, hi⟩
            exact Fin.castSucc_ne_last i hi
          · rw [constructUpper_gt_of_notMem hℓ hr hgt hl₁,
              constructUpper_gt_of_mem hℓ hr hgt hl₂, Finset.disjoint_left]
            intro H hH₁ hH₂
            rw [Finset.mem_Icc] at hH₁ hH₂
            have hlastH : Fin.last m ∈ H := hH₂.1 hl₂
            have hmem := hH₁.2 hlastH
            rw [Finset.mem_map] at hmem
            rcases hmem with ⟨i, _, hi⟩
            exact Fin.castSucc_ne_last i hi
          · rw [constructUpper_gt_of_notMem hℓ hr hgt hl₁,
              constructUpper_gt_of_notMem hℓ hr hgt hl₂]
            have hc₁ : (restrictInit A₁).card = ℓ := by
              rw [card_restrictInit_of_notMem hl₁, hA₁]
            have hc₂ : (restrictInit A₂).card = ℓ := by
              rw [card_restrictInit_of_notMem hl₂, hA₂]
            have hne' : restrictInit A₁ ≠ restrictInit A₂ := by
              intro hEq
              apply hne
              rw [← map_castSucc_restrictInit_of_notMem hl₁,
                ← map_castSucc_restrictInit_of_notMem hl₂, hEq]
            have hbound' : (ℓ + 1) * r + ℓ ≤ m := by omega
            have hdisj' := ih hbound' hc₁ hc₂ hne'
            rw [Finset.disjoint_left]
            intro H hH₁ hH₂
            rw [Finset.mem_Icc] at hH₁ hH₂
            have h_in₁ : restrictInit H ∈
                Finset.Icc (restrictInit A₁) (constructUpper m ℓ r (restrictInit A₁)) := by
              rw [Finset.mem_Icc]
              refine ⟨restrictInit_mono hH₁.1, fun i hi ↦ ?_⟩
              have hiH : i.castSucc ∈ H := mem_restrictInit.mp hi
              have hmem := hH₁.2 hiH
              rw [Finset.mem_map] at hmem
              rcases hmem with ⟨j, hj, hjeq⟩
              exact Fin.castSuccEmb.injective hjeq ▸ hj
            have h_in₂ : restrictInit H ∈
                Finset.Icc (restrictInit A₂) (constructUpper m ℓ r (restrictInit A₂)) := by
              rw [Finset.mem_Icc]
              refine ⟨restrictInit_mono hH₂.1, fun i hi ↦ ?_⟩
              have hiH : i.castSucc ∈ H := mem_restrictInit.mp hi
              have hmem := hH₂.2 hiH
              rw [Finset.mem_map] at hmem
              rcases hmem with ⟨j, hj, hjeq⟩
              exact Fin.castSuccEmb.injective hjeq ▸ hj
            exact Finset.disjoint_left.mp hdisj' h_in₁ h_in₂

/-- The explicit family of $\binom{n}{\ell}$ intervals
$\{[A, B(n, \ell, r, A)] : A \in \binom{[n]}{\ell}\}$ produced by `constructUpper`. -/
noncomputable def constructedIntervalFamily (n ℓ r : ℕ) : Finset (Finset (Finset (Fin n))) :=
  ((Finset.univ : Finset (Fin n)).powersetCard ℓ).image
    fun A ↦ Finset.Icc A (constructUpper n ℓ r A)

/-- Definitional unfolding of `constructedIntervalFamily`. -/
theorem constructedIntervalFamily_def (n ℓ r : ℕ) :
    constructedIntervalFamily n ℓ r =
      ((Finset.univ : Finset (Fin n)).powersetCard ℓ).image
        (fun A ↦ Finset.Icc A (constructUpper n ℓ r A)) := by
  rfl

/-- Whenever `(ℓ + 1) * r + ℓ ≤ n`, `constructedIntervalFamily n ℓ r` is an interval packing in
$\mathcal{P}_{n; \ell, \ell + r}$ of cardinality $\binom{n}{\ell}$. -/
theorem isIntervalPacking_constructedIntervalFamily {n ℓ r : ℕ}
    (hn : (ℓ + 1) * r + ℓ ≤ n) :
    IsIntervalPacking ℓ (ℓ + r) (constructedIntervalFamily n ℓ r) ∧
      (constructedIntervalFamily n ℓ r).card = n.choose ℓ := by
  have hinj : Set.InjOn (fun A ↦ Finset.Icc A (constructUpper n ℓ r A))
      ((Finset.univ : Finset (Fin n)).powersetCard ℓ : Set (Finset (Fin n))) := by
    intro A₁ hA₁ A₂ hA₂ hEq
    have hs₁ := (constructUpper_spec hn (Finset.mem_powersetCard.mp hA₁).2).1
    have hs₂ := (constructUpper_spec hn (Finset.mem_powersetCard.mp hA₂).2).1
    exact (eq_endpoints_of_Icc_eq hs₁ hs₂ hEq).1
  refine ⟨isIntervalPacking_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · intro I hI
    rw [constructedIntervalFamily_def, Finset.mem_image] at hI
    rcases hI with ⟨A, hA, rfl⟩
    have hAc : A.card = ℓ := (Finset.mem_powersetCard.mp hA).2
    obtain ⟨hsub, hcard⟩ := constructUpper_spec hn hAc
    exact isMaximalInterval_iff.mpr ⟨A, constructUpper n ℓ r A, hsub, hAc, hcard, rfl⟩
  · intro I₁ hI₁ I₂ hI₂ hne
    rw [Finset.mem_coe, constructedIntervalFamily_def, Finset.mem_image] at hI₁ hI₂
    rcases hI₁ with ⟨A₁, hA₁, rfl⟩
    rcases hI₂ with ⟨A₂, hA₂, rfl⟩
    have hAne : A₁ ≠ A₂ := fun h ↦ hne (by rw [h])
    exact disjoint_constructUpper_intervals hn
      (Finset.mem_powersetCard.mp hA₁).2 (Finset.mem_powersetCard.mp hA₂).2 hAne
  · rw [constructedIntervalFamily_def, Finset.card_image_of_injOn hinj,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

end RecursiveConstruction

section MainResults

/-- Let $\ell, r \ge 0$. If $n \ge (\ell + 1) r + \ell$, then
$\nu_{n; \ell, \ell + r} = \binom{n}{\ell}$. -/
theorem intervalPackingNum_eq_choose {n ℓ r : ℕ} (hn : (ℓ + 1) * r + ℓ ≤ n) :
    intervalPackingNum (Fin n) ℓ (ℓ + r) = n.choose ℓ := by
  refine le_antisymm ?_ ?_
  · simpa using intervalPackingNum_le_choose (Fin n) ℓ (ℓ + r)
  · obtain ⟨hpack, hcard⟩ := isIntervalPacking_constructedIntervalFamily hn
    exact hcard ▸ card_le_intervalPackingNum hpack

/-- General finite-type interval packing theorem: for any finite type `α` with
`Fintype.card α ≥ (ℓ + 1) * r + ℓ`, $\nu_{\alpha; \ell, \ell + r} = \binom{|\alpha|}{\ell}$. -/
theorem intervalPackingNum_eq_choose_of_fintype {α : Type*} [Fintype α] [DecidableEq α]
    {ℓ r : ℕ} (hn : (ℓ + 1) * r + ℓ ≤ Fintype.card α) :
    intervalPackingNum α ℓ (ℓ + r) = (Fintype.card α).choose ℓ := by
  rw [intervalPackingNum_congr (Fintype.equivFin α) ℓ (ℓ + r)]
  exact intervalPackingNum_eq_choose hn

/-- Affirmative resolution of Engel's interval packing problem for all $0 \le \ell \le u$: if
$u \le (n + \ell^2)/(\ell + 1)$, then $\nu_{n; \ell, u} = \binom{n}{\ell}$. -/
theorem engel_problem_affirmative {n ℓ u : ℕ} (hlu : ℓ ≤ u)
    (hu : (u : ℝ) ≤ ((n : ℝ) + (ℓ : ℝ) ^ 2) / ((ℓ : ℝ) + 1)) :
    intervalPackingNum (Fin n) ℓ u = n.choose ℓ := by
  have hmul_real : (u : ℝ) * ((ℓ : ℝ) + 1) ≤ (n : ℝ) + (ℓ : ℝ) ^ 2 :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < (ℓ : ℝ) + 1)).mp hu
  have hmul_nat : u * (ℓ + 1) ≤ n + ℓ ^ 2 := by exact_mod_cast hmul_real
  let r : ℕ := u - ℓ
  have hu_eq : u = ℓ + r := by omega
  have hn_ge : (ℓ + 1) * r + ℓ ≤ n := by
    have : (ℓ + r) * (ℓ + 1) ≤ n + ℓ ^ 2 := hu_eq ▸ hmul_nat
    nlinarith
  rw [hu_eq]
  exact intervalPackingNum_eq_choose hn_ge

/-- Characterization of full interval packing: for $\ell \le u \le n$, we have
$\nu_{n; \ell, u} = \binom{n}{\ell}$ if and only if $u \le (n + \ell^2)/(\ell + 1)$
(equivalently $(\ell + 1) u \le n + \ell^2$). -/
theorem intervalPackingNum_eq_choose_iff {n ℓ u : ℕ} (hlu : ℓ ≤ u) (hun : u ≤ n) :
    intervalPackingNum (Fin n) ℓ u = n.choose ℓ ↔
      (u : ℝ) ≤ ((n : ℝ) + (ℓ : ℝ) ^ 2) / ((ℓ : ℝ) + 1) :=
  ⟨fun h ↦ (le_bound_of_intervalPackingNum_eq (hlu.trans hun) hlu h).2,
    engel_problem_affirmative hlu⟩

/-- Concrete non-degenerate specialization in Engel's open regime ($\ell = 3$, $u = 5$, $n = 12$,
strictly above the critical threshold $(\ell + 1) r + \ell = 11$):
$\nu_{12; 3, 5} = \binom{12}{3} = 220$, witnessed by an explicit 220-interval packing in
$\mathcal{P}_{12; 3, 5}$. -/
theorem example_engel_twelve_three_five :
    intervalPackingNum (Fin 12) 3 5 = 220 ∧
      IsIntervalPacking 3 5 (constructedIntervalFamily 12 3 2) ∧
      (constructedIntervalFamily 12 3 2).card = 220 := by
  have hbound : (5 : ℝ) ≤ ((12 : ℝ) + (3 : ℝ) ^ 2) / ((3 : ℝ) + 1) := by norm_num
  have hnu := engel_problem_affirmative (n := 12) (ℓ := 3) (u := 5) (by decide) hbound
  have hpack := isIntervalPacking_constructedIntervalFamily (n := 12) (ℓ := 3) (r := 2) (by decide)
  have hc : (12 : ℕ).choose 3 = 220 := by decide
  rw [hc] at hnu hpack
  exact ⟨hnu, hpack.1, hpack.2⟩

end MainResults

end Papers.arxiv_2607_04794
