module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxian Dong, Jianxi Mao, "Engel's Interval
   Packing Problem in the Boolean Lattice", arXiv:2607.04794v2, https://arxiv.org/abs/2607.04794.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_04794/README.md.
-/

public import PaperLib.Combinatorics.SetFamily.SetPair
public import PaperLib.Combinatorics.SetFamily.SkewTwoFamilies
public import Papers.arxiv_2607_04794.MainTheorem

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

/-!
# Weakly Cross-Intersecting Set-Pair Systems and the Three-Level Case

Section 4 of Yuxian Dong and Jianxi Mao, *Engel's Interval Packing Problem in the Boolean Lattice*
(`arXiv:2607.04794v2`):

1. **Section 4.1 — Weakly cross-intersecting set-pair systems**:
   - Connection between Bollobás systems (`Finset.IsCrossDisjointPairs`) and weakly
     cross-intersecting set-pair systems (`Finset.IsSkewCrossDisjointPairs`).
   - Engel's bijection (`disjoint_Icc_iff_not_disjoint_compl`,
     `exists_isSkewCrossDisjointPairs_iff_exists_isIntervalPacking`) between interval packings
     in $\mathcal{P}_{\alpha; p, |\alpha| - q}$ and uniform $(p, q)$ weakly cross-intersecting
     set-pair systems on $\alpha$.
   - **Corollary 4.1** (`\label{cor:set-pair}`, `intervalPackingNum_ge_choose_set_pair`) and the
     resulting existence of a weakly cross-intersecting $(p, q)$-set-pair system of size
     $\binom{p + q + \lfloor q / p \rfloor}{p}$ (`exists_isSkewCrossDisjointPairs_card_eq_choose`).
2. **Section 4.2 — The three-level case ($u = \ell + 2$) and Open Problem 4.2**:
   - Three-level upper bound $\nu_{n; \ell, \ell + 2} \le
     \min\{\binom{n}{\ell}, \lfloor \frac{1}{2}\binom{n}{\ell + 1} \rfloor, \binom{n}{\ell + 2}\}$
     (`intervalPackingNum_add_two_le`).
   - Exact evaluations in both extreme ranges: $\nu_{n; \ell, \ell + 2} = \binom{n}{\ell}$ when
     $n \ge 3\ell + 2$ (`intervalPackingNum_add_two_of_ge`) and
     $\nu_{n; \ell, \ell + 2} = \binom{n}{\ell + 2}$ when $2n \le 3\ell + 4$ and $\ell + 2 \le n$
     (`intervalPackingNum_add_two_of_two_mul_le`).
   - Canonical `Prop` predicate `ThreeLevelCentralRangeProblem` for the open question in
     Problem 4.2 (lines 755–766), together with verification outside the central range.

## Main declarations

- `isSkewCrossDisjointPairs_of_isCrossDisjointPairs`: every Bollobás system is weakly
  cross-intersecting.
- `disjoint_Icc_iff_not_disjoint_compl`: two intervals $[X_1, Y_1]$ and $[X_2, Y_2]$ are disjoint
  iff $X_1 \cap Y_2^{\mathsf{c}} \ne \varnothing$ or $X_2 \cap Y_1^{\mathsf{c}} \ne \varnothing$.
- `exists_isSkewCrossDisjointPairs_iff_exists_isIntervalPacking`: exact equivalence between
  $m$-element interval packings in $\mathcal{P}_{\alpha; p, |\alpha| - q}$ and $m$-indexed uniform
  $(p, q)$ weakly cross-intersecting set-pair systems.
- `intervalPackingNum_ge_choose_set_pair`: lower bound on $\nu_{n; p, n - q}$ when
  $n \ge p + q + \lfloor q / p \rfloor$.
- `exists_isSkewCrossDisjointPairs_card_eq_choose`: explicit construction of a uniform $(p, q)$
  weakly cross-intersecting set-pair system in $[n]$ of size
  $\binom{p + q + \lfloor q / p \rfloor}{p}$.
- `threeLevelBound`, `intervalPackingNum_add_two_le`, `intervalPackingNum_add_two_of_ge`,
  `intervalPackingNum_add_two_of_two_mul_le`, `ThreeLevelCentralRangeProblem`,
  `threeLevelCentralRangeProblem_iff_central_range`.

## Source correspondence

- `Engel_s_interval_packing_problems_921.tex` (`arXiv:2607.04794v2`):
  - Section 4.1 (lines 641–672): `isSkewCrossDisjointPairs_of_isCrossDisjointPairs`,
    `disjoint_Icc_iff_not_disjoint_compl`,
    `exists_isSkewCrossDisjointPairs_iff_exists_isIntervalPacking`.
  - Corollary 4.1 (`\label{cor:set-pair}`, lines 693–707): `intervalPackingNum_ge_choose_set_pair`,
    `exists_isSkewCrossDisjointPairs_card_eq_choose`.
  - Section 4.2 three-level bounds (lines 710–739): `threeLevelBound`,
    `intervalPackingNum_add_two_le`, `intervalPackingNum_add_two_of_ge`,
    `intervalPackingNum_add_two_of_two_mul_le`.
  - Problem 4.2 (lines 755–766): `ThreeLevelCentralRangeProblem`,
    `intervalPackingNum_add_two_eq_threeLevelBound_outside_central`,
    `threeLevelCentralRangeProblem_iff_central_range`.
-/

public section

namespace Papers.arxiv_2607_04794

section SetPairSystems

open PaperLib

/-- Every Bollobás set-pair system (`Finset.IsCrossDisjointPairs`) is a weakly cross-intersecting
set-pair system (`Finset.IsSkewCrossDisjointPairs`). -/
theorem isSkewCrossDisjointPairs_of_isCrossDisjointPairs {α ι : Type*}
    {A B : ι → Finset α} (h : Finset.IsCrossDisjointPairs A B) :
    Finset.IsSkewCrossDisjointPairs A B :=
  Finset.isSkewCrossDisjointPairs_iff.mpr
    ⟨h.disjoint, fun _ _ hij ↦ Or.inl (h.not_disjoint hij)⟩

private lemma finset_disjoint_compl_right_iff_subset {α : Type*} [Fintype α] [DecidableEq α]
    {X Y : Finset α} : Disjoint X Yᶜ ↔ X ⊆ Y := by
  rw [Finset.disjoint_left]
  constructor
  · intro h x hx
    by_contra hxY
    exact h hx (Finset.mem_compl.mpr hxY)
  · intro h x hx hxY
    exact Finset.mem_compl.mp hxY (h hx)

/-- For subsets `X₁ ⊆ Y₁` and `X₂ ⊆ Y₂` of a finite type `α`, the intervals `[X₁, Y₁]` and
`[X₂, Y₂]` are disjoint if and only if `¬ Disjoint X₁ Y₂ᶜ ∨ ¬ Disjoint X₂ Y₁ᶜ`. -/
theorem disjoint_Icc_iff_not_disjoint_compl {α : Type*} [Fintype α] [DecidableEq α]
    {X₁ Y₁ X₂ Y₂ : Finset α} (h₁ : X₁ ⊆ Y₁) (h₂ : X₂ ⊆ Y₂) :
    Disjoint (Finset.Icc X₁ Y₁) (Finset.Icc X₂ Y₂) ↔
      ¬ Disjoint X₁ Y₂ᶜ ∨ ¬ Disjoint X₂ Y₁ᶜ := by
  constructor
  · intro hdisj
    by_contra hboth
    push Not at hboth
    have hX₁Y₂ : X₁ ⊆ Y₂ := finset_disjoint_compl_right_iff_subset.mp hboth.1
    have hX₂Y₁ : X₂ ⊆ Y₁ := finset_disjoint_compl_right_iff_subset.mp hboth.2
    let Z : Finset α := X₁ ∪ X₂
    have hZ₁ : Z ∈ Finset.Icc X₁ Y₁ :=
      Finset.mem_Icc.mpr ⟨Finset.subset_union_left, Finset.union_subset h₁ hX₂Y₁⟩
    have hZ₂ : Z ∈ Finset.Icc X₂ Y₂ :=
      Finset.mem_Icc.mpr ⟨Finset.subset_union_right, Finset.union_subset hX₁Y₂ h₂⟩
    exact Finset.disjoint_left.mp hdisj hZ₁ hZ₂
  · intro hor
    rw [Finset.disjoint_left]
    intro Z hZ₁ hZ₂
    rw [Finset.mem_Icc] at hZ₁ hZ₂
    rcases hor with hnd₁ | hnd₂
    · exact hnd₁ (finset_disjoint_compl_right_iff_subset.mpr (hZ₁.1.trans hZ₂.2))
    · exact hnd₂ (finset_disjoint_compl_right_iff_subset.mpr (hZ₂.1.trans hZ₁.2))

/-- Exact correspondence between interval packings of size `m` in
$\mathcal{P}_{\alpha; p, |\alpha| - q}$ (when $p + q \le |\alpha|$) and uniform $(p, q)$ weakly
cross-intersecting set-pair systems of size `m` on `α`. -/
theorem exists_isSkewCrossDisjointPairs_iff_exists_isIntervalPacking
    {α : Type*} [Fintype α] [DecidableEq α] {p q m : ℕ} (hpq : p + q ≤ Fintype.card α) :
    (∃ A B : Fin m → Finset α,
        Finset.IsSkewCrossDisjointPairs A B ∧
        (∀ i, (A i).card = p ∧ (B i).card = q)) ↔
      ∃ ℱ : Finset (Finset (Finset α)),
        IsIntervalPacking p (Fintype.card α - q) ℱ ∧ ℱ.card = m := by
  constructor
  · rintro ⟨A, B, hskew, hcard⟩
    let I : Fin m → Finset (Finset α) := fun i ↦ Finset.Icc (A i) (B i)ᶜ
    have hsub : ∀ i, A i ⊆ (B i)ᶜ := fun i ↦
      finset_disjoint_compl_right_iff_subset.mp (by simpa using hskew.disjoint i)
    have hdisj_pair : ∀ ⦃i j : Fin m⦄, i ≠ j → Disjoint (I i) (I j) := by
      intro i j hij
      rw [disjoint_Icc_iff_not_disjoint_compl (hsub i) (hsub j), compl_compl, compl_compl]
      exact hskew.not_disjoint_or hij
    have hinj : Function.Injective I := by
      intro i j hEq
      by_contra hij
      have hd := hdisj_pair hij
      rw [hEq, Finset.disjoint_self_iff_empty] at hd
      exact (Finset.nonempty_Icc.mpr (hsub j)).ne_empty hd
    refine ⟨Finset.univ.image I, isIntervalPacking_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · intro J hJ
      rcases Finset.mem_image.mp hJ with ⟨i, _, rfl⟩
      refine isMaximalInterval_iff.mpr ⟨A i, (B i)ᶜ, hsub i, (hcard i).1, ?_, rfl⟩
      rw [Finset.card_compl, (hcard i).2]
    · intro J₁ hJ₁ J₂ hJ₂ hne
      rcases Finset.mem_image.mp hJ₁ with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hJ₂ with ⟨j, _, rfl⟩
      exact hdisj_pair fun hij ↦ hne (congrArg I hij)
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · rintro ⟨ℱ, hℱ, hℱcard⟩
    obtain ⟨hℱmax, hℱdisj⟩ := isIntervalPacking_iff.mp hℱ
    obtain ⟨e⟩ : Nonempty (Fin m ≃ ℱ) := by
      rw [← Fintype.card_eq, Fintype.card_fin, Fintype.card_coe]
      exact hℱcard.symm
    have hex : ∀ i : Fin m, ∃ X Y : Finset α,
        X ⊆ Y ∧ X.card = p ∧ Y.card = Fintype.card α - q ∧ (e i).1 = Finset.Icc X Y :=
      fun i ↦ isMaximalInterval_iff.mp (hℱmax (e i).1 (e i).2)
    let A : Fin m → Finset α := fun i ↦ (hex i).choose
    let Y : Fin m → Finset α := fun i ↦ (hex i).choose_spec.choose
    let B : Fin m → Finset α := fun i ↦ (Y i)ᶜ
    refine ⟨A, B, Finset.isSkewCrossDisjointPairs_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · intro i
      have hAY : A i ⊆ Y i := (hex i).choose_spec.choose_spec.1
      exact finset_disjoint_compl_right_iff_subset.mpr hAY
    · intro i j hij
      have hne_val : (e i).1 ≠ (e j).1 := Subtype.coe_ne_coe.mpr (e.injective.ne hij)
      have hdisj : Disjoint (Finset.Icc (A i) (Y i)) (Finset.Icc (A j) (Y j)) := by
        have hI : (e i).1 = Finset.Icc (A i) (Y i) :=
          (hex i).choose_spec.choose_spec.2.2.2
        have hJ : (e j).1 = Finset.Icc (A j) (Y j) :=
          (hex j).choose_spec.choose_spec.2.2.2
        rw [← hI, ← hJ]
        exact hℱdisj (e i).2 (e j).2 hne_val
      exact (disjoint_Icc_iff_not_disjoint_compl
        (hex i).choose_spec.choose_spec.1
        (hex j).choose_spec.choose_spec.1).mp hdisj
    · intro i
      have hAc : (A i).card = p := (hex i).choose_spec.choose_spec.2.1
      have hYc : (Y i).card = Fintype.card α - q := (hex i).choose_spec.choose_spec.2.2.1
      refine ⟨hAc, ?_⟩
      change (Y i)ᶜ.card = q
      rw [Finset.card_compl, hYc]
      omega

/-- For natural numbers $p, q$ with $0 < p$, if $n \ge p + q + \lfloor q / p \rfloor$, then
$\nu_{n; p, n - q} \ge \binom{p + q + \lfloor q / p \rfloor}{p}$. -/
theorem intervalPackingNum_ge_choose_set_pair {n p q : ℕ}
    (hp : 0 < p) (hn : p + q + q / p ≤ n) :
    (p + q + q / p).choose p ≤ intervalPackingNum (Fin n) p (n - q) := by
  obtain ⟨r, hr⟩ : ∃ r, r = q / p := ⟨_, rfl⟩
  rw [← hr] at hn ⊢
  let N : ℕ := p + q + r
  have hmul : p * r ≤ q := by
    have hmul' : r * p ≤ q := (Nat.le_div_iff_mul_le hp).mp hr.le
    linarith
  have hN_bound : (p + 1) * r + p ≤ N := by
    dsimp [N]
    linarith
  have hNq : N - q = p + r := by omega
  have h_at_N : intervalPackingNum (Fin N) p (N - q) = N.choose p := by
    rw [hNq]
    exact intervalPackingNum_eq_choose hN_bound
  have hlift := intervalPackingNum_lift_fin (ℓ := p) (u := N - q) hn
  have hu_eq : N - q + (n - N) = n - q := by omega
  rw [h_at_N, hu_eq] at hlift
  exact hlift

/-- For natural numbers $p, q$ with $0 < p$ and $n \ge p + q + \lfloor q / p \rfloor$, there
exists a uniform $(p, q)$ weakly cross-intersecting set-pair system in $[n]$ of size
$\binom{p + q + \lfloor q / p \rfloor}{p}$. -/
theorem exists_isSkewCrossDisjointPairs_card_eq_choose {n p q : ℕ}
    (hp : 0 < p) (hn : p + q + q / p ≤ n) :
    ∃ A B : Fin ((p + q + q / p).choose p) → Finset (Fin n),
      Finset.IsSkewCrossDisjointPairs A B ∧
        ∀ i, (A i).card = p ∧ (B i).card = q := by
  classical
  have hnu := intervalPackingNum_ge_choose_set_pair hp hn
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isIntervalPacking_card_eq (Fin n) p (n - q)
  have hm_le : (p + q + q / p).choose p ≤ ℱ.card := hcard ▸ hnu
  obtain ⟨ℱ', hℱ'sub, hℱ'card⟩ := Finset.exists_subset_card_eq hm_le
  have hℱ'pack : IsIntervalPacking p (n - q) ℱ' := by
    rw [isIntervalPacking_iff] at hℱ ⊢
    exact ⟨fun I hI ↦ hℱ.1 I (hℱ'sub hI), hℱ.2.subset hℱ'sub⟩
  have hpq : p + q ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact (Nat.le_add_right (p + q) (q / p)).trans hn
  exact (exists_isSkewCrossDisjointPairs_iff_exists_isIntervalPacking hpq).mpr
    ⟨ℱ', by simpa using hℱ'pack, hℱ'card⟩

/-- Non-degenerate intended-domain specialization of the set-pair lower bound: for $p = 2$,
$q = 3$, $n = 7$ ($p + q + \lfloor q / p \rfloor = 6 \le 7$), there exists a uniform $(2, 3)$ weakly
cross-intersecting set-pair system in `Fin 7` of size $\binom{6}{2} = 15$, and
$\nu_{7; 2, 4} \ge 15$. -/
theorem example_set_pair_two_three_seven :
    15 ≤ intervalPackingNum (Fin 7) 2 4 ∧
      ∃ A B : Fin 15 → Finset (Fin 7),
        Finset.IsSkewCrossDisjointPairs A B ∧
          ∀ i, (A i).card = 2 ∧ (B i).card = 3 := by
  have h1 :=
    intervalPackingNum_ge_choose_set_pair (n := 7) (p := 2) (q := 3) (by decide) (by decide)
  have h2 :=
    exists_isSkewCrossDisjointPairs_card_eq_choose (n := 7) (p := 2) (q := 3)
      (by decide) (by decide)
  have hc : (2 + 3 + 3 / 2).choose 2 = 15 := by decide
  have hsub : 7 - 3 = 4 := rfl
  rw [hc, hsub] at h1
  rw [hc] at h2
  exact ⟨h1, h2⟩

end SetPairSystems

section ThreeLevelCase

/-- Upper-bound expression
$\min\left\{\binom{n}{\ell},\, \left\lfloor \frac{1}{2}\binom{n}{\ell + 1}\right\rfloor,\,
\binom{n}{\ell + 2}\right\}$ for the three-level interval packing number
$\nu_{n; \ell, \ell + 2}$. -/
def threeLevelBound (n ℓ : ℕ) : ℕ :=
  min (n.choose ℓ) (min (n.choose (ℓ + 1) / 2) (n.choose (ℓ + 2)))

/-- Definitional unfolding of `threeLevelBound`. -/
theorem threeLevelBound_def (n ℓ : ℕ) :
    threeLevelBound n ℓ = min (n.choose ℓ) (min (n.choose (ℓ + 1) / 2) (n.choose (ℓ + 2))) := by
  rfl

/-- Three-level upper bound: for all $n, \ell \ge 0$,
$\nu_{n; \ell, \ell + 2} \le \min\{\binom{n}{\ell}, \lfloor \frac{1}{2}\binom{n}{\ell + 1}\rfloor,
\binom{n}{\ell + 2}\}$. -/
theorem intervalPackingNum_add_two_le (n ℓ : ℕ) :
    intervalPackingNum (Fin n) ℓ (ℓ + 2) ≤ threeLevelBound n ℓ := by
  classical
  rw [threeLevelBound_def, le_min_iff, le_min_iff]
  refine ⟨?_, ?_, ?_⟩
  · simpa using intervalPackingNum_le_choose (Fin n) ℓ (ℓ + 2)
  · obtain ⟨ℱ, hℱ, hcard⟩ := exists_isIntervalPacking_card_eq (Fin n) ℓ (ℓ + 2)
    obtain ⟨hℱmax, hℱdisj⟩ := isIntervalPacking_iff.mp hℱ
    rw [← hcard]
    let S : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard (ℓ + 1)
    have hsub : ℱ.biUnion (fun I ↦ I.filter fun X ↦ X.card = ℓ + 1) ⊆ S := by
      intro X hX
      rcases Finset.mem_biUnion.mp hX with ⟨I, _, hXI⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ X, (Finset.mem_filter.mp hXI).2⟩
    have hdisj :
        (ℱ : Set (Finset (Finset (Fin n)))).PairwiseDisjoint
          (fun I ↦ I.filter fun X ↦ X.card = ℓ + 1) :=
      fun I₁ hI₁ I₂ hI₂ hne ↦
        (hℱdisj hI₁ hI₂ hne).mono (Finset.filter_subset _ I₁) (Finset.filter_subset _ I₂)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj] at hle
    have hconst : ∑ I ∈ ℱ, (I.filter fun X ↦ X.card = ℓ + 1).card = ℱ.card * 2 := by
      calc ∑ I ∈ ℱ, (I.filter fun X ↦ X.card = ℓ + 1).card
        _ = ∑ _I ∈ ℱ, (ℓ + 2 - ℓ) := Finset.sum_congr rfl fun I hI ↦
            card_filter_card_succ_of_isMaximalInterval (hℱmax I hI)
        _ = ℱ.card * 2 := by simp
    rw [hconst] at hle
    have hScard : S.card = n.choose (ℓ + 1) := by
      simp [S, Finset.card_powersetCard]
    rw [hScard] at hle
    omega
  · rcases lt_or_ge n (ℓ + 2) with hlt | hge
    · rw [intervalPackingNum_eq_zero_of_lt (Or.inr (by simpa using hlt))]
      exact Nat.zero_le _
    · rw [intervalPackingNum_compl (Fin n) (by omega : ℓ ≤ ℓ + 2) (by simpa using hge)]
      have hle := intervalPackingNum_le_choose (Fin n) (n - (ℓ + 2)) (n - ℓ)
      simp only [Fintype.card_fin] at hle ⊢
      exact hle.trans_eq (Nat.choose_symm hge)

/-- Three-level upper regime: when $n \ge 3\ell + 2$,
$\nu_{n; \ell, \ell + 2} = \binom{n}{\ell}$. -/
theorem intervalPackingNum_add_two_of_ge {n ℓ : ℕ} (hn : 3 * ℓ + 2 ≤ n) :
    intervalPackingNum (Fin n) ℓ (ℓ + 2) = n.choose ℓ :=
  intervalPackingNum_eq_choose (r := 2) (by omega)

/-- Three-level complementary lower regime: when $2n \le 3\ell + 4$,
$\nu_{n; \ell, \ell + 2} = \binom{n}{\ell + 2}$. -/
theorem intervalPackingNum_add_two_of_two_mul_le {n ℓ : ℕ} (hn : 2 * n ≤ 3 * ℓ + 4) :
    intervalPackingNum (Fin n) ℓ (ℓ + 2) = n.choose (ℓ + 2) := by
  rcases lt_or_ge n (ℓ + 2) with hlt | hge
  · rw [intervalPackingNum_eq_zero_of_lt (Or.inr (by simpa using hlt)),
      Nat.choose_eq_zero_of_lt hlt]
  · rw [intervalPackingNum_compl (Fin n) (by omega : ℓ ≤ ℓ + 2) (by simpa using hge)]
    simp only [Fintype.card_fin]
    have heq_upper : n - ℓ = (n - (ℓ + 2)) + 2 := by omega
    rw [heq_upper, intervalPackingNum_eq_choose (r := 2) (by omega)]
    exact Nat.choose_symm hge

/-- Open three-level packing question asking whether
$\nu_{n; \ell, \ell + 2} = \min\{\binom{n}{\ell}, \lfloor \frac{1}{2}\binom{n}{\ell + 1}\rfloor,
\binom{n}{\ell + 2}\}$ holds for all $n, \ell \ge 0$. -/
def ThreeLevelCentralRangeProblem : Prop :=
  ∀ n ℓ : ℕ, intervalPackingNum (Fin n) ℓ (ℓ + 2) = threeLevelBound n ℓ

/-- Definitional characterization of `ThreeLevelCentralRangeProblem`. -/
theorem threeLevelCentralRangeProblem_def :
    ThreeLevelCentralRangeProblem ↔
      ∀ n ℓ : ℕ, intervalPackingNum (Fin n) ℓ (ℓ + 2) = threeLevelBound n ℓ :=
  Iff.rfl

/-- Outside the central range (whenever $n \ge 3\ell + 2$ or $2n \le 3\ell + 4$), the
three-level formula $\nu_{n; \ell, \ell + 2} = \mathrm{threeLevelBound}\,n\,\ell$ holds
unconditionally. -/
theorem intervalPackingNum_add_two_eq_threeLevelBound_outside_central {n ℓ : ℕ}
    (h : 3 * ℓ + 2 ≤ n ∨ 2 * n ≤ 3 * ℓ + 4) :
    intervalPackingNum (Fin n) ℓ (ℓ + 2) = threeLevelBound n ℓ := by
  refine le_antisymm (intervalPackingNum_add_two_le n ℓ) ?_
  rcases h with hge | hle
  · rw [intervalPackingNum_add_two_of_ge hge]
    exact min_le_left _ _
  · rw [intervalPackingNum_add_two_of_two_mul_le hle, threeLevelBound_def]
    exact (min_le_right _ _).trans (min_le_right _ _)

/-- `ThreeLevelCentralRangeProblem` is equivalent to its restriction to the open central range
$(3\ell + 4)/2 < n < 3\ell + 2$. -/
theorem threeLevelCentralRangeProblem_iff_central_range :
    ThreeLevelCentralRangeProblem ↔
      ∀ n ℓ : ℕ, 3 * ℓ + 4 < 2 * n → n < 3 * ℓ + 2 →
        intervalPackingNum (Fin n) ℓ (ℓ + 2) = threeLevelBound n ℓ := by
  refine ⟨fun h n ℓ _ _ ↦ h n ℓ, fun h n ℓ ↦ ?_⟩
  by_cases h1 : 3 * ℓ + 2 ≤ n
  · exact intervalPackingNum_add_two_eq_threeLevelBound_outside_central (Or.inl h1)
  · by_cases h2 : 2 * n ≤ 3 * ℓ + 4
    · exact intervalPackingNum_add_two_eq_threeLevelBound_outside_central (Or.inr h2)
    · exact h n ℓ (by omega) (by omega)

end ThreeLevelCase

end Papers.arxiv_2607_04794
