module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Yang, Jinxia Liang, Yaping Mao,
   Chenxu Yang, and Ayun Zhang, "On the minimum number of monochromatic solutions to the strict
   Schur inequality in 2-colored integer intervals with negative left endpoint",
   arXiv:2604.04553 (v1), https://arxiv.org/abs/2604.04553. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2604_04553.Defs

/-!
# Strict Schur Multiplicity on Purely Nonpositive Intervals

Exact solution counts and Ramsey multiplicity formulas for the strict Schur inequality system
$x_1 \le x_2 \le x_3$ and $x_1 + x_2 < x_3$ on $2$-colored purely nonpositive integer intervals
$[1 - t, n - t]$ with $t \ge 2$ and $1 \le n \le t$, together with reusable ordered-pair and
ordered-triple counting lemmas on finite sets of integers, following Gang Yang, Jinxia Liang,
Yaping Mao, Chenxu Yang, and Ayun Zhang (`arXiv:2604.04553v1`).

## Main declarations

- **Ordered pair and triple counts on finite integer sets**:
  `Int.card_filter_lt_pair_nat`, `Int.card_filter_lt_pair`,
  `Int.card_filter_le_pair_nat`, `Int.card_filter_le_pair`,
  `Int.card_filter_nondecreasing_triple_nat`, `Int.card_filter_nondecreasing_triple`.
- **Uncolored strict Schur counts on negative and nonpositive sets**:
  `Int.setStrictSchurCount_of_forall_nonpos`, `Int.setStrictSchurCount_of_forall_neg`.
- **Monochromatic count and convex midpoint minimization on `[1 - t, n - t]`**:
  `Int.monoStrictSchurCount_nonpositive_eq`, `Int.symmetric_choose_three_sub`,
  `Int.floor_half_add_ceil_half`, `Int.symmetric_choose_three_min`,
  `Int.card_colorClass_twoBlockColoring_midpoint`.
- **Exact multiplicity on nonpositive intervals**:
  `Int.strictSchurMultiplicity_nonpositive`, `Int.strictSchurMultiplicity_neg_of_lt`,
  `Int.strictSchurMultiplicity_neg_self`, `Int.strictSchurMultiplicity_neg_three_two`,
  `Int.strictSchurMultiplicity_neg_three_three`.

## Source correspondence

- Section 1 (`\label{thm:intro-exact}`, part (a)) and Section 3:
  `Int.monoStrictSchurCount_nonpositive_eq`,
  `Int.symmetric_choose_three_sub`, `Int.floor_half_add_ceil_half`,
  `Int.symmetric_choose_three_min`, `Int.card_colorClass_twoBlockColoring_midpoint`,
  `Int.strictSchurMultiplicity_nonpositive`, `Int.strictSchurMultiplicity_neg_of_lt`,
  `Int.strictSchurMultiplicity_neg_self`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2604_04553.Int

@[expose] public section

/-! ### 1. Ordered-pair and ordered-triple counting on `Finset ℤ` -/

/-- The number of strictly increasing pairs `(x, y)` in `X : Finset ℤ` equals `X.card.choose 2`. -/
theorem card_filter_lt_pair_nat (X : Finset ℤ) :
    ((X ×ˢ X).filter fun p ↦ p.1 < p.2).card = X.card.choose 2 := by
  induction X using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have ha_notMem : a ∉ s := fun h ↦ lt_irrefl a (ha a h)
    let f : ℤ ↪ ℤ × ℤ := ⟨fun x ↦ (x, a), fun x y h ↦ (Prod.mk.inj h).1⟩
    have hsplit :
        ((insert a s ×ˢ insert a s).filter fun p ↦ p.1 < p.2) =
          ((s ×ˢ s).filter fun p ↦ p.1 < p.2) ∪ s.map f := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_union,
        Finset.mem_map]
      constructor
      · rintro ⟨⟨hx | hx, hy | hy⟩, hxy⟩
        · subst hx hy
          exact absurd hxy (lt_irrefl _)
        · subst hx
          exact absurd (lt_trans hxy (ha y hy)) (lt_irrefl _)
        · subst hy
          exact Or.inr ⟨x, hx, rfl⟩
        · exact Or.inl ⟨⟨hx, hy⟩, hxy⟩
      · rintro (⟨⟨hx, hy⟩, hxy⟩ | ⟨z, hz, hza⟩)
        · exact ⟨⟨Or.inr hx, Or.inr hy⟩, hxy⟩
        · rcases Prod.mk.inj hza with ⟨rfl, rfl⟩
          exact ⟨⟨Or.inr hz, Or.inl rfl⟩, ha z hz⟩
    have hdisj : Disjoint ((s ×ˢ s).filter fun p ↦ p.1 < p.2) (s.map f) := by
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_map.mp hp₂ with ⟨z, _, rfl⟩
      have ha_in : a ∈ s := (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).2
      exact ha_notMem ha_in
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih, Finset.card_map,
      Finset.card_insert_of_notMem ha_notMem, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- Integer binomial form of the number of strictly increasing pairs in `X : Finset ℤ`. -/
theorem card_filter_lt_pair (X : Finset ℤ) :
    (((X ×ˢ X).filter fun p ↦ p.1 < p.2).card : ℤ) = Ring.choose (X.card : ℤ) 2 := by
  rw [card_filter_lt_pair_nat, ← Ring.choose_natCast]

/-- The number of nondecreasing pairs `(x, y)` in `X : Finset ℤ` equals
`(X.card + 1).choose 2`. -/
theorem card_filter_le_pair_nat (X : Finset ℤ) :
    ((X ×ˢ X).filter fun p ↦ p.1 ≤ p.2).card = (X.card + 1).choose 2 := by
  let diagEmb : ℤ ↪ ℤ × ℤ := ⟨fun x ↦ (x, x), fun x y h ↦ (Prod.mk.inj h).1⟩
  have hsplit :
      ((X ×ˢ X).filter fun p ↦ p.1 ≤ p.2) =
        ((X ×ˢ X).filter fun p ↦ p.1 < p.2) ∪ X.map diagEmb := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_map]
    constructor
    · rintro ⟨⟨hx, hy⟩, hxy⟩
      rcases lt_or_eq_of_le hxy with hlt | rfl
      · exact Or.inl ⟨⟨hx, hy⟩, hlt⟩
      · exact Or.inr ⟨x, hx, rfl⟩
    · rintro (⟨⟨hx, hy⟩, hlt⟩ | ⟨z, hz, hzz⟩)
      · exact ⟨⟨hx, hy⟩, hlt.le⟩
      · rcases Prod.mk.inj hzz with ⟨rfl, rfl⟩
        exact ⟨⟨hz, hz⟩, le_rfl⟩
  have hdisj : Disjoint ((X ×ˢ X).filter fun p ↦ p.1 < p.2) (X.map diagEmb) := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_map.mp hp₂ with ⟨z, _, rfl⟩
    exact lt_irrefl z (Finset.mem_filter.mp hp₁).2
  rw [hsplit, Finset.card_union_of_disjoint hdisj, card_filter_lt_pair_nat, Finset.card_map,
    Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- Integer binomial form of the number of nondecreasing pairs in `X : Finset ℤ`. -/
theorem card_filter_le_pair (X : Finset ℤ) :
    (((X ×ˢ X).filter fun p ↦ p.1 ≤ p.2).card : ℤ) = Ring.choose ((X.card : ℤ) + 1) 2 := by
  rw [card_filter_le_pair_nat, ← Ring.choose_natCast]
  push_cast
  rfl

/-- The number of nondecreasing triples `(x₁, x₂, x₃)` in `X : Finset ℤ` equals
`(X.card + 2).choose 3`. -/
theorem card_filter_nondecreasing_triple_nat (X : Finset ℤ) :
    ((X ×ˢ (X ×ˢ X)).filter fun t ↦ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2).card =
      (X.card + 2).choose 3 := by
  induction X using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have ha_notMem : a ∉ s := fun h ↦ lt_irrefl a (ha a h)
    let topEmb : ℤ × ℤ ↪ ℤ × ℤ × ℤ :=
      ⟨fun p ↦ (p.1, p.2, a), fun p q h ↦ by
        rcases p with ⟨p₁, p₂⟩
        rcases q with ⟨q₁, q₂⟩
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 h.2.1⟩
    have hle_a : ∀ x ∈ insert a s, x ≤ a := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact le_rfl
      · exact (ha x hxs).le
    have hsplit :
        ((insert a s ×ˢ (insert a s ×ˢ insert a s)).filter
            fun t ↦ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2) =
          ((s ×ˢ (s ×ˢ s)).filter fun t ↦ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2) ∪
            ((insert a s ×ˢ insert a s).filter fun p ↦ p.1 ≤ p.2).map topEmb := by
      ext ⟨x, y, z⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_map]
      constructor
      · rintro ⟨⟨hx, hy, hz⟩, hxy, hyz⟩
        rcases Finset.mem_insert.mp hz with rfl | hzs
        · exact Or.inr ⟨(x, y), ⟨⟨hx, hy⟩, hxy⟩, rfl⟩
        · have hza : z < a := ha z hzs
          have hys : y ∈ s := by
            rcases Finset.mem_insert.mp hy with rfl | hys
            · exact absurd (lt_of_le_of_lt hyz hza) (lt_irrefl _)
            · exact hys
          have hxs : x ∈ s := by
            rcases Finset.mem_insert.mp hx with rfl | hxs
            · exact absurd (lt_of_le_of_lt (hxy.trans hyz) hza) (lt_irrefl _)
            · exact hxs
          exact Or.inl ⟨⟨hxs, hys, hzs⟩, hxy, hyz⟩
      · rintro (⟨⟨hx, hy, hz⟩, hxy, hyz⟩ | ⟨⟨u, v⟩, ⟨⟨hu, hv⟩, huv⟩, htop⟩)
        · exact ⟨⟨Finset.mem_insert_of_mem hx, Finset.mem_insert_of_mem hy,
            Finset.mem_insert_of_mem hz⟩, hxy, hyz⟩
        · rcases Prod.mk.inj htop with ⟨rfl, htop'⟩
          rcases Prod.mk.inj htop' with ⟨rfl, rfl⟩
          exact ⟨⟨hu, hv, Finset.mem_insert_self a s⟩, huv, hle_a v hv⟩
    have hdisj :
        Disjoint ((s ×ˢ (s ×ˢ s)).filter fun t ↦ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2)
          (((insert a s ×ˢ insert a s).filter fun p ↦ p.1 ≤ p.2).map topEmb) := by
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      rcases Finset.mem_map.mp ht₂ with ⟨p, _, rfl⟩
      have ha_in : a ∈ s :=
        (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht₁).1).2).2
      exact ha_notMem ha_in
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih, Finset.card_map,
      card_filter_le_pair_nat, Finset.card_insert_of_notMem ha_notMem,
      show s.card + 1 + 1 = s.card + 2 by omega,
      show s.card + 1 + 2 = (s.card + 2) + 1 by omega,
      add_comm, ← Nat.choose_succ_succ (s.card + 2) 2]

/-- Integer binomial form of the number of nondecreasing triples in `X : Finset ℤ`. -/
theorem card_filter_nondecreasing_triple (X : Finset ℤ) :
    (((X ×ˢ (X ×ˢ X)).filter fun t ↦ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2).card : ℤ) =
      Ring.choose ((X.card : ℤ) + 2) 3 := by
  rw [card_filter_nondecreasing_triple_nat, ← Ring.choose_natCast]
  push_cast
  rfl

/-! ### 2. Uncolored strict Schur counts on nonpositive and negative sets -/

/-- On a finite set `X` of nonpositive integers, every nondecreasing triple is a strict Schur
triple except `(0, 0, 0)` when `0 ∈ X`. -/
theorem setStrictSchurCount_of_forall_nonpos {X : Finset ℤ} (hX : ∀ x ∈ X, x ≤ 0) :
    (setStrictSchurCount X : ℤ) =
      Ring.choose ((X.card : ℤ) + 2) 3 - if (0 : ℤ) ∈ X then 1 else 0 := by
  let T : Finset (ℤ × ℤ × ℤ) :=
    (X ×ˢ (X ×ˢ X)).filter fun t ↦ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2
  have hT_eq : setStrictSchurTriples X = T.erase (0, 0, 0) := by
    ext ⟨x₁, x₂, x₃⟩
    simp only [mem_setStrictSchurTriples, Finset.mem_erase, T, Finset.mem_filter,
      Finset.mem_product]
    constructor
    · rintro ⟨hx₁, hx₂, hx₃, h₁₂, h₂₃, hsum⟩
      refine ⟨?_, ⟨hx₁, hx₂, hx₃⟩, h₁₂, h₂₃⟩
      rintro hzero
      rcases Prod.mk.inj hzero with ⟨rfl, hzero'⟩
      rcases Prod.mk.inj hzero' with ⟨rfl, rfl⟩
      omega
    · rintro ⟨hne, ⟨hx₁, hx₂, hx₃⟩, h₁₂, h₂₃⟩
      have hx₃_le : x₃ ≤ 0 := hX x₃ hx₃
      have hsum : x₁ + x₂ < x₃ := by
        by_cases hx₁_neg : x₁ < 0
        · omega
        · exfalso
          have hx₁_zero : x₁ = 0 := by omega
          have hx₂_zero : x₂ = 0 := by omega
          have hx₃_zero : x₃ = 0 := by omega
          apply hne
          rw [hx₁_zero, hx₂_zero, hx₃_zero]
      exact ⟨hx₁, hx₂, hx₃, h₁₂, h₂₃, hsum⟩
  rw [setStrictSchurCount_def, hT_eq]
  by_cases h0 : (0 : ℤ) ∈ X
  · have h0T : ((0 : ℤ), (0 : ℤ), (0 : ℤ)) ∈ T := by
      simp only [T, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨h0, h0, h0⟩, le_rfl, le_rfl⟩
    have hcard : (T.erase (0, 0, 0)).card + 1 = T.card := Finset.card_erase_add_one h0T
    have hTcard : (T.card : ℤ) = Ring.choose ((X.card : ℤ) + 2) 3 :=
      card_filter_nondecreasing_triple X
    simp only [h0, ↓reduceIte]
    omega
  · have h0T : ((0 : ℤ), (0 : ℤ), (0 : ℤ)) ∉ T := by
      simp only [T, Finset.mem_filter, Finset.mem_product]
      rintro ⟨⟨h0', _⟩, _⟩
      exact h0 h0'
    rw [Finset.erase_eq_of_notMem h0T]
    simp only [h0, ↓reduceIte, sub_zero]
    exact card_filter_nondecreasing_triple X

/-- On a finite set `X` of strictly negative integers, every nondecreasing triple is a strict
Schur triple, giving `Ring.choose (X.card + 2) 3` solutions. -/
theorem setStrictSchurCount_of_forall_neg {X : Finset ℤ} (hX : ∀ x ∈ X, x < 0) :
    (setStrictSchurCount X : ℤ) = Ring.choose ((X.card : ℤ) + 2) 3 := by
  have hnonpos : ∀ x ∈ X, x ≤ 0 := fun x hx ↦ (hX x hx).le
  have h0 : (0 : ℤ) ∉ X := fun h0 ↦ lt_irrefl 0 (hX 0 h0)
  simp [setStrictSchurCount_of_forall_nonpos hnonpos, h0]

/-! ### 3. Monochromatic count and convex midpoint minimization on `[1 - t, n - t]` -/

/-- Exact monochromatic strict Schur count on the nonpositive interval `[1 - t, n - t]` for
`2 ≤ t` and `1 ≤ n ≤ t` in terms of the color-`0` class size. -/
theorem monoStrictSchurCount_nonpositive_eq {t n : ℤ} (ht : 2 ≤ t) (hn₁ : 1 ≤ n) (hn₂ : n ≤ t)
    (Δ : ↥(Finset.Icc (1 - t) (n - t)) → Fin 2) :
    (monoStrictSchurCount (1 - t) (n - t) Δ : ℤ) =
      Ring.choose (((colorClass (1 - t) (n - t) Δ 0).card : ℤ) + 2) 3 +
        Ring.choose (n - ((colorClass (1 - t) (n - t) Δ 0).card : ℤ) + 2) 3 -
        if n = t then 1 else 0 := by
  set C₀ := colorClass (1 - t) (n - t) Δ 0
  set C₁ := colorClass (1 - t) (n - t) Δ 1
  have hC₀_nonpos : ∀ x ∈ C₀, x ≤ 0 := by
    intro x hx
    have hxIcc := Finset.mem_Icc.mp (colorClass_subset_Icc hx)
    omega
  have hC₁_nonpos : ∀ x ∈ C₁, x ≤ 0 := by
    intro x hx
    have hxIcc := Finset.mem_Icc.mp (colorClass_subset_Icc hx)
    omega
  have hsum_card : (C₀.card : ℤ) + (C₁.card : ℤ) = (n - t) - (1 - t) + 1 :=
    card_colorClass_zero_add_one (by omega)
  have hC₁_card : (C₁.card : ℤ) = n - (C₀.card : ℤ) := by omega
  have hzero_ind :
      (if (0 : ℤ) ∈ C₀ then (1 : ℤ) else 0) + (if (0 : ℤ) ∈ C₁ then 1 else 0) =
        if n = t then 1 else 0 := by
    by_cases hnt : n = t
    · have h0Icc : (0 : ℤ) ∈ Finset.Icc (1 - t) (n - t) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hunion : C₀ ∪ C₁ = Finset.Icc (1 - t) (n - t) := colorClass_zero_union_one
      rw [← hunion] at h0Icc
      have hnotboth : ¬ ((0 : ℤ) ∈ C₀ ∧ (0 : ℤ) ∈ C₁) :=
        fun ⟨h₀, h₁⟩ ↦ Finset.disjoint_left.mp disjoint_colorClass_zero_one h₀ h₁
      rcases Finset.mem_union.mp h0Icc with h₀ | h₁
      · have h₁' : (0 : ℤ) ∉ C₁ := fun h₁ ↦ hnotboth ⟨h₀, h₁⟩
        simp [hnt, h₀, h₁']
      · have h₀' : (0 : ℤ) ∉ C₀ := fun h₀ ↦ hnotboth ⟨h₀, h₁⟩
        simp [hnt, h₀', h₁]
    · have h0notIcc : (0 : ℤ) ∉ Finset.Icc (1 - t) (n - t) := by
        rw [Finset.mem_Icc]
        omega
      have h₀ : (0 : ℤ) ∉ C₀ := fun h ↦ h0notIcc (colorClass_subset_Icc h)
      have h₁ : (0 : ℤ) ∉ C₁ := fun h ↦ h0notIcc (colorClass_subset_Icc h)
      simp [hnt, h₀, h₁]
  rw [monoStrictSchurCount_eq_add_setStrictSchurCount, Nat.cast_add,
    setStrictSchurCount_of_forall_nonpos hC₀_nonpos,
    setStrictSchurCount_of_forall_nonpos hC₁_nonpos, hC₁_card]
  linarith

/-- Forward-difference identity for the symmetric cubic binomial sum
`m ↦ Ring.choose (m + 2) 3 + Ring.choose (n - m + 2) 3`. -/
theorem symmetric_choose_three_sub (n m : ℤ) :
    (Ring.choose (m + 1 + 2) 3 + Ring.choose (n - (m + 1) + 2) 3) -
        (Ring.choose (m + 2) 3 + Ring.choose (n - m + 2) 3) =
      Ring.choose (m + 2) 2 - Ring.choose (n - m + 1) 2 := by
  have h₁ : Ring.choose (m + 1 + 2) 3 = Ring.choose (m + 2) 2 + Ring.choose (m + 2) 3 := by
    rw [show m + 1 + 2 = (m + 2) + 1 by ring]
    exact Ring.choose_succ_succ (m + 2) 2
  have h₂ :
      Ring.choose (n - m + 2) 3 =
        Ring.choose (n - m + 1) 2 + Ring.choose (n - (m + 1) + 2) 3 := by
    rw [show n - m + 2 = (n - m + 1) + 1 by ring,
      show n - (m + 1) + 2 = n - m + 1 by ring]
    exact Ring.choose_succ_succ (n - m + 1) 2
  linarith

private lemma two_mul_choose_two (r : ℤ) : 2 * Ring.choose r 2 = r * (r - 1) := by
  have h := Ring.choose_add_smul_choose (r - 1) 1 1
  have hc : Nat.choose (1 + 1) 1 = 2 := rfl
  rw [hc, nsmul_eq_mul] at h
  push_cast at h
  simpa [Ring.choose_one_right] using h

private lemma floor_half_bounds (n : ℤ) :
    2 * ⌊(n : ℚ) / 2⌋ ≤ n ∧ n ≤ 2 * ⌊(n : ℚ) / 2⌋ + 1 := by
  have hle : ((⌊(n : ℚ) / 2⌋ : ℤ) : ℚ) ≤ (n : ℚ) / 2 := Int.floor_le ((n : ℚ) / 2)
  have hlt : (n : ℚ) / 2 < ((⌊(n : ℚ) / 2⌋ : ℤ) : ℚ) + 1 := Int.lt_floor_add_one ((n : ℚ) / 2)
  have h₁ : ((2 * ⌊(n : ℚ) / 2⌋ : ℤ) : ℚ) ≤ (n : ℚ) := by
    push_cast
    linarith
  have h₂ : (n : ℚ) < ((2 * ⌊(n : ℚ) / 2⌋ + 2 : ℤ) : ℚ) := by
    push_cast
    linarith
  exact ⟨Int.cast_le.mp h₁, by have := Int.cast_lt.mp h₂; omega⟩

/-- For every integer `n`, the floor and ceiling of `n / 2` sum to `n`. -/
theorem floor_half_add_ceil_half (n : ℤ) :
    ⌊(n : ℚ) / 2⌋ + ⌈(n : ℚ) / 2⌉ = n := by
  obtain ⟨hlo, hhi⟩ := floor_half_bounds n
  have hceil : ⌈(n : ℚ) / 2⌉ = n - ⌊(n : ℚ) / 2⌋ := by
    rw [Int.ceil_eq_iff]
    constructor
    · have hlt : ((n - ⌊(n : ℚ) / 2⌋ - 1 : ℤ) : ℚ) < (n : ℚ) / 2 := by
        have hlt_int : 2 * (n - ⌊(n : ℚ) / 2⌋ - 1) < n := by omega
        have hlt_rat : ((2 * (n - ⌊(n : ℚ) / 2⌋ - 1) : ℤ) : ℚ) < (n : ℚ) :=
          Int.cast_lt.mpr hlt_int
        push_cast at hlt_rat ⊢
        linarith
      simpa using hlt
    · have hle : (n : ℚ) / 2 ≤ ((n - ⌊(n : ℚ) / 2⌋ : ℤ) : ℚ) := by
        have hle_int : n ≤ 2 * (n - ⌊(n : ℚ) / 2⌋) := by omega
        have hle_rat : (n : ℚ) ≤ ((2 * (n - ⌊(n : ℚ) / 2⌋) : ℤ) : ℚ) :=
          Int.cast_le.mpr hle_int
        push_cast at hle_rat ⊢
        linarith
      exact hle
  omega

/-- Midpoint minimization of the symmetric cubic sum `Ring.choose (m + 2) 3 +
Ring.choose (n - m + 2) 3` over `m ∈ Finset.Icc 0 n`. -/
theorem symmetric_choose_three_min {n m : ℤ} (hm : m ∈ Finset.Icc 0 n) :
    Ring.choose (⌊(n : ℚ) / 2⌋ + 2) 3 + Ring.choose (⌈(n : ℚ) / 2⌉ + 2) 3 ≤
      Ring.choose (m + 2) 3 + Ring.choose (n - m + 2) 3 := by
  obtain ⟨hm₀, hmn⟩ := Finset.mem_Icc.mp hm
  have hn₀ : 0 ≤ n := hm₀.trans hmn
  let g : ℤ → ℤ := fun x ↦ Ring.choose (x + 2) 3 + Ring.choose (n - x + 2) 3
  have hstep : ∀ x : ℤ, 2 * x + 1 ≤ n → g (x + 1) ≤ g x := by
    intro x hx
    have hdiff : g (x + 1) - g x = Ring.choose (x + 2) 2 - Ring.choose (n - x + 1) 2 :=
      symmetric_choose_three_sub n x
    have hmul : 2 * (g (x + 1) - g x) = (2 * x + 1 - n) * (n + 2) := by
      rw [hdiff, mul_sub, two_mul_choose_two, two_mul_choose_two]
      ring
    have hnonpos : (2 * x + 1 - n) * (n + 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    linarith
  obtain ⟨hfloor_lo, hfloor_hi⟩ := floor_half_bounds n
  have hind : ∀ d : ℕ, g ⌊(n : ℚ) / 2⌋ ≤ g (⌊(n : ℚ) / 2⌋ - d) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have harg :
          ⌊(n : ℚ) / 2⌋ - ((d : ℕ) + 1 : ℤ) + 1 = ⌊(n : ℚ) / 2⌋ - (d : ℤ) := by ring
      have hstep_d :
          g (⌊(n : ℚ) / 2⌋ - (d : ℤ)) ≤ g (⌊(n : ℚ) / 2⌋ - ((d : ℕ) + 1 : ℤ)) := by
        rw [← harg]
        exact hstep _ (by omega)
      push_cast
      exact ih.trans hstep_d
  have hle_of_le_floor : ∀ x : ℤ, x ≤ ⌊(n : ℚ) / 2⌋ → g ⌊(n : ℚ) / 2⌋ ≤ g x := by
    intro x hx
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hx)
    rw [show x = ⌊(n : ℚ) / 2⌋ - d by omega]
    exact hind d
  have hceil_eq : ⌈(n : ℚ) / 2⌉ = n - ⌊(n : ℚ) / 2⌋ := by
    have hsum := floor_half_add_ceil_half n
    omega
  change Ring.choose (⌊(n : ℚ) / 2⌋ + 2) 3 + Ring.choose (⌈(n : ℚ) / 2⌉ + 2) 3 ≤ g m
  rw [hceil_eq]
  change g ⌊(n : ℚ) / 2⌋ ≤ g m
  by_cases hmk : m ≤ ⌊(n : ℚ) / 2⌋
  · exact hle_of_le_floor m hmk
  · have hsymm : g m = g (n - m) := by
      dsimp [g]
      rw [show n - (n - m) + 2 = m + 2 by ring, add_comm]
    rw [hsymm]
    exact hle_of_le_floor (n - m) (by omega)

/-- The two-block coloring on `[1 - t, n - t]` with cut `1 - t + ⌊(n : ℚ) / 2⌋ - 1` has
color-`0` class of cardinality `⌊(n : ℚ) / 2⌋`. -/
theorem card_colorClass_twoBlockColoring_midpoint (t : ℤ) {n : ℤ} (hn : 0 ≤ n) :
    ((colorClass (1 - t) (n - t)
        (twoBlockColoring (1 - t) (n - t) (1 - t + ⌊(n : ℚ) / 2⌋ - 1)) 0).card : ℤ) =
      ⌊(n : ℚ) / 2⌋ := by
  obtain ⟨hlo, hhi⟩ := floor_half_bounds n
  have hfloor_nonneg : 0 ≤ ⌊(n : ℚ) / 2⌋ := by omega
  have hfloor_le : ⌊(n : ℚ) / 2⌋ ≤ n := by omega
  rw [colorClass_twoBlockColoring_zero]
  have hmin : min (n - t) (1 - t + ⌊(n : ℚ) / 2⌋ - 1) = ⌊(n : ℚ) / 2⌋ - t := by omega
  rw [hmin]
  rcases eq_or_lt_of_le hfloor_nonneg with hzero | hpos
  · rw [← hzero, Finset.Icc_eq_empty_of_lt (by omega), Finset.card_empty, Int.ofNat_zero]
  · rw [Int.card_Icc_of_le (1 - t) (⌊(n : ℚ) / 2⌋ - t) (by omega)]
    omega

/-! ### 4. Exact multiplicity on purely nonpositive intervals -/

/-- Exact Ramsey multiplicity `M_{-t}(n)` of the strict Schur inequality system on the purely
nonpositive interval `[1 - t, n - t]` for `2 ≤ t` and `1 ≤ n ≤ t`. -/
theorem strictSchurMultiplicity_nonpositive {t n : ℤ}
    (ht : 2 ≤ t) (hn : 1 ≤ n) (hnt : n ≤ t) :
    (strictSchurMultiplicity (-t) n : ℤ) =
      if n < t then
        Ring.choose (⌊(n : ℚ) / 2⌋ + 2) 3 + Ring.choose (⌈(n : ℚ) / 2⌉ + 2) 3
      else
        Ring.choose (⌊(t : ℚ) / 2⌋ + 2) 3 + Ring.choose (⌈(t : ℚ) / 2⌉ + 2) 3 - 1 := by
  let Δ₀ : ↥(Finset.Icc (1 - t) (n - t)) → Fin 2 :=
    twoBlockColoring (1 - t) (n - t) (1 - t + ⌊(n : ℚ) / 2⌋ - 1)
  let M : ℕ := monoStrictSchurCount (1 - t) (n - t) Δ₀
  have hM_val :
      (M : ℤ) =
        Ring.choose (⌊(n : ℚ) / 2⌋ + 2) 3 + Ring.choose (⌈(n : ℚ) / 2⌉ + 2) 3 -
          if n = t then 1 else 0 := by
    have hm₀ : ((colorClass (1 - t) (n - t) Δ₀ 0).card : ℤ) = ⌊(n : ℚ) / 2⌋ :=
      card_colorClass_twoBlockColoring_midpoint t (by omega)
    have hceil : n - ⌊(n : ℚ) / 2⌋ = ⌈(n : ℚ) / 2⌉ := by
      have hsum := floor_half_add_ceil_half n
      omega
    rw [monoStrictSchurCount_nonpositive_eq ht hn hnt Δ₀, hm₀, hceil]
  have hM_le : ∀ Δ : ↥(Finset.Icc (1 - t) (n - t)) → Fin 2,
      M ≤ monoStrictSchurCount (1 - t) (n - t) Δ := by
    intro Δ
    rw [← Int.ofNat_le, hM_val, monoStrictSchurCount_nonpositive_eq ht hn hnt Δ]
    have hsum_card :
        ((colorClass (1 - t) (n - t) Δ 0).card : ℤ) +
          ((colorClass (1 - t) (n - t) Δ 1).card : ℤ) =
          (n - t) - (1 - t) + 1 :=
      card_colorClass_zero_add_one (by omega)
    have hC₀_nonneg : 0 ≤ ((colorClass (1 - t) (n - t) Δ 0).card : ℤ) := Int.natCast_nonneg _
    have hC₁_nonneg : 0 ≤ ((colorClass (1 - t) (n - t) Δ 1).card : ℤ) := Int.natCast_nonneg _
    have hm_mem : ((colorClass (1 - t) (n - t) Δ 0).card : ℤ) ∈ Finset.Icc 0 n :=
      Finset.mem_Icc.mpr ⟨hC₀_nonneg, by omega⟩
    have hmin := symmetric_choose_three_min hm_mem
    linarith
  have hmult_eq : strictSchurMultiplicity (-t) n = M := by
    have ha : -t + 1 = 1 - t := by omega
    have hb : -t + n = n - t := by omega
    rw [strictSchurMultiplicity_eq_iff, ha, hb]
    exact ⟨⟨Δ₀, rfl⟩, hM_le⟩
  rw [hmult_eq, hM_val]
  by_cases hlt : n < t
  · have hne : n ≠ t := ne_of_lt hlt
    simp [hlt, hne]
  · have heq : n = t := le_antisymm hnt (not_lt.mp hlt)
    simp [heq]

/-- Exact Ramsey multiplicity `M_{-t}(n)` on the strictly negative interval `[1 - t, n - t]`
when `2 ≤ t` and `1 ≤ n < t`. -/
theorem strictSchurMultiplicity_neg_of_lt {t n : ℤ} (ht : 2 ≤ t) (hn : 1 ≤ n) (hnt : n < t) :
    (strictSchurMultiplicity (-t) n : ℤ) =
      Ring.choose (⌊(n : ℚ) / 2⌋ + 2) 3 + Ring.choose (⌈(n : ℚ) / 2⌉ + 2) 3 := by
  simp [strictSchurMultiplicity_nonpositive ht hn hnt.le, hnt]

/-- Exact Ramsey multiplicity `M_{-t}(t)` on the `0`-inclusive nonpositive interval `[1 - t, 0]`
for `2 ≤ t`. -/
theorem strictSchurMultiplicity_neg_self {t : ℤ} (ht : 2 ≤ t) :
    (strictSchurMultiplicity (-t) t : ℤ) =
      Ring.choose (⌊(t : ℚ) / 2⌋ + 2) 3 + Ring.choose (⌈(t : ℚ) / 2⌉ + 2) 3 - 1 := by
  simp [strictSchurMultiplicity_nonpositive ht (by omega) le_rfl]

/-! ### 5. Small-value sanity checks -/

/-- Benchmark check in the strictly negative regime (`t = 3`, `n = 2`, interval `[-2, -1]`):
`M_{-3}(2) = 2`. -/
theorem strictSchurMultiplicity_neg_three_two : strictSchurMultiplicity (-3) 2 = 2 := by
  have h :=
    strictSchurMultiplicity_neg_of_lt (t := 3) (n := 2) (by decide) (by decide) (by decide)
  push_cast at h
  have hfloor : ⌊(2 : ℚ) / 2⌋ = 1 := by norm_num
  have hceil : ⌈(2 : ℚ) / 2⌉ = 1 := by norm_num
  rw [hfloor, hceil] at h
  have hc : Ring.choose (1 + 2 : ℤ) 3 = 1 := by
    simpa using (Ring.choose_natCast (R := ℤ) 3 3)
  rw [hc] at h
  omega

/-- Benchmark check in the `0`-inclusive endpoint regime (`t = 3`, `n = 3`, interval `[-2, 0]`):
`M_{-3}(3) = 4`. -/
theorem strictSchurMultiplicity_neg_three_three : strictSchurMultiplicity (-3) 3 = 4 := by
  have h := strictSchurMultiplicity_neg_self (t := 3) (by decide)
  push_cast at h
  have hfloor : ⌊(3 : ℚ) / 2⌋ = 1 := by
    rw [Int.floor_eq_iff]
    norm_num
  have hceil : ⌈(3 : ℚ) / 2⌉ = 2 := by
    rw [Int.ceil_eq_iff]
    norm_num
  rw [hfloor, hceil] at h
  have hc₃ : Ring.choose (1 + 2 : ℤ) 3 = 1 := by
    simpa using (Ring.choose_natCast (R := ℤ) 3 3)
  have hc₄ : Ring.choose (2 + 2 : ℤ) 3 = 4 := by
    simpa using (Ring.choose_natCast (R := ℤ) 4 3)
  rw [hc₃, hc₄] at h
  omega

end

end Papers.arxiv_2604_04553.Int
