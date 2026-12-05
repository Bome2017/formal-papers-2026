module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild, "New upper
   bounds for the period of a negative orientable sequence", arXiv:2602.04433 (v3),
   https://arxiv.org/abs/2602.04433. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04433.ConstraintInteractions

import Mathlib.Tactic

/-!
# Negative Orientable Sequences: Periodic-4 Constraint Interactions (Lemma 3.9(iv))

Characterization and exact enumeration of $n$-tuples whose prefix is left-semi-negasymmetric and
whose suffix is right-semi-negasymmetric (`U_out ∩ U_in`), corresponding to Lemma 3.9(iv) of
Mitchell and Wild (*New upper bounds for the period of a negative orientable sequence*,
`arXiv:2602.04433v3`).

## Source correspondence

* `Better_new_NOS_bounds_final_corrected_arXiv_w_bbl.tex`:
  `\label{lemma:NOS-constraint-interactions}` part (iv).

## Formalization notes

None for Lemma 3.9(iv) in this module.
-/

public section

namespace Papers.arxiv_2602_04433

section Periodic4Interactions

private abbrev per4 {k : ℕ} (c₀ c₁ c₂ c₃ : ZMod k) (i : ℕ) : ZMod k :=
  if i % 4 = 0 then c₀ else if i % 4 = 1 then c₁ else if i % 4 = 2 then c₂ else c₃

private abbrev cond4 {k : ℕ} (n : ℕ) (c₀ c₁ c₂ c₃ : ZMod k) : Prop :=
  if n % 4 = 0 then c₀ = -c₁ ∧ c₂ = -c₃
  else if n % 4 = 1 then c₀ = -c₂ ∧ (2 : ZMod k) * c₁ = 0 ∧ (2 : ZMod k) * c₃ = 0
  else if n % 4 = 2 then c₀ = -c₃ ∧ c₁ = -c₂
  else c₁ = -c₃ ∧ (2 : ZMod k) * c₀ = 0 ∧ (2 : ZMod k) * c₂ = 0

private theorem two_mul_eq_zero_iff_neg_eq {k : ℕ} (x : ZMod k) :
    (2 : ZMod k) * x = 0 ↔ -x = x := by rw [two_mul, add_eq_zero_iff_neg_eq]

private theorem per4_succ {k : ℕ} (c₀ c₁ c₂ c₃ : ZMod k) (i : ℕ) :
    per4 c₀ c₁ c₂ c₃ (i + 1) = per4 c₁ c₂ c₃ c₀ i := by
  dsimp only [per4]; split_ifs <;> first | rfl | exfalso; omega

private theorem mod4_pair_neg {k n : ℕ} {u : DeBruijnVertex (ZMod k) n} {c₀ c₁ c₂ c₃ : ZMod k}
    (hper : ∀ (i : ℕ) (hi : i < n),
      u.val[i]'(by rw [u.length_val]; exact hi) = per4 c₀ c₁ c₂ c₃ i)
    (hcond : cond4 n c₀ c₁ c₂ c₃) {a b : ℕ} (ha : a < n) (hb : b < n)
    (hsum : (a + b) % 4 = (n + 1) % 4) :
    u.val[a]'(by rw [u.length_val]; exact ha) = -(u.val[b]'(by rw [u.length_val]; exact hb)) := by
  rw [hper a ha, hper b hb]; dsimp only [per4]
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with hn' | hn' | hn' | hn' <;>
    simp only [cond4, hn', Nat.reduceEqDiff, ↓reduceIte] at hcond
  · rcases hcond with ⟨h1, h2⟩
    split_ifs <;> first | (exfalso; omega) | exact h1 | exact h2 |
      (rw [h1, neg_neg]) | (rw [h2, neg_neg])
  · obtain ⟨h1, h2, h3⟩ := hcond
    replace h2 := ((two_mul_eq_zero_iff_neg_eq _).mp h2).symm
    replace h3 := ((two_mul_eq_zero_iff_neg_eq _).mp h3).symm
    split_ifs <;> first | (exfalso; omega) | exact h1 | exact h2 | exact h3 | (rw [h1, neg_neg])
  · rcases hcond with ⟨h1, h2⟩
    split_ifs <;> first | (exfalso; omega) | exact h1 | exact h2 |
      (rw [h1, neg_neg]) | (rw [h2, neg_neg])
  · obtain ⟨h1, h2, h3⟩ := hcond
    replace h2 := ((two_mul_eq_zero_iff_neg_eq _).mp h2).symm
    replace h3 := ((two_mul_eq_zero_iff_neg_eq _).mp h3).symm
    split_ifs <;> first | (exfalso; omega) | exact h1 | exact h2 | exact h3 | (rw [h1, neg_neg])

private theorem isLeftSns_rightSns_per4_iff {k n : ℕ} (hn : 5 ≤ n)
    {u : DeBruijnVertex (ZMod k) n} :
    IsLeftSns (prefixVertex u) ∧ IsRightSns (suffixVertex u) ↔
      ∃ c₀ c₁ c₂ c₃ : ZMod k, (∀ (i : ℕ) (hi : i < n),
        u.val[i]'(by rw [u.length_val]; exact hi) = per4 c₀ c₁ c₂ c₃ i) ∧
        cond4 n c₀ c₁ c₂ c₃ := by
  constructor
  · rintro ⟨hp, hs⟩; have hp' := (isLeftSns_prefixVertex_iff_forall.mp hp).2
    have hs' := (isRightSns_suffixVertex_iff_forall.mp hs).2
    have hstep : ∀ (i : ℕ) (hi : i + 4 < n), u.val[i]'(by rw [u.length_val]; omega) =
        u.val[i + 4]'(by rw [u.length_val]; exact hi) := fun i hi ↦ by
      have h1 := hp' i (by omega); have h2 := hs' (n - 3 - i) (by omega) (by omega)
      have heq : -(u.val[n + 1 - (n - 3 - i)]'(by rw [u.length_val]; omega)) =
          -(u.val[i + 4]'(by rw [u.length_val]; exact hi)) := by congr 2; omega
      rw [h1, h2, heq, neg_neg]
    have hper : ∀ (i : ℕ) (hi : i < n), u.val[i]'(by rw [u.length_val]; exact hi) =
        per4 (u.val[0]'(by rw [u.length_val]; omega)) (u.val[1]'(by rw [u.length_val]; omega))
          (u.val[2]'(by rw [u.length_val]; omega))
          (u.val[3]'(by rw [u.length_val]; omega)) i := fun i hi ↦ by
      rw [getElem_eq_mod_of_step (by omega : 0 < 4) (by omega : 4 ≤ n) hstep i hi]
      rcases (by omega : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3) with hm | hm | hm | hm <;>
        simp [per4, hm]
    refine ⟨u.val[0]'(by rw [u.length_val]; omega), u.val[1]'(by rw [u.length_val]; omega),
      u.val[2]'(by rw [u.length_val]; omega), u.val[3]'(by rw [u.length_val]; omega), hper, ?_⟩
    have ha0 := hp' 0 (by omega); have ha1 := hp' 1 (by omega)
    have ha2 := hs' 2 (by omega) (by omega); have ha3 := hs' 3 (by omega) (by omega)
    rw [hper 0 (by omega), hper (n - 3 - 0) (by omega)] at ha0
    rw [hper 1 (by omega), hper (n - 3 - 1) (by omega)] at ha1
    rw [hper 2 (by omega), hper (n + 1 - 2) (by omega)] at ha2
    rw [hper 3 (by omega), hper (n + 1 - 3) (by omega)] at ha3
    dsimp only [per4] at ha0 ha1 ha2 ha3
    have h2m : 2 % 4 = 2 := by decide
    have h3m : 3 % 4 = 3 := by decide
    rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with hm | hm | hm | hm
    · have h0 : (n - 3 - 0) % 4 = 1 := by omega
      have h2 : (n + 1 - 2) % 4 = 3 := by omega
      simp only [h0, h2, h2m, Nat.zero_mod, Nat.reduceEqDiff, ↓reduceIte] at ha0 ha2
      simp only [cond4, hm, ↓reduceIte]
      exact ⟨ha0, ha2⟩
    · have h0 : (n - 3 - 0) % 4 = 2 := by omega
      have h1 : (n - 3 - 1) % 4 = 1 := by omega
      have h3 : (n + 1 - 3) % 4 = 3 := by omega
      simp only [h0, h1, h3, h3m, Nat.zero_mod, Nat.one_mod, Nat.reduceEqDiff,
        ↓reduceIte] at ha0 ha1 ha3
      simp only [cond4, hm, Nat.reduceEqDiff, ↓reduceIte]
      exact ⟨ha0, (two_mul_eq_zero_iff_neg_eq _).mpr ha1.symm,
        (two_mul_eq_zero_iff_neg_eq _).mpr ha3.symm⟩
    · have h0 : (n - 3 - 0) % 4 = 3 := by omega
      have h1 : (n - 3 - 1) % 4 = 2 := by omega
      simp only [h0, h1, Nat.zero_mod, Nat.one_mod, Nat.reduceEqDiff, ↓reduceIte] at ha0 ha1
      simp only [cond4, hm, Nat.reduceEqDiff, ↓reduceIte]
      exact ⟨ha0, ha1⟩
    · have h0 : (n - 3 - 0) % 4 = 0 := by omega
      have h1 : (n - 3 - 1) % 4 = 3 := by omega
      have h2 : (n + 1 - 2) % 4 = 2 := by omega
      simp only [h0, h1, h2, h2m, Nat.zero_mod, Nat.one_mod, Nat.reduceEqDiff,
        ↓reduceIte] at ha0 ha1 ha2
      simp only [cond4, hm, Nat.reduceEqDiff, ↓reduceIte]
      exact ⟨ha1, (two_mul_eq_zero_iff_neg_eq _).mpr ha0.symm,
        (two_mul_eq_zero_iff_neg_eq _).mpr ha2.symm⟩
  · rintro ⟨c₀, c₁, c₂, c₃, hper, hcond⟩
    exact ⟨isLeftSns_prefixVertex_iff_forall.mpr ⟨by omega, fun i hi ↦
        mod4_pair_neg hper hcond (by omega) (by omega) (by omega)⟩,
      isRightSns_suffixVertex_iff_forall.mpr ⟨by omega, fun j hj₁ hj₂ ↦
        mod4_pair_neg hper hcond hj₂ (by omega) (by omega)⟩⟩

/-- **Lemma 3.9(iv)**: Periodic-4 characterization of
`IsLeftSns (prefixVertex u) ∧ IsRightSns (suffixVertex u)` for `5 ≤ n`. -/
theorem isLeftSns_prefix_and_isRightSns_suffix_iff {k n : ℕ} (hn : 5 ≤ n)
    {u : DeBruijnVertex (ZMod k) n} :
    IsLeftSns (prefixVertex u) ∧ IsRightSns (suffixVertex u) ↔
      ∃ c₀ c₁ c₂ c₃ : ZMod k, (∀ (i : ℕ) (hi : i < n),
        u.val[i]'(by rw [u.length_val]; exact hi) =
          match i % 4 with | 0 => c₀ | 1 => c₁ | 2 => c₂ | _ => c₃) ∧
        match n % 4 with
        | 0 => c₀ = -c₁ ∧ c₂ = -c₃
        | 1 => c₀ = -c₂ ∧ (2 : ZMod k) * c₁ = 0 ∧ (2 : ZMod k) * c₃ = 0
        | 2 => c₀ = -c₃ ∧ c₁ = -c₂
        | _ => c₁ = -c₃ ∧ (2 : ZMod k) * c₀ = 0 ∧ (2 : ZMod k) * c₂ = 0 := by
  have hp4 (c₀ c₁ c₂ c₃ : ZMod k) (i : ℕ) : per4 c₀ c₁ c₂ c₃ i =
      match i % 4 with | 0 => c₀ | 1 => c₁ | 2 => c₂ | _ => c₃ := by
    rcases (by omega : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3) with h | h | h | h <;>
      simp [per4, h]
  have hc4 (c₀ c₁ c₂ c₃ : ZMod k) : cond4 n c₀ c₁ c₂ c₃ ↔ match n % 4 with
      | 0 => c₀ = -c₁ ∧ c₂ = -c₃
      | 1 => c₀ = -c₂ ∧ (2 : ZMod k) * c₁ = 0 ∧ (2 : ZMod k) * c₃ = 0
      | 2 => c₀ = -c₃ ∧ c₁ = -c₂
      | _ => c₁ = -c₃ ∧ (2 : ZMod k) * c₀ = 0 ∧ (2 : ZMod k) * c₂ = 0 := by
    rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h <;>
      simp [cond4, h]
  exact (isLeftSns_rightSns_per4_iff hn).trans ⟨fun ⟨c₀, c₁, c₂, c₃, hper, hc⟩ ↦
      ⟨c₀, c₁, c₂, c₃, fun i hi ↦ (hper i hi).trans (hp4 _ _ _ _ i), (hc4 _ _ _ _).mp hc⟩,
    fun ⟨c₀, c₁, c₂, c₃, hper, hc⟩ ↦
      ⟨c₀, c₁, c₂, c₃, fun i hi ↦ (hper i hi).trans (hp4 _ _ _ _ i).symm, (hc4 _ _ _ _).mpr hc⟩⟩

private theorem isUniform_or_isAlternating_of_per4 {k m : ℕ} (hm : 4 ≤ m)
    {w : DeBruijnVertex (ZMod k) m} {d₀ d₁ d₂ d₃ : ZMod k} (hw : ∀ (i : ℕ) (hi : i < m),
      w.val[i]'(by rw [w.length_val]; exact hi) = per4 d₀ d₁ d₂ d₃ i) :
    IsUniform w ∨ IsAlternating w ↔ d₀ = d₂ ∧ d₁ = d₃ := by
  refine ⟨fun h ↦ h.elim (fun hu ↦ ⟨?_, ?_⟩) (fun ha ↦ ?_), fun ⟨h02, h13⟩ ↦ ?_⟩
  · have := hu 0 2 (by omega) (by omega); rwa [hw 0 (by omega), hw 2 (by omega)] at this
  · have := hu 1 3 (by omega) (by omega); rwa [hw 1 (by omega), hw 3 (by omega)] at this
  · obtain ⟨_, _, hall⟩ := isAlternating_iff_getElem.mp ha
    have h2 := hall 2 (by omega); have h3 := hall 3 (by omega)
    rw [hw 0 (by omega), hw 2 (by omega)] at h2; rw [hw 1 (by omega), hw 3 (by omega)] at h3
    dsimp only [per4] at h2 h3; exact ⟨h2.symm, h3.symm⟩
  · by_cases h01 : d₀ = d₁
    · left; intro i j hi hj; rw [hw i hi, hw j hj]; dsimp only [per4]
      rw [← h02, ← h13, h01]; split_ifs <;> rfl
    · right; refine ⟨by omega, d₀, d₁, h01, fun i hi ↦ ?_⟩; rw [hw i hi]; dsimp only [per4]
      split_ifs <;> first | rfl | exact h02.symm | exact h13.symm | exfalso; omega

private theorem isNegativelyAlternating_of_per4 {k m : ℕ} (hm : 4 ≤ m)
    {w : DeBruijnVertex (ZMod k) m} {d₀ d₁ d₂ d₃ : ZMod k} (hw : ∀ (i : ℕ) (hi : i < m),
      w.val[i]'(by rw [w.length_val]; exact hi) = per4 d₀ d₁ d₂ d₃ i) :
    IsNegativelyAlternating w ↔ d₁ = -d₀ ∧ d₂ = d₀ ∧ d₃ = -d₀ := by
  refine ⟨fun h ↦ ?_, fun ⟨hc1, hc2, hc3⟩ i hi ↦ ?_⟩
  · have h01 := h 0 (by omega); have h12 := h 1 (by omega); have h23 := h 2 (by omega)
    rw [hw 1 (by omega), hw 0 (by omega)] at h01; rw [hw 2 (by omega), hw 1 (by omega)] at h12
    rw [hw 3 (by omega), hw 2 (by omega)] at h23
    simp only [per4, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte] at h01 h12 h23
    refine ⟨h01, ?_, ?_⟩
    · rw [h12, h01, neg_neg]
    · rw [h23, h12, h01, neg_neg]
  · rw [hw (i + 1) hi, hw i (by omega)]; dsimp only [per4]; rw [hc1, hc2, hc3]
    split_ifs <;> first | rfl | exact (neg_neg _).symm | exfalso; omega

private theorem isUniform_or_isAlternating_equiv_mod4 {k n : ℕ} (hn : 5 ≤ n)
    {u : DeBruijnVertex (ZMod k) n} {c₀ c₁ c₂ c₃ : ZMod k} (hper : ∀ (i : ℕ) (hi : i < n),
      u.val[i]'(by rw [u.length_val]; exact hi) = per4 c₀ c₁ c₂ c₃ i) :
    (IsUniform u ∨ IsAlternating u ↔ c₀ = c₂ ∧ c₁ = c₃) ∧
      (IsUniform (prefixVertex u) ∨ IsAlternating (prefixVertex u) ↔
        IsUniform u ∨ IsAlternating u) ∧
      (IsUniform (suffixVertex u) ∨ IsAlternating (suffixVertex u) ↔
        IsUniform u ∨ IsAlternating u) ∧
      (IsUniform (prefixVertex u) ↔ IsUniform u) ∧ (IsUniform (suffixVertex u) ↔ IsUniform u) := by
  have hp : ∀ i (hi : i < n - 1), (prefixVertex u).val[i]'(by
      rw [DeBruijnVertex.length_val]; exact hi) = per4 c₀ c₁ c₂ c₃ i :=
    fun i hi ↦ by rw [prefixVertex_getElem u hi, hper i (by omega)]
  have hs : ∀ i (hi : i < n - 1), (suffixVertex u).val[i]'(by
      rw [DeBruijnVertex.length_val]; exact hi) = per4 c₁ c₂ c₃ c₀ i :=
    fun i hi ↦ by rw [suffixVertex_getElem u hi, hper (i + 1) (by omega), per4_succ]
  have hu := isUniform_or_isAlternating_of_per4 (by omega) hper
  have hpu := isUniform_or_isAlternating_of_per4 (by omega) hp
  have hsu := isUniform_or_isAlternating_of_per4 (by omega) hs
  have hps := isUniform_prefix_suffix_of_step (d := 4) (by omega) (by omega) fun i hi ↦ by
    rw [hper i (by omega), hper (i + 4) hi]; simp [per4]
  refine ⟨hu, hpu.trans hu.symm, ?_, hps⟩
  rw [hsu, hu]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1.symm⟩⟩

private theorem isNegativelyAlternating_equiv_mod4_even {k n : ℕ} (hn : 5 ≤ n)
    {u : DeBruijnVertex (ZMod k) n} {c₀ c₁ c₂ c₃ : ZMod k} (hper : ∀ (i : ℕ) (hi : i < n),
      u.val[i]'(by rw [u.length_val]; exact hi) = per4 c₀ c₁ c₂ c₃ i) :
    (IsNegativelyAlternating u ↔ c₁ = -c₀ ∧ c₂ = c₀ ∧ c₃ = -c₀) ∧
      (IsNegativelyAlternating (prefixVertex u) ↔ IsNegativelyAlternating u) ∧
      (IsNegativelyAlternating (suffixVertex u) ↔ IsNegativelyAlternating u) := by
  have hp : ∀ i (hi : i < n - 1), (prefixVertex u).val[i]'(by
      rw [DeBruijnVertex.length_val]; exact hi) = per4 c₀ c₁ c₂ c₃ i :=
    fun i hi ↦ by rw [prefixVertex_getElem u hi, hper i (by omega)]
  have hs : ∀ i (hi : i < n - 1), (suffixVertex u).val[i]'(by
      rw [DeBruijnVertex.length_val]; exact hi) = per4 c₁ c₂ c₃ c₀ i :=
    fun i hi ↦ by rw [suffixVertex_getElem u hi, hper (i + 1) (by omega), per4_succ]
  have hu := isNegativelyAlternating_of_per4 (by omega) hper
  have hpu := isNegativelyAlternating_of_per4 (by omega) hp
  have hsu := isNegativelyAlternating_of_per4 (by omega) hs
  refine ⟨hu, hpu.trans hu.symm, hsu.trans ((?_ : (c₂ = -c₁ ∧ c₃ = c₁ ∧ c₀ = -c₁) ↔
    (c₁ = -c₀ ∧ c₂ = c₀ ∧ c₃ = -c₀)).trans hu.symm)⟩
  exact ⟨fun ⟨h2, h3, h0⟩ ↦ ⟨by rw [h0, neg_neg], by rw [h0, h2], by rw [h0, h3, neg_neg]⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨by rw [h2, h1, neg_neg], by rw [h3, h1], by rw [h1, neg_neg]⟩⟩

private theorem card_filter_per4 {k n : ℕ} [NeZero k] (hn : 4 ≤ n)
    (P : ZMod k → ZMod k → ZMod k → ZMod k → Prop)
    [DecidablePred fun c : ZMod k × ZMod k × ZMod k × ZMod k ↦ P c.1 c.2.1 c.2.2.1 c.2.2.2]
    {Q : DeBruijnVertex (ZMod k) n → Prop} [DecidablePred Q] (hQ : ∀ u, Q u ↔ ∃ c₀ c₁ c₂ c₃,
      (∀ (i : ℕ) (hi : i < n), u.val[i]'(by rw [u.length_val]; exact hi) = per4 c₀ c₁ c₂ c₃ i) ∧
        P c₀ c₁ c₂ c₃) : (Finset.univ.filter Q).card = (Finset.univ.filter
      fun c : ZMod k × ZMod k × ZMod k × ZMod k ↦ P c.1 c.2.1 c.2.2.1 c.2.2.2).card := by
  refine card_filter_of_left_inv _ _ (fun c ↦ mkPer n (per4 c.1 c.2.1 c.2.2.1 c.2.2.2))
    (fun u ↦ (u.val[0]'(by rw [u.length_val]; omega), u.val[1]'(by rw [u.length_val]; omega),
      u.val[2]'(by rw [u.length_val]; omega), u.val[3]'(by rw [u.length_val]; omega)))
    (fun c hc ↦ ?_) (fun u hu ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    exact ⟨(hQ _).mpr ⟨c.1, c.2.1, c.2.2.1, c.2.2.2, fun i hi ↦ mkPer_getElem _ hi, hc⟩, Prod.ext
      (mkPer_getElem _ (by omega)) (Prod.ext (mkPer_getElem _ (by omega))
        (Prod.ext (mkPer_getElem _ (by omega)) (mkPer_getElem _ (by omega))))⟩
  · obtain ⟨c₀, c₁, c₂, c₃, hper, hp⟩ := (hQ u).mp hu
    have h0 : u.val[0]'(by rw [u.length_val]; omega) = c₀ := by
      simpa [per4] using hper 0 (by omega)
    have h1 : u.val[1]'(by rw [u.length_val]; omega) = c₁ := by
      simpa [per4] using hper 1 (by omega)
    have h2 : u.val[2]'(by rw [u.length_val]; omega) = c₂ := by
      simpa [per4] using hper 2 (by omega)
    have h3 : u.val[3]'(by rw [u.length_val]; omega) = c₃ := by
      simpa [per4] using hper 3 (by omega)
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; rwa [h0, h1, h2, h3]⟩,
      mkPer_eq_iff.mpr fun i hi ↦ by rw [hper i hi, h0, h1, h2, h3]⟩

/-- Exact cardinality of $n$-tuples (`5 ≤ n`, `Odd n`) whose prefix is left-semi-negasymmetric
and whose suffix is right-semi-negasymmetric. -/
theorem card_filter_isLeftSns_prefix_and_isRightSns_suffix_odd {k n : ℕ} [NeZero k] (hn : 5 ≤ n)
    (hnodd : Odd n) : (Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
      IsLeftSns (prefixVertex u) ∧ IsRightSns (suffixVertex u)).card =
      if Even k then 4 * k else k := by
  have hn13 : n % 4 = 1 ∨ n % 4 = 3 := by obtain ⟨r, rfl⟩ := hnodd; omega
  rw [card_filter_per4 (by omega) (cond4 n) fun u ↦ isLeftSns_rightSns_per4_iff hn]
  have hm : ∀ (x t₁ t₂ : ZMod k), (x, t₁, t₂) ∈ (Finset.univ : Finset (ZMod k)) ×ˢ
      (twoTorsionFinset k ×ˢ twoTorsionFinset k) ↔
      (2 : ZMod k) * t₁ = 0 ∧ (2 : ZMod k) * t₂ = 0 := fun x t₁ t₂ ↦ by
    simp only [Finset.mem_product, Finset.mem_univ, mem_twoTorsionFinset, true_and]
  have hcard : (Finset.univ.filter fun c : ZMod k × ZMod k × ZMod k × ZMod k ↦
        cond4 n c.1 c.2.1 c.2.2.1 c.2.2.2).card =
      ((Finset.univ : Finset (ZMod k)) ×ˢ (twoTorsionFinset k ×ˢ twoTorsionFinset k)).card := by
    rcases hn13 with h | h
    · refine card_filter_of_left_inv
        ((Finset.univ : Finset (ZMod k)) ×ˢ (twoTorsionFinset k ×ˢ twoTorsionFinset k))
        (fun c : ZMod k × ZMod k × ZMod k × ZMod k ↦ cond4 n c.1 c.2.1 c.2.2.1 c.2.2.2)
        (fun p ↦ (p.1, p.2.1, -p.1, p.2.2)) (fun c ↦ (c.1, c.2.1, c.2.2.2))
        (fun p ht ↦ ⟨by simp [cond4, h, (hm _ _ _).mp ht], rfl⟩)
        fun c hc ↦ by
          simp only [cond4, h, Nat.reduceEqDiff, ↓reduceIte] at hc
          exact ⟨(hm _ _ _).mpr hc.2,
            Prod.ext rfl (Prod.ext rfl (Prod.ext (by rw [hc.1, neg_neg]) rfl))⟩
    · refine card_filter_of_left_inv
        ((Finset.univ : Finset (ZMod k)) ×ˢ (twoTorsionFinset k ×ˢ twoTorsionFinset k))
        (fun c : ZMod k × ZMod k × ZMod k × ZMod k ↦ cond4 n c.1 c.2.1 c.2.2.1 c.2.2.2)
        (fun p ↦ (p.2.1, p.1, p.2.2, -p.1)) (fun c ↦ (c.2.1, c.1, c.2.2.1))
        (fun p ht ↦ ⟨by simp [cond4, h, (hm _ _ _).mp ht], rfl⟩)
        fun c hc ↦ by
          simp only [cond4, h, Nat.reduceEqDiff, ↓reduceIte] at hc
          exact ⟨(hm _ _ _).mpr hc.2,
            Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (by rw [hc.1, neg_neg])))⟩
  rw [hcard, Finset.card_product, Finset.card_product, Finset.card_univ, ZMod.card,
    card_twoTorsionFinset]; split_ifs <;> ring

private theorem card_filter_leftSns_rightSns_odd_uniform_or_alternating {k n : ℕ} [NeZero k]
    (hn : 5 ≤ n) (hnodd : Odd n) :
    (Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
      (IsLeftSns (prefixVertex u) ∧ IsRightSns (suffixVertex u)) ∧
        (IsUniform u ∨ IsAlternating u)).card = if Even k then 4 else 1 := by
  have hn13 : n % 4 = 1 ∨ n % 4 = 3 := by obtain ⟨r, rfl⟩ := hnodd; omega
  rw [card_filter_per4 (by omega) (fun c₀ c₁ c₂ c₃ ↦ cond4 n c₀ c₁ c₂ c₃ ∧ c₀ = c₂ ∧ c₁ = c₃)
    fun u ↦ ⟨fun ⟨hp, hua⟩ ↦ let ⟨c₀, c₁, c₂, c₃, hper, hc⟩ :=
        (isLeftSns_rightSns_per4_iff hn).mp hp
      ⟨c₀, c₁, c₂, c₃, hper, hc, (isUniform_or_isAlternating_equiv_mod4 hn hper).1.mp hua⟩,
      fun ⟨c₀, c₁, c₂, c₃, hper, hc, heq⟩ ↦ ⟨(isLeftSns_rightSns_per4_iff hn).mpr
        ⟨c₀, c₁, c₂, c₃, hper, hc⟩, (isUniform_or_isAlternating_equiv_mod4 hn hper).1.mpr heq⟩⟩]
  have hpair : ∀ a b : ZMod k, cond4 n a b a b ↔
      (2 : ZMod k) * a = 0 ∧ (2 : ZMod k) * b = 0 := fun a b ↦ by
    rcases hn13 with h | h
    · simp only [cond4, h, Nat.reduceEqDiff, ↓reduceIte]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨(two_mul_eq_zero_iff_neg_eq a).mpr h1.symm, h2⟩,
        fun ⟨ha, hb⟩ ↦ ⟨((two_mul_eq_zero_iff_neg_eq a).mp ha).symm, hb, hb⟩⟩
    · simp only [cond4, h, Nat.reduceEqDiff, ↓reduceIte]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, (two_mul_eq_zero_iff_neg_eq b).mpr h1.symm⟩,
        fun ⟨ha, hb⟩ ↦ ⟨((two_mul_eq_zero_iff_neg_eq b).mp hb).symm, ha, ha⟩⟩
  have hm : ∀ (t₁ t₂ : ZMod k), (t₁, t₂) ∈ twoTorsionFinset k ×ˢ twoTorsionFinset k ↔
      (2 : ZMod k) * t₁ = 0 ∧ (2 : ZMod k) * t₂ = 0 := fun t₁ t₂ ↦ by
    simp only [Finset.mem_product, mem_twoTorsionFinset]
  have hcard : (Finset.univ.filter fun c : ZMod k × ZMod k × ZMod k × ZMod k ↦
        cond4 n c.1 c.2.1 c.2.2.1 c.2.2.2 ∧ c.1 = c.2.2.1 ∧ c.2.1 = c.2.2.2).card =
      (twoTorsionFinset k ×ˢ twoTorsionFinset k).card :=
    card_filter_of_left_inv (twoTorsionFinset k ×ˢ twoTorsionFinset k) _
      (fun p ↦ (p.1, p.2, p.1, p.2)) (fun c ↦ (c.1, c.2.1))
      (fun p ht ↦ ⟨⟨(hpair p.1 p.2).mpr ((hm _ _).mp ht), rfl, rfl⟩, rfl⟩)
      fun c ⟨hc, h02, h13⟩ ↦
        ⟨(hm _ _).mpr ((hpair c.1 c.2.1).mp (by rw [← h02, ← h13] at hc; exact hc)),
        Prod.ext rfl (Prod.ext rfl (Prod.ext h02 h13))⟩
  rw [hcard, Finset.card_product, card_twoTorsionFinset]; split_ifs <;> decide

/-- Exact cardinality of `U_out ∩ U_in` for `5 ≤ n`, `Odd n`, and `Odd k`. -/
theorem card_filter_leftSns_prefix_nonUniform_and_rightSns_suffix_nonUniform_odd {k n : ℕ}
    [NeZero k] (hk : Odd k) (hn : 5 ≤ n) (hnodd : Odd n) :
    (Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
      ¬ IsUniform (prefixVertex u) ∧ IsLeftSns (prefixVertex u) ∧
        ¬ IsUniform (suffixVertex u) ∧ IsRightSns (suffixVertex u)).card = k - 1 := by
  have heq : (Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
        ¬ IsUniform (prefixVertex u) ∧ IsLeftSns (prefixVertex u) ∧
          ¬ IsUniform (suffixVertex u) ∧ IsRightSns (suffixVertex u)) =
      Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
        (IsLeftSns (prefixVertex u) ∧ IsRightSns (suffixVertex u)) ∧
          ¬ (IsUniform u ∨ IsAlternating u) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or]
    refine ⟨fun ⟨hnp, hp, _, hs⟩ ↦ ?_, fun ⟨⟨hp, hs⟩, hnu, _⟩ ↦ ?_⟩ <;>
      obtain ⟨c₀, c₁, c₂, c₃, hper, hcond⟩ := (isLeftSns_rightSns_per4_iff hn).mp ⟨hp, hs⟩ <;>
      have heqv := isUniform_or_isAlternating_equiv_mod4 hn hper
    · refine ⟨⟨hp, hs⟩, fun hu ↦ hnp (heqv.2.2.2.1.mpr hu), fun ha ↦ ?_⟩
      obtain ⟨h02, h13⟩ := heqv.1.mp (Or.inr ha)
      have hc01 : c₀ = 0 ∧ c₁ = 0 := by
        rcases (by obtain ⟨r, rfl⟩ := hnodd; omega : n % 4 = 1 ∨ n % 4 = 3) with h | h <;>
          simp only [cond4, h, Nat.reduceEqDiff, ↓reduceIte] at hcond
        · exact ⟨eq_zero_of_two_mul_eq_zero_of_odd hk ((two_mul_eq_zero_iff_neg_eq c₀).mpr
            (h02.symm ▸ hcond.1).symm), eq_zero_of_two_mul_eq_zero_of_odd hk hcond.2.1⟩
        · exact ⟨eq_zero_of_two_mul_eq_zero_of_odd hk hcond.2.1,
            eq_zero_of_two_mul_eq_zero_of_odd hk
              ((two_mul_eq_zero_iff_neg_eq c₁).mpr (h13.symm ▸ hcond.1).symm)⟩
      exact hnp (heqv.2.2.2.1.mpr fun i j hi hj ↦ by
        rw [hper i hi, hper j hj]; dsimp only [per4]; rw [← h02, ← h13, hc01.1, hc01.2]
        split_ifs <;> rfl)
    · exact ⟨fun h ↦ hnu (heqv.2.2.2.1.mp h), hp, fun h ↦ hnu (heqv.2.2.2.2.mp h), hs⟩
  rw [heq, card_filter_not_eq, card_filter_isLeftSns_prefix_and_isRightSns_suffix_odd hn hnodd,
    card_filter_leftSns_rightSns_odd_uniform_or_alternating hn hnodd]
  simp only [Nat.not_even_iff_odd.mpr hk, ↓reduceIte]

/-- Exact cardinality of `U_out ∩ U_in` (non-uniform non-alternating prefix/suffix) for `5 ≤ n`,
`Odd n`, and `Even k`. -/
theorem card_filter_leftSns_prefix_nonUnifAlt_and_rightSns_suffix_nonUnifAlt_odd_even {k n : ℕ}
    [NeZero k] (hk : Even k) (hn : 5 ≤ n) (hnodd : Odd n) :
    (Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
      ¬ IsUniform (prefixVertex u) ∧ ¬ IsAlternating (prefixVertex u) ∧
        IsLeftSns (prefixVertex u) ∧ ¬ IsUniform (suffixVertex u) ∧
        ¬ IsAlternating (suffixVertex u) ∧ IsRightSns (suffixVertex u)).card = 4 * k - 4 := by
  have heq : (Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
        ¬ IsUniform (prefixVertex u) ∧ ¬ IsAlternating (prefixVertex u) ∧
          IsLeftSns (prefixVertex u) ∧ ¬ IsUniform (suffixVertex u) ∧
          ¬ IsAlternating (suffixVertex u) ∧ IsRightSns (suffixVertex u)) =
      Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
        (IsLeftSns (prefixVertex u) ∧ IsRightSns (suffixVertex u)) ∧
          ¬ (IsUniform u ∨ IsAlternating u) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hup, hap, hp, _, _, hs⟩ ↦ ?_, fun ⟨⟨hp, hs⟩, hnua⟩ ↦ ?_⟩ <;>
      obtain ⟨_, _, _, _, hper, _⟩ := (isLeftSns_rightSns_per4_iff hn).mp ⟨hp, hs⟩
    · exact ⟨⟨hp, hs⟩, fun hua ↦
        ((isUniform_or_isAlternating_equiv_mod4 hn hper).2.1.mpr hua).elim hup hap⟩
    · have heqv := (isUniform_or_isAlternating_equiv_mod4 hn hper).2
      have hnp := not_or.mp fun h ↦ hnua (heqv.1.mp h)
      have hns := not_or.mp fun h ↦ hnua (heqv.2.1.mp h)
      exact ⟨hnp.1, hnp.2, hp, hns.1, hns.2, hs⟩
  rw [heq, card_filter_not_eq, card_filter_isLeftSns_prefix_and_isRightSns_suffix_odd hn hnodd,
    card_filter_leftSns_rightSns_odd_uniform_or_alternating hn hnodd]; simp only [hk, ↓reduceIte]

/-- Exact cardinality of $n$-tuples (`5 ≤ n`, `Even n`) whose prefix is left-semi-negasymmetric
and whose suffix is right-semi-negasymmetric. -/
theorem card_filter_isLeftSns_prefix_and_isRightSns_suffix_even {k n : ℕ} [NeZero k] (hn : 5 ≤ n)
    (hneven : Even n) : (Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
      IsLeftSns (prefixVertex u) ∧ IsRightSns (suffixVertex u)).card = k ^ 2 := by
  have hn02 : n % 4 = 0 ∨ n % 4 = 2 := by obtain ⟨r, rfl⟩ := hneven; omega
  rw [card_filter_per4 (by omega) (cond4 n) fun u ↦ isLeftSns_rightSns_per4_iff hn]
  have hcard : (Finset.univ.filter fun c : ZMod k × ZMod k × ZMod k × ZMod k ↦
        cond4 n c.1 c.2.1 c.2.2.1 c.2.2.2).card =
      (Finset.univ : Finset (ZMod k × ZMod k)).card := by
    rcases hn02 with h | h
    · refine card_filter_of_left_inv (Finset.univ : Finset (ZMod k × ZMod k))
        (fun c : ZMod k × ZMod k × ZMod k × ZMod k ↦ cond4 n c.1 c.2.1 c.2.2.1 c.2.2.2)
        (fun p ↦ (p.1, -p.1, p.2, -p.2)) (fun c ↦ (c.1, c.2.2.1))
        (fun p _ ↦ ⟨by simp [cond4, h], rfl⟩)
        fun c hc ↦ by
          simp only [cond4, h, ↓reduceIte] at hc
          exact ⟨Finset.mem_univ _,
            Prod.ext rfl (Prod.ext (by rw [hc.1, neg_neg]) (Prod.ext rfl (by rw [hc.2, neg_neg])))⟩
    · refine card_filter_of_left_inv (Finset.univ : Finset (ZMod k × ZMod k))
        (fun c : ZMod k × ZMod k × ZMod k × ZMod k ↦ cond4 n c.1 c.2.1 c.2.2.1 c.2.2.2)
        (fun p ↦ (p.1, p.2, -p.2, -p.1)) (fun c ↦ (c.1, c.2.1))
        (fun p _ ↦ ⟨by simp [cond4, h], rfl⟩)
        fun c hc ↦ by
          simp only [cond4, h, Nat.reduceEqDiff, ↓reduceIte] at hc
          exact ⟨Finset.mem_univ _, Prod.ext rfl (Prod.ext rfl
            (Prod.ext (by rw [hc.2, neg_neg]) (by rw [hc.1, neg_neg])))⟩
  rw [hcard, Finset.card_univ, Fintype.card_prod, ZMod.card, sq]

/-- Exact cardinality of `U_out ∩ U_in` (non-negatively-alternating prefix/suffix) for `5 ≤ n`
and `Even n`. -/
theorem card_filter_leftSns_prefix_nonNA_and_rightSns_suffix_nonNA_even {k n : ℕ} [NeZero k]
    (hn : 5 ≤ n) (hneven : Even n) :
    (Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
      ¬ IsNegativelyAlternating (prefixVertex u) ∧ IsLeftSns (prefixVertex u) ∧
        ¬ IsNegativelyAlternating (suffixVertex u) ∧ IsRightSns (suffixVertex u)).card =
      k * (k - 1) := by
  have hn02 : n % 4 = 0 ∨ n % 4 = 2 := by obtain ⟨r, rfl⟩ := hneven; omega
  have hua : (Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
        (IsLeftSns (prefixVertex u) ∧ IsRightSns (suffixVertex u)) ∧
          IsNegativelyAlternating u).card = k := by
    rw [card_filter_per4 (by omega) (fun c₀ c₁ c₂ c₃ ↦
        cond4 n c₀ c₁ c₂ c₃ ∧ c₁ = -c₀ ∧ c₂ = c₀ ∧ c₃ = -c₀) fun u ↦
      ⟨fun ⟨hp, hua⟩ ↦ let ⟨c₀, c₁, c₂, c₃, hper, hc⟩ := (isLeftSns_rightSns_per4_iff hn).mp hp
        ⟨c₀, c₁, c₂, c₃, hper, hc, (isNegativelyAlternating_equiv_mod4_even hn hper).1.mp hua⟩,
        fun ⟨c₀, c₁, c₂, c₃, hper, hc, heq⟩ ↦
          ⟨(isLeftSns_rightSns_per4_iff hn).mpr ⟨c₀, c₁, c₂, c₃, hper, hc⟩,
            (isNegativelyAlternating_equiv_mod4_even hn hper).1.mpr heq⟩⟩]
    have hcard : (Finset.univ.filter fun c : ZMod k × ZMod k × ZMod k × ZMod k ↦
          cond4 n c.1 c.2.1 c.2.2.1 c.2.2.2 ∧
            c.2.1 = -c.1 ∧ c.2.2.1 = c.1 ∧ c.2.2.2 = -c.1).card =
        (Finset.univ : Finset (ZMod k)).card :=
      card_filter_of_left_inv (Finset.univ : Finset (ZMod k)) _
        (fun x ↦ (x, -x, x, -x)) (fun c ↦ c.1)
        (fun x _ ↦ ⟨⟨(by rcases hn02 with h | h <;> simp [cond4, h]), rfl, rfl, rfl⟩, rfl⟩)
        fun c ⟨_, h1, h2, h3⟩ ↦
          ⟨Finset.mem_univ _, Prod.ext rfl (Prod.ext h1.symm (Prod.ext h2.symm h3.symm))⟩
    rw [hcard, Finset.card_univ, ZMod.card]
  have heq : (Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
        ¬ IsNegativelyAlternating (prefixVertex u) ∧ IsLeftSns (prefixVertex u) ∧
          ¬ IsNegativelyAlternating (suffixVertex u) ∧ IsRightSns (suffixVertex u)) =
      Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
        (IsLeftSns (prefixVertex u) ∧ IsRightSns (suffixVertex u)) ∧
          ¬ IsNegativelyAlternating u := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hup, hp, _, hs⟩ ↦ ?_, fun ⟨⟨hp, hs⟩, hnua⟩ ↦ ?_⟩ <;>
      obtain ⟨_, _, _, _, hper, _⟩ := (isLeftSns_rightSns_per4_iff hn).mp ⟨hp, hs⟩
    · exact ⟨⟨hp, hs⟩, fun hua ↦
        hup ((isNegativelyAlternating_equiv_mod4_even hn hper).2.1.mpr hua)⟩
    · have heqv := (isNegativelyAlternating_equiv_mod4_even hn hper).2
      exact ⟨fun h ↦ hnua (heqv.1.mp h), hp, fun h ↦ hnua (heqv.2.mp h), hs⟩
  rw [heq, card_filter_not_eq, card_filter_isLeftSns_prefix_and_isRightSns_suffix_even hn hneven,
    hua, sq]; exact (Nat.mul_sub_one k k).symm

end Periodic4Interactions

end Papers.arxiv_2602_04433
