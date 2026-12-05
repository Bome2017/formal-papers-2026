module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SangHyun Park, "Hamilton decompositions of
   the directed 5-torus for odd modulus", arXiv:2604.27140, https://arxiv.org/abs/2604.27140v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27140.ScheduleAndReturn

/-!
# Section 7: Long Wrap Skeleton and First Return from $x_* = w(0, m - 1)$

This module formalizes the long-wrap analysis for the exceptional return-section point
$x_* = w(0, m - 1) = (0, 0, -1, 0, 1) \in \Sigma$ for $m \ge 5$ from Section 7 of SangHyun Park,
*Hamilton decompositions of the directed 5-torus for odd modulus* (`arXiv:2604.27140v1`):

1. **The $E$-family states**: `eState m u v` representing $E(u, v) = (u, v, 0, 0, -u - v)$ with
   `eState_not_inSectionSigma` and `selectorP_eState`.
2. **Initial segment** (`long_wrap_initial`): the $2m$-step orbit
   $G^{2m}(w(0, -1)) = E(1, 0)$ along the direction word $2, 4^{m-1}, 0, 4^{m-1}$, avoiding
   $\Sigma$ at all intermediate steps $1 \le t \le 2m$.
3. **Explicit $E$-family transitions**:
   - $(LW_1)$ (`long_wrap_LW1`): $G^m E(u, -1) = E(u, 0)$ for $u \notin \{0, 1\}$.
   - $(LW_2)$ (`long_wrap_LW2`): $G^{m-1} E(u, v) = E(u, v + 1)$ for $u \ne 0$, $u + v \ne 0$,
     $v + 1 \ne 0$, $u + v + 1 \ne 0$.
   - $(LW_3)$ (`long_wrap_LW3`): $G^{3m-2} E(u, -u - 1) = E(u + 1, -u)$ for $u \notin \{0, -1\}$
     and $G^{3m-2} E(-1, 0) = w(1, 0)$.
4. **Long wrap skeleton** (`long_wrap_first_return`): composing the initial segment and the
   per-$u$ blocks for $u = 1, \dots, m - 1$ proves that the first return of $w(0, -1)$ to $\Sigma$
   is $w(1, 0)$ at step $m^3 - (m - 1)(m - 2)$.
-/

public section

namespace Papers.arxiv_2604_27140

open Function

/-! ### Auxiliary Arithmetic and Orbit-Composition Helpers -/

private lemma natCast_ne_zero_of_pos_lt {m k : ℕ} (hk0 : 0 < k) (hkm : k < m) :
    (k : ZMod m) ≠ 0 := by
  intro h
  have hdvd : m ∣ k := (ZMod.natCast_eq_zero_iff k m).mp h
  exact absurd (Nat.le_of_dvd hk0 hdvd) (not_le_of_gt hkm)

private lemma natCast_sub_eq_neg {m a : ℕ} (ha : a ≤ m) :
    ((m - a : ℕ) : ZMod m) = -(a : ZMod m) := by
  have h : ((m - a : ℕ) : ZMod m) + (a : ZMod m) = 0 := by
    rw [← Nat.cast_add, Nat.sub_add_cancel ha, ZMod.natCast_self]
  exact eq_neg_of_add_eq_zero_left h

private lemma not_inSectionSigma_of_coord_zero_ne_zero {m : ℕ} {w : RootFlat m} (h : w.1 0 ≠ 0) :
    ¬ inSectionSigma w := by
  rw [inSectionSigma_iff]
  exact fun hw ↦ h hw.1

private lemma not_inSectionSigma_of_coord_three_ne_zero {m : ℕ} {w : RootFlat m} (h : w.1 3 ≠ 0) :
    ¬ inSectionSigma w := by
  rw [inSectionSigma_iff]
  exact fun hw ↦ h hw.2.1

private lemma not_inSectionSigma_of_coord_four_eq_zero {m : ℕ} {w : RootFlat m} (h : w.1 4 = 0) :
    ¬ inSectionSigma w := by
  rw [inSectionSigma_iff]
  exact fun hw ↦ hw.2.2 h

private lemma iterate_compose_le {α : Type*} {F : α → α} {P : α → Prop}
    {x y z : α} {n₁ n₂ : ℕ}
    (h1 : (F^[n₁]) x = y ∧ ∀ t, 0 < t → t ≤ n₁ → ¬ P ((F^[t]) x))
    (h2 : (F^[n₂]) y = z ∧ ∀ t, 0 < t → t ≤ n₂ → ¬ P ((F^[t]) y)) :
    (F^[n₁ + n₂]) x = z ∧ ∀ t, 0 < t → t ≤ n₁ + n₂ → ¬ P ((F^[t]) x) := by
  refine ⟨?_, ?_⟩
  · rw [add_comm n₁ n₂, Function.iterate_add_apply, h1.1, h2.1]
  · intro t ht0 htle
    by_cases h1t : t ≤ n₁
    · exact h1.2 t ht0 h1t
    · have ht_eq : t = (t - n₁) + n₁ := by omega
      rw [ht_eq, Function.iterate_add_apply, h1.1]
      exact h2.2 (t - n₁) (by omega) (by omega)

private lemma iterate_compose_lt {α : Type*} {F : α → α} {P : α → Prop}
    {x y z : α} {n₁ n₂ : ℕ}
    (h1 : (F^[n₁]) x = y ∧ ∀ t, 0 < t → t ≤ n₁ → ¬ P ((F^[t]) x))
    (h2 : (F^[n₂]) y = z ∧ ∀ t, 0 < t → t < n₂ → ¬ P ((F^[t]) y)) :
    (F^[n₁ + n₂]) x = z ∧ ∀ t, 0 < t → t < n₁ + n₂ → ¬ P ((F^[t]) x) := by
  refine ⟨?_, ?_⟩
  · rw [add_comm n₁ n₂, Function.iterate_add_apply, h1.1, h2.1]
  · intro t ht0 htlt
    by_cases h1t : t ≤ n₁
    · exact h1.2 t ht0 h1t
    · have ht_eq : t = (t - n₁) + n₁ := by omega
      rw [ht_eq, Function.iterate_add_apply, h1.1]
      exact h2.2 (t - n₁) (by omega) (by omega)

private lemma iterate_single_le {α : Type*} {F : α → α} {P : α → Prop}
    {x y : α} (hxy : F x = y) (hy : ¬ P y) :
    (F^[1]) x = y ∧ ∀ t, 0 < t → t ≤ 1 → ¬ P ((F^[t]) x) := by
  refine ⟨by simpa using hxy, fun t ht0 ht1 ↦ ?_⟩
  have ht : t = 1 := by omega
  subst ht
  simpa [hxy] using hy

private lemma iterate_single_lt {α : Type*} {F : α → α} {P : α → Prop}
    {x y : α} (hxy : F x = y) :
    (F^[1]) x = y ∧ ∀ t, 0 < t → t < 1 → ¬ P ((F^[t]) x) :=
  ⟨by simpa using hxy, fun t ht0 ht1 ↦ by omega⟩

/-! ### The $E$-Family States -/

/-- The $E$-family root-flat state $E(u, v) = (u, v, 0, 0, -u - v) \in A_m$. -/
def eState (m : ℕ) (u v : ZMod m) : RootFlat m :=
  mkRootFlat u v 0 0 (-u - v) (by ring)

/-- Coordinate $0$ of `eState m u v`. -/
@[simp] theorem eState_zero (m : ℕ) (u v : ZMod m) :
    (eState m u v).1 0 = u := by rfl

/-- Coordinate $1$ of `eState m u v`. -/
@[simp] theorem eState_one (m : ℕ) (u v : ZMod m) :
    (eState m u v).1 1 = v := by rfl

/-- Coordinate $2$ of `eState m u v`. -/
@[simp] theorem eState_two (m : ℕ) (u v : ZMod m) :
    (eState m u v).1 2 = 0 := by rfl

/-- Coordinate $3$ of `eState m u v`. -/
@[simp] theorem eState_three (m : ℕ) (u v : ZMod m) :
    (eState m u v).1 3 = 0 := by rfl

/-- Coordinate $4$ of `eState m u v`. -/
@[simp] theorem eState_four (m : ℕ) (u v : ZMod m) :
    (eState m u v).1 4 = -u - v := by rfl

/-- Every $E$-family state $E(u, v)$ with $u \ne 0$ lies outside the return section $\Sigma$. -/
theorem eState_not_inSectionSigma {m : ℕ} {u v : ZMod m} (hu : u ≠ 0) :
    ¬ inSectionSigma (eState m u v) :=
  not_inSectionSigma_of_coord_zero_ne_zero (by simpa using hu)

/-- At every $E$-family state $E(u, v)$ with $u \ne 0$ and $u + v \ne 0$, the selector equals
$1$. -/
theorem selectorP_eState {m : ℕ} {u v : ZMod m} (hu : u ≠ 0) (huv : u + v ≠ 0) :
    selectorP (zeroSet (eState m u v)) = 1 := by
  have hw4 : (eState m u v).1 4 ≠ 0 := by
    rw [eState_four]
    intro h
    apply huv
    linear_combination -h
  exact selectorP_zeroSet_eq_one_of_w0_w4_ne_zero_w2_w3_eq_zero hu rfl rfl hw4

private lemma eq_eState_iff {m : ℕ} {w : RootFlat m} {u v : ZMod m} :
    w = eState m u v ↔
      w.1 0 = u ∧ w.1 1 = v ∧ w.1 2 = 0 ∧ w.1 3 = 0 ∧ w.1 4 = -u - v := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    ext j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4

private lemma eq_sectionPoint_iff {m : ℕ} {w : RootFlat m} {a b : ZMod m} :
    w = sectionPoint m a b ↔
      w.1 0 = 0 ∧ w.1 1 = a ∧ w.1 2 = b ∧ w.1 3 = 0 ∧ w.1 4 = -a - b := by
  constructor
  · rintro rfl
    exact ⟨sectionPoint_zero m a b, sectionPoint_one m a b, sectionPoint_two m a b,
      sectionPoint_three m a b, sectionPoint_four m a b⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    apply Subtype.ext
    exact vertex_ext (by rw [sectionPoint_zero]; exact h0)
      (by rw [sectionPoint_one]; exact h1) (by rw [sectionPoint_two]; exact h2)
      (by rw [sectionPoint_three]; exact h3) (by rw [sectionPoint_four]; exact h4)

/-! ### Initial Segment of the Long Wrap -/

/-- The initial $2m$-step segment of the long wrap from $x_* = w(0, -1)$ follows the direction
word $2, 4^{m-1}, 0, 4^{m-1}$, passes through $0 \in A_m$ at step $m$, reaches $E(1, 0)$ at step
$2m$, and avoids the return section $\Sigma$ for all $1 \le t \le 2m$. -/
theorem long_wrap_initial (m : ℕ) (hm : 5 ≤ m) :
    ((normalizedReturnG m)^[2 * m]) (sectionPoint m 0 (-1)) = eState m 1 0 ∧
    ∀ t : ℕ, 0 < t → t ≤ 2 * m →
      ¬ inSectionSigma (((normalizedReturnG m)^[t]) (sectionPoint m 0 (-1))) := by
  have hm1 : 1 ≤ m := by omega
  have h1ne0 : (1 : ZMod m) ≠ 0 := by
    simpa using natCast_ne_zero_of_pos_lt (m := m) (k := 1) (by omega) (by omega)
  let x₀ : RootFlat m := sectionPoint m 0 (-1)
  let x₁ : RootFlat m := mkRootFlat (-3) 0 0 1 2 (by ring)
  let x₂ : RootFlat m := mkRootFlat (-2) 0 0 1 1 (by ring)
  have hstep1 : normalizedReturnG m x₀ = x₁ := by
    have hp : selectorP (zeroSet x₀) = 2 := by
      have hs : inSectionSigma x₀ := by
        rw [inSectionSigma_sectionPoint_iff]
        simpa using neg_ne_zero.mpr h1ne0
      exact (selectorP_zeroSet_eq_two_iff x₀).mpr ((inSectionSigma_iff x₀).mp hs)
    rw [normalizedReturnG_of_selectorP_eq_two hp, mkRootFlat_eq_iff]
    refine ⟨by simp [x₀], by simp [x₀], by simp [x₀], by simp [x₀], by simp [x₀]; ring⟩
  have hseg1 : (normalizedReturnG m)^[1] x₀ = x₁ ∧
      ∀ t, 0 < t → t ≤ 1 → ¬ inSectionSigma (((normalizedReturnG m)^[t]) x₀) :=
    iterate_single_le hstep1 (not_inSectionSigma_of_coord_three_ne_zero h1ne0)
  have hflight1_w3 : ∀ j < m - 1, x₁.1 3 + (j : ZMod m) ≠ 0 := by
    intro j hj
    have hcast : (1 : ZMod m) + (j : ZMod m) = ((1 + j : ℕ) : ZMod m) := by simp
    change (1 : ZMod m) + (j : ZMod m) ≠ 0
    rw [hcast]
    exact natCast_ne_zero_of_pos_lt (by omega) (by omega)
  have hseg2 : (normalizedReturnG m)^[m - 1] x₁ = (0 : RootFlat m) ∧
      ∀ t, 0 < t → t ≤ m - 1 → ¬ inSectionSigma (((normalizedReturnG m)^[t]) x₁) := by
    refine ⟨?_, ?_⟩
    · rw [iterate_normalizedReturnG_p4_of_w1_w2_eq_zero x₁ rfl rfl (m - 1) hflight1_w3]
      have hm_sub : ((m - 1 : ℕ) : ZMod m) = -1 := by simpa using natCast_sub_eq_neg hm1
      apply Subtype.ext
      apply vertex_ext
      · simp only [x₁, hm_sub, mkRootFlat_coe, mkVertex_zero, AddSubgroup.coe_zero, Pi.zero_apply]
        ring
      · simp only [x₁, mkRootFlat_coe, mkVertex_one, AddSubgroup.coe_zero, Pi.zero_apply]
      · simp only [x₁, mkRootFlat_coe, mkVertex_two, AddSubgroup.coe_zero, Pi.zero_apply]
      · simp only [x₁, hm_sub, mkRootFlat_coe, mkVertex_three, AddSubgroup.coe_zero, Pi.zero_apply]
        ring
      · simp only [x₁, hm_sub, mkRootFlat_coe, mkVertex_four, AddSubgroup.coe_zero, Pi.zero_apply]
        ring
    · intro t ht0 htle
      rw [iterate_normalizedReturnG_p4_of_w1_w2_eq_zero x₁ rfl rfl t
        (fun j hj ↦ hflight1_w3 j (by omega))]
      by_cases htlt : t < m - 1
      · apply not_inSectionSigma_of_coord_three_ne_zero
        change (1 : ZMod m) + (t : ZMod m) ≠ 0
        rw [show (1 : ZMod m) + (t : ZMod m) = ((1 + t : ℕ) : ZMod m) by simp]
        exact natCast_ne_zero_of_pos_lt (by omega) (by omega)
      · have ht_eq : t = m - 1 := by omega
        subst ht_eq
        apply not_inSectionSigma_of_coord_four_eq_zero
        have hm_sub : ((m - 1 : ℕ) : ZMod m) = -1 := by simpa using natCast_sub_eq_neg hm1
        change (2 : ZMod m) + 2 * ((m - 1 : ℕ) : ZMod m) = 0
        rw [hm_sub]
        ring
  have hstep3 : normalizedReturnG m (0 : RootFlat m) = x₂ := by
    rw [normalizedReturnG_of_selectorP_eq_zero (selectorP_zeroSet_zero m), mkRootFlat_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp
  have hseg3 : (normalizedReturnG m)^[1] (0 : RootFlat m) = x₂ ∧
      ∀ t, 0 < t → t ≤ 1 → ¬ inSectionSigma (((normalizedReturnG m)^[t]) (0 : RootFlat m)) :=
    iterate_single_le hstep3 (not_inSectionSigma_of_coord_three_ne_zero h1ne0)
  have hflight2_w3 : ∀ j < m - 1, x₂.1 3 + (j : ZMod m) ≠ 0 := by
    intro j hj
    change (1 : ZMod m) + (j : ZMod m) ≠ 0
    rw [show (1 : ZMod m) + (j : ZMod m) = ((1 + j : ℕ) : ZMod m) by simp]
    exact natCast_ne_zero_of_pos_lt (by omega) (by omega)
  have hseg4 : (normalizedReturnG m)^[m - 1] x₂ = eState m 1 0 ∧
      ∀ t, 0 < t → t ≤ m - 1 → ¬ inSectionSigma (((normalizedReturnG m)^[t]) x₂) := by
    refine ⟨?_, ?_⟩
    · rw [iterate_normalizedReturnG_p4_of_w1_w2_eq_zero x₂ rfl rfl (m - 1) hflight2_w3,
        eq_eState_iff]
      have hm_sub : ((m - 1 : ℕ) : ZMod m) = -1 := by simpa using natCast_sub_eq_neg hm1
      refine ⟨?_, rfl, rfl, ?_, ?_⟩ <;>
        (simp only [x₂, hm_sub, mkRootFlat_coe, mkVertex_zero, mkVertex_three, mkVertex_four]; ring)
    · intro t ht0 htle
      rw [iterate_normalizedReturnG_p4_of_w1_w2_eq_zero x₂ rfl rfl t
        (fun j hj ↦ hflight2_w3 j (by omega))]
      by_cases htlt : t < m - 1
      · apply not_inSectionSigma_of_coord_three_ne_zero
        change (1 : ZMod m) + (t : ZMod m) ≠ 0
        rw [show (1 : ZMod m) + (t : ZMod m) = ((1 + t : ℕ) : ZMod m) by simp]
        exact natCast_ne_zero_of_pos_lt (by omega) (by omega)
      · have ht_eq : t = m - 1 := by omega
        subst ht_eq
        apply not_inSectionSigma_of_coord_zero_ne_zero
        have hm_sub : ((m - 1 : ℕ) : ZMod m) = -1 := by simpa using natCast_sub_eq_neg hm1
        change (-2 : ZMod m) - 3 * ((m - 1 : ℕ) : ZMod m) ≠ 0
        rw [hm_sub, show (-2 : ZMod m) - 3 * (-1) = 1 by ring]
        exact h1ne0
  have hcomp := iterate_compose_le (iterate_compose_le hseg1 hseg2) (iterate_compose_le hseg3 hseg4)
  have hlen : 1 + (m - 1) + (1 + (m - 1)) = 2 * m := by omega
  simpa [hlen] using hcomp

/-! ### Transition $(LW_1)$ -/

/-- Transition $(LW_1)$: for $m \ge 5$ and $u \notin \{0, 1\}$, $G^m E(u, -1) = E(u, 0)$ and
the orbit avoids $\Sigma$ at every step $1 \le t \le m$. -/
theorem long_wrap_LW1 (m : ℕ) (hm : 5 ≤ m) (u : ZMod m) (hu : u ≠ 0) (hu1 : u ≠ 1) :
    ((normalizedReturnG m)^[m]) (eState m u (-1)) = eState m u 0 ∧
    ∀ t : ℕ, 0 < t → t ≤ m →
      ¬ inSectionSigma (((normalizedReturnG m)^[t]) (eState m u (-1))) := by
  have hm1 : 1 ≤ m := by omega
  have h1ne0 : (1 : ZMod m) ≠ 0 := by
    simpa using natCast_ne_zero_of_pos_lt (m := m) (k := 1) (by omega) (by omega)
  have huv : u + (-1) ≠ 0 := by
    intro h
    apply hu1
    linear_combination h
  let w₁ : RootFlat m := mkRootFlat (u - 3) 0 0 1 (2 - u) (by ring)
  have hstep1 : normalizedReturnG m (eState m u (-1)) = w₁ := by
    rw [normalizedReturnG_of_selectorP_eq_one (selectorP_eState hu huv), mkRootFlat_eq_iff]
    refine ⟨by simp, by simp, by simp, by simp, by simp; ring⟩
  have hseg1 : (normalizedReturnG m)^[1] (eState m u (-1)) = w₁ ∧
      ∀ t, 0 < t → t ≤ 1 → ¬ inSectionSigma (((normalizedReturnG m)^[t]) (eState m u (-1))) :=
    iterate_single_le hstep1 (not_inSectionSigma_of_coord_three_ne_zero h1ne0)
  have hflight_w3 : ∀ j < m - 1, w₁.1 3 + (j : ZMod m) ≠ 0 := by
    intro j hj
    change (1 : ZMod m) + (j : ZMod m) ≠ 0
    rw [show (1 : ZMod m) + (j : ZMod m) = ((1 + j : ℕ) : ZMod m) by simp]
    exact natCast_ne_zero_of_pos_lt (by omega) (by omega)
  have hseg2 : (normalizedReturnG m)^[m - 1] w₁ = eState m u 0 ∧
      ∀ t, 0 < t → t ≤ m - 1 → ¬ inSectionSigma (((normalizedReturnG m)^[t]) w₁) := by
    refine ⟨?_, ?_⟩
    · rw [iterate_normalizedReturnG_p4_of_w1_w2_eq_zero w₁ rfl rfl (m - 1) hflight_w3,
        eq_eState_iff]
      have hm_sub : ((m - 1 : ℕ) : ZMod m) = -1 := by simpa using natCast_sub_eq_neg hm1
      refine ⟨?_, rfl, rfl, ?_, ?_⟩ <;>
        (simp only [w₁, hm_sub, mkRootFlat_coe, mkVertex_zero, mkVertex_three, mkVertex_four]; ring)
    · intro t ht0 htle
      rw [iterate_normalizedReturnG_p4_of_w1_w2_eq_zero w₁ rfl rfl t
        (fun j hj ↦ hflight_w3 j (by omega))]
      by_cases htlt : t < m - 1
      · apply not_inSectionSigma_of_coord_three_ne_zero
        change (1 : ZMod m) + (t : ZMod m) ≠ 0
        rw [show (1 : ZMod m) + (t : ZMod m) = ((1 + t : ℕ) : ZMod m) by simp]
        exact natCast_ne_zero_of_pos_lt (by omega) (by omega)
      · have ht_eq : t = m - 1 := by omega
        subst ht_eq
        apply not_inSectionSigma_of_coord_zero_ne_zero
        have hm_sub : ((m - 1 : ℕ) : ZMod m) = -1 := by simpa using natCast_sub_eq_neg hm1
        change (u - 3) - 3 * ((m - 1 : ℕ) : ZMod m) ≠ 0
        rw [hm_sub, show u - 3 - 3 * (-1 : ZMod m) = u by ring]
        exact hu
  have hcomp := iterate_compose_le hseg1 hseg2
  have hlen : 1 + (m - 1) = m := by omega
  simpa [hlen] using hcomp

/-! ### Transition $(LW_2)$ -/

/-- Transition $(LW_2)$: for $m \ge 5$ and $u, v \in \mathbb{Z}_m$ with $u \ne 0$,
$u + v \ne 0$, $v + 1 \ne 0$, and $u + v + 1 \ne 0$, $G^{m-1} E(u, v) = E(u, v + 1)$ and the
orbit avoids $\Sigma$ at every step $1 \le t \le m - 1$. -/
theorem long_wrap_LW2 (m : ℕ) (hm : 5 ≤ m) (u v : ZMod m)
    (hu : u ≠ 0) (huv : u + v ≠ 0) (hv1 : v + 1 ≠ 0) (huv1 : u + v + 1 ≠ 0) :
    ((normalizedReturnG m)^[m - 1]) (eState m u v) = eState m u (v + 1) ∧
    ∀ t : ℕ, 0 < t → t ≤ m - 1 →
      ¬ inSectionSigma (((normalizedReturnG m)^[t]) (eState m u v)) := by
  have : NeZero m := ⟨by omega⟩
  have h1ne0 : (1 : ZMod m) ≠ 0 := by
    simpa using natCast_ne_zero_of_pos_lt (m := m) (k := 1) (by omega) (by omega)
  let r : ℕ := (u + v - 1).val
  have hr_cast : (r : ZMod m) = u + v - 1 := ZMod.natCast_zmod_val (u + v - 1)
  have hr_lt : r < m := ZMod.val_lt (u + v - 1)
  have hr_ne_m1 : r ≠ m - 1 := by
    intro h
    apply huv
    have hcast : ((m - 1 : ℕ) : ZMod m) = -1 := by
      simpa using natCast_sub_eq_neg (m := m) (a := 1) (by omega)
    have heq : u + v - 1 = -1 := by rw [← hr_cast, h, hcast]
    linear_combination heq
  have hr_ne_m2 : r ≠ m - 2 := by
    intro h
    apply huv1
    have hcast : ((m - 2 : ℕ) : ZMod m) = -2 := by
      simpa using natCast_sub_eq_neg (m := m) (a := 2) (by omega)
    have heq : u + v - 1 = -2 := by rw [← hr_cast, h, hcast]
    linear_combination heq
  have hr_le : r ≤ m - 3 := by omega
  let w₁ : RootFlat m := mkRootFlat (u - 3) (v + 1) 0 1 (1 - u - v) (by ring)
  let w₂ : RootFlat m := mkRootFlat (u - 3 - 2 * (r : ZMod m)) (v + 1) 0 (1 + (r : ZMod m)) 0
    (by linear_combination -hr_cast)
  let w₃ : RootFlat m := mkRootFlat (u - 6 - 2 * (r : ZMod m)) (v + 1) 0 (3 + (r : ZMod m)) 1
    (by linear_combination -hr_cast)
  have hstep1 : normalizedReturnG m (eState m u v) = w₁ := by
    rw [normalizedReturnG_of_selectorP_eq_one (selectorP_eState hu huv), mkRootFlat_eq_iff]
    refine ⟨by simp, by simp, by simp, by simp, by simp; ring⟩
  have hseg1 : (normalizedReturnG m)^[1] (eState m u v) = w₁ ∧
      ∀ t, 0 < t → t ≤ 1 → ¬ inSectionSigma (((normalizedReturnG m)^[t]) (eState m u v)) :=
    iterate_single_le hstep1 (not_inSectionSigma_of_coord_three_ne_zero h1ne0)
  have hfl1_w3 : ∀ j < r, w₁.1 3 + (j : ZMod m) ≠ 0 := by
    intro j hj
    change (1 : ZMod m) + (j : ZMod m) ≠ 0
    rw [show (1 : ZMod m) + (j : ZMod m) = ((1 + j : ℕ) : ZMod m) by simp]
    exact natCast_ne_zero_of_pos_lt (by omega) (by omega)
  have hfl1_w4 : ∀ j < r, w₁.1 4 + (j : ZMod m) ≠ 0 := by
    intro j hj h0
    change (1 - u - v) + (j : ZMod m) = 0 at h0
    have hjeq : (j : ZMod m) = (r : ZMod m) := by linear_combination h0 - hr_cast
    have hsub : ((r - j : ℕ) : ZMod m) = 0 := by
      rw [Nat.cast_sub (by omega), hjeq, sub_self]
    exact natCast_ne_zero_of_pos_lt (m := m) (k := r - j) (by omega) (by omega) hsub
  have hseg2 : (normalizedReturnG m)^[r] w₁ = w₂ ∧
      ∀ t, 0 < t → t ≤ r → ¬ inSectionSigma (((normalizedReturnG m)^[t]) w₁) := by
    refine ⟨?_, ?_⟩
    · rw [iterate_normalizedReturnG_p0_of_w1_ne_zero_w2_eq_zero w₁ hv1 rfl r hfl1_w3 hfl1_w4,
        mkRootFlat_eq_iff]
      refine ⟨rfl, rfl, rfl, rfl, ?_⟩
      change (1 - u - v) + (r : ZMod m) = 0
      linear_combination hr_cast
    · intro t ht0 htle
      rw [iterate_normalizedReturnG_p0_of_w1_ne_zero_w2_eq_zero w₁ hv1 rfl t
        (fun j hj ↦ hfl1_w3 j (by omega)) (fun j hj ↦ hfl1_w4 j (by omega))]
      apply not_inSectionSigma_of_coord_three_ne_zero
      change (1 : ZMod m) + (t : ZMod m) ≠ 0
      rw [show (1 : ZMod m) + (t : ZMod m) = ((1 + t : ℕ) : ZMod m) by simp]
      exact natCast_ne_zero_of_pos_lt (by omega) (by omega)
  have hw2_w3 : w₂.1 3 ≠ 0 := by
    change (1 : ZMod m) + (r : ZMod m) ≠ 0
    rw [show (1 : ZMod m) + (r : ZMod m) = ((1 + r : ℕ) : ZMod m) by simp]
    exact natCast_ne_zero_of_pos_lt (by omega) (by omega)
  have hstep3 : normalizedReturnG m w₂ = w₃ := by
    have hp : selectorP (zeroSet w₂) = 3 :=
      selectorP_zeroSet_eq_three_of_w1_w3_ne_zero_w2_w4_eq_zero hv1 rfl hw2_w3 rfl
    rw [normalizedReturnG_of_selectorP_eq_three hp, mkRootFlat_eq_iff]
    dsimp only [w₂]
    simp only [mkRootFlat_coe, mkVertex_zero, mkVertex_one, mkVertex_two, mkVertex_three,
      mkVertex_four]
    refine ⟨by ring, trivial, trivial, by ring, by ring⟩
  have hw3_not_sig : ¬ inSectionSigma w₃ := by
    by_cases hrm3 : r < m - 3
    · apply not_inSectionSigma_of_coord_three_ne_zero
      change (3 : ZMod m) + (r : ZMod m) ≠ 0
      rw [show (3 : ZMod m) + (r : ZMod m) = ((3 + r : ℕ) : ZMod m) by simp]
      exact natCast_ne_zero_of_pos_lt (by omega) (by omega)
    · have hreq : r = m - 3 := by omega
      apply not_inSectionSigma_of_coord_zero_ne_zero
      have hcast : ((m - 3 : ℕ) : ZMod m) = -3 := by
        simpa using natCast_sub_eq_neg (m := m) (a := 3) (by omega)
      change u - 6 - 2 * (r : ZMod m) ≠ 0
      rw [hreq, hcast, show u - 6 - 2 * (-3 : ZMod m) = u by ring]
      exact hu
  have hseg3 : (normalizedReturnG m)^[1] w₂ = w₃ ∧
      ∀ t, 0 < t → t ≤ 1 → ¬ inSectionSigma (((normalizedReturnG m)^[t]) w₂) :=
    iterate_single_le hstep3 hw3_not_sig
  let s : ℕ := m - 3 - r
  have hs_cast : (s : ZMod m) = -3 - (r : ZMod m) := by
    have hadd : ((r + s : ℕ) : ZMod m) = ((m - 3 : ℕ) : ZMod m) := by
      congr 1
      omega
    have hm3 : ((m - 3 : ℕ) : ZMod m) = -3 := by
      simpa using natCast_sub_eq_neg (m := m) (a := 3) (by omega)
    rw [Nat.cast_add, hm3] at hadd
    linear_combination hadd
  have hfl2_w3 : ∀ j < s, w₃.1 3 + (j : ZMod m) ≠ 0 := by
    intro j hj
    change (3 : ZMod m) + (r : ZMod m) + (j : ZMod m) ≠ 0
    rw [show (3 : ZMod m) + (r : ZMod m) + (j : ZMod m) = ((3 + r + j : ℕ) : ZMod m) by simp]
    exact natCast_ne_zero_of_pos_lt (by omega) (by omega)
  have hfl2_w4 : ∀ j < s, w₃.1 4 + (j : ZMod m) ≠ 0 := by
    intro j hj
    change (1 : ZMod m) + (j : ZMod m) ≠ 0
    rw [show (1 : ZMod m) + (j : ZMod m) = ((1 + j : ℕ) : ZMod m) by simp]
    exact natCast_ne_zero_of_pos_lt (by omega) (by omega)
  have hseg4 : (normalizedReturnG m)^[s] w₃ = eState m u (v + 1) ∧
      ∀ t, 0 < t → t ≤ s → ¬ inSectionSigma (((normalizedReturnG m)^[t]) w₃) := by
    refine ⟨?_, ?_⟩
    · rw [iterate_normalizedReturnG_p0_of_w1_ne_zero_w2_eq_zero w₃ hv1 rfl s hfl2_w3 hfl2_w4,
        eq_eState_iff]
      refine ⟨?_, rfl, rfl, ?_, ?_⟩
      · change u - 6 - 2 * (r : ZMod m) - 2 * (s : ZMod m) = u
        linear_combination -2 * hs_cast
      · change (3 : ZMod m) + (r : ZMod m) + (s : ZMod m) = 0
        linear_combination hs_cast
      · change (1 : ZMod m) + (s : ZMod m) = -u - (v + 1)
        linear_combination hs_cast - hr_cast
    · intro t ht0 htle
      rw [iterate_normalizedReturnG_p0_of_w1_ne_zero_w2_eq_zero w₃ hv1 rfl t
        (fun j hj ↦ hfl2_w3 j (by omega)) (fun j hj ↦ hfl2_w4 j (by omega))]
      by_cases htlt : t < s
      · apply not_inSectionSigma_of_coord_three_ne_zero
        change (3 : ZMod m) + (r : ZMod m) + (t : ZMod m) ≠ 0
        rw [show (3 : ZMod m) + (r : ZMod m) + (t : ZMod m) = ((3 + r + t : ℕ) : ZMod m) by simp]
        exact natCast_ne_zero_of_pos_lt (by omega) (by omega)
      · have ht_eq : t = s := by omega
        subst ht_eq
        apply not_inSectionSigma_of_coord_zero_ne_zero
        change u - 6 - 2 * (r : ZMod m) - 2 * (s : ZMod m) ≠ 0
        rw [show u - 6 - 2 * (r : ZMod m) - 2 * (s : ZMod m) = u by linear_combination -2 * hs_cast]
        exact hu
  have hcomp := iterate_compose_le (iterate_compose_le hseg1 hseg2) (iterate_compose_le hseg3 hseg4)
  have hlen : 1 + r + (1 + s) = m - 1 := by omega
  simpa [hlen] using hcomp

/-! ### Transition $(LW_3)$ -/

/-- Transition $(LW_3)$: for $m \ge 5$ and $u \ne 0$, $G^{3m-2} E(u, -u - 1)$ equals
$w(1, 0)$ when $u = -1$ and $E(u + 1, -u)$ when $u \ne -1$, and the orbit avoids $\Sigma$ at
every intermediate step $0 < t < 3m - 2$. -/
theorem long_wrap_LW3 (m : ℕ) (hm : 5 ≤ m) (u : ZMod m) (hu : u ≠ 0) :
    ((normalizedReturnG m)^[3 * m - 2]) (eState m u (-u - 1)) =
      (if u = -1 then sectionPoint m 1 0 else eState m (u + 1) (-u)) ∧
    ∀ t : ℕ, 0 < t → t < 3 * m - 2 →
      ¬ inSectionSigma (((normalizedReturnG m)^[t]) (eState m u (-u - 1))) := by
  have h1ne0 : (1 : ZMod m) ≠ 0 := by
    simpa using natCast_ne_zero_of_pos_lt (m := m) (k := 1) (by omega) (by omega)
  have h2ne0 : (2 : ZMod m) ≠ 0 := by
    simpa using natCast_ne_zero_of_pos_lt (m := m) (k := 2) (by omega) (by omega)
  have hm1_cast : ((m - 1 : ℕ) : ZMod m) = -1 := by
    simpa using natCast_sub_eq_neg (m := m) (a := 1) (by omega)
  have hm2_cast : ((m - 2 : ℕ) : ZMod m) = -2 := by
    simpa using natCast_sub_eq_neg (m := m) (a := 2) (by omega)
  have hnegu : -u ≠ 0 := neg_ne_zero.mpr hu
  have huv : u + (-u - 1) ≠ 0 := by
    simpa [show u + (-u - 1) = (-1 : ZMod m) by ring] using neg_ne_zero.mpr h1ne0
  let w₁ : RootFlat m := mkRootFlat (u - 3) (-u) 0 1 2 (by ring)
  let w₂ : RootFlat m := mkRootFlat (u + 1) (-u) 0 (-1) 0 (by ring)
  let w₃ : RootFlat m := mkRootFlat (u - 2) (-u) 0 1 1 (by ring)
  let w₄ : RootFlat m := mkRootFlat u (-u) 0 0 0 (by ring)
  let w₅ : RootFlat m := mkRootFlat (u - 3) (-u) 0 2 1 (by ring)
  let target : RootFlat m := if u = -1 then sectionPoint m 1 0 else eState m (u + 1) (-u)
  have hstep1 : normalizedReturnG m (eState m u (-u - 1)) = w₁ := by
    rw [normalizedReturnG_of_selectorP_eq_one (selectorP_eState hu huv), mkRootFlat_eq_iff]
    refine ⟨by simp, by simp, by simp, by simp, by simp; ring⟩
  have hseg1 : (normalizedReturnG m)^[1] (eState m u (-u - 1)) = w₁ ∧
      ∀ t, 0 < t → t ≤ 1 → ¬ inSectionSigma (((normalizedReturnG m)^[t]) (eState m u (-u - 1))) :=
    iterate_single_le hstep1 (not_inSectionSigma_of_coord_three_ne_zero h1ne0)
  -- Phase A: Flight Lemma C for `m - 2` steps from `w₁` to `w₂`.
  have hA_w3 : ∀ j < m - 2, w₁.1 3 + (j : ZMod m) ≠ 0 := by
    intro j hj
    change (1 : ZMod m) + (j : ZMod m) ≠ 0
    rw [show (1 : ZMod m) + (j : ZMod m) = ((1 + j : ℕ) : ZMod m) by simp]
    exact natCast_ne_zero_of_pos_lt (by omega) (by omega)
  have hA_w4 : ∀ j < m - 2, w₁.1 4 + (j : ZMod m) ≠ 0 := by
    intro j hj
    change (2 : ZMod m) + (j : ZMod m) ≠ 0
    rw [show (2 : ZMod m) + (j : ZMod m) = ((2 + j : ℕ) : ZMod m) by simp]
    exact natCast_ne_zero_of_pos_lt (by omega) (by omega)
  have hsegA : (normalizedReturnG m)^[m - 2] w₁ = w₂ ∧
      ∀ t, 0 < t → t ≤ m - 2 → ¬ inSectionSigma (((normalizedReturnG m)^[t]) w₁) := by
    refine ⟨?_, ?_⟩
    · rw [iterate_normalizedReturnG_p0_of_w1_ne_zero_w2_eq_zero w₁ hnegu rfl (m - 2) hA_w3 hA_w4,
        mkRootFlat_eq_iff]
      dsimp only [w₁]
      simp only [mkRootFlat_coe, mkVertex_zero, mkVertex_one, mkVertex_three,
        mkVertex_four, hm2_cast]
      refine ⟨by ring, trivial, trivial, by ring, by ring⟩
    · intro t ht0 htle
      rw [iterate_normalizedReturnG_p0_of_w1_ne_zero_w2_eq_zero w₁ hnegu rfl t
        (fun j hj ↦ hA_w3 j (by omega)) (fun j hj ↦ hA_w4 j (by omega))]
      apply not_inSectionSigma_of_coord_three_ne_zero
      change (1 : ZMod m) + (t : ZMod m) ≠ 0
      rw [show (1 : ZMod m) + (t : ZMod m) = ((1 + t : ℕ) : ZMod m) by simp]
      exact natCast_ne_zero_of_pos_lt (by omega) (by omega)
  -- Phase B: 1 step (`p = 3`, Rule 4) from `w₂` to `w₃`.
  have hstepB : normalizedReturnG m w₂ = w₃ := by
    have hp : selectorP (zeroSet w₂) = 3 :=
      selectorP_zeroSet_eq_three_of_w1_w3_ne_zero_w2_w4_eq_zero hnegu rfl
        (neg_ne_zero.mpr h1ne0) rfl
    rw [normalizedReturnG_of_selectorP_eq_three hp, mkRootFlat_eq_iff]
    dsimp only [w₂]
    simp only [mkRootFlat_coe, mkVertex_zero, mkVertex_one, mkVertex_two, mkVertex_three,
      mkVertex_four]
    refine ⟨by ring, trivial, trivial, by ring, by ring⟩
  have hsegB : (normalizedReturnG m)^[1] w₂ = w₃ ∧
      ∀ t, 0 < t → t ≤ 1 → ¬ inSectionSigma (((normalizedReturnG m)^[t]) w₂) :=
    iterate_single_le hstepB (not_inSectionSigma_of_coord_three_ne_zero h1ne0)
  -- Phase C: Flight Lemma C for `m - 1` steps from `w₃` to `w₄`.
  have hC_w34 : ∀ j < m - 1, (1 : ZMod m) + (j : ZMod m) ≠ 0 := by
    intro j hj
    rw [show (1 : ZMod m) + (j : ZMod m) = ((1 + j : ℕ) : ZMod m) by simp]
    exact natCast_ne_zero_of_pos_lt (by omega) (by omega)
  have hsegC : (normalizedReturnG m)^[m - 1] w₃ = w₄ ∧
      ∀ t, 0 < t → t ≤ m - 1 → ¬ inSectionSigma (((normalizedReturnG m)^[t]) w₃) := by
    refine ⟨?_, ?_⟩
    · rw [iterate_normalizedReturnG_p0_of_w1_ne_zero_w2_eq_zero w₃ hnegu rfl (m - 1) hC_w34 hC_w34,
        mkRootFlat_eq_iff]
      dsimp only [w₃]
      simp only [mkRootFlat_coe, mkVertex_zero, mkVertex_one, mkVertex_three,
        mkVertex_four, hm1_cast]
      refine ⟨by ring, trivial, trivial, by ring, by ring⟩
    · intro t ht0 htle
      rw [iterate_normalizedReturnG_p0_of_w1_ne_zero_w2_eq_zero w₃ hnegu rfl t
        (fun j hj ↦ hC_w34 j (by omega)) (fun j hj ↦ hC_w34 j (by omega))]
      by_cases htlt : t < m - 1
      · apply not_inSectionSigma_of_coord_three_ne_zero
        exact hC_w34 t htlt
      · have ht_eq : t = m - 1 := by omega
        subst ht_eq
        apply not_inSectionSigma_of_coord_four_eq_zero
        change (1 : ZMod m) + ((m - 1 : ℕ) : ZMod m) = 0
        rw [hm1_cast]
        ring
  -- Phase D: 1 step (`p = 3`, Rule 10) from `w₄` to `w₅`.
  have hstepD : normalizedReturnG m w₄ = w₅ := by
    have hp : selectorP (zeroSet w₄) = 3 :=
      selectorP_zeroSet_eq_three_of_w0_w1_ne_zero_w2_w3_w4_eq_zero hu hnegu rfl rfl rfl
    rw [normalizedReturnG_of_selectorP_eq_three hp, mkRootFlat_eq_iff]
    dsimp only [w₄]
    simp only [mkRootFlat_coe, mkVertex_zero, mkVertex_one, mkVertex_two, mkVertex_three,
      mkVertex_four]
    refine ⟨trivial, trivial, trivial, by ring, by ring⟩
  have hsegD : (normalizedReturnG m)^[1] w₄ = w₅ ∧
      ∀ t, 0 < t → t ≤ 1 → ¬ inSectionSigma (((normalizedReturnG m)^[t]) w₄) :=
    iterate_single_le hstepD (not_inSectionSigma_of_coord_three_ne_zero h2ne0)
  -- Phase E: Flight Lemma C for `m - 2` steps from `w₅` to `target`.
  have hE_w3 : ∀ j < m - 2, w₅.1 3 + (j : ZMod m) ≠ 0 := by
    intro j hj
    change (2 : ZMod m) + (j : ZMod m) ≠ 0
    rw [show (2 : ZMod m) + (j : ZMod m) = ((2 + j : ℕ) : ZMod m) by simp]
    exact natCast_ne_zero_of_pos_lt (by omega) (by omega)
  have hE_w4 : ∀ j < m - 2, w₅.1 4 + (j : ZMod m) ≠ 0 := by
    intro j hj
    change (1 : ZMod m) + (j : ZMod m) ≠ 0
    rw [show (1 : ZMod m) + (j : ZMod m) = ((1 + j : ℕ) : ZMod m) by simp]
    exact natCast_ne_zero_of_pos_lt (by omega) (by omega)
  have hsegE : (normalizedReturnG m)^[m - 2] w₅ = target ∧
      ∀ t, 0 < t → t < m - 2 → ¬ inSectionSigma (((normalizedReturnG m)^[t]) w₅) := by
    refine ⟨?_, ?_⟩
    · rw [iterate_normalizedReturnG_p0_of_w1_ne_zero_w2_eq_zero w₅ hnegu rfl (m - 2) hE_w3 hE_w4]
      dsimp only [target]
      split_ifs with hum1
      · rw [eq_sectionPoint_iff]
        simp only [mkRootFlat_coe, mkVertex_zero, mkVertex_one, mkVertex_two, mkVertex_three,
          mkVertex_four]
        dsimp only [w₅]
        simp only [mkRootFlat_coe, mkVertex_zero, mkVertex_one, mkVertex_three,
          mkVertex_four, hm2_cast, hum1]
        refine ⟨by ring, by ring, trivial, by ring, by ring⟩
      · rw [eq_eState_iff]
        simp only [mkRootFlat_coe, mkVertex_zero, mkVertex_one, mkVertex_two, mkVertex_three,
          mkVertex_four]
        dsimp only [w₅]
        simp only [mkRootFlat_coe, mkVertex_zero, mkVertex_one, mkVertex_three,
          mkVertex_four, hm2_cast]
        refine ⟨by ring, trivial, trivial, by ring, by ring⟩
    · intro t ht0 htlt
      rw [iterate_normalizedReturnG_p0_of_w1_ne_zero_w2_eq_zero w₅ hnegu rfl t
        (fun j hj ↦ hE_w3 j (by omega)) (fun j hj ↦ hE_w4 j (by omega))]
      apply not_inSectionSigma_of_coord_three_ne_zero
      exact hE_w3 t htlt
  have hprefix := iterate_compose_le
    (iterate_compose_le (iterate_compose_le hseg1 hsegA) (iterate_compose_le hsegB hsegC)) hsegD
  have hcomp := iterate_compose_lt hprefix hsegE
  have hlen : 1 + (m - 2) + (1 + (m - 1)) + 1 + (m - 2) = 3 * m - 2 := by omega
  simpa [hlen, target] using hcomp

/-! ### Block Composition and the Main Long-Wrap First-Return Lemma -/

private lemma iterate_long_wrap_LW2 (m : ℕ) (hm : 5 ≤ m) (u v₀ : ZMod m) (hu : u ≠ 0) :
    ∀ (d : ℕ),
      (∀ i < d, u + (v₀ + (i : ZMod m)) ≠ 0) →
      (∀ i < d, (v₀ + (i : ZMod m)) + 1 ≠ 0) →
      (∀ i < d, u + (v₀ + (i : ZMod m)) + 1 ≠ 0) →
      ((normalizedReturnG m)^[d * (m - 1)]) (eState m u v₀) = eState m u (v₀ + (d : ZMod m)) ∧
      ∀ t : ℕ, 0 < t → t ≤ d * (m - 1) →
        ¬ inSectionSigma (((normalizedReturnG m)^[t]) (eState m u v₀))
  | 0, _, _, _ => ⟨by simp, fun t ht0 ht1 ↦ by omega⟩
  | d + 1, huv, hv1, huv1 => by
    have ih := iterate_long_wrap_LW2 m hm u v₀ hu d
      (fun i hi ↦ huv i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ hv1 i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ huv1 i (Nat.lt_succ_of_lt hi))
    have hstep := long_wrap_LW2 m hm u (v₀ + (d : ZMod m)) hu
      (huv d (Nat.lt_succ_self d))
      (hv1 d (Nat.lt_succ_self d))
      (huv1 d (Nat.lt_succ_self d))
    have hcomp := iterate_compose_le ih hstep
    have hlen : d * (m - 1) + (m - 1) = (d + 1) * (m - 1) := by ring
    have hv_eq : v₀ + (d : ZMod m) + 1 = v₀ + ((d + 1 : ℕ) : ZMod m) := by
      rw [Nat.cast_add, Nat.cast_one, add_assoc]
    simpa [hlen, hv_eq] using hcomp

private lemma long_wrap_block_one (m : ℕ) (hm : 5 ≤ m) :
    ((normalizedReturnG m)^[(m - 2) * (m - 1) + (3 * m - 2)]) (eState m 1 0) =
      eState m 2 (-1) ∧
    ∀ t : ℕ, 0 < t → t ≤ (m - 2) * (m - 1) + (3 * m - 2) →
      ¬ inSectionSigma (((normalizedReturnG m)^[t]) (eState m 1 0)) := by
  have h1ne0 : (1 : ZMod m) ≠ 0 := by
    simpa using natCast_ne_zero_of_pos_lt (m := m) (k := 1) (by omega) (by omega)
  have h2ne0 : (2 : ZMod m) ≠ 0 := by
    simpa using natCast_ne_zero_of_pos_lt (m := m) (k := 2) (by omega) (by omega)
  have h1nem1 : (1 : ZMod m) ≠ -1 := by
    intro h
    apply h2ne0
    linear_combination h
  have hlw2 := iterate_long_wrap_LW2 m hm 1 0 h1ne0 (m - 2)
    (fun i hi ↦ by
      rw [zero_add, show (1 : ZMod m) + (i : ZMod m) = ((1 + i : ℕ) : ZMod m) by simp]
      exact natCast_ne_zero_of_pos_lt (by omega) (by omega))
    (fun i hi ↦ by
      rw [zero_add, show (i : ZMod m) + 1 = ((i + 1 : ℕ) : ZMod m) by simp]
      exact natCast_ne_zero_of_pos_lt (by omega) (by omega))
    (fun i hi ↦ by
      rw [zero_add, show (1 : ZMod m) + (i : ZMod m) + 1 = ((2 + i : ℕ) : ZMod m) by simp; ring]
      exact natCast_ne_zero_of_pos_lt (by omega) (by omega))
  have hm2_cast : ((m - 2 : ℕ) : ZMod m) = -2 := by
    simpa using natCast_sub_eq_neg (m := m) (a := 2) (by omega)
  have hlw2' : ((normalizedReturnG m)^[(m - 2) * (m - 1)]) (eState m 1 0) =
      eState m 1 (-1 - 1) ∧
      ∀ t, 0 < t → t ≤ (m - 2) * (m - 1) →
        ¬ inSectionSigma (((normalizedReturnG m)^[t]) (eState m 1 0)) := by
    simpa [hm2_cast, show (-2 : ZMod m) = -1 - 1 by ring] using hlw2
  have hlw3_raw := long_wrap_LW3 m hm 1 h1ne0
  have hlw3 : ((normalizedReturnG m)^[3 * m - 2]) (eState m 1 (-1 - 1)) = eState m 2 (-1) ∧
      ∀ t, 0 < t → t ≤ 3 * m - 2 →
        ¬ inSectionSigma (((normalizedReturnG m)^[t]) (eState m 1 (-1 - 1))) := by
    have hend : ((normalizedReturnG m)^[3 * m - 2]) (eState m 1 (-1 - 1)) = eState m 2 (-1) := by
      have h := hlw3_raw.1
      rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h1nem1), show (1 : ZMod m) + 1 = 2 by ring] at h
      exact h
    refine ⟨hend, fun t ht0 htle ↦ ?_⟩
    by_cases htlt : t < 3 * m - 2
    · exact hlw3_raw.2 t ht0 htlt
    · have hteq : t = 3 * m - 2 := by omega
      rw [hteq, hend]
      exact eState_not_inSectionSigma h2ne0
  exact iterate_compose_le hlw2' hlw3

private def blockLen (m : ℕ) : ℕ :=
  (m - 3) * (m - 1) + m + (3 * m - 2)

private lemma long_wrap_block_k_prefix (m k : ℕ) (hm : 5 ≤ m) (hk2 : 2 ≤ k) (hkm : k ≤ m - 1) :
    ((normalizedReturnG m)^[(m - 3) * (m - 1) + m]) (eState m (k : ZMod m) (1 - (k : ZMod m))) =
      eState m (k : ZMod m) (-(k : ZMod m) - 1) ∧
    ∀ t : ℕ, 0 < t → t ≤ (m - 3) * (m - 1) + m →
      ¬ inSectionSigma
        (((normalizedReturnG m)^[t]) (eState m (k : ZMod m) (1 - (k : ZMod m)))) := by
  have hk_ne0 : (k : ZMod m) ≠ 0 := natCast_ne_zero_of_pos_lt (by omega) (by omega)
  have hk_ne1 : (k : ZMod m) ≠ 1 := by
    intro h
    have hsub : ((k - 1 : ℕ) : ZMod m) = 0 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one, h, sub_self]
    exact natCast_ne_zero_of_pos_lt (m := m) (k := k - 1) (by omega) (by omega) hsub
  -- Part 1: `k - 2` steps of `(LW_2)` from `v = 1 - k` to `v = -1`.
  have hpart1_raw := iterate_long_wrap_LW2 m hm (k : ZMod m) (1 - (k : ZMod m)) hk_ne0 (k - 2)
    (fun i hi ↦ by
      have h : (k : ZMod m) + (1 - (k : ZMod m) + (i : ZMod m)) = ((1 + i : ℕ) : ZMod m) := by
        simp; ring
      rw [h]
      exact natCast_ne_zero_of_pos_lt (by omega) (by omega))
    (fun i hi ↦ by
      have h : (1 - (k : ZMod m) + (i : ZMod m)) + 1 = -((k - 2 - i : ℕ) : ZMod m) := by
        have hadd : ((k - 2 - i : ℕ) : ZMod m) + (2 + (i : ZMod m)) = (k : ZMod m) := by
          rw [show (2 : ZMod m) + (i : ZMod m) = ((2 + i : ℕ) : ZMod m) by simp, ← Nat.cast_add]
          congr 1
          omega
        linear_combination hadd
      rw [h, neg_ne_zero]
      exact natCast_ne_zero_of_pos_lt (by omega) (by omega))
    (fun i hi ↦ by
      have h : (k : ZMod m) + (1 - (k : ZMod m) + (i : ZMod m)) + 1 =
          ((2 + i : ℕ) : ZMod m) := by
        simp; ring
      rw [h]
      exact natCast_ne_zero_of_pos_lt (by omega) (by omega))
  have hv1_eq : 1 - (k : ZMod m) + ((k - 2 : ℕ) : ZMod m) = -1 := by
    rw [Nat.cast_sub hk2, Nat.cast_ofNat]
    ring
  have hpart1 : ((normalizedReturnG m)^[(k - 2) * (m - 1)])
      (eState m (k : ZMod m) (1 - (k : ZMod m))) = eState m (k : ZMod m) (-1) ∧
      ∀ t, 0 < t → t ≤ (k - 2) * (m - 1) →
        ¬ inSectionSigma
          (((normalizedReturnG m)^[t]) (eState m (k : ZMod m) (1 - (k : ZMod m)))) := by
    simpa [hv1_eq] using hpart1_raw
  -- Part 2: `(LW_1)` from `v = -1` to `v = 0`.
  have hpart2 := long_wrap_LW1 m hm (k : ZMod m) hk_ne0 hk_ne1
  -- Part 3: `m - 1 - k` steps of `(LW_2)` from `v = 0` to `v = -k - 1`.
  have hpart3_raw := iterate_long_wrap_LW2 m hm (k : ZMod m) 0 hk_ne0 (m - 1 - k)
    (fun i hi ↦ by
      rw [zero_add, ← Nat.cast_add]
      exact natCast_ne_zero_of_pos_lt (by omega) (by omega))
    (fun i hi ↦ by
      rw [zero_add, show (i : ZMod m) + 1 = ((i + 1 : ℕ) : ZMod m) by simp]
      exact natCast_ne_zero_of_pos_lt (by omega) (by omega))
    (fun i hi ↦ by
      rw [zero_add, show (k : ZMod m) + (i : ZMod m) + 1 = ((k + i + 1 : ℕ) : ZMod m) by simp]
      exact natCast_ne_zero_of_pos_lt (by omega) (by omega))
  have hv3_eq : (0 : ZMod m) + ((m - 1 - k : ℕ) : ZMod m) = -(k : ZMod m) - 1 := by
    have hadd : ((m - 1 - k : ℕ) : ZMod m) + ((k + 1 : ℕ) : ZMod m) = 0 := by
      rw [← Nat.cast_add, show m - 1 - k + (k + 1) = m by omega, ZMod.natCast_self]
    rw [Nat.cast_add, Nat.cast_one] at hadd
    linear_combination hadd
  have hpart3 : ((normalizedReturnG m)^[(m - 1 - k) * (m - 1)]) (eState m (k : ZMod m) 0) =
      eState m (k : ZMod m) (-(k : ZMod m) - 1) ∧
      ∀ t, 0 < t → t ≤ (m - 1 - k) * (m - 1) →
        ¬ inSectionSigma (((normalizedReturnG m)^[t]) (eState m (k : ZMod m) 0)) := by
    simpa [hv3_eq] using hpart3_raw
  have hcomp := iterate_compose_le (iterate_compose_le hpart1 hpart2) hpart3
  have hlen : (k - 2) * (m - 1) + m + (m - 1 - k) * (m - 1) = (m - 3) * (m - 1) + m := by
    have hsum : (k - 2) + (m - 1 - k) = m - 3 := by omega
    calc
      (k - 2) * (m - 1) + m + (m - 1 - k) * (m - 1)
          = ((k - 2) + (m - 1 - k)) * (m - 1) + m := by ring
      _ = (m - 3) * (m - 1) + m := by rw [hsum]
  simpa [hlen] using hcomp

private lemma long_wrap_block_k_step (m k : ℕ) (hm : 5 ≤ m) (hk2 : 2 ≤ k) (hkm : k < m - 1) :
    ((normalizedReturnG m)^[blockLen m]) (eState m (k : ZMod m) (1 - (k : ZMod m))) =
      eState m ((k + 1 : ℕ) : ZMod m) (1 - ((k + 1 : ℕ) : ZMod m)) ∧
    ∀ t : ℕ, 0 < t → t ≤ blockLen m →
      ¬ inSectionSigma
        (((normalizedReturnG m)^[t]) (eState m (k : ZMod m) (1 - (k : ZMod m)))) := by
  have hk_ne0 : (k : ZMod m) ≠ 0 := natCast_ne_zero_of_pos_lt (by omega) (by omega)
  have hk1_ne0 : ((k + 1 : ℕ) : ZMod m) ≠ 0 := natCast_ne_zero_of_pos_lt (by omega) (by omega)
  have hk_nem1 : (k : ZMod m) ≠ -1 := by
    intro h
    apply hk1_ne0
    rw [Nat.cast_add, Nat.cast_one, h]
    ring
  have hpre := long_wrap_block_k_prefix m k hm hk2 (by omega)
  have hlw3_raw := long_wrap_LW3 m hm (k : ZMod m) hk_ne0
  have hlw3 : ((normalizedReturnG m)^[3 * m - 2]) (eState m (k : ZMod m) (-(k : ZMod m) - 1)) =
      eState m ((k + 1 : ℕ) : ZMod m) (1 - ((k + 1 : ℕ) : ZMod m)) ∧
      ∀ t, 0 < t → t ≤ 3 * m - 2 →
        ¬ inSectionSigma
          (((normalizedReturnG m)^[t]) (eState m (k : ZMod m) (-(k : ZMod m) - 1))) := by
    have hend : ((normalizedReturnG m)^[3 * m - 2]) (eState m (k : ZMod m) (-(k : ZMod m) - 1)) =
        eState m ((k + 1 : ℕ) : ZMod m) (1 - ((k + 1 : ℕ) : ZMod m)) := by
      have h := hlw3_raw.1
      rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hk_nem1)] at h
      have heq1 : (k : ZMod m) + 1 = ((k + 1 : ℕ) : ZMod m) := by simp
      have heq2 : -(k : ZMod m) = 1 - ((k + 1 : ℕ) : ZMod m) := by
        rw [Nat.cast_add, Nat.cast_one]
        ring
      rw [h, heq1, heq2]
    refine ⟨hend, fun t ht0 htle ↦ ?_⟩
    by_cases htlt : t < 3 * m - 2
    · exact hlw3_raw.2 t ht0 htlt
    · have hteq : t = 3 * m - 2 := by omega
      rw [hteq, hend]
      exact eState_not_inSectionSigma hk1_ne0
  simpa [blockLen] using iterate_compose_le hpre hlw3

private lemma long_wrap_blocks_iter (m : ℕ) (hm : 5 ≤ m) :
    ∀ (d : ℕ), d ≤ m - 3 →
      ((normalizedReturnG m)^[d * blockLen m]) (eState m 2 (-1)) =
        eState m ((2 + d : ℕ) : ZMod m) (1 - ((2 + d : ℕ) : ZMod m)) ∧
      ∀ t : ℕ, 0 < t → t ≤ d * blockLen m →
        ¬ inSectionSigma (((normalizedReturnG m)^[t]) (eState m 2 (-1)))
  | 0, _ => by
    refine ⟨?_, fun t ht0 ht1 ↦ by omega⟩
    simp only [Nat.zero_mul, Function.iterate_zero_apply, Nat.add_zero, Nat.cast_ofNat]
    congr 1
    ring
  | d + 1, hd => by
    have ih := long_wrap_blocks_iter m hm d (by omega)
    have hstep := long_wrap_block_k_step m (2 + d) hm (by omega) (by omega)
    have hcomp := iterate_compose_le ih hstep
    have hlen : d * blockLen m + blockLen m = (d + 1) * blockLen m := by ring
    have hk : 2 + d + 1 = 2 + (d + 1) := by omega
    simpa [hlen, hk] using hcomp

private lemma long_wrap_block_last (m : ℕ) (hm : 5 ≤ m) :
    ((normalizedReturnG m)^[blockLen m])
      (eState m ((m - 1 : ℕ) : ZMod m) (1 - ((m - 1 : ℕ) : ZMod m))) = sectionPoint m 1 0 ∧
    ∀ t : ℕ, 0 < t → t < blockLen m →
      ¬ inSectionSigma (((normalizedReturnG m)^[t])
        (eState m ((m - 1 : ℕ) : ZMod m) (1 - ((m - 1 : ℕ) : ZMod m)))) := by
  have hm1_cast : ((m - 1 : ℕ) : ZMod m) = -1 := by
    simpa using natCast_sub_eq_neg (m := m) (a := 1) (by omega)
  have hm1_ne0 : ((m - 1 : ℕ) : ZMod m) ≠ 0 := natCast_ne_zero_of_pos_lt (by omega) (by omega)
  have hpre := long_wrap_block_k_prefix m (m - 1) hm (by omega) le_rfl
  have hlw3_raw := long_wrap_LW3 m hm ((m - 1 : ℕ) : ZMod m) hm1_ne0
  have hlw3 : ((normalizedReturnG m)^[3 * m - 2])
      (eState m ((m - 1 : ℕ) : ZMod m) (-((m - 1 : ℕ) : ZMod m) - 1)) = sectionPoint m 1 0 ∧
      ∀ t, 0 < t → t < 3 * m - 2 →
        ¬ inSectionSigma (((normalizedReturnG m)^[t])
          (eState m ((m - 1 : ℕ) : ZMod m) (-((m - 1 : ℕ) : ZMod m) - 1))) := by
    simpa [hm1_cast] using hlw3_raw
  simpa [blockLen] using iterate_compose_lt hpre hlw3

private lemma long_wrap_total_length_eq (m : ℕ) (hm : 5 ≤ m) :
    2 * m + ((m - 2) * (m - 1) + (3 * m - 2)) + (m - 3) * blockLen m + blockLen m =
      m ^ 3 - (m - 1) * (m - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  dsimp only [blockLen]
  have h1 : 5 + k - 1 = k + 4 := by omega
  have h2 : 5 + k - 2 = k + 3 := by omega
  have h3 : 5 + k - 3 = k + 2 := by omega
  have h4 : 3 * (5 + k) - 2 = 3 * k + 13 := by omega
  rw [h1, h2, h3, h4]
  have hsub : (5 + k) ^ 3 - (k + 4) * (k + 3) =
      (k + 4) * (k + 3) + (k ^ 3 + 14 * k ^ 2 + 68 * k + 113) - (k + 4) * (k + 3) := by
    congr 1
    ring
  rw [hsub, Nat.add_sub_cancel_left]
  ring

/-- Long wrap skeleton: for every $m \ge 5$, the first return of $x_* = w(0, -1) \in \Sigma$
to the return section $\Sigma$ under the normalized return map $G$ is $w(1, 0)$, occurring at
step $\ell(0, m - 1) = m^3 - (m - 1)(m - 2)$. -/
theorem long_wrap_first_return (m : ℕ) (hm : 5 ≤ m) :
    IsFirstReturnToSigma (sectionPoint m 0 (-1)) (sectionPoint m 1 0)
      (m ^ 3 - (m - 1) * (m - 2)) := by
  have h1ne0 : (1 : ZMod m) ≠ 0 := by
    simpa using natCast_ne_zero_of_pos_lt (m := m) (k := 1) (by omega) (by omega)
  have hinit := long_wrap_initial m hm
  have hblk1 := long_wrap_block_one m hm
  have hblks_raw := long_wrap_blocks_iter m hm (m - 3) le_rfl
  have h2add : 2 + (m - 3) = m - 1 := by omega
  have hblks : ((normalizedReturnG m)^[(m - 3) * blockLen m]) (eState m 2 (-1)) =
      eState m ((m - 1 : ℕ) : ZMod m) (1 - ((m - 1 : ℕ) : ZMod m)) ∧
      ∀ t, 0 < t → t ≤ (m - 3) * blockLen m →
        ¬ inSectionSigma (((normalizedReturnG m)^[t]) (eState m 2 (-1))) := by
    simpa [h2add] using hblks_raw
  have hlast := long_wrap_block_last m hm
  have hfull := iterate_compose_lt
    (iterate_compose_le (iterate_compose_le hinit hblk1) hblks) hlast
  have hlen := long_wrap_total_length_eq m hm
  rw [hlen] at hfull
  have hpos : 0 < m ^ 3 - (m - 1) * (m - 2) := by
    rw [← hlen]
    omega
  have hsig : inSectionSigma (sectionPoint m 1 0) := by
    rw [inSectionSigma_sectionPoint_iff]
    simpa using h1ne0
  rw [isFirstReturnToSigma_iff]
  exact ⟨hpos, hfull.1, hsig, hfull.2⟩

end Papers.arxiv_2604_27140
