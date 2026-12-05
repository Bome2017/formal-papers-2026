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
# Normal-Row Block Recurrence and Short Last-Row Excursions

This module formalizes the normal-row and short last-row first-return analysis from Section 7 of
SangHyun Park, *Hamilton decompositions of the directed 5-torus for odd modulus*
(`arXiv:2604.27140v1`), using standard Lean axioms:

1. **Half-turn parameter and block-recurrence map**:
   - `halfTurn` ($h = (m - 1) / 2$), `thetaMap` ($\Theta(x, z)$), and `thetaYDelta` (the
     $y$-coordinate increment of a normal-row block).
2. **First block from a normal row** (`lem:firstblock`):
   - `first_block_normal_row` and `first_block_normal_row_interior_not_mem_sigma`.
3. **Normal-row block recurrence** (`lem:blockrecurrence`):
   - `normal_row_block_recurrence`, classifying the three branches of $G^m$ on
     $Y = (x, y, B, 0, z) \notin \Sigma$ with $B \ne 0$ and showing no interior step hits $\Sigma$.
4. **Solving the normal-row recurrence** (`lem:normalrowsolved`):
   - `normalRowNextA`, `normalRowReturnTime`, and `normal_row_first_return`.
5. **Short last-row excursions** (`lem:shortlastrow`):
   - `short_last_row_first_return` for $b = -1$ and $a \ne 0, 1$.
-/

public section

namespace Papers.arxiv_2604_27140

open Function

/-! ### Half-Turn Parameter and Block-Recurrence Map $\Theta$ -/

/-- The half-turn parameter $h = (m - 1) / 2$ for odd modulus $m = 2h + 1$. -/
def halfTurn (m : ℕ) : ℕ :=
  (m - 1) / 2

theorem halfTurn_def (m : ℕ) : halfTurn m = (m - 1) / 2 := by rfl

/-- For odd $m$, $2h + 1 = m$. -/
theorem two_mul_halfTurn_add_one {m : ℕ} (hodd : Odd m) :
    2 * halfTurn m + 1 = m := by
  rcases hodd with ⟨k, rfl⟩
  rw [halfTurn_def]
  omega

/-- For $m \ge 5$, the half-turn parameter satisfies $2 \le h$. -/
theorem two_le_halfTurn {m : ℕ} (hm : 5 ≤ m) :
    2 ≤ halfTurn m := by
  rw [halfTurn_def]
  omega

/-- For odd $m$, $2h + 1 = 0$ in $\mathbb{Z}_m$. -/
theorem two_mul_halfTurn_cast_add_one {m : ℕ} (hodd : Odd m) :
    2 * (halfTurn m : ZMod m) + 1 = 0 := by
  have h : ((2 * halfTurn m + 1 : ℕ) : ZMod m) = (m : ZMod m) := by
    rw [two_mul_halfTurn_add_one hodd]
  push_cast at h
  simpa [ZMod.natCast_self] using h

/-- For odd $m$, $h \cdot 2 = -1$ in $\mathbb{Z}_m$. -/
theorem halfTurn_cast_mul_two {m : ℕ} (hodd : Odd m) :
    (halfTurn m : ZMod m) * 2 = -1 := by
  have h := two_mul_halfTurn_cast_add_one hodd
  linear_combination h

/-- The two-coordinate normal-row block recurrence map $\Theta : \mathbb{Z}_m^2 \to \mathbb{Z}_m^2$,
governing the evolution of $(w_0, w_4)$ across each $m$-step block outside $\Sigma$. -/
def thetaMap (m : ℕ) (p : ZMod m × ZMod m) : ZMod m × ZMod m :=
  if p.2 = -1 then (p.1 - 1, 0)
  else if p.1 = 0 ∧ p.2 = 0 then (-1, 0)
  else (p.1 - 2, p.2 + 1)

/-- The $y$-coordinate increment of a normal-row $m$-step block: $0$ when $z = -1$ and $1$
otherwise. -/
def thetaYDelta (m : ℕ) (p : ZMod m × ZMod m) : ZMod m :=
  if p.2 = -1 then 0 else 1

@[simp]
theorem thetaMap_of_snd_eq_neg_one {m : ℕ} (x : ZMod m) :
    thetaMap m (x, -1) = (x - 1, 0) := by
  simp [thetaMap]

theorem thetaMap_zero_zero {m : ℕ} (hm : 5 ≤ m) :
    thetaMap m (0, 0) = (-1, 0) := by
  have hne : (0 : ZMod m) ≠ -1 := by
    intro h
    have h1 : ((1 : ℕ) : ZMod m) = 0 := by push_cast; linear_combination h
    rw [ZMod.natCast_eq_zero_iff] at h1
    have := Nat.le_of_dvd (by omega) h1
    omega
  simp [thetaMap, hne]

theorem thetaMap_generic {m : ℕ} {x z : ZMod m} (hz : z ≠ -1) (h0 : ¬(x = 0 ∧ z = 0)) :
    thetaMap m (x, z) = (x - 2, z + 1) := by
  simp [thetaMap, hz, h0]

@[simp]
theorem thetaYDelta_of_snd_eq_neg_one {m : ℕ} (x : ZMod m) :
    thetaYDelta m (x, -1) = 0 := by
  simp [thetaYDelta]

theorem thetaYDelta_of_snd_ne_neg_one {m : ℕ} {x z : ZMod m} (hz : z ≠ -1) :
    thetaYDelta m (x, z) = 1 := by
  simp [thetaYDelta, hz]

/-- Root-flat sum preservation under one application of `thetaMap` and `thetaYDelta`. -/
theorem thetaMap_sum_eq_zero {m : ℕ} (Y : RootFlat m) (hw3 : Y.1 3 = 0) :
    (thetaMap m (Y.1 0, Y.1 4)).1 + (Y.1 1 + thetaYDelta m (Y.1 0, Y.1 4)) +
      Y.1 2 + 0 + (thetaMap m (Y.1 0, Y.1 4)).2 = 0 := by
  have hsum := Y.sum_coords
  rw [hw3] at hsum
  by_cases hz : Y.1 4 = -1
  · simp only [thetaMap, thetaYDelta, hz, ↓reduceIte]
    rw [hz] at hsum
    linear_combination hsum
  · by_cases h0 : Y.1 0 = 0 ∧ Y.1 4 = 0
    · simp only [thetaMap, thetaYDelta, hz, ↓reduceIte]
      simp only [h0, and_self, ↓reduceIte]
      rw [h0.1, h0.2] at hsum
      linear_combination hsum
    · simp only [thetaMap, thetaYDelta, hz, h0, ↓reduceIte]
      linear_combination hsum

/-! ### Private Modular Arithmetic and Flight Helpers -/

private lemma natCast_ne_zero_of_pos_of_lt {m n : ℕ} (hpos : 0 < n) (hlt : n < m) :
    (n : ZMod m) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  have hle := Nat.le_of_dvd hpos h
  omega

private lemma one_add_natCast_ne_zero {m k : ℕ} (hlt : k + 1 < m) :
    (1 : ZMod m) + (k : ZMod m) ≠ 0 := by
  have hEq : (1 : ZMod m) + (k : ZMod m) = ((1 + k : ℕ) : ZMod m) := by push_cast; ring
  rw [hEq]
  exact natCast_ne_zero_of_pos_of_lt (by omega) (by omega)

private lemma one_add_sub_one_natCast_ne_zero {m t : ℕ} (htpos : 0 < t) (htlt : t < m) :
    (1 : ZMod m) + ((t - 1 : ℕ) : ZMod m) ≠ 0 := by
  have hEq : (1 : ZMod m) + ((t - 1 : ℕ) : ZMod m) = (t : ZMod m) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
  rw [hEq]
  exact natCast_ne_zero_of_pos_of_lt htpos htlt

private lemma m_sub_one_cast_eq_neg_one {m : ℕ} (hm : 5 ≤ m) :
    ((m - 1 : ℕ) : ZMod m) = -1 := by
  have h1 : ((m - 1 + 1 : ℕ) : ZMod m) = 0 := by
    rw [Nat.sub_add_cancel (by omega), ZMod.natCast_self]
  push_cast at h1
  exact eq_neg_of_add_eq_zero_left h1

private lemma val_neg_one_eq {m : ℕ} (hm : 5 ≤ m) :
    ((-1 : ZMod m)).val = m - 1 := by
  have : NeZero m := ⟨by omega⟩
  rw [← m_sub_one_cast_eq_neg_one hm, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private lemma natCast_ne_neg_one_of_lt_sub_one {m j : ℕ} (hm : 5 ≤ m) (hj : j < m - 1) :
    (j : ZMod m) ≠ -1 := by
  have : NeZero m := ⟨by omega⟩
  intro h1
  have h2 := congrArg ZMod.val h1
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), val_neg_one_eq hm] at h2
  omega

private lemma add_natCast_ne_zero_of_lt_val_neg {m : ℕ} [NeZero m] (c : ZMod m) {j : ℕ}
    (hj : j < (-c).val) :
    c + (j : ZMod m) ≠ 0 := by
  intro h
  have h1 : (j : ZMod m) = -c := eq_neg_of_add_eq_zero_right h
  have hlt : j < m := lt_trans hj (ZMod.val_lt (-c))
  have h2 : (-c).val = j := by
    rw [← h1, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  omega

private lemma val_le_sub_two_of_ne_neg_one {m : ℕ} (hm : 5 ≤ m) {z : ZMod m}
    (hz : z ≠ -1) :
    z.val ≤ m - 2 := by
  have : NeZero m := ⟨by omega⟩
  have hlt : z.val < m := ZMod.val_lt z
  have hne : z.val ≠ m - 1 := by
    intro h
    apply hz
    rw [← ZMod.natCast_zmod_val z, h, m_sub_one_cast_eq_neg_one hm]
  omega

private lemma val_pos_of_ne_zero {m : ℕ} [NeZero m] {z : ZMod m} (hz : z ≠ 0) :
    0 < z.val := by
  by_contra h
  have hv : z.val = 0 := by omega
  apply hz
  rw [← ZMod.natCast_zmod_val z, hv, Nat.cast_zero]

private lemma not_inSectionSigma_of_w3_ne_zero {m : ℕ} {w : RootFlat m} (hw3 : w.1 3 ≠ 0) :
    ¬ inSectionSigma w := by
  intro h
  exact hw3 (inSectionSigma_iff w |>.mp h).2.1

private lemma selectorP_sectionPoint_eq_two {m : ℕ} {a b : ZMod m} (hs : a + b ≠ 0) :
    selectorP (zeroSet (sectionPoint m a b)) = 2 := by
  rw [selectorP_zeroSet_eq_two_iff]
  refine ⟨sectionPoint_zero m a b, sectionPoint_three m a b, ?_⟩
  rw [sectionPoint_four]
  have h : -a - b = -(a + b) := by ring
  rw [h, neg_ne_zero]
  exact hs

private lemma mkRootFlat_eq_sectionPoint_iff {m : ℕ} {w₀ w₁ w₂ w₃ w₄ a b : ZMod m}
    {h : w₀ + w₁ + w₂ + w₃ + w₄ = 0} :
    mkRootFlat w₀ w₁ w₂ w₃ w₄ h = sectionPoint m a b ↔
      w₀ = 0 ∧ w₁ = a ∧ w₂ = b ∧ w₃ = 0 ∧ w₄ = -a - b := by
  rw [eq_comm, eq_mkRootFlat_iff]
  simp only [sectionPoint_zero, sectionPoint_one, sectionPoint_two, sectionPoint_three,
    sectionPoint_four]
  exact ⟨fun ⟨h0, h1, h2, h3, h4⟩ ↦ ⟨h0.symm, h1.symm, h2.symm, h3.symm, h4.symm⟩,
    fun ⟨h0, h1, h2, h3, h4⟩ ↦ ⟨h0.symm, h1.symm, h2.symm, h3.symm, h4.symm⟩⟩

private lemma not_inSectionSigma_chain_pos {m : ℕ} {w w₁ : RootFlat m} {n₁ n₂ : ℕ}
    (hstep : ((normalizedReturnG m)^[n₁]) w = w₁)
    (h1 : ∀ t : ℕ, 0 < t → t < n₁ → ¬ inSectionSigma (((normalizedReturnG m)^[t]) w))
    (h2 : ∀ t : ℕ, t < n₂ → ¬ inSectionSigma (((normalizedReturnG m)^[t]) w₁)) :
    ∀ t : ℕ, 0 < t → t < n₁ + n₂ → ¬ inSectionSigma (((normalizedReturnG m)^[t]) w) := by
  intro t htpos htlt
  by_cases hlt : t < n₁
  · exact h1 t htpos hlt
  · have hEq : t = (t - n₁) + n₁ := by omega
    rw [hEq, Function.iterate_add_apply, hstep]
    exact h2 (t - n₁) (by omega)

private lemma not_inSectionSigma_chain_zero {m : ℕ} {w w₁ : RootFlat m} {n₁ n₂ : ℕ}
    (hstep : ((normalizedReturnG m)^[n₁]) w = w₁)
    (h1 : ∀ t : ℕ, t < n₁ → ¬ inSectionSigma (((normalizedReturnG m)^[t]) w))
    (h2 : ∀ t : ℕ, t < n₂ → ¬ inSectionSigma (((normalizedReturnG m)^[t]) w₁)) :
    ∀ t : ℕ, t < n₁ + n₂ → ¬ inSectionSigma (((normalizedReturnG m)^[t]) w) := by
  intro t htlt
  by_cases hlt : t < n₁
  · exact h1 t hlt
  · have hEq : t = (t - n₁) + n₁ := by omega
    rw [hEq, Function.iterate_add_apply, hstep]
    exact h2 (t - n₁) (by omega)

private lemma flightA_from_one_one {m : ℕ} {x y B : ZMod m} (hB : B ≠ 0)
    (hsum : x + y + B + 1 + 1 = 0) {j : ℕ} (hj : j ≤ m - 1) :
    ((normalizedReturnG m)^[j]) (mkRootFlat x y B 1 1 hsum) =
      mkRootFlat (x - 2 * (j : ZMod m)) y B (1 + (j : ZMod m)) (1 + (j : ZMod m))
        (by linear_combination hsum) := by
  have h := iterate_normalizedReturnG_p0_of_w2_ne_zero (mkRootFlat x y B 1 1 hsum) hB j
    (fun k hk ↦ one_add_natCast_ne_zero (by omega))
    (fun k hk ↦ one_add_natCast_ne_zero (by omega))
  simpa using h

/-! ### Lemma `lem:firstblock`: The First Block from a Normal Row -/

private theorem first_block_normal_row_combined {m : ℕ} (hm : 5 ≤ m) (a b : ZMod m)
    (hb : b ≠ -1) (hs : a + b ≠ 0) :
    ((normalizedReturnG m)^[m]) (sectionPoint m a b) =
      mkRootFlat (-2) (a + 1) (b + 1) 0 (-(a + b)) (by ring) ∧
    ∀ t : ℕ, 0 < t → t < m →
      ¬ inSectionSigma (((normalizedReturnG m)^[t]) (sectionPoint m a b)) := by
  have : NeZero m := ⟨by omega⟩
  set s : ZMod m := a + b
  have hs_pos : 1 ≤ s.val := val_pos_of_ne_zero hs
  have hs_lt : s.val < m := ZMod.val_lt s
  have hB : b + 1 ≠ 0 := fun h ↦ hb (eq_neg_of_add_eq_zero_left h)
  have hp0 : selectorP (zeroSet (sectionPoint m a b)) = 2 := selectorP_sectionPoint_eq_two hs
  have hstep1 : normalizedReturnG m (sectionPoint m a b) =
      mkRootFlat (-3) a (b + 1) 1 (1 - s) (by dsimp [s]; ring) := by
    rw [normalizedReturnG_of_selectorP_eq_two hp0, mkRootFlat_eq_iff]
    simp only [sectionPoint_zero, sectionPoint_one, sectionPoint_two, sectionPoint_three,
      sectionPoint_four, s]
    refine ⟨by ring, trivial, trivial, by ring, by ring⟩
  set w₁ := mkRootFlat (-3) a (b + 1) 1 (1 - s) (by dsimp [s]; ring)
  have hneg1 : (-(1 - s)).val = s.val - 1 := by
    have hcast : ((s.val - 1 : ℕ) : ZMod m) = -(1 - s) := by
      rw [Nat.cast_sub hs_pos, Nat.cast_one, ZMod.natCast_zmod_val]; ring
    rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hflight1 : ∀ j ≤ s.val - 1,
      ((normalizedReturnG m)^[j]) w₁ =
        mkRootFlat (-3 - 2 * (j : ZMod m)) a (b + 1) (1 + (j : ZMod m)) (1 - s + (j : ZMod m))
          (by dsimp [s]; ring) := by
    intro j hj
    have h := iterate_normalizedReturnG_p0_of_w2_ne_zero w₁ hB j
      (fun k hk ↦ one_add_natCast_ne_zero (by omega))
      (fun k hk ↦ add_natCast_ne_zero_of_lt_val_neg (1 - s) (by rw [hneg1]; omega))
    simpa [w₁] using h
  have hAtS : ((normalizedReturnG m)^[s.val]) (sectionPoint m a b) =
      mkRootFlat (-1 - 2 * s) a (b + 1) s 0 (by dsimp [s]; ring) := by
    have hiter : ((normalizedReturnG m)^[s.val]) (sectionPoint m a b) =
        ((normalizedReturnG m)^[(s.val - 1) + 1]) (sectionPoint m a b) :=
      congrArg (fun k ↦ ((normalizedReturnG m)^[k]) (sectionPoint m a b)) (by omega)
    rw [hiter, Function.iterate_add_apply, Function.iterate_one, hstep1,
      hflight1 (s.val - 1) le_rfl, mkRootFlat_eq_iff,
      Nat.cast_sub hs_pos, Nat.cast_one, ZMod.natCast_zmod_val]
    exact ⟨by ring, rfl, rfl, by ring, by ring⟩
  set wS := mkRootFlat (-1 - 2 * s) a (b + 1) s 0 (by dsimp [s]; ring)
  have hpS : selectorP (zeroSet wS) = 1 :=
    selectorP_zeroSet_eq_one_of_w2_w3_ne_zero_w4_eq_zero hB hs rfl
  have hstepS : normalizedReturnG m wS =
      mkRootFlat (-4 - 2 * s) (a + 1) (b + 1) (s + 1) 1 (by dsimp [s]; ring) := by
    rw [normalizedReturnG_of_selectorP_eq_one hpS, mkRootFlat_eq_iff]
    dsimp only [wS]
    simp only [mkRootFlat_coe, mkVertex_zero, mkVertex_one, mkVertex_two, mkVertex_three,
      mkVertex_four]
    exact ⟨by ring, trivial, trivial, trivial, by ring⟩
  set w₂ := mkRootFlat (-4 - 2 * s) (a + 1) (b + 1) (s + 1) 1 (by dsimp [s]; ring)
  have hflight2 : ∀ j ≤ m - s.val - 1,
      ((normalizedReturnG m)^[j]) w₂ =
        mkRootFlat (-4 - 2 * s - 2 * (j : ZMod m)) (a + 1) (b + 1)
          (s + 1 + (j : ZMod m)) (1 + (j : ZMod m)) (by dsimp [s]; ring) := by
    intro j hj
    have h := iterate_normalizedReturnG_p0_of_w2_ne_zero w₂ hB j
      (fun k hk ↦ by
        change s + 1 + (k : ZMod m) ≠ 0
        have hEq : s + 1 + (k : ZMod m) = ((s.val + 1 + k : ℕ) : ZMod m) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        rw [hEq]
        exact natCast_ne_zero_of_pos_of_lt (by omega) (by omega))
      (fun k hk ↦ one_add_natCast_ne_zero (by omega))
    simpa [w₂] using h
  refine ⟨?_, ?_⟩
  · have hiter : ((normalizedReturnG m)^[m]) (sectionPoint m a b) =
        ((normalizedReturnG m)^[(m - s.val - 1) + (1 + s.val)]) (sectionPoint m a b) :=
      congrArg (fun k ↦ ((normalizedReturnG m)^[k]) (sectionPoint m a b)) (by omega)
    rw [hiter, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one,
      hAtS, hstepS, hflight2 (m - s.val - 1) le_rfl, mkRootFlat_eq_iff]
    have hcast : ((m - s.val - 1 : ℕ) : ZMod m) = -s - 1 := by
      have h1 : ((m - s.val - 1 + s.val + 1 : ℕ) : ZMod m) = 0 := by
        rw [show m - s.val - 1 + s.val + 1 = m by omega, ZMod.natCast_self]
      push_cast at h1
      rw [ZMod.natCast_zmod_val] at h1
      linear_combination h1
    rw [hcast]
    exact ⟨by ring, rfl, rfl, by ring, by dsimp [s]; ring⟩
  · intro t htpos htlt
    by_cases hle : t ≤ s.val
    · have htEq : t = (t - 1) + 1 := by omega
      rw [htEq, Function.iterate_add_apply, Function.iterate_one, hstep1,
        hflight1 (t - 1) (by omega)]
      exact not_inSectionSigma_of_w3_ne_zero (one_add_sub_one_natCast_ne_zero htpos htlt)
    · have htEq : t = (t - s.val - 1) + (1 + s.val) := by omega
      rw [htEq, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one,
        hAtS, hstepS, hflight2 (t - s.val - 1) (by omega)]
      apply not_inSectionSigma_of_w3_ne_zero
      change s + 1 + ((t - s.val - 1 : ℕ) : ZMod m) ≠ 0
      have hNat : ((s.val + 1 + (t - s.val - 1) : ℕ) : ZMod m) = (t : ZMod m) := by
        rw [show s.val + 1 + (t - s.val - 1) = t by omega]
      push_cast at hNat
      rw [ZMod.natCast_zmod_val] at hNat
      rw [hNat]
      exact natCast_ne_zero_of_pos_of_lt htpos htlt

/-- After one full $m$-step block from a normal-row section point $w(a,b) \in \Sigma$ ($b \ne -1$,
$a + b \ne 0$), $G^m(w(a,b)) = (-2, a + 1, b + 1, 0, -(a + b))$. -/
theorem first_block_normal_row {m : ℕ} (hm : 5 ≤ m) (a b : ZMod m)
    (hb : b ≠ -1) (hs : a + b ≠ 0) :
    ((normalizedReturnG m)^[m]) (sectionPoint m a b) =
      mkRootFlat (-2) (a + 1) (b + 1) 0 (-(a + b)) (by ring) :=
  (first_block_normal_row_combined hm a b hb hs).1

/-- No interior iterate $G^t(w(a,b))$ ($0 < t < m$) during the first normal-row block lies in
$\Sigma$. -/
theorem first_block_normal_row_interior_not_mem_sigma {m : ℕ} (hm : 5 ≤ m) (a b : ZMod m)
    (hb : b ≠ -1) (hs : a + b ≠ 0) :
    ∀ t : ℕ, 0 < t → t < m →
      ¬ inSectionSigma (((normalizedReturnG m)^[t]) (sectionPoint m a b)) :=
  (first_block_normal_row_combined hm a b hb hs).2

/-! ### Lemma `lem:blockrecurrence`: Normal-Row Block Recurrence -/

/-- Normal-row block recurrence: for any state $Y = (x, y, B, 0, z) \notin \Sigma$ with $B \ne 0$,
one full $m$-step block $G^m(Y)$ advances $(x, z)$ by $\Theta(x, z)$, increments $y$ by
`thetaYDelta m (x, z)`, preserves $B$ and $w_3 = 0$, and avoids $\Sigma$ at every interior step
$0 < t < m$. -/
theorem normal_row_block_recurrence {m : ℕ} (hm : 5 ≤ m) (Y : RootFlat m)
    (hB : Y.1 2 ≠ 0) (hw3 : Y.1 3 = 0) (hnotSigma : ¬ inSectionSigma Y) :
    ((normalizedReturnG m)^[m]) Y =
      mkRootFlat (thetaMap m (Y.1 0, Y.1 4)).1
        (Y.1 1 + thetaYDelta m (Y.1 0, Y.1 4))
        (Y.1 2) 0 (thetaMap m (Y.1 0, Y.1 4)).2
        (thetaMap_sum_eq_zero Y hw3) ∧
    ∀ t : ℕ, 0 < t → t < m → ¬ inSectionSigma (((normalizedReturnG m)^[t]) Y) := by
  have : NeZero m := ⟨by omega⟩
  have hsum := Y.sum_coords
  rw [hw3] at hsum
  by_cases hz : Y.1 4 = -1
  · -- Case 1: z = -1 (word 4, 0^{m-1})
    have hz_ne0 : Y.1 4 ≠ 0 := by
      rw [hz]
      intro h
      have h1 : ((1 : ℕ) : ZMod m) = 0 := by push_cast; linear_combination -h
      exact natCast_ne_zero_of_pos_of_lt (by omega) (by omega) h1
    have hx_ne0 : Y.1 0 ≠ 0 := fun hx0 ↦ hnotSigma ((inSectionSigma_iff Y).mpr ⟨hx0, hw3, hz_ne0⟩)
    have hp : selectorP (zeroSet Y) = 4 :=
      selectorP_zeroSet_eq_four_of_w0_w2_ne_zero_w3_eq_zero hx_ne0 hB hw3
    have hsum1 : (Y.1 0 - 3) + Y.1 1 + Y.1 2 + 1 + 1 = 0 := by
      rw [hz] at hsum; linear_combination hsum
    have hstep1 : normalizedReturnG m Y = mkRootFlat (Y.1 0 - 3) (Y.1 1) (Y.1 2) 1 1 hsum1 := by
      rw [normalizedReturnG_of_selectorP_eq_four hp, mkRootFlat_eq_iff]
      exact ⟨rfl, rfl, rfl, by rw [hw3]; ring, by rw [hz]; ring⟩
    refine ⟨?_, ?_⟩
    · have hiter : ((normalizedReturnG m)^[m]) Y = ((normalizedReturnG m)^[(m - 1) + 1]) Y :=
        congrArg (fun k ↦ ((normalizedReturnG m)^[k]) Y) (by omega)
      rw [hiter, Function.iterate_add_apply, Function.iterate_one, hstep1,
        flightA_from_one_one hB hsum1 le_rfl, mkRootFlat_eq_iff, hz,
        thetaMap_of_snd_eq_neg_one, thetaYDelta_of_snd_eq_neg_one, m_sub_one_cast_eq_neg_one hm]
      exact ⟨by ring, by ring, rfl, by ring, by ring⟩
    · intro t htpos htlt
      have htEq : t = (t - 1) + 1 := by omega
      rw [htEq, Function.iterate_add_apply, Function.iterate_one, hstep1,
        flightA_from_one_one hB hsum1 (by omega)]
      exact not_inSectionSigma_of_w3_ne_zero (one_add_sub_one_natCast_ne_zero htpos htlt)
  · by_cases h0 : Y.1 0 = 0 ∧ Y.1 4 = 0
    · -- Case 2: (x, z) = (0, 0) (word 1, 0^{m-1})
      have hp : selectorP (zeroSet Y) = 1 :=
        selectorP_zeroSet_eq_one_of_w0_w3_w4_eq_zero_w2_ne_zero h0.1 hB hw3 h0.2
      have hsum1 : (-3 : ZMod m) + (Y.1 1 + 1) + Y.1 2 + 1 + 1 = 0 := by
        rw [h0.1, h0.2] at hsum; linear_combination hsum
      have hstep1 : normalizedReturnG m Y =
          mkRootFlat (-3) (Y.1 1 + 1) (Y.1 2) 1 1 hsum1 := by
        rw [normalizedReturnG_of_selectorP_eq_one hp, mkRootFlat_eq_iff]
        exact ⟨by rw [h0.1]; ring, rfl, rfl, by rw [hw3]; ring, by rw [h0.2]; ring⟩
      refine ⟨?_, ?_⟩
      · have hiter : ((normalizedReturnG m)^[m]) Y = ((normalizedReturnG m)^[(m - 1) + 1]) Y :=
          congrArg (fun k ↦ ((normalizedReturnG m)^[k]) Y) (by omega)
        rw [hiter, Function.iterate_add_apply, Function.iterate_one, hstep1,
          flightA_from_one_one hB hsum1 le_rfl, mkRootFlat_eq_iff,
          thetaYDelta_of_snd_ne_neg_one hz, h0.1, h0.2, thetaMap_zero_zero hm,
          m_sub_one_cast_eq_neg_one hm]
        exact ⟨by ring, rfl, rfl, by ring, by ring⟩
      · intro t htpos htlt
        have htEq : t = (t - 1) + 1 := by omega
        rw [htEq, Function.iterate_add_apply, Function.iterate_one, hstep1,
          flightA_from_one_one hB hsum1 (by omega)]
        exact not_inSectionSigma_of_w3_ne_zero (one_add_sub_one_natCast_ne_zero htpos htlt)
    · -- Case 3: generic branch (word 4, 0^r, 1, 0^{m-r-2})
      have hx_ne0 : Y.1 0 ≠ 0 := by
        intro hx0
        have hz0 : Y.1 4 = 0 := by
          by_contra hzne
          exact hnotSigma ((inSectionSigma_iff Y).mpr ⟨hx0, hw3, hzne⟩)
        exact h0 ⟨hx0, hz0⟩
      have hp : selectorP (zeroSet Y) = 4 :=
        selectorP_zeroSet_eq_four_of_w0_w2_ne_zero_w3_eq_zero hx_ne0 hB hw3
      have hstep1 : normalizedReturnG m Y =
          mkRootFlat (Y.1 0 - 3) (Y.1 1) (Y.1 2) 1 (Y.1 4 + 2)
            (by linear_combination hsum) := by
        rw [normalizedReturnG_of_selectorP_eq_four hp, mkRootFlat_eq_iff]
        exact ⟨rfl, rfl, rfl, by rw [hw3]; ring, rfl⟩
      set w₁ := mkRootFlat (Y.1 0 - 3) (Y.1 1) (Y.1 2) 1 (Y.1 4 + 2)
        (by linear_combination hsum)
      set r : ℕ := (-(Y.1 4 + 2)).val
      have hr_le : r ≤ m - 2 :=
        val_le_sub_two_of_ne_neg_one hm fun h ↦ hz (by linear_combination -h)
      have hr_cast : (r : ZMod m) = -(Y.1 4 + 2) := ZMod.natCast_zmod_val (-(Y.1 4 + 2))
      have hflight1 : ∀ j ≤ r,
          ((normalizedReturnG m)^[j]) w₁ =
            mkRootFlat (Y.1 0 - 3 - 2 * (j : ZMod m)) (Y.1 1) (Y.1 2)
              (1 + (j : ZMod m)) (Y.1 4 + 2 + (j : ZMod m))
              (by linear_combination hsum) := by
        intro j hj
        have h := iterate_normalizedReturnG_p0_of_w2_ne_zero w₁ hB j
          (fun k hk ↦ one_add_natCast_ne_zero (by omega))
          (fun k hk ↦ add_natCast_ne_zero_of_lt_val_neg (Y.1 4 + 2) (by omega))
        simpa [w₁] using h
      have hAtR : ((normalizedReturnG m)^[r + 1]) Y =
          mkRootFlat (Y.1 0 - 3 - 2 * (r : ZMod m)) (Y.1 1) (Y.1 2) (1 + (r : ZMod m)) 0
            (by rw [hr_cast]; linear_combination hsum) := by
        rw [Function.iterate_add_apply, Function.iterate_one, hstep1, hflight1 r le_rfl,
          mkRootFlat_eq_iff]
        exact ⟨rfl, rfl, rfl, rfl, by rw [hr_cast]; ring⟩
      set wR := mkRootFlat (Y.1 0 - 3 - 2 * (r : ZMod m)) (Y.1 1) (Y.1 2) (1 + (r : ZMod m)) 0
        (by rw [hr_cast]; linear_combination hsum)
      have hwR3 : wR.1 3 ≠ 0 := one_add_natCast_ne_zero (by omega)
      have hpR : selectorP (zeroSet wR) = 1 :=
        selectorP_zeroSet_eq_one_of_w2_w3_ne_zero_w4_eq_zero hB hwR3 rfl
      have hstepR : normalizedReturnG m wR =
          mkRootFlat (Y.1 0 - 6 - 2 * (r : ZMod m)) (Y.1 1 + 1) (Y.1 2) (2 + (r : ZMod m)) 1
            (by rw [hr_cast]; linear_combination hsum) := by
        rw [normalizedReturnG_of_selectorP_eq_one hpR, mkRootFlat_eq_iff]
        dsimp only [wR]
        simp only [mkRootFlat_coe, mkVertex_zero, mkVertex_one, mkVertex_two, mkVertex_three,
          mkVertex_four]
        exact ⟨by ring, trivial, trivial, by ring, by ring⟩
      set w₂ := mkRootFlat (Y.1 0 - 6 - 2 * (r : ZMod m)) (Y.1 1 + 1) (Y.1 2)
        (2 + (r : ZMod m)) 1 (by rw [hr_cast]; linear_combination hsum)
      have hflight2 : ∀ j ≤ m - 2 - r,
          ((normalizedReturnG m)^[j]) w₂ =
            mkRootFlat (Y.1 0 - 6 - 2 * (r : ZMod m) - 2 * (j : ZMod m)) (Y.1 1 + 1) (Y.1 2)
              (2 + (r : ZMod m) + (j : ZMod m)) (1 + (j : ZMod m))
              (by rw [hr_cast]; linear_combination hsum) := by
        intro j hj
        have h := iterate_normalizedReturnG_p0_of_w2_ne_zero w₂ hB j
          (fun k hk ↦ by
            change (2 : ZMod m) + (r : ZMod m) + (k : ZMod m) ≠ 0
            have hEq : (2 : ZMod m) + (r : ZMod m) + (k : ZMod m) =
                ((2 + r + k : ℕ) : ZMod m) := by push_cast; ring
            rw [hEq]
            exact natCast_ne_zero_of_pos_of_lt (by omega) (by omega))
          (fun k hk ↦ one_add_natCast_ne_zero (by omega))
        simpa [w₂] using h
      refine ⟨?_, ?_⟩
      · have hiter : ((normalizedReturnG m)^[m]) Y =
            ((normalizedReturnG m)^[(m - 2 - r) + (1 + (r + 1))]) Y :=
          congrArg (fun k ↦ ((normalizedReturnG m)^[k]) Y) (by omega)
        rw [hiter, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one,
          hAtR, hstepR, hflight2 (m - 2 - r) le_rfl, mkRootFlat_eq_iff,
          thetaMap_generic hz h0, thetaYDelta_of_snd_ne_neg_one hz]
        have hcast : ((m - 2 - r : ℕ) : ZMod m) = -(2 + (r : ZMod m)) := by
          have h1 : ((m - 2 - r + (2 + r) : ℕ) : ZMod m) = 0 := by
            rw [show m - 2 - r + (2 + r) = m by omega, ZMod.natCast_self]
          push_cast at h1
          exact eq_neg_of_add_eq_zero_left h1
        rw [hcast, hr_cast]
        exact ⟨by ring, rfl, rfl, by ring, by ring⟩
      · intro t htpos htlt
        by_cases hle : t ≤ r + 1
        · have htEq : t = (t - 1) + 1 := by omega
          rw [htEq, Function.iterate_add_apply, Function.iterate_one, hstep1,
            hflight1 (t - 1) (by omega)]
          exact not_inSectionSigma_of_w3_ne_zero (one_add_sub_one_natCast_ne_zero htpos htlt)
        · have htEq : t = (t - r - 2) + (1 + (r + 1)) := by omega
          rw [htEq, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one,
            hAtR, hstepR, hflight2 (t - r - 2) (by omega)]
          apply not_inSectionSigma_of_w3_ne_zero
          change (2 : ZMod m) + (r : ZMod m) + ((t - r - 2 : ℕ) : ZMod m) ≠ 0
          have hEq : (2 : ZMod m) + (r : ZMod m) + ((t - r - 2 : ℕ) : ZMod m) = (t : ZMod m) := by
            conv_rhs => rw [show t = 2 + r + (t - r - 2) by omega]
            push_cast; ring
          rw [hEq]
          exact natCast_ne_zero_of_pos_of_lt htpos htlt

/-! ### Generic Block-Iteration Helper and Lemma `lem:normalrowsolved` -/

private theorem iterate_generic_normal_blocks {m : ℕ} (hm : 5 ≤ m)
    {x y B z : ZMod m} (hB : B ≠ 0) (hsum : x + y + B + 0 + z = 0) :
    ∀ k : ℕ,
      (∀ j < k, x - 2 * (j : ZMod m) ≠ 0) →
      (∀ j < k, z + (j : ZMod m) ≠ -1) →
      ((normalizedReturnG m)^[k * m]) (mkRootFlat x y B 0 z hsum) =
        mkRootFlat (x - 2 * (k : ZMod m)) (y + (k : ZMod m)) B 0 (z + (k : ZMod m))
          (by linear_combination hsum) ∧
      ∀ t : ℕ, t < k * m →
        ¬ inSectionSigma (((normalizedReturnG m)^[t]) (mkRootFlat x y B 0 z hsum))
  | 0, _, _ => by
    refine ⟨?_, fun t ht ↦ by omega⟩
    rw [zero_mul, Function.iterate_zero_apply, mkRootFlat_eq_iff]
    exact ⟨by simp, by simp, rfl, rfl, by simp⟩
  | k + 1, hx, hz => by
    have ⟨hIH_eq, hIH_int⟩ := iterate_generic_normal_blocks hm hB hsum k
      (fun j hj ↦ hx j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hz j (Nat.lt_succ_of_lt hj))
    set Yk := mkRootFlat (x - 2 * (k : ZMod m)) (y + (k : ZMod m)) B 0 (z + (k : ZMod m))
      (by linear_combination hsum)
    have hxk : Yk.1 0 ≠ 0 := hx k (Nat.lt_succ_self k)
    have hzk : Yk.1 4 ≠ -1 := hz k (Nat.lt_succ_self k)
    have hnotSigK : ¬ inSectionSigma Yk := fun h ↦ hxk (inSectionSigma_iff Yk |>.mp h).1
    have ⟨hblk_eq, hblk_int⟩ := normal_row_block_recurrence hm Yk hB rfl hnotSigK
    have hblk_int0 : ∀ t : ℕ, t < m → ¬ inSectionSigma (((normalizedReturnG m)^[t]) Yk) := by
      intro t ht
      by_cases ht0 : t = 0
      · subst ht0; simpa using hnotSigK
      · exact hblk_int t (by omega) ht
    refine ⟨?_, ?_⟩
    · rw [show (k + 1) * m = m + k * m by ring, Function.iterate_add_apply, hIH_eq, hblk_eq,
        mkRootFlat_eq_iff]
      have hnot00 : ¬(Yk.1 0 = 0 ∧ Yk.1 4 = 0) := fun h ↦ hxk h.1
      rw [thetaMap_generic hzk hnot00, thetaYDelta_of_snd_ne_neg_one hzk]
      dsimp only [Yk]
      simp only [mkRootFlat_coe, mkVertex_zero, mkVertex_one, mkVertex_two, mkVertex_four,
        Nat.cast_add, Nat.cast_one]
      exact ⟨by ring, by ring, trivial, trivial, by ring⟩
    · rw [show (k + 1) * m = k * m + m by ring]
      exact not_inSectionSigma_chain_zero hIH_eq hIH_int hblk_int0

/-- The first-return $a'$-coordinate for a normal-row section point $w(a,b) \in \Sigma$
($b \ne -1$, $a + b \ne 0$). -/
def normalRowNextA (m : ℕ) (a b : ZMod m) : ZMod m :=
  if (a + b).val = halfTurn m then a else a + (halfTurn m : ZMod m)

/-- The first-return time $\ell(a,b)$ for a normal-row section point $w(a,b) \in \Sigma$
($b \ne -1$, $a + b \ne 0$). -/
def normalRowReturnTime (m : ℕ) (a b : ZMod m) : ℕ :=
  if (a + b).val < halfTurn m then (halfTurn m + 1) * m
  else if (a + b).val = halfTurn m then 2 * (halfTurn m + 1) * m
  else (3 * halfTurn m + 2) * m

theorem normalRowNextA_of_val_eq {m : ℕ} {a b : ZMod m} (h : (a + b).val = halfTurn m) :
    normalRowNextA m a b = a := by
  simp [normalRowNextA, h]

theorem normalRowNextA_of_val_ne {m : ℕ} {a b : ZMod m} (h : (a + b).val ≠ halfTurn m) :
    normalRowNextA m a b = a + (halfTurn m : ZMod m) := by
  simp [normalRowNextA, h]

theorem normalRowReturnTime_of_lt {m : ℕ} {a b : ZMod m} (h : (a + b).val < halfTurn m) :
    normalRowReturnTime m a b = (halfTurn m + 1) * m := by
  simp [normalRowReturnTime, h]

theorem normalRowReturnTime_of_eq {m : ℕ} {a b : ZMod m} (h : (a + b).val = halfTurn m) :
    normalRowReturnTime m a b = 2 * (halfTurn m + 1) * m := by
  simp [normalRowReturnTime, h]

theorem normalRowReturnTime_of_gt {m : ℕ} {a b : ZMod m} (h : halfTurn m < (a + b).val) :
    normalRowReturnTime m a b = (3 * halfTurn m + 2) * m := by
  have h1 : ¬ (a + b).val < halfTurn m := by omega
  have h2 : (a + b).val ≠ halfTurn m := by omega
  simp [normalRowReturnTime, h1, h2]

private lemma even_ne_zero_zmod_of_odd {m n : ℕ} (hodd : Odd m) (hpos : 0 < n) (hlt : n < m) :
    ((2 * n : ℕ) : ZMod m) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  rcases h with ⟨q, hq⟩
  rcases hodd with ⟨k, rfl⟩
  have hq1 : q = 1 := by nlinarith
  subst hq1
  omega

private lemma odd_between_m_and_three_m_ne_zero {m n : ℕ} (hodd : Odd m)
    (hgt : m < n) (hlt : n < 3 * m) (hnodd : n % 2 = 1) :
    (n : ZMod m) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  rcases h with ⟨q, hq⟩
  rcases hodd with ⟨k, rfl⟩
  have hq2 : q = 2 := by nlinarith
  subst hq2
  omega

/-- Normal-row first-return theorem: for odd $m \ge 5$, $b \ne -1$, and $a + b \ne 0$, the first
return of $w(a,b) \in \Sigma$ under $G$ lands at $w(\text{normalRowNextA}, b + 1)$ in
`normalRowReturnTime m a b` steps. -/
theorem normal_row_first_return (m : ℕ) (hodd : Odd m) (hm : 5 ≤ m)
    (a b : ZMod m) (hb : b ≠ -1) (hs : a + b ≠ 0) :
    IsFirstReturnToSigma (sectionPoint m a b)
      (sectionPoint m (normalRowNextA m a b) (b + 1))
      (normalRowReturnTime m a b) := by
  have : NeZero m := ⟨by omega⟩
  set h : ℕ := halfTurn m
  have hm_eq : 2 * h + 1 = m := two_mul_halfTurn_add_one hodd
  have hh_ge2 : 2 ≤ h := two_le_halfTurn hm
  have hh_cast : 2 * (h : ZMod m) + 1 = 0 := two_mul_halfTurn_cast_add_one hodd
  set s : ZMod m := a + b
  have hs_pos : 1 ≤ s.val := val_pos_of_ne_zero hs
  have hs_lt : s.val < m := ZMod.val_lt s
  have hB : b + 1 ≠ 0 := fun h0 ↦ hb (eq_neg_of_add_eq_zero_left h0)
  have hblk1_eq := first_block_normal_row hm a b hb hs
  have hblk1_int := first_block_normal_row_interior_not_mem_sigma hm a b hb hs
  set Y₁ := mkRootFlat (-2) (a + 1) (b + 1) 0 (-s) (by dsimp [s]; ring)
  -- s.val - 1 generic blocks: Y₁ -> Y₂ = (-2s, a + s, b + 1, 0, -1)
  have ⟨hgen1_eq, hgen1_int⟩ := iterate_generic_normal_blocks hm hB
    (x := (-2 : ZMod m)) (y := a + 1) (z := -s) (by dsimp [s]; ring) (s.val - 1)
    (fun j hj ↦ by
      have hEq : (-2 : ZMod m) - 2 * (j : ZMod m) = -((2 * (j + 1) : ℕ) : ZMod m) := by
        push_cast; ring
      rw [hEq, neg_ne_zero]
      exact even_ne_zero_zmod_of_odd hodd (by omega) (by omega))
    (fun j hj ↦ by
      intro heq
      have h1 : ((j + 1 : ℕ) : ZMod m) = s := by push_cast; linear_combination heq
      have h2 : s.val = j + 1 := by
        rw [← h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      omega)
  set Y₂ := mkRootFlat (-2 * s) (a + s) (b + 1) 0 (-1) (by dsimp [s]; ring)
  have hY₂_eq : ((normalizedReturnG m)^[(s.val - 1) * m]) Y₁ = Y₂ := by
    rw [hgen1_eq, mkRootFlat_eq_iff, Nat.cast_sub hs_pos, Nat.cast_one, ZMod.natCast_zmod_val]
    exact ⟨by ring, by ring, rfl, rfl, by ring⟩
  -- Seam block (z = -1): Y₂ -> Y₃ = (-2s - 1, a + s, b + 1, 0, 0)
  have hY₂_notSig : ¬ inSectionSigma Y₂ := by
    intro hsig
    have hx0 : (-2 * s : ZMod m) = 0 := (inSectionSigma_iff Y₂ |>.mp hsig).1
    have hEq : (-2 * s : ZMod m) = -((2 * s.val : ℕ) : ZMod m) := by
      push_cast; rw [ZMod.natCast_zmod_val]; ring
    rw [hEq, neg_eq_zero] at hx0
    exact even_ne_zero_zmod_of_odd hodd hs_pos hs_lt hx0
  have ⟨hseam_eq, hseam_int⟩ := normal_row_block_recurrence hm Y₂ hB rfl hY₂_notSig
  have hseam_int0 : ∀ t : ℕ, t < m → ¬ inSectionSigma (((normalizedReturnG m)^[t]) Y₂) := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; simpa using hY₂_notSig
    · exact hseam_int t (by omega) ht
  set Y₃ := mkRootFlat (-2 * s - 1) (a + s) (b + 1) 0 0 (by dsimp [s]; ring)
  have hY₃_from_Y₂ : ((normalizedReturnG m)^[m]) Y₂ = Y₃ := by
    rw [hseam_eq, mkRootFlat_eq_iff]
    dsimp only [Y₂]
    simp only [mkRootFlat_coe, mkVertex_zero, mkVertex_one, mkVertex_two, mkVertex_four,
      thetaMap_of_snd_eq_neg_one, thetaYDelta_of_snd_eq_neg_one]
    exact ⟨trivial, by ring, trivial, trivial, trivial⟩
  have hPref_eq : ((normalizedReturnG m)^[(s.val + 1) * m]) (sectionPoint m a b) = Y₃ := by
    rw [show (s.val + 1) * m = m + ((s.val - 1) * m + m) by
      have : s.val + 1 = 1 + ((s.val - 1) + 1) := by omega
      rw [this]; ring]
    rw [Function.iterate_add_apply, Function.iterate_add_apply, hblk1_eq, hY₂_eq, hY₃_from_Y₂]
  have hPref_int : ∀ t : ℕ, 0 < t → t < (s.val + 1) * m →
      ¬ inSectionSigma (((normalizedReturnG m)^[t]) (sectionPoint m a b)) := by
    have hY₁_to_Y₃_int : ∀ t : ℕ, t < s.val * m →
        ¬ inSectionSigma (((normalizedReturnG m)^[t]) Y₁) := by
      have hEq : s.val * m = (s.val - 1) * m + m := by
        have : s.val = (s.val - 1) + 1 := by omega
        calc s.val * m = ((s.val - 1) + 1) * m := by rw [← this]
          _ = (s.val - 1) * m + m := by ring
      rw [hEq]
      exact not_inSectionSigma_chain_zero hY₂_eq hgen1_int hseam_int0
    rw [show (s.val + 1) * m = m + s.val * m by ring]
    exact not_inSectionSigma_chain_pos hblk1_eq hblk1_int hY₁_to_Y₃_int
  rcases lt_trichotomy s.val h with hlt | heq | hgt
  · -- Case 1: 1 ≤ s.val < h (short generic)
    rw [normalRowNextA_of_val_ne (ne_of_lt hlt), normalRowReturnTime_of_lt hlt]
    have ⟨hgen2_eq, hgen2_int⟩ := iterate_generic_normal_blocks hm hB
      (x := -2 * s - 1) (y := a + s) (z := 0) (by dsimp [s]; ring) (h - s.val)
      (fun j hj ↦ by
        have hEq : (-2 * s - 1 : ZMod m) - 2 * (j : ZMod m) =
            -((2 * s.val + 1 + 2 * j : ℕ) : ZMod m) := by
          push_cast; rw [ZMod.natCast_zmod_val]; ring
        rw [hEq, neg_ne_zero]
        exact natCast_ne_zero_of_pos_of_lt (by omega) (by omega))
      (fun j hj ↦ by rw [zero_add]; exact natCast_ne_neg_one_of_lt_sub_one hm (by omega))
    have hret : ((normalizedReturnG m)^[(h + 1) * m]) (sectionPoint m a b) =
        sectionPoint m (a + (h : ZMod m)) (b + 1) := by
      have hTot : (h + 1) * m = (h - s.val) * m + (s.val + 1) * m := by
        have : h + 1 = (h - s.val) + (s.val + 1) := by omega
        calc (h + 1) * m = ((h - s.val) + (s.val + 1)) * m := by rw [← this]
          _ = (h - s.val) * m + (s.val + 1) * m := by ring
      rw [hTot, Function.iterate_add_apply, hPref_eq, hgen2_eq, mkRootFlat_eq_sectionPoint_iff,
        Nat.cast_sub (le_of_lt hlt), ZMod.natCast_zmod_val]
      exact ⟨by linear_combination -hh_cast, by ring, rfl, rfl, by
        dsimp [s]; linear_combination hh_cast⟩
    have hmem : inSectionSigma (sectionPoint m (a + (h : ZMod m)) (b + 1)) := by
      rw [inSectionSigma_sectionPoint_iff]
      have hEq : a + (h : ZMod m) + (b + 1) = -((h - s.val : ℕ) : ZMod m) := by
        rw [Nat.cast_sub (le_of_lt hlt), ZMod.natCast_zmod_val]
        dsimp [s]; linear_combination hh_cast
      rw [hEq, neg_ne_zero]
      exact natCast_ne_zero_of_pos_of_lt (by omega) (by omega)
    have hint : ∀ t : ℕ, 0 < t → t < (h + 1) * m →
        ¬ inSectionSigma (((normalizedReturnG m)^[t]) (sectionPoint m a b)) := by
      have hTot : (h + 1) * m = (s.val + 1) * m + (h - s.val) * m := by
        have : h + 1 = (s.val + 1) + (h - s.val) := by omega
        calc (h + 1) * m = ((s.val + 1) + (h - s.val)) * m := by rw [← this]
          _ = (s.val + 1) * m + (h - s.val) * m := by ring
      rw [hTot]
      exact not_inSectionSigma_chain_pos hPref_eq hPref_int hgen2_int
    rw [isFirstReturnToSigma_iff]
    exact ⟨by positivity, hret, hmem, hint⟩
  · -- Case 2: s.val = h (double seam)
    rw [normalRowNextA_of_val_eq heq, normalRowReturnTime_of_eq heq]
    have hs_eq_h : s = (h : ZMod m) := by rw [← ZMod.natCast_zmod_val s, heq]
    have hab_h : a + b = (h : ZMod m) := hs_eq_h
    have hY₃_sum : (0 : ZMod m) + (a + (h : ZMod m)) + (b + 1) + 0 + 0 = 0 := by
      linear_combination hab_h + hh_cast
    have hY₃_eq00 : Y₃ = mkRootFlat 0 (a + (h : ZMod m)) (b + 1) 0 0 hY₃_sum := by
      rw [mkRootFlat_eq_iff]
      exact ⟨by rw [hs_eq_h]; linear_combination -hh_cast, by rw [hs_eq_h], rfl, rfl, rfl⟩
    have hY₃_notSig : ¬ inSectionSigma Y₃ := fun hsig ↦ (inSectionSigma_iff Y₃ |>.mp hsig).2.2 rfl
    have ⟨hseam2_eq, hseam2_int⟩ := normal_row_block_recurrence hm Y₃ hB rfl hY₃_notSig
    have hseam2_int0 : ∀ t : ℕ, t < m → ¬ inSectionSigma (((normalizedReturnG m)^[t]) Y₃) := by
      intro t ht
      by_cases ht0 : t = 0
      · subst ht0; simpa using hY₃_notSig
      · exact hseam2_int t (by omega) ht
    have hY₄_sum : (-1 : ZMod m) + (a + (h : ZMod m) + 1) + (b + 1) + 0 + 0 = 0 := by
      linear_combination hab_h + hh_cast
    set Y₄ := mkRootFlat (-1) (a + (h : ZMod m) + 1) (b + 1) 0 0 hY₄_sum
    have hY₄_from_Y₃ : ((normalizedReturnG m)^[m]) Y₃ = Y₄ := by
      rw [hseam2_eq, mkRootFlat_eq_iff]
      have hx0 : Y₃.1 0 = 0 := by rw [hY₃_eq00]; rfl
      have hz0 : Y₃.1 4 = 0 := rfl
      have hz_ne : (0 : ZMod m) ≠ -1 := by
        simpa using natCast_ne_neg_one_of_lt_sub_one hm (j := 0) (by omega)
      rw [hx0, hz0, thetaMap_zero_zero hm, thetaYDelta_of_snd_ne_neg_one hz_ne]
      dsimp only [Y₃]
      simp only [mkRootFlat_coe, mkVertex_one, mkVertex_two, hs_eq_h]
      exact ⟨trivial, trivial, trivial, trivial, trivial⟩
    have ⟨hgen2_eq, hgen2_int⟩ := iterate_generic_normal_blocks hm hB
      (x := (-1 : ZMod m)) (y := a + (h : ZMod m) + 1) (z := 0) hY₄_sum h
      (fun j hj ↦ by
        have hEq : (-1 : ZMod m) - 2 * (j : ZMod m) = -((2 * j + 1 : ℕ) : ZMod m) := by
          push_cast; ring
        rw [hEq, neg_ne_zero]
        exact natCast_ne_zero_of_pos_of_lt (by omega) (by omega))
      (fun j hj ↦ by rw [zero_add]; exact natCast_ne_neg_one_of_lt_sub_one hm (by omega))
    have hret : ((normalizedReturnG m)^[2 * (h + 1) * m]) (sectionPoint m a b) =
        sectionPoint m a (b + 1) := by
      have hTot : 2 * (h + 1) * m = h * m + (m + (s.val + 1) * m) := by rw [heq]; ring
      rw [hTot, Function.iterate_add_apply, Function.iterate_add_apply, hPref_eq, hY₄_from_Y₃,
        hgen2_eq, mkRootFlat_eq_sectionPoint_iff]
      refine ⟨by linear_combination -hh_cast, by linear_combination hh_cast, rfl, rfl, by
        have : -a - (b + 1) = -s - 1 := by dsimp [s]; ring
        rw [this, hs_eq_h]
        linear_combination hh_cast⟩
    have hmem : inSectionSigma (sectionPoint m a (b + 1)) := by
      rw [inSectionSigma_sectionPoint_iff]
      have hEq : a + (b + 1) = ((h + 1 : ℕ) : ZMod m) := by
        push_cast; rw [← hs_eq_h]; dsimp [s]; ring
      rw [hEq]
      exact natCast_ne_zero_of_pos_of_lt (by omega) (by omega)
    have hint : ∀ t : ℕ, 0 < t → t < 2 * (h + 1) * m →
        ¬ inSectionSigma (((normalizedReturnG m)^[t]) (sectionPoint m a b)) := by
      have hY₃_int : ∀ t : ℕ, t < (h + 1) * m →
          ¬ inSectionSigma (((normalizedReturnG m)^[t]) Y₃) := by
        rw [show (h + 1) * m = m + h * m by ring]
        exact not_inSectionSigma_chain_zero hY₄_from_Y₃ hseam2_int0 hgen2_int
      have hTot : 2 * (h + 1) * m = (s.val + 1) * m + (h + 1) * m := by rw [heq]; ring
      rw [hTot]
      exact not_inSectionSigma_chain_pos hPref_eq hPref_int hY₃_int
    rw [isFirstReturnToSigma_iff]
    exact ⟨by positivity, hret, hmem, hint⟩
  · -- Case 3: h < s.val ≤ 2h (wrap)
    rw [normalRowNextA_of_val_ne (ne_of_gt hgt), normalRowReturnTime_of_gt hgt]
    set r : ℕ := m + h - s.val
    have hr_pos : 0 < r := by omega
    have hr_le : r ≤ m - 1 := by omega
    have ⟨hgen2_eq, hgen2_int⟩ := iterate_generic_normal_blocks hm hB
      (x := -2 * s - 1) (y := a + s) (z := 0) (by dsimp [s]; ring) r
      (fun j hj ↦ by
        have hEq : (-2 * s - 1 : ZMod m) - 2 * (j : ZMod m) =
            -((2 * s.val + 1 + 2 * j : ℕ) : ZMod m) := by
          push_cast; rw [ZMod.natCast_zmod_val]; ring
        rw [hEq, neg_ne_zero]
        exact odd_between_m_and_three_m_ne_zero hodd (by omega) (by omega) (by omega))
      (fun j hj ↦ by rw [zero_add]; exact natCast_ne_neg_one_of_lt_sub_one hm (by omega))
    have hr_cast : (r : ZMod m) = (h : ZMod m) - s := by
      have h1 : ((r + s.val : ℕ) : ZMod m) = ((m + h : ℕ) : ZMod m) := by
        rw [show r + s.val = m + h by omega]
      push_cast at h1
      rw [ZMod.natCast_zmod_val, ZMod.natCast_self, zero_add] at h1
      linear_combination h1
    have hret : ((normalizedReturnG m)^[(3 * h + 2) * m]) (sectionPoint m a b) =
        sectionPoint m (a + (h : ZMod m)) (b + 1) := by
      have hTot : (3 * h + 2) * m = r * m + (s.val + 1) * m := by
        have : 3 * h + 2 = r + (s.val + 1) := by omega
        calc (3 * h + 2) * m = (r + (s.val + 1)) * m := by rw [← this]
          _ = r * m + (s.val + 1) * m := by ring
      rw [hTot, Function.iterate_add_apply, hPref_eq, hgen2_eq, mkRootFlat_eq_sectionPoint_iff,
        hr_cast]
      exact ⟨by linear_combination -hh_cast, by ring, rfl, rfl, by
        dsimp [s]; linear_combination hh_cast⟩
    have hmem : inSectionSigma (sectionPoint m (a + (h : ZMod m)) (b + 1)) := by
      rw [inSectionSigma_sectionPoint_iff]
      have hEq : a + (h : ZMod m) + (b + 1) = -(r : ZMod m) := by
        rw [hr_cast]; dsimp [s]; linear_combination hh_cast
      rw [hEq, neg_ne_zero]
      exact natCast_ne_zero_of_pos_of_lt hr_pos (by omega)
    have hint : ∀ t : ℕ, 0 < t → t < (3 * h + 2) * m →
        ¬ inSectionSigma (((normalizedReturnG m)^[t]) (sectionPoint m a b)) := by
      have hTot : (3 * h + 2) * m = (s.val + 1) * m + r * m := by
        have : 3 * h + 2 = (s.val + 1) + r := by omega
        calc (3 * h + 2) * m = ((s.val + 1) + r) * m := by rw [← this]
          _ = (s.val + 1) * m + r * m := by ring
      rw [hTot]
      exact not_inSectionSigma_chain_pos hPref_eq hPref_int hgen2_int
    rw [isFirstReturnToSigma_iff]
    exact ⟨by positivity, hret, hmem, hint⟩

/-! ### Lemma `lem:shortlastrow`: Short Last-Row Excursions -/

/-- Short last-row excursions: for $m \ge 5$ and $a \in \mathbb{Z}_m \setminus \{0, 1\}$, the first
return of $w(a, -1) \in \Sigma$ under $G$ lands at $w(a, 0)$ in $m - 1$ steps. -/
theorem short_last_row_first_return (m : ℕ) (hm : 5 ≤ m)
    (a : ZMod m) (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    IsFirstReturnToSigma (sectionPoint m a (-1)) (sectionPoint m a 0) (m - 1) := by
  have : NeZero m := ⟨by omega⟩
  have ha_ge2 : 2 ≤ a.val := by
    have h0 : a.val ≠ 0 := fun h ↦ ha0 (by rw [← ZMod.natCast_zmod_val a, h, Nat.cast_zero])
    have h1 : a.val ≠ 1 := fun h ↦ ha1 (by rw [← ZMod.natCast_zmod_val a, h, Nat.cast_one])
    omega
  have ha_lt : a.val < m := ZMod.val_lt a
  have hp0 : selectorP (zeroSet (sectionPoint m a (-1))) = 2 :=
    selectorP_sectionPoint_eq_two fun h ↦ ha1 (by linear_combination h)
  have hstep1 : normalizedReturnG m (sectionPoint m a (-1)) =
      mkRootFlat (-3) a 0 1 (2 - a) (by ring) := by
    rw [normalizedReturnG_of_selectorP_eq_two hp0, mkRootFlat_eq_iff]
    simp only [sectionPoint_zero, sectionPoint_one, sectionPoint_two, sectionPoint_three,
      sectionPoint_four]
    exact ⟨by ring, trivial, by ring, by ring, by ring⟩
  set w₁ := mkRootFlat (-3) a 0 1 (2 - a) (by ring)
  have hneg_val : (-(2 - a)).val = a.val - 2 := by
    have hcast : ((a.val - 2 : ℕ) : ZMod m) = -(2 - a) := by
      rw [Nat.cast_sub ha_ge2, Nat.cast_ofNat, ZMod.natCast_zmod_val]; ring
    rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hflight1 : ∀ j ≤ a.val - 2,
      ((normalizedReturnG m)^[j]) w₁ =
        mkRootFlat (-3 - 2 * (j : ZMod m)) a 0 (1 + (j : ZMod m)) (2 - a + (j : ZMod m))
          (by ring) := by
    intro j hj
    have h := iterate_normalizedReturnG_p0_of_w1_ne_zero_w2_eq_zero w₁ ha0 rfl j
      (fun k hk ↦ one_add_natCast_ne_zero (by omega))
      (fun k hk ↦ add_natCast_ne_zero_of_lt_val_neg (2 - a) (by rw [hneg_val]; omega))
    simpa [w₁] using h
  have hAtA1 : ((normalizedReturnG m)^[a.val - 1]) (sectionPoint m a (-1)) =
      mkRootFlat (1 - 2 * a) a 0 (a - 1) 0 (by ring) := by
    have hiter : ((normalizedReturnG m)^[a.val - 1]) (sectionPoint m a (-1)) =
        ((normalizedReturnG m)^[(a.val - 2) + 1]) (sectionPoint m a (-1)) :=
      congrArg (fun k ↦ ((normalizedReturnG m)^[k]) (sectionPoint m a (-1))) (by omega)
    rw [hiter, Function.iterate_add_apply, Function.iterate_one, hstep1,
      hflight1 (a.val - 2) le_rfl, mkRootFlat_eq_iff,
      Nat.cast_sub ha_ge2, Nat.cast_ofNat, ZMod.natCast_zmod_val]
    exact ⟨by ring, rfl, rfl, by ring, by ring⟩
  set wA := mkRootFlat (1 - 2 * a) a 0 (a - 1) 0 (by ring)
  have hwA3 : wA.1 3 ≠ 0 := sub_ne_zero.mpr ha1
  have hpA : selectorP (zeroSet wA) = 3 :=
    selectorP_zeroSet_eq_three_of_w1_w3_ne_zero_w2_w4_eq_zero ha0 rfl hwA3 rfl
  have hstepA : normalizedReturnG m wA =
      mkRootFlat (-2 - 2 * a) a 0 (a + 1) 1 (by ring) := by
    rw [normalizedReturnG_of_selectorP_eq_three hpA, mkRootFlat_eq_iff]
    dsimp only [wA]
    simp only [mkRootFlat_coe, mkVertex_zero, mkVertex_one, mkVertex_two, mkVertex_three,
      mkVertex_four]
    exact ⟨by ring, trivial, trivial, by ring, by ring⟩
  set w₂ := mkRootFlat (-2 - 2 * a) a 0 (a + 1) 1 (by ring)
  have hflight2 : ∀ j ≤ m - 1 - a.val,
      ((normalizedReturnG m)^[j]) w₂ =
        mkRootFlat (-2 - 2 * a - 2 * (j : ZMod m)) a 0
          (a + 1 + (j : ZMod m)) (1 + (j : ZMod m)) (by ring) := by
    intro j hj
    have h := iterate_normalizedReturnG_p0_of_w1_ne_zero_w2_eq_zero w₂ ha0 rfl j
      (fun k hk ↦ by
        change a + 1 + (k : ZMod m) ≠ 0
        have hEq : a + 1 + (k : ZMod m) = ((a.val + 1 + k : ℕ) : ZMod m) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        rw [hEq]
        exact natCast_ne_zero_of_pos_of_lt (by omega) (by omega))
      (fun k hk ↦ one_add_natCast_ne_zero (by omega))
    simpa [w₂] using h
  rw [isFirstReturnToSigma_iff]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · have hiter : ((normalizedReturnG m)^[m - 1]) (sectionPoint m a (-1)) =
        ((normalizedReturnG m)^[(m - 1 - a.val) + (1 + (a.val - 1))])
          (sectionPoint m a (-1)) :=
      congrArg (fun k ↦ ((normalizedReturnG m)^[k]) (sectionPoint m a (-1))) (by omega)
    rw [hiter, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one,
      hAtA1, hstepA, hflight2 (m - 1 - a.val) le_rfl, mkRootFlat_eq_sectionPoint_iff]
    have hcast : ((m - 1 - a.val : ℕ) : ZMod m) = -a - 1 := by
      have h1 : ((m - 1 - a.val + a.val + 1 : ℕ) : ZMod m) = 0 := by
        rw [show m - 1 - a.val + a.val + 1 = m by omega, ZMod.natCast_self]
      push_cast at h1
      rw [ZMod.natCast_zmod_val] at h1
      linear_combination h1
    rw [hcast]
    exact ⟨by ring, rfl, rfl, by ring, by ring⟩
  · rw [inSectionSigma_sectionPoint_iff, add_zero]
    exact ha0
  · intro t htpos htlt
    by_cases hle : t ≤ a.val - 1
    · have htEq : t = (t - 1) + 1 := by omega
      rw [htEq, Function.iterate_add_apply, Function.iterate_one, hstep1,
        hflight1 (t - 1) (by omega)]
      exact not_inSectionSigma_of_w3_ne_zero (one_add_sub_one_natCast_ne_zero htpos (by omega))
    · have htEq : t = (t - a.val) + (1 + (a.val - 1)) := by omega
      rw [htEq, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one,
        hAtA1, hstepA, hflight2 (t - a.val) (by omega)]
      apply not_inSectionSigma_of_w3_ne_zero
      change a + 1 + ((t - a.val : ℕ) : ZMod m) ≠ 0
      have hEq : a + 1 + ((t - a.val : ℕ) : ZMod m) = ((t + 1 : ℕ) : ZMod m) := by
        rw [show t + 1 = a.val + 1 + (t - a.val) by omega]
        push_cast
        rw [ZMod.natCast_zmod_val]
      rw [hEq]
      exact natCast_ne_zero_of_pos_of_lt (by omega) (by omega)

end Papers.arxiv_2604_27140
