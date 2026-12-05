module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht F. Verbeken, Vincent Ginis, "A proof
   of the Karpelevič theorem via invariant polygons", arXiv:2609.26058,
   https://arxiv.org/abs/2609.26058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26058.RealizingMatrix
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Permutation Cycles and `s`-Cycle Classification for the Realizing Matrix

Construction of the `s`-cycle `sCycle`, individual block `q`-cycles `blockCycle`, and subset block
permutations `blocksPerm` on `Fin (max (m * q) s)` (together with Euclidean block-index helpers
`mul_add_div_eq` and `mul_add_mod_eq`), and the classification theorem `isAllowed_eq_sCycle` for
permutations taking the cross-block tail arrow.

All declarations live under `namespace Papers.arxiv_2609_26058` and hold under standard Lean
axioms.
-/

@[expose] public section

namespace Papers.arxiv_2609_26058

/-! ### Cycle Permutations on `Fin (max (m * q) s)` -/

/-- The unique `s`-cycle supported on `realizingMatrix m q s`. -/
def sCycle (m q s : ℕ) (hs : (m - 1) * q < s) : Equiv.Perm (Fin (max (m * q) s)) :=
  have hs_pos : 0 < s := lt_of_le_of_lt (Nat.zero_le _) hs
  have hs_le : s ≤ max (m * q) s := le_max_right _ _
  Fin.cycleIcc ⟨max (m * q) s - s, by omega⟩ ⟨max (m * q) s - 1, by omega⟩

/-- Definitional unfolding of `sCycle`. -/
theorem sCycle_def (m q s : ℕ) (hs : (m - 1) * q < s) :
    sCycle m q s hs =
      Fin.cycleIcc
        ⟨max (m * q) s - s, by
          have : 0 < s := lt_of_le_of_lt (Nat.zero_le _) hs
          have : s ≤ max (m * q) s := le_max_right _ _
          omega⟩
        ⟨max (m * q) s - 1, by
          have : 0 < s := lt_of_le_of_lt (Nat.zero_le _) hs
          have : s ≤ max (m * q) s := le_max_right _ _
          omega⟩ :=
  rfl

/-- Sign of the `s`-cycle permutation `sCycle m q s hs`. -/
theorem sign_sCycle {m q s : ℕ} (hs : (m - 1) * q < s) :
    Equiv.Perm.sign (sCycle m q s hs) = (-1) ^ (s - 1) := by
  have hs_pos : 0 < s := lt_of_le_of_lt (Nat.zero_le _) hs
  have hs_le : s ≤ max (m * q) s := le_max_right _ _
  rw [sCycle_def, Fin.sign_cycleIcc_of_le (by simp only [Fin.le_def]; omega)]
  congr 1; simp only; omega

/-- Action formula for `sCycle m q s hs`. -/
theorem sCycle_apply {m q s : ℕ} (hs : (m - 1) * q < s) (x : Fin (max (m * q) s)) :
    (sCycle m q s hs x).val =
      if x.val < max (m * q) s - s then x.val
      else if x.val + 1 < max (m * q) s then x.val + 1
      else max (m * q) s - s := by
  have hs_pos : 0 < s := lt_of_le_of_lt (Nat.zero_le _) hs
  have hs_le : s ≤ max (m * q) s := le_max_right _ _
  have hn₀ : 0 < max (m * q) s := lt_of_lt_of_le hs_pos hs_le
  have : NeZero (max (m * q) s) := ⟨hn₀.ne'⟩
  rw [sCycle_def]
  split_ifs with h1 h2
  · exact congrArg Fin.val (Fin.cycleIcc_of_lt (by simpa [Fin.lt_def] using h1))
  · have hc := Fin.cycleIcc_of_ge_of_lt (i := ⟨max (m * q) s - s, by omega⟩)
      (j := ⟨max (m * q) s - 1, by omega⟩) (k := x)
      (by simp only [Fin.le_def]; omega) (by simp only [Fin.lt_def]; omega)
    have h1_val : ((1 : Fin (max (m * q) s)) : ℕ) = 1 := by
      rw [Fin.val_one' (max (m * q) s), Nat.mod_eq_of_lt (by omega)]
    rw [hc, Fin.val_add, h1_val, Nat.mod_eq_of_lt h2]
  · have hlast : x = ⟨max (m * q) s - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hlast, Fin.cycleIcc_of_last (by simp only [Fin.le_def]; omega)]

/-- Simplified action formula for `sCycle m q s hs` when `s ≤ m * q`. -/
theorem sCycle_apply_le {m q s : ℕ} (hs : (m - 1) * q < s) (hsmq : s ≤ m * q)
    (x : Fin (max (m * q) s)) :
    (sCycle m q s hs x).val =
      if x.val < m * q - s then x.val
      else if x.val + 1 < m * q then x.val + 1
      else m * q - s := by
  rw [sCycle_apply hs x]
  have hmax : max (m * q) s = m * q := max_eq_left hsmq
  simp only [hmax]

/-- Simplified action formula for `sCycle m q s hs` when `m * q < s`. -/
theorem sCycle_apply_gt {m q s : ℕ} (hs : (m - 1) * q < s) (hmqs : m * q < s)
    (x : Fin (max (m * q) s)) :
    (sCycle m q s hs x).val = if x.val + 1 < s then x.val + 1 else 0 := by
  rw [sCycle_apply hs x]
  have hmax : max (m * q) s = s := max_eq_right hmqs.le
  simp only [hmax, Nat.sub_self, ite_eq_right (Nat.not_lt_zero _)]

/-- The internal `q`-cycle permutation on block `j : Fin m`. -/
def blockCycle (m q s : ℕ) (hq : 0 < q) (j : Fin m) :
    Equiv.Perm (Fin (max (m * q) s)) :=
  have hmul : (j.val + 1) * q ≤ m * q := Nat.mul_le_mul_right q j.isLt
  have hle : m * q ≤ max (m * q) s := le_max_left _ _
  have hhi : j.val * q + (q - 1) < max (m * q) s := by
    rw [Nat.add_mul, one_mul] at hmul; omega
  Fin.cycleIcc ⟨j.val * q, by omega⟩ ⟨j.val * q + (q - 1), hhi⟩

/-- Definitional unfolding of `blockCycle`. -/
theorem blockCycle_def (m q s : ℕ) (hq : 0 < q) (j : Fin m) :
    blockCycle m q s hq j =
      Fin.cycleIcc
        ⟨j.val * q, by
          have hmul : (j.val + 1) * q ≤ m * q := Nat.mul_le_mul_right q j.isLt
          have hle : m * q ≤ max (m * q) s := le_max_left _ _
          rw [Nat.add_mul, one_mul] at hmul; omega⟩
        ⟨j.val * q + (q - 1), by
          have hmul : (j.val + 1) * q ≤ m * q := Nat.mul_le_mul_right q j.isLt
          have hle : m * q ≤ max (m * q) s := le_max_left _ _
          rw [Nat.add_mul, one_mul] at hmul; omega⟩ :=
  rfl

/-- Sign of `blockCycle m q s hq j`. -/
theorem sign_blockCycle {m q s : ℕ} (hq : 0 < q) (j : Fin m) :
    Equiv.Perm.sign (blockCycle m q s hq j) = (-1) ^ (q - 1) := by
  have hmul : (j.val + 1) * q ≤ m * q := Nat.mul_le_mul_right q j.isLt
  have hle : m * q ≤ max (m * q) s := le_max_left _ _
  rw [Nat.add_mul, one_mul] at hmul
  rw [blockCycle_def, Fin.sign_cycleIcc_of_le (by simp only [Fin.le_def]; omega)]
  congr 1; simp only; omega

/-- Action formula for `blockCycle m q s hq j`. -/
theorem blockCycle_apply {m q s : ℕ} (hq : 0 < q) (j : Fin m) (x : Fin (max (m * q) s)) :
    (blockCycle m q s hq j x).val =
      if x.val < m * q ∧ x.val / q = j.val then
        if x.val % q + 1 < q then x.val + 1 else j.val * q
      else x.val := by
  have hm : 0 < m := j.pos
  have hmul : (j.val + 1) * q ≤ m * q := Nat.mul_le_mul_right q j.isLt
  have hle : m * q ≤ max (m * q) s := le_max_left _ _
  rw [Nat.add_mul, one_mul] at hmul
  have hn₀ : 0 < max (m * q) s := by omega
  have : NeZero (max (m * q) s) := ⟨hn₀.ne'⟩
  have hdiv := Nat.div_add_mod x.val q
  rw [mul_comm q _] at hdiv
  have hmod := Nat.mod_lt x.val hq
  rw [blockCycle_def]
  split_ifs with h1 h2
  · have hx_lo : j.val * q ≤ x.val := by rw [← hdiv, h1.2]; omega
    have hx_lt : x.val < j.val * q + (q - 1) := by rw [← hdiv, h1.2]; omega
    have hc := Fin.cycleIcc_of_ge_of_lt (i := ⟨j.val * q, by omega⟩)
      (j := ⟨j.val * q + (q - 1), by omega⟩) (k := x)
      (by simp only [Fin.le_def]; exact hx_lo) (by simp only [Fin.lt_def]; exact hx_lt)
    have hq2 : 1 < max (m * q) s := by omega
    have h1_val : ((1 : Fin (max (m * q) s)) : ℕ) = 1 := by
      rw [Fin.val_one' (max (m * q) s), Nat.mod_eq_of_lt hq2]
    rw [hc, Fin.val_add, h1_val, Nat.mod_eq_of_lt (by omega : x.val + 1 < max (m * q) s)]
  · have hmod_eq : x.val % q = q - 1 := by omega
    have hx_eq : x = ⟨j.val * q + (q - 1), by omega⟩ :=
      Fin.ext (by dsimp; rw [← hdiv, h1.2, hmod_eq])
    rw [hx_eq, Fin.cycleIcc_of_last (by simp only [Fin.le_def]; omega)]
  · rcases le_or_gt (m * q) x.val with hxm | hxm
    · exact congrArg Fin.val (Fin.cycleIcc_of_gt (by simp only [Fin.lt_def]; omega))
    · have hne : x.val / q ≠ j.val := fun heq ↦ h1 ⟨hxm, heq⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : x.val < j.val * q := by
          have : (x.val / q + 1) * q ≤ j.val * q := Nat.mul_le_mul_right q hlt
          rw [Nat.add_mul, one_mul] at this; omega
        exact congrArg Fin.val (Fin.cycleIcc_of_lt (by simp only [Fin.lt_def]; exact this))
      · have : j.val * q + (q - 1) < x.val := by
          have : (j.val + 1) * q ≤ (x.val / q) * q := Nat.mul_le_mul_right q hgt
          rw [Nat.add_mul, one_mul] at this; omega
        exact congrArg Fin.val (Fin.cycleIcc_of_gt (by simp only [Fin.lt_def]; exact this))

/-- Euclidean quotient `(j * q + r) / q = j` when `r < q`. -/
theorem mul_add_div_eq {j r q : ℕ} (hr : r < q) : (j * q + r) / q = j := by
  rw [Nat.add_comm, Nat.mul_comm j q,
    Nat.add_mul_div_left _ _ (lt_of_le_of_lt (Nat.zero_le r) hr),
    Nat.div_eq_of_lt hr, Nat.zero_add]

/-- Euclidean remainder `(j * q + r) % q = r` when `r < q`. -/
theorem mul_add_mod_eq {j r q : ℕ} (hr : r < q) : (j * q + r) % q = r := by
  rw [Nat.add_comm, Nat.mul_comm j q, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

/-- Product of disjoint block cycles over a subset `J : Finset (Fin m)`. -/
def blocksPerm (m q s : ℕ) (hq : 0 < q) (J : Finset (Fin m)) :
    Equiv.Perm (Fin (max (m * q) s)) where
  toFun x :=
    if hx : x.val < m * q then
      let j : Fin m := ⟨x.val / q, (Nat.div_lt_iff_lt_mul hq).mpr hx⟩
      if j ∈ J then
        if hk : x.val % q + 1 < q then
          ⟨x.val + 1, by
            have hdiv := Nat.div_add_mod x.val q
            rw [mul_comm q _] at hdiv
            have hmul : (x.val / q + 1) * q ≤ m * q :=
              Nat.mul_le_mul_right q ((Nat.div_lt_iff_lt_mul hq).mpr hx)
            rw [Nat.add_mul, one_mul] at hmul
            exact lt_of_lt_of_le (by omega) (le_max_left _ _)⟩
        else
          ⟨j.val * q, lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right j.isLt hq) (le_max_left _ _)⟩
      else x
    else x
  invFun x :=
    if hx : x.val < m * q then
      let j : Fin m := ⟨x.val / q, (Nat.div_lt_iff_lt_mul hq).mpr hx⟩
      if j ∈ J then
        if 0 < x.val % q then
          ⟨x.val - 1, lt_of_lt_of_le (by omega) (le_max_left _ _)⟩
        else
          ⟨j.val * q + (q - 1), by
            have hmul : (j.val + 1) * q ≤ m * q := Nat.mul_le_mul_right q j.isLt
            rw [Nat.add_mul, one_mul] at hmul
            exact lt_of_lt_of_le (by omega) (le_max_left _ _)⟩
      else x
    else x
  left_inv x := by
    by_cases hx : x.val < m * q
    · have hj : x.val / q < m := (Nat.div_lt_iff_lt_mul hq).mpr hx
      have hdiv := Nat.div_add_mod x.val q
      rw [mul_comm q _] at hdiv
      have hmod := Nat.mod_lt x.val hq
      by_cases hJ : (⟨x.val / q, hj⟩ : Fin m) ∈ J
      · by_cases hk : x.val % q + 1 < q
        · have hy_eq : x.val + 1 = (x.val / q) * q + (x.val % q + 1) := by omega
          have hy_lt : x.val + 1 < m * q := by
            have hmul : (x.val / q + 1) * q ≤ m * q := Nat.mul_le_mul_right q hj
            rw [Nat.add_mul, one_mul] at hmul; omega
          have hy_div : (x.val + 1) / q = x.val / q := by rw [hy_eq]; exact mul_add_div_eq hk
          have hy_mod : (x.val + 1) % q = x.val % q + 1 := by rw [hy_eq]; exact mul_add_mod_eq hk
          apply Fin.ext
          simp [hx, hJ, hk, hy_lt, hy_div, hy_mod]
        · have hmod_eq : x.val % q = q - 1 := by omega
          have hy_lt : (x.val / q) * q < m * q := Nat.mul_lt_mul_of_pos_right hj hq
          have hy_div : ((x.val / q) * q) / q = x.val / q := Nat.mul_div_cancel _ hq
          have hy_mod : ((x.val / q) * q) % q = 0 := Nat.mul_mod_left _ _
          apply Fin.ext
          simp only [dite_eq_left hx, ite_eq_left hJ, dite_eq_right hk, dite_eq_left hy_lt]
          simp [hy_div, hy_mod, hJ]
          omega
      · simp [hx, hJ]
    · simp [hx]
  right_inv x := by
    by_cases hx : x.val < m * q
    · have hj : x.val / q < m := (Nat.div_lt_iff_lt_mul hq).mpr hx
      have hdiv := Nat.div_add_mod x.val q
      rw [mul_comm q _] at hdiv
      have hmod := Nat.mod_lt x.val hq
      by_cases hJ : (⟨x.val / q, hj⟩ : Fin m) ∈ J
      · by_cases hk : 0 < x.val % q
        · have hpos : 0 < x.val := by omega
          have hy_eq : x.val - 1 = (x.val / q) * q + (x.val % q - 1) := by omega
          have hy_lt : x.val - 1 < m * q := by omega
          have hy_div : (x.val - 1) / q = x.val / q := by
            rw [hy_eq]; exact mul_add_div_eq (by omega)
          have hy_mod : (x.val - 1) % q = x.val % q - 1 := by
            rw [hy_eq]; exact mul_add_mod_eq (by omega)
          have hy_mod1 : x.val % q - 1 + 1 < q := by omega
          apply Fin.ext
          simp [hx, hJ, hk, hy_lt, hy_div, hy_mod, hy_mod1]
          omega
        · have hk0 : x.val % q = 0 := by omega
          have hy_lt : (x.val / q) * q + (q - 1) < m * q := by
            have hmul : (x.val / q + 1) * q ≤ m * q := Nat.mul_le_mul_right q hj
            rw [Nat.add_mul, one_mul] at hmul; omega
          have hy_div : ((x.val / q) * q + (q - 1)) / q = x.val / q := mul_add_div_eq (by omega)
          have hy_mod : ((x.val / q) * q + (q - 1)) % q = q - 1 := mul_add_mod_eq (by omega)
          have hq_not : ¬ (q - 1 + 1 < q) := by omega
          apply Fin.ext
          simp only [dite_eq_left hx, ite_eq_left hJ, ite_eq_right hk, dite_eq_left hy_lt]
          simp [hy_div, hy_mod, hJ, hq_not]
          omega
      · simp [hx, hJ]
    · simp [hx]

/-- Action formula for `blocksPerm m q s hq J`. -/
theorem blocksPerm_apply {m q s : ℕ} (hq : 0 < q) (J : Finset (Fin m))
    (x : Fin (max (m * q) s)) :
    (blocksPerm m q s hq J x).val =
      if hx : x.val < m * q then
        if (⟨x.val / q, (Nat.div_lt_iff_lt_mul hq).mpr hx⟩ : Fin m) ∈ J then
          if x.val % q + 1 < q then x.val + 1 else (x.val / q) * q
        else x.val
      else x.val := by
  dsimp only [blocksPerm, Equiv.coe_fn_mk]
  split_ifs <;> rfl

/-- `blocksPerm` on `∅` is the identity permutation. -/
theorem blocksPerm_empty {m q s : ℕ} (hq : 0 < q) :
    blocksPerm m q s hq ∅ = 1 := by
  ext x; rw [blocksPerm_apply]; simp

/-- Inserting a block index `j ∉ J` multiplies `blocksPerm` by `blockCycle m q s hq j`. -/
theorem blocksPerm_insert {m q s : ℕ} (hq : 0 < q) {j : Fin m} {J : Finset (Fin m)}
    (hj : j ∉ J) :
    blocksPerm m q s hq (insert j J) = blockCycle m q s hq j * blocksPerm m q s hq J := by
  ext x
  rw [blocksPerm_apply, Equiv.Perm.mul_apply, blockCycle_apply]
  by_cases hx : x.val < m * q
  · have hdiv_x : x.val / q < m := (Nat.div_lt_iff_lt_mul hq).mpr hx
    let jx : Fin m := ⟨x.val / q, hdiv_x⟩
    have hjx_eq : (⟨x.val / q, (Nat.div_lt_iff_lt_mul hq).mpr hx⟩ : Fin m) = jx := rfl
    rw [dite_eq_left hx, hjx_eq]
    by_cases hxj : jx = j
    · subst hxj
      have hfix : blocksPerm m q s hq J x = x :=
        Fin.ext (by rw [blocksPerm_apply, dite_eq_left hx, hjx_eq, ite_eq_right hj])
      rw [hfix, ite_eq_left (Finset.mem_insert_self jx J)]
      symm
      rw [ite_eq_left ⟨hx, rfl⟩]
    · have hjx_ne : jx.val ≠ j.val := fun h ↦ hxj (Fin.ext h)
      have hmem_iff : jx ∈ insert j J ↔ jx ∈ J := by simp [hxj]
      simp only [hmem_iff]
      by_cases hJ : jx ∈ J
      · have hdiv := Nat.div_add_mod x.val q
        rw [mul_comm q _] at hdiv
        have hmod := Nat.mod_lt x.val hq
        have hy_lt : (blocksPerm m q s hq J x).val < m * q := by
          rw [blocksPerm_apply, dite_eq_left hx, hjx_eq, ite_eq_left hJ]
          split_ifs with hk
          · have hmul : (x.val / q + 1) * q ≤ m * q := Nat.mul_le_mul_right q hdiv_x
            rw [Nat.add_mul, one_mul] at hmul; omega
          · exact Nat.mul_lt_mul_of_pos_right hdiv_x hq
        have hy_div : (blocksPerm m q s hq J x).val / q = jx.val := by
          rw [blocksPerm_apply, dite_eq_left hx, hjx_eq, ite_eq_left hJ]
          split_ifs with hk
          · have hy_eq : x.val + 1 = jx.val * q + (x.val % q + 1) := by dsimp [jx]; omega
            rw [hy_eq]; exact mul_add_div_eq hk
          · exact Nat.mul_div_cancel _ hq
        have hnot : ¬ ((blocksPerm m q s hq J x).val < m * q ∧
            (blocksPerm m q s hq J x).val / q = j.val) := by
          rintro ⟨_, heq⟩; exact hjx_ne (hy_div.symm.trans heq)
        rw [ite_eq_left hJ, ite_eq_right hnot, blocksPerm_apply, dite_eq_left hx, hjx_eq,
          ite_eq_left hJ]
      · rw [ite_eq_right hJ, ite_eq_right (fun h ↦ hjx_ne (by
          simpa [blocksPerm_apply, hx, hjx_eq, hJ] using h.2)),
          blocksPerm_apply, dite_eq_left hx, hjx_eq, ite_eq_right hJ]
  · rw [dite_eq_right hx, ite_eq_right (fun h ↦ hx (by simpa [blocksPerm_apply, hx] using h.1)),
      blocksPerm_apply, dite_eq_right hx]

/-- Sign of `blocksPerm m q s hq J`. -/
theorem sign_blocksPerm {m q s : ℕ} (hq : 0 < q) (J : Finset (Fin m)) :
    Equiv.Perm.sign (blocksPerm m q s hq J) = (-1) ^ (J.card * (q - 1)) := by
  induction J using Finset.induction_on with
  | empty => simp [blocksPerm_empty]
  | insert j J hj ih =>
    rw [blocksPerm_insert hq hj, Equiv.Perm.sign_mul, sign_blockCycle, ih,
      Finset.card_insert_of_notMem hj, ← pow_add]
    congr 1; ring

/-! ### `s`-Cycle Classification -/

/-- Any `IsAllowed` permutation sending `m * q - 1` to `realizingNextTarget m q s (m - 1)`
equals `sCycle m q s hs` (when `¬(m = 1 ∧ s = q)`). -/
theorem isAllowed_eq_sCycle {m q s : ℕ} (hm : 0 < m) (hq : 0 < q) (hs : (m - 1) * q < s)
    (hnot1 : ¬ (m = 1 ∧ s = q)) {σ : Equiv.Perm (Fin (max (m * q) s))}
    (hσ : IsAllowed m q s σ)
    (hlast : (σ ⟨m * q - 1, lt_of_lt_of_le (Nat.sub_lt (Nat.mul_pos hm hq) one_pos)
      (le_max_left _ _)⟩).val = realizingNextTarget m q s (m - 1)) :
    σ = sCycle m q s hs := by
  let n₀ := max (m * q) s
  have hmq_pos : 0 < m * q := Nat.mul_pos hm hq
  have hmq_le : m * q ≤ n₀ := le_max_left _ _
  have hs_le : s ≤ n₀ := le_max_right _ _
  have hs_pos : 0 < s := lt_of_le_of_lt (Nat.zero_le _) hs
  let vLast : Fin n₀ := ⟨m * q - 1, lt_of_lt_of_le (Nat.sub_lt hmq_pos one_pos) hmq_le⟩
  have hnext_last :
      realizingNextTarget m q s (m - 1) = if m * q < s then m * q else m * q - s := by
    rw [realizingNextTarget_def, ite_eq_right (by omega)]
    by_cases hsm : m * q < s
    · rw [ite_eq_right (not_le_of_gt hsm), ite_eq_left hsm]
    · rw [ite_eq_left (not_lt.mp hsm), ite_eq_right hsm]
  have hvLast_eq : (σ vLast).val = (sCycle m q s hs vLast).val := by
    rw [hlast, hnext_last]
    by_cases hsm : m * q < s
    · rw [ite_eq_left hsm, sCycle_apply_gt hs hsm]
      dsimp [vLast]; rw [ite_eq_left (by omega)]; omega
    · have hsmq : s ≤ m * q := not_lt.mp hsm
      rw [ite_eq_right hsm, sCycle_apply_le hs hsmq]
      dsimp [vLast]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hs_lt_mq_if : s ≤ m * q → ∀ (k : ℕ) (hk : k < n₀),
      (σ ⟨k, hk⟩).val = (sCycle m q s hs ⟨k, hk⟩).val := fun hsmq ↦ by
    let d := m * q - s
    have hd_def : d = m * q - s := rfl
    have hd_lt_q : d < q := by
      have h1 : m * q = (m - 1) * q + q := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hm]
      omega
    have h0_ne : 2 ≤ q → σ ⟨q - 1, by
        have : q ≤ m * q := Nat.le_mul_of_pos_left q hm; omega⟩ ≠
        ⟨0, by omega⟩ := fun hq2 heq ↦ by
      rcases Nat.eq_or_lt_of_le hm with rfl | hm2
      · have hne : (⟨q - 1, by omega⟩ : Fin n₀) = vLast := Fin.ext (by simp [vLast])
        rw [hne] at heq
        have this := congrArg Fin.val heq
        rw [hlast, hnext_last, ite_eq_right (by omega)] at this
        dsimp only at this
        simp only [Nat.succ_eq_add_one, zero_add, one_mul] at this
        exact hnot1 ⟨rfl, by omega⟩
      · have hd_step : ∀ k : ℕ, (hk : k < d) →
            (σ ⟨k, by omega⟩).val = k + 1 := by
          intro k
          induction k with
          | zero =>
            intro _
            have hne0 : σ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩ := fun h0 ↦ by
              have := σ.injective (h0.trans heq.symm)
              exact absurd (congrArg Fin.val this) (by simp; omega)
            have harr := hσ ⟨0, by omega⟩ hne0
            have hq1 : 1 < q := by omega
            simpa [isArrow_def, hmq_pos, hq1] using harr
          | succ k ih =>
            intro hk
            have ihk := ih (by omega)
            have hne : σ ⟨k + 1, by omega⟩ ≠ ⟨k + 1, by omega⟩ := fun h1 ↦ by
              have hval := congrArg Fin.val h1
              have hsame : σ ⟨k, by omega⟩ = σ ⟨k + 1, by omega⟩ :=
                Fin.ext (ihk.trans hval.symm)
              exact absurd (congrArg Fin.val (σ.injective hsame)) (by simp)
            have harr := hσ ⟨k + 1, by omega⟩ hne
            have hlt_q : k + 1 < q := by dsimp [d] at hk hd_lt_q; omega
            have hlt_mq : k + 1 < m * q := lt_of_lt_of_le hlt_q (Nat.le_mul_of_pos_left q hm)
            have hmod : (k + 1) % q + 1 < q := by
              rw [Nat.mod_eq_of_lt hlt_q]; dsimp [d] at hk hd_lt_q; omega
            simpa [isArrow_def, hlt_mq, hmod] using harr
        have hq_lt_mq : q < m * q := by nlinarith
        by_cases hd0 : d = 0
        · have hne : (⟨q - 1, by omega⟩ : Fin n₀) = ⟨m * q - 1, by omega⟩ := by
            have hv0 : (σ vLast).val = 0 := by
              rw [hlast, hnext_last, ite_eq_right (by omega)]; exact hd0
            have := congrArg Fin.val (σ.injective (heq.trans (Fin.ext hv0.symm)))
            exact Fin.ext this
          have hveq : q - 1 = m * q - 1 := congrArg Fin.val hne
          omega
        · have hds := hd_step (d - 1) (by omega)
          have hlast' : (σ vLast).val = d := by rw [hlast, hnext_last, ite_eq_right (by omega)]
          have : (⟨d - 1, by omega⟩ : Fin n₀) = vLast :=
            σ.injective (Fin.ext (by rw [hds, hlast']; dsimp [d]; omega))
          have hveq : d - 1 = m * q - 1 := congrArg Fin.val this
          dsimp [d] at hd_lt_q hveq; omega
    have hup : ∀ k : ℕ, (hk : d ≤ k) → (hkm : k < m * q) →
        (σ ⟨k, by omega⟩).val = (sCycle m q s hs ⟨k, by omega⟩).val := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk hkm
        by_cases hkd : k = d
        · subst hkd
          by_cases hlast_eq : d = m * q - 1
          · have : (⟨d, by omega⟩ : Fin n₀) = vLast := Fin.ext (by dsimp [vLast]; exact hlast_eq)
            rw [this]; exact hvLast_eq
          · have hne : σ ⟨d, by omega⟩ ≠ ⟨d, by omega⟩ := fun h ↦ by
              have hlast' : (σ vLast).val = d := by
                rw [hlast, hnext_last, ite_eq_right (by omega)]
              have := congrArg Fin.val (σ.injective (h.trans (Fin.ext hlast'.symm)))
              dsimp [vLast] at this; exact hlast_eq this
            have harr := hσ ⟨d, by omega⟩ hne
            have hlt_mq : d < m * q := hkm
            by_cases hkmod : d % q + 1 < q
            · have h1 : (σ ⟨d, by omega⟩).val = d + 1 := by
                simpa [isArrow_def, hlt_mq, hkmod] using harr
              rw [h1, sCycle_apply_le hs hsmq]
              dsimp only
              rw [ite_eq_right (by rw [← hd_def]; omega), ite_eq_left (by omega)]
            · have hdq : d = q - 1 := by rw [Nat.mod_eq_of_lt hd_lt_q] at hkmod; omega
              have hm2 : 2 ≤ m := by
                by_contra hm1; have : m = 1 := by omega
                rw [this, one_mul] at hlast_eq; exact hlast_eq hdq
              by_cases hq2 : 2 ≤ q
              · have h1 : (σ ⟨d, by omega⟩).val = 0 ∨
                    (σ ⟨d, by omega⟩).val = realizingNextTarget m q s 0 := by
                  have hdiv0 : d / q = 0 := Nat.div_eq_of_lt hd_lt_q
                  simpa [isArrow_def, hlt_mq, hkmod, hdiv0] using harr
                have hfin : (⟨q - 1, by
                    have : q ≤ m * q := Nat.le_mul_of_pos_left q hm; omega⟩ : Fin n₀) =
                    ⟨d, by omega⟩ := Fin.ext hdq.symm
                have hne0 : (σ ⟨d, by omega⟩).val ≠ 0 := fun h0 ↦
                  h0_ne hq2 (Fin.ext (by dsimp only; rw [hfin]; exact h0))
                have htarg : realizingNextTarget m q s 0 = q := by
                  rw [realizingNextTarget_def, ite_eq_left (by omega)]; simp
                have hval : (σ ⟨d, by omega⟩).val = d + 1 := by
                  rw [h1.resolve_left hne0, htarg]; omega
                rw [hval, sCycle_apply_le hs hsmq]
                dsimp only
                rw [ite_eq_right (by rw [← hd_def]; omega), ite_eq_left (by omega)]
              · have hq1 : q = 1 := by omega
                have hdiv0 : d / q = 0 := Nat.div_eq_of_lt hd_lt_q
                have h1 : (σ ⟨d, by omega⟩).val = 0 ∨
                    (σ ⟨d, by omega⟩).val = realizingNextTarget m q s 0 := by
                  simpa [isArrow_def, hlt_mq, hkmod, hdiv0] using harr
                have hd0 : d = 0 := by omega
                have hne0 : (σ ⟨d, by omega⟩).val ≠ 0 := fun h0 ↦
                  hne (Fin.ext (by dsimp only; rw [h0, hd0]))
                have htarg : realizingNextTarget m q s 0 = 1 := by
                  rw [realizingNextTarget_def, ite_eq_left (by omega), hq1]
                have hval : (σ ⟨d, by omega⟩).val = d + 1 := by
                  rw [h1.resolve_left hne0, htarg]; omega
                rw [hval, sCycle_apply_le hs hsmq]
                dsimp only
                rw [ite_eq_right (by rw [← hd_def]; omega), ite_eq_left (by omega)]
        · have hk_gt : d < k := lt_of_le_of_ne hk (Ne.symm hkd)
          have hk_pred : d ≤ k - 1 := by omega
          have ihk := ih (k - 1) (by omega) hk_pred (by omega)
          have ih_val : (σ ⟨k - 1, by omega⟩).val = k := by
            rw [ihk, sCycle_apply_le hs hsmq]
            dsimp only
            rw [ite_eq_right (by rw [← hd_def]; omega), ite_eq_left (by omega)]
            omega
          by_cases hlast_k : k = m * q - 1
          · have : (⟨k, by omega⟩ : Fin n₀) = vLast := Fin.ext (by dsimp [vLast]; exact hlast_k)
            rw [this]; exact hvLast_eq
          · have hne : σ ⟨k, by omega⟩ ≠ ⟨k, by omega⟩ := fun h ↦ by
              have := congrArg Fin.val (σ.injective (h.trans (Fin.ext ih_val.symm)))
              dsimp only at this; omega
            have harr := hσ ⟨k, by omega⟩ hne
            by_cases hkmod : k % q + 1 < q
            · have h1 : (σ ⟨k, by omega⟩).val = k + 1 := by
                simpa [isArrow_def, hkm, hkmod] using harr
              rw [h1, sCycle_apply_le hs hsmq]
              dsimp only
              rw [ite_eq_right (by rw [← hd_def]; omega), ite_eq_left (by omega)]
            · have hdiv := Nat.div_add_mod k q
              rw [mul_comm q _] at hdiv
              have hmod := Nat.mod_lt k hq
              have hmod_eq : k % q = q - 1 := by omega
              have hj1 : k / q + 1 < m := by
                have : k / q < m := (Nat.div_lt_iff_lt_mul hq).mpr hkm
                by_contra hge
                have heq : k / q = m - 1 := by omega
                have hmul : m * q = (m - 1) * q + q := by
                  rw [← Nat.add_one_mul, Nat.sub_add_cancel hm]
                have hk_eq : k = (m - 1) * q + (q - 1) := by
                  rw [← hdiv, heq, hmod_eq]
                exact hlast_k (by omega)
              have htarg : realizingNextTarget m q s (k / q) = (k / q + 1) * q := by
                rw [realizingNextTarget_def, ite_eq_left hj1]
              have h1 : (σ ⟨k, by omega⟩).val = (k / q) * q ∨
                  (σ ⟨k, by omega⟩).val = (k / q + 1) * q := by
                simpa [isArrow_def, hkm, hkmod, htarg] using harr
              have hne_head : (σ ⟨k, by omega⟩).val ≠ (k / q) * q := fun hhead ↦ by
                by_cases hq2 : 2 ≤ q
                · have hk_gt' : (k / q) * q < k := by omega
                  by_cases hhj0 : k / q = 0
                  · have h0_eq : (k / q) * q = 0 := by rw [hhj0, zero_mul]
                    rw [h0_eq] at hhead
                    have hkq : k = q - 1 := by rw [hhj0, zero_mul, zero_add] at hdiv; omega
                    have hfin : (⟨q - 1, by
                        have : q ≤ m * q := Nat.le_mul_of_pos_left q hm; omega⟩ : Fin n₀) =
                        ⟨k, by omega⟩ := Fin.ext hkq.symm
                    exact h0_ne hq2 (Fin.ext (by dsimp only; rw [hfin]; exact hhead))
                  · have hq_le : q ≤ (k / q) * q :=
                      Nat.le_mul_of_pos_left q (Nat.pos_of_ne_zero hhj0)
                    have hpred_ge : d ≤ (k / q) * q - 1 := by
                      dsimp [d] at hd_lt_q ⊢; omega
                    have hpred_lt : (k / q) * q - 1 < m * q := by omega
                    have ih_pred := ih ((k / q) * q - 1) (by omega) hpred_ge hpred_lt
                    have ih_p : (σ ⟨(k / q) * q - 1, by omega⟩).val = (k / q) * q := by
                      rw [ih_pred, sCycle_apply_le hs hsmq]
                      dsimp only
                      rw [ite_eq_right (by rw [← hd_def]; omega), ite_eq_left (by omega)]
                      omega
                    have := congrArg Fin.val (σ.injective (Fin.ext (hhead.trans ih_p.symm)))
                    dsimp only at this; omega
                · have hq1 : q = 1 := by omega
                  exact hne (Fin.ext (by dsimp only; rw [hhead, hq1]; simp))
              have hval : (σ ⟨k, by omega⟩).val = k + 1 := by
                rw [h1.resolve_left hne_head, Nat.add_mul, one_mul]; omega
              rw [hval, sCycle_apply_le hs hsmq]
              dsimp only
              rw [ite_eq_right (by rw [← hd_def]; omega), ite_eq_left (by omega)]
    have hdn : ∀ t : ℕ, (ht : t < d) → (σ ⟨d - 1 - t, by omega⟩).val = d - 1 - t := by
      intro t
      induction t with
      | zero =>
        intro ht
        have hne : (σ ⟨d - 1, by omega⟩).val ≠ d := fun heq ↦ by
          have hlast' : (σ vLast).val = d := by rw [hlast, hnext_last, ite_eq_right (by omega)]
          have := congrArg Fin.val (σ.injective (Fin.ext (heq.trans hlast'.symm)))
          dsimp [vLast] at this; dsimp [d] at hd_lt_q; omega
        by_contra hneq
        have harr := hσ ⟨d - 1, by omega⟩ (fun h ↦ hneq (congrArg Fin.val h))
        have hmod : (d - 1) % q + 1 < q := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hlt_mq : d - 1 < m * q := by dsimp [d] at hd_lt_q ⊢; omega
        have : (σ ⟨d - 1, by omega⟩).val = d := by
          simpa [isArrow_def, hlt_mq, hmod, show d - 1 + 1 = d by omega] using harr
        exact hne this
      | succ t ih =>
        intro ht
        have iht := ih (by omega)
        by_contra hneq
        have harr := hσ ⟨d - 1 - (t + 1), by omega⟩ (fun h ↦ hneq (congrArg Fin.val h))
        have hlt_mq : d - 1 - (t + 1) < m * q := by dsimp [d] at hd_lt_q ⊢; omega
        have hmod : (d - 1 - (t + 1)) % q + 1 < q := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hval : (σ ⟨d - 1 - (t + 1), by omega⟩).val = d - 1 - t := by
          have : d - 1 - (t + 1) + 1 = d - 1 - t := by omega
          simpa [isArrow_def, hlt_mq, hmod, this] using harr
        have := congrArg Fin.val (σ.injective (Fin.ext (hval.trans iht.symm)))
        dsimp only at this; omega
    intro k hk
    by_cases hkd : d ≤ k
    · exact hup k hkd (by omega)
    · have h1 := hdn (d - 1 - k) (by omega)
      have hidx : d - 1 - (d - 1 - k) = k := by omega
      rw [show (⟨d - 1 - (d - 1 - k), by omega⟩ : Fin n₀) = ⟨k, hk⟩ from Fin.ext hidx] at h1
      rw [h1, sCycle_apply_le hs hsmq]
      dsimp only
      rw [ite_eq_left (by rw [← hd_def]; omega), hidx]
  by_cases hsmq : s ≤ m * q
  · exact Equiv.ext fun x ↦ Fin.ext (hs_lt_mq_if hsmq x.val x.isLt)
  · have hmqs : m * q < s := not_le.mp hsmq
    have hextra : ∀ k : ℕ, (hk0 : m * q ≤ k) → (hks : k < s) →
        (σ ⟨k, by omega⟩).val = (sCycle m q s hs ⟨k, by omega⟩).val := by
      intro k hk0
      induction k, hk0 using Nat.le_induction with
      | base =>
        intro hks
        have hlast' : (σ vLast).val = m * q := by rw [hlast, hnext_last, ite_eq_left hmqs]
        have hne : σ ⟨m * q, by omega⟩ ≠ ⟨m * q, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val (σ.injective (h.trans (Fin.ext hlast'.symm)))
          dsimp [vLast] at this; omega
        have harr := hσ ⟨m * q, by omega⟩ hne
        have h1 : (σ ⟨m * q, by omega⟩).val =
            if m * q + 1 < s then m * q + 1 else 0 := by
          simpa [isArrow_def] using harr
        rw [h1, sCycle_apply_gt hs hmqs]
      | succ k hk0 ih =>
        intro hks
        have ihk := ih (by omega)
        have ih_val : (σ ⟨k, by omega⟩).val = k + 1 := by
          rw [ihk, sCycle_apply_gt hs hmqs, ite_eq_left (by omega)]
        have hne : σ ⟨k + 1, by omega⟩ ≠ ⟨k + 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val (σ.injective (h.trans (Fin.ext ih_val.symm)))
          dsimp only at this; omega
        have harr := hσ ⟨k + 1, by omega⟩ hne
        have h1 : (σ ⟨k + 1, by omega⟩).val =
            if k + 1 + 1 < s then k + 1 + 1 else 0 := by
          simpa [isArrow_def, show ¬ k + 1 < m * q by omega] using harr
        rw [h1, sCycle_apply_gt hs hmqs]
    have hlow : ∀ k : ℕ, (hk : k < m * q) →
        (σ ⟨k, by omega⟩).val = (sCycle m q s hs ⟨k, by omega⟩).val := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hkm
        by_cases hlast_k : k = m * q - 1
        · have : (⟨k, by omega⟩ : Fin n₀) = vLast := Fin.ext (by dsimp [vLast]; exact hlast_k)
          rw [this]; exact hvLast_eq
        · have hpred_val : ∃ u : Fin n₀, u.val ≠ k ∧ (σ u).val = k := by
            by_cases hk0 : k = 0
            · refine ⟨⟨s - 1, by omega⟩, by simp; omega, ?_⟩
              have he := hextra (s - 1) (by omega) (by omega)
              rw [he, sCycle_apply_gt hs hmqs]; dsimp only
              rw [ite_eq_right (by omega)]; exact hk0.symm
            · refine ⟨⟨k - 1, by omega⟩, by simp; omega, ?_⟩
              have ihp := ih (k - 1) (by omega) (by omega)
              rw [ihp, sCycle_apply_gt hs hmqs]; dsimp only
              rw [ite_eq_left (by omega)]
              omega
          obtain ⟨u, hun, huk⟩ := hpred_val
          have hne : σ ⟨k, by omega⟩ ≠ ⟨k, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val (σ.injective (h.trans (Fin.ext huk.symm)))
            exact hun this.symm
          have harr := hσ ⟨k, by omega⟩ hne
          by_cases hkmod : k % q + 1 < q
          · have h1 : (σ ⟨k, by omega⟩).val = k + 1 := by
              simpa [isArrow_def, hkm, hkmod] using harr
            rw [h1, sCycle_apply_gt hs hmqs]; dsimp only
            rw [ite_eq_left (by omega)]
          · have hdiv := Nat.div_add_mod k q
            rw [mul_comm q _] at hdiv
            have hmod := Nat.mod_lt k hq
            have hmod_eq : k % q = q - 1 := by omega
            have hj1 : k / q + 1 < m := by
              have : k / q < m := (Nat.div_lt_iff_lt_mul hq).mpr hkm
              by_contra hge
              have heq : k / q = m - 1 := by omega
              have hmul : m * q = (m - 1) * q + q := by
                rw [← Nat.add_one_mul, Nat.sub_add_cancel hm]
              have hk_eq : k = (m - 1) * q + (q - 1) := by rw [← hdiv, heq, hmod_eq]
              exact hlast_k (by omega)
            have htarg : realizingNextTarget m q s (k / q) = (k / q + 1) * q := by
              rw [realizingNextTarget_def, ite_eq_left hj1]
            have h1 : (σ ⟨k, by omega⟩).val = (k / q) * q ∨
                (σ ⟨k, by omega⟩).val = (k / q + 1) * q := by
              simpa [isArrow_def, hkm, hkmod, htarg] using harr
            have hne_head : (σ ⟨k, by omega⟩).val ≠ (k / q) * q := fun hhead ↦ by
              by_cases hq2 : 2 ≤ q
              · have hk_gt : (k / q) * q < k := by omega
                by_cases hj0 : k / q = 0
                · have h0_eq : (k / q) * q = 0 := by rw [hj0, zero_mul]
                  rw [h0_eq] at hhead
                  have hlast_s := hextra (s - 1) (by omega) (by omega)
                  have hs0 : (σ ⟨s - 1, by omega⟩).val = 0 := by
                    rw [hlast_s, sCycle_apply_gt hs hmqs]; dsimp only
                    rw [ite_eq_right (by omega)]
                  have := congrArg Fin.val (σ.injective (Fin.ext (hhead.trans hs0.symm)))
                  dsimp only at this; omega
                · have hq_le : q ≤ (k / q) * q :=
                    Nat.le_mul_of_pos_left q (Nat.pos_of_ne_zero hj0)
                  have ih_p := ih ((k / q) * q - 1) (by omega) (by omega)
                  have hp_eq : (σ ⟨(k / q) * q - 1, by omega⟩).val = (k / q) * q := by
                    rw [ih_p, sCycle_apply_gt hs hmqs]; dsimp only
                    rw [ite_eq_left (by omega)]
                    omega
                  have := congrArg Fin.val (σ.injective (Fin.ext (hhead.trans hp_eq.symm)))
                  dsimp only at this; omega
              · have hq1 : q = 1 := by omega
                exact hne (Fin.ext (by dsimp only; rw [hhead, hq1]; simp))
            have hval : (σ ⟨k, by omega⟩).val = k + 1 := by
              rw [h1.resolve_left hne_head, Nat.add_mul, one_mul]; omega
            rw [hval, sCycle_apply_gt hs hmqs]; dsimp only
            rw [ite_eq_left (by omega)]
    exact Equiv.ext fun x ↦ Fin.ext (if h : x.val < m * q then hlow x.val h
      else hextra x.val (not_lt.mp h) (by omega))

end Papers.arxiv_2609_26058
