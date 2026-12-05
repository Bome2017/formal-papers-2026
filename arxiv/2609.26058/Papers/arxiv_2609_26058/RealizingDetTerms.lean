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
public import Papers.arxiv_2609_26058.RealizingPermutations
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block Permutation Classification and Determinant Terms for the Realizing Matrix

Classification of non-cross-block `IsAllowed` permutations and explicit evaluation of the
`sCycle` and `blocksPerm` determinant terms in `(realizingMatrix m q s β).charpoly`:

* `isAllowed_eq_blocksPerm`: every `IsAllowed` permutation not taking the cross-block tail arrow
  (or when `m = 1 ∧ s = 1`) equals `blocksPerm m q s hq J` for some `J : Finset (Fin m)`.
* `sCycle_term_eq`: signed characteristic-matrix product along `sCycle m q s hs`.
* `blocksPerm_term_eq`: signed characteristic-matrix product along `blocksPerm m q s hq J`.

All declarations live under `namespace Papers.arxiv_2609_26058` and hold under standard Lean
axioms.
-/

@[expose] public section

open scoped Polynomial
open Matrix

namespace Papers.arxiv_2609_26058

/-! ### Block-Permutation Classification -/

/-- Every `IsAllowed` permutation that does not send `m * q - 1` to
`realizingNextTarget m q s (m - 1)` (or when `m = 1 ∧ s = 1`) equals `blocksPerm m q s hq J`
for some subset `J : Finset (Fin m)` of active blocks. -/
theorem isAllowed_eq_blocksPerm {m q s : ℕ} (hm : 0 < m) (hq : 0 < q)
    (hs : (m - 1) * q < s) {σ : Equiv.Perm (Fin (max (m * q) s))} (hσ : IsAllowed m q s σ)
    (hlast : (σ ⟨m * q - 1, lt_of_lt_of_le (Nat.sub_lt (Nat.mul_pos hm hq) one_pos)
      (le_max_left _ _)⟩).val ≠ realizingNextTarget m q s (m - 1) ∨ (m = 1 ∧ s = 1)) :
    ∃ J : Finset (Fin m), σ = blocksPerm m q s hq J := by
  let n₀ := max (m * q) s
  have hmq_pos : 0 < m * q := Nat.mul_pos hm hq
  have hmq_le : m * q ≤ n₀ := le_max_left _ _
  have hs_le : s ≤ n₀ := le_max_right _ _
  let vLast : Fin n₀ := ⟨m * q - 1, lt_of_lt_of_le (Nat.sub_lt hmq_pos one_pos) hmq_le⟩
  have hextra_fix : ∀ x : Fin n₀, m * q ≤ x.val → σ x = x := fun x hx ↦ by
    have hxs := x.isLt
    have hmqs : m * q < s := by omega
    have hnot1 : ¬ (m = 1 ∧ s = 1) := by rintro ⟨rfl, rfl⟩; omega
    have hvLast_ne : (σ vLast).val ≠ m * q := by
      have hne := hlast.resolve_right hnot1
      rw [realizingNextTarget_def, ite_eq_right (by omega),
        ite_eq_right (not_le_of_gt hmqs)] at hne
      exact hne
    have hind : ∀ k : ℕ, (hk0 : m * q ≤ k) → (hks : k < s) →
        σ ⟨k, by omega⟩ = ⟨k, by omega⟩ := by
      intro k hk0
      induction k, hk0 using Nat.le_induction with
      | base =>
        intro hks
        by_contra hne
        have hpre : (σ.symm ⟨m * q, by omega⟩).val ≠ m * q := fun h ↦ by
          have := congrArg σ (Fin.ext h : σ.symm ⟨m * q, by omega⟩ = ⟨m * q, by omega⟩)
          rw [Equiv.apply_symm_apply] at this; exact hne this.symm
        have harr_pre := hσ (σ.symm ⟨m * q, by omega⟩)
          (fun h ↦ hpre (by simpa using (congrArg Fin.val h).symm))
        rw [Equiv.apply_symm_apply] at harr_pre
        rcases isArrow_extra_target hm hq hs harr_pre (by simp) with ⟨_, h0⟩ | ⟨hlt, _⟩
        · exact hvLast_ne (by
            have : vLast = σ.symm ⟨m * q, by omega⟩ := Fin.ext h0.symm
            rw [this, Equiv.apply_symm_apply])
        · simp at hlt
      | succ k hk0 ih =>
        intro hks
        have ihk := ih (by omega)
        by_contra hne
        have hpre : (σ.symm ⟨k + 1, by omega⟩).val ≠ k + 1 := fun h ↦ by
          have := congrArg σ (Fin.ext h : σ.symm ⟨k + 1, by omega⟩ = ⟨k + 1, by omega⟩)
          rw [Equiv.apply_symm_apply] at this; exact hne this.symm
        have harr_pre := hσ (σ.symm ⟨k + 1, by omega⟩)
          (fun h ↦ hpre (by simpa using (congrArg Fin.val h).symm))
        rw [Equiv.apply_symm_apply] at harr_pre
        rcases isArrow_extra_target hm hq hs harr_pre (by dsimp; omega) with ⟨h0, _⟩ | ⟨_, h1⟩
        · dsimp at h0; omega
        · dsimp at h1
          have : σ.symm ⟨k + 1, by omega⟩ = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
          have := congrArg σ this
          rw [Equiv.apply_symm_apply, ihk] at this
          exact absurd (congrArg Fin.val this) (by simp)
    exact Fin.ext (congrArg Fin.val (hind x.val hx (by omega)))
  have hblock : ∀ (j : ℕ) (hj : j < m),
      (σ ⟨j * q + (q - 1), by
        have hmul : (j + 1) * q ≤ m * q := Nat.mul_le_mul_right q hj
        rw [Nat.add_mul, one_mul] at hmul; omega⟩).val = j * q + (q - 1) ∨
      (σ ⟨j * q + (q - 1), by
        have hmul : (j + 1) * q ≤ m * q := Nat.mul_le_mul_right q hj
        rw [Nat.add_mul, one_mul] at hmul; omega⟩).val = j * q := by
    intro j hj
    have hrec : ∀ d : ℕ, (hd : d < m) → j = m - 1 - d →
        (σ ⟨j * q + (q - 1), by
          have hmul : (j + 1) * q ≤ m * q := Nat.mul_le_mul_right q hj
          rw [Nat.add_mul, one_mul] at hmul; omega⟩).val = j * q + (q - 1) ∨
        (σ ⟨j * q + (q - 1), by
          have hmul : (j + 1) * q ≤ m * q := Nat.mul_le_mul_right q hj
          rw [Nat.add_mul, one_mul] at hmul; omega⟩).val = j * q := by
      intro d
      induction d generalizing j with
      | zero =>
        intro _ hjeq
        have hj_last : j = m - 1 := by omega
        have htail_eq : (⟨j * q + (q - 1), by
            have hmul : (j + 1) * q ≤ m * q := Nat.mul_le_mul_right q hj
            rw [Nat.add_mul, one_mul] at hmul; omega⟩ : Fin n₀) = vLast := by
          apply Fin.ext; dsimp [vLast]
          have hmul : m * q = (m - 1) * q + q := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hm]
          rw [hj_last]; omega
        rw [htail_eq]
        by_cases hfix : σ vLast = vLast
        · left; rw [hfix]; dsimp [vLast]
          have hmul : m * q = (m - 1) * q + q := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hm]
          rw [hj_last]; omega
        · have harr := hσ vLast hfix
          have hmod : (m * q - 1) % q + 1 = q := by
            have hmul : m * q = (m - 1) * q + q := by
              rw [← Nat.add_one_mul, Nat.sub_add_cancel hm]
            have : m * q - 1 = (m - 1) * q + (q - 1) := by omega
            rw [this, mul_add_mod_eq (by omega)]; omega
          have hdiv : (m * q - 1) / q = m - 1 := by
            have hmul : m * q = (m - 1) * q + q := by
              rw [← Nat.add_one_mul, Nat.sub_add_cancel hm]
            have : m * q - 1 = (m - 1) * q + (q - 1) := by omega
            rw [this]; exact mul_add_div_eq (by omega)
          have h1 : (σ vLast).val = (m - 1) * q ∨
              (σ vLast).val = realizingNextTarget m q s (m - 1) := by
            simpa [isArrow_def, vLast, Nat.sub_lt hmq_pos one_pos, hmod, hdiv] using harr
          rcases h1 with hqhead | hs_targ
          · right; rw [hqhead, hj_last]
          · left
            rcases hlast with hne | ⟨hm1, hs1⟩
            · exact (hne hs_targ).elim
            · have htarg1 : realizingNextTarget 1 q 1 0 = q - 1 := by
                rw [realizingNextTarget_def, ite_eq_right (by omega),
                  ite_eq_left (by omega), one_mul]
              conv at hs_targ => rhs; rw [hm1, hs1]
              rw [hs_targ, htarg1, hj_last, hm1]; simp
      | succ d ih =>
        intro hd hjeq
        have hj_next : j + 1 < m := by omega
        have hmul_next : (j + 1 + 1) * q ≤ m * q := Nat.mul_le_mul_right q hj_next
        rw [Nat.add_mul, one_mul] at hmul_next
        have ih_next := ih (j + 1) hj_next (by omega) (by omega)
        have hne_next : (σ ⟨j * q + (q - 1), by
            have hmul : (j + 1) * q ≤ m * q := Nat.mul_le_mul_right q hj
            rw [Nat.add_mul, one_mul] at hmul; omega⟩).val ≠ (j + 1) * q := by
          rcases ih_next with hnext_fix | hnext_cyc
          · have hdown : ∀ k : ℕ, (hk : k ≤ q - 1) →
                (σ ⟨(j + 1) * q + (q - 1 - k), by omega⟩).val =
                  (j + 1) * q + (q - 1 - k) := by
              intro k
              induction k with
              | zero => intro _; simpa using hnext_fix
              | succ k ihk =>
                intro hk
                have ihk' := ihk (by omega)
                by_contra hneq
                have hidx : (j + 1) * q + (q - 1 - (k + 1)) < m * q := by omega
                have hmod : ((j + 1) * q + (q - 1 - (k + 1))) % q + 1 < q := by
                  rw [mul_add_mod_eq (by omega)]; omega
                have harr := hσ ⟨(j + 1) * q + (q - 1 - (k + 1)), by omega⟩
                  (fun h ↦ hneq (congrArg Fin.val h))
                have hval : (σ ⟨(j + 1) * q + (q - 1 - (k + 1)), by omega⟩).val =
                    (j + 1) * q + (q - 1 - k) := by
                  rw [isArrow_def] at harr
                  dsimp at harr
                  rw [ite_eq_left hidx, ite_eq_left hmod] at harr
                  omega
                have := congrArg Fin.val (σ.injective (Fin.ext (hval.trans ihk'.symm)))
                dsimp at this; omega
            have hhead_fix := hdown (q - 1) le_rfl
            simp only [Nat.sub_self, add_zero] at hhead_fix
            intro heq
            have := congrArg Fin.val (σ.injective (Fin.ext (heq.trans hhead_fix.symm)))
            dsimp at this; rw [Nat.add_mul, one_mul] at this; omega
          · intro heq
            have := congrArg Fin.val (σ.injective (Fin.ext (heq.trans hnext_cyc.symm)))
            dsimp at this; rw [Nat.add_mul, one_mul] at this; omega
        by_cases hfix : (σ ⟨j * q + (q - 1), by
            have hmul : (j + 1) * q ≤ m * q := Nat.mul_le_mul_right q hj
            rw [Nat.add_mul, one_mul] at hmul; omega⟩).val = j * q + (q - 1)
        · left; exact hfix
        · right
          have hlt_mq : j * q + (q - 1) < m * q := by
            have hmul : (j + 1) * q ≤ m * q := Nat.mul_le_mul_right q hj
            rw [Nat.add_mul, one_mul] at hmul; omega
          have hmod : ¬ (j * q + (q - 1)) % q + 1 < q := by
            rw [mul_add_mod_eq (by omega)]; omega
          have hdiv : (j * q + (q - 1)) / q = j := mul_add_div_eq (by omega)
          have harr := hσ ⟨j * q + (q - 1), by omega⟩ (fun h ↦ hfix (congrArg Fin.val h))
          have htarg : realizingNextTarget m q s j = (j + 1) * q := by
            rw [realizingNextTarget_def, ite_eq_left hj_next]
          have h1 : (σ ⟨j * q + (q - 1), by omega⟩).val = j * q ∨
              (σ ⟨j * q + (q - 1), by omega⟩).val = (j + 1) * q := by
            rw [isArrow_def] at harr
            dsimp at harr
            rw [ite_eq_left hlt_mq, ite_eq_right hmod, hdiv, htarg] at harr
            exact harr
          exact h1.resolve_right hne_next
    exact hrec (m - 1 - j) (by omega) (by omega)
  let J : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦
    (σ ⟨j.val * q + (q - 1), by
      have hmul : (j.val + 1) * q ≤ m * q := Nat.mul_le_mul_right q j.isLt
      rw [Nat.add_mul, one_mul] at hmul
      exact lt_of_lt_of_le (by omega) hmq_le⟩).val ≠ j.val * q + (q - 1)
  refine ⟨J, Equiv.ext fun x ↦ Fin.ext ?_⟩
  by_cases hx : x.val < m * q
  · have hj : x.val / q < m := (Nat.div_lt_iff_lt_mul hq).mpr hx
    let j : Fin m := ⟨x.val / q, hj⟩
    have hmul : (j.val + 1) * q ≤ m * q := Nat.mul_le_mul_right q j.isLt
    rw [Nat.add_mul, one_mul] at hmul
    have hb := hblock j.val j.isLt
    have hdiv : j.val * q + x.val % q = x.val := by
      dsimp [j]; rw [mul_comm]; exact Nat.div_add_mod x.val q
    have hmod := Nat.mod_lt x.val hq
    by_cases hJ : j ∈ J
    · have htail_ne : (σ ⟨j.val * q + (q - 1), by omega⟩).val ≠ j.val * q + (q - 1) :=
        (Finset.mem_filter.mp hJ).2
      have htail_eq : (σ ⟨j.val * q + (q - 1), by omega⟩).val = j.val * q :=
        hb.resolve_left htail_ne
      have hq2 : 2 ≤ q := by
        by_contra hq1; have : q = 1 := by omega
        apply htail_ne; rw [htail_eq, this, Nat.sub_self, add_zero]
      have hup : ∀ k : ℕ, (hk : k < q - 1) →
          (σ ⟨j.val * q + k, by omega⟩).val = j.val * q + (k + 1) := by
        intro k
        induction k with
        | zero =>
          intro hk
          have hne : σ ⟨j.val * q, by omega⟩ ≠ ⟨j.val * q, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val (σ.injective (h.trans (Fin.ext htail_eq.symm)))
            dsimp at this; omega
          have harr := hσ ⟨j.val * q, by omega⟩ hne
          have hlt_mq : j.val * q < m * q := by omega
          have hmod0 : (j.val * q) % q + 1 < q := by rw [Nat.mul_mod_left]; omega
          rw [isArrow_def] at harr; dsimp at harr
          rw [ite_eq_left hlt_mq, ite_eq_left hmod0] at harr; omega
        | succ k ih =>
          intro hk
          have ihk := ih (by omega)
          have hne : σ ⟨j.val * q + (k + 1), by omega⟩ ≠
              ⟨j.val * q + (k + 1), by omega⟩ := fun h ↦ by
            have := congrArg Fin.val (σ.injective (h.trans (Fin.ext ihk.symm)))
            dsimp at this; omega
          have harr := hσ ⟨j.val * q + (k + 1), by omega⟩ hne
          have hlt_mq : j.val * q + (k + 1) < m * q := by omega
          have hmodk : (j.val * q + (k + 1)) % q + 1 < q := by
            rw [mul_add_mod_eq (by omega)]; omega
          rw [isArrow_def] at harr; dsimp at harr
          rw [ite_eq_left hlt_mq, ite_eq_left hmodk] at harr; omega
      rw [blocksPerm_apply, dite_eq_left hx]
      have hj_eq : (⟨x.val / q, (Nat.div_lt_iff_lt_mul hq).mpr hx⟩ : Fin m) = j := rfl
      rw [hj_eq, ite_eq_left hJ]
      by_cases hkx : x.val % q + 1 < q
      · rw [ite_eq_left hkx]
        have hx_eq : x = ⟨j.val * q + x.val % q, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hx_eq, hup (x.val % q) (by omega)]; dsimp; omega
      · rw [ite_eq_right hkx]
        have hx_eq : x = ⟨j.val * q + (q - 1), by omega⟩ := Fin.ext (by dsimp; omega)
        have hdiv_eq : (x.val / q) * q = j.val * q := rfl
        rw [hdiv_eq, hx_eq, htail_eq]
    · have htail_eq : (σ ⟨j.val * q + (q - 1), by omega⟩).val = j.val * q + (q - 1) := by
        by_contra hne; exact hJ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      have hdn : ∀ k : ℕ, (hk : k ≤ q - 1) →
          (σ ⟨j.val * q + (q - 1 - k), by omega⟩).val = j.val * q + (q - 1 - k) := by
        intro k
        induction k with
        | zero => intro _; simpa using htail_eq
        | succ k ih =>
          intro hk
          have ihk := ih (by omega)
          by_contra hneq
          have hlt_mq : j.val * q + (q - 1 - (k + 1)) < m * q := by omega
          have hmodk : (j.val * q + (q - 1 - (k + 1))) % q + 1 < q := by
            rw [mul_add_mod_eq (by omega)]; omega
          have harr := hσ ⟨j.val * q + (q - 1 - (k + 1)), by omega⟩
            (fun h ↦ hneq (congrArg Fin.val h))
          have hval : (σ ⟨j.val * q + (q - 1 - (k + 1)), by omega⟩).val =
              j.val * q + (q - 1 - k) := by
            rw [isArrow_def] at harr; dsimp at harr
            rw [ite_eq_left hlt_mq, ite_eq_left hmodk] at harr; omega
          have := congrArg Fin.val (σ.injective (Fin.ext (hval.trans ihk.symm)))
          dsimp at this; omega
      rw [blocksPerm_apply, dite_eq_left hx]
      have hj_eq : (⟨x.val / q, (Nat.div_lt_iff_lt_mul hq).mpr hx⟩ : Fin m) = j := rfl
      rw [hj_eq, ite_eq_right hJ]
      have h1 := hdn (q - 1 - x.val % q) (by omega)
      have hx_eq : x = ⟨j.val * q + (q - 1 - (q - 1 - x.val % q)), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hx_eq, h1]
  · rw [blocksPerm_apply, dite_eq_right hx, hextra_fix x (not_lt.mp hx)]

/-! ### Determinant Term Evaluations -/

/-- Characteristic-matrix determinant contribution of `sCycle m q s hs` when `2 ≤ s`. -/
theorem sCycle_term_eq {m q s : ℕ} (hm : 0 < m) (hq : 0 < q) (hs : (m - 1) * q < s)
    (hs2 : 2 ≤ s) (hnot1 : ¬ (m = 1 ∧ s = q)) (β : Fin m → ℝ) :
    ((Equiv.Perm.sign (sCycle m q s hs) : ℤ) : ℝ[X]) *
        ∏ i : Fin (max (m * q) s),
          (realizingMatrix m q s β).charmatrix i (sCycle m q s hs i) =
      - Polynomial.X ^ (max (m * q) s - s) * Polynomial.C (∏ j : Fin m, (1 - β j)) := by
  let n₀ := max (m * q) s
  have hmq_pos : 0 < m * q := Nat.mul_pos hm hq
  have hmq_le : m * q ≤ n₀ := le_max_left _ _
  have hs_le : s ≤ n₀ := le_max_right _ _
  have hsplit : (n₀ - s) + s = n₀ := Nat.sub_add_cancel hs_le
  let e : Fin (n₀ - s) ⊕ Fin s ≃ Fin n₀ := finSumFinEquiv.trans (finCongr hsplit)
  rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
  have hlow : ∏ t : Fin (n₀ - s),
      (realizingMatrix m q s β).charmatrix (e (Sum.inl t))
        (sCycle m q s hs (e (Sum.inl t))) = Polynomial.X ^ (n₀ - s) := by
    calc ∏ t : Fin (n₀ - s),
          (realizingMatrix m q s β).charmatrix (e (Sum.inl t))
            (sCycle m q s hs (e (Sum.inl t)))
        = ∏ _t : Fin (n₀ - s), (Polynomial.X : ℝ[X]) := by
          refine Finset.prod_congr rfl fun t _ ↦ ?_
          have ht_val : (e (Sum.inl t)).val = t.val := by simp [e]
          have ht_lt : t.val < n₀ - s := t.isLt
          have hsmq : s < m * q := by
            by_contra hge
            have : n₀ = s := max_eq_right (not_lt.mp hge)
            omega
          have hn₀_eq : n₀ = m * q := max_eq_left hsmq.le
          have hd_lt_q : m * q - s < q := by
            have hmul : m * q = (m - 1) * q + q := by
              rw [← Nat.add_one_mul, Nat.sub_add_cancel hm]
            omega
          have hs_eq : sCycle m q s hs (e (Sum.inl t)) = e (Sum.inl t) :=
            Fin.ext (by rw [sCycle_apply_le hs hsmq.le, ite_eq_left (by rw [ht_val]; omega)])
          rw [hs_eq, Matrix.charmatrix_apply_eq]
          have hA0 : realizingMatrix m q s β (e (Sum.inl t)) (e (Sum.inl t)) = 0 := by
            have hlt_mq : (e (Sum.inl t)).val < m * q := by omega
            have hk_lt : (e (Sum.inl t)).val % q + 1 < q := by
              rw [ht_val, Nat.mod_eq_of_lt (by omega)]; omega
            rw [realizingMatrix_apply_inner hlt_mq hk_lt, ite_eq_right (by omega)]
          rw [hA0, Polynomial.C_0, sub_zero]
      _ = Polynomial.X ^ (n₀ - s) := by simp
  have hns_le_tail : ∀ j : Fin m, n₀ - s ≤ j.val * q + (q - 1) := fun j ↦ by
    by_cases hsmq : s ≤ m * q
    · have hn₀_eq : n₀ = m * q := max_eq_left hsmq
      have hmul1 : m * q = (m - 1) * q + q := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hm]
      omega
    · have : n₀ = s := max_eq_right (not_le.mp hsmq).le
      omega
  let tailIdx : Fin m → Fin s := fun j ↦
    ⟨j.val * q + (q - 1) - (n₀ - s), by
      have hmul : (j.val + 1) * q ≤ m * q := Nat.mul_le_mul_right q j.isLt
      rw [Nat.add_mul, one_mul] at hmul
      have h1 := hns_le_tail j
      omega⟩
  have htailIdx_inj : Function.Injective tailIdx := fun j₁ j₂ heq ↦ by
    have hv := congrArg Fin.val heq
    dsimp [tailIdx] at hv
    have h1 := hns_le_tail j₁
    have h2 := hns_le_tail j₂
    have hmul : j₁.val * q = j₂.val * q := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hq hmul)
  have hhigh : ∏ t : Fin s,
      (realizingMatrix m q s β).charmatrix (e (Sum.inr t))
        (sCycle m q s hs (e (Sum.inr t))) =
      (-1 : ℝ[X]) ^ s * Polynomial.C (∏ j : Fin m, (1 - β j)) := by
    let g : Fin s → ℝ[X] := fun t ↦
      if ht : (n₀ - s) + t.val < m * q ∧ ((n₀ - s) + t.val) % q + 1 = q then
        Polynomial.C (1 - β ⟨((n₀ - s) + t.val) / q, (Nat.div_lt_iff_lt_mul hq).mpr ht.1⟩)
      else 1
    have hfactor : ∀ t : Fin s,
        (realizingMatrix m q s β).charmatrix (e (Sum.inr t))
          (sCycle m q s hs (e (Sum.inr t))) = (-1 : ℝ[X]) * g t := fun t ↦ by
      have ht_val : (e (Sum.inr t)).val = (n₀ - s) + t.val := by simp [e]
      have ht_isLt : t.val < s := t.isLt
      have hsc_val : (sCycle m q s hs (e (Sum.inr t))).val =
          if (n₀ - s) + t.val + 1 < n₀ then (n₀ - s) + t.val + 1 else n₀ - s := by
        rw [sCycle_apply hs, ht_val, ite_eq_right (by omega)]
      have hne : sCycle m q s hs (e (Sum.inr t)) ≠ e (Sum.inr t) := fun heq ↦ by
        have hv := congrArg Fin.val heq
        rw [hsc_val, ht_val] at hv
        split_ifs at hv <;> omega
      rw [Matrix.charmatrix_apply_ne _ _ _ hne.symm]
      have hA : realizingMatrix m q s β (e (Sum.inr t))
          (sCycle m q s hs (e (Sum.inr t))) =
          if ht : (n₀ - s) + t.val < m * q ∧ ((n₀ - s) + t.val) % q + 1 = q then
            1 - β ⟨((n₀ - s) + t.val) / q, (Nat.div_lt_iff_lt_mul hq).mpr ht.1⟩
          else 1 := by
        by_cases hmq : (n₀ - s) + t.val < m * q
        · have hj : ((n₀ - s) + t.val) / q < m := (Nat.div_lt_iff_lt_mul hq).mpr hmq
          by_cases hmod : ((n₀ - s) + t.val) % q + 1 < q
          · rw [realizingMatrix_apply_inner (by rw [ht_val]; exact hmq)
              (by rw [ht_val]; exact hmod),
              dite_eq_right (by rintro ⟨_, hm1⟩; omega)]
            have hlt_n₀ : (n₀ - s) + t.val + 1 < n₀ := by
              have hdiv := Nat.div_add_mod ((n₀ - s) + t.val) q
              rw [mul_comm q _] at hdiv
              have hmul : (((n₀ - s) + t.val) / q + 1) * q ≤ m * q :=
                Nat.mul_le_mul_right q hj
              rw [Nat.add_mul, one_mul] at hmul; omega
            rw [ite_eq_left (by rw [hsc_val, ht_val, ite_eq_left hlt_n₀])]
          · have hmod_lt := Nat.mod_lt ((n₀ - s) + t.val) hq
            have hmod_eq : ((n₀ - s) + t.val) % q + 1 = q := by omega
            have hj' : (e (Sum.inr t)).val / q < m := by rw [ht_val]; exact hj
            rw [realizingMatrix_apply_tail (by rw [ht_val]; exact hmq)
              (by rw [ht_val]; exact hmod) hj',
              dite_eq_left ⟨hmq, hmod_eq⟩]
            have htarg_eq : realizingNextTarget m q s (((n₀ - s) + t.val) / q) =
                (sCycle m q s hs (e (Sum.inr t))).val := by
              rw [realizingNextTarget_def, hsc_val]
              have hdiv : (((n₀ - s) + t.val) / q) * q + ((n₀ - s) + t.val) % q =
                  (n₀ - s) + t.val := by rw [mul_comm]; exact Nat.div_add_mod _ _
              by_cases hj1 : ((n₀ - s) + t.val) / q + 1 < m
              · have hlt_n₀ : (n₀ - s) + t.val + 1 < n₀ := by
                  have hmul : (((n₀ - s) + t.val) / q + 1) * q < m * q :=
                    Nat.mul_lt_mul_of_pos_right hj1 hq
                  rw [Nat.add_mul, one_mul] at hmul
                  exact lt_of_lt_of_le (by omega) hmq_le
                rw [ite_eq_left hj1, ite_eq_left hlt_n₀, Nat.add_mul, one_mul]; omega
              · have hjeq : ((n₀ - s) + t.val) / q = m - 1 := by omega
                have hum : (n₀ - s) + t.val = m * q - 1 := by
                  have hmul : m * q = (m - 1) * q + q := by
                    rw [← Nat.add_one_mul, Nat.sub_add_cancel hm]
                  have hmq_mod : ((n₀ - s) + t.val) % q = q - 1 := by omega
                  rw [hjeq, hmq_mod] at hdiv
                  omega
                rw [ite_eq_right hj1, hum]
                by_cases hsmq : s ≤ m * q
                · have : n₀ = m * q := max_eq_left hsmq
                  rw [ite_eq_left hsmq, ite_eq_right (by omega)]; omega
                · have : n₀ = s := max_eq_right (not_le.mp hsmq).le
                  rw [ite_eq_right hsmq, ite_eq_left (by omega)]; omega
            have hne_head : (sCycle m q s hs (e (Sum.inr t))).val ≠
                (((n₀ - s) + t.val) / q) * q := by
              rw [← htarg_eq, realizingNextTarget_def]
              split_ifs with hj1 hsmq
              · intro h; nlinarith
              · have hjeq : ((n₀ - s) + t.val) / q = m - 1 := by omega
                rw [hjeq]
                by_cases hm1 : m = 1
                · have hne_qs : s ≠ q := fun heq ↦ hnot1 ⟨hm1, heq⟩
                  rw [hm1, one_mul] at hsmq
                  rw [hm1, Nat.sub_self, zero_mul, one_mul]
                  omega
                · have hmul : m * q = (m - 1) * q + q := by
                    rw [← Nat.add_one_mul, Nat.sub_add_cancel hm]
                  have : q ≤ (m - 1) * q := Nat.le_mul_of_pos_left q (by omega)
                  omega
              · have hjeq : ((n₀ - s) + t.val) / q = m - 1 := by omega
                rw [hjeq]
                have hmul : m * q = (m - 1) * q + q := by
                  rw [← Nat.add_one_mul, Nat.sub_add_cancel hm]
                omega
            rw [ite_eq_right (by simpa [ht_val] using hne_head),
              ite_eq_left (by simpa [ht_val] using htarg_eq.symm), zero_add]
            have hfin_eq : (⟨(e (Sum.inr t)).val / q, hj'⟩ : Fin m) =
                ⟨((n₀ - s) + t.val) / q, hj⟩ := Fin.ext (by simp [ht_val])
            rw [hfin_eq]
        · have hsmq : m * q < s := by omega
          have hn₀_eq : n₀ = s := max_eq_right hsmq.le
          rw [realizingMatrix_apply_extra (by rw [ht_val]; omega),
            dite_eq_right (by rintro ⟨h, _⟩; omega)]
          rw [ite_eq_left]
          rw [hsc_val, ht_val]
          split_ifs with h1 <;> omega
      rw [hA]
      dsimp only [g]
      split_ifs <;> simp [Polynomial.C_1]
    simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    congr 1
    have hg_img : ∀ t : Fin s, t ∉ Finset.univ.image tailIdx → g t = 1 := fun t ht ↦ by
      dsimp only [g]
      rw [dite_eq_right]
      rintro ⟨hmq, hmod⟩
      apply ht
      rw [Finset.mem_image]
      have hj : ((n₀ - s) + t.val) / q < m := (Nat.div_lt_iff_lt_mul hq).mpr hmq
      refine ⟨⟨((n₀ - s) + t.val) / q, hj⟩, Finset.mem_univ _, Fin.ext ?_⟩
      dsimp [tailIdx]
      have hdiv : (((n₀ - s) + t.val) / q) * q + ((n₀ - s) + t.val) % q =
          (n₀ - s) + t.val := by rw [mul_comm]; exact Nat.div_add_mod _ _
      omega
    rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image tailIdx))
        fun t _ ht ↦ hg_img t ht,
      Finset.prod_image fun j₁ _ j₂ _ h ↦ htailIdx_inj h]
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have h1 := hns_le_tail j
    have hmul : (j.val + 1) * q ≤ m * q := Nat.mul_le_mul_right q j.isLt
    rw [Nat.add_mul, one_mul] at hmul
    have hsum_eq : (n₀ - s) + (tailIdx j).val = j.val * q + (q - 1) := by
      dsimp [tailIdx]; omega
    have hdiv : ((n₀ - s) + (tailIdx j).val) / q = j.val := by
      rw [hsum_eq]; exact mul_add_div_eq (by omega)
    have hmod : ((n₀ - s) + (tailIdx j).val) % q + 1 = q := by
      rw [hsum_eq, mul_add_mod_eq (by omega)]; omega
    have hlt_mq : (n₀ - s) + (tailIdx j).val < m * q := by omega
    dsimp only [g]
    rw [dite_eq_left ⟨hlt_mq, hmod⟩]
    have hfin_eq : (⟨((n₀ - s) + (tailIdx j).val) / q,
        (Nat.div_lt_iff_lt_mul hq).mpr hlt_mq⟩ : Fin m) = j := Fin.ext hdiv
    rw [hfin_eq]
  rw [hlow, hhigh, sign_sCycle hs]
  have hs1 : (((-1 : ℤˣ) ^ (s - 1) : ℤˣ) : ℤ) = (-1 : ℤ) ^ (s - 1) := by simp
  push_cast
  have hsign : (-1 : ℝ[X]) ^ (s - 1) * (-1 : ℝ[X]) ^ s = -1 := by
    have hs_pos : 0 < s := lt_of_le_of_lt (Nat.zero_le _) hs
    rw [← pow_add, show s - 1 + s = 2 * (s - 1) + 1 by omega, pow_add, pow_mul]
    norm_num
  calc (-1 : ℝ[X]) ^ (s - 1) * (Polynomial.X ^ (n₀ - s) *
        ((-1 : ℝ[X]) ^ s * Polynomial.C (∏ j : Fin m, (1 - β j))))
      = ((-1 : ℝ[X]) ^ (s - 1) * (-1 : ℝ[X]) ^ s) *
          (Polynomial.X ^ (n₀ - s) * Polynomial.C (∏ j : Fin m, (1 - β j))) := by ring
    _ = - Polynomial.X ^ (n₀ - s) * Polynomial.C (∏ j : Fin m, (1 - β j)) := by
          rw [hsign]; ring

/-- Characteristic-matrix determinant contribution of `blocksPerm m q s hq J` when `2 ≤ s`. -/
theorem blocksPerm_term_eq {m q s : ℕ} (hm : 0 < m) (hq2 : 2 ≤ q) (hs : (m - 1) * q < s)
    (hs2 : 2 ≤ s) (hnot1 : ¬ (m = 1 ∧ s = q)) (β : Fin m → ℝ) (J : Finset (Fin m)) :
    ((Equiv.Perm.sign (blocksPerm m q s (by omega) J) : ℤ) : ℝ[X]) *
        ∏ i : Fin (max (m * q) s),
          (realizingMatrix m q s β).charmatrix i (blocksPerm m q s (by omega) J i) =
      (-1 : ℝ[X]) ^ J.card * Polynomial.X ^ (max (m * q) s - q * J.card) *
        Polynomial.C (∏ j ∈ J, β j) := by
  have hq : 0 < q := by omega
  let n₀ := max (m * q) s
  have hdiag0 : ∀ i : Fin n₀, realizingMatrix m q s β i i = 0 := fun i ↦ by
    by_cases hi : i.val < m * q
    · by_cases hk : i.val % q + 1 < q
      · rw [realizingMatrix_apply_inner hi hk, ite_eq_right (by omega)]
      · have hj : i.val / q < m := (Nat.div_lt_iff_lt_mul hq).mpr hi
        have hdiv : (i.val / q) * q + i.val % q = i.val := by
          rw [mul_comm]; exact Nat.div_add_mod i.val q
        have hmod := Nat.mod_lt i.val hq
        have hne1 : i.val ≠ (i.val / q) * q := by omega
        have hne2 : i.val ≠ realizingNextTarget m q s (i.val / q) := by
          rw [realizingNextTarget_def]
          split_ifs with hj1 hsmq
          · have : i.val < (i.val / q + 1) * q := by
              rw [Nat.add_mul, one_mul]; omega
            omega
          · have hjeq : i.val / q = m - 1 := by omega
            have hmul : m * q = (m - 1) * q + q := by
              rw [← Nat.add_one_mul, Nat.sub_add_cancel hm]
            have hmod_eq : i.val % q = q - 1 := by omega
            have hi_eq : i.val = m * q - 1 := by
              rw [hjeq, hmod_eq] at hdiv; omega
            omega
          · omega
        rw [realizingMatrix_apply_tail hi hk hj, ite_eq_right hne1, ite_eq_right hne2, add_zero]
    · rw [realizingMatrix_apply_extra (not_lt.mp hi)]
      have hmq_pos : 0 < m * q := Nat.mul_pos hm hq
      rw [ite_eq_right (by split_ifs <;> omega)]
  have hsplit : m * q + (n₀ - m * q) = n₀ := Nat.add_sub_cancel' (le_max_left _ _)
  let e : Fin (m * q) ⊕ Fin (n₀ - m * q) ≃ Fin n₀ := finSumFinEquiv.trans (finCongr hsplit)
  rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
  have hhigh : ∏ i : Fin (n₀ - m * q),
      (realizingMatrix m q s β).charmatrix (e (Sum.inr i))
        (blocksPerm m q s hq J (e (Sum.inr i))) = Polynomial.X ^ (n₀ - m * q) := by
    calc ∏ i : Fin (n₀ - m * q),
          (realizingMatrix m q s β).charmatrix (e (Sum.inr i))
            (blocksPerm m q s hq J (e (Sum.inr i)))
        = ∏ _i : Fin (n₀ - m * q), (Polynomial.X : ℝ[X]) :=
          Finset.prod_congr rfl fun i _ ↦ by
            have hfix : blocksPerm m q s hq J (e (Sum.inr i)) = e (Sum.inr i) :=
              Fin.ext (by rw [blocksPerm_apply, dite_eq_right (by simp [e])])
            rw [hfix, Matrix.charmatrix_apply_eq, hdiag0, Polynomial.C_0, sub_zero]
      _ = Polynomial.X ^ (n₀ - m * q) := by simp
  let eProd : Fin m × Fin q ≃ Fin (m * q) := finProdFinEquiv
  have hlow : ∏ i : Fin (m * q),
      (realizingMatrix m q s β).charmatrix (e (Sum.inl i))
        (blocksPerm m q s hq J (e (Sum.inl i))) =
      ∏ j : Fin m, if j ∈ J then (-1 : ℝ[X]) ^ q * Polynomial.C (β j) else Polynomial.X ^ q := by
    rw [← Equiv.prod_comp eProd, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hmul : (j.val + 1) * q ≤ m * q := Nat.mul_le_mul_right q j.isLt
    rw [Nat.add_mul, one_mul] at hmul
    have hidx : ∀ k : Fin q, (e (Sum.inl (eProd (j, k)))).val = j.val * q + k.val := fun k ↦ by
      simp [e, eProd, mul_comm q j.val, add_comm k.val]
    have hdiv_k : ∀ k : Fin q, (e (Sum.inl (eProd (j, k)))).val / q = j.val := fun k ↦ by
      rw [hidx k]; exact mul_add_div_eq k.isLt
    have hmod_k : ∀ k : Fin q, (e (Sum.inl (eProd (j, k)))).val % q = k.val := fun k ↦ by
      rw [hidx k]; exact mul_add_mod_eq k.isLt
    by_cases hJ : j ∈ J
    · rw [ite_eq_left hJ]
      have hfactor : ∀ k : Fin q,
          (realizingMatrix m q s β).charmatrix (e (Sum.inl (eProd (j, k))))
            (blocksPerm m q s hq J (e (Sum.inl (eProd (j, k))))) =
          (-1 : ℝ[X]) * (if k.val + 1 < q then 1 else Polynomial.C (β j)) := fun k ↦ by
        have hi_lt : (e (Sum.inl (eProd (j, k)))).val < m * q := by rw [hidx]; omega
        have hbp_val : (blocksPerm m q s hq J (e (Sum.inl (eProd (j, k))))).val =
            if k.val + 1 < q then j.val * q + k.val + 1 else j.val * q := by
          rw [blocksPerm_apply, dite_eq_left hi_lt]
          have hj_eq : (⟨(e (Sum.inl (eProd (j, k)))).val / q,
              (Nat.div_lt_iff_lt_mul hq).mpr hi_lt⟩ : Fin m) = j := Fin.ext (hdiv_k k)
          rw [hj_eq, ite_eq_left hJ, hmod_k k, hdiv_k k, hidx k]
        have hne : blocksPerm m q s hq J (e (Sum.inl (eProd (j, k)))) ≠
            e (Sum.inl (eProd (j, k))) := fun heq ↦ by
          have hv := congrArg Fin.val heq
          rw [hbp_val, hidx k] at hv
          split_ifs at hv <;> omega
        rw [Matrix.charmatrix_apply_ne _ _ _ hne.symm]
        by_cases hk : k.val + 1 < q
        · have hk' : (e (Sum.inl (eProd (j, k)))).val % q + 1 < q := by
            rw [hmod_k]; exact hk
          rw [realizingMatrix_apply_inner hi_lt hk',
            ite_eq_left (by rw [hbp_val, hidx, ite_eq_left hk]),
            ite_eq_left hk, Polynomial.C_1, mul_one]
        · have hk' : ¬ (e (Sum.inl (eProd (j, k)))).val % q + 1 < q := by
            rw [hmod_k]; exact hk
          have hj_div : (e (Sum.inl (eProd (j, k)))).val / q < m := by
            rw [hdiv_k]; exact j.isLt
          have hne_next : (blocksPerm m q s hq J (e (Sum.inl (eProd (j, k))))).val ≠
              realizingNextTarget m q s ((e (Sum.inl (eProd (j, k)))).val / q) := by
            rw [hbp_val, ite_eq_right hk, hdiv_k, realizingNextTarget_def]
            split_ifs with hj1 hsmq
            · intro h; nlinarith
            · have hjeq : j.val = m - 1 := by omega
              rw [hjeq]
              by_cases hm1 : m = 1
              · rw [hm1, one_mul] at hsmq
                have hne_qs : s ≠ q := fun heq ↦ hnot1 ⟨hm1, heq⟩
                rw [hm1, Nat.sub_self, zero_mul]; omega
              · have hhm : m * q = (m - 1) * q + q := by
                  rw [← Nat.add_one_mul, Nat.sub_add_cancel hm]
                have : q ≤ (m - 1) * q := Nat.le_mul_of_pos_left q (by omega)
                omega
            · have hjeq : j.val = m - 1 := by omega
              rw [hjeq]
              have hhm : m * q = (m - 1) * q + q := by
                rw [← Nat.add_one_mul, Nat.sub_add_cancel hm]
              omega
          rw [realizingMatrix_apply_tail hi_lt hk' hj_div,
            ite_eq_left (by rw [hbp_val, ite_eq_right hk, hdiv_k]),
            ite_eq_right hne_next, add_zero, ite_eq_right hk]
          have : (⟨(e (Sum.inl (eProd (j, k)))).val / q, hj_div⟩ : Fin m) = j :=
            Fin.ext (hdiv_k k)
          rw [this]; ring
      simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      congr 1
      rw [Finset.prod_eq_single ⟨q - 1, by omega⟩]
      · simp [show ¬ q - 1 + 1 < q by omega]
      · intro k _ hkne
        have : k.val + 1 < q := by
          have := k.isLt
          have : k.val ≠ q - 1 := fun h ↦ hkne (Fin.ext h)
          omega
        simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [ite_eq_right hJ]
      calc ∏ k : Fin q,
            (realizingMatrix m q s β).charmatrix (e (Sum.inl (eProd (j, k))))
              (blocksPerm m q s hq J (e (Sum.inl (eProd (j, k)))))
          = ∏ _k : Fin q, (Polynomial.X : ℝ[X]) :=
            Finset.prod_congr rfl fun k _ ↦ by
              have hi_lt : (e (Sum.inl (eProd (j, k)))).val < m * q := by rw [hidx]; omega
              have hj_eq : (⟨(e (Sum.inl (eProd (j, k)))).val / q,
                  (Nat.div_lt_iff_lt_mul hq).mpr hi_lt⟩ : Fin m) = j := Fin.ext (hdiv_k k)
              have hfix : blocksPerm m q s hq J (e (Sum.inl (eProd (j, k)))) =
                  e (Sum.inl (eProd (j, k))) :=
                Fin.ext (by rw [blocksPerm_apply, dite_eq_left hi_lt, hj_eq, ite_eq_right hJ])
              rw [hfix, Matrix.charmatrix_apply_eq, hdiag0, Polynomial.C_0, sub_zero]
        _ = Polynomial.X ^ q := by simp
  have hprod_split :
      (∏ j : Fin m, if j ∈ J then (-1 : ℝ[X]) ^ q * Polynomial.C (β j) else Polynomial.X ^ q) =
      (-1 : ℝ[X]) ^ (q * J.card) * Polynomial.X ^ (q * (m - J.card)) *
        Polynomial.C (∏ j ∈ J, β j) := by
    have hsplit_J := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin m))
      (fun j ↦ j ∈ J)
      (fun j ↦ if j ∈ J then (-1 : ℝ[X]) ^ q * Polynomial.C (β j) else Polynomial.X ^ q)
    rw [← hsplit_J]
    have h1 : ∏ j ∈ Finset.univ.filter (fun j ↦ j ∈ J),
        (if j ∈ J then (-1 : ℝ[X]) ^ q * Polynomial.C (β j) else Polynomial.X ^ q) =
        (-1 : ℝ[X]) ^ (q * J.card) * Polynomial.C (∏ j ∈ J, β j) := by
      have hf : Finset.univ.filter (fun j : Fin m ↦ j ∈ J) = J := by ext; simp
      rw [hf, Finset.prod_congr rfl fun j hj ↦ ite_eq_left hj, Finset.prod_mul_distrib,
        Finset.prod_const, ← pow_mul, map_prod]
    have h2 : ∏ j ∈ Finset.univ.filter (fun j ↦ ¬ j ∈ J),
        (if j ∈ J then (-1 : ℝ[X]) ^ q * Polynomial.C (β j) else Polynomial.X ^ q) =
        Polynomial.X ^ (q * (m - J.card)) := by
      have hf : Finset.univ.filter (fun j : Fin m ↦ ¬ j ∈ J) = Finset.univ \ J := by
        ext; simp
      rw [hf, Finset.prod_congr rfl fun j hj ↦ ite_eq_right (Finset.mem_sdiff.mp hj).2,
        Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, ← pow_mul]
    rw [h1, h2]; ring
  rw [hlow, hhigh, hprod_split, sign_blocksPerm]
  push_cast
  have hJ_le : J.card ≤ m := (Finset.card_le_univ J).trans_eq (Fintype.card_fin m)
  have hmq_le_n : m * q ≤ n₀ := le_max_left _ _
  have hsign : (-1 : ℝ[X]) ^ (J.card * (q - 1)) * (-1 : ℝ[X]) ^ (q * J.card) =
      (-1 : ℝ[X]) ^ J.card := by
    have hexp : J.card * (q - 1) + q * J.card = 2 * (J.card * (q - 1)) + J.card := by
      zify [hq]; ring
    rw [← pow_add (-1 : ℝ[X]), hexp, pow_add (-1 : ℝ[X]), pow_mul (-1 : ℝ[X])]
    simp
  have hX : (Polynomial.X : ℝ[X]) ^ (q * (m - J.card)) * Polynomial.X ^ (n₀ - m * q) =
      Polynomial.X ^ (n₀ - q * J.card) := by
    rw [← pow_add]; congr 1
    have hmul_sub : q * (m - J.card) = m * q - q * J.card := by
      rw [Nat.mul_sub, mul_comm q m]
    have hle1 : q * J.card ≤ m * q := by
      rw [mul_comm m q]; exact Nat.mul_le_mul_left q hJ_le
    omega
  calc (-1 : ℝ[X]) ^ (J.card * (q - 1)) *
        (((-1 : ℝ[X]) ^ (q * J.card) * Polynomial.X ^ (q * (m - J.card)) *
          Polynomial.C (∏ j ∈ J, β j)) * Polynomial.X ^ (n₀ - m * q))
      = ((-1 : ℝ[X]) ^ (J.card * (q - 1)) * (-1 : ℝ[X]) ^ (q * J.card)) *
          (Polynomial.X ^ (q * (m - J.card)) * Polynomial.X ^ (n₀ - m * q)) *
          Polynomial.C (∏ j ∈ J, β j) := by ring
    _ = (-1 : ℝ[X]) ^ J.card * Polynomial.X ^ (n₀ - q * J.card) *
          Polynomial.C (∏ j ∈ J, β j) := by rw [hsign, hX]

end Papers.arxiv_2609_26058
