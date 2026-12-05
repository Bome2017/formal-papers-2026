module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Maga, "On the approximation of
   permutons", arXiv:2605.02298 (v1), https://arxiv.org/abs/2605.02298. Original paper copyright
   (c) 2026 Balázs Maga, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-!
# Grid Discrepancy Bounds for the Figure 2 Permuton Example

This module establishes the piecewise-bilinear cell-overlap identities and grid-convexity bounds
on `[0, 1/2]^2` and `[1/2, 1]^2` used to evaluate the exact `8 × 8` rectangle distance of the
Figure 2 permutation `π' = 12345768` to the Figure 1–2 mixture permuton `μ` in Balázs Maga,
*On the approximation of permutons*.

## Main declarations

* `Papers.«arxiv-2605.02298».fig2PiPrime`: the permutation `π' = 12345768` (`Equiv.Perm (Fin 8)`).
* `Papers.«arxiv-2605.02298».fig1_diag_diff_bounds`: sharp discrepancy bounds `[-1/16, 1/16]`
  (and `[0, 1/32]` when anchored at `(1/2, 1/2)`) for the diagonal block `[0, 1/2]^2`.
* `Papers.«arxiv-2605.02298».fig1_diag_mass_eq_sum`: additive cell decomposition of diagonal mass
  on `[0, 1/2]^2`.
* `Papers.«arxiv-2605.02298».fig1_up_piPrime_bounds`: sharp discrepancy bounds `[-1/8, 1/8]`
  (and `[-3/32, 0]` when anchored at `(1/2, 1/2)`) for `fig2PiPrime` on `[1/2, 1]^2`.

## Source correspondence

* Figure 2 (`π' = 12345768`) -> `fig2PiPrime`, `fig1_diag_diff_bounds`, `fig1_up_piPrime_bounds`
-/

public section

namespace Papers.arxiv_2605_02298

/-- Concrete permutation `π' = 12345768` (0-indexed `![0, 1, 2, 3, 4, 6, 5, 7]`). -/
@[expose] def fig2PiPrime : Equiv.Perm (Fin 8) where
  toFun := ![0, 1, 2, 3, 4, 6, 5, 7]
  invFun := ![0, 1, 2, 3, 4, 6, 5, 7]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- Evaluation of `fig2PiPrime` on `Fin 8`. -/
@[simp, grind =]
theorem fig2PiPrime_apply (i : Fin 8) : fig2PiPrime i = ![0, 1, 2, 3, 4, 6, 5, 7] i := rfl

/-- Diagonal-block discrepancy decomposition and uniform bound `[-1/16, 1/16]` on `[0, 1/2]^2`,
sharpening to `[0, 1/32]` when `v₁ = v₂ = 1/2`. -/
theorem fig1_diag_diff_bounds {u₁ v₁ u₂ v₂ : ℝ}
    (_hu₁ : 0 ≤ u₁) (_huv₁ : u₁ ≤ v₁) (_hv₁ : v₁ ≤ 1 / 2)
    (_hu₂ : 0 ≤ u₂) (_huv₂ : u₂ ≤ v₂) (_hv₂ : v₂ ≤ 1 / 2) :
    let d := fun i : Fin 4 ↦
      max 0 (min (min v₁ v₂) (((i : ℝ) + 1) / 8) - max (max u₁ u₂) ((i : ℝ) / 8)) -
        8 * (max 0 (min v₁ (((i : ℝ) + 1) / 8) - max u₁ ((i : ℝ) / 8)) *
          max 0 (min v₂ (((i : ℝ) + 1) / 8) - max u₂ ((i : ℝ) / 8)))
    (∑ i : Fin 4, d i) ∈ Set.Icc (-1 / 16 : ℝ) (1 / 16) ∧
      (v₁ = 1 / 2 → v₂ = 1 / 2 → (∑ i : Fin 4, d i) ∈ Set.Icc (0 : ℝ) (1 / 32)) := by
  intro d
  have hterm_bnd : ∀ i : Fin 4, d i ∈ Set.Icc (-1 / 32 : ℝ) (1 / 32) := by
    intro i
    dsimp [d]
    set p := (i : ℝ) / 8
    set q := ((i : ℝ) + 1) / 8
    set A := max 0 (min v₁ q - max u₁ p)
    set B := max 0 (min v₂ q - max u₂ p)
    set L := max 0 (min (min v₁ v₂) q - max (max u₁ u₂) p)
    have hqp : q - p = 1 / 8 := by dsimp [p, q]; ring
    have hA0 : 0 ≤ A := le_max_left _ _
    have hB0 : 0 ≤ B := le_max_left _ _
    have hL0 : 0 ≤ L := le_max_left _ _
    have hA1 : A ≤ 1 / 8 := max_le (by norm_num) (by
      have h1 : min v₁ q ≤ q := min_le_right _ _
      have h2 : p ≤ max u₁ p := le_max_right _ _
      linarith)
    have hB1 : B ≤ 1 / 8 := max_le (by norm_num) (by
      have h1 : min v₂ q ≤ q := min_le_right _ _
      have h2 : p ≤ max u₂ p := le_max_right _ _
      linarith)
    have hLA : L ≤ A :=
      max_le (le_max_left _ _) (le_trans (sub_le_sub (min_le_min (min_le_left _ _) le_rfl)
        (max_le_max (le_max_left _ _) le_rfl)) (le_max_right _ _))
    have hLB : L ≤ B :=
      max_le (le_max_left _ _) (le_trans (sub_le_sub (min_le_min (min_le_right _ _) le_rfl)
        (max_le_max (le_max_right _ _) le_rfl)) (le_max_right _ _))
    have hhi : L - 8 * (A * B) ≤ 1 / 32 := by
      have hAB : L * L ≤ A * B := mul_le_mul hLA hLB hL0 hA0
      have hsq : 0 ≤ (L - 1 / 16) ^ 2 := sq_nonneg _
      nlinarith
    have hlo : -1 / 32 ≤ L - 8 * (A * B) := by
      by_cases hLpos : 0 < L
      · have hsum : A + B ≤ 1 / 8 + L := by
          have hL_eq : L = min (min v₁ v₂) q - max (max u₁ u₂) p := by
            rcases le_total 0 (min (min v₁ v₂) q - max (max u₁ u₂) p) with h | h
            · exact max_eq_right h
            · dsimp [L] at hLpos; rw [max_eq_left h] at hLpos; linarith
          have h1 : max u₁ p < min v₁ q := by
            have := hLpos; rw [hL_eq] at this
            linarith [min_le_min (min_le_left v₁ v₂) (le_refl q),
              max_le_max (le_max_left u₁ u₂) (le_refl p)]
          have h2 : max u₂ p < min v₂ q := by
            have := hLpos; rw [hL_eq] at this
            linarith [min_le_min (min_le_right v₁ v₂) (le_refl q),
              max_le_max (le_max_right u₁ u₂) (le_refl p)]
          have hA_eq : A = min v₁ q - max u₁ p := max_eq_right (sub_nonneg.mpr h1.le)
          have hB_eq : B = min v₂ q - max u₂ p := max_eq_right (sub_nonneg.mpr h2.le)
          rw [hA_eq, hB_eq, hL_eq]
          have hmin : min (min v₁ v₂) q = min (min v₁ q) (min v₂ q) := by
            rcases le_total v₁ v₂ with hv | hv
            · rw [min_eq_left hv, min_eq_left (min_le_min hv le_rfl)]
            · rw [min_eq_right hv, min_eq_right (min_le_min hv le_rfl)]
          have hmax : max (max u₁ u₂) p = max (max u₁ p) (max u₂ p) := by
            rcases le_total u₁ u₂ with hu | hu
            · rw [max_eq_right hu, max_eq_right (max_le_max hu le_rfl)]
            · rw [max_eq_left hu, max_eq_left (max_le_max hu le_rfl)]
          rw [hmin, hmax]
          have hmax_v : max (min v₁ q) (min v₂ q) ≤ q :=
            max_le (min_le_right v₁ q) (min_le_right v₂ q)
          have hmin_u : p ≤ min (max u₁ p) (max u₂ p) :=
            le_min (le_max_right u₁ p) (le_max_right u₂ p)
          linarith [min_add_max (min v₁ q) (min v₂ q), min_add_max (max u₁ p) (max u₂ p)]
        have hAM : 4 * (A * B) ≤ (A + B) ^ 2 := by nlinarith [sq_nonneg (A - B)]
        have hL8 : L ≤ 1 / 8 := hLA.trans hA1
        nlinarith
      · have hL0' : L = 0 := le_antisymm (not_lt.mp hLpos) hL0
        have hsum : A + B ≤ 1 / 8 := by
          by_cases hApos : 0 < A
          · by_cases hBpos : 0 < B
            · have hA_eq : A = min v₁ q - max u₁ p := by
                rcases le_total 0 (min v₁ q - max u₁ p) with h | h
                · exact max_eq_right h
                · dsimp [A] at hApos; rw [max_eq_left h] at hApos; linarith
              have hB_eq : B = min v₂ q - max u₂ p := by
                rcases le_total 0 (min v₂ q - max u₂ p) with h | h
                · exact max_eq_right h
                · dsimp [B] at hBpos; rw [max_eq_left h] at hBpos; linarith
              have hL_le0 : min (min v₁ v₂) q ≤ max (max u₁ u₂) p := by
                rcases le_total 0 (min (min v₁ v₂) q - max (max u₁ u₂) p) with h | h
                · dsimp [L] at hL0'; rw [max_eq_right h] at hL0'; linarith
                · linarith
              rw [hA_eq, hB_eq]
              have h1m : min (min v₁ v₂) q = min (min v₁ q) (min v₂ q) := by
                rcases le_total v₁ v₂ with h | h
                · rw [min_eq_left h, min_eq_left (min_le_min h le_rfl)]
                · rw [min_eq_right h, min_eq_right (min_le_min h le_rfl)]
              have h2m : max (max u₁ u₂) p = max (max u₁ p) (max u₂ p) := by
                rcases le_total u₁ u₂ with h | h
                · rw [max_eq_right h, max_eq_right (max_le_max h le_rfl)]
                · rw [max_eq_left h, max_eq_left (max_le_max h le_rfl)]
              rw [h1m, h2m] at hL_le0
              rcases le_total (min v₁ q) (min v₂ q) with hv | hv <;>
                rcases le_total (max u₁ p) (max u₂ p) with hu | hu
              · rw [min_eq_left hv, max_eq_right hu] at hL_le0
                linarith [min_le_right v₂ q, le_max_right u₁ p]
              · rw [min_eq_left hv, max_eq_left hu] at hL_le0; linarith
              · rw [min_eq_right hv, max_eq_right hu] at hL_le0; linarith
              · rw [min_eq_right hv, max_eq_left hu] at hL_le0
                linarith [min_le_right v₁ q, le_max_right u₂ p]
            · have hB0' : B = 0 := le_antisymm (not_lt.mp hBpos) hB0
              rw [hB0', add_zero]; exact hA1
          · have hA0' : A = 0 := le_antisymm (not_lt.mp hApos) hA0
            rw [hA0', zero_add]; exact hB1
        rw [hL0', zero_sub]
        have hAM : 4 * (A * B) ≤ (A + B) ^ 2 := by nlinarith [sq_nonneg (A - B)]
        nlinarith
    exact ⟨hlo, hhi⟩
  have hfull_zero : ∀ i : Fin 4,
      (u₁ ≤ (i : ℝ) / 8 ∧ ((i : ℝ) + 1) / 8 ≤ v₁) ∨
      (u₂ ≤ (i : ℝ) / 8 ∧ ((i : ℝ) + 1) / 8 ≤ v₂) → d i = 0 := by
    intro i hi
    dsimp [d]
    set p := (i : ℝ) / 8
    set q := ((i : ℝ) + 1) / 8
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hmin1 : min v₁ q = q := min_eq_right h2
      have hmax1 : max u₁ p = p := max_eq_right h1
      have hA : max 0 (min v₁ q - max u₁ p) = 1 / 8 := by
        rw [hmin1, hmax1]; have : q - p = 1 / 8 := by dsimp [p, q]; ring
        rw [this, max_eq_right (by norm_num)]
      have hminM : min (min v₁ v₂) q = min v₂ q := by
        rcases le_total v₂ q with h | h
        · have hm : min (min v₁ v₂) q = min v₁ v₂ := min_eq_left (min_le_of_right_le h)
          rw [hm, min_eq_left h]
          exact min_eq_right (h.trans h2)
        · rw [min_eq_right (le_min h2 h), min_eq_right h]
      have hmaxM : max (max u₁ u₂) p = max u₂ p := by
        rcases le_total u₂ p with h | h
        · rw [max_eq_right (max_le h1 h), max_eq_right h]
        · have hm : max (max u₁ u₂) p = max u₁ u₂ := max_eq_left (le_max_of_le_right h)
          rw [hm, max_eq_left h]
          exact max_eq_right (h1.trans h)
      rw [hA, hminM, hmaxM]
      ring
    · have hmin2 : min v₂ q = q := min_eq_right h2
      have hmax2 : max u₂ p = p := max_eq_right h1
      have hB : max 0 (min v₂ q - max u₂ p) = 1 / 8 := by
        rw [hmin2, hmax2]; have : q - p = 1 / 8 := by dsimp [p, q]; ring
        rw [this, max_eq_right (by norm_num)]
      have hminM : min (min v₁ v₂) q = min v₁ q := by
        rcases le_total v₁ q with h | h
        · have hm : min (min v₁ v₂) q = min v₁ v₂ := min_eq_left (min_le_of_left_le h)
          rw [hm, min_eq_left h]
          exact min_eq_left (h.trans h2)
        · rw [min_eq_right (le_min h h2), min_eq_right h]
      have hmaxM : max (max u₁ u₂) p = max u₁ p := by
        rcases le_total u₁ p with h | h
        · rw [max_eq_right (max_le h h1), max_eq_right h]
        · have hm : max (max u₁ u₂) p = max u₁ u₂ := max_eq_left (le_max_of_le_left h)
          rw [hm, max_eq_left h]
          exact max_eq_left (h1.trans h)
      rw [hB, hminM, hmaxM]
      ring
  have hactive_zero : ∀ i : Fin 4, d i ≠ 0 →
      (u₁ < ((i : ℝ) + 1) / 8 ∧ (i : ℝ) / 8 < v₁) ∧
      (u₂ < ((i : ℝ) + 1) / 8 ∧ (i : ℝ) / 8 < v₂) := by
    intro i hne
    by_contra hnot
    apply hne
    dsimp [d]
    set p := (i : ℝ) / 8
    set q := ((i : ℝ) + 1) / 8
    have hA0 : ¬ (u₁ < q ∧ p < v₁) → max 0 (min v₁ q - max u₁ p) = 0 := by
      intro h; apply max_eq_left; rw [not_and_or, not_lt, not_lt] at h
      rcases h with h1 | h1
      · exact sub_nonpos.mpr ((min_le_right _ _).trans (h1.trans (le_max_left _ _)))
      · exact sub_nonpos.mpr ((min_le_left _ _).trans (h1.trans (le_max_right _ _)))
    have hB0 : ¬ (u₂ < q ∧ p < v₂) → max 0 (min v₂ q - max u₂ p) = 0 := by
      intro h; apply max_eq_left; rw [not_and_or, not_lt, not_lt] at h
      rcases h with h1 | h1
      · exact sub_nonpos.mpr ((min_le_right _ _).trans (h1.trans (le_max_left _ _)))
      · exact sub_nonpos.mpr ((min_le_left _ _).trans (h1.trans (le_max_right _ _)))
    have hL0 : ¬ ((u₁ < q ∧ p < v₁) ∧ (u₂ < q ∧ p < v₂)) →
        max 0 (min (min v₁ v₂) q - max (max u₁ u₂) p) = 0 := by
      intro h; apply max_eq_left; rw [not_and_or] at h
      rcases h with h1 | h2
      · rw [not_and_or, not_lt, not_lt] at h1
        rcases h1 with h1' | h1'
        · exact sub_nonpos.mpr
            ((min_le_right _ _).trans (h1'.trans (le_max_of_le_left (le_max_left _ _))))
        · exact sub_nonpos.mpr
            ((min_le_of_left_le (min_le_left _ _)).trans (h1'.trans (le_max_right _ _)))
      · rw [not_and_or, not_lt, not_lt] at h2
        rcases h2 with h2' | h2'
        · exact sub_nonpos.mpr
            ((min_le_right _ _).trans (h2'.trans (le_max_of_le_left (le_max_right _ _))))
        · exact sub_nonpos.mpr
            ((min_le_of_left_le (min_le_right _ _)).trans (h2'.trans (le_max_right _ _)))
    rw [not_and_or] at hnot
    rcases hnot with h1 | h2
    · rw [hA0 h1, hL0 (fun h ↦ h1 h.1)]; ring
    · rw [hB0 h2, hL0 (fun h ↦ h2 h.2)]; ring
  have hcard_le_two : (Finset.univ.filter fun i : Fin 4 ↦ d i ≠ 0).card ≤ 2 := by
    let S := Finset.univ.filter fun i : Fin 4 ↦ d i ≠ 0
    by_contra hgt
    push Not at hgt
    have h3 : 3 ≤ S.card := hgt
    obtain ⟨i₁, i₂, i₃, hi₁, hi₂, hi₃, h12, h13⟩ :
        ∃ a b c : Fin 4, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ a < b ∧ b < c := by
      have hcard_pos : 0 < S.card := by omega
      let a := S.min' (Finset.card_pos.mp hcard_pos)
      let S' := S.erase a
      have hS'_card : 2 ≤ S'.card := by rw [Finset.card_erase_of_mem (Finset.min'_mem _ _)]; omega
      let b := S'.min' (Finset.card_pos.mp (by omega))
      let S'' := S'.erase b
      have hS''_card : 1 ≤ S''.card := by rw [Finset.card_erase_of_mem (Finset.min'_mem _ _)]; omega
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < S''.card)
      have hbS' := Finset.min'_mem S' (Finset.card_pos.mp (by omega))
      have haS := Finset.min'_mem S (Finset.card_pos.mp hcard_pos)
      have hba : a < b := lt_of_le_of_ne (Finset.min'_le S b (Finset.mem_of_mem_erase hbS'))
        (Finset.ne_of_mem_erase hbS').symm
      have hcb : b < c := lt_of_le_of_ne (Finset.min'_le S' c (Finset.mem_of_mem_erase hc))
        (Finset.ne_of_mem_erase hc).symm
      exact ⟨a, b, c, haS, Finset.mem_of_mem_erase hbS',
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc), hba, hcb⟩
    have ha_act := hactive_zero i₁ (Finset.mem_filter.mp hi₁).2
    have hc_act := hactive_zero i₃ (Finset.mem_filter.mp hi₃).2
    have hb_full : (u₁ ≤ (i₂ : ℝ) / 8 ∧ ((i₂ : ℝ) + 1) / 8 ≤ v₁) := by
      have h12' : ((i₁ : ℝ) + 1) / 8 ≤ (i₂ : ℝ) / 8 := by
        have : (i₁ : ℕ) + 1 ≤ (i₂ : ℕ) := Nat.succ_le_of_lt h12
        exact div_le_div_of_nonneg_right (by exact_mod_cast this) (by norm_num)
      have h23' : ((i₂ : ℝ) + 1) / 8 ≤ (i₃ : ℝ) / 8 := by
        have : (i₂ : ℕ) + 1 ≤ (i₃ : ℕ) := Nat.succ_le_of_lt h13
        exact div_le_div_of_nonneg_right (by exact_mod_cast this) (by norm_num)
      exact ⟨ha_act.1.1.le.trans h12', h23'.trans hc_act.1.2.le⟩
    exact (Finset.mem_filter.mp hi₂).2 (hfull_zero i₂ (Or.inl hb_full))
  refine ⟨?_, fun hv1 hv2 ↦ ?_⟩
  · have hsum_split : ∑ i : Fin 4, d i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ d i ≠ 0), d i := by
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with h <;> simp_all
    have hsum_abs : |∑ i : Fin 4, d i| ≤ 1 / 16 := by
      rw [hsum_split]
      calc |∑ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ d i ≠ 0), d i|
          ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ d i ≠ 0), |d i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin 4 ↦ d i ≠ 0), (1 / 32 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hbnd := hterm_bnd i
            exact abs_le.mpr ⟨by linarith [hbnd.1], by linarith [hbnd.2]⟩
        _ ≤ (2 : ℝ) * (1 / 32 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hle2 : ((Finset.univ.filter fun i : Fin 4 ↦ d i ≠ 0).card : ℝ) ≤ 2 := by
              exact_mod_cast hcard_le_two
            exact mul_le_mul_of_nonneg_right hle2 (by norm_num)
        _ = 1 / 16 := by norm_num
    have hpair := abs_le.mp hsum_abs
    exact ⟨by linarith [hpair.1], by linarith [hpair.2]⟩
  · have hnonneg : ∀ i : Fin 4, 0 ≤ d i := fun i ↦ by
      dsimp [d]
      set p := (i : ℝ) / 8
      set q := ((i : ℝ) + 1) / 8
      have hq4 : q ≤ 1 / 2 := by
        dsimp [q]; rw [div_le_iff₀ (by norm_num)]
        have : (i : ℝ) + 1 ≤ 4 := by exact_mod_cast Nat.succ_le_of_lt i.isLt
        linarith
      rw [hv1, hv2, min_self, min_eq_right hq4]
      set x := max 0 (q - max u₁ p)
      set y := max 0 (q - max u₂ p)
      have hx0 : 0 ≤ x := le_max_left _ _
      have hy0 : 0 ≤ y := le_max_left _ _
      have hx8 : x ≤ 1 / 8 := max_le (by norm_num) (by
        have : p ≤ max u₁ p := le_max_right _ _
        dsimp [p, q] at *; linarith)
      have hy8 : y ≤ 1 / 8 := max_le (by norm_num) (by
        have : p ≤ max u₂ p := le_max_right _ _
        dsimp [p, q] at *; linarith)
      have hmin_eq : max 0 (q - max (max u₁ u₂) p) = min x y := by
        have hmax_assoc : max (max u₁ u₂) p = max (max u₁ p) (max u₂ p) := by
          rcases le_total u₁ u₂ with hu | hu
          · rw [max_eq_right hu, max_eq_right (max_le_max hu le_rfl)]
          · rw [max_eq_left hu, max_eq_left (max_le_max hu le_rfl)]
        rw [hmax_assoc]
        rcases le_total (max u₁ p) (max u₂ p) with h | h
        · rw [max_eq_right h]
          exact (min_eq_right (max_le_max le_rfl (sub_le_sub_left h q))).symm
        · rw [max_eq_left h]
          exact (min_eq_left (max_le_max le_rfl (sub_le_sub_left h q))).symm
      rw [hmin_eq]
      rcases le_total x y with hxy | hxy
      · rw [min_eq_left hxy]; nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hy8)]
      · rw [min_eq_right hxy]; nlinarith [mul_nonneg hy0 (sub_nonneg.mpr hx8)]
    have hcard_le_one : (Finset.univ.filter fun i : Fin 4 ↦ d i ≠ 0).card ≤ 1 := by
      let S := Finset.univ.filter fun i : Fin 4 ↦ d i ≠ 0
      by_contra hgt
      push Not at hgt
      have h2 : 2 ≤ S.card := hgt
      let a := S.min' (Finset.card_pos.mp (by omega))
      let S' := S.erase a
      have hS'_pos : 0 < S'.card := by rw [Finset.card_erase_of_mem (Finset.min'_mem _ _)]; omega
      let b := S'.min' (Finset.card_pos.mp hS'_pos)
      have haS := Finset.min'_mem S (Finset.card_pos.mp (by omega))
      have hbS' := Finset.min'_mem S' (Finset.card_pos.mp hS'_pos)
      have hab : a < b := lt_of_le_of_ne (Finset.min'_le S b (Finset.mem_of_mem_erase hbS'))
        (Finset.ne_of_mem_erase hbS').symm
      have ha_act := hactive_zero a (Finset.mem_filter.mp haS).2
      have hba : ((a : ℝ) + 1) / 8 ≤ (b : ℝ) / 8 := by
        have : (a : ℕ) + 1 ≤ (b : ℕ) := Nat.succ_le_of_lt hab
        exact div_le_div_of_nonneg_right (by exact_mod_cast this) (by norm_num)
      have hb_q : ((b : ℝ) + 1) / 8 ≤ 1 / 2 := by
        have hbn : (b : ℕ) + 1 ≤ 4 := Nat.succ_le_of_lt b.isLt
        have hbr : (b : ℝ) + 1 ≤ 4 := by exact_mod_cast hbn
        linarith
      have hb_full : (u₁ ≤ (b : ℝ) / 8 ∧ ((b : ℝ) + 1) / 8 ≤ v₁) :=
        ⟨ha_act.1.1.le.trans hba, hv1 ▸ hb_q⟩
      exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hbS')).2
        (hfull_zero b (Or.inl hb_full))
    refine ⟨Finset.sum_nonneg fun i _ ↦ hnonneg i, ?_⟩
    have hsum_split : ∑ i : Fin 4, d i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ d i ≠ 0), d i := by
      symm; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs with h <;> simp_all
    rw [hsum_split]
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ d i ≠ 0), d i
        ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin 4 ↦ d i ≠ 0), (1 / 32 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ (hterm_bnd i).2
      _ ≤ (1 : ℝ) * (1 / 32 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hle1 : ((Finset.univ.filter fun i : Fin 4 ↦ d i ≠ 0).card : ℝ) ≤ 1 := by
            exact_mod_cast hcard_le_one
          exact mul_le_mul_of_nonneg_right hle1 (by norm_num)
      _ = 1 / 32 := by norm_num

/-- Exact sum decomposition of the `[0, 1/2]^2` diagonal mass `max 0 (min v₁ v₂ - max u₁ u₂)`. -/
theorem fig1_diag_mass_eq_sum {u₁ v₁ u₂ v₂ : ℝ}
    (hu₁ : 0 ≤ u₁) (_huv₁ : u₁ ≤ v₁) (hv₁ : v₁ ≤ 1 / 2)
    (_hu₂ : 0 ≤ u₂) (_huv₂ : u₂ ≤ v₂) (_hv₂ : v₂ ≤ 1 / 2) :
    max 0 (min v₁ v₂ - max u₁ u₂) =
      ∑ i : Fin 4,
        max 0 (min (min v₁ v₂) (((i : ℝ) + 1) / 8) - max (max u₁ u₂) ((i : ℝ) / 8)) := by
  set x := max u₁ u₂
  set y := min v₁ v₂
  have hx0 : 0 ≤ x := le_max_of_le_left hu₁
  have hy1 : y ≤ 1 / 2 := (min_le_left _ _).trans hv₁
  have hpart : ∀ j : ℕ, j ≤ 4 →
      max 0 (min y ((j : ℝ) / 8) - x) =
        ∑ i : Fin 4, if (i : ℕ) < j then
          max 0 (min y (((i : ℝ) + 1) / 8) - max x ((i : ℝ) / 8)) else 0 := by
    intro j hj
    induction j with
    | zero =>
      simp only [Nat.cast_zero, zero_div, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero]
      exact max_eq_left (sub_nonpos.mpr ((min_le_right _ _).trans hx0))
    | succ j ih =>
      have hj4 : j ≤ 4 := by omega
      have hsingle : max 0 (min y (((j : ℝ) + 1) / 8) - max x ((j : ℝ) / 8)) =
          ∑ i : Fin 4, if (i : ℕ) = j then
            max 0 (min y (((i : ℝ) + 1) / 8) - max x ((i : ℝ) / 8)) else 0 := by
        let j4 : Fin 4 := ⟨j, by omega⟩
        rw [Finset.sum_eq_single j4]
        · simp [j4]
        · intro b _ hb
          have hb_ne : (b : ℕ) ≠ j := fun h ↦ hb (Fin.ext h)
          simp [hb_ne]
        · intro h; exact absurd (Finset.mem_univ j4) h
      have hstep : ∑ i : Fin 4, (if (i : ℕ) < j + 1 then
            max 0 (min y (((i : ℝ) + 1) / 8) - max x ((i : ℝ) / 8)) else 0) =
          (∑ i : Fin 4, (if (i : ℕ) < j then
            max 0 (min y (((i : ℝ) + 1) / 8) - max x ((i : ℝ) / 8)) else 0)) +
            max 0 (min y (((j : ℝ) + 1) / 8) - max x ((j : ℝ) / 8)) := by
        rw [hsingle, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases lt_trichotomy (i : ℕ) j with h | h | h
        · have hne : (i : ℕ) ≠ j := ne_of_lt h
          simp [h, Nat.lt_succ_of_lt h, hne]
        · simp [h]
        · have h1 : ¬ (i : ℕ) < j := by omega
          have h2 : ¬ (i : ℕ) < j + 1 := by omega
          have hne : (i : ℕ) ≠ j := by omega
          simp [h1, h2, hne]
      rw [hstep, ← ih hj4]
      push_cast
      rcases le_total x ((j : ℝ) / 8) with hxj | hxj
      · rcases le_total y ((j : ℝ) / 8) with hyj | hyj
        · have h1 : min y ((j : ℝ) / 8) = y := min_eq_left hyj
          have h2 : min y (((j : ℝ) + 1) / 8) = y := min_eq_left (by linarith)
          have h3 : y - max x ((j : ℝ) / 8) ≤ 0 := by linarith [le_max_right x ((j : ℝ) / 8)]
          rw [h1, h2, max_eq_left h3, add_zero]
        · have h1 : min y ((j : ℝ) / 8) = (j : ℝ) / 8 := min_eq_right hyj
          have h2 : max x ((j : ℝ) / 8) = (j : ℝ) / 8 := max_eq_right hxj
          have h3 : min y (((j : ℝ) + 1) / 8) - (j : ℝ) / 8 ≥ 0 :=
            sub_nonneg.mpr (le_min hyj (by linarith))
          rw [h1, h2, max_eq_right (sub_nonneg.mpr hxj), max_eq_right h3]
          rcases le_total y (((j : ℝ) + 1) / 8) with hyj1 | hyj1
          · rw [min_eq_left hyj1, max_eq_right (sub_nonneg.mpr (hxj.trans hyj))]
            ring
          · rw [min_eq_right hyj1, max_eq_right (sub_nonneg.mpr (by linarith))]
            ring
      · have h1 : min y ((j : ℝ) / 8) - x ≤ 0 := sub_nonpos.mpr ((min_le_right _ _).trans hxj)
        rw [max_eq_left h1, zero_add, max_eq_left hxj]
  have h4 := hpart 4 le_rfl
  have hmin4 : min y (((4 : ℕ) : ℝ) / 8) = y := min_eq_left (by norm_num; exact hy1)
  rw [hmin4] at h4
  simpa using h4

private lemma interval_sum_eq_sub {u v : ℝ} (hu : 1 / 2 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    ∑ i : Fin 4,
        max 0 (min v (((i : ℝ) + 5) / 8) - max u (((i : ℝ) + 4) / 8)) =
      v - u := by
  have hpart : ∀ j : ℕ, j ≤ 4 →
      (∑ i : Fin 4, if (i : ℕ) < j then
          max 0 (min v (((i : ℝ) + 5) / 8) - max u (((i : ℝ) + 4) / 8)) else 0) =
        max 0 (min v (((j : ℝ) + 4) / 8) - u) := by
    intro j hj
    induction j with
    | zero =>
      simp only [Nat.cast_zero, zero_add, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero]
      have hmin : min v (4 / 8 : ℝ) - u ≤ 0 :=
        sub_nonpos.mpr ((min_le_right _ _).trans (by linarith))
      exact (max_eq_left hmin).symm
    | succ j ih =>
      have hj4 : j ≤ 4 := by omega
      have hsingle : max 0 (min v (((j : ℝ) + 5) / 8) - max u (((j : ℝ) + 4) / 8)) =
          ∑ i : Fin 4, if (i : ℕ) = j then
            max 0 (min v (((i : ℝ) + 5) / 8) - max u (((i : ℝ) + 4) / 8)) else 0 := by
        let j4 : Fin 4 := ⟨j, by omega⟩
        rw [Finset.sum_eq_single j4]
        · simp [j4]
        · intro b _ hb
          have hb_ne : (b : ℕ) ≠ j := fun h ↦ hb (Fin.ext h)
          simp [hb_ne]
        · intro h; exact absurd (Finset.mem_univ j4) h
      have hstep : ∑ i : Fin 4, (if (i : ℕ) < j + 1 then
            max 0 (min v (((i : ℝ) + 5) / 8) - max u (((i : ℝ) + 4) / 8)) else 0) =
          (∑ i : Fin 4, (if (i : ℕ) < j then
            max 0 (min v (((i : ℝ) + 5) / 8) - max u (((i : ℝ) + 4) / 8)) else 0)) +
            max 0 (min v (((j : ℝ) + 5) / 8) - max u (((j : ℝ) + 4) / 8)) := by
        rw [hsingle, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases lt_trichotomy (i : ℕ) j with h | h | h
        · have hne : (i : ℕ) ≠ j := ne_of_lt h
          simp [h, Nat.lt_succ_of_lt h, hne]
        · simp [h]
        · have h1 : ¬ (i : ℕ) < j := by omega
          have h2 : ¬ (i : ℕ) < j + 1 := by omega
          have hne : (i : ℕ) ≠ j := by omega
          simp [h1, h2, hne]
      rw [hstep, ih hj4]
      push_cast
      rcases le_total u (((j : ℝ) + 4) / 8) with huj | huj
      · rcases le_total v (((j : ℝ) + 4) / 8) with hvj | hvj
        · have h1 : min v (((j : ℝ) + 4) / 8) = v := min_eq_left hvj
          have h2 : min v (((j : ℝ) + 1 + 4) / 8) = v := min_eq_left (by linarith)
          have h3 : min v (((j : ℝ) + 5) / 8) = v := min_eq_left (by linarith)
          have h4 : v - max u (((j : ℝ) + 4) / 8) ≤ 0 := by
            linarith [le_max_right u (((j : ℝ) + 4) / 8)]
          rw [h1, h2, h3, max_eq_left h4, add_zero]
        · have h1 : min v (((j : ℝ) + 4) / 8) = ((j : ℝ) + 4) / 8 := min_eq_right hvj
          have h2 : max u (((j : ℝ) + 4) / 8) = ((j : ℝ) + 4) / 8 := max_eq_right huj
          rw [h1, h2, max_eq_right (sub_nonneg.mpr huj)]
          rcases le_total v (((j : ℝ) + 5) / 8) with hvj1 | hvj1
          · have h3 : min v (((j : ℝ) + 5) / 8) = v := min_eq_left hvj1
            have h4 : min v (((j : ℝ) + 1 + 4) / 8) = v := min_eq_left (by linarith)
            rw [h3, h4, max_eq_right (sub_nonneg.mpr hvj),
              max_eq_right (sub_nonneg.mpr (huj.trans hvj))]
            ring
          · have h3 : min v (((j : ℝ) + 5) / 8) = ((j : ℝ) + 5) / 8 := min_eq_right hvj1
            have h4 : min v (((j : ℝ) + 1 + 4) / 8) = ((j : ℝ) + 1 + 4) / 8 :=
              min_eq_right (by linarith)
            rw [h3, h4, max_eq_right (sub_nonneg.mpr (by linarith)),
              max_eq_right (sub_nonneg.mpr (by linarith))]
            ring
      · have h1 : min v (((j : ℝ) + 4) / 8) - u ≤ 0 :=
          sub_nonpos.mpr ((min_le_right _ _).trans huj)
        rw [max_eq_left h1, zero_add, max_eq_left huj]
        congr 2
        ring_nf
  have h4 := hpart 4 le_rfl
  norm_num at h4
  rw [min_eq_left hv, max_eq_right (sub_nonneg.mpr huv)] at h4
  simpa using h4

private lemma overlap_linear_in_Icc {a b : ℝ} (ha : 1 / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (f : Fin 4 → ℝ) {lo hi : ℝ}
    (hgrid_f : ∀ i₁ i₂ : Fin 5, i₁ ≤ i₂ →
      (∑ k : Fin 4, max 0 (min (((i₂ : ℝ) + 4) / 8) (((k : ℝ) + 5) / 8) -
        max (((i₁ : ℝ) + 4) / 8) (((k : ℝ) + 4) / 8)) * f k) ∈ Set.Icc lo hi) :
    (∑ k : Fin 4, max 0 (min b (((k : ℝ) + 5) / 8) -
      max a (((k : ℝ) + 4) / 8)) * f k) ∈ Set.Icc lo hi := by
  have hcell_locate : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 1,
      ∃ m : Fin 4, ((m : ℝ) + 4) / 8 ≤ x ∧ x ≤ ((m : ℝ) + 5) / 8 := by
    intro x hx
    rcases le_or_gt x (5 / 8) with h5 | h5
    · exact ⟨0, by norm_num; exact hx.1, by norm_num; exact h5⟩
    · rcases le_or_gt x (6 / 8) with h6 | h6
      · exact ⟨1, by norm_num; exact h5.le, by norm_num; linarith⟩
      · rcases le_or_gt x (7 / 8) with h7 | h7
        · exact ⟨2, by norm_num; linarith, by norm_num; exact h7⟩
        · exact ⟨3, by norm_num; exact h7.le, by norm_num; exact hx.2⟩
  by_cases heq_ab : a = b
  · subst heq_ab
    have h0 := hgrid_f 0 0 le_rfl
    have h0' : (∑ k : Fin 4, max 0 (min ((((0 : Fin 5) : ℝ) + 4) / 8) (((k : ℝ) + 5) / 8) -
        max ((((0 : Fin 5) : ℝ) + 4) / 8) (((k : ℝ) + 4) / 8)) * f k) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have : min ((((0 : Fin 5) : ℝ) + 4) / 8) (((k : ℝ) + 5) / 8) -
          max ((((0 : Fin 5) : ℝ) + 4) / 8) (((k : ℝ) + 4) / 8) ≤ 0 :=
        sub_nonpos.mpr ((min_le_left _ _).trans (le_max_left _ _))
      rw [max_eq_left this, zero_mul]
    rw [h0'] at h0
    have hsum0 : (∑ k : Fin 4, max 0 (min a (((k : ℝ) + 5) / 8) -
        max a (((k : ℝ) + 4) / 8)) * f k) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have : min a (((k : ℝ) + 5) / 8) - max a (((k : ℝ) + 4) / 8) ≤ 0 :=
        sub_nonpos.mpr ((min_le_left _ _).trans (le_max_left _ _))
      rw [max_eq_left this, zero_mul]
    rwa [hsum0]
  · obtain ⟨m₁, hm₁_lo, hm₁_hi⟩ := hcell_locate a ⟨ha, hab.trans hb⟩
    obtain ⟨m₂, hm₂_lo, hm₂_hi⟩ := hcell_locate b ⟨ha.trans hab, hb⟩
    have hm_le : m₁ ≤ m₂ := by
      by_contra hlt
      push Not at hlt
      have hgap : ((m₂ : ℝ) + 5) / 8 ≤ ((m₁ : ℝ) + 4) / 8 :=
        div_le_div_of_nonneg_right (by exact_mod_cast (by omega : m₂.1 + 5 ≤ m₁.1 + 4))
          (by norm_num)
      exact heq_ab (le_antisymm hab (hm₂_hi.trans (hgap.trans hm₁_lo)))
    by_cases heq_m : m₁ = m₂
    · have hm₂_hi' : b ≤ ((m₁ : ℝ) + 5) / 8 := heq_m ▸ hm₂_hi
      set t := 8 * (b - a)
      have ht0 : 0 ≤ t := by dsimp [t]; linarith
      have ht1 : t ≤ 1 := by dsimp [t]; linarith
      have hw : ∀ k : Fin 4,
          max 0 (min b (((k : ℝ) + 5) / 8) - max a (((k : ℝ) + 4) / 8)) =
            t * max 0 (min (((m₁ : ℝ) + 5) / 8) (((k : ℝ) + 5) / 8) -
              max (((m₁ : ℝ) + 4) / 8) (((k : ℝ) + 4) / 8)) := by
        intro k
        by_cases hk : k = m₁
        · rw [hk, min_eq_left hm₂_hi', max_eq_left hm₁_lo, min_self, max_self,
            max_eq_right (sub_nonneg.mpr hab)]
          have hdiff : ((m₁ : ℝ) + 5) / 8 - ((m₁ : ℝ) + 4) / 8 = 1 / 8 := by ring
          rw [hdiff, max_eq_right (by norm_num)]
          dsimp [t]; ring
        · have hne : (k : ℕ) < (m₁ : ℕ) ∨ (m₁ : ℕ) < (k : ℕ) :=
            lt_or_gt_of_ne (Fin.val_ne_of_ne hk)
          rcases hne with hlt | hgt
          · have hk1 : ((k : ℝ) + 5) / 8 ≤ ((m₁ : ℝ) + 4) / 8 :=
              div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k.1 + 5 ≤ m₁.1 + 4))
                (by norm_num)
            have hL : min b (((k : ℝ) + 5) / 8) - max a (((k : ℝ) + 4) / 8) ≤ 0 :=
              sub_nonpos.mpr
                ((min_le_right _ _).trans (hk1.trans (hm₁_lo.trans (le_max_left _ _))))
            have hR : min (((m₁ : ℝ) + 5) / 8) (((k : ℝ) + 5) / 8) -
                max (((m₁ : ℝ) + 4) / 8) (((k : ℝ) + 4) / 8) ≤ 0 :=
              sub_nonpos.mpr ((min_le_right _ _).trans (hk1.trans (le_max_left _ _)))
            rw [max_eq_left hL, max_eq_left hR, mul_zero]
          · have hk1 : ((m₁ : ℝ) + 5) / 8 ≤ ((k : ℝ) + 4) / 8 :=
              div_le_div_of_nonneg_right (by exact_mod_cast (by omega : m₁.1 + 5 ≤ k.1 + 4))
                (by norm_num)
            have hL : min b (((k : ℝ) + 5) / 8) - max a (((k : ℝ) + 4) / 8) ≤ 0 :=
              sub_nonpos.mpr
                ((min_le_left _ _).trans (hm₂_hi'.trans (hk1.trans (le_max_right _ _))))
            have hR : min (((m₁ : ℝ) + 5) / 8) (((k : ℝ) + 5) / 8) -
                max (((m₁ : ℝ) + 4) / 8) (((k : ℝ) + 4) / 8) ≤ 0 :=
              sub_nonpos.mpr ((min_le_left _ _).trans (hk1.trans (le_max_right _ _)))
            rw [max_eq_left hL, max_eq_left hR, mul_zero]
      have h0 := hgrid_f 0 0 le_rfl
      have h0' : (∑ k : Fin 4, max 0 (min ((((0 : Fin 5) : ℝ) + 4) / 8) (((k : ℝ) + 5) / 8) -
          max ((((0 : Fin 5) : ℝ) + 4) / 8) (((k : ℝ) + 4) / 8)) * f k) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have : min ((((0 : Fin 5) : ℝ) + 4) / 8) (((k : ℝ) + 5) / 8) -
            max ((((0 : Fin 5) : ℝ) + 4) / 8) (((k : ℝ) + 4) / 8) ≤ 0 :=
          sub_nonpos.mpr ((min_le_left _ _).trans (le_max_left _ _))
        rw [max_eq_left this, zero_mul]
      rw [h0'] at h0
      have h1 := hgrid_f m₁.castSucc m₁.succ (Fin.castSucc_le_succ m₁)
      have hsum_eq : (∑ k : Fin 4, max 0 (min b (((k : ℝ) + 5) / 8) -
            max a (((k : ℝ) + 4) / 8)) * f k) =
          t * (∑ k : Fin 4, max 0 (min ((((m₁.succ : Fin 5) : ℝ) + 4) / 8) (((k : ℝ) + 5) / 8) -
            max ((((m₁.castSucc : Fin 5) : ℝ) + 4) / 8) (((k : ℝ) + 4) / 8)) * f k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hc1 : ((((m₁.castSucc : Fin 5) : ℝ) + 4) / 8) = ((m₁ : ℝ) + 4) / 8 := by simp
        have hc2 : ((((m₁.succ : Fin 5) : ℝ) + 4) / 8) = ((m₁ : ℝ) + 5) / 8 := by simp; ring
        rw [hc1, hc2, hw k]; ring
      rw [hsum_eq]
      exact ⟨by nlinarith [h0.1, h1.1], by nlinarith [h0.2, h1.2]⟩
    · have hm_lt : m₁ < m₂ := lt_of_le_of_ne hm_le heq_m
      set s := 8 * (a - ((m₁ : ℝ) + 4) / 8)
      set t := 8 * (b - ((m₂ : ℝ) + 4) / 8)
      have hs0 : 0 ≤ s := by dsimp [s]; linarith
      have hs1 : s ≤ 1 := by dsimp [s]; linarith
      have ht0 : 0 ≤ t := by dsimp [t]; linarith
      have ht1 : t ≤ 1 := by dsimp [t]; linarith
      have hconv_w : ∀ k : Fin 4,
          max 0 (min b (((k : ℝ) + 5) / 8) - max a (((k : ℝ) + 4) / 8)) =
            (1 - s) * (1 - t) * max 0 (min (((m₂ : ℝ) + 4) / 8) (((k : ℝ) + 5) / 8) -
              max (((m₁ : ℝ) + 4) / 8) (((k : ℝ) + 4) / 8)) +
            s * (1 - t) * max 0 (min (((m₂ : ℝ) + 4) / 8) (((k : ℝ) + 5) / 8) -
              max (((m₁ : ℝ) + 5) / 8) (((k : ℝ) + 4) / 8)) +
            (1 - s) * t * max 0 (min (((m₂ : ℝ) + 5) / 8) (((k : ℝ) + 5) / 8) -
              max (((m₁ : ℝ) + 4) / 8) (((k : ℝ) + 4) / 8)) +
            s * t * max 0 (min (((m₂ : ℝ) + 5) / 8) (((k : ℝ) + 5) / 8) -
              max (((m₁ : ℝ) + 5) / 8) (((k : ℝ) + 4) / 8)) := by
        intro k
        rcases lt_trichotomy k m₁ with hk1 | hkm1 | hk1
        · have hk_le : ((k : ℝ) + 5) / 8 ≤ ((m₁ : ℝ) + 4) / 8 :=
            div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k.1 + 5 ≤ m₁.1 + 4))
              (by norm_num)
          have h0 : ∀ x : ℝ, ((m₁ : ℝ) + 4) / 8 ≤ x → ∀ y : ℝ,
              max 0 (min y (((k : ℝ) + 5) / 8) - max x (((k : ℝ) + 4) / 8)) = 0 := by
            intro x hx y
            exact max_eq_left (sub_nonpos.mpr ((min_le_right _ _).trans
              (hk_le.trans (hx.trans (le_max_left _ _)))))
          rw [h0 a hm₁_lo b, h0 _ le_rfl _, h0 _ (by linarith) _, h0 _ le_rfl _,
            h0 _ (by linarith) _]
          ring
        · rw [hkm1]
          have h_end : ((m₁ : ℝ) + 5) / 8 ≤ ((m₂ : ℝ) + 4) / 8 :=
            div_le_div_of_nonneg_right (by exact_mod_cast (by omega : m₁.1 + 5 ≤ m₂.1 + 4))
              (by norm_num)
          have h_b : ((m₁ : ℝ) + 5) / 8 ≤ b := h_end.trans hm₂_lo
          have hm45 : max (((m₁ : ℝ) + 5) / 8) (((m₁ : ℝ) + 4) / 8) = ((m₁ : ℝ) + 5) / 8 :=
            max_eq_left (by linarith)
          rw [min_eq_right h_b, max_eq_left hm₁_lo,
            min_eq_right h_end, max_self, hm45,
            min_eq_right (h_end.trans (by linarith)),
            sub_self, max_self,
            show ((m₁ : ℝ) + 5) / 8 - ((m₁ : ℝ) + 4) / 8 = 1 / 8 by ring,
            max_eq_right (sub_nonneg.mpr hm₁_hi),
            max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 8)]
          dsimp [s, t]; ring
        · rcases lt_trichotomy k m₂ with hk2 | hkm2 | hk2
          · have ha_le : a ≤ ((k : ℝ) + 4) / 8 :=
              hm₁_hi.trans (div_le_div_of_nonneg_right
                (by exact_mod_cast (by omega : m₁.1 + 5 ≤ k.1 + 4)) (by norm_num))
            have ha0_le : ((m₁ : ℝ) + 4) / 8 ≤ ((k : ℝ) + 4) / 8 := hm₁_lo.trans ha_le
            have ha1_le : ((m₁ : ℝ) + 5) / 8 ≤ ((k : ℝ) + 4) / 8 :=
              div_le_div_of_nonneg_right (by exact_mod_cast (by omega : m₁.1 + 5 ≤ k.1 + 4))
                (by norm_num)
            have hb_ge : ((k : ℝ) + 5) / 8 ≤ ((m₂ : ℝ) + 4) / 8 :=
              div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k.1 + 5 ≤ m₂.1 + 4))
                (by norm_num)
            rw [min_eq_right (hb_ge.trans hm₂_lo), max_eq_right ha_le,
              min_eq_right hb_ge, max_eq_right ha0_le, max_eq_right ha1_le,
              min_eq_right (hb_ge.trans (by linarith))]
            have hdiff : ((k : ℝ) + 5) / 8 - ((k : ℝ) + 4) / 8 = 1 / 8 := by ring
            rw [hdiff, max_eq_right (by norm_num)]
            ring
          · rw [hkm2]
            have ha_le : a ≤ ((m₂ : ℝ) + 4) / 8 := hm₁_hi.trans (div_le_div_of_nonneg_right
              (by exact_mod_cast (by omega : m₁.1 + 5 ≤ m₂.1 + 4)) (by norm_num))
            have ha0_le : ((m₁ : ℝ) + 4) / 8 ≤ ((m₂ : ℝ) + 4) / 8 := hm₁_lo.trans ha_le
            have ha1_le : ((m₁ : ℝ) + 5) / 8 ≤ ((m₂ : ℝ) + 4) / 8 :=
              div_le_div_of_nonneg_right (by exact_mod_cast (by omega : m₁.1 + 5 ≤ m₂.1 + 4))
                (by norm_num)
            rw [min_eq_left hm₂_hi, max_eq_right ha_le,
              min_eq_left (by linarith), max_eq_right ha0_le, max_eq_right ha1_le,
              min_self, sub_self, max_self, max_eq_right (sub_nonneg.mpr hm₂_lo),
              show ((m₂ : ℝ) + 5) / 8 - ((m₂ : ℝ) + 4) / 8 = 1 / 8 by ring,
              max_eq_right (by norm_num)]
            dsimp [t]; ring
          · have hb_le : ((m₂ : ℝ) + 5) / 8 ≤ ((k : ℝ) + 4) / 8 :=
              div_le_div_of_nonneg_right (by exact_mod_cast (by omega : m₂.1 + 5 ≤ k.1 + 4))
                (by norm_num)
            have h0 : ∀ x : ℝ, ∀ y : ℝ, y ≤ ((m₂ : ℝ) + 5) / 8 →
                max 0 (min y (((k : ℝ) + 5) / 8) - max x (((k : ℝ) + 4) / 8)) = 0 := by
              intro x y hy
              exact max_eq_left (sub_nonpos.mpr
                ((min_le_left _ _).trans (hy.trans (hb_le.trans (le_max_right _ _)))))
            rw [h0 a b hm₂_hi, h0 _ _ (by linarith), h0 _ _ (by linarith), h0 _ _ le_rfl,
              h0 _ _ le_rfl]
            ring
      have h00 := hgrid_f m₁.castSucc m₂.castSucc
        (Fin.castSucc_le_castSucc_iff.mpr hm_lt.le)
      have h10 := hgrid_f m₁.succ m₂.castSucc (by
        change (m₁ : ℕ) + 1 ≤ (m₂ : ℕ); exact Nat.succ_le_of_lt hm_lt)
      have h01 := hgrid_f m₁.castSucc m₂.succ
        ((Fin.castSucc_le_castSucc_iff.mpr hm_lt.le).trans (Fin.castSucc_le_succ m₂))
      have h11 := hgrid_f m₁.succ m₂.succ (Fin.succ_le_succ_iff.mpr hm_lt.le)
      have hsum_eq : (∑ k : Fin 4, max 0 (min b (((k : ℝ) + 5) / 8) -
            max a (((k : ℝ) + 4) / 8)) * f k) =
          (1 - s) * (1 - t) * (∑ k : Fin 4, max 0 (min ((((m₂.castSucc : Fin 5) : ℝ) + 4) / 8)
            (((k : ℝ) + 5) / 8) - max ((((m₁.castSucc : Fin 5) : ℝ) + 4) / 8)
            (((k : ℝ) + 4) / 8)) * f k) +
          s * (1 - t) * (∑ k : Fin 4, max 0 (min ((((m₂.castSucc : Fin 5) : ℝ) + 4) / 8)
            (((k : ℝ) + 5) / 8) - max ((((m₁.succ : Fin 5) : ℝ) + 4) / 8)
            (((k : ℝ) + 4) / 8)) * f k) +
          (1 - s) * t * (∑ k : Fin 4, max 0 (min ((((m₂.succ : Fin 5) : ℝ) + 4) / 8)
            (((k : ℝ) + 5) / 8) - max ((((m₁.castSucc : Fin 5) : ℝ) + 4) / 8)
            (((k : ℝ) + 4) / 8)) * f k) +
          s * t * (∑ k : Fin 4, max 0 (min ((((m₂.succ : Fin 5) : ℝ) + 4) / 8)
            (((k : ℝ) + 5) / 8) - max ((((m₁.succ : Fin 5) : ℝ) + 4) / 8)
            (((k : ℝ) + 4) / 8)) * f k) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hc1 : ((((m₁.castSucc : Fin 5) : ℝ) + 4) / 8) = ((m₁ : ℝ) + 4) / 8 := by simp
        have hc2 : ((((m₁.succ : Fin 5) : ℝ) + 4) / 8) = ((m₁ : ℝ) + 5) / 8 := by simp; ring
        have hd1 : ((((m₂.castSucc : Fin 5) : ℝ) + 4) / 8) = ((m₂ : ℝ) + 4) / 8 := by simp
        have hd2 : ((((m₂.succ : Fin 5) : ℝ) + 4) / 8) = ((m₂ : ℝ) + 5) / 8 := by simp; ring
        rw [hc1, hc2, hd1, hd2, hconv_w k]
        ring
      rw [hsum_eq]
      have hw1 : 0 ≤ (1 - s) * (1 - t) := mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr ht1)
      have hw2 : 0 ≤ s * (1 - t) := mul_nonneg hs0 (sub_nonneg.mpr ht1)
      have hw3 : 0 ≤ (1 - s) * t := mul_nonneg (sub_nonneg.mpr hs1) ht0
      have hw4 : 0 ≤ s * t := mul_nonneg hs0 ht0
      constructor <;> nlinarith [h00.1, h00.2, h10.1, h10.2, h01.1, h01.2, h11.1, h11.2]

/-- Upper-block grid reduction for `fig2PiPrime`: on `[1/2, 1]^2`, the discrepancy of
`fig2PiPrime` lies in `[-1/8, 1/8]` globally and in `[-3/32, 0]` on rectangles anchored at
`(1/2, 1/2)`. -/
theorem fig1_up_piPrime_bounds {u₁ v₁ u₂ v₂ : ℝ}
    (hu₁ : 1 / 2 ≤ u₁) (huv₁ : u₁ ≤ v₁) (hv₁ : v₁ ≤ 1)
    (hu₂ : 1 / 2 ≤ u₂) (huv₂ : u₂ ≤ v₂) (hv₂ : v₂ ≤ 1) :
    let val : ℝ → ℝ → ℝ → ℝ → ℝ := fun a b c d ↦
      2 * (b - a) * (d - c) -
        8 * ∑ i : Fin 4,
          max 0 (min b (((i : ℝ) + 5) / 8) - max a (((i : ℝ) + 4) / 8)) *
            max 0 (min d ((((fig2PiPrime ⟨i.1 + 4, by omega⟩ : ℕ) : ℝ) + 1) / 8) -
              max c (((fig2PiPrime ⟨i.1 + 4, by omega⟩ : ℕ) : ℝ) / 8))
    val u₁ v₁ u₂ v₂ ∈ Set.Icc (-1 / 8 : ℝ) (1 / 8) ∧
      (u₁ = 1 / 2 → u₂ = 1 / 2 → val u₁ v₁ u₂ v₂ ∈ Set.Icc (-3 / 32 : ℝ) 0) := by
  intro val
  have hgrid : ∀ i₁ i₂ j₁ j₂ : Fin 5, i₁ ≤ i₂ → j₁ ≤ j₂ →
      val (((i₁ : ℝ) + 4) / 8) (((i₂ : ℝ) + 4) / 8)
          (((j₁ : ℝ) + 4) / 8) (((j₂ : ℝ) + 4) / 8) ∈ Set.Icc (-1 / 8 : ℝ) (1 / 8) ∧
        (i₁ = 0 → j₁ = 0 →
          val (((i₁ : ℝ) + 4) / 8) (((i₂ : ℝ) + 4) / 8)
              (((j₁ : ℝ) + 4) / 8) (((j₂ : ℝ) + 4) / 8) ∈ Set.Icc (-3 / 32 : ℝ) 0) := by
    let cellZ : ℤ → ℤ → ℤ → ℤ := fun a b p ↦ max 0 (min (b + 4) (p + 1) - max (a + 4) p)
    let valZ : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℤ := fun i₁ i₂ j₁ j₂ ↦
      2 * ((i₂ : ℤ) - (i₁ : ℤ)) * ((j₂ : ℤ) - (j₁ : ℤ)) -
        8 * (cellZ i₁ i₂ 4 * cellZ j₁ j₂ 4 +
             cellZ i₁ i₂ 5 * cellZ j₁ j₂ 6 +
             cellZ i₁ i₂ 6 * cellZ j₁ j₂ 5 +
             cellZ i₁ i₂ 7 * cellZ j₁ j₂ 7)
    have hcellZ_eq : ∀ (a b : Fin 5) (p : ℕ),
        max 0 (min (((b : ℝ) + 4) / 8) (((p : ℝ) + 1) / 8) -
          max (((a : ℝ) + 4) / 8) ((p : ℝ) / 8)) = (cellZ a b p : ℝ) / 8 := by
      intro a b p
      dsimp [cellZ]
      push_cast
      have hmin : min (((b : ℝ) + 4) / 8) (((p : ℝ) + 1) / 8) =
          min ((b : ℝ) + 4) ((p : ℝ) + 1) / 8 := by
        rcases le_total ((b : ℝ) + 4) ((p : ℝ) + 1) with h | h
        · rw [min_eq_left h, min_eq_left (by linarith)]
        · rw [min_eq_right h, min_eq_right (by linarith)]
      have hmax : max (((a : ℝ) + 4) / 8) ((p : ℝ) / 8) = max ((a : ℝ) + 4) (p : ℝ) / 8 := by
        rcases le_total ((a : ℝ) + 4) (p : ℝ) with h | h
        · rw [max_eq_right h, max_eq_right (by linarith)]
        · rw [max_eq_left h, max_eq_left (by linarith)]
      rw [hmin, hmax]
      rcases le_total (max ((a : ℝ) + 4) (p : ℝ)) (min ((b : ℝ) + 4) ((p : ℝ) + 1)) with h | h
      · have hp1 : 0 ≤ min ((b : ℝ) + 4) ((p : ℝ) + 1) / 8 - max ((a : ℝ) + 4) (p : ℝ) / 8 :=
          sub_nonneg.mpr (div_le_div_of_nonneg_right h (by norm_num))
        have hp2 : 0 ≤ min ((b : ℝ) + 4) ((p : ℝ) + 1) - max ((a : ℝ) + 4) (p : ℝ) :=
          sub_nonneg.mpr h
        rw [max_eq_right hp1, max_eq_right hp2]; ring
      · have hn1 : min ((b : ℝ) + 4) ((p : ℝ) + 1) / 8 - max ((a : ℝ) + 4) (p : ℝ) / 8 ≤ 0 :=
          sub_nonpos.mpr (div_le_div_of_nonneg_right h (by norm_num))
        have hn2 : min ((b : ℝ) + 4) ((p : ℝ) + 1) - max ((a : ℝ) + 4) (p : ℝ) ≤ 0 :=
          sub_nonpos.mpr h
        rw [max_eq_left hn1, max_eq_left hn2]; norm_num
    have hvalZ_eq : ∀ i₁ i₂ j₁ j₂ : Fin 5,
        val (((i₁ : ℝ) + 4) / 8) (((i₂ : ℝ) + 4) / 8)
            (((j₁ : ℝ) + 4) / 8) (((j₂ : ℝ) + 4) / 8) = (valZ i₁ i₂ j₁ j₂ : ℝ) / 64 := by
      intro i₁ i₂ j₁ j₂
      change 2 * _ * _ - 8 * ∑ i : Fin 4, _ = (valZ i₁ i₂ j₁ j₂ : ℝ) / 64
      rw [Fin.sum_univ_four]
      have hp0 : (fig2PiPrime ⟨(0 : Fin 4).1 + 4, by omega⟩ : ℕ) = 4 := rfl
      have hp1 : (fig2PiPrime ⟨(1 : Fin 4).1 + 4, by omega⟩ : ℕ) = 6 := rfl
      have hp2 : (fig2PiPrime ⟨(2 : Fin 4).1 + 4, by omega⟩ : ℕ) = 5 := rfl
      have hp3 : (fig2PiPrime ⟨(3 : Fin 4).1 + 4, by omega⟩ : ℕ) = 7 := rfl
      rw [hp0, hp1, hp2, hp3]
      dsimp [valZ]
      have h4i := hcellZ_eq i₁ i₂ 4; norm_num at h4i
      have h5i := hcellZ_eq i₁ i₂ 5; norm_num at h5i
      have h6i := hcellZ_eq i₁ i₂ 6; norm_num at h6i
      have h7i := hcellZ_eq i₁ i₂ 7; norm_num at h7i
      have h4j := hcellZ_eq j₁ j₂ 4; norm_num at h4j
      have h5j := hcellZ_eq j₁ j₂ 5; norm_num at h5j
      have h6j := hcellZ_eq j₁ j₂ 6; norm_num at h6j
      have h7j := hcellZ_eq j₁ j₂ 7; norm_num at h7j
      norm_num
      rw [h4i, h5i, h6i, h7i, h4j, h5j, h6j, h7j]
      ring
    have hz_all : ∀ i₁ i₂ j₁ j₂ : Fin 5, i₁ ≤ i₂ → j₁ ≤ j₂ →
        (-8 : ℤ) ≤ valZ i₁ i₂ j₁ j₂ ∧ valZ i₁ i₂ j₁ j₂ ≤ (8 : ℤ) := by
      decide
    have hz_anc : ∀ i₂ j₂ : Fin 5,
        (-6 : ℤ) ≤ valZ 0 i₂ 0 j₂ ∧ valZ 0 i₂ 0 j₂ ≤ (0 : ℤ) := by
      decide
    intro i₁ i₂ j₁ j₂ hi hj
    rw [hvalZ_eq]
    refine ⟨⟨?_, ?_⟩, fun hi0 hj0 ↦ ⟨?_, ?_⟩⟩
    · have hr : (-8 : ℝ) ≤ (valZ i₁ i₂ j₁ j₂ : ℝ) := by exact_mod_cast (hz_all i₁ i₂ j₁ j₂ hi hj).1
      linarith
    · have hr : (valZ i₁ i₂ j₁ j₂ : ℝ) ≤ (8 : ℝ) := by exact_mod_cast (hz_all i₁ i₂ j₁ j₂ hi hj).2
      linarith
    · subst hi0 hj0
      have hr : (-6 : ℝ) ≤ (valZ 0 i₂ 0 j₂ : ℝ) := by exact_mod_cast (hz_anc i₂ j₂).1
      linarith
    · subst hi0 hj0
      have hr : (valZ 0 i₂ 0 j₂ : ℝ) ≤ (0 : ℝ) := by exact_mod_cast (hz_anc i₂ j₂).2
      linarith
  have hval_form : ∀ a b c d : ℝ,
      1 / 2 ≤ a → a ≤ b → b ≤ 1 → 1 / 2 ≤ c → c ≤ d → d ≤ 1 →
      val a b c d =
        ∑ i : Fin 4,
          max 0 (min b (((i : ℝ) + 5) / 8) - max a (((i : ℝ) + 4) / 8)) *
            (2 * (d - c) - 8 * max 0
              (min d ((((fig2PiPrime ⟨i.1 + 4, by omega⟩ : ℕ) : ℝ) + 1) / 8) -
                max c (((fig2PiPrime ⟨i.1 + 4, by omega⟩ : ℕ) : ℝ) / 8))) := by
    intro a b c d ha hab hb _ _ _
    dsimp [val]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, interval_sum_eq_sub ha hab hb,
      Finset.mul_sum]
    ring_nf
  have hval_form_cd : ∀ a b c d : ℝ,
      1 / 2 ≤ a → a ≤ b → b ≤ 1 → 1 / 2 ≤ c → c ≤ d → d ≤ 1 →
      val a b c d =
        ∑ j : Fin 4,
          max 0 (min d (((j : ℝ) + 5) / 8) - max c (((j : ℝ) + 4) / 8)) *
            (2 * (b - a) - 8 * max 0
              (min b ((((fig2PiPrime ⟨j.1 + 4, by omega⟩ : ℕ) : ℝ) + 1) / 8) -
                max a (((fig2PiPrime ⟨j.1 + 4, by omega⟩ : ℕ) : ℝ) / 8))) := by
    intro a b c d ha hab hb hc hcd hd
    rw [hval_form a b c d ha hab hb hc hcd hd]
    have hperm : (∑ i : Fin 4,
        max 0 (min b (((i : ℝ) + 5) / 8) - max a (((i : ℝ) + 4) / 8)) *
          (8 * max 0 (min d ((((fig2PiPrime ⟨i.1 + 4, by omega⟩ : ℕ) : ℝ) + 1) / 8) -
            max c (((fig2PiPrime ⟨i.1 + 4, by omega⟩ : ℕ) : ℝ) / 8)))) =
      ∑ j : Fin 4,
        max 0 (min d (((j : ℝ) + 5) / 8) - max c (((j : ℝ) + 4) / 8)) *
          (8 * max 0 (min b ((((fig2PiPrime ⟨j.1 + 4, by omega⟩ : ℕ) : ℝ) + 1) / 8) -
            max a (((fig2PiPrime ⟨j.1 + 4, by omega⟩ : ℕ) : ℝ) / 8))) := by
      rw [Fin.sum_univ_four, Fin.sum_univ_four]
      have hp0 : (fig2PiPrime ⟨(0 : Fin 4).1 + 4, by omega⟩ : ℕ) = 4 := rfl
      have hp1 : (fig2PiPrime ⟨(1 : Fin 4).1 + 4, by omega⟩ : ℕ) = 6 := rfl
      have hp2 : (fig2PiPrime ⟨(2 : Fin 4).1 + 4, by omega⟩ : ℕ) = 5 := rfl
      have hp3 : (fig2PiPrime ⟨(3 : Fin 4).1 + 4, by omega⟩ : ℕ) = 7 := rfl
      rw [hp0, hp1, hp2, hp3]
      norm_num
      ring
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      interval_sum_eq_sub ha hab hb, interval_sum_eq_sub hc hcd hd, hperm]
    ring
  refine ⟨?_, fun hu1 hu2 ↦ ?_⟩
  · have hgrid_cd : ∀ i₁ i₂ : Fin 5, i₁ ≤ i₂ →
        val (((i₁ : ℝ) + 4) / 8) (((i₂ : ℝ) + 4) / 8) u₂ v₂ ∈ Set.Icc (-1 / 8 : ℝ) (1 / 8) := by
      intro i₁ i₂ hi
      have gi_lo : (1 / 2 : ℝ) ≤ ((i₁ : ℝ) + 4) / 8 := by
        have : (0 : ℝ) ≤ (i₁ : ℝ) := Nat.cast_nonneg _; linarith
      have gi_le : ((i₁ : ℝ) + 4) / 8 ≤ ((i₂ : ℝ) + 4) / 8 :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hi 4) (by norm_num)
      have gi_hi : ((i₂ : ℝ) + 4) / 8 ≤ 1 := by
        have : (i₂ : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ i₂.isLt
        linarith
      rw [hval_form_cd _ _ u₂ v₂ gi_lo gi_le gi_hi hu₂ huv₂ hv₂]
      refine overlap_linear_in_Icc hu₂ huv₂ hv₂ _ fun j₁ j₂ hj ↦ ?_
      have gj_lo : (1 / 2 : ℝ) ≤ ((j₁ : ℝ) + 4) / 8 := by
        have : (0 : ℝ) ≤ (j₁ : ℝ) := Nat.cast_nonneg _; linarith
      have gj_le : ((j₁ : ℝ) + 4) / 8 ≤ ((j₂ : ℝ) + 4) / 8 :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hj 4) (by norm_num)
      have gj_hi : ((j₂ : ℝ) + 4) / 8 ≤ 1 := by
        have : (j₂ : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ j₂.isLt
        linarith
      rw [← hval_form_cd _ _ _ _ gi_lo gi_le gi_hi gj_lo gj_le gj_hi]
      exact (hgrid i₁ i₂ j₁ j₂ hi hj).1
    rw [hval_form u₁ v₁ u₂ v₂ hu₁ huv₁ hv₁ hu₂ huv₂ hv₂]
    refine overlap_linear_in_Icc hu₁ huv₁ hv₁ _ fun i₁ i₂ hi ↦ ?_
    have gi_lo : (1 / 2 : ℝ) ≤ ((i₁ : ℝ) + 4) / 8 := by
      have : (0 : ℝ) ≤ (i₁ : ℝ) := Nat.cast_nonneg _; linarith
    have gi_le : ((i₁ : ℝ) + 4) / 8 ≤ ((i₂ : ℝ) + 4) / 8 :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hi 4) (by norm_num)
    have gi_hi : ((i₂ : ℝ) + 4) / 8 ≤ 1 := by
      have : (i₂ : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ i₂.isLt
      linarith
    rw [← hval_form _ _ u₂ v₂ gi_lo gi_le gi_hi hu₂ huv₂ hv₂]
    exact hgrid_cd i₁ i₂ hi
  · have hanchored_1d : ∀ (b : ℝ), 1 / 2 ≤ b → b ≤ 1 → ∀ (f : Fin 4 → ℝ) (lo hi : ℝ),
        (∀ i₂ : Fin 5,
          (∑ k : Fin 4, max 0 (min (((i₂ : ℝ) + 4) / 8) (((k : ℝ) + 5) / 8) -
            max (1 / 2 : ℝ) (((k : ℝ) + 4) / 8)) * f k) ∈ Set.Icc lo hi) →
        (∑ k : Fin 4, max 0 (min b (((k : ℝ) + 5) / 8) -
          max (1 / 2 : ℝ) (((k : ℝ) + 4) / 8)) * f k) ∈ Set.Icc lo hi := by
      intro b hb_lo hb_hi f lo hi hgrid_r
      have hcell : ∃ m : Fin 4, ((m : ℝ) + 4) / 8 ≤ b ∧ b ≤ ((m : ℝ) + 5) / 8 := by
        rcases le_or_gt b (5 / 8) with h5 | h5
        · exact ⟨0, by norm_num; exact hb_lo, by norm_num; exact h5⟩
        · rcases le_or_gt b (6 / 8) with h6 | h6
          · exact ⟨1, by norm_num; exact h5.le, by norm_num; linarith⟩
          · rcases le_or_gt b (7 / 8) with h7 | h7
            · exact ⟨2, by norm_num; linarith, by norm_num; exact h7⟩
            · exact ⟨3, by norm_num; exact h7.le, by norm_num; exact hb_hi⟩
      obtain ⟨m, hm_lo, hm_hi⟩ := hcell
      set t := 8 * (b - ((m : ℝ) + 4) / 8)
      have ht0 : 0 ≤ t := by dsimp [t]; linarith
      have ht1 : t ≤ 1 := by dsimp [t]; linarith
      have hconv : ∀ k : Fin 4,
          max 0 (min b (((k : ℝ) + 5) / 8) - max (1 / 2 : ℝ) (((k : ℝ) + 4) / 8)) =
            (1 - t) * max 0 (min (((m : ℝ) + 4) / 8) (((k : ℝ) + 5) / 8) -
              max (1 / 2 : ℝ) (((k : ℝ) + 4) / 8)) +
            t * max 0 (min (((m : ℝ) + 5) / 8) (((k : ℝ) + 5) / 8) -
              max (1 / 2 : ℝ) (((k : ℝ) + 4) / 8)) := by
        intro k
        have hk_half : (1 / 2 : ℝ) ≤ ((k : ℝ) + 4) / 8 := by
          have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _; linarith
        rw [max_eq_right hk_half]
        rcases lt_trichotomy k m with hk | hkm | hk
        · have hk1 : ((k : ℝ) + 5) / 8 ≤ ((m : ℝ) + 4) / 8 :=
            div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k.1 + 5 ≤ m.1 + 4))
              (by norm_num)
          rw [min_eq_right (hk1.trans hm_lo), min_eq_right hk1,
            min_eq_right (hk1.trans (by linarith))]; ring
        · rw [hkm, min_eq_left hm_hi, min_eq_left (by linarith), min_self,
            sub_self, max_self, max_eq_right (sub_nonneg.mpr hm_lo),
            show ((m : ℝ) + 5) / 8 - ((m : ℝ) + 4) / 8 = 1 / 8 by ring,
            max_eq_right (by norm_num)]
          dsimp [t]; ring
        · have hk1 : ((m : ℝ) + 5) / 8 ≤ ((k : ℝ) + 4) / 8 :=
            div_le_div_of_nonneg_right (by exact_mod_cast (by omega : m.1 + 5 ≤ k.1 + 4))
              (by norm_num)
          have h1 : min b (((k : ℝ) + 5) / 8) - ((k : ℝ) + 4) / 8 ≤ 0 :=
            sub_nonpos.mpr ((min_le_left _ _).trans (hm_hi.trans hk1))
          have h2 : min (((m : ℝ) + 4) / 8) (((k : ℝ) + 5) / 8) - ((k : ℝ) + 4) / 8 ≤ 0 :=
            sub_nonpos.mpr ((min_le_left _ _).trans ((by linarith : ((m : ℝ) + 4) / 8 ≤
              ((m : ℝ) + 5) / 8).trans hk1))
          have h3 : min (((m : ℝ) + 5) / 8) (((k : ℝ) + 5) / 8) - ((k : ℝ) + 4) / 8 ≤ 0 :=
            sub_nonpos.mpr ((min_le_left _ _).trans hk1)
          rw [max_eq_left h1, max_eq_left h2, max_eq_left h3]; ring
      have h0 := hgrid_r m.castSucc
      have h1 := hgrid_r m.succ
      have hsum_eq : (∑ k : Fin 4, max 0 (min b (((k : ℝ) + 5) / 8) -
            max (1 / 2 : ℝ) (((k : ℝ) + 4) / 8)) * f k) =
          (1 - t) * (∑ k : Fin 4, max 0 (min ((((m.castSucc : Fin 5) : ℝ) + 4) / 8)
            (((k : ℝ) + 5) / 8) - max (1 / 2 : ℝ) (((k : ℝ) + 4) / 8)) * f k) +
          t * (∑ k : Fin 4, max 0 (min ((((m.succ : Fin 5) : ℝ) + 4) / 8)
            (((k : ℝ) + 5) / 8) - max (1 / 2 : ℝ) (((k : ℝ) + 4) / 8)) * f k) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hc1 : ((((m.castSucc : Fin 5) : ℝ) + 4) / 8) = ((m : ℝ) + 4) / 8 := by simp
        have hc2 : ((((m.succ : Fin 5) : ℝ) + 4) / 8) = ((m : ℝ) + 5) / 8 := by simp; ring
        rw [hc1, hc2, hconv k]; ring
      rw [hsum_eq]
      exact ⟨by nlinarith [h0.1, h1.1], by nlinarith [h0.2, h1.2]⟩
    have hv1_lo : (1 / 2 : ℝ) ≤ v₁ := hu1 ▸ huv₁
    have hv2_lo : (1 / 2 : ℝ) ≤ v₂ := hu2 ▸ huv₂
    have hgrid_d : ∀ i₂ : Fin 5,
        val (1 / 2) (((i₂ : ℝ) + 4) / 8) (1 / 2) v₂ ∈ Set.Icc (-3 / 32 : ℝ) 0 := by
      intro i₂
      have gi_lo : (1 / 2 : ℝ) ≤ ((i₂ : ℝ) + 4) / 8 := by
        have : (0 : ℝ) ≤ (i₂ : ℝ) := Nat.cast_nonneg _; linarith
      have gi_hi : ((i₂ : ℝ) + 4) / 8 ≤ 1 := by
        have : (i₂ : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ i₂.isLt
        linarith
      rw [hval_form_cd (1 / 2) _ (1 / 2) v₂ le_rfl gi_lo gi_hi le_rfl hv2_lo hv₂]
      refine hanchored_1d v₂ hv2_lo hv₂ _ (-3 / 32) 0 fun j₂ ↦ ?_
      have gj_lo : (1 / 2 : ℝ) ≤ ((j₂ : ℝ) + 4) / 8 := by
        have : (0 : ℝ) ≤ (j₂ : ℝ) := Nat.cast_nonneg _; linarith
      have gj_hi : ((j₂ : ℝ) + 4) / 8 ≤ 1 := by
        have : (j₂ : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ j₂.isLt
        linarith
      rw [← hval_form_cd (1 / 2) _ (1 / 2) _ le_rfl gi_lo gi_hi le_rfl gj_lo gj_hi]
      have h04 : ((((0 : Fin 5) : ℝ) + 4) / 8) = 1 / 2 := by norm_num
      rw [← h04]
      exact (hgrid 0 i₂ 0 j₂ (Fin.zero_le _) (Fin.zero_le _)).2 rfl rfl
    rw [hu1, hu2, hval_form (1 / 2) v₁ (1 / 2) v₂ le_rfl hv1_lo hv₁ le_rfl hv2_lo hv₂]
    refine hanchored_1d v₁ hv1_lo hv₁ _ (-3 / 32) 0 fun i₂ ↦ ?_
    have gi_lo : (1 / 2 : ℝ) ≤ ((i₂ : ℝ) + 4) / 8 := by
      have : (0 : ℝ) ≤ (i₂ : ℝ) := Nat.cast_nonneg _; linarith
    have gi_hi : ((i₂ : ℝ) + 4) / 8 ≤ 1 := by
      have : (i₂ : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ i₂.isLt
      linarith
    rw [← hval_form (1 / 2) _ (1 / 2) v₂ le_rfl gi_lo gi_hi le_rfl hv2_lo hv₂]
    exact hgrid_d i₂

end Papers.arxiv_2605_02298
