module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahimeh Khosh-Ahang Ghasr, "Bounds for
   (strong) Roman k-dominations", arXiv:2604.06818, https://arxiv.org/abs/2604.06818, DOI:
   https://doi.org/10.1016/j.disc.2026.115168. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_06818.SmallGraphs

import Mathlib.Tactic.Ring

/-!
# Exact (Strong) Roman $k$-Domination Values on `C_5` and `P_5`

Lower bounds and exact evaluations for strong Roman and Roman $k$-domination numbers on `C_5`
(`cycleGraph 5`) and `P_5` (`pathGraph 5`), via the `C_5` spanning-subgraph monotonicity bridge.

## Main declarations

- `romanDominationNumber_cycleGraph_five_lt`: `8 * γ_k(C_5) < romanUpperNum k * 5` for `k ≥ 2`.
- `strongRomanDominationNumber_cycleGraph_five_eq_two_mul`:
  `γ_k^s(C_5) = 2 * k` for `k ∈ {2, 4, 6}`.
- `strongRomanDominationNumber_pathGraph_five_eq_two_mul`:
  `γ_k^s(P_5) = 2 * k` for `k ∈ {2, 4, 6}`.
- `strongRomanDominationNumber_pathGraph_five_eight`: `γ_8^s(P_5) = 15`.
- `strongRomanDominationNumber_cycleGraph_five_eight`: `γ_8^s(C_5) = 15`.
- `strongRomanDominationNumber_cycleGraph_five_lt`:
  `strongRomanDen k * γ_k^s(C_5) < strongRomanNumer k * 5` for even `k ≥ 10` or odd `k ≥ 3`.

## Source correspondence

Anchored to `manuscript.tex`:
- Base case `P_5` in `\label{3.3}` (line 321).
- `C_5` evaluation in `\label{3.6}`(1) (line 452) and strict inequality for `C_5` at other `k`
  in `\label{3.7}` (lines 490–498).
-/

public section

namespace Papers.arxiv_2604_06818

open SimpleGraph

section CycleAndPathFive

private theorem pathGraph_five_le_cycleGraph_five : pathGraph 5 ≤ cycleGraph 5 := by
  intro i j; fin_cases i <;> fin_cases j <;> decide

/-- For all `k ≥ 2`, `γ_k(C_5) < romanUpperCoeff k * 5`. -/
theorem romanDominationNumber_cycleGraph_five_lt {k : ℕ} (hk : 2 ≤ k) :
    8 * (cycleGraph 5).romanKDominationNumber k < romanUpperNum k * 5 :=
  lt_of_le_of_lt
    (Nat.mul_le_mul_left 8 (romanKDominationNumber_anti pathGraph_five_le_cycleGraph_five k))
    (romanDominationNumber_pathGraph_five_lt hk)

private theorem cycleGraph_five_common_neighbor_le_one (a b : Fin 5) (hab : a ≠ b) :
    ((cycleGraph 5).neighborFinset a ∩ (cycleGraph 5).neighborFinset b).card ≤ 1 := by
  revert hab; fin_cases a <;> fin_cases b <;> decide

private theorem le_strongRomanDominationNumber_cycleGraph_five_of_even_le_eight {k : ℕ}
    (hk : k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8) :
    (if k = 8 then 15 else 2 * k) ≤ (cycleGraph 5).strongRomanDominationNumber k := by
  classical
  obtain ⟨m, rfl, hm1, hm4⟩ : ∃ m : ℕ, k = 2 * m ∧ 1 ≤ m ∧ m ≤ 4 := by
    rcases hk with rfl | rfl | rfl | rfl <;> [exact ⟨1, rfl, by omega, by omega⟩;
      exact ⟨2, rfl, by omega, by omega⟩; exact ⟨3, rfl, by omega, by omega⟩;
      exact ⟨4, rfl, by omega, by omega⟩]
  have htarget : (if 2 * m = 8 then 15 else 2 * (2 * m)) = if m = 4 then 15 else 4 * m := by
    split_ifs <;> omega
  rw [htarget]
  obtain ⟨f, hf, hsum, hnorm⟩ :=
    (cycleGraph 5).exists_isStrongRomanDomFunc_zero_or_two_mul_ge (2 * m)
  rw [← hsum]
  rw [isStrongRomanDomFunc_iff] at hf
  let H : Finset (Fin 5) := Finset.univ.filter fun i : Fin 5 ↦ m + 1 ≤ f i
  have hH_sum : H.card * (m + 1) ≤ ∑ i ∈ H, f i :=
    calc H.card * (m + 1) = ∑ _i ∈ H, (m + 1) := by simp
      _ ≤ ∑ i ∈ H, f i := Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hsum_ge_H : ∑ i ∈ H, f i ≤ ∑ i : Fin 5, f i :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hzero_dom : ∀ z : Fin 5, f z = 0 →
      2 * m ≤ ∑ v ∈ (cycleGraph 5).neighborFinset z ∩ H, f v := fun z hz ↦ by
    have hd := hf.2 z (by rw [hz]; omega)
    rw [hz, zero_add] at hd
    refine hd.trans_eq ?_
    rw [← Finset.sum_filter]
    congr 1; ext v
    simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and, H]
    exact and_congr_right fun _ ↦ by omega
  have hnot_zero_ge : ∀ z : Fin 5, f z ≠ 0 → m ≤ f z := fun z hz ↦ by
    rcases hnorm z with h0 | hm
    · exact absurd h0 hz
    · omega
  have sum_two_le : ∀ {a b : Fin 5}, a ≠ b → f a + f b ≤ ∑ i : Fin 5, f i := fun hab ↦
    (Finset.sum_pair hab).symm.trans_le (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
  have sum_three_le : ∀ {a b w : Fin 5}, a ≠ b → a ≠ w → b ≠ w →
      f a + f b + f w ≤ ∑ i : Fin 5, f i := fun {a b w} hab haw hbw ↦ by
    have hS : ∑ i ∈ ({a, b, w} : Finset (Fin 5)), f i = f a + f b + f w := by
      rw [Finset.sum_insert (by simp [hab, haw]), Finset.sum_pair hbw]; ring
    exact hS ▸ Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have not_zero_of_disj : ∀ z : Fin 5, ((cycleGraph 5).neighborFinset z ∩ H) = ∅ →
      m ≤ f z := fun z hdisj ↦ hnot_zero_ge z fun hz ↦ by
    have hd := hzero_dom z hz; rw [hdisj, Finset.sum_empty] at hd; omega
  have not_zero_of_single : ∀ {a z : Fin 5}, ¬ 2 * m ≤ f a →
      ((cycleGraph 5).neighborFinset z ∩ H) = {a} → m ≤ f z := fun hlt heq ↦
    hnot_zero_ge _ fun hz ↦ by
      have hd := hzero_dom _ hz; rw [heq, Finset.sum_singleton] at hd; omega
  by_cases hH3 : 3 ≤ H.card
  · have : 3 * (m + 1) ≤ H.card * (m + 1) := Nat.mul_le_mul_right _ hH3
    split_ifs <;> omega
  · by_cases hH0 : H.card = 0
    · have hHe : H = ∅ := Finset.card_eq_zero.mp hH0
      have hall : ∀ z : Fin 5, m ≤ f z := fun z ↦
        not_zero_of_disj z (by rw [hHe, Finset.inter_empty])
      calc (if m = 4 then 15 else 4 * m) ≤ 5 * m := by split_ifs <;> omega
        _ = ∑ _z : Fin 5, m := by simp
        _ ≤ ∑ z : Fin 5, f z := Finset.sum_le_sum fun z _ ↦ hall z
    · by_cases hH1 : H.card = 1
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hH1
        have ha_mem : a ∈ H := by rw [ha]; simp
        have hfa_ge : m + 1 ≤ f a := (Finset.mem_filter.mp ha_mem).2
        let R := Finset.univ \ insert a ((cycleGraph 5).neighborFinset a)
        have hR_card : 2 ≤ R.card := by fin_cases a <;> decide
        have hR_all : ∀ w ∈ R, m ≤ f w := fun w hw ↦ not_zero_of_disj w <| by
          rw [ha, Finset.eq_empty_iff_forall_notMem]
          intro x hx
          simp only [Finset.mem_inter, Finset.mem_singleton] at hx
          simp only [R, Finset.mem_sdiff, Finset.mem_insert, mem_neighborFinset, not_or] at hw
          exact hw.2.2 (hx.2 ▸ ((mem_neighborFinset _ _ _).mp hx.1).symm)
        by_cases hfa2m : 2 * m ≤ f a
        · obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
          have ha1 : a ≠ w₁ := fun h ↦ by simp [R, ← h] at hw₁
          have ha2 : a ≠ w₂ := fun h ↦ by simp [R, ← h] at hw₂
          have hle_univ := sum_three_le ha1 ha2 hne
          have := hR_all w₁ hw₁; have := hR_all w₂ hw₂
          split_ifs <;> omega
        · have hall : ∀ w : Fin 5, m ≤ f w := fun w ↦ by
            by_cases hwa : a ∈ (cycleGraph 5).neighborFinset w
            · exact not_zero_of_single hfa2m (by
                rw [ha]; ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
                exact ⟨And.right, fun h ↦ ⟨h ▸ hwa, h⟩⟩)
            · exact not_zero_of_disj w (by
                rw [ha, Finset.eq_empty_iff_forall_notMem]
                intro x hx; simp only [Finset.mem_inter, Finset.mem_singleton] at hx
                exact hwa (hx.2 ▸ hx.1))
          calc (if m = 4 then 15 else 4 * m) ≤ 5 * m := by split_ifs <;> omega
            _ = ∑ _z : Fin 5, m := by simp
            _ ≤ ∑ z : Fin 5, f z := Finset.sum_le_sum fun z _ ↦ hall z
      · have hH2 : H.card = 2 := by omega
        obtain ⟨a, b, hab, hHab⟩ := Finset.card_eq_two.mp hH2
        have ha_mem : a ∈ H := hHab ▸ Finset.mem_insert_self a {b}
        have hb_mem : b ∈ H := hHab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        have hfa1 : m + 1 ≤ f a := (Finset.mem_filter.mp ha_mem).2
        have hfb1 : m + 1 ≤ f b := (Finset.mem_filter.mp hb_mem).2
        have hdiff_card : (Finset.univ \ H).card = 3 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ H), Finset.card_univ,
            Fintype.card_fin, hH2]
        have one_large : ∀ x y : Fin 5, x ≠ y → H = {x, y} →
            2 * m ≤ f x → ¬ 2 * m ≤ f y → (if m = 4 then 15 else 4 * m) ≤ ∑ i : Fin 5, f i :=
          fun x y hxy hHxy hx2m hy2m ↦ by
            have hdeg : (((Finset.univ \ H) ∩ (cycleGraph 5).neighborFinset x)).card ≤ 2 := by
              have h2 : ((cycleGraph 5).neighborFinset x).card = 2 := by fin_cases x <;> decide
              exact (Finset.card_le_card Finset.inter_subset_right).trans_eq h2
            have hdiff : 1 ≤ ((Finset.univ \ H) \ (cycleGraph 5).neighborFinset x).card := by
              have := Finset.card_sdiff_add_card_inter (Finset.univ \ H)
                ((cycleGraph 5).neighborFinset x)
              have hU : (Finset.univ \ H).card = 3 := by
                rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                  Fintype.card_fin, hHxy, Finset.card_pair hxy]
              omega
            obtain ⟨w, hw⟩ := Finset.card_pos.mp hdiff
            simp only [Finset.mem_sdiff, Finset.mem_univ, hHxy, Finset.mem_insert,
              Finset.mem_singleton, not_or, true_and] at hw
            have hwx : x ≠ w := Ne.symm hw.1.1
            have hwy : y ≠ w := Ne.symm hw.1.2
            have hwm : m ≤ f w := by
              by_cases hwy_adj : y ∈ (cycleGraph 5).neighborFinset w
              · refine not_zero_of_single hy2m ?_
                ext z
                simp only [Finset.mem_inter, hHxy, Finset.mem_insert, Finset.mem_singleton]
                exact ⟨fun ⟨hz, hzx⟩ ↦ hzx.elim (fun h ↦ absurd (by
                  simpa [h, mem_neighborFinset, adj_comm] using hz) hw.2) id,
                  fun h ↦ ⟨h ▸ hwy_adj, Or.inr h⟩⟩
              · refine not_zero_of_disj w ?_
                rw [Finset.eq_empty_iff_forall_notMem]
                rintro z hz
                simp only [Finset.mem_inter, hHxy, Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with ⟨hzw, rfl | rfl⟩
                · exact hw.2 ((mem_neighborFinset _ _ _).mpr
                    ((mem_neighborFinset _ _ _).mp hzw).symm)
                · exact hwy_adj hzw
            have hsub := sum_three_le hxy hwx hwy
            have hx_mem : x ∈ H := by rw [hHxy]; simp
            have hy_mem : y ∈ H := by rw [hHxy]; simp
            have hfx1 : m + 1 ≤ f x := (Finset.mem_filter.mp hx_mem).2
            have hfy1 : m + 1 ≤ f y := (Finset.mem_filter.mp hy_mem).2
            split_ifs <;> omega
        by_cases hfa2m : 2 * m ≤ f a
        · by_cases hfb2m : 2 * m ≤ f b
          · have hsub := sum_two_le hab
            split_ifs <;> omega
          · exact one_large a b hab hHab hfa2m hfb2m
        · by_cases hfb2m : 2 * m ≤ f b
          · exact one_large b a hab.symm (by rw [hHab, Finset.pair_comm]) hfb2m hfa2m
          · let Z := (Finset.univ \ H).filter fun z : Fin 5 ↦ f z = 0
            have hZ_sub :
                Z ⊆ (cycleGraph 5).neighborFinset a ∩ (cycleGraph 5).neighborFinset b := by
              intro z hz
              have hfz0 : f z = 0 := (Finset.mem_filter.mp hz).2
              have hza : a ∈ (cycleGraph 5).neighborFinset z := by
                by_contra hna
                by_cases hzb : b ∈ (cycleGraph 5).neighborFinset z
                · have hne_nz : m ≤ f z := not_zero_of_single hfb2m (by
                    ext x
                    simp only [Finset.mem_inter, hHab, Finset.mem_insert, Finset.mem_singleton]
                    exact ⟨fun ⟨hx, hxab⟩ ↦ hxab.elim (fun h ↦ absurd (h ▸ hx) hna) id,
                      fun h ↦ ⟨h ▸ hzb, Or.inr h⟩⟩)
                  omega
                · have hne_nz : m ≤ f z := not_zero_of_disj z (by
                    rw [Finset.eq_empty_iff_forall_notMem]
                    rintro x hx
                    rw [Finset.mem_inter, hHab, Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with ⟨hxz, rfl | rfl⟩ <;> tauto)
                  omega
              have hzb : b ∈ (cycleGraph 5).neighborFinset z := by
                by_contra hnb
                have hne_nz : m ≤ f z := not_zero_of_single hfa2m (by
                  ext x
                  simp only [Finset.mem_inter, hHab, Finset.mem_insert, Finset.mem_singleton]
                  exact ⟨fun ⟨hx, hxab⟩ ↦ hxab.elim id (fun h ↦ absurd (h ▸ hx) hnb),
                    fun h ↦ ⟨h ▸ hza, Or.inl h⟩⟩)
                omega
              rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset]
              exact ⟨((mem_neighborFinset _ _ _).mp hza).symm,
                ((mem_neighborFinset _ _ _).mp hzb).symm⟩
            have hZ_card : Z.card ≤ 1 :=
              (Finset.card_le_card hZ_sub).trans (cycleGraph_five_common_neighbor_le_one a b hab)
            let NZ := (Finset.univ \ H).filter fun z : Fin 5 ↦ f z ≠ 0
            have hpart : Z.card + NZ.card = (Finset.univ \ H).card := by
              simpa [Z, NZ] using
                Finset.card_filter_add_card_filter_not (s := Finset.univ \ H) (fun z ↦ f z = 0)
            have hNZ_card : 2 ≤ NZ.card := by omega
            obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < NZ.card)
            have hw1m := hnot_zero_ge w₁ (Finset.mem_filter.mp hw₁).2
            have hw2m := hnot_zero_ge w₂ (Finset.mem_filter.mp hw₂).2
            have hw1U : w₁ ∉ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw₁).1).2
            have hw2U : w₂ ∉ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw₂).1).2
            have ha1 : a ≠ w₁ := fun h ↦ hw1U (h ▸ ha_mem)
            have ha2 : a ≠ w₂ := fun h ↦ hw2U (h ▸ ha_mem)
            have hb1 : b ≠ w₁ := fun h ↦ hw1U (h ▸ hb_mem)
            have hb2 : b ≠ w₂ := fun h ↦ hw2U (h ▸ hb_mem)
            have hsub : f a + f b + f w₁ + f w₂ ≤ ∑ i : Fin 5, f i := by
              have hS : ∑ i ∈ ({a, b, w₁, w₂} : Finset (Fin 5)), f i =
                  f a + f b + f w₁ + f w₂ := by
                rw [Finset.sum_insert (by simp [hab, ha1, ha2]),
                  Finset.sum_insert (by simp [hb1, hb2]), Finset.sum_pair hne]
                ring
              exact hS ▸ Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
            split_ifs <;> omega

/-- Exact value `(cycleGraph 5).strongRomanDominationNumber k = 2 * k` for `k ∈ {2, 4, 6}`. -/
theorem strongRomanDominationNumber_cycleGraph_five_eq_two_mul {k : ℕ}
    (hk : k = 2 ∨ k = 4 ∨ k = 6) :
    (cycleGraph 5).strongRomanDominationNumber k = 2 * k := by
  have hev : Even k := by rcases hk with rfl | rfl | rfl <;> decide
  have hk2 : 2 ≤ k := by rcases hk with rfl | rfl | rfl <;> omega
  have hlo := le_strongRomanDominationNumber_cycleGraph_five_of_even_le_eight
    (k := k) (by rcases hk with rfl | rfl | rfl <;> tauto)
  have hne : k ≠ 8 := by rcases hk with rfl | rfl | rfl <;> omega
  simp only [hne, ↓reduceIte] at hlo
  have hup := (strongRomanDominationNumber_anti pathGraph_five_le_cycleGraph_five k).trans
    (strongRomanDominationNumber_pathGraph_five_le_two_mul hev hk2)
  exact le_antisymm hup hlo

/-- Exact value `(pathGraph 5).strongRomanDominationNumber k = 2 * k` for `k ∈ {2, 4, 6}`. -/
theorem strongRomanDominationNumber_pathGraph_five_eq_two_mul {k : ℕ}
    (hk : k = 2 ∨ k = 4 ∨ k = 6) :
    (pathGraph 5).strongRomanDominationNumber k = 2 * k := by
  have hev : Even k := by rcases hk with rfl | rfl | rfl <;> decide
  have hk2 : 2 ≤ k := by rcases hk with rfl | rfl | rfl <;> omega
  have hlo : 2 * k ≤ (pathGraph 5).strongRomanDominationNumber k :=
    (strongRomanDominationNumber_cycleGraph_five_eq_two_mul hk).symm.trans_le
      (strongRomanDominationNumber_anti pathGraph_five_le_cycleGraph_five k)
  exact le_antisymm (strongRomanDominationNumber_pathGraph_five_le_two_mul hev hk2) hlo

/-- Exact value `(pathGraph 5).strongRomanDominationNumber 8 = 15`. -/
theorem strongRomanDominationNumber_pathGraph_five_eight :
    (pathGraph 5).strongRomanDominationNumber 8 = 15 := by
  classical
  apply le_antisymm
  · let f : Fin 5 → ℕ := fun | 0 | 2 | 4 => 5 | _ => 0
    have hf : (pathGraph 5).IsStrongRomanDomFunc 8 f := by
      rw [isStrongRomanDomFunc_iff]
      refine ⟨fun v ↦ by fin_cases v <;> decide, fun u hu ↦ ?_⟩
      revert hu; fin_cases u <;> decide
    exact (strongRomanDominationNumber_le_of_isStrongRomanDomFunc hf).trans_eq (by decide)
  · have hlo := le_strongRomanDominationNumber_cycleGraph_five_of_even_le_eight
      (k := 8) (Or.inr (Or.inr (Or.inr rfl)))
    simp only [↓reduceIte] at hlo
    exact hlo.trans (strongRomanDominationNumber_anti pathGraph_five_le_cycleGraph_five 8)

/-- Exact value `(cycleGraph 5).strongRomanDominationNumber 8 = 15`. -/
theorem strongRomanDominationNumber_cycleGraph_five_eight :
    (cycleGraph 5).strongRomanDominationNumber 8 = 15 := by
  have hlo := le_strongRomanDominationNumber_cycleGraph_five_of_even_le_eight
    (k := 8) (Or.inr (Or.inr (Or.inr rfl)))
  simp only [↓reduceIte] at hlo
  have hup := (strongRomanDominationNumber_anti pathGraph_five_le_cycleGraph_five 8).trans_eq
    strongRomanDominationNumber_pathGraph_five_eight
  exact le_antisymm hup hlo

/-- For even `k ≥ 10` or odd `k ≥ 3`, `γ_k^s(C_5) < strongRomanUpperCoeff k * 5`. -/
theorem strongRomanDominationNumber_cycleGraph_five_lt {k : ℕ}
    (hk : (Even k ∧ 10 ≤ k) ∨ (Odd k ∧ 3 ≤ k)) :
    strongRomanDen k * (cycleGraph 5).strongRomanDominationNumber k < strongRomanNumer k * 5 :=
  lt_of_le_of_lt
    (Nat.mul_le_mul_left (strongRomanDen k)
      (strongRomanDominationNumber_anti pathGraph_five_le_cycleGraph_five k))
    (strongRomanDominationNumber_pathGraph_five_lt hk)

end CycleAndPathFive

end Papers.arxiv_2604_06818
