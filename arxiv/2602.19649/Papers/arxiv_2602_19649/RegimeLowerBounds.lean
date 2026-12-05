module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Bathie, Paul Huber, Guillaume
   Lagarde, Akka Zemmari, "The k-bit Sensitivity of LZ77", arXiv:2602.19649,
   https://arxiv.org/abs/2602.19649. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19649.RegimeUpperBounds
public import Papers.arxiv_2602_19649.TableGadget

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Section 4.2: Proposition 4 (Regime Lower Bounds Matching the Sensitivity Trichotomy)

This module formalizes Section 4.2 (`\label{sec:lb-two}`, `main.tex:261-278, 1380-1565`) of Bathie,
Huber, Lagarde, and Zemmari (`arXiv:2602.19649`), establishing both the boundary counterexamples to
the literal quantifiers of Proposition 4 and the sharp lower-bound
families across both regimes:

- `not_prop_trichotomy_lower_first_k_eq_zero`: refutation of Part 1 at $k = 0$ across all alphabets.
- `not_prop_trichotomy_lower_second_k_le_one`: refutation of Part 2 at $k \le 1$ across all
  alphabets.
- `three_mul_clean_three_sq_le_four_mul_length`, `not_prop_trichotomy_lower_second_k_eq_three`:
  refutation of literal Part 2 at odd $k = 3$ across all alphabets, proved via the exact 3-edit
  reference-bracket bound $3 |E_{\mathrm{ref}}|^2 \le 4 |w|$.
- `prop_trichotomy_lower_first`: sharp Part 1 of Proposition 4 for all $k \ge 1$, $\eta > 0$,
  $m \in \mathbb{N}$ (`main.tex:265-270, 1387-1488`).
- `prop_trichotomy_lower_second`: sharp Part 2 of Proposition 4 for all integers $k \ge 2$ with
  integer floor $\lfloor k / 2 \rfloor$ (`main.tex:272-277, 1490-1565`).
- `prop_trichotomy_lower_second_even`: sharp Part 2 of Proposition 4 for all even $k \ge 2$
  (`k = 2 k'`, `main.tex:272-277, 1504`).
-/

public section

namespace Papers.arxiv_2602_19649

/-! ## Public boundary refutations for literal Proposition 4 (`main.tex:261-278`) -/

/-- **Refutation of literal Proposition 4 (Part 1) at $k = 0$** (`\label{prop:trichotomy-lower}`,
`main.tex:265-270`): for $k = 0$, $\eta = 1/2 > 0$, and $m = 1$, over *every* alphabet $\alpha$,
any $w' \in B(w, 0)$ satisfies $w' = w$ and hence $\frac{C(w')}{C(w)} = 1 < 2 - 1/2$. -/
theorem not_prop_trichotomy_lower_first_k_eq_zero (α : Type*) [DecidableEq α] :
    ¬ ∃ (n : ℕ) (w w' : List α),
      1 ≤ n ∧ w.length = n ∧ w' ∈ hammingBall w 0 ∧
      (lz77Complexity w' : ℝ) / (lz77Complexity w : ℝ) ≥ 2 - 1 / 2 := by
  rintro ⟨n, w, w', hn1, hwn, ⟨hlen, hd0⟩, hrat⟩
  have hw_eq : w = w' := (wordHammingDist_eq_zero_iff hlen).mp (Nat.eq_zero_of_le_zero hd0)
  subst hw_eq
  have hw_ne : w ≠ [] := by intro h; simp [h] at hwn; omega
  have hpos : (0 : ℝ) < (lz77Complexity w : ℝ) :=
    Nat.cast_pos.mpr (lz77Complexity_pos_iff.mpr hw_ne)
  rw [div_self hpos.ne'] at hrat
  linarith

/-- **Refutation of literal Proposition 4 (Part 2) at $k \le 1$** (`\label{prop:trichotomy-lower}`,
`main.tex:272-277`): for any $k \le 1$, $\eta = 1/2 > 0$, and $m = 1$, over *every* alphabet
$\alpha$, every $w' \in B(w, k) \subseteq B(w, 1)$ satisfies $C(w') \le 2 C(w)$, so
$\frac{C(w')}{C(w)} \le 2 < 3 - 1/2$. -/
theorem not_prop_trichotomy_lower_second_k_le_one (α : Type*) [DecidableEq α] {k : ℕ}
    (hk : k ≤ 1) :
    ¬ ∃ (n : ℕ) (w w' : List α),
      1 ≤ n ∧ w.length = n ∧ w' ∈ hammingBall w k ∧
      (lz77Complexity w' : ℝ) / (lz77Complexity w : ℝ) ≥ 3 - 1 / 2 := by
  rintro ⟨n, w, w', hn1, hwn, hw', hrat⟩
  have hw1 : w' ∈ hammingBall w 1 := ⟨hw'.1, hw'.2.trans hk⟩
  have hw_ne : w ≠ [] := by intro h; simp [h] at hwn; omega
  have hpos : (0 : ℝ) < (lz77Complexity w : ℝ) :=
    Nat.cast_pos.mpr (lz77Complexity_pos_iff.mpr hw_ne)
  have hle2 : (lz77Complexity w' : ℝ) ≤ 2 * (lz77Complexity w : ℝ) := by
    exact_mod_cast lz77Complexity_le_two_mul_of_hammingDist_le_one hw1
  have hdiv : (lz77Complexity w' : ℝ) / (lz77Complexity w : ℝ) ≤ 2 := by
    rwa [div_le_iff₀ hpos]
  linarith

/-- Sharp 3-edit reference-bracket bound: for **every** $w' \in B(w, 3)$,
$$3 \cdot (\mathrm{countPhrasesWithStartsAtLeast}\ w\ w'\ 3 - 3)^2 \le 4 |w|,$$
forcing $C_{\mathrm{LZ77}}(w) \le \frac{2}{\sqrt{3}} \sqrt{|w|} + O(1) < \sqrt{\frac{3}{2}}
\sqrt{|w|}$
whenever $C_{\mathrm{LZ77}}(w') / C_{\mathrm{LZ77}}(w) \to 3$. -/
theorem three_mul_clean_three_sq_le_four_mul_length {α : Type*} [DecidableEq α]
    {w w' : List α} (hw' : w' ∈ hammingBall w 3) :
    3 * (countPhrasesWithStartsAtLeast w w' 3 - 3) ^ 2 ≤ 4 * w.length := by
  classical
  obtain ⟨hlen, hdist⟩ := hw'
  obtain ⟨E_ref, b, hcard_split, hb_σ, hn_ref, htwo_e, hgap_L, hgap_R⟩ :=
    exists_threeSplit_refSystem hlen
  set σ := mismatchPositions w w'
  have hσ_le : σ.card ≤ 3 := hdist
  have hb_le3 : b ≤ 3 := hb_σ.trans hσ_le
  have hsub_le_a : countPhrasesWithStartsAtLeast w w' 3 - 3 ≤ E_ref.card := by omega
  suffices hmain : 3 * E_ref.card ^ 2 ≤ 4 * w.length from
    (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hsub_le_a 2)).trans hmain
  by_cases hσ2 : σ.card ≤ 2
  · have hP3 : IsP3System E_ref σ := by
      refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
      · obtain ⟨i₁, hi₁, i₂, hi₂, hne_i⟩ :=
          Finset.one_lt_card.mp (lt_of_lt_of_le Nat.one_lt_two (htwo_e e he))
        have h1 := Finset.mem_filter.mp hi₁
        have h2 := Finset.mem_filter.mp hi₂
        rcases lt_or_gt_of_ne hne_i with hlt | hgt
        · exact ⟨i₁, h1.1, i₂, h2.1, h1.2.1, hlt, h2.2.2⟩
        · exact ⟨i₂, h2.1, i₁, h1.1, h2.2.1, hgt, h1.2.2⟩
      · refine ⟨fun hx ↦ ?_, fun hy ↦ ?_⟩
        · have hy_ne : e₁.2 ≠ e₂.2 := fun hy ↦ hne (Prod.ext hx hy)
          rcases lt_or_gt_of_ne hy_ne with hlt | hgt
          · obtain ⟨s, hs, hs1, hs2⟩ := hgap_L e₁ he₁ e₂ he₂ hx hlt
            have hsub : insert s (σ.filter fun t ↦ e₁.1 ≤ t ∧ t < e₁.2) ⊆ σ := by
              intro t ht
              rcases Finset.mem_insert.mp ht with rfl | ht'
              · exact hs
              · exact (Finset.mem_filter.mp ht').1
            have hnotMem : s ∉ σ.filter fun t ↦ e₁.1 ≤ t ∧ t < e₁.2 := by
              intro hm; have := (Finset.mem_filter.mp hm).2.2; omega
            have hc1 := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hnotMem] at hc1
            have hc2 := htwo_e e₁ he₁
            omega
          · obtain ⟨s, hs, hs1, hs2⟩ := hgap_L e₂ he₂ e₁ he₁ hx.symm hgt
            have hsub : insert s (σ.filter fun t ↦ e₂.1 ≤ t ∧ t < e₂.2) ⊆ σ := by
              intro t ht
              rcases Finset.mem_insert.mp ht with rfl | ht'
              · exact hs
              · exact (Finset.mem_filter.mp ht').1
            have hnotMem : s ∉ σ.filter fun t ↦ e₂.1 ≤ t ∧ t < e₂.2 := by
              intro hm; have := (Finset.mem_filter.mp hm).2.2; omega
            have hc1 := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hnotMem] at hc1
            have hc2 := htwo_e e₂ he₂
            omega
        · have hx_ne : e₁.1 ≠ e₂.1 := fun hx ↦ hne (Prod.ext hx hy)
          rcases lt_or_gt_of_ne hx_ne with hlt | hgt
          · obtain ⟨s, hs, hs1, hs2⟩ := hgap_R e₁ he₁ e₂ he₂ hy hlt
            have hsub : insert s (σ.filter fun t ↦ e₂.1 ≤ t ∧ t < e₂.2) ⊆ σ := by
              intro t ht
              rcases Finset.mem_insert.mp ht with rfl | ht'
              · exact hs
              · exact (Finset.mem_filter.mp ht').1
            have hnotMem : s ∉ σ.filter fun t ↦ e₂.1 ≤ t ∧ t < e₂.2 := by
              intro hm; have := (Finset.mem_filter.mp hm).2.1; omega
            have hc1 := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hnotMem] at hc1
            have hc2 := htwo_e e₂ he₂
            omega
          · obtain ⟨s, hs, hs1, hs2⟩ := hgap_R e₂ he₂ e₁ he₁ hy.symm hgt
            have hsub : insert s (σ.filter fun t ↦ e₁.1 ≤ t ∧ t < e₁.2) ⊆ σ := by
              intro t ht
              rcases Finset.mem_insert.mp ht with rfl | ht'
              · exact hs
              · exact (Finset.mem_filter.mp ht').1
            have hnotMem : s ∉ σ.filter fun t ↦ e₁.1 ≤ t ∧ t < e₁.2 := by
              intro hm; have := (Finset.mem_filter.mp hm).2.1; omega
            have hc1 := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hnotMem] at hc1
            have hc2 := htwo_e e₁ he₁
            omega
    have hp3 := prop_p3_nat hP3
    have hext_le : extent E_ref ≤ w.length := by omega
    have h2 : 2 * E_ref.card ^ 2 ≤ 2 * w.length :=
      hp3.trans ((Nat.mul_le_mul_right _ hσ2).trans (Nat.mul_le_mul_left 2 hext_le))
    nlinarith
  · have hσ_eq3 : σ.card = 3 := by omega
    have hs_len : (σ.sort (· ≤ ·)).length = 3 := by rw [Finset.length_sort, hσ_eq3]
    have hs_strict : (σ.sort (· ≤ ·)).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      have hle := List.pairwise_iff_getElem.mp (σ.pairwise_sort (· ≤ ·)) a b ha hb hab
      have hne_ab : a ≠ b := ne_of_lt hab
      have hne : (σ.sort (· ≤ ·))[a] ≠ (σ.sort (· ≤ ·))[b] := fun heq ↦
        hne_ab (Fin.ext_iff.mp ((List.nodup_iff_injective_getElem.mp (σ.sort_nodup (· ≤ ·)))
          (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) heq))
      omega
    set sList := σ.sort (· ≤ ·)
    have hsList_eq : sList = σ.sort (· ≤ ·) := rfl
    set s₀ := sList[0]'(by omega)
    set s₁ := sList[1]'(by omega)
    set s₂ := sList[2]'(by omega)
    have hs01 : s₀ < s₁ := List.pairwise_iff_getElem.mp hs_strict 0 1 (by omega) (by omega)
      (by omega)
    have hs12 : s₁ < s₂ := List.pairwise_iff_getElem.mp hs_strict 1 2 (by omega) (by omega)
      (by omega)
    have hmem_σ : ∀ t, t ∈ σ ↔ t = s₀ ∨ t = s₁ ∨ t = s₂ := by
      intro t
      rw [← σ.mem_sort (· ≤ ·), ← hsList_eq, List.mem_iff_getElem]
      constructor
      · rintro ⟨idx, hidx, rfl⟩
        have : idx = 0 ∨ idx = 1 ∨ idx = 2 := by omega
        rcases this with rfl | rfl | rfl
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, by omega, rfl⟩
        · exact ⟨1, by omega, rfl⟩
        · exact ⟨2, by omega, rfl⟩
    have he_cases : ∀ e ∈ E_ref,
        (e.1 ≤ s₀ ∧ s₁ < e.2) ∨ (s₀ < e.1 ∧ e.1 ≤ s₁ ∧ s₂ < e.2) := by
      intro e he
      obtain ⟨i₁, hi₁, i₂, hi₂, hne_i⟩ :=
        Finset.one_lt_card.mp (lt_of_lt_of_le Nat.one_lt_two (htwo_e e he))
      have h1 := Finset.mem_filter.mp hi₁
      have h2 := Finset.mem_filter.mp hi₂
      have hm1 := (hmem_σ i₁).mp h1.1
      have hm2 := (hmem_σ i₂).mp h2.1
      rcases hm1 with rfl | rfl | rfl <;> rcases hm2 with rfl | rfl | rfl <;> omega
    let A₁ := E_ref.filter fun e ↦ e.1 ≤ s₀ ∧ e.2 ≤ s₂
    let A₂ := E_ref.filter fun e ↦ e.1 ≤ s₀ ∧ s₂ < e.2
    let B := E_ref.filter fun e ↦ s₀ < e.1
    have hdisj12 : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
      have c1 := (Finset.mem_filter.mp h1).2
      have c2 := (Finset.mem_filter.mp h2).2
      omega
    have hdisj12B : Disjoint (A₁ ∪ A₂) B := Finset.disjoint_left.mpr fun e h12 hB ↦ by
      have cB := (Finset.mem_filter.mp hB).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have c1 := (Finset.mem_filter.mp h1).2; omega
      · have c2 := (Finset.mem_filter.mp h2).2; omega
    have hunion_all : (A₁ ∪ A₂) ∪ B = E_ref := by
      ext e
      simp only [Finset.mem_union, A₁, A₂, B, Finset.mem_filter]
      constructor
      · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
      · intro he
        by_cases hle0 : e.1 ≤ s₀
        · by_cases hle2 : e.2 ≤ s₂
          · exact .inl (.inl ⟨he, hle0, hle2⟩)
          · exact .inl (.inr ⟨he, hle0, by omega⟩)
        · exact .inr ⟨he, by omega⟩
    have hcard_part : A₁.card + A₂.card + B.card = E_ref.card := by
      rw [← Finset.card_union_of_disjoint hdisj12, ← Finset.card_union_of_disjoint hdisj12B,
        hunion_all]
    have hext_part : extent A₁ + extent A₂ + extent B = extent E_ref := by
      rw [← extent_union_of_disjoint hdisj12, ← extent_union_of_disjoint hdisj12B, hunion_all]
    have hblock_ext : ∀ (T : Finset (ℕ × ℕ)) (sL sR : ℕ), sL < sR →
        (∀ e ∈ T, e.1 ≤ sL ∧ sR < e.2) →
        (∀ e₁ ∈ T, ∀ e₂ ∈ T, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) →
        T.card ^ 2 + T.card * (sR - sL) ≤ extent T := by
      intro T sL sR _ hbounds hdisj_T
      let SR := T.image fun e ↦ e.2 - sR
      let SL := T.image fun e ↦ sL - e.1
      have hinjR : Set.InjOn (fun e : ℕ × ℕ ↦ e.2 - sR) (T : Set (ℕ × ℕ)) := by
        intro e₁ he₁ e₂ he₂ heq
        have b1 := hbounds e₁ he₁
        have b2 := hbounds e₂ he₂
        have heq2 : e₁.2 = e₂.2 := by dsimp only at heq; omega
        by_contra hne
        exact (hdisj_T e₁ he₁ e₂ he₂ hne).2 heq2
      have hinjL : Set.InjOn (fun e : ℕ × ℕ ↦ sL - e.1) (T : Set (ℕ × ℕ)) := by
        intro e₁ he₁ e₂ he₂ heq
        have b1 := hbounds e₁ he₁
        have b2 := hbounds e₂ he₂
        have heq1 : e₁.1 = e₂.1 := by dsimp only at heq; omega
        by_contra hne
        exact (hdisj_T e₁ he₁ e₂ he₂ hne).1 heq1
      have hposR : ∀ u ∈ SR, 1 ≤ u := by
        intro u hu
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hu
        have := hbounds e he
        omega
      have hR_ge := sum_pos_finset_ge hposR
      have hL_ge := sum_nonneg_finset_ge SL
      rw [Finset.card_image_of_injOn hinjR, Finset.sum_image hinjR] at hR_ge
      rw [Finset.card_image_of_injOn hinjL, Finset.sum_image hinjL] at hL_ge
      have hsplit : ∀ e ∈ T, e.2 - e.1 = (e.2 - sR) + (sR - sL) + (sL - e.1) := by
        intro e he; have := hbounds e he; omega
      have hsum : extent T =
          (∑ e ∈ T, (e.2 - sR)) + T.card * (sR - sL) + ∑ e ∈ T, (sL - e.1) := by
        rw [extent_eq_sum, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
          Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      rw [hsum]
      rcases Nat.eq_zero_or_pos T.card with hz | hpos_T
      · simp [hz]
      · obtain ⟨c, hc⟩ : ∃ c, T.card = c + 1 := ⟨T.card - 1, by omega⟩
        rw [hc] at hR_ge hL_ge ⊢
        simp only [Nat.add_sub_cancel] at hL_ge
        nlinarith
    have hA1_bounds : ∀ e ∈ A₁, e.1 ≤ s₀ ∧ s₁ < e.2 ∧ e.2 ≤ s₂ := by
      intro e he
      have hm := Finset.mem_filter.mp he
      have hc := he_cases e hm.1
      omega
    have hA2_bounds : ∀ e ∈ A₂, e.1 ≤ s₀ ∧ s₂ < e.2 := fun _ he ↦ (Finset.mem_filter.mp he).2
    have hB_bounds : ∀ e ∈ B, s₀ < e.1 ∧ e.1 ≤ s₁ ∧ s₂ < e.2 := by
      intro e he
      have hm := Finset.mem_filter.mp he
      have hc := he_cases e hm.1
      omega
    have hA1_disj : ∀ e₁ ∈ A₁, ∀ e₂ ∈ A₁, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 := by
      intro e₁ he₁ e₂ he₂ hne
      have m1 := (Finset.mem_filter.mp he₁).1
      have m2 := (Finset.mem_filter.mp he₂).1
      have b1 := hA1_bounds e₁ he₁
      have b2 := hA1_bounds e₂ he₂
      refine ⟨fun hx ↦ ?_, fun hy ↦ ?_⟩
      · have hy_ne : e₁.2 ≠ e₂.2 := fun hy ↦ hne (Prod.ext hx hy)
        rcases lt_or_gt_of_ne hy_ne with hlt | hgt
        · obtain ⟨s, hs, _, _⟩ := hgap_L e₁ m1 e₂ m2 hx hlt
          have := (hmem_σ s).mp hs; omega
        · obtain ⟨s, hs, _, _⟩ := hgap_L e₂ m2 e₁ m1 hx.symm hgt
          have := (hmem_σ s).mp hs; omega
      · have hx_ne : e₁.1 ≠ e₂.1 := fun hx ↦ hne (Prod.ext hx hy)
        rcases lt_or_gt_of_ne hx_ne with hlt | hgt
        · obtain ⟨s, hs, _, _⟩ := hgap_R e₁ m1 e₂ m2 hy hlt
          have := (hmem_σ s).mp hs; omega
        · obtain ⟨s, hs, _, _⟩ := hgap_R e₂ m2 e₁ m1 hy.symm hgt
          have := (hmem_σ s).mp hs; omega
    have hA2_disj : ∀ e₁ ∈ A₂, ∀ e₂ ∈ A₂, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 := by
      intro e₁ he₁ e₂ he₂ hne
      have m1 := (Finset.mem_filter.mp he₁).1
      have m2 := (Finset.mem_filter.mp he₂).1
      have b1 := hA2_bounds e₁ he₁
      have b2 := hA2_bounds e₂ he₂
      refine ⟨fun hx ↦ ?_, fun hy ↦ ?_⟩
      · have hy_ne : e₁.2 ≠ e₂.2 := fun hy ↦ hne (Prod.ext hx hy)
        rcases lt_or_gt_of_ne hy_ne with hlt | hgt
        · obtain ⟨s, hs, _, _⟩ := hgap_L e₁ m1 e₂ m2 hx hlt
          have := (hmem_σ s).mp hs; omega
        · obtain ⟨s, hs, _, _⟩ := hgap_L e₂ m2 e₁ m1 hx.symm hgt
          have := (hmem_σ s).mp hs; omega
      · have hx_ne : e₁.1 ≠ e₂.1 := fun hx ↦ hne (Prod.ext hx hy)
        rcases lt_or_gt_of_ne hx_ne with hlt | hgt
        · obtain ⟨s, hs, _, _⟩ := hgap_R e₁ m1 e₂ m2 hy hlt
          have := (hmem_σ s).mp hs; omega
        · obtain ⟨s, hs, _, _⟩ := hgap_R e₂ m2 e₁ m1 hy.symm hgt
          have := (hmem_σ s).mp hs; omega
    have hB_disj : ∀ e₁ ∈ B, ∀ e₂ ∈ B, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 := by
      intro e₁ he₁ e₂ he₂ hne
      have m1 := (Finset.mem_filter.mp he₁).1
      have m2 := (Finset.mem_filter.mp he₂).1
      have b1 := hB_bounds e₁ he₁
      have b2 := hB_bounds e₂ he₂
      refine ⟨fun hx ↦ ?_, fun hy ↦ ?_⟩
      · have hy_ne : e₁.2 ≠ e₂.2 := fun hy ↦ hne (Prod.ext hx hy)
        rcases lt_or_gt_of_ne hy_ne with hlt | hgt
        · obtain ⟨s, hs, _, _⟩ := hgap_L e₁ m1 e₂ m2 hx hlt
          have := (hmem_σ s).mp hs; omega
        · obtain ⟨s, hs, _, _⟩ := hgap_L e₂ m2 e₁ m1 hx.symm hgt
          have := (hmem_σ s).mp hs; omega
      · have hx_ne : e₁.1 ≠ e₂.1 := fun hx ↦ hne (Prod.ext hx hy)
        rcases lt_or_gt_of_ne hx_ne with hlt | hgt
        · obtain ⟨s, hs, _, _⟩ := hgap_R e₁ m1 e₂ m2 hy hlt
          have := (hmem_σ s).mp hs; omega
        · obtain ⟨s, hs, _, _⟩ := hgap_R e₂ m2 e₁ m1 hy.symm hgt
          have := (hmem_σ s).mp hs; omega
    have hz_le : B.card ≤ s₁ - s₀ := by
      let imgs := B.image fun e ↦ e.1 - (s₀ + 1)
      have hinj : Set.InjOn (fun e : ℕ × ℕ ↦ e.1 - (s₀ + 1)) (B : Set (ℕ × ℕ)) := by
        intro e₁ he₁ e₂ he₂ heq
        have b1 := hB_bounds e₁ he₁
        have b2 := hB_bounds e₂ he₂
        have heq1 : e₁.1 = e₂.1 := by dsimp only at heq; omega
        by_contra hne
        exact (hB_disj e₁ he₁ e₂ he₂ hne).1 heq1
      have hsub : imgs ⊆ Finset.range (s₁ - s₀) := by
        intro u hu
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hu
        have b1 := hB_bounds e he
        rw [Finset.mem_range]; omega
      have h1 := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injOn hinj, Finset.card_range] at h1
    have hx_le : A₁.card ≤ s₂ - s₁ := by
      let imgs := A₁.image fun e ↦ e.2 - (s₁ + 1)
      have hinj : Set.InjOn (fun e : ℕ × ℕ ↦ e.2 - (s₁ + 1)) (A₁ : Set (ℕ × ℕ)) := by
        intro e₁ he₁ e₂ he₂ heq
        have b1 := hA1_bounds e₁ he₁
        have b2 := hA1_bounds e₂ he₂
        have heq2 : e₁.2 = e₂.2 := by dsimp only at heq; omega
        by_contra hne
        exact (hA1_disj e₁ he₁ e₂ he₂ hne).2 heq2
      have hsub : imgs ⊆ Finset.range (s₂ - s₁) := by
        intro u hu
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hu
        have b1 := hA1_bounds e he
        rw [Finset.mem_range]; omega
      have h1 := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injOn hinj, Finset.card_range] at h1
    have h1 := hblock_ext A₁ s₀ s₁ hs01 (fun e he ↦ ⟨(hA1_bounds e he).1, (hA1_bounds e he).2.1⟩)
      hA1_disj
    have h2 := hblock_ext A₂ s₀ s₂ (hs01.trans hs12) hA2_bounds hA2_disj
    have h3 := hblock_ext B s₁ s₂ hs12 (fun e he ↦ ⟨(hB_bounds e he).2.1, (hB_bounds e he).2.2⟩)
      hB_disj
    have hs20 : A₁.card + B.card ≤ s₂ - s₀ := by omega
    set x := A₁.card
    set y := A₂.card
    set z := B.card
    have hquad_ext : (x + z) ^ 2 + y * (x + z) + y ^ 2 ≤ extent E_ref := by
      have hA1_ge : x ^ 2 + x * z ≤ extent A₁ :=
        (Nat.add_le_add_left (Nat.mul_le_mul_left x hz_le) _).trans h1
      have hA2_ge : y ^ 2 + y * (x + z) ≤ extent A₂ :=
        (Nat.add_le_add_left (Nat.mul_le_mul_left y hs20) _).trans h2
      have hB_ge : z ^ 2 + z * x ≤ extent B :=
        (Nat.add_le_add_left (Nat.mul_le_mul_left z hx_le) _).trans h3
      rw [← hext_part]
      nlinarith
    have hext_w : extent E_ref ≤ w.length := by omega
    have hz_alg : 3 * ((x : ℤ) + (y : ℤ) + (z : ℤ)) ^ 2 ≤
        4 * (((x : ℤ) + (z : ℤ)) ^ 2 + (y : ℤ) * ((x : ℤ) + (z : ℤ)) + (y : ℤ) ^ 2) := by
      have hsq : 0 ≤ ((x : ℤ) + (z : ℤ) - (y : ℤ)) ^ 2 := sq_nonneg _
      linarith [show 4 * (((x : ℤ) + (z : ℤ)) ^ 2 + (y : ℤ) * ((x : ℤ) + (z : ℤ)) + (y : ℤ) ^ 2) -
        3 * ((x : ℤ) + (y : ℤ) + (z : ℤ)) ^ 2 =
        ((x : ℤ) + (z : ℤ) - (y : ℤ)) ^ 2 by ring]
    have h3_card : 3 * (x + y + z) ^ 2 ≤ 4 * ((x + z) ^ 2 + y * (x + z) + y ^ 2) := by
      exact_mod_cast hz_alg
    rw [← hcard_part]
    exact h3_card.trans (Nat.mul_le_mul_left 4 (hquad_ext.trans hext_w))

/-- **Refutation of literal Proposition 4 (Part 2) at odd $k = 3$**
(`\label{prop:trichotomy-lower}`, `main.tex:272-277`): at $k = 3$, $\eta = 1/100$, and
$m = 2{,}000{,}000$, over *every* alphabet $\alpha$, no words $w, w' : \mathrm{List}\ \alpha$ of
length $n \ge m$ with $w' \in B(w, 3)$ can simultaneously satisfy
$C_{\mathrm{LZ77}}(w) \ge \sqrt{\frac{3 n}{2}} (1 - \eta)$ and
$\frac{C_{\mathrm{LZ77}}(w')}{C_{\mathrm{LZ77}}(w)} \ge 3 - \eta$. -/
theorem not_prop_trichotomy_lower_second_k_eq_three (α : Type*) [DecidableEq α] :
    ¬ ∃ (n : ℕ) (w w' : List α),
      2000000 ≤ n ∧ w.length = n ∧ w' ∈ hammingBall w 3 ∧
      Real.sqrt (3 * (n : ℝ) / 2) * (1 - 1 / 100) ≤ (lz77Complexity w : ℝ) ∧
      (lz77Complexity w' : ℝ) / (lz77Complexity w : ℝ) ≥ 3 - 1 / 100 := by
  rintro ⟨n, w, w', hn_min, hwn, hw', hC_ge, hrat⟩
  have hw_ne : w ≠ [] := by intro h; simp [h] at hwn; omega
  have hdecomp := lz77Complexity_le_one_add_p2AtLeast_add_p3AtLeast hw'
  set C : ℝ := (lz77Complexity w : ℝ)
  have hC_pos : 0 < C := Nat.cast_pos.mpr (lz77Complexity_pos_iff.mpr hw_ne)
  have hC'_ge : (3 - 1 / 100) * C ≤ (lz77Complexity w' : ℝ) := (le_div_iff₀ hC_pos).mp hrat
  have hp2_le1 : p2AtLeast w w' ≤ 1 := p2AtLeast_le_one w w'
  have hp3_prod : C * p3AtLeast w w' = (countPhrasesWithStartsAtLeast w w' 3 : ℝ) := by
    rw [mul_comm]
    exact p3AtLeast_mul_lz77Complexity w w'
  set c3 : ℕ := countPhrasesWithStartsAtLeast w w' 3
  have hc3_real_ge : (99 / 100 : ℝ) * C - 12 ≤ (c3 : ℝ) := by
    have hmul : C * (1 + p2AtLeast w w' + p3AtLeast w w') ≤ 2 * C + (c3 : ℝ) := by
      nlinarith [hp2_le1, hp3_prod]
    have hcast3 : (4 : ℝ) * ((3 : ℕ) : ℝ) = 12 := by norm_num
    rw [hcast3] at hdecomp
    linarith
  set S := Real.sqrt (3 * (n : ℝ) / 2)
  have hS_sq : S ^ 2 = 3 * (n : ℝ) / 2 := Real.sq_sqrt (by positivity)
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  have hn_real : (2000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_min
  have hS_ge_1500 : (1500 : ℝ) ≤ S := by
    have hsq : (1500 : ℝ) ^ 2 ≤ S ^ 2 := by rw [hS_sq]; linarith
    nlinarith
  have hc3_sub3_ge : (97 / 100 : ℝ) * S ≤ ((c3 - 3 : ℕ) : ℝ) := by
    have hpos_c3 : (97 / 100 : ℝ) * S + 3 ≤ (c3 : ℝ) := by nlinarith
    have hc3_ge3 : 3 ≤ c3 := by
      have : (3 : ℝ) ≤ (c3 : ℝ) := by linarith
      exact_mod_cast this
    have hcast : ((c3 - 3 : ℕ) : ℝ) = (c3 : ℝ) - 3 := Nat.cast_sub hc3_ge3
    linarith
  have hbound_nat := three_mul_clean_three_sq_le_four_mul_length hw'
  rw [hwn] at hbound_nat
  have hbound_real : 3 * ((c3 - 3 : ℕ) : ℝ) ^ 2 ≤ 4 * (n : ℝ) := by exact_mod_cast hbound_nat
  have hsq_low : ((97 / 100 : ℝ) * S) ^ 2 ≤ ((c3 - 3 : ℕ) : ℝ) ^ 2 := by
    have : 0 ≤ (97 / 100 : ℝ) * S := by positivity
    nlinarith
  have hcontra : 3 * (((97 / 100 : ℝ) * S) ^ 2) ≤ 4 * (n : ℝ) := by linarith
  have hexpand : 3 * (((97 / 100 : ℝ) * S) ^ 2) = (3 * (97 / 100) ^ 2 * (3 / 2)) * (n : ℝ) := by
    calc 3 * (((97 / 100 : ℝ) * S) ^ 2)
        = 3 * (97 / 100) ^ 2 * S ^ 2 := by ring
      _ = (3 * (97 / 100) ^ 2 * (3 / 2)) * (n : ℝ) := by rw [hS_sq]; ring
  rw [hexpand] at hcontra
  linarith

/-! ## Sharp Proposition 4 (`\label{prop:trichotomy-lower}`, `main.tex:261-278, 1380-1565`) -/

private theorem rpow_bound_part1 {k n M : ℕ} (hn_le : n ≤ k * (M + 2) ^ 3) :
    (k : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (k : ℝ) * ((M : ℝ) + 2) ^ 2 := by
  set X : ℝ := (k : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)
  set Y : ℝ := (k : ℝ) * ((M : ℝ) + 2) ^ 2
  have hX_nn : 0 ≤ X := by positivity
  have hY_nn : 0 ≤ Y := by positivity
  have hk3 : ((k : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (k : ℝ) := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (Nat.cast_nonneg k)]; norm_num
  have hn3 : ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = (n : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
  have hX3 : X ^ 3 = (k : ℝ) * (n : ℝ) ^ 2 := by
    calc X ^ 3 = ((k : ℝ) ^ (1 / 3 : ℝ)) ^ 3 * ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 3 := by
          dsimp only [X]; ring
      _ = (k : ℝ) * (n : ℝ) ^ 2 := by rw [hk3, hn3]
  have hn_real : (n : ℝ) ≤ (k : ℝ) * ((M : ℝ) + 2) ^ 3 := by exact_mod_cast hn_le
  have hY3 : (k : ℝ) * (n : ℝ) ^ 2 ≤ Y ^ 3 := by
    have hsq : (n : ℝ) ^ 2 ≤ ((k : ℝ) * ((M : ℝ) + 2) ^ 3) ^ 2 := by
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    have hY3_eq : Y ^ 3 = (k : ℝ) * ((k : ℝ) * ((M : ℝ) + 2) ^ 3) ^ 2 := by
      dsimp only [Y]; ring
    rw [hY3_eq]
    exact mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg k)
  have hle_cube : X ^ 3 ≤ Y ^ 3 := hX3 ▸ hY3
  by_contra hgt
  push Not at hgt
  have hpos_q : 0 < X ^ 2 + X * Y + Y ^ 2 := by nlinarith
  have hdiff : (X - Y) * (X ^ 2 + X * Y + Y ^ 2) = X ^ 3 - Y ^ 3 := by ring
  nlinarith

private theorem quad_eta_part1 (k : ℕ) {q M h_hd : ℕ} {η η' : ℝ}
    (hq4 : 4 ≤ q) (hM_ge : 2 * q ≤ M) (hh_le : h_hd ≤ 2 * q + 2)
    (h12 : 12 ≤ η' * (q : ℝ)) (hη'_le : η' ≤ η) :
    ((M : ℝ) + 2) ^ 2 * (1 - η') ≤ ((M : ℝ) + 1) ^ 2 ∧
    (2 - η) * ((k * (h_hd + (M + 1) ^ 2) : ℕ) : ℝ) ≤
      ((k * (h_hd + 2 * (M + 1) ^ 2) : ℕ) : ℝ) := by
  have hq4_r : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq4
  have hM_r : 2 * (q : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge
  have hh_r : (h_hd : ℝ) ≤ 2 * (q : ℝ) + 2 := by exact_mod_cast hh_le
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  refine ⟨by nlinarith, ?_⟩
  have h_ratio : (h_hd : ℝ) ≤ η' * ((M : ℝ) + 1) ^ 2 := by nlinarith
  have hη_nn : 0 ≤ η := by nlinarith
  have hh_nn : (0 : ℝ) ≤ (h_hd : ℝ) := Nat.cast_nonneg h_hd
  have hηh : 0 ≤ η * (h_hd : ℝ) := mul_nonneg hη_nn hh_nn
  have hηM : η' * ((M : ℝ) + 1) ^ 2 ≤ η * ((M : ℝ) + 1) ^ 2 :=
    mul_le_mul_of_nonneg_right hη'_le (sq_nonneg _)
  have h1 : (2 - η) * ((h_hd : ℝ) + ((M : ℝ) + 1) ^ 2) ≤
      (h_hd : ℝ) + 2 * ((M : ℝ) + 1) ^ 2 := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hk_nn
  push_cast
  linarith

/-- **Proposition 4 (Part 1, sharp form for all $k \ge 1$)** (`\label{prop:trichotomy-lower}`,
`main.tex:265-270, 1387-1488`): for every $k \ge 1$, $\eta > 0$, and $m_0 \in \mathbb{N}$, there
exist a finite alphabet `Fin N`, a word length $n \ge m_0$, and words $w, w' : \mathrm{List}\
(\mathrm{Fin}\ N)$ of length $n$ with $w' \in B(w, k)$ (and exact Hamming distance $k$) such that
$$C_{\mathrm{LZ77}}(w) \ge k^{1/3} n^{2/3} (1 - \eta) \quad\text{and}\quad
  \frac{C_{\mathrm{LZ77}}(w')}{C_{\mathrm{LZ77}}(w)} \ge 2 - \eta.$$ -/
theorem prop_trichotomy_lower_first {k : ℕ} (hk : 1 ≤ k) {η : ℝ} (hη : 0 < η) (m₀ : ℕ) :
    ∃ (N n : ℕ) (w w' : List (Fin N)),
      m₀ ≤ n ∧ w.length = n ∧ w' ∈ hammingBall w k ∧ wordHammingDist w w' = k ∧
      (k : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * (1 - η) ≤ (lz77Complexity w : ℝ) ∧
      2 - η ≤ (lz77Complexity w' : ℝ) / (lz77Complexity w : ℝ) := by
  let η' : ℝ := min η (1 / 2)
  have hη'_pos : 0 < η' := lt_min hη (by norm_num)
  have hη'_le : η' ≤ η := min_le_left _ _
  have hη'_half : η' ≤ 1 / 2 := min_le_right _ _
  obtain ⟨q, hq_def⟩ : ∃ q : ℕ, q = max (m₀ + 4) (Nat.ceil (12 / η') + 4) := ⟨_, rfl⟩
  obtain ⟨M, hM_def⟩ : ∃ M : ℕ, M = triNum q := ⟨_, rfl⟩
  let K := 4 + (M + 1) * (M + 1)
  let f := encodeProd k K (encodeTSym M)
  have hf : Function.Injective f := encodeProd_injective (encodeTSym_injective M)
  obtain ⟨W, hW_def⟩ : ∃ W, W = repWord k (tWord M) := ⟨_, rfl⟩
  obtain ⟨W', hW'_def⟩ : ∃ W', W' = repWord k (tEdited M) := ⟨_, rfl⟩
  have ht_dist := wordHammingDist_tWord_tEdited M
  have hW_len : W'.length = W.length := by
    rw [hW_def, hW'_def, length_repWord, length_repWord, ht_dist.2]
  have hW_dist : wordHammingDist W W' = k := by
    rw [hW_def, hW'_def, wordHammingDist_repWord k ht_dist.2, ht_dist.1, mul_one]
  have hfresh_tWord : ∃ u_init sym, tWord M = u_init ++ [sym] ∧ sym ∉ u_init :=
    tWord_end_fresh M
  have hfresh_tEdited : ∃ u_init sym, tEdited M = u_init ++ [sym] ∧ sym ∉ u_init :=
    tEdited_end_fresh M
  obtain ⟨h_hd, hh_def⟩ : ∃ h_hd : ℕ, h_hd = lz77Complexity (tHead M) := ⟨_, rfl⟩
  have hCW : lz77Complexity W = k * (h_hd + (M + 1) ^ 2) := by
    rw [hW_def, lz77Complexity_repWord k hfresh_tWord, lz77Complexity_tWord, ← hh_def]
  have hCW' : lz77Complexity W' = k * (h_hd + 2 * (M + 1) ^ 2) := by
    rw [hW'_def, lz77Complexity_repWord k hfresh_tEdited, lz77Complexity_tEdited, ← hh_def]
  have hh_le : h_hd ≤ 2 * q + 2 := by
    subst hM_def
    exact hh_def ▸ lz77Complexity_tHead_triNum_le q
  have hq_ge4 : 4 ≤ q := by
    have : Nat.ceil (12 / η') + 4 ≤ q := hq_def ▸ le_max_right _ _
    omega
  have hq_m0 : m₀ + 4 ≤ q := hq_def ▸ le_max_left _ _
  have h2M : 2 * M = q * (q + 1) := hM_def ▸ two_mul_triNum q
  have hM_ge_2q : 2 * q ≤ M := by nlinarith
  have h12_le : 12 ≤ η' * (q : ℝ) := by
    have hceil : (12 / η' : ℝ) ≤ (Nat.ceil (12 / η') : ℝ) := Nat.le_ceil _
    have hq_real : (12 / η' : ℝ) ≤ (q : ℝ) :=
      hceil.trans (by
        have : Nat.ceil (12 / η') ≤ q :=
          le_trans (Nat.le_add_right _ 4) (hq_def ▸ le_max_right _ _)
        exact_mod_cast this)
    have := (div_le_iff₀ hη'_pos).mp hq_real
    linarith
  obtain ⟨hlen_ub, hlen_lb⟩ := length_tWord_le M
  obtain ⟨n, hn_def⟩ : ∃ n, n = W.length := ⟨_, rfl⟩
  have hn_eq : n = k * (tWord M).length := by rw [hn_def, hW_def, length_repWord]
  have hn_le : n ≤ k * (M + 2) ^ 3 := hn_eq ▸ Nat.mul_le_mul_left k hlen_ub
  obtain ⟨hM_step, hrat_step⟩ :=
    quad_eta_part1 k hq_ge4 hM_ge_2q hh_le h12_le hη'_le
  refine ⟨k * K, n, W.map f, W'.map f, ?_, by simp [hn_def], ?_, ?_, ?_, ?_⟩
  · have hm1 : m₀ ≤ (M + 1) ^ 2 := by nlinarith
    have hm2 : (M + 1) ^ 2 ≤ k * (tWord M).length := by nlinarith
    omega
  · exact ⟨by simp [hW_len], by rw [wordHammingDist_map_of_injective hf, hW_dist]⟩
  · rw [wordHammingDist_map_of_injective hf, hW_dist]
  · rw [lz77Complexity_map_of_injective hf, hCW]
    have hX_le_Y := rpow_bound_part1 hn_le
    have h1mη : 1 - η ≤ 1 - η' := by linarith
    have h1mη'_nn : 0 ≤ 1 - η' := by linarith
    have hX_nn : 0 ≤ (k : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by positivity
    have hCW_ge : (k : ℝ) * ((M : ℝ) + 1) ^ 2 ≤ ((k * (h_hd + (M + 1) ^ 2) : ℕ) : ℝ) := by
      have : k * (M + 1) ^ 2 ≤ k * (h_hd + (M + 1) ^ 2) :=
        Nat.mul_le_mul_left k (Nat.le_add_left _ _)
      exact_mod_cast this
    calc (k : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * (1 - η)
        ≤ (k : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * (1 - η') :=
          mul_le_mul_of_nonneg_left h1mη hX_nn
      _ ≤ ((k : ℝ) * ((M : ℝ) + 2) ^ 2) * (1 - η') :=
          mul_le_mul_of_nonneg_right hX_le_Y h1mη'_nn
      _ = (k : ℝ) * (((M : ℝ) + 2) ^ 2 * (1 - η')) := by ring
      _ ≤ (k : ℝ) * ((M : ℝ) + 1) ^ 2 :=
          mul_le_mul_of_nonneg_left hM_step (Nat.cast_nonneg k)
      _ ≤ ((k * (h_hd + (M + 1) ^ 2) : ℕ) : ℝ) := hCW_ge
  · rw [lz77Complexity_map_of_injective hf, lz77Complexity_map_of_injective hf, hCW, hCW']
    have hden_pos : (0 : ℝ) < ((k * (h_hd + (M + 1) ^ 2) : ℕ) : ℝ) := by
      have : 0 < k * (h_hd + (M + 1) ^ 2) := by positivity
      exact_mod_cast this
    rwa [le_div_iff₀ hden_pos]

private def encodeVSymNat (p : ℕ) : VSym p → ℕ
  | .c => 0
  | .d => 1
  | .f => 2
  | .e j => 3 + j.1

private def encodeVSym (p : ℕ) (x : VSym p) : Fin (p + 5) :=
  ⟨encodeVSymNat p x, by rcases x with _ | _ | _ | j <;> simp only [encodeVSymNat] <;> omega⟩

private theorem encodeVSym_injective (p : ℕ) : Function.Injective (encodeVSym p) := by
  rintro (_ | _ | _ | j₁) (_ | _ | _ | j₂) h <;>
    (have hnat := Fin.mk.inj h; simp [encodeVSymNat] at hnat) <;>
    first | rfl | omega | exact congrArg VSym.e (Fin.ext (by omega))

private theorem sqrt_eta_part2 {k' n p q s : ℕ} {η η' : ℝ}
    (hn_le : n ≤ k' * (p + 4) ^ 2) (hq4 : 4 ≤ q) (hp_ge : 2 * q ≤ p)
    (h2p : 2 * p = q * (q + 1)) (hs_le : s ≤ 2 * q + 4) (h12 : 12 ≤ η' * (q : ℝ))
    (hη'_le : η' ≤ η) :
    Real.sqrt ((k' : ℝ) * (n : ℝ)) ≤ (k' : ℝ) * ((p : ℝ) + 4) ∧
    ((p : ℝ) + 4) * (1 - η') ≤ (p : ℝ) + 1 ∧
    (3 - η) * ((k' * (s + (p + 1)) : ℕ) : ℝ) ≤
      ((k' * (s + 3 * (p + 1)) : ℕ) : ℝ) := by
  have hsqrt : Real.sqrt ((k' : ℝ) * (n : ℝ)) ≤ (k' : ℝ) * ((p : ℝ) + 4) := by
    have hrhs_nn : 0 ≤ (k' : ℝ) * ((p : ℝ) + 4) := by positivity
    have hn_r : (n : ℝ) ≤ (k' : ℝ) * ((p : ℝ) + 4) ^ 2 := by exact_mod_cast hn_le
    have hk'_nn : (0 : ℝ) ≤ (k' : ℝ) := Nat.cast_nonneg k'
    have hsq : (Real.sqrt ((k' : ℝ) * (n : ℝ))) ^ 2 ≤ ((k' : ℝ) * ((p : ℝ) + 4)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      nlinarith
    nlinarith
  have hp_r : 2 * (q : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge
  have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hs_r : (s : ℝ) ≤ 2 * (q : ℝ) + 4 := by exact_mod_cast hs_le
  have h2p_r : 2 * (p : ℝ) = (q : ℝ) * ((q : ℝ) + 1) := by exact_mod_cast h2p
  have hq4_r : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq4
  have hk'_nn : (0 : ℝ) ≤ (k' : ℝ) := Nat.cast_nonneg k'
  refine ⟨hsqrt, by nlinarith, ?_⟩
  have h2s_le : 2 * (s : ℝ) ≤ η' * ((p : ℝ) + 1) := by nlinarith
  have hη_nn : 0 ≤ η := by nlinarith
  have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hηs : 0 ≤ η * (s : ℝ) := mul_nonneg hη_nn hs_nn
  have hηp : η' * ((p : ℝ) + 1) ≤ η * ((p : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right hη'_le (by linarith)
  have h1 : (3 - η) * ((s : ℝ) + ((p : ℝ) + 1)) ≤ (s : ℝ) + 3 * ((p : ℝ) + 1) := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hk'_nn
  push_cast
  linarith

/-- **Proposition 4 (Part 2, sharp general-$k$ form with $\lfloor k / 2 \rfloor$)**
(`\label{prop:trichotomy-lower}`, `main.tex:272-277, 1490-1565`): for every integer $k \ge 2$,
$\eta > 0$, and $m_0 \in \mathbb{N}$, setting $k' = \lfloor k / 2 \rfloor \ge 1$, there exist a
finite alphabet `Fin N`, a word length $n \ge m_0$, and words $w, w' : \mathrm{List}\ (\mathrm{Fin}\
N)$ of length $n$ with $\Delta(w, w') = 2 k' \le k$ (`w' ∈ hammingBall w k`) such that
$$C_{\mathrm{LZ77}}(w) \ge \sqrt{k' \cdot n}\, (1 - \eta) \quad\text{and}\quad
  \frac{C_{\mathrm{LZ77}}(w')}{C_{\mathrm{LZ77}}(w)} \ge 3 - \eta.$$ -/
theorem prop_trichotomy_lower_second {k : ℕ} (hk : 2 ≤ k) {η : ℝ} (hη : 0 < η) (m₀ : ℕ) :
    ∃ (N n : ℕ) (w w' : List (Fin N)),
      m₀ ≤ n ∧ w.length = n ∧ w' ∈ hammingBall w k ∧ wordHammingDist w w' = 2 * (k / 2) ∧
      Real.sqrt (((k / 2 : ℕ) : ℝ) * (n : ℝ)) * (1 - η) ≤ (lz77Complexity w : ℝ) ∧
      3 - η ≤ (lz77Complexity w' : ℝ) / (lz77Complexity w : ℝ) := by
  obtain ⟨k', hk'_def⟩ : ∃ k' : ℕ, k' = k / 2 := ⟨_, rfl⟩
  have hk'_pos : 1 ≤ k' := by omega
  have h2k'_le : 2 * k' ≤ k := by omega
  let η' : ℝ := min η (1 / 2)
  have hη'_pos : 0 < η' := lt_min hη (by norm_num)
  have hη'_le : η' ≤ η := min_le_left _ _
  have hη'_half : η' ≤ 1 / 2 := min_le_right _ _
  obtain ⟨q, hq_def⟩ : ∃ q : ℕ, q = max (m₀ + 4) (Nat.ceil (12 / η') + 4) := ⟨_, rfl⟩
  obtain ⟨p, hp_def⟩ : ∃ p : ℕ, p = triNum q := ⟨_, rfl⟩
  let f := encodeProd k' (p + 5) (encodeVSym p)
  have hf : Function.Injective f := encodeProd_injective (encodeVSym_injective p)
  obtain ⟨W, hW_def⟩ : ∃ W, W = repWord k' (vWord p) := ⟨_, rfl⟩
  obtain ⟨W', hW'_def⟩ : ∃ W', W' = repWord k' (vEdited p) := ⟨_, rfl⟩
  have hv_dist := wordHammingDist_vWord_vEdited p
  have hW_len : W'.length = W.length := by
    rw [hW_def, hW'_def, length_repWord, length_repWord, hv_dist.2]
  have hW_dist : wordHammingDist W W' = 2 * k' := by
    rw [hW_def, hW'_def, wordHammingDist_repWord k' hv_dist.2, hv_dist.1, mul_comm]
  have hfresh_vWord : ∃ u_init sym, vWord p = u_init ++ [sym] ∧ sym ∉ u_init :=
    vWord_end_fresh p
  have hfresh_vEdited : ∃ u_init sym, vEdited p = u_init ++ [sym] ∧ sym ∉ u_init :=
    vEdited_end_fresh p
  obtain ⟨s, hs_def⟩ : ∃ s : ℕ, s = lz77Complexity (vBlock p p ⟨p + 1, by omega⟩) := ⟨_, rfl⟩
  have hCW : lz77Complexity W = k' * (s + (p + 1)) := by
    rw [hW_def, lz77Complexity_repWord k' hfresh_vWord, lz77Complexity_vWord, ← hs_def]
  have hCW' : lz77Complexity W' = k' * (s + 3 * (p + 1)) := by
    rw [hW'_def, lz77Complexity_repWord k' hfresh_vEdited, lz77Complexity_vEdited, ← hs_def]
  have hs_le : s ≤ 2 * q + 4 := by
    subst hp_def
    exact hs_def ▸ lz77Complexity_vBlock_triNum_le q
  have hq_ge4 : 4 ≤ q := by
    have : Nat.ceil (12 / η') + 4 ≤ q := hq_def ▸ le_max_right _ _
    omega
  have hq_m0 : m₀ + 4 ≤ q := hq_def ▸ le_max_left _ _
  have h2p : 2 * p = q * (q + 1) := hp_def ▸ two_mul_triNum q
  have hp_ge_2q : 2 * q ≤ p := by nlinarith
  have h12_le : 12 ≤ η' * (q : ℝ) := by
    have hceil : (12 / η' : ℝ) ≤ (Nat.ceil (12 / η') : ℝ) := Nat.le_ceil _
    have hq_real : (12 / η' : ℝ) ≤ (q : ℝ) :=
      hceil.trans (by
        have : Nat.ceil (12 / η') ≤ q :=
          le_trans (Nat.le_add_right _ 4) (hq_def ▸ le_max_right _ _)
        exact_mod_cast this)
    have := (div_le_iff₀ hη'_pos).mp hq_real
    linarith
  obtain ⟨hlen_ub, hlen_lb⟩ := length_vWord_le p
  obtain ⟨n, hn_def⟩ : ∃ n, n = W.length := ⟨_, rfl⟩
  have hn_eq : n = k' * (vWord p).length := by rw [hn_def, hW_def, length_repWord]
  have hn_le : n ≤ k' * (p + 4) ^ 2 := hn_eq ▸ Nat.mul_le_mul_left k' hlen_ub
  obtain ⟨hsqrt_le, hp_step, hrat_step⟩ :=
    sqrt_eta_part2 hn_le hq_ge4 hp_ge_2q h2p hs_le h12_le hη'_le
  refine ⟨k' * (p + 5), n, W.map f, W'.map f, ?_, by simp [hn_def], ?_, ?_, ?_, ?_⟩
  · have hm1 : m₀ ≤ (p + 1) ^ 2 := by nlinarith
    have hm2 : (p + 1) ^ 2 ≤ k' * (vWord p).length := by nlinarith
    omega
  · refine ⟨by simp [hW_len], ?_⟩
    rw [wordHammingDist_map_of_injective hf, hW_dist]
    exact h2k'_le
  · rw [wordHammingDist_map_of_injective hf, hW_dist, hk'_def]
  · rw [lz77Complexity_map_of_injective hf, hCW, ← hk'_def]
    have h1mη : 1 - η ≤ 1 - η' := by linarith
    have h1mη'_nn : 0 ≤ 1 - η' := by linarith
    have hCW_ge : (k' : ℝ) * ((p : ℝ) + 1) ≤ ((k' * (s + (p + 1)) : ℕ) : ℝ) := by
      have : k' * (p + 1) ≤ k' * (s + (p + 1)) := Nat.mul_le_mul_left k' (Nat.le_add_left _ _)
      exact_mod_cast this
    calc Real.sqrt ((k' : ℝ) * (n : ℝ)) * (1 - η)
        ≤ Real.sqrt ((k' : ℝ) * (n : ℝ)) * (1 - η') :=
          mul_le_mul_of_nonneg_left h1mη (Real.sqrt_nonneg _)
      _ ≤ ((k' : ℝ) * ((p : ℝ) + 4)) * (1 - η') :=
          mul_le_mul_of_nonneg_right hsqrt_le h1mη'_nn
      _ = (k' : ℝ) * (((p : ℝ) + 4) * (1 - η')) := by ring
      _ ≤ (k' : ℝ) * ((p : ℝ) + 1) := mul_le_mul_of_nonneg_left hp_step (Nat.cast_nonneg k')
      _ ≤ ((k' * (s + (p + 1)) : ℕ) : ℝ) := hCW_ge
  · rw [lz77Complexity_map_of_injective hf, lz77Complexity_map_of_injective hf, hCW, hCW']
    have hden_pos : (0 : ℝ) < ((k' * (s + (p + 1)) : ℕ) : ℝ) := by
      have : 0 < k' * (s + (p + 1)) := by positivity
      exact_mod_cast this
    rwa [le_div_iff₀ hden_pos]

/-- **Proposition 4 (Part 2, exact $\sqrt{kn/2}$ form for all even $k \ge 2$)**
(`\label{prop:trichotomy-lower}`, `main.tex:272-277, 1504`): when $k = 2 k' \ge 2$ is even,
there exist a finite alphabet `Fin N`, a word length $n \ge m_0$, and words $w, w' : \mathrm{List}\
(\mathrm{Fin}\ N)$ of length $n$ at exact Hamming distance $k$ (`w' ∈ hammingBall w k`) such that
$$C_{\mathrm{LZ77}}(w) \ge \sqrt{\frac{k n}{2}}\, (1 - \eta) \quad\text{and}\quad
  \frac{C_{\mathrm{LZ77}}(w')}{C_{\mathrm{LZ77}}(w)} \ge 3 - \eta.$$ -/
theorem prop_trichotomy_lower_second_even {k : ℕ} (hk : 2 ≤ k) (heven : Even k)
    {η : ℝ} (hη : 0 < η) (m₀ : ℕ) :
    ∃ (N n : ℕ) (w w' : List (Fin N)),
      m₀ ≤ n ∧ w.length = n ∧ w' ∈ hammingBall w k ∧ wordHammingDist w w' = k ∧
      Real.sqrt ((k : ℝ) * (n : ℝ) / 2) * (1 - η) ≤ (lz77Complexity w : ℝ) ∧
      3 - η ≤ (lz77Complexity w' : ℝ) / (lz77Complexity w : ℝ) := by
  obtain ⟨k', rfl⟩ := even_iff_two_dvd.mp heven
  obtain ⟨N, n, w, w', hm₀, hlen, hball, hdist, hC, hrat⟩ :=
    prop_trichotomy_lower_second hk hη m₀
  have hdiv : 2 * k' / 2 = k' := by omega
  rw [hdiv] at hdist hC
  refine ⟨N, n, w, w', hm₀, hlen, hball, hdist, ?_, hrat⟩
  have hhalf : ((2 * k' : ℕ) : ℝ) * (n : ℝ) / 2 = (k' : ℝ) * (n : ℝ) := by
    push_cast; ring
  rw [hhalf]
  exact hC

end Papers.arxiv_2602_19649
