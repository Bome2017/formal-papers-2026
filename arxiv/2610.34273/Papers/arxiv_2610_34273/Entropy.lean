module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanyi Zhou, "Asymptotic Rank of Weighted
   Graph Tensors via Completely Positive Bounds", arXiv:2610.34273,
   https://arxiv.org/abs/2610.34273. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34273.Separation

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Fin.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.3: The Entropy Inequality (`cor:entropy`)

This module formalizes Section 3.3 (Corollary 3.5 `cor:entropy` and `shannonEntropy`) of Huanyi
Zhou, *Asymptotic Rank of Weighted Graph Tensors via Completely Positive Bounds*
(`arXiv:2610.34273`).
-/

public section

namespace Papers.arxiv_2610_34273

open PaperLib

/-! ### Section 3.3: The Entropy Inequality (`cor:entropy`) -/

/-- Shannon entropy `H(θ_1, ..., θ_s) = - ∑_{i=1}^s θ_i ln θ_i` (`0 ln 0 = 0`, `cor:entropy`). -/
@[expose] noncomputable def shannonEntropy {s : ℕ} (θ : Fin s → ℝ) : ℝ :=
  - ∑ i : Fin s, θ i * Real.log (θ i)

theorem shannonEntropy_eq {s : ℕ} (θ : Fin s → ℝ) :
    shannonEntropy θ = - ∑ i : Fin s, θ i * Real.log (θ i) := rfl

/-- Elementary binomial maximum-term lower bound: for `0 ≤ c ≤ N`, the `c`-th binomial term for
`p = c / N` is at least `1 / (N + 1)`! -/
private theorem inv_add_one_le_choose_mul_pow {N c : ℕ} (hc : c ≤ N) :
    ((N + 1 : ℕ) : ℝ)⁻¹ ≤
      (N.choose c : ℝ) *
        (if N = 0 then 1 else ((c : ℝ) / (N : ℝ)) ^ c * (((N - c : ℕ) : ℝ) / (N : ℝ)) ^ (N -
          c)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · have hc0 : c = 0 := by omega
    subst hc0; simp
  · rw [ifNeg hN_pos.ne']
    have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    rcases Nat.eq_zero_or_pos c with rfl | hc_pos
    · simp only [Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, zero_div, pow_zero,
        Nat.sub_zero, div_self hNR_pos.ne', one_pow, mul_one]
      rw [inv_le_one₀ (by positivity)]
      exact_mod_cast Nat.le_add_left 1 N
    · rcases eq_or_lt_of_le hc with rfl | hc_lt
      · simp only [Nat.choose_self, Nat.cast_one, div_self hNR_pos.ne', one_pow, Nat.sub_self,
          pow_zero, mul_one]
        rw [inv_le_one₀ (by positivity)]
        exact_mod_cast Nat.le_add_left 1 c
      · -- 0 < c < N: show T k ≤ T c for all k ≤ N, then sum over Finset.range (N + 1)!
        set p : ℝ := (c : ℝ) / (N : ℝ)
        set q : ℝ := ((N - c : ℕ) : ℝ) / (N : ℝ)
        have hp_pos : 0 < p := div_pos (by exact_mod_cast hc_pos) hNR_pos
        have hq_pos : 0 < q := div_pos (by exact_mod_cast (Nat.sub_pos_of_lt hc_lt)) hNR_pos
        let T : ℕ → ℝ := fun k ↦ p ^ k * q ^ (N - k) * (N.choose k : ℝ)
        -- Step recurrence: (k + 1) * q * T (k + 1) = (N - k) * p * T k for k < N!
        have hstep : ∀ {k : ℕ}, k < N →
            ((k + 1 : ℕ) : ℝ) * q * T (k + 1) = ((N - k : ℕ) : ℝ) * p * T k := by
          intro k hk
          have hch : (k + 1) * N.choose (k + 1) = (N - k) * N.choose k := by
            have := Nat.add_one_mul_choose_eq N k
            -- Note: (N + 1) * choose N k vs succ_mul_choose_eq:
            -- Wait: Nat.succ_mul_choose_eq N k says N.succ * N.choose k = N.choose k.succ * k.succ?
            -- Let's check: use Nat.choose_succ_right_eq: choose N (k + 1) * (k + 1) = choose N k *
            -- (N - k)!
            rw [mul_comm, Nat.choose_succ_right_eq N k, mul_comm]
          have hchR : ((k + 1 : ℕ) : ℝ) * (N.choose (k + 1) : ℝ) =
              ((N - k : ℕ) : ℝ) * (N.choose k : ℝ) := by exact_mod_cast hch
          have hsub : N - k = (N - (k + 1)) + 1 := by omega
          have hq_pow : q ^ (N - k) = q ^ (N - (k + 1)) * q := by rw [hsub, pow_succ]
          dsimp [T]
          rw [pow_succ p k, hq_pow]
          calc ((k + 1 : ℕ) : ℝ) * q * (p ^ k * p * q ^ (N - (k + 1)) * (N.choose (k + 1) : ℝ))
              = p ^ k * p * q ^ (N - (k + 1)) * q * (((k + 1 : ℕ) : ℝ) * (N.choose (k + 1) : ℝ)) :=
                by ring
            _ = p ^ k * p * q ^ (N - (k + 1)) * q * (((N - k : ℕ) : ℝ) * (N.choose k : ℝ)) :=
                by rw [hchR]
            _ = ((N - k : ℕ) : ℝ) * p * (p ^ k * (q ^ (N - (k + 1)) * q) * (N.choose k : ℝ)) :=
                by ring
        have hinc : ∀ k ≤ c, T k ≤ T c := by
          have hup : ∀ (k m : ℕ), k + m ≤ c → T k ≤ T (k + m) := by
            intro k m
            induction m with
            | zero => intro _; simp
            | succ m ih =>
              intro hkm
              have hlt_N : k + m < N := by omega
              have hrel := hstep hlt_N
              have hineq_nat : (k + m + 1) * (N - c) ≤ c * (N - (k + m)) :=
                Nat.mul_le_mul (by omega) (by omega)
              have hineq_R : ((k + m + 1 : ℕ) : ℝ) * q ≤ ((N - (k + m) : ℕ) : ℝ) * p := by
                dsimp [p, q]
                rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right hNR_pos]
                have : ((k + m + 1) * (N - c) : ℕ) ≤ (N - (k + m)) * c := by
                  rw [mul_comm (N - _)]; exact hineq_nat
                exact_mod_cast this
              have hT_nn : 0 ≤ T (k + m) := by dsimp [T]; positivity
              have hpos_lhs : 0 < ((k + m + 1 : ℕ) : ℝ) * q := mul_pos (by positivity) hq_pos
              have hle_step : T (k + m) ≤ T (k + m + 1) := by
                nlinarith [mul_le_mul_of_nonneg_right hineq_R hT_nn]
              exact (ih (by omega)).trans hle_step
          intro k hkc
          simpa [Nat.add_sub_of_le hkc] using hup k (c - k) (by omega)
        have hdec : ∀ k, c ≤ k → k ≤ N → T k ≤ T c := by
          intro k hck hkN
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hck
          clear hck
          induction m with
          | zero => simp
          | succ m ih =>
            have hcm_lt : c + m < N := by omega
            have hrel := hstep hcm_lt
            have hineq_nat : c * (N - (c + m)) ≤ (c + m + 1) * (N - c) :=
              Nat.mul_le_mul (by omega) (by omega)
            have hineq_R : ((N - (c + m) : ℕ) : ℝ) * p ≤ ((c + m + 1 : ℕ) : ℝ) * q := by
              dsimp [p, q]
              rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right hNR_pos]
              have : ((N - (c + m)) * c : ℕ) ≤ (c + m + 1) * (N - c) := by
                rw [mul_comm]; exact hineq_nat
              exact_mod_cast this
            have hT_nn : 0 ≤ T (c + m) := by dsimp [T]; positivity
            have hpos_lhs : 0 < ((c + m + 1 : ℕ) : ℝ) * q := mul_pos (by positivity) hq_pos
            have hle1 : T (c + m + 1) ≤ T (c + m) := by
              nlinarith [mul_le_mul_of_nonneg_right hineq_R hT_nn]
            exact hle1.trans (ih (by omega))
        have hall : ∀ k ∈ Finset.range (N + 1), T k ≤ T c := by
          intro k hk
          have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rcases le_or_gt k c with hkc | hck
          · exact hinc k hkc
          · exact hdec k (by omega) hkN
        have hpq1 : p + q = 1 := by
          dsimp [p, q]; rw [← add_div, div_eq_one_iff_eq hNR_pos.ne']
          exact_mod_cast Nat.add_sub_of_le hc
        have hsum1 : ∑ k ∈ Finset.range (N + 1), T k = 1 := by
          have := add_pow p q N
          rw [hpq1, one_pow] at this
          simpa [T] using this.symm
        have hsum_le : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * T c := by
          rw [← hsum1]
          simpa using Finset.sum_le_card_nsmul (Finset.range (N + 1)) T (T c) hall
        have hTc_eq : (N.choose c : ℝ) * (p ^ c * q ^ (N - c)) = T c := by dsimp [T]; ring
        rw [hTc_eq, ← one_div, div_le_iff₀ (by positivity)]
        linarith

/-- Multinomial word count `|{w : Fin N → Fin s | ∀ i, card {r | w r = i} = c i}|` satisfies
`1 ≤ card` and `((N + 1) ^ s)⁻¹ * ∏_{i : Fin s} (if c i =
  0 then 1 else (N / c i) ^ (c i)) ≤ card`! -/
private theorem sectorWords_card_ge :
    ∀ {s : ℕ} (_hs : 0 < s) (N : ℕ) (c : Fin s → ℕ) (_hsum : ∑ i : Fin s, c i = N),
      let W : Finset (Fin N → Fin s) :=
        Finset.univ.filter fun w ↦ ∀ i : Fin s, (Finset.univ.filter fun r ↦ w r = i).card = c i
      1 ≤ W.card ∧
      (((N + 1 : ℕ) : ℝ) ^ s)⁻¹ *
          (∏ i : Fin s, if c i = 0 then (1 : ℝ) else ((N : ℝ) / (c i : ℝ)) ^ (c i)) ≤
        (W.card : ℝ)
  | 0, _hs, _, _, _ => by omega
  | 1, _, N, c, hsum => by
    have hc0 : c 0 = N := by simpa [Fin.sum_univ_one] using hsum
    intro W
    have hW_eq : W = {fun _ ↦ 0} := by
      ext w
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _
        funext r; exact Subsingleton.elim (w r) 0
      · rintro rfl i
        rw [Subsingleton.elim i 0, hc0]
        simp
    rw [hW_eq, Finset.card_singleton, Nat.cast_one, pow_one, Fin.prod_univ_one, hc0]
    refine ⟨le_rfl, ?_⟩
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      rw [ifNeg hN.ne', div_self hNR, one_pow, mul_one, inv_le_one₀ (by positivity)]
      exact_mod_cast Nat.le_add_left 1 N
  | s + 2, _, N, c, hsum => by
    intro W
    have hc0_le : c 0 ≤ N := by
      rw [← hsum, Fin.sum_univ_succ]; omega
    set N' : ℕ := N - c 0
    let c' : Fin (s + 1) → ℕ := fun j ↦ c j.succ
    have hsum' : ∑ j : Fin (s + 1), c' j = N' := by
      have := Fin.sum_univ_succ c
      rw [hsum] at this
      dsimp [c', N']; omega
    obtain ⟨hcard_pos', hbound'⟩ := sectorWords_card_ge (Nat.succ_pos s) N' c' hsum'
    set W' : Finset (Fin N' → Fin (s + 1)) :=
      Finset.univ.filter fun w' ↦
        ∀ j : Fin (s + 1), (Finset.univ.filter fun r ↦ w' r = j).card = c' j
    -- Bijection between (S ∈ powersetCard (c 0) univ) × (w' ∈ W') and W!
    -- For each S of card c 0, Sᶜ has card N - c 0 = N', so Sᶜ.orderIsoOfFin _ : Fin N' ≃o Sᶜ!
    have hcompl_card : ∀ S ∈ Finset.powersetCard (c 0) (Finset.univ : Finset (Fin N)),
        Sᶜ.card = N' := by
      intro S hS
      have hSc := (Finset.mem_powersetCard.mp hS).2
      rw [Finset.card_compl, Fintype.card_fin, hSc]
    let buildWord : ∀ (S : Finset (Fin N)),
        S ∈ Finset.powersetCard (c 0) Finset.univ → (Fin N' → Fin (s + 1)) → (Fin N →
          Fin (s + 2)) :=
      fun S hS w' r ↦
        if hr : r ∈ S then 0
        else (w' ((Sᶜ.orderIsoOfFin (hcompl_card S hS)).symm ⟨r, Finset.mem_compl.mpr hr⟩)).succ
    have hcard_mul : (Finset.powersetCard (c 0) (Finset.univ : Finset (Fin N))).card * W'.card ≤
        W.card := by
      rw [← Finset.card_product]
      refine Finset.card_le_card_of_injOn
        (fun p ↦ if hp : p.1 ∈ Finset.powersetCard (c 0) Finset.univ then buildWord p.1 hp p.2
          else fun _ ↦ 0)
        (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
      · obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
        dsimp only
        rw [difPos hp1]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · have hfilt0 : (Finset.univ.filter fun r ↦ buildWord p.1 hp1 p.2 r = 0) = p.1 := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, buildWord]
            by_cases hr : r ∈ p.1
            · simp [hr]
            · simp [hr, Fin.succ_ne_zero]
          rw [hfilt0]
          exact (Finset.mem_powersetCard.mp hp1).2
        · set e := p.1ᶜ.orderIsoOfFin (hcompl_card p.1 hp1)
          have hfiltj : (Finset.univ.filter fun r ↦ buildWord p.1 hp1 p.2 r = j.succ) =
              (Finset.univ.filter fun u : Fin N' ↦ p.2 u = j).map
                ⟨fun u ↦ (e u).1, fun u₁ u₂ h' ↦ e.injective (Subtype.ext h')⟩ := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, buildWord]
            by_cases hr : r ∈ p.1
            · simp only [difPos hr, (Fin.succ_ne_zero j).symm, false_iff]
              rintro ⟨u, _, rfl⟩
              exact Finset.mem_compl.mp (e u).2 hr
            · simp only [difNeg hr, Fin.succ_inj]
              constructor
              · intro hw
                exact ⟨e.symm ⟨r, Finset.mem_compl.mpr hr⟩, hw,
                  congrArg Subtype.val (e.apply_symm_apply ⟨r, Finset.mem_compl.mpr hr⟩)⟩
              · rintro ⟨u, hu, hr_eq⟩
                have heq_sub : (⟨r, Finset.mem_compl.mpr hr⟩ : {x // x ∈ p.1ᶜ}) = e u :=
                  Subtype.ext hr_eq.symm
                have hsymm : (p.1ᶜ.orderIsoOfFin (hcompl_card p.1 hp1)).symm (e u) = u :=
                  e.symm_apply_apply u
                rw [heq_sub, hsymm, hu]
          rw [hfiltj, Finset.card_map]
          exact (Finset.mem_filter.mp hp2).2 j
      · obtain ⟨hp1₁, _⟩ := Finset.mem_product.mp hp₁
        obtain ⟨hp1₂, _⟩ := Finset.mem_product.mp hp₂
        dsimp only at heq
        rw [difPos hp1₁, difPos hp1₂] at heq
        have hS_eq : p₁.1 = p₂.1 := by
          ext r
          have hr := congrFun heq r
          dsimp [buildWord] at hr
          by_cases h1 : r ∈ p₁.1 <;> by_cases h2 : r ∈ p₂.1
          · simp [h1, h2]
          · simp [h1, h2, (Fin.succ_ne_zero _).symm] at hr
          · simp [h1, h2, Fin.succ_ne_zero] at hr
          · simp [h1, h2]
        cases p₁ with | mk S₁ w₁ =>
        cases p₂ with | mk S₂ w₂ =>
        dsimp at hS_eq hp1₁ hp1₂ heq
        subst hS_eq
        refine Prod.ext rfl (funext fun u ↦ ?_)
        set e := S₁ᶜ.orderIsoOfFin (hcompl_card S₁ hp1₁)
        have hr := congrFun heq (e u).1
        have hnot : (e u).1 ∉ S₁ := Finset.mem_compl.mp (e u).2
        dsimp [buildWord] at hr
        rw [ifNeg hnot, ifNeg hnot] at hr
        have h1 := Fin.succ_injective _ hr
        have hsymm : (S₁ᶜ.orderIsoOfFin (hcompl_card S₁ hp1₁)).symm (e u) = u :=
          e.symm_apply_apply u
        simpa [hsymm] using h1
    have hpow_card : (Finset.powersetCard (c 0) (Finset.univ : Finset (Fin N))).card =
        N.choose (c 0) := by simp
    rw [hpow_card] at hcard_mul
    have h1_le : 1 ≤ W.card :=
      (Nat.mul_pos (Nat.choose_pos hc0_le) hcard_pos').trans_le hcard_mul
    refine ⟨h1_le, ?_⟩
    -- Combine inv_add_one_le_choose_mul_pow hc0_le with hbound'!
    have hbin := inv_add_one_le_choose_mul_pow hc0_le
    have hN'_le_N : (((N + 1 : ℕ) : ℝ) ^ (s + 1))⁻¹ ≤ (((N' + 1 : ℕ) : ℝ) ^ (s + 1))⁻¹ :=
      inv_anti₀ (by positivity)
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : N' + 1 ≤ N + 1)) _)
    rw [pow_succ', mul_inv, Fin.prod_univ_succ]
    refine le_trans ?_ (by exact_mod_cast hcard_mul : (N.choose (c 0) : ℝ) * (W'.card : ℝ) ≤
      (W.card : ℝ))
    rcases Nat.eq_zero_or_pos N with rfl | hN_pos
    · have hc0_0 : c 0 = 0 := by omega
      have hN'0 : N' = 0 := by dsimp [N']; omega
      have hc'0 : ∀ j, c' j = 0 := fun j ↦ by
        have := Finset.sum_eq_zero_iff.mp (hsum'.trans hN'0) j (Finset.mem_univ j)
        exact this
      have hcs0 : ∀ j : Fin (s + 1), c j.succ = 0 := hc'0
      simp only [hc0_0, hcs0, ↓reduceIte, Finset.prod_const_one, zero_add, Nat.cast_one,
        one_pow, inv_one, mul_one, Nat.choose_self, one_mul]
      exact_mod_cast hcard_pos'
    · rw [ifNeg hN_pos.ne'] at hbin
      have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
      rcases Nat.eq_zero_or_pos N' with hN'0 | hN'_pos
      · -- c 0 = N and all c' j = 0!
        have hc0_N : c 0 = N := by dsimp [N'] at hN'0; omega
        have hc'0 : ∀ j : Fin (s + 1), c j.succ = 0 := fun j ↦
          Finset.sum_eq_zero_iff.mp (hsum'.trans hN'0) j (Finset.mem_univ j)
        simp only [hc0_N, ifNeg hN_pos.ne', div_self hNR_pos.ne', one_pow, hc'0, ↓reduceIte,
          Finset.prod_const_one, mul_one, Nat.choose_self, Nat.cast_one, one_mul]
        calc (((N + 1 : ℕ) : ℝ))⁻¹ * (((N + 1 : ℕ) : ℝ) ^ (s + 1))⁻¹
            ≤ 1 * 1 := mul_le_mul
              ((inv_le_one₀ (by positivity)).mpr (by exact_mod_cast Nat.le_add_left 1 N))
              ((inv_le_one₀ (by positivity)).mpr
                (one_le_pow₀ (by exact_mod_cast Nat.le_add_left 1 N)))
              (by positivity) zero_le_one
          _ ≤ (W'.card : ℝ) := by simpa using (by exact_mod_cast hcard_pos' : (1 : ℝ) ≤ W'.card)
      · -- Both N > 0 and N' > 0!
        have hN'R_pos : (0 : ℝ) < (N' : ℝ) := by exact_mod_cast hN'_pos
        -- Notice ∏ j, (if c' j = 0 then 1 else (N / c' j) ^ c' j)
        -- = (N / N') ^ N' * ∏ j, (if c' j = 0 then 1 else (N' / c' j) ^ c' j)!
        have hprod_scale :
            (∏ j : Fin (s + 1),
              if c j.succ = 0 then (1 : ℝ) else ((N : ℝ) / (c j.succ : ℝ)) ^ (c j.succ)) =
            ((N : ℝ) / (N' : ℝ)) ^ N' *
              ∏ j : Fin (s + 1),
                if c' j = 0 then (1 : ℝ) else ((N' : ℝ) / (c' j : ℝ)) ^ (c' j) := by
          have h1 : ((N : ℝ) / (N' : ℝ)) ^ N' =
              ∏ j : Fin (s + 1), ((N : ℝ) / (N' : ℝ)) ^ (c' j) := by
            rw [← hsum', ← Finset.prod_pow_eq_pow_sum]
          rw [h1, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          dsimp [c']
          by_cases hcj : c j.succ = 0
          · simp [hcj]
          · rw [ifNeg hcj, ifNeg hcj, ← mul_pow, div_mul_div_cancel₀ hN'R_pos.ne']
        rw [hprod_scale]
        rcases Nat.eq_zero_or_pos (c 0) with hc0_0 | hc0_pos
        · have hN'_eq : N' = N := by dsimp [N']; omega
          simp only [hc0_0, ↓reduceIte, hN'_eq, div_self hNR_pos.ne', one_pow, one_mul,
            Nat.choose_zero_right, Nat.cast_one]
          have h1 : (((N + 1 : ℕ) : ℝ))⁻¹ ≤ 1 :=
            (inv_le_one₀ (by positivity)).mpr (by exact_mod_cast Nat.le_add_left 1 N)
          calc (((N + 1 : ℕ) : ℝ))⁻¹ * (((N + 1 : ℕ) : ℝ) ^ (s + 1))⁻¹ *
                (∏ j : Fin (s + 1),
                  if c' j = 0 then (1 : ℝ) else ((N : ℝ) / (c' j : ℝ)) ^ c' j)
              ≤ 1 * (((N + 1 : ℕ) : ℝ) ^ (s + 1))⁻¹ *
                  (∏ j : Fin (s + 1),
                    if c' j = 0 then (1 : ℝ) else ((N : ℝ) / (c' j : ℝ)) ^ c' j) := by gcongr
            _ = (((N' + 1 : ℕ) : ℝ) ^ (s + 1))⁻¹ *
                  (∏ j : Fin (s + 1),
                    if c' j = 0 then (1 : ℝ) else ((N' : ℝ) / (c' j : ℝ)) ^ c' j) := by
                rw [one_mul, hN'_eq]
            _ ≤ (W'.card : ℝ) := hbound'
        · rw [ifNeg hc0_pos.ne']
          -- Multiply hbin by ((N / c 0) ^ (c 0) * (N / N') ^ N') > 0: the powers cancel to 1!
          have hbin_mul : (((N + 1 : ℕ) : ℝ))⁻¹ *
              (((N : ℝ) / (c 0 : ℝ)) ^ (c 0) * ((N : ℝ) / (N' : ℝ)) ^ N') ≤
              (N.choose (c 0) : ℝ) := by
            have hc0R_ne : (c 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc0_pos.ne'
            have hcancel : (((c 0 : ℝ) / (N : ℝ)) ^ (c 0) * ((N' : ℝ) / (N : ℝ)) ^ N') *
                (((N : ℝ) / (c 0 : ℝ)) ^ (c 0) * ((N : ℝ) / (N' : ℝ)) ^ N') = 1 := by
              calc (((c 0 : ℝ) / (N : ℝ)) ^ (c 0) * ((N' : ℝ) / (N : ℝ)) ^ N') *
                    (((N : ℝ) / (c 0 : ℝ)) ^ (c 0) * ((N : ℝ) / (N' : ℝ)) ^ N')
                  = (((c 0 : ℝ) / (N : ℝ)) * ((N : ℝ) / (c 0 : ℝ))) ^ (c 0) *
                      (((N' : ℝ) / (N : ℝ)) * ((N : ℝ) / (N' : ℝ))) ^ N' := by
                      rw [mul_pow, mul_pow]; ring
                _ = 1 := by
                    rw [div_mul_div_cancel₀ hNR_pos.ne', div_self hc0R_ne, one_pow,
                      div_mul_div_cancel₀ hNR_pos.ne', div_self hN'R_pos.ne', one_pow, mul_one]
            have hm := mul_le_mul_of_nonneg_right hbin
              (by positivity : 0 ≤ ((N : ℝ) / (c 0 : ℝ)) ^ (c 0) * ((N : ℝ) / (N' : ℝ)) ^ N')
            rwa [mul_assoc (N.choose (c 0) : ℝ), hcancel, mul_one] at hm
          set P' : ℝ := ∏ j : Fin (s + 1),
            if c' j = 0 then (1 : ℝ) else ((N' : ℝ) / (c' j : ℝ)) ^ c' j
          have hP'_nn : 0 ≤ P' :=
            Finset.prod_nonneg fun j _ ↦ by dsimp [c']; split_ifs <;> positivity
          have h2 : (((N + 1 : ℕ) : ℝ) ^ (s + 1))⁻¹ * P' ≤ (W'.card : ℝ) :=
            (mul_le_mul_of_nonneg_right hN'_le_N hP'_nn).trans hbound'
          calc (((N + 1 : ℕ) : ℝ))⁻¹ * (((N + 1 : ℕ) : ℝ) ^ (s + 1))⁻¹ *
                (((N : ℝ) / (c 0 : ℝ)) ^ (c 0) * (((N : ℝ) / (N' : ℝ)) ^ N' * P'))
              = ((((N + 1 : ℕ) : ℝ))⁻¹ *
                  (((N : ℝ) / (c 0 : ℝ)) ^ (c 0) * ((N : ℝ) / (N' : ℝ)) ^ N')) *
                ((((N + 1 : ℕ) : ℝ) ^ (s + 1))⁻¹ * P') := by ring
            _ ≤ (N.choose (c 0) : ℝ) * (W'.card : ℝ) :=
                mul_le_mul hbin_mul h2 (by positivity) (Nat.cast_nonneg _)

/-- Ordered `N`-fold Kronecker product array `T_0 ⊗_K ⋯ ⊗_K T_{N-1}` for `N ≥ 1`. -/
private def wordKroneckerArray {F : Type*} [CommSemiring F] {k : ℕ} :
    ∀ {N : ℕ} (_hN : 0 < N) (_T : Fin N → TensorArray k F), TensorArray k F
  | 0, hN, _ => absurd hN (lt_irrefl 0)
  | 1, _, T => T 0
  | N + 2, _, T =>
    (T 0).kroneckerMul (wordKroneckerArray (Nat.succ_pos N) (fun r ↦ T r.succ))

private theorem ofArray_wordKroneckerArray {F : Type*} [Field F] {k : ℕ} [NeZero k] :
    ∀ {N : ℕ} (hN : 0 < N) (T : Fin N → TensorArray k F),
      ofArray (wordKroneckerArray hN T) = ∏ r : Fin N, ofArray (T r)
  | 0, hN, _ => absurd hN (lt_irrefl 0)
  | 1, _, T => by simp [wordKroneckerArray]
  | N + 2, _, T => by
    dsimp only [wordKroneckerArray, ofArray]
    rw [PaperLib.TensorSemiring.ofArray_kroneckerMul,
      show PaperLib.TensorSemiring.ofArray (wordKroneckerArray (Nat.succ_pos N) fun r ↦ T r.succ) =
        ∏ r : Fin (N + 1), PaperLib.TensorSemiring.ofArray (T r.succ) from
        ofArray_wordKroneckerArray (Nat.succ_pos N) (fun r ↦ T r.succ)]
    conv_rhs => rw [Fin.prod_univ_succ]

private theorem wordKroneckerArray_dims_eq_of_const {F : Type*} [CommSemiring F] {k : ℕ} :
    ∀ {N : ℕ} (hN : 0 < N) (T₁ T₂ : Fin N → TensorArray k F) (d : Fin k),
      (∀ r : Fin N, (T₁ r).dims d = (T₂ r).dims d) →
      (wordKroneckerArray hN T₁).dims d = (wordKroneckerArray hN T₂).dims d
  | 0, hN, _, _, _, _ => absurd hN (lt_irrefl 0)
  | 1, _, _, _, _, h => h 0
  | N + 2, _, T₁, T₂, d, h => by
    dsimp [wordKroneckerArray]
    rw [h 0, wordKroneckerArray_dims_eq_of_const (Nat.succ_pos N) _ _ d (fun r ↦ h r.succ)]

/-- Equivalence between `Fin ((wordKroneckerArray hN T).dims d)` and
`∀ r : Fin N, Fin ((T r).dims d)`. -/
private def wordCoordEquiv {F : Type*} [CommSemiring F] {k : ℕ} :
    ∀ {N : ℕ} (hN : 0 < N) (T : Fin N → TensorArray k F) (d : Fin k),
      Fin ((wordKroneckerArray hN T).dims d) ≃ ∀ r : Fin N, Fin ((T r).dims d)
  | 0, hN, _, _ => absurd hN (lt_irrefl 0)
  | 1, _, T, d =>
    { toFun := fun i r ↦ Fin.cast (congrArg (fun x ↦ (T x).dims d) (Subsingleton.elim 0 r)) i
      invFun := fun f ↦ f 0
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ funext fun r ↦ by
        have hr : r = 0 := Subsingleton.elim r 0
        subst hr; rfl }
  | N + 2, _, T, d =>
    finProdFinEquiv.symm.trans <|
      (Equiv.prodCongrRight fun _ ↦ wordCoordEquiv (Nat.succ_pos N) (fun r ↦ T r.succ) d).trans
        (Fin.consEquiv fun r ↦ Fin ((T r).dims d))

private theorem wordCoordEquiv_one_val {F : Type*} [CommSemiring F] {k : ℕ}
    (hN : 0 < 1) (T : Fin 1 → TensorArray k F) (d : Fin k)
    (i : Fin ((wordKroneckerArray hN T).dims d)) (r : Fin 1) :
    (wordCoordEquiv hN T d i r).1 = i.1 := by
  have hr : r = 0 := Fin.ext (by omega)
  subst hr; rfl

private theorem wordCoordEquiv_succ_zero_val {F : Type*} [CommSemiring F] {k : ℕ} {N : ℕ}
    (hN : 0 < N + 2) (T : Fin (N + 2) → TensorArray k F) (d : Fin k)
    (i : Fin ((wordKroneckerArray hN T).dims d)) :
    (wordCoordEquiv hN T d i 0).1 =
      i.1 / (wordKroneckerArray (Nat.succ_pos N) (fun r ↦ T r.succ)).dims d := rfl

private theorem wordCoordEquiv_succ_succ {F : Type*} [CommSemiring F] {k : ℕ} {N : ℕ}
    (hN : 0 < N + 2) (T : Fin (N + 2) → TensorArray k F) (d : Fin k)
    (i : Fin ((wordKroneckerArray hN T).dims d)) (r : Fin (N + 1)) :
    wordCoordEquiv hN T d i r.succ =
      wordCoordEquiv (Nat.succ_pos N) (fun s ↦ T s.succ) d
        ⟨i.1 % (wordKroneckerArray (Nat.succ_pos N) (fun s ↦ T s.succ)).dims d,
          Nat.mod_lt _
            ((wordKroneckerArray (Nat.succ_pos N) (fun s ↦ T s.succ)).dims_pos d)⟩ r := rfl

private theorem wordKroneckerArray_entry_eq_prod {F : Type*} [CommSemiring F] {k : ℕ} :
    ∀ {N : ℕ} (hN : 0 < N) (T : Fin N → TensorArray k F)
      (idx : ∀ d : Fin k, Fin ((wordKroneckerArray hN T).dims d)),
      (wordKroneckerArray hN T).entry idx =
        ∏ r : Fin N, (T r).entry (fun d ↦ wordCoordEquiv hN T d (idx d) r)
  | 0, hN, _, _ => absurd hN (lt_irrefl 0)
  | 1, _, _, _ => by rw [Fin.prod_univ_one]; rfl
  | N + 2, _, T, idx => by
    dsimp [wordKroneckerArray, PaperLib.TensorArray.kroneckerMul]
    rw [wordKroneckerArray_entry_eq_prod (Nat.succ_pos N)]
    conv_rhs => rw [Fin.prod_univ_succ]
    rfl

/-- **Corollary 3.5 (`cor:entropy`)**: the spectral entropy inequality for an aligned partial direct
sum `A = A_0 ⊞_{(k-2, k-1)} ⋯ ⊞_{(k-2, k-1)} A_{s-1}` of nonzero `k`-th order tensors. -/
theorem cor_entropy (F : Type*) [Field F] {k : ℕ} [Fact (2 ≤ k)]
    {s : ℕ} (hs : 0 < s) (shared : Fin k → ℕ) (hshared : ∀ d, 0 < shared d)
    (A : Fin s → TensorArray k F) (hA_nz : ∀ i : Fin s, (A i).IsNonzero)
    (halign : ∀ (i : Fin s) (d : Fin k), d.1 < k - 2 → (A i).dims d = shared d)
    (φ : TensorSpectrum k F) (θ : Fin s → ℝ)
    (hθ_nn : ∀ i : Fin s, 0 ≤ θ i) (hθ_sum : ∑ i : Fin s, θ i = 1) :
    let u : Fin k := ⟨k - 2, by have : 2 ≤ k := Fact.out; omega⟩
    let v : Fin k := ⟨k - 1, by have : 2 ≤ k := Fact.out; omega⟩
    Real.exp (spectralEdgeWeight φ u v * shannonEntropy θ) *
        (∏ i : Fin s, (φ (ofArray (A i))) ^ (θ i)) ≤
      φ (ofArray (alignedPartialSum hs shared hshared A halign)) := by
  have hk2 : 2 ≤ k := Fact.out
  have : NeZero k := ⟨by omega⟩
  dsimp only
  set u : Fin k := ⟨k - 2, by omega⟩
  set v : Fin k := ⟨k - 1, by omega⟩
  have huv : u ≠ v := by intro heq; have := congrArg Fin.val heq; dsimp [u, v] at this; omega
  set p_wt := spectralEdgeWeight φ u v
  obtain ⟨hp_nn, _, hp_pow⟩ := (lem_edge_weights φ).1 huv
  set A_arr := alignedPartialSum hs shared hshared A halign
  have hφA_ge1 : ∀ i : Fin s, 1 ≤ φ (ofArray (A i)) := fun i ↦ by
    simpa using φ.apply_mono (PaperLib.TensorSemiring.one_le_of_ne_zero
      (PaperLib.TensorSemiring.ofArray_ne_zero_iff.mpr (hA_nz i)))
  have hφA_pos : ∀ i : Fin s, 0 < φ (ofArray (A i)) := fun i ↦ by linarith [hφA_ge1 i]
  -- Step 1: Finite-N inequality for any integer counts c : Fin s → ℕ with ∑ i, c i = N (N ≥ 1).
  have hfinite_counts : ∀ {N : ℕ} (hN : 1 ≤ N) (c : Fin s → ℕ) (_hc_sum : ∑ i : Fin s, c i = N),
      let θ_c : Fin s → ℝ := fun i ↦ (c i : ℝ) / (N : ℝ)
      (((k - 1 : ℕ) : ℝ)) ^ (-(1 / (N : ℝ))) *
          ((((N + 1 : ℕ) : ℝ) ^ s) ^ (-(p_wt / (N : ℝ)))) *
          Real.exp (p_wt * shannonEntropy θ_c) *
          (∏ i : Fin s, (φ (ofArray (A i))) ^ (θ_c i)) ≤
        φ (ofArray A_arr) := by
    intro N hN c hc_sum θ_c
    have hN_pos : 0 < N := hN
    set W_N : Finset (Fin N → Fin s) :=
      Finset.univ.filter fun w ↦ ∀ i : Fin s, (Finset.univ.filter fun r ↦ w r = i).card = c i
    obtain ⟨hM_pos_le, hM_bound⟩ := sectorWords_card_ge hs N c hc_sum
    change 1 ≤ W_N.card at hM_pos_le
    set M_N := W_N.card
    have hM_pos : 0 < M_N := hM_pos_le
    classical
    let wOf : Fin M_N ≃ {w : Fin N → Fin s // w ∈ W_N} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe W_N)).symm
    let T_block : Fin M_N → TensorArray k F :=
      fun h ↦ wordKroneckerArray hN_pos (fun r ↦ A ((wOf h).1 r))
    let P_N : TensorArray k F := wordKroneckerArray hN_pos (fun _ ↦ A_arr)
    have hT_align : ∀ (h : Fin M_N) (d : Fin k), d.1 < k - 2 →
        (T_block h).dims d = P_N.dims d := by
      intro h d hd
      refine wordKroneckerArray_dims_eq_of_const hN_pos _ _ d fun r ↦ ?_
      exact (halign ((wOf h).1 r) d hd).trans
        (alignedPartialSum_dims_shared hs shared hshared A halign hd).symm
    set B_N := alignedPartialSum hM_pos P_N.dims P_N.dims_pos T_block hT_align
    -- Show B_N.RestrictsTo P_N by projecting legs u, v onto words in W_N!
    have hBN_le_PN : ofArray B_N ≤ (ofArray A_arr) ^ N := by
      have hPN_eq : ofArray P_N = (ofArray A_arr) ^ N := by
        rw [ofArray_wordKroneckerArray hN_pos, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      rw [← hPN_eq]
      refine PaperLib.TensorSemiring.ofArray_le_ofArray_of_restrictsTo ?_
      set nu_A := fun i : Fin s ↦ (A i).dims u
      set nv_A := fun i : Fin s ↦ (A i).dims v
      set nu_T := fun h : Fin M_N ↦ (T_block h).dims u
      set nv_T := fun h : Fin M_N ↦ (T_block h).dims v
      have hAu_dims : A_arr.dims u = ∑ i : Fin s, nu_A i :=
        alignedPartialSum_dims_u hs shared hshared A halign
      have hAv_dims : A_arr.dims v = ∑ i : Fin s, nv_A i :=
        alignedPartialSum_dims_v hs shared hshared A halign
      -- Embed (h : Fin M_N, local coord of T_block h on leg u/v) into Fin (P_N.dims u/v):
      let liftU : Fin (B_N.dims u) → Fin (P_N.dims u) := fun ju ↦
        have hju_lt : ju.1 < ∑ h : Fin M_N, nu_T h :=
          ju.2.trans_eq (alignedPartialSum_dims_u hM_pos P_N.dims P_N.dims_pos T_block hT_align)
        let h := sectorIndex nu_T hju_lt
        let loc : Fin ((T_block h).dims u) :=
          ⟨ju.1 - PaperLib.TensorArray.sectorOffset nu_T h,
            Nat.sub_lt_left_of_lt_add (sectorIndex_spec nu_T hju_lt).1
              (sectorIndex_spec nu_T hju_lt).2⟩
        let tup := wordCoordEquiv hN_pos (fun r ↦ A ((wOf h).1 r)) u loc
        (wordCoordEquiv hN_pos (fun _ ↦ A_arr) u).symm fun r ↦
          ⟨PaperLib.TensorArray.sectorOffset nu_A ((wOf h).1 r) + (tup r).1, by
            rw [hAu_dims]
            exact PaperLib.TensorArray.sectorOffset_add_lt_sum ((wOf h).1 r) (tup r).2⟩
      let liftV : Fin (B_N.dims v) → Fin (P_N.dims v) := fun jv ↦
        have hjv_lt : jv.1 < ∑ h : Fin M_N, nv_T h :=
          jv.2.trans_eq (alignedPartialSum_dims_v hM_pos P_N.dims P_N.dims_pos T_block hT_align)
        let h := sectorIndex nv_T hjv_lt
        let loc : Fin ((T_block h).dims v) :=
          ⟨jv.1 - PaperLib.TensorArray.sectorOffset nv_T h,
            Nat.sub_lt_left_of_lt_add (sectorIndex_spec nv_T hjv_lt).1
              (sectorIndex_spec nv_T hjv_lt).2⟩
        let tup := wordCoordEquiv hN_pos (fun r ↦ A ((wOf h).1 r)) v loc
        (wordCoordEquiv hN_pos (fun _ ↦ A_arr) v).symm fun r ↦
          ⟨PaperLib.TensorArray.sectorOffset nv_A ((wOf h).1 r) + (tup r).1, by
            rw [hAv_dims]
            exact PaperLib.TensorArray.sectorOffset_add_lt_sum ((wOf h).1 r) (tup r).2⟩
      let i_star_at : ∀ d : Fin k, Fin (B_N.dims d) → Fin (P_N.dims d) := fun d jd ↦
        if hdu : d = u then
          Fin.cast (congrArg P_N.dims hdu.symm) (liftU (Fin.cast (congrArg B_N.dims hdu) jd))
        else if hdv : d = v then
          Fin.cast (congrArg P_N.dims hdv.symm) (liftV (Fin.cast (congrArg B_N.dims hdv) jd))
        else
          have hlt : d.1 < k - 2 := by
            have := d.2
            have h1 : d.1 ≠ k - 2 := fun h' ↦ hdu (Fin.ext h')
            have h2 : d.1 ≠ k - 1 := fun h' ↦ hdv (Fin.ext h')
            omega
          Fin.cast
            (alignedPartialSum_dims_shared hM_pos P_N.dims P_N.dims_pos T_block hT_align hlt) jd
      let L : ∀ d : Fin k, Matrix (Fin (B_N.dims d)) (Fin (P_N.dims d)) F := fun d ↦
        Matrix.of fun jd i ↦ if i = i_star_at d jd then 1 else 0
      refine ⟨L, applyLocal_eq_of_entry L fun j ↦ ?_⟩
      let i_star : ∀ d : Fin k, Fin (P_N.dims d) := fun d ↦ i_star_at d (j d)
      rw [Finset.sum_eq_single i_star]
      · have hprod1 : ∏ d : Fin k, L d (j d) (i_star d) = 1 :=
          Finset.prod_eq_one fun d _ ↦ by simp [L, i_star]
        rw [hprod1, mul_one]
        -- Compare P_N.entry i_star with B_N.entry j!
        rw [wordKroneckerArray_entry_eq_prod hN_pos]
        have hBN := alignedPartialSum_entry_of_sector hM_pos P_N.dims P_N.dims_pos T_block
          hT_align j
        dsimp only at hBN
        rw [hBN]
        have hju_lt : (j u).1 < ∑ h : Fin M_N, nu_T h :=
          (j u).2.trans_eq (alignedPartialSum_dims_u hM_pos P_N.dims P_N.dims_pos T_block hT_align)
        have hjv_lt : (j v).1 < ∑ h : Fin M_N, nv_T h :=
          (j v).2.trans_eq (alignedPartialSum_dims_v hM_pos P_N.dims P_N.dims_pos T_block hT_align)
        set h_u := sectorIndex nu_T hju_lt
        set h_v := sectorIndex nv_T hjv_lt
        -- For each r : Fin N, in factor r of P_N, the sector on leg u is (wOf h_u).1 r and on leg v
        -- is (wOf h_v).1 r!
        have hfac_sec : ∀ r : Fin N,
            let idx_r : ∀ d, Fin (A_arr.dims d) := fun d ↦
              wordCoordEquiv hN_pos (fun _ ↦ A_arr) d (i_star d) r
            let hu_r : (idx_r u).1 < ∑ i : Fin s, nu_A i := by rw [← hAu_dims]; exact (idx_r u).2
            let hv_r : (idx_r v).1 < ∑ i : Fin s, nv_A i := by rw [← hAv_dims]; exact (idx_r v).2
            sectorIndex nu_A hu_r = (wOf h_u).1 r ∧
            sectorIndex nv_A hv_r = (wOf h_v).1 r := by
          intro r idx_r hu_r hv_r
          have hi_u : i_star u = liftU (j u) := by dsimp [i_star, i_star_at]; rw [difPos rfl]
          have hi_v : i_star v = liftV (j v) := by
            dsimp [i_star, i_star_at]; rw [difNeg huv.symm, difPos rfl]
          have hloc_u_lt : (j u).1 - PaperLib.TensorArray.sectorOffset nu_T h_u <
              (T_block h_u).dims u :=
            Nat.sub_lt_left_of_lt_add (sectorIndex_spec nu_T hju_lt).1
              (sectorIndex_spec nu_T hju_lt).2
          have hloc_v_lt : (j v).1 - PaperLib.TensorArray.sectorOffset nv_T h_v <
              (T_block h_v).dims v :=
            Nat.sub_lt_left_of_lt_add (sectorIndex_spec nv_T hjv_lt).1
              (sectorIndex_spec nv_T hjv_lt).2
          let tup_u := wordCoordEquiv hN_pos (fun r' ↦ A ((wOf h_u).1 r')) u
            ⟨(j u).1 - PaperLib.TensorArray.sectorOffset nu_T h_u, hloc_u_lt⟩
          let tup_v := wordCoordEquiv hN_pos (fun r' ↦ A ((wOf h_v).1 r')) v
            ⟨(j v).1 - PaperLib.TensorArray.sectorOffset nv_T h_v, hloc_v_lt⟩
          have hval_u : (idx_r u).1 =
              PaperLib.TensorArray.sectorOffset nu_A ((wOf h_u).1 r) + (tup_u r).1 := by
            simp [idx_r, hi_u, liftU, h_u, tup_u]
          have hval_v : (idx_r v).1 =
              PaperLib.TensorArray.sectorOffset nv_A ((wOf h_v).1 r) + (tup_v r).1 := by
            simp [idx_r, hi_v, liftV, h_v, tup_v]
          exact ⟨sectorIndex_eq_of_mem hu_r (by omega)
              (by have ht_u : (tup_u r).1 < nu_A ((wOf h_u).1 r) := (tup_u r).2; omega),
            sectorIndex_eq_of_mem hv_r (by omega)
              (by have ht_v : (tup_v r).1 < nv_A ((wOf h_v).1 r) := (tup_v r).2; omega)⟩
        by_cases h_eq : h_u = h_v
        · rw [difPos h_eq]
          have hT_entry : ∀ idx, (T_block h_u).entry idx =
              (wordKroneckerArray hN_pos (fun r ↦ A ((wOf h_u).1 r))).entry idx :=
            fun _ ↦ rfl
          rw [hT_entry, wordKroneckerArray_entry_eq_prod hN_pos]
          refine Finset.prod_congr rfl fun r _ ↦ ?_
          have hAs := alignedPartialSum_entry_of_sector hs shared hshared A halign
            (fun d ↦ wordCoordEquiv hN_pos (fun _ ↦ A_arr) d (i_star d) r)
          dsimp only at hAs
          obtain ⟨hsu_r, hsv_r⟩ := hfac_sec r
          have hsec_r_eq :
              sectorIndex (fun h ↦ (A h).dims ⟨k - 2, by omega⟩)
                (by
                  rw [← hAu_dims]
                  exact (wordCoordEquiv hN_pos (fun _ ↦ A_arr) u (i_star u) r).2) =
              sectorIndex (fun h ↦ (A h).dims ⟨k - 1, by omega⟩)
                (by
                  rw [← hAv_dims]
                  exact (wordCoordEquiv hN_pos (fun _ ↦ A_arr) v (i_star v) r).2) :=
            (hsu_r.trans (congrArg (fun x ↦ (wOf x).1 r) h_eq)).trans hsv_r.symm
          rw [hAs, difPos hsec_r_eq]
          have hA_congr : ∀ {i₁ i₂ : Fin s} (hi : i₁ = i₂)
              (x₁ : ∀ d, Fin ((A i₁).dims d)) (x₂ : ∀ d, Fin ((A i₂).dims d)),
              (∀ d, (x₁ d).1 = (x₂ d).1) → (A i₁).entry x₁ = (A i₂).entry x₂ := by
            rintro i₁ _ rfl x₁ x₂ hx
            exact congrArg (A i₁).entry (funext fun d ↦ Fin.ext (hx d))
          refine hA_congr hsu_r _ _ fun d ↦ ?_
          by_cases hdu : d = u
          · subst hdu
            have hi_u : i_star u = liftU (j u) := by dsimp [i_star, i_star_at]; rw [difPos rfl]
            rw [difPos rfl, Fin.val_cast]
            dsimp only
            rw [hsu_r, difPos rfl]
            change ((wordCoordEquiv hN_pos (fun _ ↦ A_arr) u) (i_star u) r).1 -
                PaperLib.TensorArray.sectorOffset nu_A ((wOf h_u).1 r) =
              ((wordCoordEquiv hN_pos (fun r' ↦ A ((wOf h_u).1 r')) u)
                (Fin.cast _ ⟨(j u).1 - PaperLib.TensorArray.sectorOffset nu_T h_u, _⟩) r).1
            simp [hi_u, liftU, h_u, nu_A]
          · by_cases hdv : d = v
            · subst hdv
              have hi_v : i_star v = liftV (j v) := by
                dsimp [i_star, i_star_at]; rw [difNeg hdu, difPos rfl]
              have hsec_eq : sectorIndex (fun h ↦ (A h).dims ⟨k - 2, by omega⟩)
                  (by
                    rw [← hAu_dims]
                    exact (wordCoordEquiv hN_pos (fun _ ↦ A_arr) u (i_star u) r).2) =
                  (wOf h_v).1 r := hsu_r.trans (congrArg (fun x ↦ (wOf x).1 r) h_eq)
              have hword_v_congr : ∀ {h₁ h₂ : Fin M_N} (_hh : h₁ = h₂)
                  (x₁ : Fin ((T_block h₁).dims v)) (x₂ : Fin ((T_block h₂).dims v)),
                  x₁.1 = x₂.1 →
                  (wordCoordEquiv hN_pos (fun r' ↦ A ((wOf h₁).1 r')) v x₁ r).1 =
                    (wordCoordEquiv hN_pos (fun r' ↦ A ((wOf h₂).1 r')) v x₂ r).1 := by
                rintro h₁ _ rfl x₁ x₂ hx
                rw [Fin.ext hx]
              rw [difNeg hdu, difPos rfl, Fin.val_cast]
              dsimp only
              rw [hsec_eq, difNeg hdu, difPos rfl]
              have hlhs_v :
                  ((wordCoordEquiv hN_pos (fun _ ↦ A_arr) v) (i_star v) r).1 -
                    PaperLib.TensorArray.sectorOffset nv_A ((wOf h_v).1 r) =
                  ((wordCoordEquiv hN_pos (fun r' ↦ A ((wOf h_v).1 r')) v)
                    ⟨(j v).1 - PaperLib.TensorArray.sectorOffset nv_T h_v,
                      Nat.sub_lt_left_of_lt_add (sectorIndex_spec nv_T hjv_lt).1
                        (sectorIndex_spec nv_T hjv_lt).2⟩ r).1 := by
                simp [hi_v, liftV, h_v]
              refine Eq.trans hlhs_v (hword_v_congr h_eq.symm _ _ ?_)
              simp only [Fin.val_cast]
              change (j v).1 - PaperLib.TensorArray.sectorOffset nv_T h_v =
                (j v).1 - PaperLib.TensorArray.sectorOffset nv_T h_u
              rw [h_eq]
            · -- Shared leg d: wordCoordEquiv is natural under Fin.cast!
              have hcast_shared : ∀ {N' : ℕ} (hN' : 0 < N')
                  (X Y : Fin N' → TensorArray k F)
                  (hd_eq : ∀ r' : Fin N', (X r').dims d = (Y r').dims d)
                  (x : Fin ((wordKroneckerArray hN' X).dims d)) (r' : Fin N'),
                  (wordCoordEquiv hN' Y d
                    (Fin.cast (wordKroneckerArray_dims_eq_of_const hN' X Y d hd_eq) x) r').1 =
                    (wordCoordEquiv hN' X d x r').1 := by
                intro N' hN' X Y hd_eq x r'
                induction N' with
                | zero => omega
                | succ m ih =>
                  rcases m with _ | m
                  · rw [wordCoordEquiv_one_val, wordCoordEquiv_one_val, Fin.val_cast]
                  · refine Fin.cases ?_ (fun r'' ↦ ?_) r'
                    · have h1 : (wordKroneckerArray (Nat.succ_pos m) (fun s ↦ X s.succ)).dims d =
                          (wordKroneckerArray (Nat.succ_pos m) (fun s ↦ Y s.succ)).dims d :=
                        wordKroneckerArray_dims_eq_of_const (Nat.succ_pos m) _ _ d
                          (fun s ↦ hd_eq s.succ)
                      rw [wordCoordEquiv_succ_zero_val, wordCoordEquiv_succ_zero_val,
                        Fin.val_cast, h1]
                    · have h1 : (wordKroneckerArray (Nat.succ_pos m) (fun s ↦ X s.succ)).dims d =
                          (wordKroneckerArray (Nat.succ_pos m) (fun s ↦ Y s.succ)).dims d :=
                        wordKroneckerArray_dims_eq_of_const (Nat.succ_pos m) _ _ d
                          (fun s ↦ hd_eq s.succ)
                      rw [wordCoordEquiv_succ_succ, wordCoordEquiv_succ_succ]
                      let y := Fin.cast (wordKroneckerArray_dims_eq_of_const hN' X Y d hd_eq) x
                      have hmod :
                          (⟨y.1 % (wordKroneckerArray (Nat.succ_pos m) (fun s ↦ Y s.succ)).dims d,
                            Nat.mod_lt _ ((wordKroneckerArray (Nat.succ_pos m)
                              (fun s ↦ Y s.succ)).dims_pos d)⟩ :
                            Fin ((wordKroneckerArray (Nat.succ_pos m)
                              (fun s ↦ Y s.succ)).dims d)) =
                          Fin.cast h1
                            ⟨x.1 % (wordKroneckerArray (Nat.succ_pos m) (fun s ↦ X s.succ)).dims d,
                              Nat.mod_lt _ ((wordKroneckerArray (Nat.succ_pos m)
                                (fun s ↦ X s.succ)).dims_pos d)⟩ := by
                        ext; simp [y, h1]
                      rw [hmod]
                      exact ih (Nat.succ_pos m) _ _ (fun s ↦ hd_eq s.succ) _ r''
              have hlt : d.1 < k - 2 := by
                have := d.2
                have h1 : d.1 ≠ k - 2 := fun h' ↦ hdu (Fin.ext h')
                have h2 : d.1 ≠ k - 1 := fun h' ↦ hdv (Fin.ext h')
                omega
              simp only [difNeg (show d ≠ ⟨k - 2, by omega⟩ from hdu),
                difNeg (show d ≠ ⟨k - 1, by omega⟩ from hdv), Fin.val_cast]
              have hi_d : (i_star d).1 = (j d).1 := by
                dsimp [i_star, i_star_at]; rw [difNeg hdu, difNeg hdv, Fin.val_cast]
              have hd_eq : ∀ r' : Fin N, (A ((wOf h_u).1 r')).dims d = A_arr.dims d :=
                fun r' ↦ (halign _ d hlt).trans
                  (alignedPartialSum_dims_shared hs shared hshared A halign hlt).symm
              have hBN_d : B_N.dims d = P_N.dims d :=
                alignedPartialSum_dims_shared hM_pos P_N.dims P_N.dims_pos T_block hT_align hlt
              have hc := hcast_shared hN_pos (fun r' ↦ A ((wOf h_u).1 r')) (fun _ ↦ A_arr) hd_eq
                (Fin.cast (hT_align h_u d hlt).symm (Fin.cast hBN_d (j d))) r
              have hx_eq : Fin.cast (wordKroneckerArray_dims_eq_of_const hN_pos _ _ d hd_eq)
                  (Fin.cast (hT_align h_u d hlt).symm (Fin.cast hBN_d (j d))) = i_star d := by
                ext; simp [hi_d]
              rw [hx_eq] at hc
              exact hc
        · -- h_u ≠ h_v: then (wOf h_u).1 ≠ (wOf h_v).1, so some r has different sectors on u and v!
          rw [difNeg h_eq]
          have hw_ne : (wOf h_u).1 ≠ (wOf h_v).1 :=
            fun h' ↦ h_eq (wOf.injective (Subtype.ext h'))
          have hex_r : ∃ r : Fin N, (wOf h_u).1 r ≠ (wOf h_v).1 r := by
            by_contra hall; push Not at hall; exact hw_ne (funext hall)
          obtain ⟨r₀, hr₀⟩ := hex_r
          refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
          have hAs := alignedPartialSum_entry_of_sector hs shared hshared A halign
            (fun d ↦ wordCoordEquiv hN_pos (fun _ ↦ A_arr) d (i_star d) r₀)
          dsimp only at hAs
          obtain ⟨hsu_r, hsv_r⟩ := hfac_sec r₀
          have hne_sec : ¬ (sectorIndex (fun h ↦ (A h).dims ⟨k - 2, by omega⟩)
              (by
                rw [← hAu_dims]
                exact (wordCoordEquiv hN_pos (fun _ ↦ A_arr) u (i_star u) r₀).2) =
            sectorIndex (fun h ↦ (A h).dims ⟨k - 1, by omega⟩)
              (by
                rw [← hAv_dims]
                exact (wordCoordEquiv hN_pos (fun _ ↦ A_arr) v (i_star v) r₀).2)) :=
            fun heq_s ↦ hr₀ (hsu_r.symm.trans (heq_s.trans hsv_r))
          rw [hAs, difNeg hne_sec]
      · intro i _ hne
        have hex : ∃ d : Fin k, i d ≠ i_star d := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        obtain ⟨d, hd⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_univ d) (by simp [L, i_star, hd]), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Apply thm_separation to B_N!
    have hsep := thm_separation F hM_pos P_N.dims P_N.dims_pos T_block hT_align
    have hφ_sep := hsep.spectralPoint_le φ
    rw [φ.map_sum, φ.map_mul, φ.map_natCast] at hφ_sep
    -- Evaluate each block φ (ofArray (T_block h) * edgeTensor F k u v M_N)!
    have hblock_val : ∀ h : Fin M_N,
        φ (ofArray (T_block h) * edgeTensor F k u v M_N) =
          (∏ i : Fin s, (φ (ofArray (A i))) ^ (c i)) * (M_N : ℝ) ^ p_wt := by
      intro h
      rw [φ.map_mul, hp_pow hM_pos_le]
      congr 1
      dsimp [T_block]
      rw [ofArray_wordKroneckerArray hN_pos, spectralPoint_map_prod]
      -- Group product over r : Fin N by value w r = i : Fin s!
      rw [← Finset.prod_fiberwise_of_maps_to (g := (wOf h).1)
        (fun r _ ↦ Finset.mem_univ ((wOf h).1 r))]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hcard_i : (Finset.univ.filter fun r ↦ (wOf h).1 r = i).card = c i :=
        (Finset.mem_filter.mp (wOf h).2).2 i
      have hconst : ∏ r ∈ Finset.univ.filter (fun r ↦ (wOf h).1 r = i),
          φ (ofArray (A ((wOf h).1 r))) =
          (φ (ofArray (A i))) ^ (Finset.univ.filter fun r ↦ (wOf h).1 r = i).card := by
        rw [← Finset.prod_const]
        exact Finset.prod_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
      rw [hconst, hcard_i]
    dsimp only [u, v] at hblock_val
    simp_rw [hblock_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      at hφ_sep
    have hD_le : ((1 + (k - 1) * (M_N - 1) : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * (M_N : ℝ) := by
      have : 1 + (k - 1) * (M_N - 1) ≤ (k - 1) * M_N := by
        have hk1 : 1 ≤ k - 1 := by omega
        have hmul : (k - 1) * M_N = (k - 1) * (M_N - 1) + (k - 1) := by
          conv_lhs => rw [show M_N = (M_N - 1) + 1 by omega]
          rw [mul_add, mul_one]
        omega
      exact_mod_cast this
    have hφ_BN_le : φ (ofArray B_N) ≤ (φ (ofArray A_arr)) ^ N := by
      rw [← φ.map_pow]
      exact φ.apply_mono hBN_le_PN
    have hineq_N : (M_N : ℝ) ^ p_wt * ∏ i : Fin s, (φ (ofArray (A i))) ^ (c i) ≤
        ((k - 1 : ℕ) : ℝ) * (φ (ofArray A_arr)) ^ N := by
      have hMR_pos : (0 : ℝ) < (M_N : ℝ) := by exact_mod_cast hM_pos
      have h1 : (M_N : ℝ) * ((∏ i : Fin s, (φ (ofArray (A i))) ^ (c i)) * (M_N : ℝ) ^ p_wt) ≤
          ((k - 1 : ℕ) : ℝ) * (M_N : ℝ) * (φ (ofArray A_arr)) ^ N := by
        calc (M_N : ℝ) * ((∏ i : Fin s, (φ (ofArray (A i))) ^ (c i)) * (M_N : ℝ) ^ p_wt)
            ≤ ((1 + (k - 1) * (M_N - 1) : ℕ) : ℝ) * φ (ofArray B_N) := hφ_sep
          _ ≤ (((k - 1 : ℕ) : ℝ) * (M_N : ℝ)) * (φ (ofArray A_arr)) ^ N :=
              mul_le_mul hD_le hφ_BN_le (φ.apply_nonneg _) (by positivity)
      nlinarith
    -- Substitute hM_bound: (((N + 1) ^ s)⁻¹ * exp (N * H(θ_c))) ≤ M_N!
    have hexp_H : Real.exp ((N : ℝ) * shannonEntropy θ_c) =
        ∏ i : Fin s, if c i = 0 then (1 : ℝ) else ((N : ℝ) / (c i : ℝ)) ^ (c i) := by
      have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
      dsimp [shannonEntropy, θ_c]
      rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hci : c i = 0
      · simp [hci]
      · rw [ifNeg hci]
        have hci_pos : (0 : ℝ) < (c i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hci
        have harg : (N : ℝ) * -((c i : ℝ) / (N : ℝ) * Real.log ((c i : ℝ) / (N : ℝ))) =
            (c i : ℝ) * Real.log ((N : ℝ) / (c i : ℝ)) := by
          rw [← mul_div_right_comm, mul_neg, mul_div_cancel₀ _ hNR_pos.ne',
            Real.log_div hci_pos.ne' hNR_pos.ne', Real.log_div hNR_pos.ne' hci_pos.ne']
          ring
        rw [← mul_neg, harg, mul_comm, ← Real.rpow_def_of_pos (div_pos hNR_pos hci_pos),
          Real.rpow_natCast]
    rw [← hexp_H] at hM_bound
    have hMp_ge : ((((N + 1 : ℕ) : ℝ) ^ s)⁻¹ * Real.exp ((N : ℝ) * shannonEntropy θ_c)) ^ p_wt ≤
        (M_N : ℝ) ^ p_wt :=
      Real.rpow_le_rpow (by positivity) hM_bound hp_nn
    -- Take N-th root of everything!
    have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    have hprod_nn : 0 ≤ ∏ i : Fin s, (φ (ofArray (A i))) ^ (c i) :=
      Finset.prod_nonneg fun i _ ↦ pow_nonneg (hφA_pos i).le _
    have hbase_nn :
        0 ≤ ((((N + 1 : ℕ) : ℝ) ^ s)⁻¹ * Real.exp ((N : ℝ) * shannonEntropy θ_c)) ^ p_wt := by
      positivity
    have hdiv : (((k - 1 : ℕ) : ℝ))⁻¹ *
        (((((N + 1 : ℕ) : ℝ) ^ s)⁻¹ * Real.exp ((N : ℝ) * shannonEntropy θ_c)) ^ p_wt *
          ∏ i : Fin s, (φ (ofArray (A i))) ^ (c i)) ≤ (φ (ofArray A_arr)) ^ N := by
      have h2 := mul_le_mul_of_nonneg_right hMp_ge hprod_nn
      have h3 := h2.trans hineq_N
      rw [inv_mul_le_iff₀ hk1_pos]
      exact h3
    have hrpow := Real.rpow_le_rpow
      (mul_nonneg (by positivity) (mul_nonneg hbase_nn hprod_nn))
      hdiv (inv_nonneg.mpr hNR_pos.le)
    have hRHS : ((φ (ofArray A_arr)) ^ N) ^ (N : ℝ)⁻¹ = φ (ofArray A_arr) :=
      Real.pow_rpow_inv_natCast (φ.apply_nonneg _) hN_pos.ne'
    rw [hRHS] at hrpow
    refine le_trans ?_ hrpow
    rw [Real.mul_rpow (by positivity) (mul_nonneg hbase_nn hprod_nn),
      Real.mul_rpow hbase_nn hprod_nn]
    have ht1 : (((k - 1 : ℕ) : ℝ)) ^ (-(1 / (N : ℝ))) =
        ((((k - 1 : ℕ) : ℝ))⁻¹) ^ (N : ℝ)⁻¹ := by
      rw [Real.inv_rpow hk1_pos.le, ← Real.rpow_neg hk1_pos.le, one_div]
    have ht2 : ((((N + 1 : ℕ) : ℝ) ^ s) ^ (-(p_wt / (N : ℝ)))) *
        Real.exp (p_wt * shannonEntropy θ_c) =
        (((((N + 1 : ℕ) : ℝ) ^ s)⁻¹ * Real.exp ((N : ℝ) * shannonEntropy θ_c)) ^ p_wt) ^
          (N : ℝ)⁻¹ := by
      rw [← Real.rpow_mul (by positivity),
        Real.mul_rpow (by positivity) (Real.exp_pos _).le,
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), ← div_eq_mul_inv,
        ← Real.exp_mul]
      congr 2
      field_simp [hNR_pos.ne']
    have ht3 : (∏ i : Fin s, (φ (ofArray (A i))) ^ (θ_c i)) =
        (∏ i : Fin s, (φ (ofArray (A i))) ^ (c i)) ^ (N : ℝ)⁻¹ := by
      have hprpow : ∀ u : Finset (Fin s),
          (∏ i ∈ u, (φ (ofArray (A i))) ^ (c i)) ^ (N : ℝ)⁻¹ =
            ∏ i ∈ u, ((φ (ofArray (A i))) ^ (c i)) ^ (N : ℝ)⁻¹ := by
        intro u
        classical
        induction u using Finset.induction_on with
        | empty => simp
        | insert a u ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha,
            Real.mul_rpow (pow_nonneg (hφA_pos a).le _)
              (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hφA_pos i).le _), ih]
      rw [hprpow Finset.univ]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hφA_pos i).le, ← div_eq_mul_inv]
    rw [ht1, ← mul_assoc, mul_assoc (((k - 1 : ℕ) : ℝ)⁻¹ ^ (N : ℝ)⁻¹), ht2, ht3]
  -- Step 2: Construct integer counts c(N) with ∑_i c(N) i = N and c(N) i / N → θ i as N → ∞!
  -- Pick i₀ : Fin s with θ i₀ > 0!
  have hex_pos : ∃ i₀ : Fin s, 0 < θ i₀ := by
    by_contra hall
    push Not at hall
    have h0 : ∑ i : Fin s, θ i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ le_antisymm (hall i) (hθ_nn i)
    linarith
  obtain ⟨i₀, hi₀_pos⟩ := hex_pos
  let c_seq : ℕ → Fin s → ℕ := fun N i ↦
    if i = i₀ then N - ∑ j ∈ Finset.univ.erase i₀, Nat.floor ((N : ℝ) * θ j)
    else Nat.floor ((N : ℝ) * θ i)
  have hc_sum_seq : ∀ N : ℕ, ∑ i : Fin s, c_seq N i = N := by
    intro N
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hi₀_eq : c_seq N i₀ = N - ∑ j ∈ Finset.univ.erase i₀, Nat.floor ((N : ℝ) * θ j) := by
      simp [c_seq]
    have hrest : ∑ j ∈ Finset.univ.erase i₀, c_seq N j =
        ∑ j ∈ Finset.univ.erase i₀, Nat.floor ((N : ℝ) * θ j) :=
      Finset.sum_congr rfl fun j hj ↦ by simp [c_seq, Finset.ne_of_mem_erase hj]
    rw [hi₀_eq, hrest]
    have hle_N : ∑ j ∈ Finset.univ.erase i₀, Nat.floor ((N : ℝ) * θ j) ≤ N := by
      have hR : ((∑ j ∈ Finset.univ.erase i₀, Nat.floor ((N : ℝ) * θ j) : ℕ) : ℝ) ≤ (N : ℝ) := by
        rw [Nat.cast_sum]
        calc ∑ j ∈ Finset.univ.erase i₀, (Nat.floor ((N : ℝ) * θ j) : ℝ)
            ≤ ∑ j ∈ Finset.univ.erase i₀, ((N : ℝ) * θ j) :=
              Finset.sum_le_sum fun j _ ↦
                Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (hθ_nn j))
          _ = (N : ℝ) * ∑ j ∈ Finset.univ.erase i₀, θ j := (Finset.mul_sum _ _ _).symm
          _ ≤ (N : ℝ) * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
              have h1 := Finset.add_sum_erase Finset.univ θ (Finset.mem_univ i₀)
              linarith
          _ = (N : ℝ) := mul_one _
      exact_mod_cast hR
    omega
  let θ_seq : ℕ → Fin s → ℝ := fun N i ↦ (c_seq N i : ℝ) / (N : ℝ)
  have hθ_tend : ∀ i : Fin s, Filter.Tendsto (fun N : ℕ ↦ θ_seq N i) Filter.atTop (nhds (θ i)) := by
    have hother : ∀ j ∈ Finset.univ.erase i₀,
        Filter.Tendsto (fun N : ℕ ↦ θ_seq N j) Filter.atTop (nhds (θ j)) := by
      intro j hj
      have hj_ne : j ≠ i₀ := Finset.ne_of_mem_erase hj
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / ε + 1)
      refine ⟨M₀, fun N hN ↦ ?_⟩
      have hNR_pos : (0 : ℝ) < (N : ℝ) := by
        have : (0 : ℝ) < 1 / ε := by positivity
        have : (1 : ℝ) < (M₀ : ℝ) := by linarith
        have : (M₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      dsimp [θ_seq, c_seq]
      rw [ifNeg hj_ne, Real.dist_eq, abs_lt]
      have hfl1 : (Nat.floor ((N : ℝ) * θ j) : ℝ) ≤ (N : ℝ) * θ j :=
        Nat.floor_le (mul_nonneg hNR_pos.le (hθ_nn j))
      have hfl2 : (N : ℝ) * θ j - 1 < (Nat.floor ((N : ℝ) * θ j) : ℝ) := by
        have := Nat.lt_floor_add_one ((N : ℝ) * θ j); linarith
      have h1N : 1 / (N : ℝ) < ε := by
        have hM_le : (M₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have hmul := mul_lt_mul_of_pos_right (show 1 / ε < (N : ℝ) by linarith) hε
        field_simp at hmul
        rw [div_lt_iff₀ hNR_pos]
        linarith
      constructor
      · have : θ j - 1 / (N : ℝ) < (Nat.floor ((N : ℝ) * θ j) : ℝ) / (N : ℝ) := by
          rw [lt_div_iff₀ hNR_pos, sub_mul, div_mul_cancel₀ _ hNR_pos.ne']
          linarith
        linarith
      · have : (Nat.floor ((N : ℝ) * θ j) : ℝ) / (N : ℝ) ≤ θ j := by
          rw [div_le_iff₀ hNR_pos]
          linarith
        linarith
    intro i
    by_cases hi : i = i₀
    · subst hi
      have hsum_tend : Filter.Tendsto
          (fun N : ℕ ↦ 1 - ∑ j ∈ Finset.univ.erase i, θ_seq N j)
          Filter.atTop (nhds (1 - ∑ j ∈ Finset.univ.erase i, θ j)) :=
        tendsto_const_nhds.sub (tendsto_finsetSum _ hother)
      have hlim_eq : 1 - ∑ j ∈ Finset.univ.erase i, θ j = θ i := by
        have h1 := Finset.add_sum_erase Finset.univ θ (Finset.mem_univ i)
        linarith
      rw [hlim_eq] at hsum_tend
      refine hsum_tend.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
      have hNR_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcN := congrArg (fun x : ℕ ↦ (x : ℝ) / (N : ℝ)) (hc_sum_seq N)
      rw [Nat.cast_sum, Finset.sum_div, div_self hNR_ne,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hcN
      change 1 - ∑ j ∈ Finset.univ.erase i, θ_seq N j = θ_seq N i
      dsimp [θ_seq] at hcN ⊢
      linarith
    · exact hother i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
  -- Step 3: Pass to the limit N → ∞!
  have hk1_tend : Filter.Tendsto
      (fun N : ℕ ↦ (((k - 1 : ℕ) : ℝ)) ^ (-(1 / (N : ℝ))))
      Filter.atTop (nhds 1) := by
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    have h0 : Filter.Tendsto (fun N : ℕ ↦ -(1 / (N : ℝ))) Filter.atTop (nhds (-0)) := by
      refine Filter.Tendsto.neg ?_
      simpa [one_div] using tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [Function.comp_def] using (Real.continuousAt_const_rpow hk1_pos.ne').tendsto.comp h0
  have hpoly_tend : Filter.Tendsto
      (fun N : ℕ ↦ ((((N + 1 : ℕ) : ℝ) ^ s) ^ (-(p_wt / (N : ℝ)))))
      Filter.atTop (nhds 1) := by
    have hexp_tend : Filter.Tendsto
        (fun N : ℕ ↦ Real.exp (- (s : ℝ) * p_wt * (Real.log ((N + 1 : ℕ) : ℝ) / (N : ℝ))))
        Filter.atTop (nhds (Real.exp (- (s : ℝ) * p_wt * 0))) := by
      refine Real.continuous_exp.continuousAt.tendsto.comp
        (Filter.Tendsto.const_mul _ ?_)
      -- Bound 0 ≤ log (N + 1) / N ≤ 2 / sqrt N → 0 for N ≥ 1!
      have hsq_tend : Filter.Tendsto (fun N : ℕ ↦ 4 * (Real.sqrt (N : ℝ))⁻¹)
          Filter.atTop (nhds (4 * 0)) := by
        refine Filter.Tendsto.const_mul 4 (tendsto_inv_atTop_zero.comp ?_)
        exact Filter.tendsto_atTop_atTop.mpr fun b ↦
          ⟨Nat.ceil (max 0 b ^ 2), fun N hN' ↦ by
            by_cases hb : b ≤ 0
            · exact hb.trans (Real.sqrt_nonneg _)
            · push Not at hb
              have hle : b ^ 2 ≤ (N : ℝ) := by
                calc b ^ 2 = (max 0 b) ^ 2 := by rw [max_eq_right hb.le]
                  _ ≤ (Nat.ceil ((max 0 b) ^ 2) : ℝ) := Nat.le_ceil _
                  _ ≤ (N : ℝ) := by exact_mod_cast hN'
              simpa [Real.sqrt_sq hb.le] using Real.sqrt_le_sqrt hle⟩
      simp only [mul_zero] at hsq_tend
      refine squeeze_zero'
        ((Filter.eventually_ge_atTop 1).mono fun N _ ↦
          div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + 1)))
            (Nat.cast_nonneg N))
        ?_ hsq_tend
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
      have h1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      have hNR_pos : (0 : ℝ) < (N : ℝ) := by linarith
      have hN1_le : ((N + 1 : ℕ) : ℝ) ≤ (2 * (N : ℝ)) := by push_cast; linarith
      have hsq2N : (Real.sqrt (2 * (N : ℝ))) ^ 2 = 2 * (N : ℝ) := Real.sq_sqrt (by positivity)
      have hlog_le : Real.log ((N + 1 : ℕ) : ℝ) ≤ 4 * Real.sqrt (N : ℝ) := by
        calc Real.log ((N + 1 : ℕ) : ℝ)
            ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log (by positivity) hN1_le
          _ = Real.log ((Real.sqrt (2 * (N : ℝ))) ^ 2) := by rw [hsq2N]
          _ = 2 * Real.log (Real.sqrt (2 * (N : ℝ))) := by rw [Real.log_pow]; push_cast; ring
          _ ≤ 2 * (Real.sqrt (2 * (N : ℝ)) - 1) :=
              mul_le_mul_of_nonneg_left
                (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity))) (by positivity)
          _ ≤ 2 * (2 * Real.sqrt (N : ℝ)) := by
              have h2le4 : Real.sqrt (2 * (N : ℝ)) ≤ 2 * Real.sqrt (N : ℝ) := by
                rw [Real.sqrt_mul zero_le_two]
                gcongr
                rw [← Real.sqrt_sq zero_le_two]
                exact Real.sqrt_le_sqrt (by norm_num)
              linarith
          _ = 4 * Real.sqrt (N : ℝ) := by ring
      calc Real.log ((N + 1 : ℕ) : ℝ) / (N : ℝ)
          ≤ (4 * Real.sqrt (N : ℝ)) / (N : ℝ) := div_le_div_of_nonneg_right hlog_le hNR_pos.le
        _ = 4 * (Real.sqrt (N : ℝ))⁻¹ := by
            have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
              Real.mul_self_sqrt hNR_pos.le
            have hsq_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNR_pos).ne'
            field_simp [hNR_pos.ne', hsq_ne]
            linarith
    simp only [mul_zero, Real.exp_zero] at hexp_tend
    refine hexp_tend.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    rw [Real.rpow_def_of_pos (pow_pos hN1_pos s), Real.log_pow]
    congr 1; ring
  have hH_tend : Filter.Tendsto (fun N : ℕ ↦ shannonEntropy (θ_seq N))
      Filter.atTop (nhds (shannonEntropy θ)) := by
    dsimp [shannonEntropy]
    refine Filter.Tendsto.neg (tendsto_finsetSum _ fun i _ ↦ ?_)
    exact Real.continuous_mul_log.continuousAt.tendsto.comp (hθ_tend i)
  have hprod_tend : Filter.Tendsto
      (fun N : ℕ ↦ ∏ i : Fin s, (φ (ofArray (A i))) ^ (θ_seq N i))
      Filter.atTop (nhds (∏ i : Fin s, (φ (ofArray (A i))) ^ (θ i))) :=
    tendsto_finsetProd _ fun i _ ↦
      (Real.continuousAt_const_rpow (hφA_pos i).ne').tendsto.comp (hθ_tend i)
  have hLHS_tend := ((hk1_tend.mul hpoly_tend).mul
    (Real.continuous_exp.continuousAt.tendsto.comp (Filter.Tendsto.const_mul p_wt hH_tend))).mul
    hprod_tend
  simp only [one_mul] at hLHS_tend
  exact le_of_tendsto hLHS_tend
    ((Filter.eventually_ge_atTop 1).mono fun N hN ↦ hfinite_counts hN (c_seq N) (hc_sum_seq N))

end Papers.arxiv_2610_34273
