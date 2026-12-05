module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dakang Cen, Caixia Ou, Seakweng Vong, Zhibo
   Wang, "Some new numerical schemes for delay sub-diffusion equations via the idea of
   symmetry", arXiv:2609.33406, https://arxiv.org/abs/2609.33406. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33406.LocalError

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Refutations and Counterexamples for Section 4.2 (`Lemma Gronwall-G` and `Theorem thm-error`)

Formalizes under standard Lean axioms:

1. `not_gronwall_G_with_zero_base`: counterexample showing `Lemma Gronwall-G` (`L1275`) cannot use
   the base value `u 0 + v 0` instead of `u (2 * N) + v (2 * N)`.
2. `not_gronwall_G_without_nonneg_forcing`: counterexample showing `Lemma Gronwall-G` (`L1269`)
   fails without `0 ≤ ξ j`.
3. `not_thm_error_literal_case_four`: refutation showing literal `Theorem 4` Case 4
   (`γ > (2 - β) / β`, `L1313`), which drops the history blocks `l < ℓ` from `localErrorMLiteral`,
   is false under all standing and forcing hypotheses (`L₁ = 1`, `τ = 1`, `α = 2/3`, `β = 1/3`,
   `γ = 6`, `K = 2`, `ℓ = 2`, `n = 4 * N + 1`, `m = 4 * N - 1`, `h₁ = 1 / (4 * N)`).
4. `thm_error_case_four_counterexample_witness`: concrete `N = 1` non-vacuity witness verifying all
   error-system and regularity-forcing bounds of the counterexample family.
-/

public section

open Filter MeasureTheory NumericalAnalysis Set
open scoped Matrix Topology

namespace Papers.arxiv_2609_33406

/-! ### 1. `Lemma Gronwall-G` Counterexamples (`L1269–1276`) -/

section GronwallCounterexamples

/-- Counterexample showing `Lemma Gronwall-G` (`L1275`) fails when `u (2 * N) + v (2 * N)` is
replaced by `u 0 + v 0`. -/
theorem not_gronwall_G_with_zero_base :
    ¬ (∀ {τ γ β : ℝ} {K N n : ℕ} {u v ξ ψ : ℕ → ℝ},
      0 < τ → 0 < γ → 0 ≤ β → β < 1 → 1 ≤ N →
      (hn1 : 2 * N + 1 ≤ n) → n ≤ 2 * (K + 1) * N →
      (∀ k ∈ Finset.Icc 0 (2 * (K + 1) * N), 0 ≤ u k ∧ 0 ≤ v k) →
      (∀ j ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N), 0 ≤ ξ j ∧ 0 ≤ ψ j) →
      (∀ j ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
        l1CaputoDiff (symGradedNode τ γ N) β (2 * N) (fun k ↦ u k + v k) j * (u j + v j) ≤
          ξ j * (u j + v j) + ψ j ^ 2) →
      u n + v n ≤ u 0 + v 0 +
        Real.Gamma (2 - β) * l1Step (symGradedNode τ γ N) n ^ β *
          ∑ j ∈ Finset.Icc (2 * N + 1) n,
            l1CompKernelG (symGradedNode τ γ N) β (2 * N) n j * (ξ j + ψ j) +
        (Finset.Icc (2 * N + 1) n).sup' ⟨n, Finset.mem_Icc.mpr ⟨hn1, le_rfl⟩⟩ ψ) := by
  intro h
  let u : ℕ → ℝ := fun k ↦ if k = 0 then 0 else 1
  let v : ℕ → ℝ := fun _ ↦ 0
  let ξ : ℕ → ℝ := fun _ ↦ 0
  let ψ : ℕ → ℝ := fun _ ↦ 0
  have hres := h (τ := 1) (γ := 1) (β := 1 / 2) (K := 1) (N := 1) (n := 3) (u := u) (v := v)
    (ξ := ξ) (ψ := ψ) one_pos one_pos (by norm_num) (by norm_num) le_rfl (by omega) (by omega)
    (fun k _ ↦ ⟨by dsimp [u]; split_ifs <;> norm_num, le_rfl⟩)
    (fun _ _ ↦ ⟨le_rfl, le_rfl⟩)
    (fun j _ ↦ by
      have h0 : l1CaputoDiff (symGradedNode 1 1 1) (1 / 2) (2 * 1)
          (fun k ↦ u k + v k) j = 0 := by
        rw [l1CaputoDiff_def]
        exact Finset.sum_eq_zero fun k hk ↦ by
          have := (Finset.mem_Icc.mp hk).1
          simp [u, v, show k ≠ 0 by omega, show k - 1 ≠ 0 by omega]
      simp only [h0, zero_mul, ξ, ψ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero, le_rfl])
  simp [u, v, ξ, ψ] at hres
  linarith

/-- Counterexample showing `Lemma Gronwall-G` (`L1269`) fails when `0 ≤ ξ j` is omitted, even when
`u (2 * N) + v (2 * N)` and `0 ≤ ψ j` hold. -/
theorem not_gronwall_G_without_nonneg_forcing :
    ¬ (∀ {τ γ β : ℝ} {K N n : ℕ} {u v ξ ψ : ℕ → ℝ},
      0 < τ → 0 < γ → 0 ≤ β → β < 1 → 1 ≤ N →
      (hn1 : 2 * N + 1 ≤ n) → n ≤ 2 * (K + 1) * N →
      (∀ k ∈ Finset.Icc (2 * N) (2 * (K + 1) * N), 0 ≤ u k ∧ 0 ≤ v k) →
      (∀ j ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N), 0 ≤ ψ j) →
      (∀ j ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
        l1CaputoDiff (symGradedNode τ γ N) β (2 * N) (fun k ↦ u k + v k) j * (u j + v j) ≤
          ξ j * (u j + v j) + ψ j ^ 2) →
      u n + v n ≤ u (2 * N) + v (2 * N) +
        Real.Gamma (2 - β) * l1Step (symGradedNode τ γ N) n ^ β *
          ∑ j ∈ Finset.Icc (2 * N + 1) n,
            l1CompKernelG (symGradedNode τ γ N) β (2 * N) n j * (ξ j + ψ j) +
        (Finset.Icc (2 * N + 1) n).sup' ⟨n, Finset.mem_Icc.mpr ⟨hn1, le_rfl⟩⟩ ψ) := by
  intro h
  let u : ℕ → ℝ := fun _ ↦ 0
  let v : ℕ → ℝ := fun _ ↦ 0
  let ξ : ℕ → ℝ := fun _ ↦ -1
  let ψ : ℕ → ℝ := fun _ ↦ 0
  have hres := h (τ := 1) (γ := 1) (β := 1 / 2) (K := 1) (N := 1) (n := 3) (u := u) (v := v)
    (ξ := ξ) (ψ := ψ) one_pos one_pos (by norm_num) (by norm_num) le_rfl (by omega) (by omega)
    (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) (fun _ _ ↦ le_rfl) (fun j _ ↦ by simp [u, v, ξ, ψ])
  have ht := strictMonoOn_symGradedNode_Ici zero_lt_one zero_lt_one (N := 1) le_rfl 2
  have hG : l1CompKernelG (symGradedNode 1 1 1) (1 / 2) (2 * 1) 3 3 = 1 :=
    l1CompKernelG_self (by norm_num) ht (by omega)
  have hstep : 0 < l1Step (symGradedNode 1 1 1) 3 := l1Step_pos ht (by omega)
  have hG_pos : 0 < Real.Gamma (2 - (1 / 2 : ℝ)) := Real.Gamma_pos_of_pos (by norm_num)
  have hIcc : Finset.Icc (2 * 1 + 1) 3 = {3} := by decide
  simp only [u, v, ξ, ψ, hIcc, Finset.sum_singleton, Finset.sup'_singleton, hG, add_zero, zero_add,
    mul_one, mul_neg_one] at hres
  linarith [mul_pos hG_pos (Real.rpow_pos_of_pos hstep (1 / 2 : ℝ))]

end GronwallCounterexamples

/-! ### 2. Refutation of Literal `Theorem 4` Case 4 (`L1313`) -/

section CaseFourCounterexample

private noncomputable def tentProfile (N : ℕ) :
    DiscreteL2Space (Fin (4 * N - 1)) (1 / (4 * (N : ℝ))) :=
  let h₁ : ℝ := 1 / (4 * (N : ℝ))
  ⟨fun i ↦ min (((i : ℝ) + 1) * h₁) (1 - ((i : ℝ) + 1) * h₁)⟩

private lemma tentProfile_norm_le {N : ℕ} (hN : 1 ≤ N) [Fact (0 < (1 / (4 * (N : ℝ))))] :
    ‖tentProfile N‖ ≤ 1 / 2 := by
  let m := 4 * N - 1
  let h₁ : ℝ := 1 / (4 * (N : ℝ))
  have hm_eq : (m : ℝ) + 1 = 4 * (N : ℝ) := by
    dsimp [m]; rw [Nat.cast_sub (by omega : 1 ≤ 4 * N), Nat.cast_one]; push_cast; ring
  have hh₁_pos : 0 < h₁ := Fact.out
  have hsq : ‖tentProfile N‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [DiscreteL2Space.norm_sq_eq_sum]
    have hpt : ∀ i : Fin m, (tentProfile N i) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := fun i ↦ by
      have hi_nn : 0 ≤ ((i : ℝ) + 1) * h₁ := by positivity
      have hi_le : ((i : ℝ) + 1) * h₁ ≤ 1 := by
        have h1 : (i : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : i.1 + 1 ≤ m + 1)
        calc ((i : ℝ) + 1) * h₁ ≤ ((m : ℝ) + 1) * h₁ :=
              mul_le_mul_of_nonneg_right h1 hh₁_pos.le
          _ = 1 := by dsimp [h₁]; rw [hm_eq]; field_simp
      have hmin_nn : 0 ≤ tentProfile N i := le_min hi_nn (by linarith)
      have hmin_le : tentProfile N i ≤ 1 / 2 := by
        dsimp [tentProfile]; linarith [min_le_left (((i : ℝ) + 1) * h₁) (1 - ((i : ℝ) + 1) * h₁),
          min_le_right (((i : ℝ) + 1) * h₁) (1 - ((i : ℝ) + 1) * h₁)]
      rw [← sq_abs (tentProfile N i), abs_of_nonneg hmin_nn]
      exact pow_le_pow_left₀ hmin_nn hmin_le 2
    calc h₁ * ∑ i : Fin m, (tentProfile N i) ^ 2
        ≤ h₁ * ∑ _i : Fin m, (1 / 2 : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt i) hh₁_pos.le
      _ = ((m : ℝ) * h₁) * (1 / 2 : ℝ) ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      _ ≤ 1 * (1 / 2 : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by
          have : (m : ℝ) ≤ 4 * (N : ℝ) := by linarith [hm_eq]
          calc (m : ℝ) * h₁ ≤ (4 * (N : ℝ)) * h₁ := mul_le_mul_of_nonneg_right this hh₁_pos.le
            _ = 1 := by dsimp [h₁]; field_simp) (by positivity)
      _ = (1 / 2 : ℝ) ^ 2 := one_mul _
  exact le_trans (le_abs_self _) ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (by norm_num)))

private lemma tentProfile_norm_ge {N : ℕ} (hN : 1 ≤ N) [Fact (0 < (1 / (4 * (N : ℝ))))] :
    1 / Real.sqrt 32 ≤ ‖tentProfile N‖ := by
  let m := 4 * N - 1
  let h₁ : ℝ := 1 / (4 * (N : ℝ))
  let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ N ≤ i.1 ∧ i.1 < 3 * N
  have hh₁_pos : 0 < h₁ := Fact.out
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hcard : S.card = 2 * N := by
    have hbij : S.card = (Finset.Ico N (3 * N)).card := by
      refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ?_)
      · rw [Finset.mem_filter] at hi; exact Finset.mem_Ico.mpr hi.2
      · rw [Finset.mem_Ico] at hk
        refine ⟨⟨k, by dsimp [m]; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
    rw [hbij, Nat.card_Ico]; omega
  have hpt : ∀ i ∈ S, (1 / 4 : ℝ) ^ 2 ≤ (tentProfile N i) ^ 2 := fun i hi ↦ by
    rw [Finset.mem_filter] at hi
    have hlo : (N : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi.2.1
    have hhi : (i : ℝ) + 1 ≤ 3 * (N : ℝ) := by exact_mod_cast hi.2.2
    have h1 : 1 / 4 ≤ ((i : ℝ) + 1) * h₁ := by
      calc (1 / 4 : ℝ) = (N : ℝ) * h₁ := by dsimp [h₁]; field_simp
        _ ≤ ((i : ℝ) + 1) * h₁ := mul_le_mul_of_nonneg_right (by linarith) hh₁_pos.le
    have h2 : 1 / 4 ≤ 1 - ((i : ℝ) + 1) * h₁ := by
      have : ((i : ℝ) + 1) * h₁ ≤ 3 / 4 := by
        calc ((i : ℝ) + 1) * h₁ ≤ (3 * (N : ℝ)) * h₁ := mul_le_mul_of_nonneg_right hhi hh₁_pos.le
          _ = 3 / 4 := by dsimp [h₁]; field_simp
      linarith
    have hge : 1 / 4 ≤ tentProfile N i := le_min h1 h2
    exact pow_le_pow_left₀ (by norm_num) hge 2
  have hsq : (1 / Real.sqrt 32) ^ 2 ≤ ‖tentProfile N‖ ^ 2 := by
    rw [DiscreteL2Space.norm_sq_eq_sum, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    calc (1 / 32 : ℝ) = h₁ * ((2 * (N : ℝ)) * (1 / 4 : ℝ) ^ 2) := by dsimp [h₁]; field_simp; ring
      _ = h₁ * ∑ _i ∈ S, (1 / 4 : ℝ) ^ 2 := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring
      _ ≤ h₁ * ∑ i ∈ S, (tentProfile N i) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) hh₁_pos.le
      _ ≤ h₁ * ∑ i : Fin m, (tentProfile N i) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            fun _ _ _ ↦ sq_nonneg _) hh₁_pos.le
  exact le_trans (abs_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt 32)).symm.le
    ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (norm_nonneg _)))

private lemma tentProfile_grad_le {N : ℕ} (hN : 1 ≤ N) [Fact (0 < (1 / (4 * (N : ℝ))))] :
    ‖discreteGrad1DCLM (4 * N - 1) (1 / (4 * (N : ℝ))) (tentProfile N)‖ ≤ 1 := by
  let m := 4 * N - 1
  let h₁ : ℝ := 1 / (4 * (N : ℝ))
  let g : ℝ → ℝ := fun x ↦ min x (1 - x)
  have hm_eq : (m : ℝ) + 1 = 4 * (N : ℝ) := by
    dsimp [m]; rw [Nat.cast_sub (by omega : 1 ≤ 4 * N), Nat.cast_one]; push_cast; ring
  have hh₁_pos : 0 < h₁ := Fact.out
  have hg0 : g 0 = 0 := by dsimp [g]; norm_num
  have hg1 : g 1 = 0 := by dsimp [g]; norm_num
  have hg_lip : ∀ a b : ℝ, |g b - g a| ≤ |b - a| := fun a b ↦ by
    have hform : ∀ x : ℝ, g x = 1 / 2 - |x - 1 / 2| := fun x ↦ by
      dsimp [g]; rcases le_total x (1 / 2) with hx | hx
      · rw [min_eq_left (by linarith), abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right (by linarith), abs_of_nonneg (by linarith)]; ring
    rw [hform b, hform a, show (1 / 2 - |b - 1 / 2|) - (1 / 2 - |a - 1 / 2|) =
      |a - 1 / 2| - |b - 1 / 2| by ring]
    exact (abs_abs_sub_abs_le_abs_sub (a - 1 / 2) (b - 1 / 2)).trans_eq
      (by rw [abs_sub_comm]; congr 1; ring)
  have hcomp : ∀ q : Fin (m + 1), |discreteGrad1DCLM m h₁ (tentProfile N) q| ≤ 1 := fun q ↦ by
    have hmv : ((Matrix.diffBidiagMatrix m)ᵀ *ᵥ (tentProfile N : Fin m → ℝ)) q =
        (if hq : q.1 < m then g (((q.1 : ℝ) + 1) * h₁) else 0) -
          (if h0 : 0 < q.1 then g ((((q.1 - 1 : ℕ) : ℝ) + 1) * h₁) else 0) := by
      rw [Matrix.mulVec, dotProduct]
      simp only [Matrix.transpose_apply, Matrix.diffBidiagMatrix_apply]
      have hterm : ∀ i : Fin m, (if i.1 = q.1 then (1 : ℝ) else if i.1 + 1 = q.1 then -1 else 0) *
            tentProfile N i =
          (if i.1 = q.1 then g (((q.1 : ℝ) + 1) * h₁) else 0) -
            (if i.1 + 1 = q.1 then g ((((q.1 - 1 : ℕ) : ℝ) + 1) * h₁) else 0) := fun i ↦ by
        by_cases h1 : i.1 = q.1 <;> by_cases h2 : i.1 + 1 = q.1
        · omega
        · rw [ite_eq_left h1, one_mul, ite_eq_left h1, ite_eq_right h2, sub_zero]
          dsimp [tentProfile, g]; rw [h1]
        · have hi : i.1 = q.1 - 1 := by omega
          rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]
          dsimp [tentProfile, g]; rw [hi]; ring
        · rw [ite_eq_right h1, ite_eq_right h2, zero_mul, ite_eq_right h1, ite_eq_right h2,
            sub_self]
      simp_rw [hterm, Finset.sum_sub_distrib]
      congr 1
      · split_ifs with hq
        · have hcon : (∑ i : Fin m, if i.1 = q.1 then g (((q.1 : ℝ) + 1) * h₁) else 0) =
              ∑ i : Fin m, if i = ⟨q.1, hq⟩ then g (((q.1 : ℝ) + 1) * h₁) else 0 :=
            Finset.sum_congr rfl fun i _ ↦ by
              by_cases h : i = ⟨q.1, hq⟩
              · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
              · rw [ite_eq_right (fun heq ↦ h (Fin.ext heq)), ite_eq_right h]
          rw [hcon]; simp
        · exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ i.isLt) hq
      · split_ifs with h0
        · have hqm : q.1 - 1 < m := by omega
          have hcon : (∑ i : Fin m,
                if i.1 + 1 = q.1 then g ((((q.1 - 1 : ℕ) : ℝ) + 1) * h₁) else 0) =
              ∑ i : Fin m,
                if i = ⟨q.1 - 1, hqm⟩ then g ((((q.1 - 1 : ℕ) : ℝ) + 1) * h₁) else 0 :=
            Finset.sum_congr rfl fun i _ ↦ by
              by_cases h : i = ⟨q.1 - 1, hqm⟩
              · subst h; rw [ite_eq_left (by dsimp; omega), ite_eq_left rfl]
              · rw [ite_eq_right (fun heq ↦ h (Fin.ext (by dsimp; omega))), ite_eq_right h]
          rw [hcon]; simp
        · exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
    have hdiff_eq : discreteGrad1DCLM m h₁ (tentProfile N) q =
        (g (((q : ℝ) + 1) * h₁) - g ((q : ℝ) * h₁)) / h₁ := by
      rw [discreteGrad1DCLM_apply, hmv, div_eq_inv_mul]
      congr 1; congr 1
      · split_ifs with hq
        · rfl
        · have hqm : q.1 = m := by omega
          rw [hqm, show ((m : ℝ) + 1) * h₁ = 1 by dsimp [h₁]; rw [hm_eq]; field_simp, hg1]
      · split_ifs with h0
        · rw [Nat.cast_sub h0, Nat.cast_one]; ring_nf
        · have hq0 : q.1 = 0 := by omega
          rw [hq0]; simp [hg0]
    rw [hdiff_eq, abs_div, abs_of_pos hh₁_pos]
    calc |g (((q : ℝ) + 1) * h₁) - g ((q : ℝ) * h₁)| / h₁
        ≤ |(((q : ℝ) + 1) * h₁) - ((q : ℝ) * h₁)| / h₁ :=
          div_le_div_of_nonneg_right (hg_lip _ _) hh₁_pos.le
      _ = 1 := by
          rw [show (((q : ℝ) + 1) * h₁) - ((q : ℝ) * h₁) = h₁ by ring, abs_of_pos hh₁_pos,
            div_self hh₁_pos.ne']
  have hsq : ‖discreteGrad1DCLM m h₁ (tentProfile N)‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
    rw [DiscreteL2Space.norm_sq_eq_sum]
    calc h₁ * ∑ q : Fin (m + 1), (discreteGrad1DCLM m h₁ (tentProfile N) q) ^ 2
        ≤ h₁ * ∑ _q : Fin (m + 1), (1 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun q _ ↦ by
            rw [← sq_abs (discreteGrad1DCLM m h₁ (tentProfile N) q)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hcomp q) 2) hh₁_pos.le
      _ = ((m : ℝ) + 1) * h₁ := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      _ = (1 : ℝ) ^ 2 := by dsimp [h₁]; rw [hm_eq]; field_simp
  exact le_trans (le_abs_self _) ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg zero_le_one))

private lemma counterexample_forcing_bounds {N : ℕ} (hN : 1 ≤ N)
    [Fact (0 < (1 / (4 * (N : ℝ))))] :
    let m := 4 * N - 1; let h₁ : ℝ := 1 / (4 * (N : ℝ))
    let t := symGradedNode 1 6 N; let ρ := symGradedRho 1 6 N
    let f : ℕ → ℝ := fun k ↦ if k ≤ 2 * N then 0 else min 1 (t k)
    let eU : ℕ → DiscreteL2Space (Fin m) h₁ := fun _ ↦ 0
    let R_s : ℕ → DiscreteL2Space (Fin m) h₁ := fun _ ↦ 0
    let eV : ℕ → DiscreteL2Space (Fin m) h₁ :=
      fun k ↦ ((N : ℝ) ^ (-5 / 3 : ℝ) * f k) • tentProfile N
    let R_u : ℕ → DiscreteL2Space (Fin m) h₁ := eV
    let R_v : ℕ → DiscreteL2Space (Fin m) h₁ :=
      fun j ↦ -l1CaputoDiff t (1 / 3) (2 * N) eV j
    let C_u : ℝ := (4 : ℝ) ^ (5 / 18 : ℝ)
    let C_v : ℝ := (4 : ℝ) ^ (5 / 18 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ) / Real.Gamma (5 / 3)
    IsSymL1ErrorSystem1D m h₁ 1 6 (1 / 3) 2 N R_u R_v R_s eU eV ∧
    (∀ p ∈ Finset.Icc 1 2, ∀ j ∈ Finset.Icc (2 * p * N + 1) (2 * (p + 1) * N),
      ‖discreteGrad1DCLM m h₁ (R_u j)‖ ≤ C_u * ∑ l ∈ Finset.Icc 1 p,
        (t j - ((l : ℝ) - 1) * 1) ^ (((l : ℝ) - 1) * (2 / 3 : ℝ)) *
          (ρ / (t j - ((l : ℝ) - 1) * 1)) ^ min ((l : ℝ) * (2 / 3 : ℝ) + 1) ((2 - 1 / 3) / 6)) ∧
    (∀ p ∈ Finset.Icc 1 2, ∀ j ∈ Finset.Icc (2 * p * N + 1) (2 * (p + 1) * N),
      ‖R_v j‖ ≤ C_v * ∑ l ∈ Finset.Icc 1 p,
        (t j - ((l : ℝ) - 1) * 1) ^ (((l : ℝ) - 1) * (1 / 3 : ℝ)) *
          (ρ / (t j - ((l : ℝ) - 1) * 1)) ^ min ((l : ℝ) * (1 / 3 : ℝ) + 1) ((2 - 1 / 3) / 6)) ∧
    (∀ j ∈ Finset.Icc (2 * N + 1) (2 * (2 + 1) * N), ‖R_s j‖ ≤ 0 * h₁ ^ 2) := by
  intro m h₁ t ρ f eU R_s eV R_u R_v C_u C_v
  have ht_mono := strictMono_symGradedNode (τ := 1) (γ := 6) one_pos (by norm_num) hN
  have ht_Ici := strictMonoOn_symGradedNode_Ici (τ := 1) (γ := 6) one_pos (by norm_num) hN (2 * N)
  have ht_pos : ∀ {k : ℕ}, 2 * N + 1 ≤ k → 0 < t k := fun {k} hk ↦ by
    have h0 := symGradedNode_two_mul 1 (γ := 6) hN (by norm_num)
    have hlt := ht_mono (by omega : 2 * N < k)
    dsimp [t]; linarith
  have hρ := symGradedRho_pos (τ := 1) (γ := 6) one_pos hN
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have herr : IsSymL1ErrorSystem1D m h₁ 1 6 (1 / 3) 2 N R_u R_v R_s eU eV := by
    refine ⟨fun j _ ↦ ?_, fun j _ ↦ ?_, fun _ _ ↦ rfl, ?_⟩
    · simp only [eU, R_v, R_s, t, map_zero, add_zero, neg_neg]
    · dsimp only [eU, R_u]
      rw [show (fun _ : ℕ ↦ (0 : DiscreteL2Space (Fin m) h₁)) = 0 from rfl,
        l1CaputoDiff_zero, zero_add]
    · simp [eV, f]
  have hterm_lb : ∀ {p j : ℕ}, 1 ≤ p → p ≤ 2 →
      2 * p * N + 1 ≤ j → j ≤ 2 * (p + 1) * N →
      (N : ℝ) ^ (-5 / 3 : ℝ) ≤ (4 : ℝ) ^ (5 / 18 : ℝ) * (ρ / t j) ^ (5 / 18 : ℝ) := by
    intro p j hp1 hp2 hj1 hj2
    have htj_pos : 0 < t j := ht_pos (by nlinarith)
    have htj_le2 : t j ≤ 2 := by
      have ht6 := symGradedNode_two_mul_mul (1 : ℝ) (γ := 6) hN (by norm_num) 3
      push_cast at ht6
      have hj6 : j ≤ 2 * 3 * N := hj2.trans (by nlinarith)
      have hle := ht_mono.monotone hj6
      dsimp [t]; linarith
    have hrat_lb : (1 / 4 : ℝ) * (N : ℝ) ^ (-6 : ℝ) ≤ ρ / t j := by
      have hρ_eq : ρ = (1 / 2 : ℝ) * (N : ℝ) ^ (-6 : ℝ) := by dsimp [ρ]; rw [symGradedRho_def]
      calc (1 / 4 : ℝ) * (N : ℝ) ^ (-6 : ℝ) = ((1 / 2 : ℝ) * (N : ℝ) ^ (-6 : ℝ)) / 2 := by ring
        _ ≤ ρ / t j := by
            rw [hρ_eq]; exact div_le_div_of_nonneg_left (by positivity) htj_pos htj_le2
    have hpow := Real.rpow_le_rpow (by positivity) hrat_lb (by norm_num : (0 : ℝ) ≤ 5 / 18)
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hN_pos.le _), ← Real.rpow_mul hN_pos.le,
      show (-6 : ℝ) * (5 / 18) = -5 / 3 by norm_num] at hpow
    have h4 : (4 : ℝ) ^ (5 / 18 : ℝ) * (1 / 4 : ℝ) ^ (5 / 18 : ℝ) = 1 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    calc (N : ℝ) ^ (-5 / 3 : ℝ) = (4 : ℝ) ^ (5 / 18 : ℝ) * ((1 / 4 : ℝ) ^ (5 / 18 : ℝ) *
          (N : ℝ) ^ (-5 / 3 : ℝ)) := by rw [← mul_assoc, h4, one_mul]
      _ ≤ (4 : ℝ) ^ (5 / 18 : ℝ) * (ρ / t j) ^ (5 / 18 : ℝ) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
  have hsum_ge : ∀ (exp : ℝ) {p j : ℕ}, 1 ≤ p → p ≤ 2 →
      2 * p * N + 1 ≤ j → j ≤ 2 * (p + 1) * N → 0 ≤ exp →
      (ρ / t j) ^ (5 / 18 : ℝ) ≤ ∑ l ∈ Finset.Icc 1 p,
        (t j - ((l : ℝ) - 1) * 1) ^ (((l : ℝ) - 1) * exp) *
          (ρ / (t j - ((l : ℝ) - 1) * 1)) ^ min ((l : ℝ) * exp + 1) ((2 - 1 / 3) / 6) := by
    intro exp p j hp1 hp2 hj1 hj2 hexp
    have hl1_eq : (t j - (((1 : ℕ) : ℝ) - 1) * 1) ^ ((((1 : ℕ) : ℝ) - 1) * exp) *
        (ρ / (t j - (((1 : ℕ) : ℝ) - 1) * 1)) ^
          min (((1 : ℕ) : ℝ) * exp + 1) ((2 - 1 / 3) / 6) = (ρ / t j) ^ (5 / 18 : ℝ) := by
      have hmin : min (((1 : ℕ) : ℝ) * exp + 1) ((2 - 1 / 3) / 6) = 5 / 18 := by
        rw [Nat.cast_one, one_mul, show (2 - 1 / 3 : ℝ) / 6 = 5 / 18 by norm_num,
          min_eq_right (by linarith)]
      rw [hmin, Nat.cast_one, sub_self, zero_mul, zero_mul, sub_zero, Real.rpow_zero, one_mul]
    let term : ℕ → ℝ := fun l ↦ (t j - ((l : ℝ) - 1) * 1) ^ (((l : ℝ) - 1) * exp) *
      (ρ / (t j - ((l : ℝ) - 1) * 1)) ^ min ((l : ℝ) * exp + 1) ((2 - 1 / 3) / 6)
    refine hl1_eq.symm.trans_le (Finset.single_le_sum (f := term) (fun l hl ↦ ?_)
      (Finset.mem_Icc.mpr ⟨le_rfl, hp1⟩))
    have hsub : 0 ≤ t j - ((l : ℝ) - 1) * 1 :=
      hρ.le.trans (symGradedNode_sub_block_ge_rho_mem one_pos (by norm_num) hN hl hj1)
    dsimp [term]
    exact mul_nonneg (Real.rpow_nonneg hsub (((l : ℝ) - 1) * exp))
      (Real.rpow_nonneg (div_nonneg hρ.le hsub) (min ((l : ℝ) * exp + 1) ((2 - 1 / 3) / 6)))
  have hf_bds : ∀ k, 0 ≤ f k ∧ f k ≤ 1 := fun k ↦ by
    dsimp [f]; split_ifs with hk
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨le_min zero_le_one (ht_pos (not_le.mp hk)).le, min_le_left _ _⟩
  refine ⟨herr, fun p hp j hj ↦ ?_, fun p hp j hj ↦ ?_, fun _ _ ↦ by simp [R_s]⟩
  · have hpm := Finset.mem_Icc.mp hp; have hjm := Finset.mem_Icc.mp hj
    have hgrad : ‖discreteGrad1DCLM m h₁ (R_u j)‖ ≤ (N : ℝ) ^ (-5 / 3 : ℝ) := by
      dsimp [R_u, eV]
      rw [map_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hN_pos.le _)
        (hf_bds j).1)]
      calc (N : ℝ) ^ (-5 / 3 : ℝ) * f j * ‖discreteGrad1DCLM m h₁ (tentProfile N)‖
          ≤ (N : ℝ) ^ (-5 / 3 : ℝ) * 1 * 1 := by
            gcongr
            · exact (hf_bds j).2
            · exact tentProfile_grad_le hN
        _ = (N : ℝ) ^ (-5 / 3 : ℝ) := by ring
    exact hgrad.trans ((hterm_lb hpm.1 hpm.2 hjm.1 hjm.2).trans
      (mul_le_mul_of_nonneg_left (hsum_ge (2 / 3 : ℝ) hpm.1 hpm.2 hjm.1 hjm.2 (by norm_num))
        (by positivity)))
  · have hpm := Finset.mem_Icc.mp hp; have hjm := Finset.mem_Icc.mp hj
    have h2Nj : 2 * N + 1 ≤ j := by nlinarith [hpm.1, hjm.1]
    have hclm : l1CaputoDiff t (1 / 3) (2 * N) eV j =
        ((N : ℝ) ^ (-5 / 3 : ℝ) * l1CaputoDiff t (1 / 3) (2 * N) f j) • tentProfile N := by
      rw [l1CaputoDiff_def, l1CaputoDiff_def, Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [eV]
      rw [← sub_smul, smul_smul]; congr 1; ring
    have hf_diff_nn : 0 ≤ l1CaputoDiff t (1 / 3) (2 * N) f j := by
      rw [l1CaputoDiff_def]
      refine Finset.sum_nonneg fun k hk ↦ ?_
      have hkm := Finset.mem_Icc.mp hk
      have hw := (l1MeshWeight_pos (β := 1 / 3) (by norm_num) ht_Ici hkm.1 hkm.2).le
      have hfk : 0 ≤ f k - f (k - 1) := by
        dsimp [f]; split_ifs with h1 h2 h2
        · linarith
        · omega
        · rw [sub_zero]; exact le_min zero_le_one (ht_pos (by omega)).le
        · exact sub_nonneg.mpr (min_le_min_left 1 (ht_mono.monotone (Nat.sub_le k 1)))
      exact mul_nonneg hw hfk
    have hf_diff_le : l1CaputoDiff t (1 / 3) (2 * N) f j ≤
        (2 : ℝ) ^ (2 / 3 : ℝ) / Real.Gamma (5 / 3) := by
      have h_f_le : l1CaputoDiff t (1 / 3) (2 * N) f j ≤ l1CaputoDiff t (1 / 3) (2 * N) t j := by
        rw [l1CaputoDiff_def, l1CaputoDiff_def]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkm := Finset.mem_Icc.mp hk
        have hfk : f k - f (k - 1) ≤ t k - t (k - 1) := by
          dsimp [f]; split_ifs with h1 h2 h2
          · have := ht_mono.monotone (Nat.sub_le k 1); linarith
          · omega
          · rw [show k - 1 = 2 * N by omega,
              show t (2 * N) = 0 from symGradedNode_two_mul 1 hN (by norm_num), sub_zero, sub_zero]
            exact min_le_right _ _
          · by_cases ha : 1 ≤ t (k - 1)
            · rw [min_eq_left (ha.trans (ht_mono.monotone (Nat.sub_le k 1))), min_eq_left ha,
                sub_self]
              linarith [ht_mono.monotone (Nat.sub_le k 1)]
            · push Not at ha; rw [min_eq_right ha.le]; linarith [min_le_right 1 (t k)]
        simp only [smul_eq_mul]
        exact mul_le_mul_of_nonneg_left hfk
          (l1MeshWeight_pos (β := 1 / 3) (by norm_num) ht_Ici hkm.1 hkm.2).le
      have h_aff : l1CaputoDiff t (1 / 3) (2 * N) t j = t j ^ (2 / 3 : ℝ) / Real.Gamma (5 / 3) := by
        have ha := l1CaputoDiff_affine (t := t) (β := 1 / 3) (by norm_num) (n₀ := 2 * N) (n := j)
          (by omega) 1 0
        dsimp [t] at ha ⊢
        rw [symGradedNode_two_mul 1 hN (by norm_num), sub_zero,
          show (1 - (1 / 3 : ℝ)) = 2 / 3 by ring, show (2 - (1 / 3 : ℝ)) = 5 / 3 by ring] at ha
        simpa using ha
      have htj_nn : 0 ≤ t j := (ht_pos h2Nj).le
      have htj_le2 : t j ≤ 2 := by
        have ht6 := symGradedNode_two_mul_mul (1 : ℝ) (γ := 6) hN (by norm_num) 3
        push_cast at ht6
        have hj6 : j ≤ 2 * 3 * N := hjm.2.trans (by nlinarith)
        have hle := ht_mono.monotone hj6
        dsimp [t]; linarith
      exact h_f_le.trans (h_aff.symm ▸ div_le_div_of_nonneg_right
        (Real.rpow_le_rpow htj_nn htj_le2 (by norm_num))
        (Real.Gamma_pos_of_pos (by norm_num)).le)
    have hRv_bd :
        ‖R_v j‖ ≤ ((2 : ℝ) ^ (2 / 3 : ℝ) / Real.Gamma (5 / 3)) * (N : ℝ) ^ (-5 / 3 : ℝ) := by
      dsimp [R_v]; rw [norm_neg, hclm, norm_smul, Real.norm_of_nonneg
        (mul_nonneg (Real.rpow_nonneg hN_pos.le _) hf_diff_nn)]
      have h_nn : 0 ≤ (N : ℝ) ^ (-5 / 3 : ℝ) * ((2 : ℝ) ^ (2 / 3 : ℝ) / Real.Gamma (5 / 3)) := by
        have hG53 : 0 < Real.Gamma (5 / 3) := Real.Gamma_pos_of_pos (by norm_num)
        positivity
      calc (N : ℝ) ^ (-5 / 3 : ℝ) * l1CaputoDiff t (1 / 3) (2 * N) f j * ‖tentProfile N‖
          ≤ (N : ℝ) ^ (-5 / 3 : ℝ) * ((2 : ℝ) ^ (2 / 3 : ℝ) / Real.Gamma (5 / 3)) * (1 / 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hf_diff_le (Real.rpow_nonneg hN_pos.le _))
              (tentProfile_norm_le hN) (norm_nonneg _) (by positivity)
        _ ≤ ((2 : ℝ) ^ (2 / 3 : ℝ) / Real.Gamma (5 / 3)) * (N : ℝ) ^ (-5 / 3 : ℝ) := by
            linarith
    calc ‖R_v j‖
        ≤ ((2 : ℝ) ^ (2 / 3 : ℝ) / Real.Gamma (5 / 3)) * (N : ℝ) ^ (-5 / 3 : ℝ) := hRv_bd
      _ ≤ ((2 : ℝ) ^ (2 / 3 : ℝ) / Real.Gamma (5 / 3)) *
            ((4 : ℝ) ^ (5 / 18 : ℝ) * (ρ / t j) ^ (5 / 18 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hterm_lb hpm.1 hpm.2 hjm.1 hjm.2)
            (div_nonneg (Real.rpow_nonneg zero_le_two (2 / 3 : ℝ))
              (Real.Gamma_pos_of_pos (by norm_num)).le)
      _ ≤ C_v * ∑ l ∈ Finset.Icc 1 p, _ := by
          dsimp [C_v]
          rw [show (4 : ℝ) ^ (5 / 18 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ) / Real.Gamma (5 / 3) =
              ((2 : ℝ) ^ (2 / 3 : ℝ) / Real.Gamma (5 / 3)) * (4 : ℝ) ^ (5 / 18 : ℝ) by ring,
            mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hsum_ge (1 / 3 : ℝ) hpm.1 hpm.2 hjm.1 hjm.2 (by norm_num))
              (by positivity))
            (div_nonneg (Real.rpow_nonneg zero_le_two (2 / 3 : ℝ))
              (Real.Gamma_pos_of_pos (by norm_num)).le)

/-- **Refutation of literal `Theorem 4` Case 4 (`L1313`)**: dropping the history
blocks `l < ℓ` from `localErrorMLiteral` fails under all standing hypotheses (`L₁ = 1`, `τ = 1`,
`α = 2/3`, `β = 1/3`, `γ = 6 > 5 = (2 - β)/β`, `K = 2`). -/
theorem not_thm_error_literal_case_four :
    let C_u : ℝ := (4 : ℝ) ^ (5 / 18 : ℝ)
    let C_v : ℝ := (4 : ℝ) ^ (5 / 18 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ) / Real.Gamma (5 / 3)
    ¬ (∃ C > 0, ∀ {m N : ℕ} {h₁ : ℝ} [Fact (0 < h₁)],
      ((m : ℝ) + 1) * h₁ = 1 → 1 ≤ N →
      ∀ {R_u R_v R_s eU eV : ℕ → DiscreteL2Space (Fin m) h₁},
        IsSymL1ErrorSystem1D m h₁ 1 6 (1 / 3) 2 N R_u R_v R_s eU eV →
        (∀ p ∈ Finset.Icc 1 2, ∀ j ∈ Finset.Icc (2 * p * N + 1) (2 * (p + 1) * N),
          ‖discreteGrad1DCLM m h₁ (R_u j)‖ ≤ C_u * ∑ l ∈ Finset.Icc 1 p,
            (symGradedNode 1 6 N j - ((l : ℝ) - 1) * 1) ^ (((l : ℝ) - 1) * (2 / 3 : ℝ)) *
              (symGradedRho 1 6 N / (symGradedNode 1 6 N j - ((l : ℝ) - 1) * 1)) ^
                min ((l : ℝ) * (2 / 3 : ℝ) + 1) ((2 - 1 / 3) / 6)) →
        (∀ p ∈ Finset.Icc 1 2, ∀ j ∈ Finset.Icc (2 * p * N + 1) (2 * (p + 1) * N),
          ‖R_v j‖ ≤ C_v * ∑ l ∈ Finset.Icc 1 p,
            (symGradedNode 1 6 N j - ((l : ℝ) - 1) * 1) ^ (((l : ℝ) - 1) * (1 / 3 : ℝ)) *
              (symGradedRho 1 6 N / (symGradedNode 1 6 N j - ((l : ℝ) - 1) * 1)) ^
                min ((l : ℝ) * (1 / 3 : ℝ) + 1) ((2 - 1 / 3) / 6)) →
        (∀ j ∈ Finset.Icc (2 * N + 1) (2 * (2 + 1) * N), ‖R_s j‖ ≤ 0 * h₁ ^ 2) →
        ∀ ℓ ∈ Finset.Icc 1 2, ∀ n ∈ Finset.Icc (2 * ℓ * N + 1) (2 * (ℓ + 1) * N),
          ‖eV n‖ + ‖discreteGrad1DCLM m h₁ (eU n)‖ ≤
            C * (symGradedNode 1 6 N n ^ (1 / 3 : ℝ) * h₁ ^ 2 +
              localErrorMLiteral 1 6 (1 / 3) N ℓ n)) := by
  intro C_u C_v ⟨C, hC, h⟩
  obtain ⟨M, hM⟩ := exists_nat_gt ((2 * C * Real.sqrt 32) ^ 3)
  let N := max 1 M
  have hN : 1 ≤ N := le_max_left _ _
  have hN_gt : (2 * C * Real.sqrt 32) ^ 3 < (N : ℝ) :=
    hM.trans_le (by exact_mod_cast le_max_right 1 M)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  let m := 4 * N - 1
  let h₁ : ℝ := 1 / (4 * (N : ℝ))
  have hfact : Fact (0 < h₁) := ⟨by dsimp [h₁]; positivity⟩
  have hm_eq : ((m : ℝ) + 1) * h₁ = 1 := by
    have hm1 : (m : ℝ) + 1 = 4 * (N : ℝ) := by
      dsimp [m]; rw [Nat.cast_sub (by omega : 1 ≤ 4 * N), Nat.cast_one]; push_cast; ring
    dsimp [h₁]; rw [hm1]; field_simp
  let t := symGradedNode 1 6 N; let ρ := symGradedRho 1 6 N
  let f : ℕ → ℝ := fun k ↦ if k ≤ 2 * N then 0 else min 1 (t k)
  let eU : ℕ → DiscreteL2Space (Fin m) h₁ := fun _ ↦ 0
  let R_s : ℕ → DiscreteL2Space (Fin m) h₁ := fun _ ↦ 0
  let eV : ℕ → DiscreteL2Space (Fin m) h₁ :=
    fun k ↦ ((N : ℝ) ^ (-5 / 3 : ℝ) * f k) • tentProfile N
  let R_u : ℕ → DiscreteL2Space (Fin m) h₁ := eV
  let R_v : ℕ → DiscreteL2Space (Fin m) h₁ := fun j ↦ -l1CaputoDiff t (1 / 3) (2 * N) eV j
  obtain ⟨herr, hRu, hRv, hRs⟩ := counterexample_forcing_bounds hN
  have hres := h hm_eq hN herr hRu hRv hRs 2 (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    (4 * N + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hρ := symGradedRho_pos (τ := 1) (γ := 6) one_pos hN
  have hsub : t (4 * N + 1) - ((2 : ℝ) - 1) * 1 = ρ := by
    have hs := symGradedNode_sub_block_eq 1 hN (γ := 6) (by norm_num) 2 (j := 1) le_rfl hN
    rw [symGradedNode_two_mul_mul 1 hN (by norm_num) 2] at hs; push_cast at hs ⊢; linarith
  have ht_gt1 : 1 < t (4 * N + 1) := by dsimp [t] at hsub ⊢; linarith
  have ht_le2 : t (4 * N + 1) ≤ 2 := by
    have hρ_eq : ρ = (1 / 2 : ℝ) * (N : ℝ) ^ (-6 : ℝ) := by dsimp [ρ]; rw [symGradedRho_def]
    have hN_pow : (N : ℝ) ^ (-6 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by norm_num)
    have h1 : ρ ≤ 1 / 2 := by linarith
    dsimp [t] at hsub ⊢; linarith
  have hlhs_ge : (1 / Real.sqrt 32) * (N : ℝ) ^ (-5 / 3 : ℝ) ≤ ‖eV (4 * N + 1)‖ := by
    have hf1 : f (4 * N + 1) = 1 := by
      dsimp [f]; rw [ite_eq_right (by omega : ¬ 4 * N + 1 ≤ 2 * N), min_eq_left ht_gt1.le]
    dsimp [eV]; rw [hf1, mul_one, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hN_pos.le _)]
    rw [mul_comm (1 / Real.sqrt 32)]
    exact mul_le_mul_of_nonneg_left (tentProfile_norm_ge hN) (Real.rpow_nonneg hN_pos.le _)
  have hM_le : localErrorMLiteral 1 6 (1 / 3) N 2 (4 * N + 1) ≤ (N : ℝ) ^ (-2 : ℝ) := by
    rw [localErrorMLiteral_def, ite_eq_right (by norm_num : ¬ (6 : ℝ) < 2 - 1 / 3),
      ite_eq_right (by norm_num : (6 : ℝ) ≠ 2 - 1 / 3),
      ite_eq_right (by norm_num : ¬ (6 : ℝ) ≤ (2 - 1 / 3) / (1 / 3))]
    rw [show symGradedNode 1 6 N (4 * N + 1) - (((2 : ℕ) : ℝ) - 1) * 1 = ρ by
      simpa [t, ρ] using hsub]
    have hρ_eq : ρ = (1 / 2 : ℝ) * (N : ℝ) ^ (-6 : ℝ) := by dsimp [ρ]; rw [symGradedRho_def]
    have hρ_pow : ρ ^ ((1 / 3 : ℝ) - (2 - 1 / 3) / 6) ≤ (N : ℝ) ^ (-1 / 3 : ℝ) := by
      rw [hρ_eq, show (1 / 3 : ℝ) - (2 - 1 / 3) / 6 = 1 / 18 by norm_num,
        Real.mul_rpow (by norm_num) (Real.rpow_nonneg hN_pos.le _), ← Real.rpow_mul hN_pos.le,
        show (-6 : ℝ) * (1 / 18) = -1 / 3 by norm_num]
      have hhalf : (1 / 2 : ℝ) ^ (1 / 18 : ℝ) ≤ 1 :=
        (Real.rpow_le_rpow (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1) (by norm_num)).trans_eq
          (Real.one_rpow _)
      exact mul_le_of_le_one_left (Real.rpow_nonneg hN_pos.le _) hhalf
    calc (N : ℝ) ^ ((1 / 3 : ℝ) - 2) * ρ ^ ((1 / 3 : ℝ) - (2 - 1 / 3) / 6)
        ≤ (N : ℝ) ^ (-5 / 3 : ℝ) * (N : ℝ) ^ (-1 / 3 : ℝ) := by
          rw [show (1 / 3 : ℝ) - 2 = -5 / 3 by norm_num]
          exact mul_le_mul_of_nonneg_left hρ_pow (Real.rpow_nonneg hN_pos.le _)
      _ = (N : ℝ) ^ (-2 : ℝ) := by
          rw [← Real.rpow_add hN_pos]; congr 1; norm_num
  have hsp_le : t (4 * N + 1) ^ (1 / 3 : ℝ) * h₁ ^ 2 ≤ (N : ℝ) ^ (-2 : ℝ) := by
    have ht_pow : t (4 * N + 1) ^ (1 / 3 : ℝ) ≤ 2 :=
      (Real.rpow_le_rpow (by positivity) ht_le2 (by norm_num)).trans
        ((Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (1 / 3 : ℝ) ≤ 1)).trans_eq
          (Real.rpow_one _))
    have hh_eq : h₁ ^ 2 = (1 / 16 : ℝ) * (N : ℝ) ^ (-2 : ℝ) := by
      dsimp [h₁]; rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hN_pos.le,
        Real.rpow_natCast]; field_simp; ring
    rw [hh_eq]
    calc t (4 * N + 1) ^ (1 / 3 : ℝ) * ((1 / 16 : ℝ) * (N : ℝ) ^ (-2 : ℝ))
        ≤ 2 * ((1 / 16 : ℝ) * (N : ℝ) ^ (-2 : ℝ)) :=
          mul_le_mul_of_nonneg_right ht_pow (by positivity)
      _ ≤ (N : ℝ) ^ (-2 : ℝ) := by nlinarith [Real.rpow_nonneg hN_pos.le (-2 : ℝ)]
  have hcomb : (1 / Real.sqrt 32) * (N : ℝ) ^ (-5 / 3 : ℝ) ≤ 2 * C * (N : ℝ) ^ (-2 : ℝ) := by
    have hgrad0 : ‖discreteGrad1DCLM m h₁ (eU (4 * N + 1))‖ = 0 := by simp [eU]
    rw [hgrad0, add_zero] at hres
    exact hlhs_ge.trans (hres.trans (by
      calc C * (t (4 * N + 1) ^ (1 / 3 : ℝ) * h₁ ^ 2 +
              localErrorMLiteral 1 6 (1 / 3) N 2 (4 * N + 1))
          ≤ C * ((N : ℝ) ^ (-2 : ℝ) + (N : ℝ) ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (add_le_add hsp_le hM_le) hC.le
        _ = 2 * C * (N : ℝ) ^ (-2 : ℝ) := by ring))
  have hmul : (1 / Real.sqrt 32) * (N : ℝ) ^ (1 / 3 : ℝ) ≤ 2 * C := by
    have hm := mul_le_mul_of_nonneg_right hcomb (Real.rpow_nonneg hN_pos.le (2 : ℝ))
    rw [mul_assoc, ← Real.rpow_add hN_pos, show (-5 / 3 : ℝ) + 2 = 1 / 3 by norm_num,
      mul_assoc _ _ ((N : ℝ) ^ (2 : ℝ)), ← Real.rpow_add hN_pos, neg_add_cancel, Real.rpow_zero,
      mul_one] at hm
    exact hm
  have hN_pow : (N : ℝ) ^ (1 / 3 : ℝ) ≤ 2 * C * Real.sqrt 32 := by
    have hsq32 : 0 < Real.sqrt 32 := Real.sqrt_pos.mpr (by norm_num)
    rw [one_div, inv_mul_le_iff₀ hsq32] at hmul; linarith
  have hN_cube : (N : ℝ) ≤ (2 * C * Real.sqrt 32) ^ 3 := by
    calc (N : ℝ) = ((N : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
      _ ≤ (2 * C * Real.sqrt 32) ^ (3 : ℕ) :=
          pow_le_pow_left₀ (Real.rpow_nonneg hN_pos.le _) hN_pow 3
  linarith

/-- Concrete `N = 1`, `m = 3`, `h₁ = 1 / 4` non-vacuity witness for the Case-4 counterexample
family: exhibits `0 < ‖eV 5‖` alongside every `IsSymL1ErrorSystem1D` and forcing hypothesis. -/
theorem thm_error_case_four_counterexample_witness :
    let h₁ : ℝ := 1 / (4 * ((1 : ℕ) : ℝ))
    let hfact : Fact (0 < h₁) := ⟨by dsimp [h₁]; norm_num⟩
    let t := symGradedNode 1 6 1; let ρ := symGradedRho 1 6 1
    let f : ℕ → ℝ := fun k ↦ if k ≤ 2 * 1 then 0 else min 1 (t k)
    let φ : DiscreteL2Space (Fin 3) h₁ :=
      ⟨fun i ↦ min (((i : ℝ) + 1) * h₁) (1 - ((i : ℝ) + 1) * h₁)⟩
    let eU : ℕ → DiscreteL2Space (Fin 3) h₁ := fun _ ↦ 0
    let R_s : ℕ → DiscreteL2Space (Fin 3) h₁ := fun _ ↦ 0
    let eV : ℕ → DiscreteL2Space (Fin 3) h₁ := fun k ↦ ((1 : ℝ) ^ (-5 / 3 : ℝ) * f k) • φ
    let R_u : ℕ → DiscreteL2Space (Fin 3) h₁ := eV
    let R_v : ℕ → DiscreteL2Space (Fin 3) h₁ := fun j ↦ -l1CaputoDiff t (1 / 3) 2 eV j
    let C_u : ℝ := (4 : ℝ) ^ (5 / 18 : ℝ)
    let C_v : ℝ := (4 : ℝ) ^ (5 / 18 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ) / Real.Gamma (5 / 3)
    0 < ‖eV 5‖ ∧
    IsSymL1ErrorSystem1D 3 h₁ 1 6 (1 / 3) 2 1 R_u R_v R_s eU eV ∧
    (∀ p ∈ Finset.Icc (1 : ℕ) 2, ∀ j ∈ Finset.Icc (2 * p * 1 + 1) (2 * (p + 1) * 1),
      ‖discreteGrad1DCLM 3 h₁ (R_u j)‖ ≤ C_u * ∑ l ∈ Finset.Icc 1 p,
        (t j - ((l : ℝ) - 1) * 1) ^ (((l : ℝ) - 1) * (2 / 3 : ℝ)) *
          (ρ / (t j - ((l : ℝ) - 1) * 1)) ^ min ((l : ℝ) * (2 / 3 : ℝ) + 1) ((2 - 1 / 3) / 6)) ∧
    (∀ p ∈ Finset.Icc (1 : ℕ) 2, ∀ j ∈ Finset.Icc (2 * p * 1 + 1) (2 * (p + 1) * 1),
      ‖R_v j‖ ≤ C_v * ∑ l ∈ Finset.Icc 1 p,
        (t j - ((l : ℝ) - 1) * 1) ^ (((l : ℝ) - 1) * (1 / 3 : ℝ)) *
          (ρ / (t j - ((l : ℝ) - 1) * 1)) ^ min ((l : ℝ) * (1 / 3 : ℝ) + 1) ((2 - 1 / 3) / 6)) ∧
    (∀ j ∈ Finset.Icc (2 * 1 + 1) (2 * (2 + 1) * 1), ‖R_s j‖ ≤ 0 * h₁ ^ 2) := by
  intro h₁ hfact t ρ f φ eU R_s eV R_u R_v C_u C_v
  have hφ : φ = tentProfile 1 := rfl
  have heV : eV = fun k ↦ (((1 : ℕ) : ℝ) ^ (-5 / 3 : ℝ) *
      (fun k ↦ if k ≤ 2 * 1 then 0 else min 1 (symGradedNode 1 6 1 k)) k) • tentProfile 1 := by
    simp only [Nat.cast_one]; rfl
  obtain ⟨herr, hRu, hRv, hRs⟩ := counterexample_forcing_bounds (N := 1) le_rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hsub : t 5 - ((2 : ℝ) - 1) * 1 = ρ := by
      have hs := symGradedNode_sub_block_eq 1 (N := 1) le_rfl (γ := 6) (by norm_num) 2 (j := 1)
        le_rfl le_rfl
      rw [symGradedNode_two_mul_mul 1 le_rfl (by norm_num) 2] at hs; push_cast at hs ⊢; linarith
    have ht5 : 1 < t 5 := by
      have hρ := symGradedRho_pos (τ := 1) (γ := 6) one_pos le_rfl
      dsimp [t] at hsub ⊢; linarith
    have hf5 : f 5 = 1 := by dsimp [f]; rw [min_eq_left ht5.le]
    dsimp [eV]; rw [hf5, mul_one, Real.one_rpow, one_smul, hφ]
    have hsq32 : 0 < 1 / Real.sqrt 32 := by positivity
    exact hsq32.trans_le (tentProfile_norm_ge (N := 1) le_rfl)
  · dsimp only [eU, R_v, R_s, R_u, t]
    rw [heV]; exact herr
  · dsimp only [R_u, t, ρ, C_u]
    rw [heV]; exact hRu
  · dsimp only [R_v, t, ρ, C_v]
    rw [heV]; exact hRv
  · exact hRs

end CaseFourCounterexample

end Papers.arxiv_2609_33406
