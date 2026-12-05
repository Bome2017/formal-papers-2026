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

public import Papers.arxiv_2610_34273.CutBounds
public import Papers.arxiv_2610_34273.ProfileConcavity
public import Papers.arxiv_2610_34273.ProfileTripling

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.4–4.5 & Section 1 (`thm:main`): Complete Graph Asymptotic Rank Bound

This module formalizes Lemma 4.9 (`lem:diagonal-growth`), Theorem 4.10
(`thm:complete-graph-bound`), Corollary 4.11 (`cor:even-cliques`), Corollary 4.12
(`cor:two-thirds`), and Section 1 Theorem 1.1 (`thm:main`) of Huanyi Zhou, *Asymptotic Rank of
Weighted Graph Tensors via Completely Positive Bounds* (`arXiv:2610.34273`).
-/

public section

namespace Papers.arxiv_2610_34273

open PaperLib

local instance instFactTwoOfThreeCompleteGraph {n : ℕ} [Fact (3 ≤ n)] : Fact (2 ≤ n) :=
  ⟨by have : 3 ≤ n := Fact.out; omega⟩

/-! ### Section 4.4: Diagonal Growth (`lem:diagonal-growth`) -/

/-- **Lemma 4.9 (`lem:diagonal-growth`)**: any positive symmetric function `F_prof` on
`ℕ_{>0}^{n-1}` (`n ≥ 3`) normalized by `F_prof(1, ..., 1) = 1` and satisfying discrete concavity
and shifted tripling grows along the diagonal as `a ^ (2 * (n - 1) / n) ≤ F_prof(a, ..., a)`. -/
theorem lem_diagonal_growth {n : ℕ}
    (F_prof : (Fin (n - 1) → ℕ) → ℝ) [Fact (3 ≤ n)]
    (hpos : ∀ a : Fin (n - 1) → ℕ, (∀ j, 0 < a j) → 0 < F_prof a)
    (_hsym : ∀ (a : Fin (n - 1) → ℕ) (σ : Equiv.Perm (Fin (n - 1))),
      (∀ j, 0 < a j) → F_prof (a ∘ σ) = F_prof a)
    (hone : F_prof (fun _ ↦ 1) = 1)
    (hconc : ∀ (a : Fin (n - 1) → ℕ) (j : Fin (n - 1)),
      (∀ k, 0 < a k) → 2 ≤ a j →
      F_prof (Function.update a j (a j + 1)) + F_prof (Function.update a j (a j - 1)) ≤
        2 * F_prof a)
    (htrip : ∀ (a : Fin (n - 1) → ℕ) (j : Fin (n - 1)),
      (∀ k, 0 < a k) →
      3 * F_prof a ≤
        F_prof (Function.update a j (3 * a j + ∑ k ∈ Finset.univ.erase j, (a k - 1)))) :
    ∀ {a : ℕ}, 0 < a →
      (a : ℝ) ^ (2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ)) ≤ F_prof (fun _ ↦ a) := by
  have hn3 : 3 ≤ n := Fact.out
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by positivity
  -- Step 1: Single diagonal step D_{a + 1} ≥ (1 + 2 / (n * a)) ^ (n - 1) * D_a for every a ≥ 1!
  have hdiag_step : ∀ a : ℕ, 1 ≤ a →
      (1 + 2 / ((n : ℝ) * (a : ℝ))) ^ (n - 1) * F_prof (fun _ ↦ a) ≤
        F_prof (fun _ ↦ a + 1) := by
    intro a ha
    let stepVec : ℕ → Fin (n - 1) → ℕ := fun t k ↦ if k.1 < t then a + 1 else a
    have hstep_pos : ∀ t k, 0 < stepVec t k := fun t k ↦ by dsimp [stepVec]; split_ifs <;> omega
    have hstep_0 : stepVec 0 = (fun _ ↦ a) := by funext k; simp [stepVec]
    have hstep_end : stepVec (n - 1) = (fun _ ↦ a + 1) := by funext k; simp [stepVec, k.2]
    -- Show for each j : Fin (n - 1): (1 + 2 / (n * a)) * F_prof (stepVec j.1) ≤ F_prof (stepVec
    -- (j.1 + 1))!
    have hcoord_step : ∀ j : Fin (n - 1),
        (1 + 2 / ((n : ℝ) * (a : ℝ))) * F_prof (stepVec j.1) ≤ F_prof (stepVec (j.1 + 1)) := by
      intro j
      let f : ℕ → ℝ := fun b ↦ F_prof (Function.update (stepVec j.1) j b)
      have hf_a : f a = F_prof (stepVec j.1) := by
        dsimp [f]; congr 1; funext k
        by_cases hk : k = j
        · subst hk; simp [stepVec]
        · simp [Function.update, hk]
      have hf_a1 : f (a + 1) = F_prof (stepVec (j.1 + 1)) := by
        dsimp [f]; congr 1; funext k
        by_cases hk : k = j
        · subst hk; simp [stepVec]
        · simp only [Function.update_of_ne hk, stepVec]
          have hiff : (k.1 < j.1) ↔ (k.1 < j.1 + 1) := by
            have hne_v : k.1 ≠ j.1 := Fin.val_ne_of_ne hk
            omega
          by_cases hlt : k.1 < j.1
          · rw [ifPos hlt, ifPos (hiff.mp hlt)]
          · rw [ifNeg hlt, ifNeg (mt hiff.mpr hlt)]
      -- Concavity of f: for all h ≥ 2, f (h + 1) - f h ≤ f h - f (h - 1)!
      have hf_diff_anti : ∀ h : ℕ, 2 ≤ h → f (h + 1) - f h ≤ f h - f (h - 1) := by
        intro h hh2
        let base := Function.update (stepVec j.1) j h
        have hbase_pos : ∀ k, 0 < base k := fun k ↦ by
          by_cases hk : k = j
          · subst hk; simp [base]; omega
          · simp [base, hk, hstep_pos]
        have hbj : 2 ≤ base j := by simp [base, hh2]
        have hc := hconc base j hbase_pos hbj
        have hu1 : Function.update base j (base j + 1) =
          Function.update (stepVec j.1) j (h + 1) := by
          simp [base]
        have hu2 : Function.update base j (base j - 1) =
          Function.update (stepVec j.1) j (h - 1) := by
          simp [base]
        rw [hu1, hu2] at hc
        dsimp [f]
        linarith
      -- Hence for every m : ℕ, f (a + m + 1) - f (a + m) ≤ f (a + 1) - f a, and telescoping gives
      -- f (a + M) - f a ≤ M * (f (a + 1) - f a)!
      have hf_step_le : ∀ m : ℕ, f (a + m + 1) - f (a + m) ≤ f (a + 1) - f a := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have hanti := hf_diff_anti (a + m + 1) (by omega)
          have hsub : a + m + 1 - 1 = a + m := by omega
          rw [hsub] at hanti
          have hadd : a + (m + 1) + 1 = a + m + 1 + 1 := by omega
          have hadd2 : a + (m + 1) = a + m + 1 := by omega
          rw [hadd, hadd2]
          linarith
      have hf_tele : ∀ M : ℕ, f (a + M) - f a ≤ (M : ℝ) * (f (a + 1) - f a) := by
        intro M
        induction M with
        | zero => simp
        | succ M ih =>
          have h1 := hf_step_le M
          rw [← Nat.add_assoc]
          push_cast
          linarith
      -- Apply shifted tripling at stepVec j.1 on coordinate j!
      set S_j : ℕ := ∑ k ∈ Finset.univ.erase j, (stepVec j.1 k - 1)
      have hSj_le : S_j ≤ (n - 2) * a := by
        have hle_each : ∀ k ∈ Finset.univ.erase j, stepVec j.1 k - 1 ≤ a := by
          intro k _; dsimp [stepVec]; split_ifs <;> omega
        calc S_j ≤ ∑ _k ∈ Finset.univ.erase j, a := Finset.sum_le_sum hle_each
          _ = (n - 2) * a := by simp; ring_nf; omega
      have htr := htrip (stepVec j.1) j (hstep_pos j.1)
      have hsj_eq : stepVec j.1 j = a := by simp [stepVec]
      rw [hsj_eq] at htr
      change 3 * F_prof (stepVec j.1) ≤ f (3 * a + S_j) at htr
      have h3a_eq : 3 * a + S_j = a + (2 * a + S_j) := by omega
      have htele := hf_tele (2 * a + S_j)
      rw [← h3a_eq, hf_a, hf_a1] at htele
      have h2f_le : 2 * F_prof (stepVec j.1) ≤ ((2 * a + S_j : ℕ) : ℝ) *
          (F_prof (stepVec (j.1 + 1)) - F_prof (stepVec j.1)) := by linarith
      have hdiff_nn : 0 ≤ F_prof (stepVec (j.1 + 1)) - F_prof (stepVec j.1) := by
        have hpos_f := hpos (stepVec j.1) (hstep_pos j.1)
        have hpos_M : (0 : ℝ) < ((2 * a + S_j : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < 2 * a + S_j)
        by_contra hneg
        push Not at hneg
        have : ((2 * a + S_j : ℕ) : ℝ) * (F_prof (stepVec (j.1 + 1)) - F_prof (stepVec j.1)) < 0 :=
          mul_neg_of_pos_of_neg hpos_M hneg
        linarith
      have hlen_le : ((2 * a + S_j : ℕ) : ℝ) ≤ (n : ℝ) * (a : ℝ) := by
        have hnat : 2 * a + S_j ≤ n * a := by
          have : 2 * a + (n - 2) * a = n * a := by
            have hn2 : 2 + (n - 2) = n := by omega
            calc 2 * a + (n - 2) * a = (2 + (n - 2)) * a := (add_mul _ _ _).symm
              _ = n * a := by rw [hn2]
          omega
        exact_mod_cast hnat
      have h2f_na : 2 * F_prof (stepVec j.1) ≤ ((n : ℝ) * (a : ℝ)) *
          (F_prof (stepVec (j.1 + 1)) - F_prof (stepVec j.1)) :=
        h2f_le.trans (mul_le_mul_of_nonneg_right hlen_le hdiff_nn)
      have hna_pos : 0 < (n : ℝ) * (a : ℝ) := mul_pos hnR_pos (by exact_mod_cast ha)
      have hdiv_step : 2 * F_prof (stepVec j.1) / ((n : ℝ) * (a : ℝ)) ≤
          F_prof (stepVec (j.1 + 1)) - F_prof (stepVec j.1) :=
        (div_le_iff₀ hna_pos).mpr (by linarith)
      rw [add_mul, one_mul, div_mul_eq_mul_div]
      linarith
    -- Multiply hcoord_step over t = 0, ..., n - 2!
    have hiter : ∀ t ≤ n - 1,
        (1 + 2 / ((n : ℝ) * (a : ℝ))) ^ t * F_prof (stepVec 0) ≤ F_prof (stepVec t) := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
        have h1 := ih (by omega)
        have h2 := hcoord_step ⟨t, ht⟩
        rw [pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2
    have hfinal := hiter (n - 1) le_rfl
    rwa [hstep_0, hstep_end] at hfinal
  -- Step 2: Binomial/Bernoulli lower bound ((a + 1) / a) ^ (2 * (n - 1) / n) ≤ (1 + 2 / (n * a)) ^
  -- (n - 1)!
  have hbern : ∀ a : ℕ, 1 ≤ a →
      (((a + 1 : ℕ) : ℝ) / (a : ℝ)) ^ (2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ)) ≤
        (1 + 2 / ((n : ℝ) * (a : ℝ))) ^ (n - 1) := by
    intro a ha
    have haR_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    set x : ℝ := 2 / ((n : ℝ) * (a : ℝ))
    have hx_pos : 0 < x := by dsimp [x]; positivity
    -- Keep k = 0, 1, 2 in (x + 1) ^ n:
    have hpow_n : (((a + 1 : ℕ) : ℝ) / (a : ℝ)) ^ 2 ≤ (1 + x) ^ n := by
      have hbinom := add_pow x 1 n
      have hsub : ({0, 1, 2} : Finset ℕ) ⊆ Finset.range (n + 1) := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rw [Finset.mem_range]
        rcases hk with rfl | rfl | rfl <;> omega
      have hge3 := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun k ↦ x ^ k * (1 : ℝ) ^ (n - k) * (n.choose k : ℝ))
        hsub fun k _ _ ↦ by positivity
      rw [← hbinom, add_comm x 1, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton] at hge3
      simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_one,
        Nat.choose_one_right] at hge3
      have hch2 : x ^ 2 * (n.choose 2 : ℝ) = (2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ)) / (a : ℝ) ^ 2 := by
        have hnat2 : n.choose 2 * 2 = n * (n - 1) :=
          Nat.choose_two_right n ▸ Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
        have hR2 : (n.choose 2 : ℝ) * 2 = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat2
        dsimp [x]
        field_simp [hnR_pos.ne', haR_pos.ne']
        nlinarith
      have hnx : x * (n : ℝ) = 2 / (a : ℝ) := by
        dsimp [x]; field_simp [hnR_pos.ne', haR_pos.ne']
      rw [hnx, hch2] at hge3
      have hge_one : 1 ≤ 2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by
        rw [one_le_div hnR_pos]
        have : n ≤ 2 * (n - 1) := by omega
        exact_mod_cast this
      have h1a2 : 1 / (a : ℝ) ^ 2 ≤ (2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ)) / (a : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hge_one (sq_nonneg _)
      have hexpand : (((a + 1 : ℕ) : ℝ) / (a : ℝ)) ^ 2 =
          1 + 2 / (a : ℝ) + 1 / (a : ℝ) ^ 2 := by
        push_cast; field_simp [haR_pos.ne']; ring
      linarith
    -- Raise to (n - 1) and take 1 / n power!
    have hpow_nm1 : ((((a + 1 : ℕ) : ℝ) / (a : ℝ)) ^ 2) ^ (n - 1) ≤ ((1 + x) ^ n) ^ (n - 1) :=
      pow_le_pow_left₀ (by positivity) hpow_n (n - 1)
    have hrpow := Real.rpow_le_rpow (by positivity) hpow_nm1 (inv_nonneg.mpr hnR_pos.le)
    have hrpow' : ((((a + 1 : ℕ) : ℝ) / (a : ℝ)) ^ (2 * (n - 1))) ^ (n : ℝ)⁻¹ ≤
        (((1 + x) ^ (n - 1)) ^ n) ^ (n : ℝ)⁻¹ := by
      have h1 : ((((a + 1 : ℕ) : ℝ) / (a : ℝ)) ^ 2) ^ (n - 1) =
          (((a + 1 : ℕ) : ℝ) / (a : ℝ)) ^ (2 * (n - 1)) := (pow_mul _ 2 (n - 1)).symm
      have h2 : ((1 + x) ^ n) ^ (n - 1) = ((1 + x) ^ (n - 1)) ^ n := by
        rw [← pow_mul, ← pow_mul, mul_comm]
      rwa [h1, h2] at hrpow
    rw [Real.pow_rpow_inv_natCast (by positivity) (by omega),
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hrpow'
    convert hrpow' using 2
    push_cast; ring
  -- Step 3: Telescope from a = 1 to arbitrary A ≥ 1!
  intro A hA
  induction A, hA using Nat.le_induction with
  | base => simp [hone]
  | succ a ha ih =>
    set α : ℝ := 2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ)
    have h1 := hbern a ha
    have h2 := hdiag_step a ha
    have haR_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    calc ((a + 1 : ℕ) : ℝ) ^ α
        = (((a + 1 : ℕ) : ℝ) / (a : ℝ)) ^ α * (a : ℝ) ^ α := by
          rw [← Real.mul_rpow (by positivity) haR_pos.le, div_mul_cancel₀ _ haR_pos.ne']
      _ ≤ (1 + 2 / ((n : ℝ) * (a : ℝ))) ^ (n - 1) * F_prof (fun _ ↦ a) :=
          mul_le_mul h1 ih (by positivity) (by positivity)
      _ ≤ F_prof (fun _ ↦ a + 1) := h2

/-! ### Section 4.5 & Section 1: Complete Graph Bound & Consequences (`thm:complete-graph-bound`,
  `thm:main`, `cor:even-cliques`, `cor:two-thirds`) -/

/-- Exact maximum-cut value of the complete graph `K_n` (`n ≥ 2`):
`MaxCut(K_n) = ⌊n^2 / 4⌋ = (n ^ 2 / 4 : ℕ)`. -/
theorem graphMaxCut_completeGraph {n : ℕ} [Fact (2 ≤ n)] :
    graphMaxCut (⊤ : _root_.SimpleGraph (Fin n)) = ((n ^ 2 / 4 : ℕ) : ℝ) := by
  have hn2 : 2 ≤ n := Fact.out
  -- First compute cutWeight (graphWeightMatrix ⊤) S = s * (n - s) where s = S.card!
  have hcut_card : ∀ S : Finset (Fin n),
      cutWeight (graphWeightMatrix (⊤ : _root_.SimpleGraph (Fin n))) S =
        ((S.card * (n - S.card) : ℕ) : ℝ) := by
    intro S
    classical
    rw [cutWeight_eq_sum]
    -- Every crossing unordered pair has one element in S and one in Sᶜ, and ⊤.Adj is ≠!
    have hval_one : ∀ p ∈ (upperPairs n).filter
        (fun p ↦ (p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.1 ∉ S ∧ p.2 ∈ S)),
        graphWeightMatrix (⊤ : _root_.SimpleGraph (Fin n)) p.1 p.2 = 1 := by
      intro p hp
      have hne : p.1 ≠ p.2 := (mem_upperPairs.mp (Finset.mem_filter.mp hp).1).ne
      exact graphWeightMatrix_apply_of_adj hne
    rw [Finset.sum_congr rfl hval_one, Finset.sum_const, nsmul_eq_mul, mul_one]
    -- Bijection between crossing upperPairs and S ×ˢ Sᶜ!
    let toUpper : {x : Fin n × Fin n // x ∈ S ×ˢ Sᶜ} ≃
        {p : Fin n × Fin n // p ∈ (upperPairs n).filter
          (fun p ↦ (p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.1 ∉ S ∧ p.2 ∈ S))} :=
      { toFun := fun ⟨⟨a, b⟩, hab⟩ ↦
          let haS := (Finset.mem_product.mp hab).1
          let hbS := Finset.mem_compl.mp (Finset.mem_product.mp hab).2
          have hne : a ≠ b := fun h ↦ hbS (h ▸ haS)
          if hlt : a < b then
            ⟨(a, b), Finset.mem_filter.mpr ⟨mem_upperPairs.mpr hlt, .inl ⟨haS, hbS⟩⟩⟩
          else
            ⟨(b, a), Finset.mem_filter.mpr ⟨mem_upperPairs.mpr
              (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm), .inr ⟨hbS, haS⟩⟩⟩
        invFun := fun ⟨⟨u, v⟩, huv⟩ ↦
          let hcross := (Finset.mem_filter.mp huv).2
          if huS : u ∈ S then
            ⟨(u, v), Finset.mem_product.mpr ⟨huS, Finset.mem_compl.mpr
              (by
                rcases hcross with ⟨_, hv⟩ | ⟨hu, _⟩
                · exact hv
                · exact absurd huS hu)⟩⟩
          else
            ⟨(v, u), Finset.mem_product.mpr ⟨by
                rcases hcross with ⟨hu, _⟩ | ⟨_, hv⟩
                · exact absurd hu huS
                · exact hv,
              Finset.mem_compl.mpr huS⟩⟩
        left_inv := fun ⟨⟨a, b⟩, hab⟩ ↦ by
          have haS := (Finset.mem_product.mp hab).1
          have hbS := Finset.mem_compl.mp (Finset.mem_product.mp hab).2
          by_cases hlt : a < b <;> simp [hlt, haS, hbS]
        right_inv := fun ⟨⟨u, v⟩, huv⟩ ↦ by
          have hlt := mem_upperPairs.mp (Finset.mem_filter.mp huv).1
          have hnot_vu : ¬ v < u := lt_asymm hlt
          by_cases huS : u ∈ S <;> simp [huS, hlt, hnot_vu] }
    have hcard := Fintype.card_congr toUpper
    simp only [Fintype.card_coe, Finset.card_product, Finset.card_compl, Fintype.card_fin] at hcard
    exact_mod_cast hcard.symm
  rw [graphMaxCut_eq_maxCut, maxCut_eq_sup']
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le properCuts_nonempty _ fun S hS ↦ ?_
    rw [hcut_card S]
    have hnat : S.card * (n - S.card) ≤ n ^ 2 / 4 := by
      have hs_le : S.card ≤ n := S.card_le_univ.trans_eq (Fintype.card_fin n)
      have h4 : 4 * (S.card * (n - S.card)) ≤ n ^ 2 := by
        have hZ : ((4 * (S.card * (n - S.card)) : ℕ) : ℤ) ≤ ((n ^ 2 : ℕ) : ℤ) := by
          push_cast [hs_le]
          nlinarith [sq_nonneg (2 * (S.card : ℤ) - (n : ℤ))]
        exact_mod_cast hZ
      omega
    exact_mod_cast hnat
  · -- Witness S₀ = {i : Fin n | i.1 < n / 2} has card n / 2 ∈ [1, n - 1] and cut = n^2 / 4!
    let S₀ : Finset (Fin n) := Finset.univ.filter fun i ↦ i.1 < n / 2
    have hS₀_card : S₀.card = n / 2 := by
      let embHalf : Fin (n / 2) ↪ Fin n := ⟨fun i ↦ ⟨i.1, by have := i.2; omega⟩,
        fun i₁ i₂ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
      have heq_s : S₀ = Finset.univ.map embHalf := by
        ext x
        simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, embHalf]
        exact ⟨fun hx ↦ ⟨⟨x.1, hx⟩, Fin.ext rfl⟩, by rintro ⟨i, rfl⟩; exact i.2⟩
      rw [heq_s, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hS₀_mem : S₀ ∈ properCuts n := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · exact Finset.card_pos.mp (by rw [hS₀_card]; omega)
      · intro huniv
        have hcard_n : S₀.card = n := by rw [huniv]; simp
        omega
    have hval_S₀ : S₀.card * (n - S₀.card) = n ^ 2 / 4 := by
      rw [hS₀_card]
      -- Check both even and odd n via n = 2 * (n / 2) + n % 2!
      have hmod := Nat.div_add_mod n 2
      have hrem : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
      rcases hrem with h0 | h1 <;> (set m := n / 2; have hn_eq : n = 2 * m + n % 2 := hmod.symm)
      · rw [h0] at hn_eq
        have hsq : n ^ 2 = 4 * m ^ 2 := by rw [hn_eq]; ring
        rw [hsq, show n - m = m by omega, sq, Nat.mul_div_right _ (by decide)]
      · rw [h1] at hn_eq
        have hsq : n ^ 2 = 4 * (m * (m + 1)) + 1 := by rw [hn_eq]; ring
        rw [hsq, show n - m = m + 1 by omega]
        omega
    calc ((n ^ 2 / 4 : ℕ) : ℝ)
        = cutWeight (graphWeightMatrix (⊤ : _root_.SimpleGraph (Fin n))) S₀ := by
          rw [hcut_card S₀, hval_S₀]
      _ ≤ (properCuts n).sup' properCuts_nonempty
            (cutWeight (graphWeightMatrix (⊤ : _root_.SimpleGraph (Fin n)))) :=
          Finset.le_sup' _ hS₀_mem

private theorem upperPairs_two : upperPairs 2 = {(0, 1)} := by decide

/-- **Theorem 4.10 (`thm:complete-graph-bound`)**: for every field `F` and every integer `n ≥ 2`,
`⌊n^2 / 4⌋ ≤ log_2 aR_F(GT_2(K_n)) ≤ n^2 / 4`. -/
theorem thm_complete_graph_bound (F : Type*) [Field F] {n : ℕ} [Fact (2 ≤ n)] :
    have : NeZero n := ⟨by have : 2 ≤ n := Fact.out; omega⟩
    ((n ^ 2 / 4 : ℕ) : ℝ) ≤
        Real.logb 2 (asymptoticRank (graphTensor F (⊤ : _root_.SimpleGraph (Fin n)) 2)) ∧
    Real.logb 2 (asymptoticRank (graphTensor F (⊤ : _root_.SimpleGraph (Fin n)) 2)) ≤
      (n : ℝ) ^ 2 / 4 := by
  have hn2 : 2 ≤ n := Fact.out
  have : NeZero n := ⟨by omega⟩
  -- Lower bound from prop_cut + graphMaxCut_completeGraph!
  have hlow : ((n ^ 2 / 4 : ℕ) : ℝ) ≤
      Real.logb 2 (asymptoticRank (graphTensor F (⊤ : _root_.SimpleGraph (Fin n)) 2)) := by
    rw [← graphMaxCut_completeGraph, ← (lem_weighted_spectral_formula F).2.1 ⊤]
    exact (prop_cut F).2.2 ⊤
  refine ⟨hlow, ?_⟩
  rcases eq_or_lt_of_le hn2 with rfl | hn3_lt
  · -- Case n = 2: GT_2(K_2) = edgeTensor F 2 0 1 2 ≤ 2, so log_2 aR ≤ 1 = 2^2 / 4!
    norm_num
    have hgt2 : graphTensor F (⊤ : _root_.SimpleGraph (Fin 2)) 2 ≤ (2 : TensorSemiring 2 F) := by
      rw [graphTensor_eq_weightedGraphTensor, weightedGraphTensor_eq_prod, upperPairs_two,
        Finset.prod_singleton]
      have hadj : (⊤ : _root_.SimpleGraph (Fin 2)).Adj 0 1 := by simp
      simp only [graphDimMatrix_apply, ifPos hadj]
      exact edgeTensor_le_natCast F 0 1 2
    obtain ⟨⟨φ, hφ⟩, _⟩ :=
      PaperLib.TensorSemiring.isGreatest_spectralPoint_eval
        (graphTensor F (⊤ : _root_.SimpleGraph (Fin 2)) 2)
    have haR_le2 : asymptoticRank (graphTensor F (⊤ : _root_.SimpleGraph (Fin 2)) 2) ≤ 2 := by
      have hφ2 : φ 2 = 2 := by
        have h2 : (2 : TensorSemiring 2 F) = 1 + 1 := one_add_one_eq_two.symm
        rw [h2, φ.map_add, φ.map_one]
        norm_num
      exact (hφ : φ _ = asymptoticRank _).symm.trans_le ((φ.apply_mono hgt2).trans_eq hφ2)
    have haR_pos : 0 < asymptoticRank (graphTensor F (⊤ : _root_.SimpleGraph (Fin 2)) 2) :=
      lt_of_lt_of_le zero_lt_one
        (PaperLib.TensorSemiring.asymptoticRank_pos_of_ne_zero
          (graphTensor_ne_zero F ⊤ Nat.one_le_ofNat))
    rw [Real.logb, div_le_one (Real.log_pos one_lt_two)]
    exact Real.log_le_log haR_pos haR_le2
  · -- Case n ≥ 3: apply lem_diagonal_growth + lem_profile_basic + lem_edge_weights!
    have : Fact (3 ≤ n) := ⟨hn3_lt⟩
    -- Show for every φ : TensorSpectrum n F, avgSpectralEdgeWeight φ ≤ n / (2 * (n - 1))!
    have ht_bound : ∀ φ : TensorSpectrum n F,
        avgSpectralEdgeWeight φ ≤ (n : ℝ) / (2 * ((n - 1 : ℕ) : ℝ)) := by
      intro φ
      obtain ⟨hpos_p, hsym_p, hnorm_p, hup_p⟩ := lem_profile_basic φ
      set t_φ := avgSpectralEdgeWeight φ
      have ht_pos : 0 < t_φ := avgSpectralEdgeWeight_pos φ
      let F_prof : (Fin (n - 1) → ℕ) → ℝ := fun a ↦
        if ha : ∀ j, 0 < a j then symmetricSpectralProfile φ a ha else 1
      have hF_pos : ∀ a, (∀ j, 0 < a j) → 0 < F_prof a := fun a ha ↦ by
        dsimp [F_prof]; rw [difPos ha]; exact hpos_p a ha
      have hF_sym : ∀ (a : Fin (n - 1) → ℕ) (σ : Equiv.Perm (Fin (n - 1))),
          (∀ j, 0 < a j) → F_prof (a ∘ σ) = F_prof a := fun a σ ha ↦ by
        dsimp [F_prof]; rw [difPos (fun j ↦ ha (σ j)), difPos ha]; exact hsym_p a ha σ
      have hF_one : F_prof (fun _ ↦ 1) = 1 := by
        dsimp [F_prof]; rw [difPos (fun _ ↦ Nat.one_pos)]
        have h1 := hnorm_p Nat.one_pos
        simpa using h1
      have hF_conc : ∀ (a : Fin (n - 1) → ℕ) (j : Fin (n - 1)),
          (∀ k, 0 < a k) → 2 ≤ a j →
          F_prof (Function.update a j (a j + 1)) + F_prof (Function.update a j (a j - 1)) ≤
            2 * F_prof a := by
        intro a j ha haj
        have ha1 : ∀ k, 0 < Function.update a j (a j + 1) k := fun k ↦ by
          by_cases hk : k = j
          · subst hk; rw [Function.update_self]; omega
          · rw [Function.update_of_ne hk]; exact ha k
        have ha2 : ∀ k, 0 < Function.update a j (a j - 1) k := fun k ↦ by
          by_cases hk : k = j
          · subst hk; rw [Function.update_self]; omega
          · rw [Function.update_of_ne hk]; exact ha k
        dsimp [F_prof]
        rw [difPos ha1, difPos ha2, difPos ha]
        exact lem_concavity φ a ha j haj
      have hF_trip : ∀ (a : Fin (n - 1) → ℕ) (j : Fin (n - 1)),
          (∀ k, 0 < a k) →
          3 * F_prof a ≤
            F_prof (Function.update a j (3 * a j + ∑ k ∈ Finset.univ.erase j, (a k - 1))) := by
        intro a j ha
        have ha3 : ∀ k, 0 < Function.update a j
            (3 * a j + ∑ k' ∈ Finset.univ.erase j, (a k' - 1)) k := fun k ↦ by
          by_cases hk : k = j
          · subst hk; rw [Function.update_self]; have := ha k; omega
          · rw [Function.update_of_ne hk]; exact ha k
        dsimp [F_prof]
        rw [difPos ha, difPos ha3]
        exact lem_tripling φ a ha j
      -- For every a ≥ 2: a ^ (2(n-1)/n) ≤ ((n - 1)(a - 1) + 1) ^ (1 / t_φ) ≤ ((n - 1) * a) ^ (1 /
      -- t_φ)!
      have hgrowth_a : ∀ a : ℕ, 2 ≤ a →
          2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ) ≤
            (1 / t_φ) * (1 + Real.log ((n - 1 : ℕ) : ℝ) / Real.log (a : ℝ)) := by
        intro a ha2
        have ha_pos : 0 < a := by omega
        have hg := lem_diagonal_growth F_prof hF_pos hF_sym hF_one hF_conc hF_trip ha_pos
        dsimp [F_prof] at hg
        rw [difPos (fun _ ↦ ha_pos)] at hg
        have hu := hup_p (fun _ ↦ a) (fun _ ↦ ha_pos)
        have hout_le : (polyMulOutDim (fun _ : Fin (n - 1) ↦ a) : ℝ) ≤
            ((n - 1 : ℕ) : ℝ) * (a : ℝ) := by
          have hnat : polyMulOutDim (fun _ : Fin (n - 1) ↦ a) ≤ (n - 1) * a := by
            rw [polyMulOutDim_eq]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            have : (n - 1) * a = (n - 1) * (a - 1) + (n - 1) := by
              conv_lhs => rw [show a = (a - 1) + 1 by omega]
              rw [mul_add, mul_one]
            omega
          exact_mod_cast hnat
        have hsand : (a : ℝ) ^ (2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ)) ≤
            (((n - 1 : ℕ) : ℝ) * (a : ℝ)) ^ (1 / t_φ) :=
          hg.trans (hu.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hout_le (by positivity)))
        have haR_gt1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha2
        have hloga_pos : 0 < Real.log (a : ℝ) := Real.log_pos haR_gt1
        have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
        have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hsand
        rw [Real.log_rpow (by linarith), Real.log_rpow (mul_pos hn1_pos (by linarith)),
          Real.log_mul hn1_pos.ne' (by linarith)] at hlog
        have hdiv := (div_le_div_iff_of_pos_right hloga_pos).mpr hlog
        have hrhs : (1 / t_φ * (Real.log ((n - 1 : ℕ) : ℝ) + Real.log (a : ℝ))) / Real.log (a : ℝ) =
            (1 / t_φ) * (1 + Real.log ((n - 1 : ℕ) : ℝ) / Real.log (a : ℝ)) := by
          field_simp [hloga_pos.ne']
          ring
        rw [mul_div_cancel_right₀ _ hloga_pos.ne', hrhs] at hdiv
        exact hdiv
      -- Take a = 2 ^ m as m → ∞: log (n - 1) / (m * log 2) → 0, giving 2(n-1)/n ≤ 1 / t_φ!
      have hlim_le : 2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 / t_φ := by
        have htend : Filter.Tendsto
            (fun m : ℕ ↦ (1 / t_φ) *
              (1 + Real.log ((n - 1 : ℕ) : ℝ) / Real.log (((2 ^ (m + 1) : ℕ) : ℝ))))
            Filter.atTop (nhds ((1 / t_φ) * (1 + 0))) := by
          refine Filter.Tendsto.const_mul _ (tendsto_const_nhds.add ?_)
          have hlog_pow : ∀ m : ℕ, Real.log (((2 ^ (m + 1) : ℕ) : ℝ)) =
              ((m + 1 : ℕ) : ℝ) * Real.log 2 := fun m ↦ by
            rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
          simp_rw [hlog_pow, div_mul_eq_div_div]
          have h1 : Filter.Tendsto
              (fun m : ℕ ↦ (Real.log ((n - 1 : ℕ) : ℝ) / Real.log 2) * (((m + 1 : ℕ) : ℝ))⁻¹)
              Filter.atTop (nhds ((Real.log ((n - 1 : ℕ) : ℝ) / Real.log 2) * 0)) :=
            tendsto_const_nhds.mul
              ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1))
          simp only [mul_zero] at h1
          refine h1.congr fun m ↦ ?_
          ring
        simp only [add_zero, mul_one] at htend
        exact ge_of_tendsto htend <| Filter.Eventually.of_forall fun m ↦
          hgrowth_a (2 ^ (m + 1)) (by
            have : 2 ^ 1 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right zero_lt_two (by omega)
            simpa using this)
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      rw [div_le_div_iff₀ hn_pos ht_pos] at hlim_le
      rw [le_div_iff₀ (by positivity)]
      linarith
    -- Now use lem_weighted_spectral_formula: log_2 aR(GT_2(K_n)) = graphExponent F ⊤ ≤ n^2 / 4!
    rw [← (lem_weighted_spectral_formula F).2.1 ⊤]
    obtain ⟨⟨φ, hφ⟩, _⟩ := isGreatest_weightedGraphExponent F
      (graphWeightMatrix (⊤ : _root_.SimpleGraph (Fin n)))
    dsimp only at hφ
    change weightedGraphExponent F (graphWeightMatrix (⊤ : _root_.SimpleGraph (Fin n))) ≤ _
    rw [← hφ]
    have hsum_K : ∑ p ∈ upperPairs n,
        graphWeightMatrix (⊤ : _root_.SimpleGraph (Fin n)) p.1 p.2 *
          spectralEdgeWeight φ p.1 p.2 =
        (Nat.choose n 2 : ℝ) * avgSpectralEdgeWeight φ := by
      have h1 : ∀ p ∈ upperPairs n,
          graphWeightMatrix (⊤ : _root_.SimpleGraph (Fin n)) p.1 p.2 *
            spectralEdgeWeight φ p.1 p.2 =
          spectralEdgeWeight φ p.1 p.2 := by
        intro p hp
        have hne : p.1 ≠ p.2 := (mem_upperPairs.mp hp).ne
        rw [graphWeightMatrix_apply_of_adj hne, one_mul]
      rw [Finset.sum_congr rfl h1, avgSpectralEdgeWeight_eq]
      have hm_ne : (Nat.choose n 2 : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : 2 ≤ n)).ne'
      field_simp [hm_ne]
    rw [hsum_K]
    have hch2 : (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) / 2 := by
      have hnat2 : n.choose 2 * 2 = n * (n - 1) :=
        Nat.choose_two_right n ▸ Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
      have hR : (n.choose 2 : ℝ) * 2 = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat2
      linarith
    have ht := ht_bound φ
    calc (Nat.choose n 2 : ℝ) * avgSpectralEdgeWeight φ
        ≤ (Nat.choose n 2 : ℝ) * ((n : ℝ) / (2 * ((n - 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)
      _ = (n : ℝ) ^ 2 / 4 := by
          rw [hch2]
          have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hn1_ne]
          ring

private theorem two_mul_card_upperPairs (N : ℕ) :
    2 * (upperPairs N).card = N * (N - 1) := by
  let L : Finset (Fin N × Fin N) := Finset.univ.filter fun p ↦ p.2 < p.1
  let D : Finset (Fin N × Fin N) := Finset.univ.filter fun p ↦ p.1 = p.2
  have hUL : L.card = (upperPairs N).card := by
    have hmap : L = (upperPairs N).map (Equiv.prodComm (Fin N) (Fin N)).toEmbedding := by
      ext ⟨a, b⟩
      simp [L, mem_upperPairs]
    rw [hmap, Finset.card_map]
  have hD : D.card = N := by
    let diagEmb : Fin N ↪ Fin N × Fin N :=
      ⟨fun i ↦ (i, i), fun _ _ h ↦ (Prod.mk.inj h).1⟩
    have hmap : D = Finset.univ.map diagEmb := by
      ext ⟨a, b⟩
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, diagEmb]
      exact ⟨fun h ↦ ⟨a, Prod.ext rfl h⟩,
        by rintro ⟨i, h⟩; exact (Prod.mk.inj h).1.symm.trans (Prod.mk.inj h).2⟩
    rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hdisj1 : Disjoint (upperPairs N) L := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact lt_asymm (mem_upperPairs.mp hp1) (Finset.mem_filter.mp hp2).2
  have hdisj2 : Disjoint (upperPairs N ∪ L) D := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have heq := (Finset.mem_filter.mp hp2).2
    rcases Finset.mem_union.mp hp1 with h1 | h2
    · exact (mem_upperPairs.mp h1).ne heq
    · exact (Finset.mem_filter.mp h2).2.ne' heq
  have hunion : (upperPairs N ∪ L) ∪ D = Finset.univ := by
    ext p
    simp only [Finset.mem_union, mem_upperPairs, L, D, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · exact .inl (.inl hlt)
    · exact .inr heq
    · exact .inl (.inr hgt)
  have htot : ((upperPairs N ∪ L) ∪ D).card = N * N := by
    rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
    hUL, hD] at htot
  rcases N with _ | k
  · omega
  · simp only [Nat.add_sub_cancel]
    have : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
    omega

private theorem sum_completeGraph_upperPairs {N : ℕ} [Fact (2 ≤ N)] :
    ∑ p ∈ upperPairs N, graphWeightMatrix (⊤ : _root_.SimpleGraph (Fin N)) p.1 p.2 =
      (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  have hN2 : 2 ≤ N := Fact.out
  have h1 : ∀ p ∈ upperPairs N,
      graphWeightMatrix (⊤ : _root_.SimpleGraph (Fin N)) p.1 p.2 = 1 := fun p hp ↦
    graphWeightMatrix_apply_of_adj (mem_upperPairs.mp hp).ne
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h2 := two_mul_card_upperPairs N
  have hR : 2 * ((upperPairs N).card : ℝ) = (N : ℝ) * ((N - 1 : ℕ) : ℝ) := by exact_mod_cast h2
  rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at hR
  linarith

/-- **Theorem 1.1 (`thm:main`)**: headline complete-graph asymptotic-rank bound
`⌊n^2 / 4⌋ ≤ log_2 aR_F(GT_2(K_n)) ≤ n^2 / 4` over every field `F` and `n ≥ 2`. -/
theorem thm_main (F : Type*) [Field F] {n : ℕ} [Fact (2 ≤ n)] :
    have : NeZero n := ⟨by have : 2 ≤ n := Fact.out; omega⟩
    ((n ^ 2 / 4 : ℕ) : ℝ) ≤
        Real.logb 2 (asymptoticRank (graphTensor F (⊤ : _root_.SimpleGraph (Fin n)) 2)) ∧
    Real.logb 2 (asymptoticRank (graphTensor F (⊤ : _root_.SimpleGraph (Fin n)) 2)) ≤
      (n : ℝ) ^ 2 / 4 :=
  thm_complete_graph_bound F

/-- **Corollary 4.11 (`cor:even-cliques`)**: exact maximum-cut equality and edge exponent for even
complete graphs `K_{2m}` (`m ≥ 1`). -/
theorem cor_even_cliques (F : Type*) [Field F] {m : ℕ} (hm : 1 ≤ m) :
    have : Fact (2 ≤ 2 * m) := ⟨by omega⟩
    have : NeZero (2 * m) := ⟨by omega⟩
    Real.logb 2 (asymptoticRank (graphTensor F (⊤ : _root_.SimpleGraph (Fin (2 * m))) 2)) =
      graphMaxCut (⊤ : _root_.SimpleGraph (Fin (2 * m))) ∧
    graphMaxCut (⊤ : _root_.SimpleGraph (Fin (2 * m))) = (m : ℝ) ^ 2 ∧
    edgeExponent F (⊤ : _root_.SimpleGraph (Fin (2 * m))) =
      (m : ℝ) / (2 * (m : ℝ) - 1) := by
  have : Fact (2 ≤ 2 * m) := ⟨by omega⟩
  have : NeZero (2 * m) := ⟨by omega⟩
  obtain ⟨hlow, hup⟩ := thm_complete_graph_bound F (n := 2 * m)
  have hdiv : (2 * m) ^ 2 / 4 = m ^ 2 := by
    have : (2 * m) ^ 2 = 4 * m ^ 2 := by ring
    rw [this, Nat.mul_div_right _ (by decide)]
  rw [hdiv, Nat.cast_pow] at hlow
  have hup' : ((2 * m : ℕ) : ℝ) ^ 2 / 4 = (m : ℝ) ^ 2 := by push_cast; ring
  rw [hup'] at hup
  have hcut : graphMaxCut (⊤ : _root_.SimpleGraph (Fin (2 * m))) = (m : ℝ) ^ 2 := by
    rw [graphMaxCut_completeGraph, hdiv, Nat.cast_pow]
  have haR : Real.logb 2
      (asymptoticRank (graphTensor F (⊤ : _root_.SimpleGraph (Fin (2 * m))) 2)) = (m : ℝ) ^ 2 :=
    le_antisymm hup hlow
  refine ⟨haR.trans hcut.symm, hcut, ?_⟩
  have hgf : weightedGraphExponent F (graphWeightMatrix (⊤ : _root_.SimpleGraph (Fin (2 * m)))) =
      (m : ℝ) ^ 2 := ((lem_weighted_spectral_formula F).2.1 ⊤).trans haR
  change weightedGraphExponent F (graphWeightMatrix (⊤ : _root_.SimpleGraph (Fin (2 * m)))) /
      (∑ p ∈ upperPairs (2 * m),
        graphWeightMatrix (⊤ : _root_.SimpleGraph (Fin (2 * m))) p.1 p.2) = _
  rw [hgf, sum_completeGraph_upperPairs]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2m1_ne : 2 * (m : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  push_cast
  field_simp [hm_ne, h2m1_ne]

/-- **Corollary 4.12 (`cor:two-thirds`)**: for every `n ≥ 5`,
`τ_F(K_n) ≤ n / (2 * (n - 1)) < 2 / 3`, and `lim_{n → ∞} τ_F(K_n) = 1 / 2`. -/
theorem cor_two_thirds (F : Type*) [Field F] :
    (∀ {n : ℕ} (hn : 5 ≤ n),
      have : Fact (2 ≤ n) := ⟨by omega⟩
      edgeExponent F (⊤ : _root_.SimpleGraph (Fin n)) ≤ (n : ℝ) / (2 * ((n : ℝ) - 1)) ∧
      (n : ℝ) / (2 * ((n : ℝ) - 1)) < 2 / 3) ∧
    Filter.Tendsto
      (fun m : ℕ ↦
        have : Fact (2 ≤ m + 2) := ⟨by omega⟩
        edgeExponent F (⊤ : _root_.SimpleGraph (Fin (m + 2))))
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
  have hsand_n : ∀ {n : ℕ} [Fact (2 ≤ n)],
      (((n ^ 2 / 4 : ℕ) : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1) / 2) ≤
        edgeExponent F (⊤ : _root_.SimpleGraph (Fin n)) ∧
      edgeExponent F (⊤ : _root_.SimpleGraph (Fin n)) ≤ (n : ℝ) / (2 * ((n : ℝ) - 1)) := by
    intro n _
    have hn2 : 2 ≤ n := Fact.out
    have : NeZero n := ⟨by omega⟩
    obtain ⟨hlow, hup⟩ := thm_complete_graph_bound F (n := n)
    have hgf : weightedGraphExponent F (graphWeightMatrix (⊤ : _root_.SimpleGraph (Fin n))) =
        Real.logb 2 (asymptoticRank (graphTensor F (⊤ : _root_.SimpleGraph (Fin n)) 2)) :=
      (lem_weighted_spectral_formula F).2.1 ⊤
    change _ ≤ weightedGraphExponent F (graphWeightMatrix (⊤ : _root_.SimpleGraph (Fin n))) /
        (∑ p ∈ upperPairs n, graphWeightMatrix (⊤ : _root_.SimpleGraph (Fin n)) p.1 p.2) ∧
      weightedGraphExponent F (graphWeightMatrix (⊤ : _root_.SimpleGraph (Fin n))) /
        (∑ p ∈ upperPairs n, graphWeightMatrix (⊤ : _root_.SimpleGraph (Fin n)) p.1 p.2) ≤ _
    rw [hgf, sum_completeGraph_upperPairs]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    refine ⟨div_le_div_of_nonneg_right hlow (by positivity), ?_⟩
    calc Real.logb 2 (asymptoticRank (graphTensor F (⊤ : _root_.SimpleGraph (Fin n)) 2)) /
          ((n : ℝ) * ((n : ℝ) - 1) / 2)
        ≤ ((n : ℝ) ^ 2 / 4) / ((n : ℝ) * ((n : ℝ) - 1) / 2) :=
          div_le_div_of_nonneg_right hup (by positivity)
      _ = (n : ℝ) / (2 * ((n : ℝ) - 1)) := by
          field_simp [hn_pos.ne', hn1_pos.ne']
          ring
  refine ⟨fun {n} hn ↦ ?_, ?_⟩
  · have : Fact (2 ≤ n) := ⟨by omega⟩
    refine ⟨hsand_n.2, ?_⟩
    have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [div_lt_iff₀ (by linarith)]
    linarith
  · -- Squeeze edgeExponent F (K_{m+2}) between 1/2 - 1/(m+2) and (m+2) / (2*(m+1)), both → 1/2!
    have hup_tend : Filter.Tendsto
        (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) / (2 * (((m + 2 : ℕ) : ℝ) - 1)))
        Filter.atTop (nhds (1 / 2 : ℝ)) := by
      have h1 : Filter.Tendsto
          (fun m : ℕ ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * (((m + 1 : ℕ) : ℝ))⁻¹)
          Filter.atTop (nhds ((1 / 2 : ℝ) + (1 / 2 : ℝ) * 0)) :=
        tendsto_const_nhds.add <| tendsto_const_nhds.mul <|
          (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
      simp only [mul_zero, add_zero] at h1
      refine h1.congr fun m ↦ ?_
      have hd1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hd2 : (2 : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) ≠ 0 := by
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        push_cast
        linarith
      rw [inv_eq_one_div, eq_div_iff hd2]
      field_simp [hd1]
      push_cast
      ring
    have hlow_tend : Filter.Tendsto
        (fun m : ℕ ↦ (1 / 2 : ℝ) - (((m + 1 : ℕ) : ℝ))⁻¹)
        Filter.atTop (nhds ((1 / 2 : ℝ) - 0)) :=
      tendsto_const_nhds.sub <|
        (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
    simp only [sub_zero] at hlow_tend
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_tend hup_tend
      (fun m ↦ ?_) (fun m ↦ by have : Fact (2 ≤ m + 2) := ⟨by omega⟩; exact hsand_n.2)
    have : Fact (2 ≤ m + 2) := ⟨by omega⟩
    refine le_trans ?_ hsand_n.1
    -- Note 4 * ((m + 2)^2 / 4) + 1 ≥ (m + 2)^2 (since x^2 % 4 ∈ {0, 1}!)
    set n := m + 2
    have h4div : n ^ 2 ≤ 4 * (n ^ 2 / 4) + 1 := by
      have hmod := Nat.div_add_mod n 2
      set q := n / 2
      have hr : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
      rcases hr with h0 | h1 <;> (have hn_eq : n = 2 * q + n % 2 := hmod.symm)
      · rw [h0] at hn_eq
        have hsq : n ^ 2 = 4 * q ^ 2 := by rw [hn_eq]; ring
        rw [hsq, Nat.mul_div_right _ (by decide)]; omega
      · rw [h1] at hn_eq
        have hsq : n ^ 2 = 4 * (q * (q + 1)) + 1 := by rw [hn_eq]; ring
        rw [hsq]; omega
    have h4div_R : (n : ℝ) ^ 2 - 1 ≤ 4 * ((n ^ 2 / 4 : ℕ) : ℝ) := by
      have hR : ((n ^ 2 : ℕ) : ℝ) ≤ 4 * ((n ^ 2 / 4 : ℕ) : ℝ) + 1 := by exact_mod_cast h4div
      push_cast at hR; linarith
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hden_eq : (n : ℝ) * ((n : ℝ) - 1) / 2 =
        ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / 2 := by
      dsimp [n]; push_cast; ring
    rw [hden_eq, le_div_iff₀ (by positivity)]
    have hn_eq_R : (n : ℝ) = ((m + 2 : ℕ) : ℝ) := rfl
    rw [hn_eq_R] at h4div_R
    have hcalc : ((1 / 2 : ℝ) - (((m + 1 : ℕ) : ℝ))⁻¹) *
        (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / 2) ≤
        (((m + 2 : ℕ) : ℝ) ^ 2 - 1) / 4 := by
      field_simp [hm1_pos.ne']
      push_cast
      nlinarith
    linarith

end Papers.arxiv_2610_34273
