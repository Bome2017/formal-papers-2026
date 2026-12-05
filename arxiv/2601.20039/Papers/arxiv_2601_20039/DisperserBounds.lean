module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vedat Levi Alev, Uriya A. First,
   "Hypergraph Samplers: Typical and Worst Case Behavior", arXiv:2601.20039,
   https://arxiv.org/abs/2601.20039. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20039.Defs

import Mathlib.Data.Fintype.BigOperators

/-!
# Disperser-to-Confiner Sparsity Lower Bounds and Probabilistic Constructions

Formalization of Appendix A (`\label{apx:dispersers}`: `\label{TH:disp_to_conf_lower_bound}`,
and `\label{RM:limit_of_rand_disp}`) from Vedat Levi Alev
and Uriya A. First, *Hypergraph Samplers: Typical and Worst Case Behavior* (`arXiv:2601.20039`),
establishing self-contained counting lower bounds and probabilistic upper bounds on the sparsity and
confinement error of `(ε, p)`-confiners without external axioms.

## Main declarations

- `isConfiner_sparsity_ge_log`, `isConfiner_error_ge_log`: explicit lower bounds
  `(1 / 216) * k⁻¹ * ε⁻¹ * log ((1 - p)⁻¹) ≤ sparsity H` and
  `(1 / 216) * k⁻¹ * (sparsity H)⁻¹ * log ((1 - p)⁻¹) ≤ ε` for `(ε, p)`-confiners with
  `1 ≤ ε * |E|`.
- `exists_isConfiner_sparsity_le`, `exists_isConfiner_error_le`: probabilistic constructions of
  `(ε, p)`-confiners on `Fin n` with average uniformity at most `k` achieving the
  Radhakrishnan–Ta-Shma sparsity and error bounds.
- `no_pos_sparsity_solution_of_lt_exp`: impossibility of solving the degree-to-uniformity linear
  constraint for positive sparsity `r > 0` when `0 < ε < exp (-(1 - p) k + 1)`.

## Source correspondence

`main.tex` (`arXiv:2601.20039`):
- `\label{TH:disp_to_conf_lower_bound}`: `isConfiner_sparsity_ge_log`, `isConfiner_error_ge_log`.
- `\label{TH:disp_to_conf_random_const}`: `exists_isConfiner_sparsity_le`,
  `exists_isConfiner_error_le`.
- `\label{RM:limit_of_rand_disp}`: `no_pos_sparsity_solution_of_lt_exp`.

## Formalization notes

Three statement discrepancies in Appendix A of `arXiv:2601.20039` are repaired here (see
`Papers/arxiv_2601_20039/README.md`):
1. In `\label{TH:disp_to_conf_lower_bound}`, the hypothesis `1 ≤ ε * |E|` is added. Without it, a
   hypergraph on `n = 12` vertices with `m = 2` disjoint `3`-edges and `p = 1 / 10` satisfies
   `⌊p n⌋ = 1 < 3`, so `confinedEdges H A = ∅` for every `1`-element subset `A`, making `H` an
   `(ε, 1 / 10)`-confiner for arbitrarily small `ε > 0` at fixed sparsity `r = 1 / 6`.
2. In `\label{TH:disp_to_conf_random_const}`(i), `1 ≤ n` and the strict bound
   `exp (-(1 - p) k + 1) < ε` are required because the denominator
   `k - (1 - p)⁻¹ (log (ε⁻¹) + 1)` vanishes at `ε = exp (-(1 - p) k + 1)` (and in the derivation of
   part (ii), the intermediate inequality reads `ε > exp (-c (1 - p) k + 1)` rather than `≤`).
3. In `\label{EQ:rk_m_ineq}` and `\label{RM:limit_of_rand_disp}`, ensuring `d / r ≤ k` from the
   degree upper bound requires `ε⁻¹ (log ((1 - p)⁻¹) + 1) + (r / (1 - p)) (log (ε⁻¹) + 1) ≤ r k`
   (matching `r ≥ r₀` in the proof) rather than the reversed `r k ≤ ...` (which holds trivially as
   `r → 0⁺`).
-/

public section

namespace Papers.arxiv_2601_20039

open scoped Finset

noncomputable section

/-! ### Section 1: Combinatorial and analytic helpers -/

section Helpers

private lemma exists_between_card_eq {α : Type*} {A U : Finset α} {m : ℕ}
    (hAU : A ⊆ U) (hAm : #A ≤ m) (hmU : m ≤ #U) :
    ∃ B : Finset α, A ⊆ B ∧ B ⊆ U ∧ #B = m := by
  classical
  have hle : m - #A ≤ #(U \ A) := by rw [Finset.card_sdiff_of_subset hAU]; omega
  obtain ⟨C, hCsub, hCcard⟩ := Finset.exists_subset_card_eq hle
  refine ⟨A ∪ C, Finset.subset_union_left,
    Finset.union_subset hAU (hCsub.trans Finset.sdiff_subset), ?_⟩
  rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right hCsub Finset.disjoint_sdiff),
    hCcard]
  omega

private lemma card_filter_le_gt_of_sum_eq {α : Type*} {S : Finset α} {f : α → ℝ} {μ c : ℝ}
    (hS : S.Nonempty) (hf : ∀ x ∈ S, 0 ≤ f x) (hμ : 0 < μ) (hc : 1 < c)
    (hsum : ∑ x ∈ S, f x = (#S : ℝ) * μ) :
    (1 - c⁻¹) * (#S : ℝ) < (#(S.filter (fun x ↦ f x ≤ c * μ)) : ℝ) := by
  have hc0 : 0 < c := by linarith
  have hSpos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  set S_le := S.filter (fun x ↦ f x ≤ c * μ)
  set S_gt := S.filter (fun x ↦ ¬ f x ≤ c * μ)
  have hpart : (#S_le : ℝ) + (#S_gt : ℝ) = (#S : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := S) (p := fun x ↦ f x ≤ c * μ)
  by_cases hgt : S_gt.Nonempty
  · have hsum_gt : (#S_gt : ℝ) * (c * μ) < (#S : ℝ) * μ := by
      calc (#S_gt : ℝ) * (c * μ) = ∑ _x ∈ S_gt, c * μ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ < ∑ x ∈ S_gt, f x :=
            Finset.sum_lt_sum_of_nonempty hgt fun x hx ↦ lt_of_not_ge (Finset.mem_filter.mp hx).2
        _ ≤ ∑ x ∈ S, f x :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x hx _ ↦ hf x hx
        _ = (#S : ℝ) * μ := hsum
    have hlt_inv : (#S_gt : ℝ) < c⁻¹ * (#S : ℝ) :=
      ((lt_div_iff₀ hc0).mpr (by nlinarith)).trans_eq (div_eq_inv_mul _ _)
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hgt
    have hgt0 : (#S_gt : ℝ) = 0 := by rw [hgt]; simp
    have hcinv0 : 0 < c⁻¹ := inv_pos.mpr hc0
    nlinarith

private lemma choose_sub_div_choose_eq_prod {m s k : ℕ} (h : s + k ≤ m) :
    ((m - k).choose s : ℝ) / (m.choose s : ℝ) =
      ∏ j ∈ Finset.range k, (((m - s - j : ℕ) : ℝ) / ((m - j : ℕ) : ℝ)) := by
  induction k with
  | zero =>
    have hmpos : (0 : ℝ) < (m.choose s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    simp [div_self hmpos.ne']
  | succ j ih =>
    rw [Finset.prod_range_succ, ← ih (by omega)]
    have hstep_nat : (m - (j + 1)).choose s * (m - j) = (m - j).choose s * (m - s - j) := by
      have h1 := Nat.choose_mul_succ_eq (m - (j + 1)) s
      rwa [show m - (j + 1) + 1 = m - j by omega, show m - j - s = m - s - j by omega] at h1
    have hstep : ((m - (j + 1)).choose s : ℝ) * ((m - j : ℕ) : ℝ) =
        ((m - j).choose s : ℝ) * ((m - s - j : ℕ) : ℝ) := by exact_mod_cast hstep_nat
    have hmj_pos : (0 : ℝ) < ((m - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hch_pos : (0 : ℝ) < ((m - j).choose s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hm_pos : (0 : ℝ) < (m.choose s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    field_simp [hmj_pos.ne', hch_pos.ne', hm_pos.ne']; linarith

private lemma choose_div_choose_le_pow {a b d : ℕ} (hab : a ≤ b) (hdb : d ≤ b) (hb : 0 < b) :
    (a.choose d : ℝ) / (b.choose d : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ d := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  induction d with
  | zero => simp
  | succ j ih =>
    rcases lt_or_ge a (j + 1) with hlt | hge
    · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_div]; positivity
    · have h1 : (a.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
          (a.choose j : ℝ) * ((a - j : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq a j
      have h2 : (b.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
          (b.choose j : ℝ) * ((b - j : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq b j
      have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hbj_pos : (0 : ℝ) < ((b - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hch_b : (0 : ℝ) < (b.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hch_b1 : (0 : ℝ) < (b.choose (j + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hdb)
      have hsplit : (a.choose (j + 1) : ℝ) / (b.choose (j + 1) : ℝ) =
          ((a.choose j : ℝ) / (b.choose j : ℝ)) * (((a - j : ℕ) : ℝ) / ((b - j : ℕ) : ℝ)) := by
        rw [div_mul_div_comm, div_eq_div_iff hch_b1.ne' (mul_pos hch_b hbj_pos).ne']
        have := congrArg₂ (· * ·) h1 h2.symm; nlinarith
      have hfac : ((a - j : ℕ) : ℝ) / ((b - j : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
        rw [div_le_div_iff₀ hbj_pos hb_pos, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        nlinarith [Nat.cast_le (α := ℝ).mpr hab, Nat.cast_nonneg (α := ℝ) j]
      rw [hsplit, pow_succ]
      exact mul_le_mul (ih (by omega)) hfac (by positivity) (by positivity)

private lemma choose_le_exp_mul_log_add_one {N t : ℕ} (ht1 : 1 ≤ t) (htN : t ≤ N) :
    (N.choose t : ℝ) ≤ Real.exp ((t : ℝ) * (Real.log ((N : ℝ) / (t : ℝ)) + 1)) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (ht1.trans htN)
  have hfac_pos : (0 : ℝ) < (t.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
  have hdesc : (t.factorial : ℝ) * (N.choose t : ℝ) ≤ (N : ℝ) ^ t := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose N t).symm.trans_le
      (Nat.descFactorial_le_pow N t)
  have hstep1 :
      (N.choose t : ℝ) ≤ ((N : ℝ) / (t : ℝ)) ^ t * ((t : ℝ) ^ t / (t.factorial : ℝ)) := by
    rw [div_pow, div_mul_div_cancel₀ (pow_ne_zero t ht_pos.ne')]
    exact (le_div_iff₀ hfac_pos).mpr (by linarith)
  have hstep2 : (t : ℝ) ^ t / (t.factorial : ℝ) ≤ Real.exp (t : ℝ) :=
    Real.pow_div_factorial_le_exp (t : ℝ) ht_pos.le t
  have hpow :
      ((N : ℝ) / (t : ℝ)) ^ t = Real.exp ((t : ℝ) * Real.log ((N : ℝ) / (t : ℝ))) := by
    rw [Real.exp_nat_mul, Real.exp_log (div_pos hN_pos ht_pos)]
  calc (N.choose t : ℝ)
      ≤ ((N : ℝ) / (t : ℝ)) ^ t * ((t : ℝ) ^ t / (t.factorial : ℝ)) := hstep1
    _ ≤ Real.exp ((t : ℝ) * Real.log ((N : ℝ) / (t : ℝ))) * Real.exp (t : ℝ) := by
        rw [← hpow]; exact mul_le_mul_of_nonneg_left hstep2 (by positivity)
    _ = Real.exp ((t : ℝ) * (Real.log ((N : ℝ) / (t : ℝ)) + 1)) := by
        rw [← Real.exp_add]; congr 1; ring

private lemma sub_floor_eq_ceil_one_sub {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    n - Nat.floor (p * (n : ℝ)) = Nat.ceil ((1 - p) * (n : ℝ)) := by
  have hle : Nat.floor (p * (n : ℝ)) ≤ n :=
    Nat.floor_le_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  refine le_antisymm (Nat.sub_le_iff_le_add.mpr ?_) ?_
  · have hlt : (n : ℝ) < (Nat.ceil ((1 - p) * (n : ℝ)) : ℝ) +
        (Nat.floor (p * (n : ℝ)) : ℝ) + 1 := by
      linarith [Nat.lt_floor_add_one (p * (n : ℝ)), Nat.le_ceil ((1 - p) * (n : ℝ))]
    have hnat : n < Nat.ceil ((1 - p) * (n : ℝ)) + Nat.floor (p * (n : ℝ)) + 1 := by
      exact_mod_cast hlt
    omega
  · rw [Nat.ceil_le, Nat.cast_sub hle]
    linarith [Nat.floor_le (mul_nonneg hp0 (Nat.cast_nonneg n))]

end Helpers

/-! ### Section 2: Sparsity and error lower bounds (`TH:disp_to_conf_lower_bound`) -/

section LowerBounds

variable {V E : Type*}

private lemma log_le_case_small_pn {H : MultiHypergraph V E} {p ε : ℝ}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty)
    (hp0 : 0 < p) (hp1 : p < 1) (hk : 1 < avgUniformity H)
    (hn4k : 4 * avgUniformity H ≤ (#H.verts : ℝ))
    (hεE : 1 ≤ ε * (#H.edges : ℝ))
    (hpn : p * (#H.verts : ℝ) < 3 * avgUniformity H) :
    Real.log ((1 - p)⁻¹) ≤ 216 * avgDegree H * ε := by
  set n : ℝ := (#H.verts : ℝ)
  set m : ℝ := (#H.edges : ℝ)
  set k : ℝ := avgUniformity H
  set d : ℝ := avgDegree H
  have hk_pos : 0 < k := by linarith
  have hn_pos : 0 < n := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hp_lt : p < 3 / 4 := by nlinarith
  have hlog : Real.log ((1 - p)⁻¹) ≤ 4 * p := by
    refine (Real.log_le_sub_one_of_pos (inv_pos.mpr h1p)).trans ?_
    rw [inv_eq_one_div, div_sub_one h1p.ne', div_le_iff₀ h1p]; nlinarith
  have hd_eq : m * k = n * d := card_edges_mul_avgUniformity_eq hV hE
  have h4p : 4 * p * n < 12 * d * ε * n := by
    calc 4 * p * n < 12 * k := by linarith
      _ ≤ 12 * k * (ε * m) := le_mul_of_one_le_right (by positivity) hεE
      _ = 12 * d * ε * n := by linear_combination 12 * ε * hd_eq
  have hp_bd : 4 * p ≤ 12 * d * ε := le_of_mul_le_mul_right h4p.le hn_pos
  linarith

private lemma log_le_case_mid_p [DecidableEq V] {H : MultiHypergraph V E} {p ε : ℝ}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty)
    (hp0 : 0 < p) (hp1 : p ≤ 35 / 36) (hk : 1 < avgUniformity H)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hconf : IsConfiner H ε p)
    (hpn : 3 * avgUniformity H ≤ p * (#H.verts : ℝ)) :
    Real.log ((1 - p)⁻¹) ≤ 216 * avgDegree H * ε := by
  classical
  set n : ℕ := #H.verts
  set m : ℕ := #H.edges
  set k : ℝ := avgUniformity H
  set d : ℝ := avgDegree H
  have hk_pos : 0 < k := by linarith
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hE)
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hV)
  set a : ℕ := Nat.floor (p * (n : ℝ))
  have ha_gt : p * (n : ℝ) - 1 < (a : ℝ) := by linarith [Nat.lt_floor_add_one (p * (n : ℝ))]
  have ha_le_n : a ≤ n := Nat.floor_le_of_le (by nlinarith)
  have ha_ge : (2 / 3 : ℝ) * (p * (n : ℝ)) ≤ (a : ℝ) := by linarith
  let E_small := H.edges.filter (fun e ↦ (#(H.inc e) : ℝ) ≤ 2 * k)
  have hE_small_gt : (m : ℝ) / 2 < (#E_small : ℝ) := by
    have hsum : ∑ e ∈ H.edges, (#(H.inc e) : ℝ) = (m : ℝ) * k := by
      have h := avgUniformity_def H
      rw [eq_div_iff hm_pos.ne'] at h; linarith
    have h := card_filter_le_gt_of_sum_eq hE (fun _ _ ↦ Nat.cast_nonneg _) hk_pos one_lt_two hsum
    linarith
  have hE_small_pos : 1 ≤ #E_small :=
    Nat.succ_le_of_lt (Nat.cast_pos.mp (by linarith : (0 : ℝ) < (#E_small : ℝ)))
  set f_ak : ℕ := Nat.floor ((a : ℝ) / (2 * k))
  have hfak_pos : 1 ≤ f_ak :=
    Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ (by positivity)]; linarith)
  set q : ℕ := min #E_small f_ak
  have hq_pos : 1 ≤ q := le_min hE_small_pos hfak_pos
  have hq_le_E : q ≤ #E_small := min_le_left _ _
  obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hq_le_E
  have hB_edges : B ⊆ H.edges := hB_sub.trans (Finset.filter_subset _ _)
  have hcov_le : #(coveredVerts H B) ≤ a := by
    have hcard_r : (#(coveredVerts H B) : ℝ) ≤ (a : ℝ) := by
      calc (#(coveredVerts H B) : ℝ)
          ≤ ∑ e ∈ B, (#(H.inc e) : ℝ) := by
            rw [coveredVerts_def]; exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ B, 2 * k := Finset.sum_le_sum fun e he ↦ (Finset.mem_filter.mp (hB_sub he)).2
        _ = (q : ℝ) * (2 * k) := by rw [Finset.sum_const, nsmul_eq_mul, hB_card]
        _ ≤ (f_ak : ℝ) * (2 * k) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) (by positivity)
        _ ≤ ((a : ℝ) / (2 * k)) * (2 * k) :=
            mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
        _ = (a : ℝ) := div_mul_cancel₀ _ (by positivity)
    exact_mod_cast hcard_r
  obtain ⟨A, hcovA, hAsub, hAcard⟩ :=
    exists_between_card_eq (coveredVerts_subset_verts H B) hcov_le ha_le_n
  have hB_conf : B ⊆ confinedEdges H A :=
    (subset_confinedEdges_coveredVerts hB_edges).trans (confinedEdges_mono H hcovA)
  have hq_le_εm : (q : ℝ) ≤ ε * (m : ℝ) := by
    have hc := hconf A hAsub hAcard
    rw [confinementProb_def, div_le_iff₀ hm_pos] at hc
    have hqc : q ≤ #(confinedEdges H A) := by rw [← hB_card]; exact Finset.card_le_card hB_conf
    exact (Nat.cast_le.mpr hqc).trans hc
  have hq_eq : q = f_ak := by
    have hlt_r : (q : ℝ) < (#E_small : ℝ) := by nlinarith
    have hlt : q < #E_small := by exact_mod_cast hlt_r
    exact min_eq_right (le_of_not_gt fun hgt ↦ hlt.ne (min_eq_left hgt.le))
  have ha_lt_4kεm : (a : ℝ) / (2 * k) < 2 * ε * (m : ℝ) := by
    have h1 : (a : ℝ) / (2 * k) < (q : ℝ) + 1 := by rw [hq_eq]; exact Nat.lt_floor_add_one _
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
    linarith
  have hd_eq : (m : ℝ) * k = (n : ℝ) * d := card_edges_mul_avgUniformity_eq hV hE
  have hp_lt_6dε : p < 6 * d * ε := by
    have h1 : p * (n : ℝ) / (3 * k) ≤ (a : ℝ) / (2 * k) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h2 : p * (n : ℝ) < 6 * ((m : ℝ) * k) * ε := by
      have := (div_lt_iff₀ (by positivity)).mp (h1.trans_lt ha_lt_4kεm); linarith
    rw [hd_eq] at h2
    exact lt_of_mul_lt_mul_right (by linarith : p * (n : ℝ) < (6 * d * ε) * (n : ℝ)) hn_pos.le
  have h1p_pos : 0 < 1 - p := by linarith
  have hlog : Real.log ((1 - p)⁻¹) ≤ 36 * p := by
    refine (Real.log_le_sub_one_of_pos (inv_pos.mpr h1p_pos)).trans ?_
    rw [inv_eq_one_div, div_sub_one h1p_pos.ne', div_le_iff₀ h1p_pos]; nlinarith
  linarith

private lemma exp_le_choose_sub_div_choose {m s D : ℕ} {ε d : ℝ}
    (hm3 : 3 ≤ m) (h3D : 3 * D ≤ m) (h2s : 2 * s ≤ m + 1)
    (hε0 : 0 < ε) (hs_le : (s : ℝ) ≤ 2 * ε * (m : ℝ)) (hD_le : (D : ℝ) ≤ (4 / 3 : ℝ) * d) :
    Real.exp (-16 * ε * d) ≤ ((m - D).choose s : ℝ) / (m.choose s : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [choose_sub_div_choose_eq_prod (by omega)]
  have hfac : ∀ j ∈ Finset.range D,
      Real.exp (-12 * ε) ≤ ((m - s - j : ℕ) : ℝ) / ((m - j : ℕ) : ℝ) := fun j hj ↦ by
    rw [Finset.mem_range] at hj
    have hmsj_ge : (m : ℝ) / 6 ≤ ((m - s - j : ℕ) : ℝ) := by
      have hr : (m : ℝ) ≤ 6 * ((m - s - j : ℕ) : ℝ) := by
        exact_mod_cast (show m ≤ 6 * (m - s - j) by omega)
      linarith
    have hmsj_pos : (0 : ℝ) < ((m - s - j : ℕ) : ℝ) := by linarith
    have hmj_eq : ((m - j : ℕ) : ℝ) = ((m - s - j : ℕ) : ℝ) + (s : ℝ) := by
      exact_mod_cast (show m - j = m - s - j + s by omega)
    have hinv_le : ((m - j : ℕ) : ℝ) / ((m - s - j : ℕ) : ℝ) ≤ Real.exp (12 * ε) := by
      have hdiv : (s : ℝ) / ((m - s - j : ℕ) : ℝ) ≤ (2 * ε * (m : ℝ)) / ((m : ℝ) / 6) :=
        div_le_div₀ (by positivity) hs_le (by positivity) hmsj_ge
      have hsimp : (2 * ε * (m : ℝ)) / ((m : ℝ) / 6) = 12 * ε := by
        field_simp [hm_pos.ne']; ring
      have h1 : ((m - j : ℕ) : ℝ) / ((m - s - j : ℕ) : ℝ) ≤ 1 + 12 * ε := by
        rw [hmj_eq, add_div, div_self hmsj_pos.ne']; linarith
      exact h1.trans (by linarith [Real.add_one_le_exp (12 * ε)])
    rw [show -12 * ε = -(12 * ε) by ring, Real.exp_neg]
    exact (inv_anti₀ (div_pos (by linarith) hmsj_pos) hinv_le).trans_eq (inv_div _ _)
  calc Real.exp (-16 * ε * d) ≤ Real.exp (-12 * ε * (D : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
    _ = ∏ _j ∈ Finset.range D, Real.exp (-12 * ε) := by
        rw [Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul]; congr 1; ring
    _ ≤ ∏ j ∈ Finset.range D, (((m - s - j : ℕ) : ℝ) / ((m - j : ℕ) : ℝ)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) hfac

private lemma log_le_case_large_p [DecidableEq V] {H : MultiHypergraph V E} {p ε : ℝ}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty)
    (hp_gt : 35 / 36 < p) (hp1 : p < 1) (hk : 1 < avgUniformity H)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hn4k : 4 * avgUniformity H ≤ (#H.verts : ℝ))
    (hn2p : 2 / (1 - p) ≤ (#H.verts : ℝ))
    (hεE : 1 ≤ ε * (#H.edges : ℝ))
    (hconf : IsConfiner H ε p) :
    Real.log ((1 - p)⁻¹) ≤ 216 * avgDegree H * ε := by
  classical
  set n : ℕ := #H.verts
  set m : ℕ := #H.edges
  set k : ℝ := avgUniformity H
  set d : ℝ := avgDegree H
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hk_pos : 0 < k := by linarith
  have hn_pos : 0 < (n : ℝ) := by linarith
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hE)
  have hm3 : 3 ≤ m := by
    have : 2 < m := by exact_mod_cast (show (2 : ℝ) < (m : ℝ) by nlinarith)
    omega
  have hd_eq : (m : ℝ) * k = (n : ℝ) * d := card_edges_mul_avgUniformity_eq hV hE
  have hd_pos : 0 < d := by nlinarith
  set K : ℕ := Nat.ceil ((1 - p) * (n : ℝ))
  have h1pn_ge2 : 2 ≤ (1 - p) * (n : ℝ) := by
    have := (div_le_iff₀ h1p).mp hn2p; linarith
  have hK_lt : (K : ℝ) < (3 / 2 : ℝ) * (1 - p) * (n : ℝ) := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (1 - p) * (n : ℝ))]
  have hK_le_n : K ≤ n := (Nat.cast_lt.mp (show (K : ℝ) < (n : ℝ) by nlinarith)).le
  have hnK_le_fl : n - K ≤ Nat.floor (p * (n : ℝ)) := by
    refine Nat.le_floor ?_
    rw [Nat.cast_sub hK_le_n]; linarith [Nat.le_ceil ((1 - p) * (n : ℝ))]
  let V' := H.verts.filter (fun v ↦ (H.degree v : ℝ) ≤ (4 / 3 : ℝ) * d)
  have hV'_gt : (n : ℝ) / 4 < (#V' : ℝ) := by
    have hsum : ∑ v ∈ H.verts, (H.degree v : ℝ) = (n : ℝ) * d := by
      have h := avgDegree_def H
      rw [eq_div_iff hn_pos.ne'] at h; linarith
    have h := card_filter_le_gt_of_sum_eq hV (fun _ _ ↦ Nat.cast_nonneg _) hd_pos
      (by norm_num : (1 : ℝ) < 4 / 3) hsum
    linarith
  set D : ℕ := Nat.floor ((4 / 3 : ℝ) * d)
  set s : ℕ := Nat.floor (ε * (m : ℝ)) + 1
  have hD_le_real : (D : ℝ) ≤ (4 / 3 : ℝ) * d := Nat.floor_le (by positivity)
  have h3D_le_m : 3 * D ≤ m := by
    have h4d : 4 * d ≤ (m : ℝ) := le_of_mul_le_mul_right (by nlinarith) hn_pos
    exact_mod_cast (show ((3 * D : ℕ) : ℝ) ≤ (m : ℝ) by push_cast; linarith)
  have h2s_le : 2 * s ≤ m + 1 := by
    have hfl_lt : (2 * Nat.floor (ε * (m : ℝ)) : ℝ) < (m : ℝ) := by
      nlinarith [Nat.floor_le (by positivity : 0 ≤ ε * (m : ℝ))]
    have hnat : 2 * Nat.floor (ε * (m : ℝ)) < m := by exact_mod_cast hfl_lt
    omega
  have hs_le_2εm : (s : ℝ) ≤ 2 * ε * (m : ℝ) := by
    push_cast [s]; linarith [Nat.floor_le (by positivity : 0 ≤ ε * (m : ℝ))]
  have hs_gt_εm : ε * (m : ℝ) < (s : ℝ) := by
    push_cast [s]; exact Nat.lt_floor_add_one _
  let Z : Finset E → Finset V := fun B ↦ H.verts.filter (fun v ↦ Disjoint (H.incEdges v) B)
  have hZ_lt : ∀ B ∈ H.edges.powersetCard s, #(Z B) < K := fun B hB ↦ by
    rw [Finset.mem_powersetCard] at hB
    have hB_conf : B ⊆ confinedEdges H (H.verts \ Z B) := fun e he ↦
      mem_confinedEdges.mpr ⟨hB.1 he, fun v hv ↦ Finset.mem_sdiff.mpr
        ⟨H.inc_subset_verts (hB.1 he) hv, fun hvZ ↦ Finset.disjoint_left.mp
          (Finset.mem_filter.mp hvZ).2 (MultiHypergraph.mem_incEdges_iff.mpr ⟨hB.1 he, hv⟩) he⟩⟩
    have hprob_gt : ε < confinementProb H (H.verts \ Z B) := by
      rw [confinementProb_def, lt_div_iff₀ hm_pos]
      exact hs_gt_εm.trans_le (Nat.cast_le.mpr (hB.2 ▸ Finset.card_le_card hB_conf))
    have hcard_gt : Nat.floor (p * (n : ℝ)) < #(H.verts \ Z B) := by
      by_contra hle; push Not at hle
      obtain ⟨A, hsubA, hAV, hAcard⟩ :=
        exists_between_card_eq Finset.sdiff_subset hle (Nat.floor_le_of_le (by nlinarith))
      linarith [(confinementProb_mono H hsubA).trans (hconf A hAV hAcard)]
    have hsdiff : #(H.verts \ Z B) = n - #(Z B) :=
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    have hZ_le_n : #(Z B) ≤ n := Finset.card_le_card (Finset.filter_subset _ _)
    omega
  have hpow_pos : (0 : ℝ) < (m.choose s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hsum_lt : ∑ B ∈ H.edges.powersetCard s, (#(Z B) : ℝ) < (m.choose s : ℝ) * (K : ℝ) := by
    have hne : (H.edges.powersetCard s).Nonempty := Finset.powersetCard_nonempty.mpr (by omega)
    calc ∑ B ∈ H.edges.powersetCard s, (#(Z B) : ℝ)
        < ∑ _B ∈ H.edges.powersetCard s, (K : ℝ) :=
          Finset.sum_lt_sum_of_nonempty hne fun B hB ↦ Nat.cast_lt.mpr (hZ_lt B hB)
      _ = (m.choose s : ℝ) * (K : ℝ) := by
          rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  have hsum_ge : (#V' : ℝ) * ((m - D).choose s : ℝ) ≤
      ∑ B ∈ H.edges.powersetCard s, (#(Z B) : ℝ) := by
    have hv_count : ∀ v ∈ V', ((m - D).choose s : ℝ) ≤
        ∑ B ∈ H.edges.powersetCard s, (if Disjoint (H.incEdges v) B then (1 : ℝ) else 0) := by
      intro v hv
      rw [Finset.sum_boole]
      have hfilt : (H.edges.powersetCard s).filter (fun B ↦ Disjoint (H.incEdges v) B) =
          (H.edges \ H.incEdges v).powersetCard s := by
        ext B
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_sdiff, disjoint_comm]
        tauto
      rw [hfilt, Finset.card_powersetCard,
        Finset.card_sdiff_of_subset (H.incEdges_subset_edges v), ← MultiHypergraph.degree_def]
      have hdeg_le : H.degree v ≤ D := Nat.le_floor (Finset.mem_filter.mp hv).2
      exact Nat.cast_le.mpr (Nat.choose_le_choose s (by omega))
    calc (#V' : ℝ) * ((m - D).choose s : ℝ)
        = ∑ _v ∈ V', ((m - D).choose s : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ V', ∑ B ∈ H.edges.powersetCard s,
            (if Disjoint (H.incEdges v) B then (1 : ℝ) else 0) := Finset.sum_le_sum hv_count
      _ = ∑ B ∈ H.edges.powersetCard s, ∑ v ∈ V',
            (if Disjoint (H.incEdges v) B then (1 : ℝ) else 0) := Finset.sum_comm
      _ ≤ ∑ B ∈ H.edges.powersetCard s, (#(Z B) : ℝ) := by
          refine Finset.sum_le_sum fun B _ ↦ ?_
          rw [Finset.sum_boole]
          exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _
            (Finset.filter_subset _ _)))
  have hratio_ge := exp_le_choose_sub_div_choose hm3 h3D_le_m h2s_le hε0 hs_le_2εm hD_le_real
  have hexp_lt : Real.exp (-16 * ε * d) < 6 * (1 - p) := by
    have h1 : ((n : ℝ) / 4) * Real.exp (-16 * ε * d) < (K : ℝ) := by
      calc ((n : ℝ) / 4) * Real.exp (-16 * ε * d)
          < (#V' : ℝ) * Real.exp (-16 * ε * d) := mul_lt_mul_of_pos_right hV'_gt (Real.exp_pos _)
        _ ≤ (#V' : ℝ) * (((m - D).choose s : ℝ) / (m.choose s : ℝ)) :=
            mul_le_mul_of_nonneg_left hratio_ge (Nat.cast_nonneg _)
        _ ≤ (∑ B ∈ H.edges.powersetCard s, (#(Z B) : ℝ)) / (m.choose s : ℝ) := by
            rw [mul_div_assoc']; exact (div_le_div_iff_of_pos_right hpow_pos).mpr hsum_ge
        _ < (K : ℝ) := (div_lt_iff₀ hpow_pos).mpr (by linarith)
    exact lt_of_mul_lt_mul_left
      (show (n : ℝ) * Real.exp (-16 * ε * d) < (n : ℝ) * (6 * (1 - p)) by linarith) hn_pos.le
  have hexp32 : Real.exp (-32 * ε * d) < 1 - p := by
    have hsq := mul_lt_mul'' hexp_lt hexp_lt (Real.exp_pos _).le (Real.exp_pos _).le
    rw [← Real.exp_add, show -16 * ε * d + -16 * ε * d = -32 * ε * d by ring] at hsq
    nlinarith
  have hinv_lt : (1 - p)⁻¹ < Real.exp (32 * ε * d) := by
    rw [show 32 * ε * d = -(-32 * ε * d) by ring, Real.exp_neg]
    exact inv_strictAnti₀ (Real.exp_pos _) hexp32
  have hlog : Real.log ((1 - p)⁻¹) < 32 * ε * d := by
    simpa using Real.log_lt_log (inv_pos.mpr h1p) hinv_lt
  nlinarith

private lemma nonempty_verts_and_edges_of_bounds {H : MultiHypergraph V E} {p ε : ℝ}
    (hk : 1 < avgUniformity H) (hε0 : 0 < ε)
    (hn : max (4 * avgUniformity H) (2 / (1 - p)) ≤ (#H.verts : ℝ))
    (hεE : 1 ≤ ε * (#H.edges : ℝ)) :
    H.verts.Nonempty ∧ H.edges.Nonempty := by
  have hn4k : 4 * avgUniformity H ≤ (#H.verts : ℝ) := (le_max_left _ _).trans hn
  exact ⟨Finset.card_pos.mp (Nat.cast_pos.mp (show (0 : ℝ) < (#H.verts : ℝ) by linarith)),
    Finset.card_pos.mp (Nat.cast_pos.mp (show (0 : ℝ) < (#H.edges : ℝ) by nlinarith))⟩

private lemma log_inv_one_sub_le_avgDegree_mul [DecidableEq V] {H : MultiHypergraph V E}
    {p ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hk : 1 < avgUniformity H)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hn : max (4 * avgUniformity H) (2 / (1 - p)) ≤ (#H.verts : ℝ))
    (hεE : 1 ≤ ε * (#H.edges : ℝ))
    (hconf : IsConfiner H ε p) :
    Real.log ((1 - p)⁻¹) ≤ 216 * avgDegree H * ε := by
  obtain ⟨hV, hE⟩ := nonempty_verts_and_edges_of_bounds hk hε0 hn hεE
  rcases lt_or_ge (p * (#H.verts : ℝ)) (3 * avgUniformity H) with hpn | hpn
  · exact log_le_case_small_pn hV hE hp0 hp1 hk ((le_max_left _ _).trans hn) hεE hpn
  · rcases le_or_gt p (35 / 36 : ℝ) with hp_mid | hp_big
    · exact log_le_case_mid_p hV hE hp0 hp_mid hk hε0 hε1 hconf hpn
    · exact log_le_case_large_p hV hE hp_big hp1 hk hε0 hε1
        ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn) hεE hconf

/-- **Disperser-to-Confiner Sparsity Lower Bound** (`TH:disp_to_conf_lower_bound`, repaired with
`1 ≤ ε * |E|`): if `H` is an `(ε, p)`-confiner with `p ∈ (0, 1)`, `ε ∈ (0, 1 / 2)`, average
uniformity `k > 1`, at least `max (4 k) (2 / (1 - p))` vertices, and `1 ≤ ε * |E|`, then
`(1 / 216) * k⁻¹ * ε⁻¹ * log ((1 - p)⁻¹) ≤ sparsity H`. -/
theorem isConfiner_sparsity_ge_log [DecidableEq V] {H : MultiHypergraph V E} {p ε : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hk : 1 < avgUniformity H)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hn : max (4 * avgUniformity H) (2 / (1 - p)) ≤ (#H.verts : ℝ))
    (hεE : 1 ≤ ε * (#H.edges : ℝ))
    (hconf : IsConfiner H ε p) :
    (1 / 216 : ℝ) * (avgUniformity H)⁻¹ * ε⁻¹ * Real.log ((1 - p)⁻¹) ≤ sparsity H := by
  obtain ⟨hV, hE⟩ := nonempty_verts_and_edges_of_bounds hk hε0 hn hεE
  have hk_pos : 0 < avgUniformity H := by linarith
  have hlog := log_inv_one_sub_le_avgDegree_mul hp0 hp1 hk hε0 hε1 hn hεE hconf
  rw [avgDegree_eq_sparsity_mul_avgUniformity hV hE] at hlog
  refine (mul_le_mul_of_nonneg_left hlog
    (by positivity : 0 ≤ (1 / 216 : ℝ) * (avgUniformity H)⁻¹ * ε⁻¹)).trans_eq ?_
  field_simp [hk_pos.ne', hε0.ne']

/-- **Disperser-to-Confiner Error Lower Bound** (`TH:disp_to_conf_lower_bound`, repaired with
`1 ≤ ε * |E|`): equivalent error formulation of `isConfiner_sparsity_ge_log`, bounding `ε` from
below by `(1 / 216) * k⁻¹ * (sparsity H)⁻¹ * log ((1 - p)⁻¹)`. -/
theorem isConfiner_error_ge_log [DecidableEq V] {H : MultiHypergraph V E} {p ε : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hk : 1 < avgUniformity H)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hn : max (4 * avgUniformity H) (2 / (1 - p)) ≤ (#H.verts : ℝ))
    (hεE : 1 ≤ ε * (#H.edges : ℝ))
    (hconf : IsConfiner H ε p) :
    (1 / 216 : ℝ) * (avgUniformity H)⁻¹ * (sparsity H)⁻¹ * Real.log ((1 - p)⁻¹) ≤ ε := by
  obtain ⟨hV, hE⟩ := nonempty_verts_and_edges_of_bounds hk hε0 hn hεE
  have hk_pos : 0 < avgUniformity H := by linarith
  have hr_pos : 0 < sparsity H := sparsity_pos hV hE
  have hlog := log_inv_one_sub_le_avgDegree_mul hp0 hp1 hk hε0 hε1 hn hεE hconf
  rw [avgDegree_eq_sparsity_mul_avgUniformity hV hE] at hlog
  refine (mul_le_mul_of_nonneg_left hlog
    (by positivity : 0 ≤ (1 / 216 : ℝ) * (avgUniformity H)⁻¹ * (sparsity H)⁻¹)).trans_eq ?_
  field_simp [hk_pos.ne', hr_pos.ne']

end LowerBounds

/-! ### Section 3: Probabilistic confiner constructions (`TH:disp_to_conf_random_const`) -/

section ProbabilisticConstructions

private def degreeSetHypergraph {n m : ℕ} (ω : Fin n → Finset (Fin m)) :
    MultiHypergraph (Fin n) (Fin m) where
  verts := Finset.univ
  edges := Finset.univ
  inc e := Finset.univ.filter (fun v ↦ e ∈ ω v)
  inc_subset_verts _ _ := Finset.filter_subset _ _
  inc_eq_empty_of_notMem _ h := (h (Finset.mem_univ _)).elim

private lemma degreeSetHypergraph_isRegular {n m d : ℕ} {ω : Fin n → Finset (Fin m)}
    (hω : ∀ v, #(ω v) = d) :
    (degreeSetHypergraph ω).IsRegular d := by
  intro v _
  have heq : (degreeSetHypergraph ω).incEdges v = ω v := by
    ext e; simp [degreeSetHypergraph, MultiHypergraph.mem_incEdges_iff]
  rw [MultiHypergraph.degree_def, heq, hω v]

private lemma subset_confinedEdges_degreeSetHypergraph_iff {n m : ℕ}
    (ω : Fin n → Finset (Fin m)) (A : Finset (Fin n)) (B : Finset (Fin m)) :
    B ⊆ confinedEdges (degreeSetHypergraph ω) A ↔
      ∀ v : Fin n, v ∉ A → ω v ⊆ Finset.univ \ B := by
  simp only [Finset.subset_iff, mem_confinedEdges, degreeSetHypergraph, Finset.mem_univ,
    true_and, Finset.mem_filter, Finset.mem_sdiff]
  constructor
  · intro h v hvA e heω heB
    exact hvA (h heB heω)
  · intro h e heB v hvω
    by_contra hvA
    exact h v hvA hvω heB

private lemma card_bad_piFinset_div_le_exp {n m d a K s : ℕ}
    (hm : 1 ≤ m) (hdm : d ≤ m) (hsm : s ≤ m) (ha_eq : n - a = K) (ha_le : a ≤ n)
    {A : Finset (Fin n)} (hA : A ∈ (Finset.univ : Finset (Fin n)).powersetCard a)
    {B : Finset (Fin m)} (hB : B ∈ (Finset.univ : Finset (Fin m)).powersetCard s) :
    let Ω_set := Fintype.piFinset (fun _ : Fin n ↦ (Finset.univ : Finset (Fin m)).powersetCard d)
    (#(Ω_set.filter (fun ω ↦ B ⊆ confinedEdges (degreeSetHypergraph ω) A)) : ℝ) / (#Ω_set : ℝ) ≤
      Real.exp (-((s : ℝ) / (m : ℝ)) * (d : ℝ) * (K : ℝ)) := by
  intro Ω_set
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hch_pos : (0 : ℝ) < (m.choose d : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hdm)
  let S_d : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard d
  have hS_d_card : #S_d = m.choose d := by simp [S_d]
  have hΩ_card : (#Ω_set : ℝ) = ((m.choose d : ℝ)) ^ n := by
    rw [Fintype.card_piFinset_const, hS_d_card]; norm_cast
  rw [Finset.mem_powersetCard] at hA hB
  have hpi_eq : Ω_set.filter (fun ω ↦ B ⊆ confinedEdges (degreeSetHypergraph ω) A) =
      Fintype.piFinset
        (fun v : Fin n ↦ if v ∈ A then S_d else (Finset.univ \ B).powersetCard d) := by
    ext ω
    simp only [Ω_set, Finset.mem_filter, Fintype.mem_piFinset, S_d,
      subset_confinedEdges_degreeSetHypergraph_iff, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    refine ⟨fun ⟨h1, h2⟩ v ↦ ?_, fun h ↦ ⟨fun v ↦ ?_, fun v hvA ↦ ?_⟩⟩
    · by_cases hv : v ∈ A <;> simp [hv, h1 v, h2 v]
    · have hv' := h v
      by_cases hv : v ∈ A
      · simpa [hv] using hv'
      · simp only [hv, ↓reduceIte, Finset.mem_powersetCard] at hv'; exact hv'.2
    · have hv' := h v
      simp only [hvA, ↓reduceIte, Finset.mem_powersetCard] at hv'; exact hv'.1
  have hcard_eq : #(Ω_set.filter (fun ω ↦ B ⊆ confinedEdges (degreeSetHypergraph ω) A)) =
      (m.choose d) ^ a * ((m - s).choose d) ^ K := by
    rw [hpi_eq, Fintype.card_piFinset]
    have hprod : (∏ v : Fin n, #(if v ∈ A then S_d else (Finset.univ \ B).powersetCard d)) =
        ∏ v : Fin n, (if v ∈ A then m.choose d else (m - s).choose d) := by
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      by_cases hv : v ∈ A <;> simp [hv, hS_d_card, Finset.card_sdiff_of_subset hB.1, hB.2]
    rw [hprod, Finset.prod_ite, Finset.prod_const, Finset.prod_const,
      show (Finset.univ.filter (fun v : Fin n ↦ v ∈ A)) = A by ext v; simp,
      show (Finset.univ.filter (fun v : Fin n ↦ v ∉ A)) = Finset.univ \ A by
        ext v; simp [Finset.mem_sdiff],
      Finset.card_sdiff_of_subset hA.1, Finset.card_fin, hA.2, ha_eq]
  have hratio :
      (#(Ω_set.filter (fun ω ↦ B ⊆ confinedEdges (degreeSetHypergraph ω) A)) : ℝ) / (#Ω_set : ℝ) =
        (((m - s).choose d : ℝ) / (m.choose d : ℝ)) ^ K := by
    rw [hcard_eq, hΩ_card, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      show n = a + K by omega, pow_add,
      mul_div_mul_left _ _ (pow_ne_zero a hch_pos.ne'), div_pow]
  rw [hratio]
  have hstep1 : ((m - s).choose d : ℝ) / (m.choose d : ℝ) ≤
      Real.exp (-((s : ℝ) / (m : ℝ)) * (d : ℝ)) := by
    calc ((m - s).choose d : ℝ) / (m.choose d : ℝ)
        ≤ (((m - s : ℕ) : ℝ) / (m : ℝ)) ^ d := choose_div_choose_le_pow (by omega) hdm hm
      _ = (1 - (s : ℝ) / (m : ℝ)) ^ d := by
          rw [Nat.cast_sub hsm, sub_div, div_self hm_pos.ne']
      _ ≤ (Real.exp (-((s : ℝ) / (m : ℝ)))) ^ d := by
          refine pow_le_pow_left₀ ?_
            (by linarith [Real.add_one_le_exp (-((s : ℝ) / (m : ℝ)))]) d
          rw [sub_nonneg, div_le_one hm_pos]; exact_mod_cast hsm
      _ = Real.exp (-((s : ℝ) / (m : ℝ)) * (d : ℝ)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  exact (pow_le_pow_left₀ (by positivity) hstep1 K).trans_eq
    (by rw [← Real.exp_nat_mul]; congr 1; ring)

private lemma exists_regular_isConfiner_of_le {n m d : ℕ} {p ε : ℝ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hdm : d ≤ m)
    (hp0 : 0 < p) (hp1 : p < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hd_ge : ε⁻¹ * (Real.log ((n : ℝ) / (Nat.ceil ((1 - p) * (n : ℝ)) : ℝ)) + 1) +
        ((m : ℝ) / (Nat.ceil ((1 - p) * (n : ℝ)) : ℝ)) * (Real.log (ε⁻¹) + 1) ≤ (d : ℝ)) :
    ∃ H : MultiHypergraph (Fin n) (Fin m),
      H.verts = Finset.univ ∧ H.edges = Finset.univ ∧
      H.IsRegular d ∧ IsConfiner H ε p := by
  classical
  set a : ℕ := Nat.floor (p * (n : ℝ))
  set K : ℕ := Nat.ceil ((1 - p) * (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hK1 : 1 ≤ K := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (mul_pos h1p hn_pos))
  have hK_le_n : K ≤ n := Nat.ceil_le.mpr (by nlinarith)
  have ha_eq : n - a = K := sub_floor_eq_ceil_one_sub hp0.le hp1.le
  have ha_le_n : a ≤ n := Nat.floor_le_of_le (by nlinarith)
  set s : ℕ := Nat.floor (ε * (m : ℝ)) + 1
  have hs1 : 1 ≤ s := Nat.le_add_left 1 _
  have hsm : s ≤ m := by
    have hfl_lt : Nat.floor (ε * (m : ℝ)) < m := by
      by_contra hge; push Not at hge
      have hmr : (m : ℝ) ≤ (Nat.floor (ε * (m : ℝ)) : ℝ) := Nat.cast_le.mpr hge
      nlinarith [Nat.floor_le (by positivity : 0 ≤ ε * (m : ℝ))]
    omega
  have hs_gt : ε * (m : ℝ) < (s : ℝ) := by push_cast [s]; exact Nat.lt_floor_add_one _
  let S_d : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard d
  let Ω_set : Finset (Fin n → Finset (Fin m)) := Fintype.piFinset (fun _ : Fin n ↦ S_d)
  have hΩ_pos : (0 : ℝ) < (#Ω_set : ℝ) := by
    have hch : 0 < m.choose d := Nat.choose_pos hdm
    rw [Fintype.card_piFinset_const]; simp only [S_d, Finset.card_powersetCard, Finset.card_fin]
    exact_mod_cast pow_pos hch n
  let 𝒜 : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard a
  let ℬ : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard s
  let badPair : Finset (Fin n) × Finset (Fin m) → Finset (Fin n → Finset (Fin m)) :=
    fun q ↦ Ω_set.filter (fun ω ↦ q.2 ⊆ confinedEdges (degreeSetHypergraph ω) q.1)
  have hbad_card : ∀ A ∈ 𝒜, ∀ B ∈ ℬ,
      (#(badPair (A, B)) : ℝ) / (#Ω_set : ℝ) ≤
        Real.exp (-((s : ℝ) / (m : ℝ)) * (d : ℝ) * (K : ℝ)) :=
    fun _ hA _ hB ↦ card_bad_piFinset_div_le_exp hm hdm hsm ha_eq ha_le_n hA hB
  have hsum_lt_one : (∑ p ∈ 𝒜 ×ˢ ℬ, (#(badPair p) : ℝ)) / (#Ω_set : ℝ) < 1 := by
    rw [Finset.sum_div, Finset.sum_product]
    have h𝒜_le : (#𝒜 : ℝ) ≤ Real.exp ((K : ℝ) * (Real.log ((n : ℝ) / (K : ℝ)) + 1)) := by
      have hsymm : #𝒜 = n.choose K := by
        rw [Finset.card_powersetCard, Finset.card_fin, show a = n - K by omega]
        exact Nat.choose_symm hK_le_n
      rw [hsymm]; exact choose_le_exp_mul_log_add_one hK1 hK_le_n
    have hℬ_le : (#ℬ : ℝ) ≤ Real.exp ((s : ℝ) * (Real.log ((m : ℝ) / (s : ℝ)) + 1)) := by
      rw [Finset.card_powersetCard, Finset.card_fin]
      exact choose_le_exp_mul_log_add_one hs1 hsm
    have hprod_le : ∑ A ∈ 𝒜, ∑ B ∈ ℬ, (#(badPair (A, B)) : ℝ) / (#Ω_set : ℝ) ≤
        Real.exp ((K : ℝ) * (Real.log ((n : ℝ) / (K : ℝ)) + 1) +
          (s : ℝ) * (Real.log ((m : ℝ) / (s : ℝ)) + 1) -
          ((s : ℝ) / (m : ℝ)) * (d : ℝ) * (K : ℝ)) := by
      calc ∑ A ∈ 𝒜, ∑ B ∈ ℬ, (#(badPair (A, B)) : ℝ) / (#Ω_set : ℝ)
          ≤ ∑ _A ∈ 𝒜, ∑ _B ∈ ℬ, Real.exp (-((s : ℝ) / (m : ℝ)) * (d : ℝ) * (K : ℝ)) :=
            Finset.sum_le_sum fun A hA ↦ Finset.sum_le_sum fun B hB ↦ hbad_card A hA B hB
        _ = (#𝒜 : ℝ) * (#ℬ : ℝ) * Real.exp (-((s : ℝ) / (m : ℝ)) * (d : ℝ) * (K : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ Real.exp ((K : ℝ) * (Real.log ((n : ℝ) / (K : ℝ)) + 1)) *
              Real.exp ((s : ℝ) * (Real.log ((m : ℝ) / (s : ℝ)) + 1)) *
              Real.exp (-((s : ℝ) / (m : ℝ)) * (d : ℝ) * (K : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul h𝒜_le hℬ_le (Nat.cast_nonneg _) (Real.exp_pos _).le)
              (Real.exp_pos _).le
        _ = Real.exp ((K : ℝ) * (Real.log ((n : ℝ) / (K : ℝ)) + 1) +
              (s : ℝ) * (Real.log ((m : ℝ) / (s : ℝ)) + 1) -
              ((s : ℝ) / (m : ℝ)) * (d : ℝ) * (K : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    refine hprod_le.trans_lt (Real.exp_lt_one_iff.mpr ?_)
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
    have hsdK : ((s : ℝ) / (ε * (m : ℝ))) * ((K : ℝ) * (Real.log ((n : ℝ) / (K : ℝ)) + 1)) +
        (s : ℝ) * (Real.log (ε⁻¹) + 1) ≤ ((s : ℝ) / (m : ℝ)) * (d : ℝ) * (K : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hd_ge
        (by positivity : 0 ≤ ((s : ℝ) / (m : ℝ)) * (K : ℝ))
      refine (le_of_eq ?_).trans (hmul.trans_eq (by ring))
      field_simp [hm_pos.ne', hK_pos.ne', hε0.ne']
    have hterm1 : (K : ℝ) * (Real.log ((n : ℝ) / (K : ℝ)) + 1) <
        ((s : ℝ) / (ε * (m : ℝ))) * ((K : ℝ) * (Real.log ((n : ℝ) / (K : ℝ)) + 1)) := by
      have hlog_nn : 0 ≤ Real.log ((n : ℝ) / (K : ℝ)) :=
        Real.log_nonneg ((one_le_div hK_pos).mpr (Nat.cast_le.mpr hK_le_n))
      exact lt_mul_of_one_lt_left (by positivity) ((one_lt_div (mul_pos hε0 hm_pos)).mpr hs_gt)
    have hterm2 : (s : ℝ) * (Real.log ((m : ℝ) / (s : ℝ)) + 1) <
        (s : ℝ) * (Real.log (ε⁻¹) + 1) := by
      have hms_lt : (m : ℝ) / (s : ℝ) < ε⁻¹ := by
        rw [div_lt_iff₀ hs_pos, inv_mul_eq_div, lt_div_iff₀ hε0]; linarith
      have hlog_lt := Real.log_lt_log (div_pos hm_pos hs_pos) hms_lt
      exact mul_lt_mul_of_pos_left (by linarith) hs_pos
    linarith
  have hexists : ∃ ω ∈ Ω_set, ∀ A ∈ 𝒜, ∀ B ∈ ℬ,
      ¬ (B ⊆ confinedEdges (degreeSetHypergraph ω) A) := by
    by_contra hall; push Not at hall
    have hsub : Ω_set ⊆ (𝒜 ×ˢ ℬ).biUnion badPair := fun ω hω ↦ by
      obtain ⟨A, hA, B, hB, hAB⟩ := hall ω hω
      exact Finset.mem_biUnion.mpr ⟨(A, B), Finset.mem_product.mpr ⟨hA, hB⟩,
        Finset.mem_filter.mpr ⟨hω, hAB⟩⟩
    have hle_r : (#Ω_set : ℝ) ≤ ∑ p ∈ 𝒜 ×ˢ ℬ, (#(badPair p) : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    linarith [(div_lt_one hΩ_pos).mp hsum_lt_one]
  obtain ⟨ω, hω, hgood⟩ := hexists
  have hω_card : ∀ v, #(ω v) = d := fun v ↦
    (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hω v)).2
  refine ⟨degreeSetHypergraph ω, rfl, rfl, degreeSetHypergraph_isRegular hω_card, ?_⟩
  intro A _ hAcard
  have hA_mem : A ∈ 𝒜 := Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, by simpa [degreeSetHypergraph, a] using hAcard⟩
  have hconf_lt : #(confinedEdges (degreeSetHypergraph ω) A) < s := by
    by_contra hge; push Not at hge
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hge
    exact hgood A hA_mem B (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hBcard⟩) hBsub
  have hconf_le : (#(confinedEdges (degreeSetHypergraph ω) A) : ℝ) ≤ ε * (m : ℝ) :=
    (Nat.cast_le.mpr (show #(confinedEdges (degreeSetHypergraph ω) A) ≤ Nat.floor (ε * (m : ℝ))
      by omega)).trans (Nat.floor_le (by positivity))
  rw [confinementProb_def]
  simpa [degreeSetHypergraph] using (div_le_iff₀ hm_pos).mpr hconf_le

/-- **Probabilistic Confiner Construction — Sparsity Bound** (`TH:disp_to_conf_random_const`(i),
repaired with `1 ≤ n` and strict `exp (-(1 - p) k + 1) < ε`): for every `n ≥ 1`, `p ∈ (0, 1)`,
`k > 1`, and `ε > exp (-(1 - p) k + 1)`, there exists a nonempty multi-hypergraph on `Fin n` with
`verts = univ`, average uniformity at most `k`, `(ε, p)`-confinement, and sparsity at most
`(ε⁻¹ * (log ((1 - p)⁻¹) + 1) + 1) / (k - (1 - p)⁻¹ * (log (ε⁻¹) + 1)) + 1 / n`. -/
theorem exists_isConfiner_sparsity_le {n : ℕ} {p k ε : ℝ}
    (hn : 1 ≤ n) (hp0 : 0 < p) (hp1 : p < 1) (hk : 1 < k)
    (hε : Real.exp (-(1 - p) * k + 1) < ε) :
    ∃ (m : ℕ) (H : MultiHypergraph (Fin n) (Fin m)),
      H.verts = Finset.univ ∧
      H.edges = Finset.univ ∧
      H.edges.Nonempty ∧
      IsConfiner H ε p ∧
      avgUniformity H ≤ k ∧
      sparsity H ≤
        (ε⁻¹ * (Real.log ((1 - p)⁻¹) + 1) + 1) /
          (k - (1 - p)⁻¹ * (Real.log (ε⁻¹) + 1)) + 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hk_pos : 0 < k := by linarith
  have hε_pos : 0 < ε := (Real.exp_pos _).trans hε
  have hlog_1p : 0 < Real.log ((1 - p)⁻¹) := Real.log_pos ((one_lt_inv₀ h1p).mpr (by linarith))
  set num : ℝ := ε⁻¹ * (Real.log ((1 - p)⁻¹) + 1) + 1
  set den : ℝ := k - (1 - p)⁻¹ * (Real.log (ε⁻¹) + 1)
  have hnum_pos : 0 < num := by positivity
  have hden_pos : 0 < den := by
    have hinv_lt : ε⁻¹ < Real.exp ((1 - p) * k - 1) := by
      rw [show (1 - p) * k - 1 = -(-(1 - p) * k + 1) by ring, Real.exp_neg]
      exact inv_strictAnti₀ (Real.exp_pos _) hε
    have hlog_lt : Real.log (ε⁻¹) + 1 < (1 - p) * k := by
      have := Real.log_lt_log (inv_pos.mpr hε_pos) hinv_lt
      rw [Real.log_exp] at this; linarith
    have hmul := mul_lt_mul_of_pos_left hlog_lt (inv_pos.mpr h1p)
    rw [inv_mul_cancel_left₀ h1p.ne'] at hmul; linarith
  set r₀ : ℝ := num / den
  have hr₀_pos : 0 < r₀ := div_pos hnum_pos hden_pos
  rcases le_or_gt 1 ε with hε_ge1 | hε_lt1
  · let H₀ : MultiHypergraph (Fin n) (Fin 1) :=
      ⟨Finset.univ, Finset.univ, fun _ ↦ ∅, fun _ _ ↦ Finset.empty_subset _, fun _ _ ↦ rfl⟩
    refine ⟨1, H₀, rfl, rfl, ⟨0, Finset.mem_univ 0⟩,
      fun A _ _ ↦ (confinementProb_le_one H₀ A).trans hε_ge1, ?_, ?_⟩
    · simp [H₀, avgUniformity_def, hk_pos.le]
    · simp only [H₀, sparsity_def, Finset.card_univ, Fintype.card_fin, Nat.cast_one]; linarith
  · set m : ℕ := Nat.ceil (r₀ * (n : ℝ))
    have hm1 : 1 ≤ m := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (mul_pos hr₀_pos hn_pos))
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have he_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm1⟩, Finset.mem_univ _⟩
    have hv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    set r : ℝ := (m : ℝ) / (n : ℝ)
    have hr_pos : 0 < r := div_pos hm_pos hn_pos
    have hr_ge : r₀ ≤ r := (le_div_iff₀ hn_pos).mpr (Nat.le_ceil _)
    have hr_le : r ≤ r₀ + 1 / (n : ℝ) := by
      have hceil := (Nat.ceil_lt_add_one (mul_nonneg hr₀_pos.le hn_pos.le)).le
      exact (div_le_div_of_nonneg_right hceil hn_pos.le).trans_eq
        (by rw [add_div, mul_div_cancel_right₀ _ hn_pos.ne'])
    set K : ℕ := Nat.ceil ((1 - p) * (n : ℝ))
    have hK1 : 1 ≤ K := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (mul_pos h1p hn_pos))
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
    have hK_ge : (1 - p) * (n : ℝ) ≤ (K : ℝ) := Nat.le_ceil _
    set d_real : ℝ :=
      ε⁻¹ * (Real.log ((n : ℝ) / (K : ℝ)) + 1) + ((m : ℝ) / (K : ℝ)) * (Real.log (ε⁻¹) + 1)
    set d : ℕ := Nat.ceil d_real
    have hlog_ε_pos : 0 < Real.log (ε⁻¹) := Real.log_pos ((one_lt_inv₀ hε_pos).mpr hε_lt1)
    have hK_le_n : K ≤ n := Nat.ceil_le.mpr (by nlinarith)
    have hd_real_pos : 0 < d_real := by
      have hlog_nK : 0 ≤ Real.log ((n : ℝ) / (K : ℝ)) :=
        Real.log_nonneg ((one_le_div hK_pos).mpr (Nat.cast_le.mpr hK_le_n))
      positivity
    have hd_le_rk : (d : ℝ) ≤ r * k := by
      have hnK_le : (n : ℝ) / (K : ℝ) ≤ (1 - p)⁻¹ :=
        (div_le_div_of_nonneg_left hn_pos.le (mul_pos h1p hn_pos) hK_ge).trans_eq
          (by field_simp [hn_pos.ne', h1p.ne'])
      have hmK_le : (m : ℝ) / (K : ℝ) ≤ r / (1 - p) :=
        (div_le_div_of_nonneg_left hm_pos.le (mul_pos h1p hn_pos) hK_ge).trans_eq
          (by simp [r, div_div, mul_comm])
      have hdr_le : d_real ≤
          ε⁻¹ * (Real.log ((1 - p)⁻¹) + 1) + (r / (1 - p)) * (Real.log (ε⁻¹) + 1) :=
        add_le_add (mul_le_mul_of_nonneg_left
          (add_le_add_left (Real.log_le_log (div_pos hn_pos hK_pos) hnK_le) 1)
          (inv_nonneg.mpr hε_pos.le)) (mul_le_mul_of_nonneg_right hmK_le (by linarith))
      have hceil_lt := Nat.ceil_lt_add_one hd_real_pos.le
      have hrk_ge : num ≤ r * den := (div_le_iff₀ hden_pos).mp hr_ge
      have hexpand : r * den = r * k - (r / (1 - p)) * (Real.log (ε⁻¹) + 1) := by
        simp only [den]; ring
      linarith
    rcases lt_or_ge m d with hmd | hdm
    · have hn_lt_k : (n : ℝ) ≤ k := by
        have hmr : (m : ℝ) ≤ ((m : ℝ) / (n : ℝ)) * k :=
          (Nat.cast_le.mpr hmd.le).trans hd_le_rk
        have hmn := mul_le_mul_of_nonneg_right hmr hn_pos.le
        rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hn_pos.ne'] at hmn
        exact le_of_mul_le_mul_left hmn hm_pos
      let Hc : MultiHypergraph (Fin n) (Fin m) :=
        ⟨Finset.univ, Finset.univ, fun _ ↦ Finset.univ, fun _ _ ↦ Finset.Subset.rfl,
          fun _ h ↦ (h (Finset.mem_univ _)).elim⟩
      refine ⟨m, Hc, rfl, rfl, he_ne, ?_, ?_, by simpa [Hc, sparsity_def, r] using hr_le⟩
      · intro A _ hAcard
        have ha_lt_n : #A < n := by
          have ha_eq := sub_floor_eq_ceil_one_sub (n := n) hp0.le hp1.le
          have hfl : #A = Nat.floor (p * (n : ℝ)) := by simpa [Hc] using hAcard
          omega
        have hemp : confinedEdges Hc A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun _ he ↦ by
          have := Finset.card_le_card (mem_confinedEdges.mp he).2
          simp only [Hc, Finset.card_univ, Fintype.card_fin] at this; omega
        rw [confinementProb_def, hemp, Finset.card_empty, Nat.cast_zero, zero_div]
        exact hε_pos.le
      · rw [avgUniformity_of_isUniform (k := n) he_ne (fun _ _ ↦ by simp [Hc])]; exact hn_lt_k
    · obtain ⟨H, hV, hE, hreg, hconf⟩ := exists_regular_isConfiner_of_le hn hm1 hdm
        hp0 hp1 hε_pos hε_lt1 (Nat.le_ceil d_real)
      have hH_V : H.verts.Nonempty := hV ▸ hv_ne
      have hH_E : H.edges.Nonempty := hE ▸ he_ne
      have hsp : sparsity H = r := by simp [sparsity_def, hV, hE, r]
      refine ⟨m, H, hV, hE, hH_E, hconf, ?_, hsp ▸ hr_le⟩
      have hdeg := avgDegree_of_isRegular hH_V hreg
      rw [avgDegree_eq_sparsity_mul_avgUniformity hH_V hH_E, hsp] at hdeg
      exact le_of_mul_le_mul_left (hdeg ▸ hd_le_rk) hr_pos

/-- **Probabilistic Confiner Construction — Error Bound** (`TH:disp_to_conf_random_const`(ii)):
for `c ∈ (0, 1)`, `n ≥ 1`, `p ∈ (0, 1)`, `k > 1`, and sparsity budget `r` satisfying
`1 / ((1 - c) k) + 1 / n < r` and
`r ≤ (1 / ((1 - c) k)) * (exp (c (1 - p) k - 1) * (log ((1 - p)⁻¹) + 1) + 1)`,
there exists a nonempty multi-hypergraph on `Fin n` with `verts = univ`, average uniformity at most
`k`, sparsity at most `r`, and `(ε, p)`-confinement for
`ε = (log ((1 - p)⁻¹) + 1) / ((1 - c) k (r - 1 / n) - 1)`. -/
theorem exists_isConfiner_error_le {n : ℕ} {c p k r : ℝ}
    (hn : 1 ≤ n) (hc0 : 0 < c) (hc1 : c < 1) (hp0 : 0 < p) (hp1 : p < 1) (hk : 1 < k)
    (hr_lb : 1 / ((1 - c) * k) + 1 / (n : ℝ) < r)
    (hr_ub : r ≤ (1 / ((1 - c) * k)) *
      (Real.exp (c * (1 - p) * k - 1) * (Real.log ((1 - p)⁻¹) + 1) + 1)) :
    ∃ (m : ℕ) (H : MultiHypergraph (Fin n) (Fin m)),
      H.verts = Finset.univ ∧
      H.edges = Finset.univ ∧
      H.edges.Nonempty ∧
      IsConfiner H ((Real.log ((1 - p)⁻¹) + 1) / ((1 - c) * k * (r - 1 / (n : ℝ)) - 1)) p ∧
      avgUniformity H ≤ k ∧
      sparsity H ≤ r := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hk_pos : 0 < k := by linarith
  have h1ck : 0 < (1 - c) * k := mul_pos h1c hk_pos
  have hlog_pos : 0 < Real.log ((1 - p)⁻¹) := Real.log_pos ((one_lt_inv₀ h1p).mpr (by linarith))
  set L : ℝ := Real.log ((1 - p)⁻¹) + 1
  have hL_pos : 0 < L := by linarith
  set den₂ : ℝ := (1 - c) * k * (r - 1 / (n : ℝ)) - 1
  have hden₂_pos : 0 < den₂ := by
    have h2 := (div_lt_iff₀ h1ck).mp (show 1 / ((1 - c) * k) < r - 1 / (n : ℝ) by linarith)
    linarith
  set ε : ℝ := L / den₂
  have hε_pos : 0 < ε := div_pos hL_pos hden₂_pos
  have hε_gt_c : Real.exp (-c * (1 - p) * k + 1) < ε := by
    have h1n_pos : 0 < 1 / (n : ℝ) := div_pos one_pos hn_pos
    have hr_mul : (1 - c) * k * r ≤ Real.exp (c * (1 - p) * k - 1) * L + 1 := by
      have := mul_le_mul_of_nonneg_left hr_ub h1ck.le
      rwa [← mul_assoc, mul_one_div_cancel h1ck.ne', one_mul] at this
    have hden_lt : den₂ < Real.exp (c * (1 - p) * k - 1) * L := by
      have := mul_lt_mul_of_pos_left (show r - 1 / (n : ℝ) < r by linarith) h1ck; linarith
    have hdiv := div_lt_div_of_pos_left hL_pos hden₂_pos hden_lt
    have hsimp : L / (Real.exp (c * (1 - p) * k - 1) * L) = Real.exp (-c * (1 - p) * k + 1) := by
      rw [div_mul_cancel_right₀ hL_pos.ne', ← Real.exp_neg]; congr 1; ring
    rwa [hsimp] at hdiv
  have hε_gt : Real.exp (-(1 - p) * k + 1) < ε :=
    (Real.exp_lt_exp.mpr (by nlinarith [mul_lt_mul_of_pos_right hc1 (mul_pos h1p hk_pos)])).trans
      hε_gt_c
  obtain ⟨m, H, hV, hE, hne, hconf, hunif, hsp⟩ :=
    exists_isConfiner_sparsity_le hn hp0 hp1 hk hε_gt
  refine ⟨m, H, hV, hE, hne, hconf, hunif, hsp.trans ?_⟩
  have hnum_eq : ε⁻¹ * L + 1 = (1 - c) * k * (r - 1 / (n : ℝ)) := by
    have : ε⁻¹ * L = den₂ := by simp only [ε, inv_div]; exact div_mul_cancel₀ _ hL_pos.ne'
    linarith
  have hden_gt : (1 - c) * k < k - (1 - p)⁻¹ * (Real.log (ε⁻¹) + 1) := by
    have hinv_lt : ε⁻¹ < Real.exp (c * (1 - p) * k - 1) := by
      rw [show c * (1 - p) * k - 1 = -(-c * (1 - p) * k + 1) by ring, Real.exp_neg]
      exact inv_strictAnti₀ (Real.exp_pos _) hε_gt_c
    have hlog_lt : Real.log (ε⁻¹) + 1 < c * (1 - p) * k := by
      have := Real.log_lt_log (inv_pos.mpr hε_pos) hinv_lt; rw [Real.log_exp] at this; linarith
    have hmul := mul_lt_mul_of_pos_left hlog_lt (inv_pos.mpr h1p)
    have hcancel : (1 - p)⁻¹ * (c * (1 - p) * k) = c * k := by field_simp [h1p.ne']
    linarith
  have hnum_pos : 0 < (1 - c) * k * (r - 1 / (n : ℝ)) := by linarith
  have hfrac_le :
      (ε⁻¹ * L + 1) / (k - (1 - p)⁻¹ * (Real.log (ε⁻¹) + 1)) ≤ r - 1 / (n : ℝ) := by
    rw [hnum_eq]
    exact (div_le_div_of_nonneg_left hnum_pos.le h1ck hden_gt.le).trans_eq
      (mul_div_cancel_left₀ _ h1ck.ne')
  linarith

/-- **Threshold Limit of the Random Disperser Construction** (`RM:limit_of_rand_disp`, with the
repaired inequality direction `... ≤ r * k`): when `p ∈ (0, 1)` and
`0 < ε < exp (-(1 - p) k + 1)`, there is no positive sparsity `r > 0` satisfying
`ε⁻¹ * (log ((1 - p)⁻¹) + 1) + (r / (1 - p)) * (log (ε⁻¹) + 1) ≤ r * k`. -/
theorem no_pos_sparsity_solution_of_lt_exp {p k ε : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hε0 : 0 < ε)
    (hε1 : ε < Real.exp (-(1 - p) * k + 1)) :
    ¬ ∃ r : ℝ, 0 < r ∧
      ε⁻¹ * (Real.log ((1 - p)⁻¹) + 1) + (r / (1 - p)) * (Real.log (ε⁻¹) + 1) ≤ r * k := by
  rintro ⟨r, hr, hle⟩
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hlog_1p : 0 < Real.log ((1 - p)⁻¹) := Real.log_pos ((one_lt_inv₀ h1p).mpr (by linarith))
  have hterm1 : 0 < ε⁻¹ * (Real.log ((1 - p)⁻¹) + 1) := by positivity
  have hinv_gt : Real.exp ((1 - p) * k - 1) < ε⁻¹ := by
    rw [show (1 - p) * k - 1 = -(-(1 - p) * k + 1) by ring, Real.exp_neg]
    exact inv_strictAnti₀ hε0 hε1
  have hlog_gt : (1 - p) * k < Real.log (ε⁻¹) + 1 := by
    have := Real.log_lt_log (Real.exp_pos _) hinv_gt; rw [Real.log_exp] at this; linarith
  have hterm2 : r * k < (r / (1 - p)) * (Real.log (ε⁻¹) + 1) := by
    have hmul := mul_lt_mul_of_pos_left hlog_gt (div_pos hr h1p)
    have hcancel : (r / (1 - p)) * ((1 - p) * k) = r * k := by field_simp [h1p.ne']
    linarith
  linarith

end ProbabilisticConstructions

end

end Papers.arxiv_2601_20039
