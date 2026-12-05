module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Como, Stephane Durand, Fabio
   Fagnani, "Intervention problems in the Linear Threshold Model: a general formulation and new
   results", arXiv:2609.17146v1, https://arxiv.org/abs/2609.17146. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17146.Undirected

/-!
# Analytical LCIS Solution on Complete Graphs

This module formalizes Example 5.6 (*Complete graph*) of Subsection 5.1, deriving the closed-form
permutation cost, adjacent-swap monotonicity, and optimal activation orderings for the unit-linear
Least Cost Influence Problem (LCIS) on the unweighted complete graph
`K_n = (⊤ : SimpleGraph (Fin n))`:

1. **Degree and endogenous weights**:
   every vertex has out-degree `n - 1`, `maxActivatedWeight (⊤.adjMatrix ℝ) = (n * (n - 1)) / 2`,
   and the `k`-th activated vertex receives endogenous weight `(k : ℝ)` from preceding vertices.
2. **Absolute-deviation cost formula**:
   `lcisPermCost ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ) θ σ` decomposes into a constant half
   excess plus `(1 / 2) * ∑ k, |θ (σ k) * (n - 1) - k|`.
3. **Adjacent inversion swaps and monotone sufficiency**:
   swapping two adjacent positions `k` and `k + 1` with `θ (σ (k + 1)) ≤ θ (σ k)` satisfies a
   non-strict cost inequality (`lcisPermCost_top_adjMatrix_swap_le`), proving that every
   permutation sorting `θ` non-decreasingly (`Monotone (θ ∘ σ)`) is optimal
   (`mem_lcisOptimalPerms_top_adjMatrix_of_monotone`).
4. **Strict swap and necessity counterexamples on `K_3`**:
   for `θ = ![1, 1, 1 / 2]`, the non-monotone ordering `(0, 2, 1)` achieves the optimal cost `2`
   despite an adjacent inversion `θ (σ 0) = 1 > 1 / 2 = θ (σ 1)`, and swapping that inversion
   preserves both the adjacent absolute-deviation sum and `lcisPermCost`
   (`exists_completeGraph_three_nonmonotone_optimal_counterexample`,
   `exists_completeGraph_three_swap_not_strict_lt`).

## Main declarations

- `outWeight_top_adjMatrix`, `maxActivatedWeight_top_adjMatrix`,
  `activatedWeight_top_adjMatrix_apply_perm`.
- `lcisPermCost_top_adjMatrix_eq_abs`, `lcisPermCost_top_adjMatrix_swap_le`.
- `mem_lcisOptimalPerms_top_adjMatrix_of_monotone`,
  `lcisOptimalCost_top_adjMatrix_eq_of_monotone`.
- `exists_completeGraph_three_nonmonotone_optimal_counterexample`,
  `exists_completeGraph_three_swap_not_strict_lt`.

## Source correspondence

- `Mitter-arxiv.tex`:
  - Subsection 5.1, Example 5.6 (Eqs. (5.4)–(5.5), lines 628–639):
    `outWeight_top_adjMatrix`, `maxActivatedWeight_top_adjMatrix`,
    `activatedWeight_top_adjMatrix_apply_perm`, `lcisPermCost_top_adjMatrix_eq_abs`,
    `lcisPermCost_top_adjMatrix_swap_le`, `mem_lcisOptimalPerms_top_adjMatrix_of_monotone`,
    `lcisOptimalCost_top_adjMatrix_eq_of_monotone`,
    `exists_completeGraph_three_nonmonotone_optimal_counterexample`,
    `exists_completeGraph_three_swap_not_strict_lt`.

## Formalization notes

- **Strict swap inequality and necessity of monotone order in Example 5.6 (lines 633–638)**:
  Line 633 claims strict decrease of `∑ i, |θ_i w_i - w_i(σ)|` under every adjacent inversion
  `θ_{σ_k} > θ_{σ_{k+1}}` and concludes on line 638 that optimal permutations must sort `θ`
  non-decreasingly. In fact, adjacent inversion swaps satisfy a non-strict inequality
  (`lcisPermCost_top_adjMatrix_swap_le`), with equality whenever both `θ_{σ_k}(n - 1)` and
  `θ_{σ_{k+1}}(n - 1)` lie at or above `k + 1` or at or below `k` (in 0-based indexing). Every
  threshold-monotone permutation is optimal (`mem_lcisOptimalPerms_top_adjMatrix_of_monotone`),
  whereas on `K_3` with `θ = (1, 1, 1 / 2)` the non-monotone ordering `(0, 2, 1)` is also optimal
  (`C(σ) = 2 = C*(K_3, θ)`, `exists_completeGraph_three_nonmonotone_optimal_counterexample`), and
  swapping its inversion at `(0, 1)` strictly fails to decrease the adjacent absolute-deviation
  sum or permutation cost (`exists_completeGraph_three_swap_not_strict_lt`).
-/

public section

namespace Papers.arxiv_2609_17146

/-! ### Example 5.6: Complete graph `K_n` -/

section CompleteGraph

/-- In the complete graph `K_n = (⊤ : SimpleGraph (Fin n))`, every vertex has weighted out-degree
`(n : ℝ) - 1`. -/
theorem outWeight_top_adjMatrix (n : ℕ) (i : Fin n) :
    ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ).outWeight i = (n : ℝ) - 1 := by
  rw [outWeight_adjMatrix, SimpleGraph.degree, SimpleGraph.neighborFinset_top,
    Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
  cases n with
  | zero => exact i.elim0
  | succ m => push_cast; ring

/-- In the complete graph `K_n = (⊤ : SimpleGraph (Fin n))`, `maxActivatedWeight` equals
`(1 / 2) * (n * (n - 1))`. -/
theorem maxActivatedWeight_top_adjMatrix (n : ℕ) :
    maxActivatedWeight ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ) =
      (1 / 2) * ((n : ℝ) * ((n : ℝ) - 1)) := by
  rw [maxActivatedWeight_adjMatrix]
  have hdeg : ∀ i : Fin n, ((⊤ : SimpleGraph (Fin n)).degree i : ℝ) = (n : ℝ) - 1 := fun i ↦ by
    rw [← outWeight_adjMatrix, outWeight_top_adjMatrix]
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- In the complete graph `K_n`, the `k`-th activated vertex `σ k` receives endogenous weight
`(k : ℝ)` from the `k` previously activated vertices. -/
theorem activatedWeight_top_adjMatrix_apply_perm (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    activatedWeight ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ) σ (σ k) = (k : ℝ) := by
  rw [activatedWeight_apply_perm]
  have hsum : ∑ s ∈ Finset.univ.filter (· < k),
      ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ) (σ k) (σ s) =
      ∑ _ ∈ Finset.univ.filter (· < k), (1 : ℝ) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    have hne : σ k ≠ σ s := σ.injective.ne (ne_of_gt hs)
    simp [SimpleGraph.adjMatrix_apply, hne]
  have hcard : (Finset.univ.filter (· < k)).card = (k : ℕ) := by
    have heq : Finset.univ.filter (· < k) = Finset.univ.map (Fin.castLEEmb k.isLt.le) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castLEEmb_apply, Fin.lt_def]
      exact ⟨fun hs ↦ ⟨⟨s.1, hs⟩, by ext; rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.isLt⟩
    rw [heq, Finset.card_map, Finset.card_fin]
  rw [hsum, Finset.sum_const, hcard, nsmul_eq_mul, mul_one]

private lemma max_zero_eq_half_add_abs (x : ℝ) : max 0 x = (1 / 2) * x + (1 / 2) * |x| := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_right hx, abs_of_nonneg hx]; ring
  · rw [max_eq_left hx, abs_of_nonpos hx]; ring

/-- Absolute-deviation formula for `lcisPermCost` on the complete graph `K_n`:
`C(σ) = (1 / 2) * (∑ i, θ_i w_i - W*) + (1 / 2) * ∑ k, |θ_{σ(k)} (n - 1) - k|`. -/
theorem lcisPermCost_top_adjMatrix_eq_abs {n : ℕ} (θ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    lcisPermCost ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ) θ σ =
      (1 / 2) * ((∑ i, θ i * ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ).outWeight i) -
        maxActivatedWeight ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ)) +
      (1 / 2) * ∑ k : Fin n, |θ (σ k) * ((n : ℝ) - 1) - (k : ℝ)| := by
  let W := (⊤ : SimpleGraph (Fin n)).adjMatrix ℝ
  have hUndir : IsUndirectedWeightMatrix W := isUndirectedWeightMatrix_adjMatrix ⊤
  rw [lcisPermCost_eq_sum,
    ← Equiv.sum_comp σ (fun i ↦ max 0 (θ i * W.outWeight i - activatedWeight W σ i))]
  have hterm : ∀ k : Fin n,
      max 0 (θ (σ k) * W.outWeight (σ k) - activatedWeight W σ (σ k)) =
        (1 / 2) * (θ (σ k) * ((n : ℝ) - 1) - (k : ℝ)) +
          (1 / 2) * |θ (σ k) * ((n : ℝ) - 1) - (k : ℝ)| := fun k ↦ by
    simp only [W, outWeight_top_adjMatrix, activatedWeight_top_adjMatrix_apply_perm,
      max_zero_eq_half_add_abs]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsum_comp : ∑ k : Fin n, (θ (σ k) * ((n : ℝ) - 1) - (k : ℝ)) =
      (∑ i, θ i * W.outWeight i) - maxActivatedWeight W := by
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ k : Fin n, θ (σ k) * ((n : ℝ) - 1) = ∑ i : Fin n, θ i * W.outWeight i := by
      simp only [W, outWeight_top_adjMatrix]
      exact Equiv.sum_comp σ (fun i ↦ θ i * ((n : ℝ) - 1))
    have h2 : ∑ k : Fin n, (k : ℝ) = maxActivatedWeight W := by
      have hact := hUndir.sum_activatedWeight_eq_maxActivatedWeight σ
      rw [← Equiv.sum_comp σ (activatedWeight W σ)] at hact
      simp only [W, activatedWeight_top_adjMatrix_apply_perm] at hact
      exact hact
    rw [h1, h2]
  rw [hsum_comp]

private lemma abs_sub_swap_le {a b u v : ℝ} (hab : b ≤ a) (huv : u ≤ v) :
    |b - u| + |a - v| ≤ |a - u| + |b - v| := by
  rcases le_total a u with hau | hua <;> rcases le_total b u with hbu | hub <;>
    rcases le_total a v with hav | hva <;> rcases le_total b v with hbv | hvb
  all_goals
    try rw [abs_of_nonpos (sub_nonpos.mpr hau)]
    try rw [abs_of_nonneg (sub_nonneg.mpr hua)]
    try rw [abs_of_nonpos (sub_nonpos.mpr hbu)]
    try rw [abs_of_nonneg (sub_nonneg.mpr hub)]
    try rw [abs_of_nonpos (sub_nonpos.mpr hav)]
    try rw [abs_of_nonneg (sub_nonneg.mpr hva)]
    try rw [abs_of_nonpos (sub_nonpos.mpr hbv)]
    try rw [abs_of_nonneg (sub_nonneg.mpr hvb)]
    linarith

/-- Adjacent inversion swap monotonicity on `K_n`: swapping two adjacent positions `k` and `k + 1`
with `θ (σ (k + 1)) ≤ θ (σ k)` does not increase `lcisPermCost`. -/
theorem lcisPermCost_top_adjMatrix_swap_le {n : ℕ} (θ : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    {k : Fin n} (hk : (k : ℕ) + 1 < n) (hinv : θ (σ ⟨(k : ℕ) + 1, hk⟩) ≤ θ (σ k)) :
    lcisPermCost ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ) θ
        (σ * Equiv.swap k ⟨(k : ℕ) + 1, hk⟩) ≤
      lcisPermCost ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ) θ σ := by
  let k' : Fin n := ⟨(k : ℕ) + 1, hk⟩
  have hne : k ≠ k' := fun h ↦ by simp [k', Fin.ext_iff] at h
  rw [lcisPermCost_top_adjMatrix_eq_abs, lcisPermCost_top_adjMatrix_eq_abs]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  let f : Equiv.Perm (Fin n) → Fin n → ℝ := fun τ j ↦ |θ (τ j) * ((n : ℝ) - 1) - (j : ℝ)|
  change ∑ j : Fin n, f (σ * Equiv.swap k k') j ≤ ∑ j : Fin n, f σ j
  have hsplit : ∀ τ : Equiv.Perm (Fin n),
      ∑ j : Fin n, f τ j =
        f τ k + f τ k' + ∑ j ∈ (Finset.univ.erase k).erase k', f τ j := by
    intro τ
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k'⟩)]
    ring
  rw [hsplit (σ * Equiv.swap k k'), hsplit σ]
  have hrest : ∑ j ∈ (Finset.univ.erase k).erase k', f (σ * Equiv.swap k k') j =
      ∑ j ∈ (Finset.univ.erase k).erase k', f σ j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
    simp [f, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hj.2 hj.1]
  rw [hrest]
  have hfk : f (σ * Equiv.swap k k') k = |θ (σ k') * ((n : ℝ) - 1) - (k : ℝ)| := by
    simp [f, Equiv.Perm.mul_apply]
  have hfk' : f (σ * Equiv.swap k k') k' = |θ (σ k) * ((n : ℝ) - 1) - (k' : ℝ)| := by
    simp [f, Equiv.Perm.mul_apply]
  rw [hfk, hfk']
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    linarith
  have hab : θ (σ k') * ((n : ℝ) - 1) ≤ θ (σ k) * ((n : ℝ) - 1) :=
    mul_le_mul_of_nonneg_right hinv hn1
  have huv : (k : ℝ) ≤ (k' : ℝ) := by
    have hklt : (k : ℕ) ≤ (k' : ℕ) := by simp [k']
    exact_mod_cast hklt
  linarith [abs_sub_swap_le hab huv]

private noncomputable def inversionCount {n : ℕ} (θ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter
    (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ θ (σ p.2) < θ (σ p.1))).card

private lemma monotone_of_inversionCount_eq_zero {n : ℕ} {θ : Fin n → ℝ}
    {σ : Equiv.Perm (Fin n)} (h0 : inversionCount θ σ = 0) : Monotone (θ ∘ σ) := by
  intro h k hhk
  rcases eq_or_lt_of_le hhk with rfl | hlt
  · exact le_rfl
  · by_contra hgt
    rw [not_le] at hgt
    have hmem : (h, k) ∈ (Finset.univ ×ˢ Finset.univ).filter
        (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ θ (σ p.2) < θ (σ p.1)) :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ h, Finset.mem_univ k⟩, hlt, hgt⟩
    have hpos : 0 < inversionCount θ σ := Finset.card_pos.mpr ⟨(h, k), hmem⟩
    omega

private lemma exists_adj_inversion_of_inversionCount_pos {n : ℕ} {θ : Fin n → ℝ}
    {σ : Equiv.Perm (Fin n)} (hpos : 0 < inversionCount θ σ) :
    ∃ (k : Fin n) (hk : (k : ℕ) + 1 < n), θ (σ ⟨(k : ℕ) + 1, hk⟩) < θ (σ k) := by
  let S := (Finset.univ ×ˢ Finset.univ).filter
    (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ θ (σ p.2) < θ (σ p.1))
  obtain ⟨p, hpS, hpmin⟩ := S.exists_min_image (fun p : Fin n × Fin n ↦ (p.2 : ℕ) - (p.1 : ℕ))
    (Finset.card_pos.mp hpos)
  simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hpS
  rcases hpS with ⟨hlt, hinv⟩
  have hlt_nat : (p.1 : ℕ) < (p.2 : ℕ) := hlt
  by_cases hadj : (p.1 : ℕ) + 1 = (p.2 : ℕ)
  · have hk : (p.1 : ℕ) + 1 < n := by omega
    have hp2 : p.2 = ⟨(p.1 : ℕ) + 1, hk⟩ := Fin.ext hadj.symm
    exact ⟨p.1, hk, hp2 ▸ hinv⟩
  · exfalso
    let mid : Fin n := ⟨(p.1 : ℕ) + 1, by omega⟩
    by_cases hmid : θ (σ mid) < θ (σ p.1)
    · have hmem : (p.1, mid) ∈ S :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
            Fin.lt_def.mpr (by simp [mid]), hmid⟩
      have hle := hpmin (p.1, mid) hmem
      dsimp only [mid] at hle
      omega
    · have hmid2 : θ (σ p.2) < θ (σ mid) := lt_of_lt_of_le hinv (le_of_not_gt hmid)
      have hmem : (mid, p.2) ∈ S :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
            Fin.lt_def.mpr (by simp [mid]; omega), hmid2⟩
      have hle := hpmin (mid, p.2) hmem
      dsimp only [mid] at hle
      omega

private lemma inversionCount_swap_lt {n : ℕ} (θ : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    {k : Fin n} (hk : (k : ℕ) + 1 < n) (hinv : θ (σ ⟨(k : ℕ) + 1, hk⟩) < θ (σ k)) :
    inversionCount θ (σ * Equiv.swap k ⟨(k : ℕ) + 1, hk⟩) < inversionCount θ σ := by
  let k' : Fin n := ⟨(k : ℕ) + 1, hk⟩
  let sw : Equiv.Perm (Fin n) := Equiv.swap k k'
  let S' := (Finset.univ ×ˢ Finset.univ).filter
    (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ θ ((σ * sw) p.2) < θ ((σ * sw) p.1))
  let S := (Finset.univ ×ˢ Finset.univ).filter
    (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ θ (σ p.2) < θ (σ p.1))
  let φ : Fin n × Fin n → Fin n × Fin n := fun p ↦ (sw p.1, sw p.2)
  have hmap : ∀ p ∈ S', φ p ∈ S \ {(k, k')} := by
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨hlt, hθ⟩
    simp only [Equiv.Perm.mul_apply] at hθ
    have hlt_nat : (p.1 : ℕ) < (p.2 : ℕ) := hlt
    have hnot_kk' : ¬ (p.1 = k ∧ p.2 = k') := by
      rintro ⟨h1, h2⟩
      simp only [h1, h2, sw, Equiv.swap_apply_left, Equiv.swap_apply_right] at hθ
      linarith
    have hsw_lt : sw p.1 < sw p.2 := by
      by_cases hp1k : p.1 = k
      · subst hp1k
        have hp2k' : p.2 ≠ k' := fun h ↦ hnot_kk' ⟨rfl, h⟩
        have hp2_gt : (p.1 : ℕ) + 1 < (p.2 : ℕ) := by
          have : (p.2 : ℕ) ≠ (p.1 : ℕ) + 1 := fun h ↦ hp2k' (Fin.ext h)
          omega
        simp [sw, k', Equiv.swap_apply_of_ne_of_ne (ne_of_gt hlt) hp2k', Fin.lt_def, hp2_gt]
      · by_cases hp1k' : p.1 = k'
        · have hp2k : p.2 ≠ k := by
            intro h
            rw [hp1k', h] at hlt_nat
            simp [k'] at hlt_nat
          have hp2k' : p.2 ≠ k' := hp1k' ▸ ne_of_gt hlt
          rw [hp1k']
          simp only [sw, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hp2k hp2k',
            Fin.lt_def]
          rw [hp1k'] at hlt_nat
          simp only [k'] at hlt_nat
          omega
        · by_cases hp2k : p.2 = k
          · subst hp2k
            simp only [sw, Equiv.swap_apply_of_ne_of_ne hp1k hp1k', Equiv.swap_apply_left,
              Fin.lt_def, k'] at hlt_nat ⊢
            omega
          · by_cases hp2k' : p.2 = k'
            · have hp1_lt : (p.1 : ℕ) < (k : ℕ) := by
                have : (p.1 : ℕ) ≠ (k : ℕ) := fun h ↦ hp1k (Fin.ext h)
                rw [hp2k'] at hlt_nat
                simp [k'] at hlt_nat
                omega
              rw [hp2k']
              simp [sw, Equiv.swap_apply_of_ne_of_ne hp1k hp1k', Equiv.swap_apply_right,
                Fin.lt_def, hp1_lt]
            · simp [sw, Equiv.swap_apply_of_ne_of_ne hp1k hp1k',
                Equiv.swap_apply_of_ne_of_ne hp2k hp2k', hlt]
    have hne_pair : φ p ≠ (k, k') := by
      intro heq
      have h1 : sw p.1 = k := congrArg Prod.fst heq
      have h2 : sw p.2 = k' := congrArg Prod.snd heq
      have hp1 : p.1 = k' := by simpa [sw] using congrArg sw h1
      have hp2 : p.2 = k := by simpa [sw] using congrArg sw h2
      rw [hp1, hp2] at hlt_nat
      simp [k'] at hlt_nat
    simp only [S, φ, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, Finset.mem_singleton]
    exact ⟨⟨hsw_lt, hθ⟩, hne_pair⟩
  have hinj : ∀ p₁ ∈ S', ∀ p₂ ∈ S', φ p₁ = φ p₂ → p₁ = p₂ := by
    intro p₁ _ p₂ _ heq
    exact Prod.ext (sw.injective (congrArg Prod.fst heq)) (sw.injective (congrArg Prod.snd heq))
  have hcard_le : S'.card ≤ (S \ {(k, k')}).card :=
    Finset.card_le_card_of_injOn (f := φ) hmap hinj
  have hkk'_mem : (k, k') ∈ S :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ k, Finset.mem_univ k'⟩,
        Fin.lt_def.mpr (by simp [k']), hinv⟩
  have hsdiff_card : (S \ {(k, k')}).card + 1 = S.card := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hkk'_mem)
    rwa [Finset.card_singleton] at h
  change S'.card < S.card
  omega

private lemma exists_monotone_perm_cost_le {n : ℕ} (θ : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) :
    ∃ σ₀ : Equiv.Perm (Fin n), Monotone (θ ∘ σ₀) ∧
      lcisPermCost ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ) θ σ₀ ≤
        lcisPermCost ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ) θ τ := by
  suffices h : ∀ m : ℕ, ∀ τ : Equiv.Perm (Fin n), inversionCount θ τ = m →
      ∃ σ₀ : Equiv.Perm (Fin n), Monotone (θ ∘ σ₀) ∧
        lcisPermCost ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ) θ σ₀ ≤
          lcisPermCost ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ) θ τ from
    h (inversionCount θ τ) τ rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro τ hm
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · exact ⟨τ, monotone_of_inversionCount_eq_zero hm, le_rfl⟩
    · obtain ⟨k, hk, hinv⟩ := exists_adj_inversion_of_inversionCount_pos (hm ▸ hpos)
      let τ' := τ * Equiv.swap k ⟨(k : ℕ) + 1, hk⟩
      have hlt : inversionCount θ τ' < m := hm ▸ inversionCount_swap_lt θ τ hk hinv
      obtain ⟨σ₀, hmono, hcost⟩ := ih (inversionCount θ τ') hlt τ' rfl
      exact ⟨σ₀, hmono, hcost.trans (lcisPermCost_top_adjMatrix_swap_le θ τ hk hinv.le)⟩

private lemma monotone_comp_perm_eq {n : ℕ} {θ : Fin n → ℝ} {σ₁ σ₂ : Equiv.Perm (Fin n)}
    (h1 : Monotone (θ ∘ σ₁)) (h2 : Monotone (θ ∘ σ₂)) : θ ∘ σ₁ = θ ∘ σ₂ := by
  let π : Equiv.Perm (Fin n) := σ₂.trans σ₁.symm
  have hperm : ∀ i, (θ ∘ σ₂) i = (θ ∘ σ₁) (π i) := fun i ↦ by simp [π]
  funext k
  refine le_antisymm ?_ ?_
  · by_contra hlt
    rw [not_le] at hlt
    let S₁ := Finset.univ.filter (fun j : Fin n ↦ j ≤ k)
    let S₂ := Finset.univ.filter (fun j : Fin n ↦ (θ ∘ σ₂) j ≤ (θ ∘ σ₂) k)
    have hsub : S₂.image π ⊆ S₁ := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hxk
      rw [not_le] at hxk
      have hmono1 : (θ ∘ σ₁) k ≤ (θ ∘ σ₁) (π j) := h1 hxk.le
      rw [← hperm j] at hmono1
      linarith
    have hle_card : S₂.card ≤ S₁.card := by
      rw [← Finset.card_image_of_injective S₂ π.injective]
      exact Finset.card_le_card hsub
    have hS₁_sub : S₁ ⊆ S₂ := by
      intro j hj
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
      exact h2 hj
    have hS₁_card : S₁.card = (k : ℕ) + 1 := by
      have heq : S₁ = Finset.univ.map (Fin.castLEEmb (by omega : (k : ℕ) + 1 ≤ n)) := by
        ext j
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.castLEEmb_apply, Fin.le_def]
        exact ⟨fun hj ↦ ⟨⟨j.1, by omega⟩, by ext; rfl⟩,
          fun ⟨r, hr⟩ ↦ hr ▸ Nat.le_of_lt_succ r.isLt⟩
      rw [heq, Finset.card_map, Finset.card_fin]
    have hS₂_card : S₂.card ≤ (k : ℕ) + 1 := hS₁_card ▸ hle_card
    have hS₂_ge : (k : ℕ) + 1 ≤ S₂.card := hS₁_card ▸ Finset.card_le_card hS₁_sub
    have hS₁_eq_S₂ : S₁ = S₂ := Finset.eq_of_subset_of_card_le hS₁_sub (by omega)
    have hbij : S₂.image π = S₁ := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [Finset.card_image_of_injective S₂ π.injective]
      omega
    have hk_mem_S₁ : k ∈ S₁ := by simp [S₁]
    rw [← hbij] at hk_mem_S₁
    obtain ⟨j, hjS₂, hjπ⟩ := Finset.mem_image.mp hk_mem_S₁
    rw [← hS₁_eq_S₂] at hjS₂
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hjS₂
    have hval := hperm j
    rw [hjπ] at hval
    have hj_le : (θ ∘ σ₂) j ≤ (θ ∘ σ₂) k := h2 hjS₂
    linarith
  · by_contra hlt
    rw [not_le] at hlt
    let π' : Equiv.Perm (Fin n) := σ₁.trans σ₂.symm
    have hperm' : ∀ i, (θ ∘ σ₁) i = (θ ∘ σ₂) (π' i) := fun i ↦ by simp [π']
    let S₁ := Finset.univ.filter (fun j : Fin n ↦ j ≤ k)
    let S₂ := Finset.univ.filter (fun j : Fin n ↦ (θ ∘ σ₁) j ≤ (θ ∘ σ₁) k)
    have hsub : S₂.image π' ⊆ S₁ := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hxk
      rw [not_le] at hxk
      have hmono2 : (θ ∘ σ₂) k ≤ (θ ∘ σ₂) (π' j) := h2 hxk.le
      rw [← hperm' j] at hmono2
      linarith
    have hle_card : S₂.card ≤ S₁.card := by
      rw [← Finset.card_image_of_injective S₂ π'.injective]
      exact Finset.card_le_card hsub
    have hS₁_sub : S₁ ⊆ S₂ := by
      intro j hj
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
      exact h1 hj
    have hS₁_card : S₁.card = (k : ℕ) + 1 := by
      have heq : S₁ = Finset.univ.map (Fin.castLEEmb (by omega : (k : ℕ) + 1 ≤ n)) := by
        ext j
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.castLEEmb_apply, Fin.le_def]
        exact ⟨fun hj ↦ ⟨⟨j.1, by omega⟩, by ext; rfl⟩,
          fun ⟨r, hr⟩ ↦ hr ▸ Nat.le_of_lt_succ r.isLt⟩
      rw [heq, Finset.card_map, Finset.card_fin]
    have hS₂_card : S₂.card ≤ (k : ℕ) + 1 := hS₁_card ▸ hle_card
    have hS₂_ge : (k : ℕ) + 1 ≤ S₂.card := hS₁_card ▸ Finset.card_le_card hS₁_sub
    have hS₁_eq_S₂ : S₁ = S₂ := Finset.eq_of_subset_of_card_le hS₁_sub (by omega)
    have hbij : S₂.image π' = S₁ := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [Finset.card_image_of_injective S₂ π'.injective]
      omega
    have hk_mem_S₁ : k ∈ S₁ := by simp [S₁]
    rw [← hbij] at hk_mem_S₁
    obtain ⟨j, hjS₂, hjπ⟩ := Finset.mem_image.mp hk_mem_S₁
    rw [← hS₁_eq_S₂] at hjS₂
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hjS₂
    have hval := hperm' j
    rw [hjπ] at hval
    have hj_le : (θ ∘ σ₁) j ≤ (θ ∘ σ₁) k := h1 hjS₂
    linarith

/-- On the complete graph `K_n = (⊤ : SimpleGraph (Fin n))`, every permutation `σ` ordering
thresholds non-decreasingly (`Monotone (θ ∘ σ)`) is an optimal LCIS activation permutation. -/
theorem mem_lcisOptimalPerms_top_adjMatrix_of_monotone {n : ℕ} (θ : Fin n → ℝ)
    {σ : Equiv.Perm (Fin n)} (hmono : Monotone (θ ∘ σ)) :
    σ ∈ lcisOptimalPerms ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ) θ := by
  rw [mem_lcisOptimalPerms_iff]
  intro τ
  obtain ⟨σ₀, hmono₀, hcost₀⟩ := exists_monotone_perm_cost_le θ τ
  have heq_tuple : θ ∘ σ = θ ∘ σ₀ := monotone_comp_perm_eq hmono hmono₀
  have hcost_eq : lcisPermCost ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ) θ σ =
      lcisPermCost ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ) θ σ₀ := by
    rw [lcisPermCost_eq_sum, lcisPermCost_eq_sum,
      ← Equiv.sum_comp σ
        (fun i ↦ max 0 (θ i * ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ).outWeight i -
          activatedWeight ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ) σ i)),
      ← Equiv.sum_comp σ₀
        (fun i ↦ max 0 (θ i * ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ).outWeight i -
          activatedWeight ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ) σ₀ i))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : θ (σ k) = θ (σ₀ k) := congrFun heq_tuple k
    rw [outWeight_top_adjMatrix, outWeight_top_adjMatrix,
      activatedWeight_top_adjMatrix_apply_perm, activatedWeight_top_adjMatrix_apply_perm, hk]
  exact hcost_eq.trans_le hcost₀

/-- Closed-form optimal LCIS cost on `K_n` evaluated along any threshold-monotone permutation
`σ` (`Monotone (θ ∘ σ)`). -/
theorem lcisOptimalCost_top_adjMatrix_eq_of_monotone {n : ℕ} (θ : Fin n → ℝ)
    {σ : Equiv.Perm (Fin n)} (hmono : Monotone (θ ∘ σ)) :
    lcisOptimalCost ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ) θ =
      ∑ k : Fin n, max 0 (θ (σ k) * ((n : ℝ) - 1) - (k : ℝ)) := by
  let W := (⊤ : SimpleGraph (Fin n)).adjMatrix ℝ
  have hW : W.IsNonnegWeightMatrix := (isUndirectedWeightMatrix_adjMatrix ⊤).isNonnegWeightMatrix
  have hopt := (mem_lcisOptimalPerms_iff_lcisPermCost_eq hW θ σ).mp
    (mem_lcisOptimalPerms_top_adjMatrix_of_monotone θ hmono)
  rw [← hopt, lcisPermCost_eq_sum,
    ← Equiv.sum_comp σ (fun i ↦ max 0 (θ i * W.outWeight i - activatedWeight W σ i))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [W]
  rw [outWeight_top_adjMatrix, activatedWeight_top_adjMatrix_apply_perm]

/-- Concrete counterexample on the complete graph `K_3`: for `θ = ![1, 1, 1 / 2]` (`θ_i ∈ (0, 1]`),
the ordering `(0, 2, 1)` (`σ = Equiv.swap 1 2`) does not sort `θ` non-decreasingly
(`θ (σ 0) = 1 > 1 / 2 = θ (σ 1)`), yet `lcisPermCost W θ σ = 2 = lcisOptimalCost W θ` and
`σ ∈ lcisOptimalPerms W θ`. -/
theorem exists_completeGraph_three_nonmonotone_optimal_counterexample :
    ∃ (θ : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)),
      let W : Matrix (Fin 3) (Fin 3) ℝ := (⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ
      IsUndirectedWeightMatrix W ∧
        IsUnweightedMatrix W ∧
        (⊤ : SimpleGraph (Fin 3)).Connected ∧
        (∀ i, θ i ∈ Set.Ioc 0 1) ∧
        ¬ Monotone (θ ∘ σ) ∧
        lcisPermCost W θ σ = 2 ∧
        lcisOptimalCost W θ = 2 ∧
        σ ∈ lcisOptimalPerms W θ := by
  let θ : Fin 3 → ℝ := ![1, 1, 1 / 2]
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  refine ⟨θ, σ, ?_⟩
  dsimp only
  set G : SimpleGraph (Fin 3) := ⊤
  set W : Matrix (Fin 3) (Fin 3) ℝ := G.adjMatrix ℝ
  have hW : W.IsNonnegWeightMatrix := (isUndirectedWeightMatrix_adjMatrix G).isNonnegWeightMatrix
  have hnot_mono : ¬ Monotone (θ ∘ σ) := by
    intro hm
    have h01 : (0 : Fin 3) ≤ 1 := by decide
    have hle := hm h01
    simp only [Function.comp_apply, σ,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2),
      Equiv.swap_apply_left, θ, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at hle
    norm_num at hle
  have hcost_σ : lcisPermCost W θ σ = 2 := by
    rw [lcisPermCost_eq_sum,
      ← Equiv.sum_comp σ (fun i ↦ max 0 (θ i * W.outWeight i - activatedWeight W σ i))]
    rw [Fin.sum_univ_three]
    simp only [W, G, outWeight_top_adjMatrix, activatedWeight_top_adjMatrix_apply_perm]
    simp only [σ,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2),
      Equiv.swap_apply_left, Equiv.swap_apply_right, θ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.val_zero, Fin.val_one,
      Fin.val_two]
    norm_num
  let σ_sort : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have hmono_sort : Monotone (θ ∘ σ_sort) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab <;>
      simp [θ, σ_sort, Equiv.swap_apply_of_ne_of_ne] <;> norm_num
  have hopt : lcisOptimalCost W θ = 2 := by
    rw [lcisOptimalCost_top_adjMatrix_eq_of_monotone θ hmono_sort, Fin.sum_univ_three]
    simp only [σ_sort, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2),
      θ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
  refine ⟨isUndirectedWeightMatrix_adjMatrix G, isUnweightedMatrix_adjMatrix G,
    SimpleGraph.connected_top, fun i ↦ by fin_cases i <;> simp [θ]; norm_num,
    hnot_mono, hcost_σ, hopt, ?_⟩
  rw [mem_lcisOptimalPerms_iff_lcisPermCost_eq hW θ σ, hcost_σ, hopt]

/-- Concrete counterexample on `K_3` refuting strict decrease under adjacent inversion swaps:
for `θ = ![1, 1, 1 / 2]` and `σ = Equiv.swap 1 2`, we have `θ (σ 1) < θ (σ 0)`, yet swapping
positions `0` and `1` preserves both the adjacent absolute-deviation pair sum `2` and the full
permutation cost `lcisPermCost W θ`. -/
theorem exists_completeGraph_three_swap_not_strict_lt :
    ∃ (θ : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)),
      let W : Matrix (Fin 3) (Fin 3) ℝ := (⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ
      let σ' : Equiv.Perm (Fin 3) := σ * Equiv.swap 0 1
      IsUndirectedWeightMatrix W ∧
        IsUnweightedMatrix W ∧
        (⊤ : SimpleGraph (Fin 3)).Connected ∧
        (∀ i, θ i ∈ Set.Ioc 0 1) ∧
        θ (σ 1) < θ (σ 0) ∧
        |θ (σ' 0) * ((3 : ℝ) - 1) - 0| + |θ (σ' 1) * ((3 : ℝ) - 1) - 1| =
          |θ (σ 0) * ((3 : ℝ) - 1) - 0| + |θ (σ 1) * ((3 : ℝ) - 1) - 1| ∧
        lcisPermCost W θ σ' = lcisPermCost W θ σ := by
  let θ : Fin 3 → ℝ := ![1, 1, 1 / 2]
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  refine ⟨θ, σ, ?_⟩
  dsimp only
  set G : SimpleGraph (Fin 3) := ⊤
  set W : Matrix (Fin 3) (Fin 3) ℝ := G.adjMatrix ℝ
  let σ' : Equiv.Perm (Fin 3) := σ * Equiv.swap 0 1
  have hlt : θ (σ 1) < θ (σ 0) := by
    simp only [σ, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2),
      θ, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    norm_num
  have hpair : |θ (σ' 0) * ((3 : ℝ) - 1) - 0| + |θ (σ' 1) * ((3 : ℝ) - 1) - 1| =
      |θ (σ 0) * ((3 : ℝ) - 1) - 0| + |θ (σ 1) * ((3 : ℝ) - 1) - 1| := by
    simp only [σ', σ, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2),
      θ, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    norm_num
  have hcost : lcisPermCost W θ σ' = lcisPermCost W θ σ := by
    rw [lcisPermCost_eq_sum, lcisPermCost_eq_sum,
      ← Equiv.sum_comp σ' (fun i ↦ max 0 (θ i * W.outWeight i - activatedWeight W σ' i)),
      ← Equiv.sum_comp σ (fun i ↦ max 0 (θ i * W.outWeight i - activatedWeight W σ i)),
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [W, G, outWeight_top_adjMatrix, activatedWeight_top_adjMatrix_apply_perm]
    simp only [σ', σ, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2),
      Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1),
      θ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
  exact ⟨isUndirectedWeightMatrix_adjMatrix G, isUnweightedMatrix_adjMatrix G,
    SimpleGraph.connected_top, fun i ↦ by fin_cases i <;> simp [θ]; norm_num,
    hlt, hpair, hcost⟩

end CompleteGraph

end Papers.arxiv_2609_17146
