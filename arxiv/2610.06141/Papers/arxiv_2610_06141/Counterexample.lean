module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Beata Deregowska, Barbara Lewandowska, "Projection Constants and Banach-Mazur Distance in
Codimension Two", arXiv:2610.06141, https://arxiv.org/abs/2610.06141. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2610_06141.Defs

/-!
# Higher-Codimension Counterexample Spaces $V$ and $W_n$

This module formalizes the higher-codimension counterexample construction of Deregowska and
Lewandowska (`arXiv:2610.06141`): the $2$-dimensional subspace
$V = \mathrm{span}\{u, v\} \subseteq \ell_\infty^5(\mathbb{R})$ and the $n$-dimensional subspaces
$W_n \subseteq \ell_\infty^{2n}(\mathbb{R})$ ($n \ge 3$) showing that the coordinate-partition
geometric property of codimension two fails in higher codimension, while the column-block
condition still holds for every projection onto $W_n$ of norm at most $4/3$, and $W_n$ admits an
explicit projection of norm $13/10 < 4/3$.

## Main declarations

- `Papers.arxiv_2610_06141.three_coords_gt_half_norm_of_mem_counterSpaceV`: every nonzero vector
  in
  `Papers.arxiv_2610_06141.counterSpaceV` has at least three coordinates strictly exceeding
  `‖x‖ / 2` in modulus.
- `Papers.arxiv_2610_06141.not_exists_good_partition_counterSpaceW`: for every `n ≥ 3`,
  `Papers.arxiv_2610_06141.counterSpaceW n`
  admits no `n` pairwise disjoint nonempty subsets `A i` with unit vectors `w i ∈ counterSpaceW n`
  bounded by `1 / 2` outside `A i`.
- `Papers.arxiv_2610_06141.hasColumnBlockBound_counterSpaceW`: every projection onto
  `Papers.arxiv_2610_06141.counterSpaceW n`
  (`n ≥ 3`) of norm at most `1 + ε` (`0 ≤ ε ≤ 1 / 3`) satisfies
  `Papers.arxiv_2610_06141.HasColumnBlockBound`.
- `Papers.arxiv_2610_06141.counterProj`, `Papers.arxiv_2610_06141.counterProj_def`,
  `Papers.arxiv_2610_06141.counterProj_apply_lt_five`,
  `Papers.arxiv_2610_06141.counterProj_apply_five`,
  `Papers.arxiv_2610_06141.counterProj_apply_eq_five`,
  `Papers.arxiv_2610_06141.counterProj_apply_pair_left`,
  `Papers.arxiv_2610_06141.counterProj_apply_pair_right`,
  `Papers.arxiv_2610_06141.counterProj_apply_ge_six`,
  `Papers.arxiv_2610_06141.counterProj_mem_counterSpaceW`,
  `Papers.arxiv_2610_06141.counterProj_eq_self_of_mem`,
  `Papers.arxiv_2610_06141.isIdempotentElem_counterProj`,
  `Papers.arxiv_2610_06141.range_counterProj`, `Papers.arxiv_2610_06141.norm_counterProj`,
  `Papers.arxiv_2610_06141.exists_proj_counterSpaceW_norm_eq`: explicit projection onto
  `Papers.arxiv_2610_06141.counterSpaceW n`
  of exact operator norm `13 / 10`.

## Source correspondence

Corresponds to `main.tex` (Section `sec:discussion`):
- Lines 714–767:
  `Papers.arxiv_2610_06141.three_coords_gt_half_norm_of_mem_counterSpaceV`,
  `Papers.arxiv_2610_06141.not_exists_good_partition_counterSpaceW`.
- Lines 777–942:
  `Papers.arxiv_2610_06141.hasColumnBlockBound_counterSpaceW`.
- Lines 946–987:
  `Papers.arxiv_2610_06141.counterProj`,
  `Papers.arxiv_2610_06141.exists_proj_counterSpaceW_norm_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_06141

open scoped ENNReal

/-! ### Failure of the geometric coordinate-partition property in $V$ and $W_n$ -/

section Counterhigher

private lemma card_filter_ge_three {p : Fin 5 → Prop} [DecidablePred p]
    {i₁ i₂ i₃ : Fin 5} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃)
    (hp₁ : p i₁) (hp₂ : p i₂) (hp₃ : p i₃) :
    3 ≤ (Finset.univ.filter p).card := by
  have hsub : ({i₁, i₂, i₃} : Finset (Fin 5)) ⊆ Finset.univ.filter p := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> simp [*]
  have hcard : ({i₁, i₂, i₃} : Finset (Fin 5)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using h₂₃
    · simp [h₁₂, h₁₃]
  exact hcard ▸ Finset.card_le_card hsub

private lemma three_coords_gt_half_norm_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hne : a • counterU + b • counterV ≠ 0) :
    3 ≤ (Finset.univ.filter fun i : Fin 5 ↦
      ‖a • counterU + b • counterV‖ / 2 < |(a • counterU + b • counterV) i|).card := by
  classical
  set y : PiLp ∞ (fun _ : Fin 5 ↦ ℝ) := a • counterU + b • counterV
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hne
  have hy0 : y 0 = a := by simp [y, counterU_apply, counterV_apply]
  have hy1 : y 1 = 4 / 5 * a + 3 / 5 * b := by
    simp [y, counterU_apply, counterV_apply]; ring
  have hy2 : y 2 = 1 / 4 * a + b := by
    simp [y, counterU_apply, counterV_apply]; ring
  have hy3 : y 3 = -(1 / 4) * a + b := by
    simp [y, counterU_apply, counterV_apply]; ring
  have hy4 : y 4 = -(4 / 5) * a + 3 / 5 * b := by
    simp [y, counterU_apply, counterV_apply]; ring
  have hle0 : |y 0| ≤ ‖y‖ := PiLp.norm_apply_le y 0
  have hle1 : |y 1| ≤ ‖y‖ := PiLp.norm_apply_le y 1
  have hle2 : |y 2| ≤ ‖y‖ := PiLp.norm_apply_le y 2
  have hle3 : |y 3| ≤ ‖y‖ := PiLp.norm_apply_le y 3
  have hle4 : |y 4| ≤ ‖y‖ := PiLp.norm_apply_le y 4
  have hy0_nn : 0 ≤ y 0 := by linarith
  have hy1_nn : 0 ≤ y 1 := by linarith
  have hy2_nn : 0 ≤ y 2 := by linarith
  have hy3_le : |y 3| ≤ y 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have hy4_le : |y 4| ≤ y 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have hex : ∃ i : Fin 5, ‖y i‖ = ‖y‖ := by
    rw [PiLp.norm_eq_ciSup]
    exact exists_eq_ciSup_of_finite
  obtain ⟨imax, himax⟩ := hex
  have hcases : ‖y‖ = y 0 ∨ ‖y‖ = y 1 ∨ ‖y‖ = y 2 := by
    have himax_abs : |y imax| = ‖y‖ := by simpa [Real.norm_eq_abs] using himax
    fin_cases imax
    · left; change |y 0| = ‖y‖ at himax_abs; rw [← himax_abs, abs_of_nonneg hy0_nn]
    · right; left; change |y 1| = ‖y‖ at himax_abs; rw [← himax_abs, abs_of_nonneg hy1_nn]
    · right; right; change |y 2| = ‖y‖ at himax_abs; rw [← himax_abs, abs_of_nonneg hy2_nn]
    · right; right
      change |y 3| = ‖y‖ at himax_abs
      exact le_antisymm (himax_abs ▸ hy3_le) (by rwa [abs_of_nonneg hy2_nn] at hle2)
    · right; left
      change |y 4| = ‖y‖ at himax_abs
      exact le_antisymm (himax_abs ▸ hy4_le) (by rwa [abs_of_nonneg hy1_nn] at hle1)
  have hrel14 : y 1 - y 4 = 8 / 5 * y 0 := by linarith
  have hrel012 : 13 * y 0 + 12 * y 2 = 20 * y 1 := by linarith
  have hrel203 : y 2 = 1 / 2 * y 0 + y 3 := by linarith
  rcases hcases with hmax0 | hmax1 | hmax2
  · have h0 : ‖y‖ / 2 < |y 0| := by rw [abs_of_nonneg hy0_nn, ← hmax0]; linarith
    have ha4 : -y 4 ≤ |y 4| := neg_le_abs _
    have ha1 : y 1 ≤ |y 1| := le_abs_self _
    have h1 : ‖y‖ / 2 < |y 1| := by linarith
    have h4 : ‖y‖ / 2 < |y 4| := by linarith
    exact card_filter_ge_three (by decide : (0 : Fin 5) ≠ 1) (by decide) (by decide) h0 h1 h4
  · have h0 : ‖y‖ / 2 < |y 0| := by
      rw [abs_of_nonneg hy0_nn]
      rw [abs_of_nonneg hy2_nn] at hle2
      linarith
    have h1 : ‖y‖ / 2 < |y 1| := by rw [abs_of_nonneg hy1_nn, ← hmax1]; linarith
    have h2 : ‖y‖ / 2 < |y 2| := by
      rw [abs_of_nonneg hy2_nn]
      rw [abs_of_nonneg hy0_nn] at hle0
      linarith
    exact card_filter_ge_three (by decide : (0 : Fin 5) ≠ 1) (by decide) (by decide) h0 h1 h2
  · have h1 : ‖y‖ / 2 < |y 1| := by
      rw [abs_of_nonneg hy1_nn]
      linarith
    have h2 : ‖y‖ / 2 < |y 2| := by rw [abs_of_nonneg hy2_nn, ← hmax2]; linarith
    by_cases h0 : ‖y‖ / 2 < |y 0|
    · exact card_filter_ge_three (by decide : (0 : Fin 5) ≠ 1) (by decide) (by decide) h0 h1 h2
    · push Not at h0
      have ha0 : y 0 ≤ |y 0| := le_abs_self _
      have ha3 : y 3 ≤ |y 3| := le_abs_self _
      have h3 : ‖y‖ / 2 < |y 3| := by linarith
      exact card_filter_ge_three (by decide : (1 : Fin 5) ≠ 2) (by decide) (by decide) h1 h2 h3

private lemma exists_perm_abs_eq_nonneg (a b : ℝ) :
    ∃ τ : Equiv.Perm (Fin 5),
      ∀ i : Fin 5,
        |(a • counterU + b • counterV) i| = |(|a| • counterU + |b| • counterV) (τ i)| := by
  let σ : Equiv.Perm (Fin 5) := Equiv.swap 1 4 * Equiv.swap 2 3
  have hσ0 : σ 0 = 0 := by decide
  have hσ1 : σ 1 = 4 := by decide
  have hσ2 : σ 2 = 3 := by decide
  have hσ3 : σ 3 = 2 := by decide
  have hσ4 : σ 4 = 1 := by decide
  rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
  · refine ⟨Equiv.refl _, fun i ↦ ?_⟩
    simp [abs_of_nonneg ha, abs_of_nonneg hb]
  · refine ⟨σ, fun i ↦ ?_⟩
    fin_cases i
    · change |(a • counterU + b • counterV) 0| = |(|a| • counterU + |b| • counterV) (σ 0)|
      rw [hσ0]
      simp [counterU_apply, counterV_apply, abs_of_nonneg ha, abs_of_neg hb]
    · change |(a • counterU + b • counterV) 1| = |(|a| • counterU + |b| • counterV) (σ 1)|
      rw [hσ1]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, counterU_apply, counterV_apply,
        abs_of_nonneg ha, abs_of_neg hb]
      norm_num
      rw [← abs_neg (a * (4 / 5) + b * (3 / 5))]
      congr 1; ring
    · change |(a • counterU + b • counterV) 2| = |(|a| • counterU + |b| • counterV) (σ 2)|
      rw [hσ2]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, counterU_apply, counterV_apply,
        abs_of_nonneg ha, abs_of_neg hb]
      norm_num
      rw [← abs_neg (a * (1 / 4) + b)]
      congr 1; ring
    · change |(a • counterU + b • counterV) 3| = |(|a| • counterU + |b| • counterV) (σ 3)|
      rw [hσ3]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, counterU_apply, counterV_apply,
        abs_of_nonneg ha, abs_of_neg hb]
      norm_num
      rw [← abs_neg (-(a * (1 / 4)) + b)]
      congr 1; ring
    · change |(a • counterU + b • counterV) 4| = |(|a| • counterU + |b| • counterV) (σ 4)|
      rw [hσ4]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, counterU_apply, counterV_apply,
        abs_of_nonneg ha, abs_of_neg hb]
      norm_num
      rw [← abs_neg (-(a * (4 / 5)) + b * (3 / 5))]
      congr 1; ring
  · refine ⟨σ, fun i ↦ ?_⟩
    fin_cases i
    · change |(a • counterU + b • counterV) 0| = |(|a| • counterU + |b| • counterV) (σ 0)|
      rw [hσ0]
      simp [counterU_apply, counterV_apply, abs_of_neg ha, abs_of_nonneg hb]
    · change |(a • counterU + b • counterV) 1| = |(|a| • counterU + |b| • counterV) (σ 1)|
      rw [hσ1]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, counterU_apply, counterV_apply,
        abs_of_neg ha, abs_of_nonneg hb]
      norm_num
    · change |(a • counterU + b • counterV) 2| = |(|a| • counterU + |b| • counterV) (σ 2)|
      rw [hσ2]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, counterU_apply, counterV_apply,
        abs_of_neg ha, abs_of_nonneg hb]
      norm_num
    · change |(a • counterU + b • counterV) 3| = |(|a| • counterU + |b| • counterV) (σ 3)|
      rw [hσ3]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, counterU_apply, counterV_apply,
        abs_of_neg ha, abs_of_nonneg hb]
      norm_num
    · change |(a • counterU + b • counterV) 4| = |(|a| • counterU + |b| • counterV) (σ 4)|
      rw [hσ4]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, counterU_apply, counterV_apply,
        abs_of_neg ha, abs_of_nonneg hb]
      norm_num
  · refine ⟨Equiv.refl _, fun i ↦ ?_⟩
    have hneg : a • counterU + b • counterV = -(|a| • counterU + |b| • counterV) := by
      ext j
      simp [abs_of_neg ha, abs_of_neg hb]
      ring
    rw [hneg, Equiv.refl_apply, PiLp.neg_apply, abs_neg]

/-- Every nonzero vector `x ∈ counterSpaceV` has at least three coordinates of modulus strictly
greater than `‖x‖ / 2`. -/
theorem three_coords_gt_half_norm_of_mem_counterSpaceV
    {x : PiLp ∞ (fun _ : Fin 5 ↦ ℝ)} (hx_mem : x ∈ counterSpaceV) (hx_ne : x ≠ 0) :
    3 ≤ (Finset.univ.filter fun i : Fin 5 ↦ ‖x‖ / 2 < |x i|).card := by
  classical
  obtain ⟨a, b, rfl⟩ := (mem_counterSpaceV_iff x).1 hx_mem
  set y : PiLp ∞ (fun _ : Fin 5 ↦ ℝ) := |a| • counterU + |b| • counterV
  obtain ⟨τ, hτ⟩ := exists_perm_abs_eq_nonneg a b
  have hnorm_eq : ‖a • counterU + b • counterV‖ = ‖y‖ := by
    rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
    simp_rw [Real.norm_eq_abs]
    refine le_antisymm (ciSup_le fun i ↦ ?_) (ciSup_le fun j ↦ ?_)
    · rw [hτ i]
      exact le_ciSup (Finite.bddAbove_range fun k : Fin 5 ↦ |y k|) (τ i)
    · have hj : |y j| = |(a • counterU + b • counterV) (τ.symm j)| := by
        rw [hτ (τ.symm j), τ.apply_symm_apply]
      rw [hj]
      exact le_ciSup
        (Finite.bddAbove_range fun k : Fin 5 ↦ |(a • counterU + b • counterV) k|) (τ.symm j)
  have hy_ne : y ≠ 0 := by
    intro hy0
    apply hx_ne
    rw [← norm_eq_zero, hnorm_eq, hy0, norm_zero]
  have hcard :
      (Finset.univ.filter fun i : Fin 5 ↦ ‖a • counterU + b • counterV‖ / 2 <
        |(a • counterU + b • counterV) i|).card =
      (Finset.univ.filter fun j : Fin 5 ↦ ‖y‖ / 2 < |y j|).card := by
    refine Finset.card_bij (fun i _ ↦ τ i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rwa [← hnorm_eq, ← hτ i]
    · intro i₁ _ i₂ _ h
      exact τ.injective h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨τ.symm j, ?_, τ.apply_symm_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [hnorm_eq, hτ (τ.symm j), τ.apply_symm_apply]
  rw [hcard]
  exact three_coords_gt_half_norm_nonneg (abs_nonneg a) (abs_nonneg b) hy_ne

/-- For every `n ≥ 3`, `counterSpaceW n` admits no `n` pairwise disjoint nonempty subsets
`A i ⊆ Fin (2 * n)` and unit vectors `w i ∈ counterSpaceW n` satisfying `|w i j| ≤ 1 / 2`
outside `A i`. -/
theorem not_exists_good_partition_counterSpaceW {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∃ (A : Fin n → Finset (Fin (2 * n))) (w : Fin n → PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ)),
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
        (∀ i, (A i).Nonempty) ∧
        (∀ i, w i ∈ counterSpaceW n ∧ ‖w i‖ = 1 ∧ ∀ j ∉ A i, |w i j| ≤ 1 / 2) := by
  classical
  rintro ⟨A, w, hdisj, -, hw⟩
  have : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  have hmax : ∀ i : Fin n, ∃ j : Fin (2 * n), |w i j| = 1 := by
    intro i
    have hex : ∃ j : Fin (2 * n), ‖w i j‖ = ‖w i‖ := by
      rw [PiLp.norm_eq_ciSup]
      exact exists_eq_ciSup_of_finite
    obtain ⟨j, hj⟩ := hex
    exact ⟨j, by rw [← Real.norm_eq_abs, hj, (hw i).2.1]⟩
  let k : Fin n → Fin (2 * n) := fun i ↦ Classical.choose (hmax i)
  have hk_abs : ∀ i : Fin n, |w i (k i)| = 1 := fun i ↦ Classical.choose_spec (hmax i)
  have hk_mem : ∀ i : Fin n, k i ∈ A i := by
    intro i
    by_contra hnot
    linarith [(hw i).2.2 (k i) hnot, hk_abs i]
  have hk_inj : Function.Injective k := by
    intro i₁ i₂ hEq
    by_contra hne
    exact Finset.disjoint_left.1 (hdisj i₁ i₂ hne) (hk_mem i₁) (hEq ▸ hk_mem i₂)
  let S₁ : Finset (Fin n) := Finset.univ.filter fun i ↦ (k i).1 < 5
  let S₂ : Finset (Fin n) := Finset.univ.filter fun i ↦ (k i).1 = 5
  let S₃ : Finset (Fin n) := Finset.univ.filter fun i ↦ 6 ≤ (k i).1
  have hS₂_card : S₂.card ≤ 1 := by
    refine Finset.card_le_one.2 fun i₁ hi₁ i₂ hi₂ ↦ ?_
    simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    exact hk_inj (Fin.ext (hi₁.trans hi₂.symm))
  have hS₃_card : S₃.card ≤ n - 3 := by
    let f : Fin n → ℕ := fun i ↦ ((k i).1 - 6) / 2
    have hf_maps : Set.MapsTo f S₃ (Finset.range (n - 3)) := by
      intro i hi
      simp only [Finset.mem_coe, S₃, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hklt : (k i).1 < 2 * n := (k i).isLt
      simp only [Finset.mem_coe, Finset.mem_range, f]
      omega
    have hf_inj : Set.InjOn f S₃ := by
      intro i₁ hi₁ i₂ hi₂ hEq
      simp only [Finset.mem_coe, S₃, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have hm_lt : ((k i₁).1 - 6) / 2 < n - 3 := by
        have hklt : (k i₁).1 < 2 * n := (k i₁).isLt
        omega
      let m : Fin (n - 3) := ⟨((k i₁).1 - 6) / 2, hm_lt⟩
      let jL : Fin (2 * n) := ⟨2 * m.1 + 6, by omega⟩
      let jR : Fin (2 * n) := ⟨2 * m.1 + 7, by omega⟩
      have hpair_eq : ∀ i : Fin n, 6 ≤ (k i).1 → ((k i).1 - 6) / 2 = m.1 → jL ∈ A i := by
        intro i hi6 him
        have hpair : w i jL = w i jR :=
          ((mem_counterSpaceW_iff hn (w i)).1 (hw i).1).2 m
        have hkLR : k i = jL ∨ k i = jR := by
          have hm_eq : m.1 = ((k i₁).1 - 6) / 2 := rfl
          by_cases hpar : ((k i).1 - 6) % 2 = 0
          · left; exact Fin.ext (by dsimp only [jL]; rw [hm_eq] at him ⊢; omega)
          · right; exact Fin.ext (by dsimp only [jR]; rw [hm_eq] at him ⊢; omega)
        have hval : |w i jL| = 1 := by
          rcases hkLR with hL | hR
          · rw [← hL, hk_abs i]
          · rw [hpair, ← hR, hk_abs i]
        by_contra hnot
        linarith [(hw i).2.2 jL hnot, hval]
      have hjL₁ : jL ∈ A i₁ := hpair_eq i₁ hi₁ rfl
      have hjL₂ : jL ∈ A i₂ := hpair_eq i₂ hi₂ hEq.symm
      by_contra hne
      exact Finset.disjoint_left.1 (hdisj i₁ i₂ hne) hjL₁ hjL₂
    have hle := Finset.card_le_card_of_injOn f hf_maps hf_inj
    simpa [Finset.card_range] using hle
  have hpart : S₁.card + S₂.card + S₃.card = n := by
    have hdisj12 : Disjoint S₁ S₂ := Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ by omega
    have hdisj123 : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_left.2 fun i h12 h3 ↦ by
      simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at h12 h3
      omega
    have hunion : S₁ ∪ S₂ ∪ S₃ = Finset.univ := by
      ext i
      simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      omega
    rw [← Finset.card_union_of_disjoint hdisj12, ← Finset.card_union_of_disjoint hdisj123, hunion,
      Finset.card_univ, Fintype.card_fin]
  have hS₁_gt : 1 < S₁.card := by omega
  obtain ⟨i₁, hi₁, i₂, hi₂, hi₁₂⟩ := Finset.one_lt_card.1 hS₁_gt
  let sub5 : Fin n → PiLp ∞ (fun _ : Fin 5 ↦ ℝ) :=
    fun i ↦ WithLp.toLp ∞ fun r : Fin 5 ↦ w i ⟨r.1, by omega⟩
  have hsub5_spec : ∀ i ∈ S₁,
      3 ≤ (Finset.univ.filter fun r : Fin 5 ↦ 1 / 2 < |sub5 i r|).card := by
    intro i hi
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hmemV : sub5 i ∈ counterSpaceV := ((mem_counterSpaceW_iff hn (w i)).1 (hw i).1).1
    have hnorm1 : ‖sub5 i‖ = 1 := by
      refine le_antisymm ?_ ?_
      · rw [PiLp.norm_eq_ciSup]
        refine ciSup_le fun r ↦ ?_
        change |w i ⟨r.1, by omega⟩| ≤ 1
        rw [← (hw i).2.1]
        exact PiLp.norm_apply_le (w i) ⟨r.1, by omega⟩
      · have hr0 : |sub5 i ⟨(k i).1, hi⟩| = 1 := by
          change |w i ⟨(k i).1, by omega⟩| = 1
          simpa [Fin.ext_iff] using hk_abs i
        rw [← hr0]
        exact PiLp.norm_apply_le (sub5 i) ⟨(k i).1, hi⟩
    have hne : sub5 i ≠ 0 := by
      intro hz
      rw [hz, norm_zero] at hnorm1
      norm_num at hnorm1
    have h3 := three_coords_gt_half_norm_of_mem_counterSpaceV hmemV hne
    simpa [hnorm1] using h3
  let B₁ : Finset (Fin 5) := Finset.univ.filter fun r : Fin 5 ↦ 1 / 2 < |sub5 i₁ r|
  let B₂ : Finset (Fin 5) := Finset.univ.filter fun r : Fin 5 ↦ 1 / 2 < |sub5 i₂ r|
  have hB_disj : Disjoint B₁ B₂ := by
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    simp only [B₁, B₂, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
    have hA₁ : ⟨r.1, by omega⟩ ∈ A i₁ := by
      by_contra hnot
      linarith [(hw i₁).2.2 ⟨r.1, by omega⟩ hnot, hr₁]
    have hA₂ : ⟨r.1, by omega⟩ ∈ A i₂ := by
      by_contra hnot
      linarith [(hw i₂).2.2 ⟨r.1, by omega⟩ hnot, hr₂]
    exact Finset.disjoint_left.1 (hdisj i₁ i₂ hi₁₂) hA₁ hA₂
  have h6 : 6 ≤ (B₁ ∪ B₂).card := by
    rw [Finset.card_union_of_disjoint hB_disj]
    exact Nat.add_le_add (hsub5_spec i₁ hi₁) (hsub5_spec i₂ hi₂)
  have h5 : (B₁ ∪ B₂).card ≤ 5 := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (B₁ ∪ B₂)
  omega

end Counterhigher

/-! ### Column-block condition for projections onto $W_n$ -/

section CombiningWn

private noncomputable def counterLift5 (n : ℕ) :
    PiLp ∞ (fun _ : Fin 5 ↦ ℝ) →ₗ[ℝ] PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ) where
  toFun y := WithLp.toLp ∞ fun k : Fin (2 * n) ↦ if hk : k.1 < 5 then y ⟨k.1, hk⟩ else 0
  map_add' y₁ y₂ := by
    ext k
    simp only [PiLp.add_apply]
    split_ifs <;> simp
  map_smul' c y := by
    ext k
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

private lemma norm_counterLift5_le {n : ℕ} (hn : 3 ≤ n) (y : PiLp ∞ (fun _ : Fin 5 ↦ ℝ)) :
    ‖counterLift5 n y‖ ≤ ‖y‖ := by
  have : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  rw [PiLp.norm_eq_ciSup]
  refine ciSup_le fun k ↦ ?_
  change |if hk : k.1 < 5 then y ⟨k.1, hk⟩ else 0| ≤ ‖y‖
  split_ifs with hk
  · exact PiLp.norm_apply_le y ⟨k.1, hk⟩
  · simp [norm_nonneg y]

private lemma counterLift5_mem_counterSpaceW {n : ℕ} (hn : 3 ≤ n)
    {x : PiLp ∞ (fun _ : Fin 5 ↦ ℝ)} (hx : x ∈ counterSpaceV) :
    counterLift5 n x ∈ counterSpaceW n := by
  rw [mem_counterSpaceW_iff hn]
  refine ⟨?_, fun j ↦ ?_⟩
  · have hsub : WithLp.toLp ∞ (fun i : Fin 5 ↦ counterLift5 n x ⟨i.1, by omega⟩) = x := by
      ext i
      change (if hk : i.1 < 5 then x ⟨i.1, hk⟩ else 0) = x i
      simp [i.isLt]
    rwa [hsub]
  · change (if hk : 2 * j.1 + 6 < 5 then x ⟨2 * j.1 + 6, hk⟩ else 0) =
      if hk : 2 * j.1 + 7 < 5 then x ⟨2 * j.1 + 7, hk⟩ else 0
    split_ifs <;> first | omega | rfl

private noncomputable def counterProj5 (n : ℕ) (hn : 3 ≤ n) :
    PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ) →ₗ[ℝ] PiLp ∞ (fun _ : Fin 5 ↦ ℝ) where
  toFun w := WithLp.toLp ∞ fun i : Fin 5 ↦ w ⟨i.1, by omega⟩
  map_add' w₁ w₂ := by ext i; simp
  map_smul' c w := by ext i; simp

private lemma norm_counterProj5_le {n : ℕ} (hn : 3 ≤ n) (w : PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ)) :
    ‖counterProj5 n hn w‖ ≤ ‖w‖ := by
  rw [PiLp.norm_eq_ciSup]
  refine ciSup_le fun i ↦ ?_
  exact PiLp.norm_apply_le w ⟨i.1, by omega⟩

private lemma counterProj5_counterLift5 {n : ℕ} (hn : 3 ≤ n) (y : PiLp ∞ (fun _ : Fin 5 ↦ ℝ)) :
    counterProj5 n hn (counterLift5 n y) = y := by
  ext i
  change (if hk : i.1 < 5 then y ⟨i.1, hk⟩ else 0) = y i
  simp [i.isLt]

private lemma proj5_comp_apply_eq_sum {n : ℕ} (hn : 3 ≤ n)
    (P : PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ))
    (y : PiLp ∞ (fun _ : Fin 5 ↦ ℝ)) (i : Fin 5) :
    counterProj5 n hn (P (counterLift5 n y)) i =
      ∑ j : Fin 5, P.toPiLpTopMatrix ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ * y j := by
  change P (counterLift5 n y) ⟨i.1, by omega⟩ = _
  rw [P.apply_eq_sum_toPiLpTopMatrix]
  have hsplit :
      ∑ k : Fin (2 * n), P.toPiLpTopMatrix ⟨i.1, by omega⟩ k * counterLift5 n y k =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * n) ↦ k.1 < 5),
        P.toPiLpTopMatrix ⟨i.1, by omega⟩ k * counterLift5 n y k := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (2 * n) ↦ k.1 < 5)]
    have hzero :
        ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * n) ↦ ¬ k.1 < 5),
          P.toPiLpTopMatrix ⟨i.1, by omega⟩ k * counterLift5 n y k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have h0 : counterLift5 n y k = 0 := by
        change (if hlt : k.1 < 5 then y ⟨k.1, hlt⟩ else 0) = 0
        simp [hk]
      rw [h0, mul_zero]
    rw [hzero, add_zero]
  rw [hsplit]
  refine Finset.sum_bij' (fun k hk ↦ ⟨k.1, (Finset.mem_filter.1 hk).2⟩)
    (fun j _ ↦ ⟨j.1, by omega⟩) ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro j _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, j.isLt⟩
  · intro _ _; exact Fin.ext rfl
  · intro _ _; exact Fin.ext rfl
  · intro k hk
    have hk5 : k.1 < 5 := (Finset.mem_filter.1 hk).2
    have hval : counterLift5 n y k = y ⟨k.1, hk5⟩ := by
      change (if hlt : k.1 < 5 then y ⟨k.1, hlt⟩ else 0) = y ⟨k.1, hk5⟩
      simp [hk5]
    rw [hval]

private lemma eq_self_of_isIdempotent_mem_range {N : ℕ}
    (P : PiLp ∞ (fun _ : Fin N ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin N ↦ ℝ))
    (hP_idem : IsIdempotentElem P) {w : PiLp ∞ (fun _ : Fin N ↦ ℝ)}
    (hw : w ∈ LinearMap.range P.toLinearMap) : P w = w := by
  obtain ⟨z, hz⟩ := hw
  change P z = w at hz
  calc P w = P (P z) := by rw [hz]
    _ = (P * P) z := rfl
    _ = P z := by rw [hP_idem.eq]
    _ = w := hz

private lemma hasColumnBlockBound_pair_dichotomy {n : ℕ} (hn : 3 ≤ n)
    (P : PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ))
    (hP_idem : IsIdempotentElem P)
    (hP_range : LinearMap.range P.toLinearMap = counterSpaceW n)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1 / 3) (hP_norm : ‖P‖ ≤ 1 + ε) :
    1 - ε ≤ |P.toPiLpTopMatrix ⟨1, by omega⟩ ⟨0, by omega⟩| +
        |P.toPiLpTopMatrix ⟨1, by omega⟩ ⟨1, by omega⟩| ∨
      1 - ε ≤ |P.toPiLpTopMatrix ⟨4, by omega⟩ ⟨0, by omega⟩| +
        |P.toPiLpTopMatrix ⟨4, by omega⟩ ⟨4, by omega⟩| := by
  let Ptilde : PiLp ∞ (fun _ : Fin 5 ↦ ℝ) →ₗ[ℝ] PiLp ∞ (fun _ : Fin 5 ↦ ℝ) :=
    (counterProj5 n hn).comp (P.toLinearMap.comp (counterLift5 n))
  have hPtilde_mem : ∀ y, Ptilde y ∈ counterSpaceV := by
    intro y
    have hw : P (counterLift5 n y) ∈ counterSpaceW n := by
      rw [← hP_range]
      exact LinearMap.mem_range_self _ _
    exact ((mem_counterSpaceW_iff hn _).1 hw).1
  have hPtilde_self : ∀ x ∈ counterSpaceV, Ptilde x = x := by
    intro x hx
    have hmem : counterLift5 n x ∈ LinearMap.range P.toLinearMap := by
      rw [hP_range]
      exact counterLift5_mem_counterSpaceW hn hx
    change counterProj5 n hn (P (counterLift5 n x)) = x
    rw [eq_self_of_isIdempotent_mem_range P hP_idem hmem, counterProj5_counterLift5]
  have hPtilde_bound : ∀ y, ‖Ptilde y‖ ≤ (1 + ε) * ‖y‖ := by
    intro y
    calc ‖Ptilde y‖
        = ‖counterProj5 n hn (P (counterLift5 n y))‖ := rfl
      _ ≤ ‖P (counterLift5 n y)‖ := norm_counterProj5_le hn _
      _ ≤ ‖P‖ * ‖counterLift5 n y‖ := P.le_opNorm _
      _ ≤ (1 + ε) * ‖y‖ :=
          mul_le_mul hP_norm (norm_counterLift5_le hn y) (norm_nonneg _) (by linarith)
  let z : PiLp ∞ (fun _ : Fin 5 ↦ ℝ) := WithLp.toLp ∞ ![1, 1, 1, -1, -1]
  let e₀ : PiLp ∞ (fun _ : Fin 5 ↦ ℝ) := PiLp.single ∞ 0 1
  let e₁ : PiLp ∞ (fun _ : Fin 5 ↦ ℝ) := PiLp.single ∞ 1 1
  let e₄ : PiLp ∞ (fun _ : Fin 5 ↦ ℝ) := PiLp.single ∞ 4 1
  let y₁ : PiLp ∞ (fun _ : Fin 5 ↦ ℝ) :=
    counterU + (1 / 3 : ℝ) • counterV - (2 / 5 : ℝ) • (e₀ + e₁) - (1 / 4 : ℝ) • z
  let y₂ : PiLp ∞ (fun _ : Fin 5 ↦ ℝ) :=
    -counterU + (1 / 3 : ℝ) • counterV - (2 / 5 : ℝ) • (e₄ - e₀) + (1 / 4 : ℝ) • z
  have hy₁_norm : ‖y₁‖ ≤ 7 / 20 := by
    rw [PiLp.norm_eq_ciSup]
    refine ciSup_le fun i ↦ ?_
    fin_cases i <;> simp [y₁, z, e₀, e₁, counterU_apply, counterV_apply] <;> norm_num
  have hy₂_norm : ‖y₂‖ ≤ 7 / 20 := by
    rw [PiLp.norm_eq_ciSup]
    refine ciSup_le fun i ↦ ?_
    fin_cases i <;> simp [y₂, z, e₀, e₄, counterU_apply, counterV_apply] <;> norm_num
  have hz_norm : ‖z‖ ≤ 1 := by
    rw [PiLp.norm_eq_ciSup]
    refine ciSup_le fun i ↦ ?_
    fin_cases i <;> norm_num [z]
  have hPu : Ptilde counterU = counterU := hPtilde_self _ counterU_mem_counterSpaceV
  have hPv : Ptilde counterV = counterV := hPtilde_self _ counterV_mem_counterSpaceV
  have hPe_sum : ∀ (i : Fin 5) (j : Fin 5),
      Ptilde (PiLp.single ∞ j (1 : ℝ)) i = P.toPiLpTopMatrix ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ := by
    intro i j
    change counterProj5 n hn (P (counterLift5 n (PiLp.single ∞ j (1 : ℝ)))) i = _
    rw [proj5_comp_apply_eq_sum]
    simp [PiLp.single_apply]
  have hPy₁ : Ptilde y₁ 1 =
      1 - 2 / 5 * (P.toPiLpTopMatrix ⟨1, by omega⟩ ⟨0, by omega⟩ +
        P.toPiLpTopMatrix ⟨1, by omega⟩ ⟨1, by omega⟩) - 1 / 4 * (Ptilde z 1) := by
    have hmap : Ptilde y₁ =
        counterU + (1 / 3 : ℝ) • counterV -
          (2 / 5 : ℝ) • (Ptilde e₀ + Ptilde e₁) - (1 / 4 : ℝ) • Ptilde z := by
      simp only [y₁, map_sub, map_add, map_smul, hPu, hPv]
    rw [hmap]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hPe_sum 1 0, hPe_sum 1 1]
    norm_num [counterU_apply, counterV_apply]
  have hPy₂ : Ptilde y₂ 4 =
      1 - 2 / 5 * (-P.toPiLpTopMatrix ⟨4, by omega⟩ ⟨0, by omega⟩ +
        P.toPiLpTopMatrix ⟨4, by omega⟩ ⟨4, by omega⟩) + 1 / 4 * (Ptilde z 4) := by
    have hmap : Ptilde y₂ =
        -counterU + (1 / 3 : ℝ) • counterV -
          (2 / 5 : ℝ) • (Ptilde e₄ - Ptilde e₀) + (1 / 4 : ℝ) • Ptilde z := by
      simp only [y₂, map_add, map_sub, map_neg, map_smul, hPu, hPv]
    rw [hmap]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hPe_sum 4 4, hPe_sum 4 0]
    norm_num [counterU_apply, counterV_apply]
    ring
  have hbound₁ : Ptilde y₁ 1 ≤ 7 / 20 * (1 + ε) := by
    have h1 : |Ptilde y₁ 1| ≤ ‖Ptilde y₁‖ := PiLp.norm_apply_le (Ptilde y₁) 1
    have h2 : ‖Ptilde y₁‖ ≤ (1 + ε) * (7 / 20) :=
      (hPtilde_bound y₁).trans (mul_le_mul_of_nonneg_left hy₁_norm (by linarith))
    linarith [le_abs_self (Ptilde y₁ 1)]
  have hbound₂ : Ptilde y₂ 4 ≤ 7 / 20 * (1 + ε) := by
    have h1 : |Ptilde y₂ 4| ≤ ‖Ptilde y₂‖ := PiLp.norm_apply_le (Ptilde y₂) 4
    have h2 : ‖Ptilde y₂‖ ≤ (1 + ε) * (7 / 20) :=
      (hPtilde_bound y₂).trans (mul_le_mul_of_nonneg_left hy₂_norm (by linarith))
    linarith [le_abs_self (Ptilde y₂ 4)]
  have hPz_rel : Ptilde z 1 - Ptilde z 4 = 8 / 5 * Ptilde z 0 := by
    obtain ⟨a, b, hab⟩ := (mem_counterSpaceV_iff _).1 (hPtilde_mem z)
    have h0 : Ptilde z 0 = a := by
      have h := congrArg (fun x : PiLp ∞ (fun _ : Fin 5 ↦ ℝ) ↦ x 0) hab.symm
      simpa [counterU_apply, counterV_apply] using h
    have h1 : Ptilde z 1 = 4 / 5 * a + 3 / 5 * b := by
      have h := congrArg (fun x : PiLp ∞ (fun _ : Fin 5 ↦ ℝ) ↦ x 1) hab.symm
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, counterU_apply, counterV_apply] at h
      norm_num at h
      linarith
    have h4 : Ptilde z 4 = -(4 / 5) * a + 3 / 5 * b := by
      have h := congrArg (fun x : PiLp ∞ (fun _ : Fin 5 ↦ ℝ) ↦ x 4) hab.symm
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, counterU_apply, counterV_apply] at h
      norm_num at h
      linarith
    linarith
  have hPz₀ : Ptilde z 0 ≤ 1 + ε := by
    have h1 : |Ptilde z 0| ≤ ‖Ptilde z‖ := PiLp.norm_apply_le (Ptilde z) 0
    have h2 : ‖Ptilde z‖ ≤ (1 + ε) * 1 :=
      (hPtilde_bound z).trans (mul_le_mul_of_nonneg_left hz_norm (by linarith))
    linarith [le_abs_self (Ptilde z 0)]
  have hsum :
      2 * (1 - ε) ≤
        (P.toPiLpTopMatrix ⟨1, by omega⟩ ⟨0, by omega⟩ +
          P.toPiLpTopMatrix ⟨1, by omega⟩ ⟨1, by omega⟩) +
        (-P.toPiLpTopMatrix ⟨4, by omega⟩ ⟨0, by omega⟩ +
          P.toPiLpTopMatrix ⟨4, by omega⟩ ⟨4, by omega⟩) := by
    linarith
  rcases le_or_gt (1 - ε)
      (P.toPiLpTopMatrix ⟨1, by omega⟩ ⟨0, by omega⟩ +
        P.toPiLpTopMatrix ⟨1, by omega⟩ ⟨1, by omega⟩) with hL | hL
  · left
    exact hL.trans (add_le_add (le_abs_self _) (le_abs_self _))
  · right
    have hR : 1 - ε ≤
        -P.toPiLpTopMatrix ⟨4, by omega⟩ ⟨0, by omega⟩ +
          P.toPiLpTopMatrix ⟨4, by omega⟩ ⟨4, by omega⟩ := by linarith
    exact hR.trans (add_le_add (neg_le_abs _) (le_abs_self _))

private lemma hasColumnBlockBound_three_set {n : ℕ} (hn : 3 ≤ n)
    (P : PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ))
    (hP_idem : IsIdempotentElem P)
    (hP_range : LinearMap.range P.toLinearMap = counterSpaceW n)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hP_norm : ‖P‖ ≤ 1 + ε)
    {B₀ B₁ : Finset (Fin 5)} (hdisj : Disjoint B₀ B₁) (huniv : B₀ ∪ B₁ = Finset.univ)
    (r₁ : Fin 5) {x : PiLp ∞ (fun _ : Fin 5 ↦ ℝ)} (hx_mem : x ∈ counterSpaceV)
    (hxr₁ : x r₁ = 13 / 4) (hx_B₀ : ∀ j ∈ B₀, |x j| = 1) (hx_B₁ : ∀ j ∈ B₁, |x j| ≤ 13 / 4) :
    1 - ε ≤ ∑ j ∈ B₁, |P.toPiLpTopMatrix ⟨r₁.1, by omega⟩ ⟨j.1, by omega⟩| := by
  have hx_fix : P (counterLift5 n x) = counterLift5 n x := by
    have hmem : counterLift5 n x ∈ LinearMap.range P.toLinearMap := by
      rw [hP_range]
      exact counterLift5_mem_counterSpaceW hn hx_mem
    exact eq_self_of_isIdempotent_mem_range P hP_idem hmem
  have hcoord : counterProj5 n hn (P (counterLift5 n x)) r₁ = 13 / 4 := by
    rw [hx_fix, counterProj5_counterLift5, hxr₁]
  rw [proj5_comp_apply_eq_sum] at hcoord
  have h1 : (13 / 4 : ℝ) ≤
      ∑ j : Fin 5, |P.toPiLpTopMatrix ⟨r₁.1, by omega⟩ ⟨j.1, by omega⟩| * |x j| := by
    calc (13 / 4 : ℝ) = |13 / 4| := by norm_num
      _ = |∑ j : Fin 5, P.toPiLpTopMatrix ⟨r₁.1, by omega⟩ ⟨j.1, by omega⟩ * x j| := by
          rw [hcoord]
      _ ≤ ∑ j : Fin 5, |P.toPiLpTopMatrix ⟨r₁.1, by omega⟩ ⟨j.1, by omega⟩ * x j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin 5, |P.toPiLpTopMatrix ⟨r₁.1, by omega⟩ ⟨j.1, by omega⟩| * |x j| := by
          simp_rw [abs_mul]
  have hB₀ :
      ∑ j ∈ B₀, |P.toPiLpTopMatrix ⟨r₁.1, by omega⟩ ⟨j.1, by omega⟩| * |x j| =
        ∑ j ∈ B₀, |P.toPiLpTopMatrix ⟨r₁.1, by omega⟩ ⟨j.1, by omega⟩| := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hx_B₀ j hj, mul_one]
  have hB₁ :
      ∑ j ∈ B₁, |P.toPiLpTopMatrix ⟨r₁.1, by omega⟩ ⟨j.1, by omega⟩| * |x j| ≤
        (13 / 4 : ℝ) * ∑ j ∈ B₁, |P.toPiLpTopMatrix ⟨r₁.1, by omega⟩ ⟨j.1, by omega⟩| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [mul_comm (13 / 4 : ℝ)]
    exact mul_le_mul_of_nonneg_left (hx_B₁ j hj) (abs_nonneg _)
  have hsplit1 :
      ∑ j : Fin 5, |P.toPiLpTopMatrix ⟨r₁.1, by omega⟩ ⟨j.1, by omega⟩| * |x j| =
        (∑ j ∈ B₀, |P.toPiLpTopMatrix ⟨r₁.1, by omega⟩ ⟨j.1, by omega⟩| * |x j|) +
          ∑ j ∈ B₁, |P.toPiLpTopMatrix ⟨r₁.1, by omega⟩ ⟨j.1, by omega⟩| * |x j| := by
    rw [← huniv, Finset.sum_union hdisj]
  have hsplit2 :
      ∑ j : Fin 5, |P.toPiLpTopMatrix ⟨r₁.1, by omega⟩ ⟨j.1, by omega⟩| =
        (∑ j ∈ B₀, |P.toPiLpTopMatrix ⟨r₁.1, by omega⟩ ⟨j.1, by omega⟩|) +
          ∑ j ∈ B₁, |P.toPiLpTopMatrix ⟨r₁.1, by omega⟩ ⟨j.1, by omega⟩| := by
    rw [← huniv, Finset.sum_union hdisj]
  have hrow5 :
      ∑ j : Fin 5, |P.toPiLpTopMatrix ⟨r₁.1, by omega⟩ ⟨j.1, by omega⟩| ≤
        ∑ k : Fin (2 * n), |P.toPiLpTopMatrix ⟨r₁.1, by omega⟩ k| := by
    let f5 : Fin 5 ↪ Fin (2 * n) :=
      ⟨fun j ↦ ⟨j.1, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hmap :
        ∑ j : Fin 5, |P.toPiLpTopMatrix ⟨r₁.1, by omega⟩ ⟨j.1, by omega⟩| =
          ∑ k ∈ Finset.univ.map f5, |P.toPiLpTopMatrix ⟨r₁.1, by omega⟩ k| :=
      (Finset.sum_map Finset.univ f5
        (fun k ↦ |P.toPiLpTopMatrix ⟨r₁.1, by omega⟩ k|)).symm
    rw [hmap]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _
  have hrow_norm :
      ∑ k : Fin (2 * n), |P.toPiLpTopMatrix ⟨r₁.1, by omega⟩ k| ≤ 1 + ε := by
    have hle := P.sum_norm_toPiLpTopMatrix_le_opNorm ⟨r₁.1, by omega⟩
    simp_rw [Real.norm_eq_abs] at hle
    exact hle.trans hP_norm
  linarith

private lemma hasColumnBlockBound_five_block {n : ℕ} (hn : 3 ≤ n)
    (P : PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ))
    (hP_idem : IsIdempotentElem P)
    (hP_range : LinearMap.range P.toLinearMap = counterSpaceW n)
    {ε : ℝ} (hε₀ : 0 ≤ ε) :
    1 - ε ≤ |P.toPiLpTopMatrix ⟨5, by omega⟩ ⟨5, by omega⟩| := by
  let e₅ : PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ) := counterEmbed n (0, 1, 0)
  have he₅_mem : e₅ ∈ LinearMap.range P.toLinearMap := by
    rw [hP_range]
    exact counterEmbed_mem_counterSpaceW n (0, 1, 0)
  have hPe₅ : P e₅ = e₅ := eq_self_of_isIdempotent_mem_range P hP_idem he₅_mem
  have hcoord5 := congrArg (fun w : PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ) ↦ w ⟨5, by omega⟩) hPe₅
  rw [P.apply_eq_sum_toPiLpTopMatrix, counterEmbed_apply_five hn] at hcoord5
  have hsingle :
      ∑ j : Fin (2 * n), P.toPiLpTopMatrix ⟨5, by omega⟩ j * e₅ j =
        P.toPiLpTopMatrix ⟨5, by omega⟩ ⟨5, by omega⟩ := by
    rw [Finset.sum_eq_single ⟨5, by omega⟩]
    · rw [counterEmbed_apply_five hn, mul_one]
    · intro j _ hj5
      have hj_val : j.1 ≠ 5 := fun h ↦ hj5 (Fin.ext h)
      by_cases hjlt : j.1 < 5
      · have he0 : e₅ j = 0 := by rw [counterEmbed_apply_lt_five _ _ _ hjlt]; simp
        rw [he0, mul_zero]
      · have he0 : e₅ j = 0 := by rw [counterEmbed_apply_ge_six _ _ _ (by omega)]; simp
        rw [he0, mul_zero]
    · simp
  have hp55 : P.toPiLpTopMatrix ⟨5, by omega⟩ ⟨5, by omega⟩ = 1 := by linarith
  rw [hp55, abs_one]
  linarith

private lemma hasColumnBlockBound_pair_block {n : ℕ} (hn : 3 ≤ n)
    (P : PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ))
    (hP_idem : IsIdempotentElem P)
    (hP_range : LinearMap.range P.toLinearMap = counterSpaceW n)
    {ε : ℝ} (hε₀ : 0 ≤ ε) {i : Fin n} (hi3 : 3 ≤ i.1) :
    1 - ε ≤ |P.toPiLpTopMatrix ⟨2 * i.1, by omega⟩ ⟨2 * i.1, by omega⟩| +
      |P.toPiLpTopMatrix ⟨2 * i.1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩| := by
  let m : Fin (n - 3) := ⟨i.1 - 3, by omega⟩
  let t₀ : Fin (n - 3) → ℝ := fun r ↦ if r = m then 1 else 0
  let vm : PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ) := counterEmbed n (0, 0, t₀)
  have hvm_mem : vm ∈ LinearMap.range P.toLinearMap := by
    rw [hP_range]
    exact counterEmbed_mem_counterSpaceW n (0, 0, t₀)
  have hPvm : P vm = vm := eq_self_of_isIdempotent_mem_range P hP_idem hvm_mem
  have hL_eq : (⟨2 * m.1 + 6, by omega⟩ : Fin (2 * n)) = ⟨2 * i.1, by omega⟩ :=
    Fin.ext (by dsimp only [m]; omega)
  have hR_eq : (⟨2 * m.1 + 7, by omega⟩ : Fin (2 * n)) = ⟨2 * i.1 + 1, by omega⟩ :=
    Fin.ext (by dsimp only [m]; omega)
  have hvmL : vm ⟨2 * i.1, by omega⟩ = 1 := by
    rw [← hL_eq, counterEmbed_apply_pair_left]; simp [t₀]
  have hvmR : vm ⟨2 * i.1 + 1, by omega⟩ = 1 := by
    rw [← hR_eq, counterEmbed_apply_pair_right]; simp [t₀]
  have hcoordL :=
    congrArg (fun w : PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ) ↦ w ⟨2 * i.1, by omega⟩) hPvm
  rw [P.apply_eq_sum_toPiLpTopMatrix, hvmL] at hcoordL
  have hsub :
      ∑ j ∈ ({⟨2 * i.1, by omega⟩, ⟨2 * i.1 + 1, by omega⟩} : Finset (Fin (2 * n))),
        P.toPiLpTopMatrix ⟨2 * i.1, by omega⟩ j * vm j =
      P.toPiLpTopMatrix ⟨2 * i.1, by omega⟩ ⟨2 * i.1, by omega⟩ +
        P.toPiLpTopMatrix ⟨2 * i.1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩ := by
    rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp only at this; omega),
      hvmL, hvmR, mul_one, mul_one]
  have hpair_sum :
      ∑ j : Fin (2 * n), P.toPiLpTopMatrix ⟨2 * i.1, by omega⟩ j * vm j =
        P.toPiLpTopMatrix ⟨2 * i.1, by omega⟩ ⟨2 * i.1, by omega⟩ +
          P.toPiLpTopMatrix ⟨2 * i.1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩ := by
    rw [← hsub]
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_).symm
    have hj_neL : j.1 ≠ 2 * i.1 :=
      fun h ↦ hj_not (Finset.mem_insert.2 (Or.inl (Fin.ext h)))
    have hj_neR : j.1 ≠ 2 * i.1 + 1 :=
      fun h ↦ hj_not (Finset.mem_insert_of_mem (Finset.mem_singleton.2 (Fin.ext h)))
    by_cases hj5 : j.1 < 5
    · have h0 : vm j = 0 := by rw [counterEmbed_apply_lt_five _ _ _ hj5]; simp
      rw [h0, mul_zero]
    · by_cases hj6 : j.1 = 5
      · have h0 : vm j = 0 := counterEmbed_apply_eq_five _ _ _ hj6
        rw [h0, mul_zero]
      · have h0 : vm j = 0 := by
          rw [counterEmbed_apply_ge_six _ _ _ (by omega)]
          have hm_ne : (⟨(j.1 - 6) / 2, by omega⟩ : Fin (n - 3)) ≠ m := by
            intro h
            have := congrArg Fin.val h
            dsimp only [m] at this
            omega
          simp [t₀, hm_ne]
        rw [h0, mul_zero]
  have hsum_pair :
      P.toPiLpTopMatrix ⟨2 * i.1, by omega⟩ ⟨2 * i.1, by omega⟩ +
        P.toPiLpTopMatrix ⟨2 * i.1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩ = 1 := by
    linarith
  have htri : (1 : ℝ) ≤
      |P.toPiLpTopMatrix ⟨2 * i.1, by omega⟩ ⟨2 * i.1, by omega⟩| +
        |P.toPiLpTopMatrix ⟨2 * i.1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩| := by
    calc (1 : ℝ)
        = |P.toPiLpTopMatrix ⟨2 * i.1, by omega⟩ ⟨2 * i.1, by omega⟩ +
            P.toPiLpTopMatrix ⟨2 * i.1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩| := by
          rw [hsum_pair, abs_one]
      _ ≤ |P.toPiLpTopMatrix ⟨2 * i.1, by omega⟩ ⟨2 * i.1, by omega⟩| +
            |P.toPiLpTopMatrix ⟨2 * i.1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩| := abs_add_le _ _
  linarith

private lemma hasColumnBlockBound_disjoint {n : ℕ} (hn : 3 ≤ n)
    (A₀_5 A₁_5 : Finset (Fin 5)) (hdisj5 : Disjoint A₀_5 A₁_5) :
    let f5 : Fin 5 ↪ Fin (2 * n) :=
      ⟨fun j ↦ ⟨j.1, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    let A : Fin n → Finset (Fin (2 * n)) := fun i ↦
      if i.1 = 0 then A₀_5.map f5
      else if i.1 = 1 then A₁_5.map f5
      else if i.1 = 2 then {⟨5, by omega⟩}
      else {⟨2 * i.1, by omega⟩, ⟨2 * i.1 + 1, by omega⟩}
    ∀ i j, i ≠ j → Disjoint (A i) (A j) := by
  intro f5 A i j hij
  rw [Finset.disjoint_left]
  intro c hci hcj
  have hij_val : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
  have hc_of_A : ∀ (t : Fin n), c ∈ A t →
      (t.1 = 0 ∧ c.1 < 5 ∧ ∃ r ∈ A₀_5, f5 r = c) ∨
      (t.1 = 1 ∧ c.1 < 5 ∧ ∃ r ∈ A₁_5, f5 r = c) ∨
      (t.1 = 2 ∧ c.1 = 5) ∨
      (3 ≤ t.1 ∧ (c.1 = 2 * t.1 ∨ c.1 = 2 * t.1 + 1)) := by
    intro t hct
    dsimp only [A] at hct
    split_ifs at hct with ht0 ht1 ht2
    · left
      rcases Finset.mem_map.1 hct with ⟨r, hr, rfl⟩
      exact ⟨ht0, r.isLt, r, hr, rfl⟩
    · right; left
      rcases Finset.mem_map.1 hct with ⟨r, hr, rfl⟩
      exact ⟨ht1, r.isLt, r, hr, rfl⟩
    · right; right; left
      rw [Finset.mem_singleton] at hct
      exact ⟨ht2, congrArg Fin.val hct⟩
    · right; right; right
      simp only [Finset.mem_insert, Finset.mem_singleton] at hct
      refine ⟨by omega, ?_⟩
      rcases hct with hL | hR
      · left; exact congrArg Fin.val hL
      · right; exact congrArg Fin.val hR
  rcases hc_of_A i hci with
      ⟨hi0, hci5, r₁, hr₁, rfl⟩ | ⟨hi1, hci5, r₁, hr₁, rfl⟩ | ⟨hi2, hci5⟩ | ⟨hi3, hci⟩ <;>
    rcases hc_of_A j hcj with
      ⟨hj0, hcj5, r₂, hr₂, hr₂eq⟩ | ⟨hj1, hcj5, r₂, hr₂, hr₂eq⟩ | ⟨hj2, hcj5⟩ | ⟨hj3, hcj⟩
  · exact hij_val (by omega)
  · exact Finset.disjoint_left.1 hdisj5 hr₁ (f5.injective hr₂eq.symm ▸ hr₂)
  · exact absurd hcj5 (by simp [f5]; omega)
  · rcases hcj with h | h <;> omega
  · exact Finset.disjoint_left.1 hdisj5 (f5.injective hr₂eq ▸ hr₂) hr₁
  · exact hij_val (by omega)
  · exact absurd hcj5 (by simp [f5]; omega)
  · rcases hcj with h | h <;> omega
  · exact absurd hci5 (by omega)
  · exact absurd hci5 (by omega)
  · exact hij_val (by omega)
  · omega
  · have hc5 : c.1 < 5 := by rw [← hr₂eq]; exact r₂.isLt
    rcases hci with h | h <;> omega
  · have hc5 : c.1 < 5 := by rw [← hr₂eq]; exact r₂.isLt
    rcases hci with h | h <;> omega
  · omega
  · omega

/-- Every projection `P` onto `counterSpaceW n` (`3 ≤ n`) with `‖P‖ ≤ 1 + ε` and
`0 ≤ ε ≤ 1 / 3` satisfies the column-block condition `HasColumnBlockBound P n ε`. -/
theorem hasColumnBlockBound_counterSpaceW {n : ℕ} (hn : 3 ≤ n)
    (P : PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ))
    (hP_idem : IsIdempotentElem P)
    (hP_range : LinearMap.range P.toLinearMap = counterSpaceW n)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1 / 3) (hP_norm : ‖P‖ ≤ 1 + ε) :
    HasColumnBlockBound P n ε := by
  classical
  rw [hasColumnBlockBound_iff]
  have hdich := hasColumnBlockBound_pair_dichotomy hn P hP_idem hP_range hε₀ hε₁ hP_norm
  let cond :=
    1 - ε ≤ |P.toPiLpTopMatrix ⟨1, by omega⟩ ⟨0, by omega⟩| +
      |P.toPiLpTopMatrix ⟨1, by omega⟩ ⟨1, by omega⟩|
  let A₀_5 : Finset (Fin 5) := if cond then {0, 1} else {0, 4}
  let A₁_5 : Finset (Fin 5) := if cond then {2, 3, 4} else {1, 2, 3}
  let k₀_5 : Fin 5 := if cond then 1 else 4
  let k₁_5 : Fin 5 := if cond then 3 else 2
  let f5 : Fin 5 ↪ Fin (2 * n) :=
    ⟨fun j ↦ ⟨j.1, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  let A : Fin n → Finset (Fin (2 * n)) := fun i ↦
    if i.1 = 0 then A₀_5.map f5
    else if i.1 = 1 then A₁_5.map f5
    else if i.1 = 2 then {⟨5, by omega⟩}
    else {⟨2 * i.1, by omega⟩, ⟨2 * i.1 + 1, by omega⟩}
  let k : Fin n → Fin (2 * n) := fun i ↦
    if i.1 = 0 then f5 k₀_5
    else if i.1 = 1 then f5 k₁_5
    else if i.1 = 2 then ⟨5, by omega⟩
    else ⟨2 * i.1, by omega⟩
  have hdisj5 : Disjoint A₀_5 A₁_5 := by dsimp only [A₀_5, A₁_5]; split_ifs <;> decide
  have huniv5 : A₀_5 ∪ A₁_5 = Finset.univ := by dsimp only [A₀_5, A₁_5]; split_ifs <;> decide
  refine ⟨A, k, hasColumnBlockBound_disjoint hn A₀_5 A₁_5 hdisj5, ?_, ?_⟩
  · intro i
    dsimp only [A, k]
    split_ifs with hi0 hi1 hi2
    · have hk₀ : k₀_5 ∈ A₀_5 := by dsimp only [k₀_5, A₀_5]; split_ifs <;> decide
      exact ⟨⟨f5 k₀_5, Finset.mem_map_of_mem f5 hk₀⟩, Finset.mem_map_of_mem f5 hk₀⟩
    · have hk₁ : k₁_5 ∈ A₁_5 := by dsimp only [k₁_5, A₁_5]; split_ifs <;> decide
      exact ⟨⟨f5 k₁_5, Finset.mem_map_of_mem f5 hk₁⟩, Finset.mem_map_of_mem f5 hk₁⟩
    · exact ⟨⟨⟨5, by omega⟩, Finset.mem_singleton_self _⟩, Finset.mem_singleton_self _⟩
    · exact ⟨⟨⟨2 * i.1, by omega⟩, by simp⟩, by simp⟩
  · intro i
    dsimp only [A, k]
    split_ifs with hi0 hi1 hi2
    · rw [Finset.sum_map]
      by_cases hcond : cond
      · simp only [A₀_5, k₀_5, hcond, ↓reduceIte, f5]
        rw [Finset.sum_pair (by decide : (0 : Fin 5) ≠ 1)]
        exact hcond
      · simp only [A₀_5, k₀_5, hcond, ↓reduceIte, f5]
        rw [Finset.sum_pair (by decide : (0 : Fin 5) ≠ 4)]
        exact hdich.resolve_left hcond
    · rw [Finset.sum_map]
      dsimp only [f5]
      by_cases hcond : cond
      · let x : PiLp ∞ (fun _ : Fin 5 ↦ ℝ) := -counterU + (3 : ℝ) • counterV
        have hx_mem : x ∈ counterSpaceV := (mem_counterSpaceV_iff x).2 ⟨-1, 3, by simp [x]⟩
        have hxr₁ : x k₁_5 = 13 / 4 := by
          simp only [k₁_5, hcond, ↓reduceIte, x, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
            smul_eq_mul, counterU_apply, counterV_apply]
          norm_num
        have hx_A₀ : ∀ j ∈ A₀_5, |x j| = 1 := by
          intro j hj
          simp only [A₀_5, hcond, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · simp [x, counterU_apply, counterV_apply]
          · simp [x, counterU_apply, counterV_apply]; norm_num
        have hx_A₁ : ∀ j ∈ A₁_5, |x j| ≤ 13 / 4 := by
          intro j hj
          simp only [A₁_5, hcond, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl | rfl <;> simp [x, counterU_apply, counterV_apply] <;> norm_num
        exact hasColumnBlockBound_three_set hn P hP_idem hP_range hε₀ hP_norm
          hdisj5 huniv5 k₁_5 hx_mem hxr₁ hx_A₀ hx_A₁
      · let x : PiLp ∞ (fun _ : Fin 5 ↦ ℝ) := counterU + (3 : ℝ) • counterV
        have hx_mem : x ∈ counterSpaceV := (mem_counterSpaceV_iff x).2 ⟨1, 3, by simp [x]⟩
        have hxr₁ : x k₁_5 = 13 / 4 := by
          simp only [k₁_5, hcond, ↓reduceIte, x, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            counterU_apply, counterV_apply]
          norm_num
        have hx_A₀ : ∀ j ∈ A₀_5, |x j| = 1 := by
          intro j hj
          simp only [A₀_5, hcond, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · simp [x, counterU_apply, counterV_apply]
          · simp [x, counterU_apply, counterV_apply]; norm_num
        have hx_A₁ : ∀ j ∈ A₁_5, |x j| ≤ 13 / 4 := by
          intro j hj
          simp only [A₁_5, hcond, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl | rfl <;> simp [x, counterU_apply, counterV_apply] <;> norm_num
        exact hasColumnBlockBound_three_set hn P hP_idem hP_range hε₀ hP_norm
          hdisj5 huniv5 k₁_5 hx_mem hxr₁ hx_A₀ hx_A₁
    · rw [Finset.sum_singleton]
      exact hasColumnBlockBound_five_block hn P hP_idem hP_range hε₀
    · rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
      exact hasColumnBlockBound_pair_block hn P hP_idem hP_range hε₀ (by omega)

end CombiningWn

/-! ### Explicit small-norm projection onto $W_n$ -/

section SmallProjectionWn

private noncomputable def counterF : Fin 5 → ℝ :=
  ![2 / 3, 1 / 6, 2 / 15, -(2 / 15), -(1 / 6)]

private noncomputable def counterG : Fin 5 → ℝ :=
  ![0, 1 / 6, 2 / 5, 2 / 5, 1 / 6]

private noncomputable def counterProjMatrixQ : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ counterU i * counterF j + counterV i * counterG j

private noncomputable def counterProjQ :
    PiLp ∞ (fun _ : Fin 5 ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin 5 ↦ ℝ) :=
  ContinuousLinearMap.ofPiLpTopMatrix counterProjMatrixQ

private lemma counterProjQ_apply_coord (y : PiLp ∞ (fun _ : Fin 5 ↦ ℝ)) (i : Fin 5) :
    counterProjQ y i =
      (∑ j : Fin 5, counterF j * y j) * counterU i +
        (∑ j : Fin 5, counterG j * y j) * counterV i := by
  dsimp only [counterProjQ]
  rw [ContinuousLinearMap.ofPiLpTopMatrix_apply]
  simp only [counterProjMatrixQ, Matrix.of_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma norm_counterProjQ_eq : ‖counterProjQ‖ = 13 / 10 := by
  dsimp only [counterProjQ]
  rw [ContinuousLinearMap.opNorm_piLp_top_eq_sup']
  have hrow : ∀ i : Fin 5,
      ∑ j : Fin 5, ‖(ContinuousLinearMap.ofPiLpTopMatrix counterProjMatrixQ).toPiLpTopMatrix i j‖ ≤
        13 / 10 := by
    intro i
    rw [ContinuousLinearMap.toPiLpTopMatrix_ofPiLpTopMatrix, Fin.sum_univ_five]
    fin_cases i <;>
      simp only [counterProjMatrixQ, Matrix.of_apply, counterU_apply, counterV_apply,
        counterF, counterG, Real.norm_eq_abs] <;> norm_num
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ hrow i) ?_
  have hrow2 :
      ∑ j : Fin 5, ‖(ContinuousLinearMap.ofPiLpTopMatrix counterProjMatrixQ).toPiLpTopMatrix 2 j‖ =
        13 / 10 := by
    rw [ContinuousLinearMap.toPiLpTopMatrix_ofPiLpTopMatrix, Fin.sum_univ_five]
    simp only [counterProjMatrixQ, Matrix.of_apply, counterU_apply, counterV_apply,
      counterF, counterG, Real.norm_eq_abs]
    norm_num
  exact hrow2.symm.trans_le
    (Finset.le_sup'
      (fun i : Fin 5 ↦
        ∑ j : Fin 5,
          ‖(ContinuousLinearMap.ofPiLpTopMatrix counterProjMatrixQ).toPiLpTopMatrix i j‖)
      (Finset.mem_univ 2))

private lemma counterProjQ_mem_counterSpaceV (y : PiLp ∞ (fun _ : Fin 5 ↦ ℝ)) :
    counterProjQ y ∈ counterSpaceV := by
  rw [mem_counterSpaceV_iff]
  refine ⟨∑ j : Fin 5, counterF j * y j, ∑ j : Fin 5, counterG j * y j, ?_⟩
  ext i
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
    counterProjQ_apply_coord]

private lemma counterProjQ_eq_self_of_mem {x : PiLp ∞ (fun _ : Fin 5 ↦ ℝ)}
    (hx : x ∈ counterSpaceV) : counterProjQ x = x := by
  obtain ⟨a, b, rfl⟩ := (mem_counterSpaceV_iff x).1 hx
  have hFu : ∑ j : Fin 5, counterF j * counterU j = 1 := by
    rw [Fin.sum_univ_five]
    simp [counterF, counterU_apply]
    norm_num
  have hFv : ∑ j : Fin 5, counterF j * counterV j = 0 := by
    rw [Fin.sum_univ_five]
    simp [counterF, counterV_apply]
  have hGu : ∑ j : Fin 5, counterG j * counterU j = 0 := by
    rw [Fin.sum_univ_five]
    simp [counterG, counterU_apply]
    norm_num
  have hGv : ∑ j : Fin 5, counterG j * counterV j = 1 := by
    rw [Fin.sum_univ_five]
    simp [counterG, counterV_apply]
    norm_num
  have hFx : ∑ j : Fin 5, counterF j * (a • counterU + b • counterV) j = a := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    have h1 : ∑ j : Fin 5, counterF j * (a * counterU j) =
        a * ∑ j : Fin 5, counterF j * counterU j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : ∑ j : Fin 5, counterF j * (b * counterV j) =
        b * ∑ j : Fin 5, counterF j * counterV j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, h2, hFu, hFv, mul_one, mul_zero, add_zero]
  have hGx : ∑ j : Fin 5, counterG j * (a • counterU + b • counterV) j = b := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    have h1 : ∑ j : Fin 5, counterG j * (a * counterU j) =
        a * ∑ j : Fin 5, counterG j * counterU j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : ∑ j : Fin 5, counterG j * (b * counterV j) =
        b * ∑ j : Fin 5, counterG j * counterV j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, h2, hGu, hGv, mul_zero, mul_one, zero_add]
  ext i
  rw [counterProjQ_apply_coord, hFx, hGx]
  simp [add_comm]

private noncomputable def counterProjFun (n : ℕ) (hn : 3 ≤ n) :
    PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ) →ₗ[ℝ] PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ) where
  toFun y :=
    WithLp.toLp ∞ fun k : Fin (2 * n) ↦
      if hk5 : k.1 < 5 then counterProjQ (counterProj5 n hn y) ⟨k.1, hk5⟩
      else if hk6 : k.1 = 5 then y k
      else (y ⟨2 * ((k.1 - 6) / 2) + 6, by omega⟩ + y ⟨2 * ((k.1 - 6) / 2) + 7, by omega⟩) / 2
  map_add' y₁ y₂ := by
    ext k
    simp only [PiLp.add_apply]
    split_ifs with hk5 hk6
    · simp [map_add]
    · rfl
    · ring
  map_smul' c y := by
    ext k
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs with hk5 hk6
    · simp [map_smul]
    · rfl
    · ring

/-- Explicit continuous linear projection `P_n : ℓ_∞^{2n}(ℝ) →L[ℝ] ℓ_∞^{2n}(ℝ)` onto
`Papers.arxiv_2610_06141.counterSpaceW n` (`3 ≤ n`) of operator norm `13 / 10`. -/
noncomputable def counterProj (n : ℕ) (hn : 3 ≤ n) :
    PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ) :=
  (counterProjFun n hn).mkContinuous (13 / 10) fun y ↦ by
    have : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
    rw [PiLp.norm_eq_ciSup]
    refine ciSup_le fun k ↦ ?_
    change |if hk5 : k.1 < 5 then counterProjQ (counterProj5 n hn y) ⟨k.1, hk5⟩
      else if hk6 : k.1 = 5 then y k
      else (y ⟨2 * ((k.1 - 6) / 2) + 6, by omega⟩ +
        y ⟨2 * ((k.1 - 6) / 2) + 7, by omega⟩) / 2| ≤ 13 / 10 * ‖y‖
    split_ifs with hk5 hk6
    · calc |counterProjQ (counterProj5 n hn y) ⟨k.1, hk5⟩|
          ≤ ‖counterProjQ (counterProj5 n hn y)‖ :=
            PiLp.norm_apply_le (counterProjQ (counterProj5 n hn y)) ⟨k.1, hk5⟩
        _ ≤ ‖counterProjQ‖ * ‖counterProj5 n hn y‖ := counterProjQ.le_opNorm _
        _ ≤ 13 / 10 * ‖y‖ := by
            rw [norm_counterProjQ_eq]
            exact mul_le_mul_of_nonneg_left (norm_counterProj5_le hn y) (by norm_num)
    · calc |y k| ≤ ‖y‖ := PiLp.norm_apply_le y k
        _ ≤ 13 / 10 * ‖y‖ := by linarith [norm_nonneg y]
    · have hL : |y ⟨2 * ((k.1 - 6) / 2) + 6, by omega⟩| ≤ ‖y‖ := PiLp.norm_apply_le y _
      have hR : |y ⟨2 * ((k.1 - 6) / 2) + 7, by omega⟩| ≤ ‖y‖ := PiLp.norm_apply_le y _
      have havg :
          |(y ⟨2 * ((k.1 - 6) / 2) + 6, by omega⟩ +
            y ⟨2 * ((k.1 - 6) / 2) + 7, by omega⟩) / 2| ≤ ‖y‖ := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have htri := abs_add_le (y ⟨2 * ((k.1 - 6) / 2) + 6, by omega⟩)
          (y ⟨2 * ((k.1 - 6) / 2) + 7, by omega⟩)
        linarith
      linarith [norm_nonneg y]

/-- Defining coordinate formula for `Papers.arxiv_2610_06141.counterProj`. -/
theorem counterProj_def {n : ℕ} (hn : 3 ≤ n) (y : PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ))
    (k : Fin (2 * n)) :
    counterProj n hn y k =
      if hk5 : k.1 < 5 then
        (∑ j : Fin 5,
          (![2 / 3, 1 / 6, 2 / 15, -(2 / 15), -(1 / 6)] : Fin 5 → ℝ) j * y ⟨j.1, by omega⟩) *
          counterU ⟨k.1, hk5⟩ +
        (∑ j : Fin 5, (![0, 1 / 6, 2 / 5, 2 / 5, 1 / 6] : Fin 5 → ℝ) j * y ⟨j.1, by omega⟩) *
          counterV ⟨k.1, hk5⟩
      else if hk6 : k.1 = 5 then y k
      else (y ⟨2 * ((k.1 - 6) / 2) + 6, by omega⟩ +
        y ⟨2 * ((k.1 - 6) / 2) + 7, by omega⟩) / 2 := by
  change (if hk5 : k.1 < 5 then counterProjQ (counterProj5 n hn y) ⟨k.1, hk5⟩
    else if hk6 : k.1 = 5 then y k
    else (y ⟨2 * ((k.1 - 6) / 2) + 6, by omega⟩ +
      y ⟨2 * ((k.1 - 6) / 2) + 7, by omega⟩) / 2) = _
  split_ifs with hk5 hk6
  · rw [counterProjQ_apply_coord]
    rfl
  · rfl
  · rfl

/-- Evaluation of `Papers.arxiv_2610_06141.counterProj` at indices `k < 5`. -/
theorem counterProj_apply_lt_five {n : ℕ} (hn : 3 ≤ n)
    (y : PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ)) {k : Fin (2 * n)} (hk : k.1 < 5) :
    counterProj n hn y k =
      (∑ j : Fin 5,
        (![2 / 3, 1 / 6, 2 / 15, -(2 / 15), -(1 / 6)] : Fin 5 → ℝ) j * y ⟨j.1, by omega⟩) *
        counterU ⟨k.1, hk⟩ +
      (∑ j : Fin 5, (![0, 1 / 6, 2 / 5, 2 / 5, 1 / 6] : Fin 5 → ℝ) j * y ⟨j.1, by omega⟩) *
        counterV ⟨k.1, hk⟩ := by
  rw [counterProj_def hn y k]
  split_ifs
  rfl

/-- Evaluation of `Papers.arxiv_2610_06141.counterProj` at index `5`. -/
theorem counterProj_apply_five {n : ℕ} (hn : 3 ≤ n)
    (y : PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ)) :
    counterProj n hn y ⟨5, by omega⟩ = y ⟨5, by omega⟩ := by
  rw [counterProj_def hn y ⟨5, by omega⟩]
  split_ifs with hk5 hk6
  · exfalso; dsimp only at hk5; omega
  · rfl
  · exfalso; dsimp only at hk6; omega

/-- Evaluation of `Papers.arxiv_2610_06141.counterProj` at any index `k` with `k.1 = 5`. -/
theorem counterProj_apply_eq_five {n : ℕ} (hn : 3 ≤ n)
    (y : PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ)) {k : Fin (2 * n)} (hk : k.1 = 5) :
    counterProj n hn y k = y k := by
  rw [counterProj_def hn y k]
  split_ifs <;> first | omega | rfl

/-- Evaluation of `Papers.arxiv_2610_06141.counterProj` at the left index `2 * j + 6` of the
`j`-th
repeated pair. -/
theorem counterProj_apply_pair_left {n : ℕ} (hn : 3 ≤ n)
    (y : PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ)) (j : Fin (n - 3)) :
    counterProj n hn y ⟨2 * j.1 + 6, by omega⟩ =
      (y ⟨2 * j.1 + 6, by omega⟩ + y ⟨2 * j.1 + 7, by omega⟩) / 2 := by
  rw [counterProj_def hn y ⟨2 * j.1 + 6, by omega⟩]
  split_ifs with hk5 hk6
  · exfalso; dsimp only at hk5; omega
  · exfalso; dsimp only at hk6; omega
  · have h1 : (⟨2 * ((2 * j.1 + 6 - 6) / 2) + 6, by omega⟩ : Fin (2 * n)) =
        ⟨2 * j.1 + 6, by omega⟩ := Fin.ext (by dsimp only; omega)
    have h2 : (⟨2 * ((2 * j.1 + 6 - 6) / 2) + 7, by omega⟩ : Fin (2 * n)) =
        ⟨2 * j.1 + 7, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [h1, h2]

/-- Evaluation of `Papers.arxiv_2610_06141.counterProj` at the right index `2 * j + 7` of the
`j`-th
repeated pair. -/
theorem counterProj_apply_pair_right {n : ℕ} (hn : 3 ≤ n)
    (y : PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ)) (j : Fin (n - 3)) :
    counterProj n hn y ⟨2 * j.1 + 7, by omega⟩ =
      (y ⟨2 * j.1 + 6, by omega⟩ + y ⟨2 * j.1 + 7, by omega⟩) / 2 := by
  rw [counterProj_def hn y ⟨2 * j.1 + 7, by omega⟩]
  split_ifs with hk5 hk6
  · exfalso; dsimp only at hk5; omega
  · exfalso; dsimp only at hk6; omega
  · have h1 : (⟨2 * ((2 * j.1 + 7 - 6) / 2) + 6, by omega⟩ : Fin (2 * n)) =
        ⟨2 * j.1 + 6, by omega⟩ := Fin.ext (by dsimp only; omega)
    have h2 : (⟨2 * ((2 * j.1 + 7 - 6) / 2) + 7, by omega⟩ : Fin (2 * n)) =
        ⟨2 * j.1 + 7, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [h1, h2]

/-- Evaluation of `Papers.arxiv_2610_06141.counterProj` at indices `6 ≤ k`. -/
theorem counterProj_apply_ge_six {n : ℕ} (hn : 3 ≤ n)
    (y : PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ)) {k : Fin (2 * n)} (hk : 6 ≤ k.1) :
    counterProj n hn y k =
      (y ⟨2 * ((k.1 - 6) / 2) + 6, by omega⟩ + y ⟨2 * ((k.1 - 6) / 2) + 7, by omega⟩) / 2 := by
  rw [counterProj_def hn y k]
  split_ifs <;> first | omega | rfl

/-- Every image `Papers.arxiv_2610_06141.counterProj n hn y` belongs to
`Papers.arxiv_2610_06141.counterSpaceW n`. -/
theorem counterProj_mem_counterSpaceW {n : ℕ} (hn : 3 ≤ n)
    (y : PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ)) :
    counterProj n hn y ∈ counterSpaceW n := by
  rw [mem_counterSpaceW_iff hn]
  refine ⟨?_, fun j ↦ ?_⟩
  · have h5 : WithLp.toLp ∞ (fun i : Fin 5 ↦ counterProj n hn y ⟨i.1, by omega⟩) =
        counterProjQ (counterProj5 n hn y) := by
      ext i
      rw [PiLp.toLp_apply, counterProj_apply_lt_five hn y i.isLt, counterProjQ_apply_coord]
      rfl
    rw [h5]
    exact counterProjQ_mem_counterSpaceV _
  · rw [counterProj_apply_pair_left hn y j, counterProj_apply_pair_right hn y j]

/-- `Papers.arxiv_2610_06141.counterProj n hn` acts as the identity on
`Papers.arxiv_2610_06141.counterSpaceW n`. -/
theorem counterProj_eq_self_of_mem {n : ℕ} (hn : 3 ≤ n)
    {w : PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ)} (hw : w ∈ counterSpaceW n) :
    counterProj n hn w = w := by
  obtain ⟨hwV, hpair⟩ := (mem_counterSpaceW_iff hn w).1 hw
  have hQ : counterProjQ (counterProj5 n hn w) = counterProj5 n hn w :=
    counterProjQ_eq_self_of_mem hwV
  ext k
  by_cases hk5 : k.1 < 5
  · have hk' := congrArg (fun x : PiLp ∞ (fun _ : Fin 5 ↦ ℝ) ↦ x ⟨k.1, hk5⟩) hQ
    rw [counterProj_apply_lt_five hn w hk5]
    have hlhs :
        (∑ j : Fin 5,
            (![2 / 3, 1 / 6, 2 / 15, -(2 / 15), -(1 / 6)] : Fin 5 → ℝ) j * w ⟨j.1, by omega⟩) *
            counterU ⟨k.1, hk5⟩ +
          (∑ j : Fin 5,
            (![0, 1 / 6, 2 / 5, 2 / 5, 1 / 6] : Fin 5 → ℝ) j * w ⟨j.1, by omega⟩) *
            counterV ⟨k.1, hk5⟩ =
          counterProjQ (counterProj5 n hn w) ⟨k.1, hk5⟩ := by
      rw [counterProjQ_apply_coord]; rfl
    rw [hlhs, hk']
    exact congrArg w (Fin.ext rfl)
  · by_cases hk6 : k.1 = 5
    · rw [counterProj_apply_eq_five hn w hk6]
    · rw [counterProj_apply_ge_six hn w (by omega)]
      let j : Fin (n - 3) := ⟨(k.1 - 6) / 2, by omega⟩
      have hj := hpair j
      dsimp only [j] at hj
      rw [← hj]
      have havg : (w ⟨2 * ((k.1 - 6) / 2) + 6, by omega⟩ +
          w ⟨2 * ((k.1 - 6) / 2) + 6, by omega⟩) / 2 =
          w ⟨2 * ((k.1 - 6) / 2) + 6, by omega⟩ := by ring
      rw [havg]
      by_cases hpar : (k.1 - 6) % 2 = 0
      · exact congrArg w (Fin.ext (by dsimp only; omega))
      · rw [hj]
        exact congrArg w (Fin.ext (by dsimp only; omega))

/-- `Papers.arxiv_2610_06141.counterProj n hn` is idempotent. -/
theorem isIdempotentElem_counterProj {n : ℕ} (hn : 3 ≤ n) :
    IsIdempotentElem (counterProj n hn) := by
  rw [IsIdempotentElem]
  ext y k
  change counterProj n hn (counterProj n hn y) k = counterProj n hn y k
  rw [counterProj_eq_self_of_mem hn (counterProj_mem_counterSpaceW hn y)]

/-- The range of `Papers.arxiv_2610_06141.counterProj n hn` equals
`Papers.arxiv_2610_06141.counterSpaceW n`. -/
theorem range_counterProj {n : ℕ} (hn : 3 ≤ n) :
    LinearMap.range (counterProj n hn).toLinearMap = counterSpaceW n := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, rfl⟩
    exact counterProj_mem_counterSpaceW hn y
  · intro w hw
    exact ⟨w, counterProj_eq_self_of_mem hn hw⟩

/-- The operator norm of `Papers.arxiv_2610_06141.counterProj n hn` equals `13 / 10`. -/
theorem norm_counterProj {n : ℕ} (hn : 3 ≤ n) : ‖counterProj n hn‖ = 13 / 10 := by
  refine le_antisymm ?_ ?_
  · exact LinearMap.mkContinuous_norm_le _ (by norm_num) _
  · let y₀ : PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ) := WithLp.toLp ∞ fun _ ↦ 1
    have hy₀_norm : ‖y₀‖ ≤ 1 := by
      have : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
      rw [PiLp.norm_eq_ciSup]
      refine ciSup_le fun _ ↦ ?_
      change |(1 : ℝ)| ≤ 1
      norm_num
    have hy₀_val : counterProj n hn y₀ ⟨2, by omega⟩ = 13 / 10 := by
      rw [counterProj_apply_lt_five hn y₀ (by dsimp only; omega),
        Fin.sum_univ_five, Fin.sum_univ_five]
      simp [y₀, counterU_apply, counterV_apply]
      norm_num
    calc (13 / 10 : ℝ) = |counterProj n hn y₀ ⟨2, by omega⟩| := by rw [hy₀_val]; norm_num
      _ ≤ ‖counterProj n hn y₀‖ := PiLp.norm_apply_le (counterProj n hn y₀) ⟨2, by omega⟩
      _ ≤ ‖counterProj n hn‖ * ‖y₀‖ := (counterProj n hn).le_opNorm y₀
      _ ≤ ‖counterProj n hn‖ * 1 := mul_le_mul_of_nonneg_left hy₀_norm (norm_nonneg _)
      _ = ‖counterProj n hn‖ := mul_one _

/-- For every `n ≥ 3`, there exists a projection `P` onto
`Papers.arxiv_2610_06141.counterSpaceW n` with
operator norm `‖P‖ = 13 / 10`. -/
theorem exists_proj_counterSpaceW_norm_eq {n : ℕ} (hn : 3 ≤ n) :
    ∃ P : PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ),
      IsIdempotentElem P ∧ LinearMap.range P.toLinearMap = counterSpaceW n ∧ ‖P‖ = 13 / 10 :=
  ⟨counterProj n hn, isIdempotentElem_counterProj hn, range_counterProj hn, norm_counterProj hn⟩

end SmallProjectionWn

end Papers.arxiv_2610_06141
