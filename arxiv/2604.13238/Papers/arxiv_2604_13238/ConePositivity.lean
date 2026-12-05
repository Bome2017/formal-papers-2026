/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifeng Huang (with appendix by Kenny Lau),
   "A quadratic form generalization of rational dinv", arXiv:2604.13238 (v1),
   https://arxiv.org/abs/2604.13238.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2604_13238.BilinearSum

import Mathlib.Algebra.Order.Chebyshev

/-!
# Cone Decomposition, Effective Positive Definiteness, and Lattice-Point Finiteness

This module completes the formalization of `arXiv:2604.13238v1` (*"A quadratic form generalization
of rational dinv"*) by proving the conical decomposition of decreasing vectors, positive
semidefiniteness of the symmetrized bilinear form $B$ on $C_{\mathbb{R}}$, the effective
$L_\infty$-lower bound for $Q$, finiteness of lattice points of bounded norm or quadratic form,
the `(5, 7)` maximum-hook benchmark, and a concrete non-indicator strictly positive antitone joint
witness at `(4, 5)`.

## Main declarations

- `Papers.arxiv_2604_13238.lem_decompose_strictAnti`,
  `Papers.arxiv_2604_13238.lem_decompose_strictMono`,
  `Papers.arxiv_2604_13238.lem_decompose`: level-set layer-cake decomposition of any vector
  $\mathbf{n} \in C_{\mathbb{R}}$ into $0 \le k \le |G|$ nonempty (strictly nested) subdiagrams with
  positive coefficients.
- `Papers.arxiv_2604_13238.norm_eq_apply_gapMaxCell`: identification of $\|\mathbf{n}\|_\infty$
  with the southwest corner coordinate $\mathbf{n}((0, 0))$ on $C_{\mathbb{R}}$.
- `Papers.arxiv_2604_13238.gapBilinForm_nonneg_of_mem_decreasingCone`,
  `Papers.arxiv_2604_13238.gapQuadForm_nonneg_of_mem_decreasingCone`,
  `Papers.arxiv_2604_13238.gapQuadForm_ge_norm_sq_div_card`,
  `Papers.arxiv_2604_13238.gapQuadForm_pos_of_mem_decreasingCone_ne_zero`,
  `Papers.arxiv_2604_13238.thm_pos_def`: positive semidefiniteness of $B$ on $C_{\mathbb{R}}$,
  effective bound $Q(\mathbf{n}) \ge \frac{1}{|G|} \|\mathbf{n}\|_\infty^2$, and strict positive
  definiteness of $Q$ on $C_{\mathbb{R}}$.
- `Papers.arxiv_2604_13238.norm_le_sqrt_mul_card_of_gapQuadForm_le`,
  `Papers.arxiv_2604_13238.finite_int_decreasingCone_norm_le`,
  `Papers.arxiv_2604_13238.finite_int_decreasingCone_gapQuadForm_le`,
  `Papers.arxiv_2604_13238.finite_int_decreasingCone_gapQuadForm_eq`: the $L_\infty$ cutoff bound
  $\|\mathbf{n}\|_\infty \le \sqrt{N|G|}$ and finiteness of $\mathbb{Z}^G \cap C_{\mathbb{R}}$
  vectors with bounded norm or with $Q(\mathbf{n}) \le N$ or $Q(\mathbf{n}) = N$.
- `Papers.arxiv_2604_13238.figure3_main_bijection_five_seven` and
  `Papers.arxiv_2604_13238.joint_witness_four_five`: concrete verification of the `(5, 7)`
  maximum hook example and a non-indicator strictly positive antitone joint witness at `(4, 5)`.

## Source correspondence

Source file: `quadratic-form-dinv.tex`

- Section 1 (Theorem 1.3, lines 56–66, 103–112): `thm_pos_def`,
  `gapBilinForm_nonneg_of_mem_decreasingCone`, `gapQuadForm_nonneg_of_mem_decreasingCone`,
  `gapQuadForm_ge_norm_sq_div_card`, `gapQuadForm_pos_of_mem_decreasingCone_ne_zero`,
  `norm_le_sqrt_mul_card_of_gapQuadForm_le`, `finite_int_decreasingCone_norm_le`,
  `finite_int_decreasingCone_gapQuadForm_le`, `finite_int_decreasingCone_gapQuadForm_eq`.
- Section 3.2 (Figure 3, lines 262–305): `figure3_main_bijection_five_seven`.
- Section 5 (Lemma 5.1, lines 438–470): `lem_decompose_strictAnti`,
  `lem_decompose_strictMono`, `lem_decompose`, `norm_eq_apply_gapMaxCell`, `thm_pos_def`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2604_13238

/-! ### Level-set conical decomposition of `decreasingCone` -/

private lemma sum_prefix_layer_diff {k : ℕ} (c : Fin k → ℝ) (m : ℕ) (hm : m < k) :
    (∑ i : Fin k,
      if i.1 ≤ m then
        if i.1 = 0 then c i
        else c i - c ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩
      else 0) = c ⟨m, hm⟩ := by
  induction m with
  | zero =>
    have hsingle :
        (∑ i : Fin k,
          if i.1 ≤ 0 then
            if i.1 = 0 then c i
            else c i - c ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩
          else 0) = c ⟨0, hm⟩ := by
      rw [Finset.sum_eq_single ⟨0, hm⟩]
      · simp
      · intro i _ hne
        have hi0 : i.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
        have hle : ¬ i.1 ≤ 0 := by omega
        simp [hle]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    exact hsingle
  | succ m ih =>
    have hm_lt : m < k := Nat.lt_of_succ_lt hm
    have hsplit :
        (∑ i : Fin k,
          if i.1 ≤ m + 1 then
            if i.1 = 0 then c i
            else c i - c ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩
          else 0) =
          (∑ i : Fin k,
            if i.1 ≤ m then
              if i.1 = 0 then c i
              else c i - c ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩
            else 0) +
          (∑ i : Fin k,
            if i.1 = m + 1 then
              if i.1 = 0 then c i
              else c i - c ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩
            else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h1 : i.1 ≤ m
      · have h2 : i.1 ≤ m + 1 := Nat.le_succ_of_le h1
        have hne : i.1 ≠ m + 1 := by omega
        simp [h1, h2, hne]
      · by_cases heq : i.1 = m + 1
        · simp [heq]
        · have h2 : ¬ i.1 ≤ m + 1 := by omega
          simp [h1, h2, heq]
    have htail :
        (∑ i : Fin k,
          if i.1 = m + 1 then
            if i.1 = 0 then c i
            else c i - c ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩
          else 0) = c ⟨m + 1, hm⟩ - c ⟨m, hm_lt⟩ := by
      rw [Finset.sum_eq_single ⟨m + 1, hm⟩]
      · simp
      · intro i _ hne
        have hi : i.1 ≠ m + 1 := fun h ↦ hne (Fin.ext h)
        simp [hi]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    rw [hsplit, ih hm_lt, htail]
    ring

/-- Strictly nested antitone layer-cake decomposition of any `n ∈ decreasingCone a b`: produces
`0 ≤ k ≤ |G|`, a strictly antitone sequence of nonempty subdiagrams `D : Fin k → YoungDiagram`, and
positive scalars `lam : Fin k → ℝ` summing to `n`. -/
theorem lem_decompose_strictAnti {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b)
    {n : ↥(gapDiagram a b) → ℝ} (hn : n ∈ decreasingCone a b) :
    ∃ (k : ℕ) (D : Fin k → YoungDiagram) (lam : Fin k → ℝ),
      k ≤ (gapDiagram a b).cells.card ∧
      StrictAnti D ∧
      (∀ i, D i ≠ ⊥ ∧ D i ≤ gapDiagram a b) ∧
      (∀ i, 0 < lam i) ∧
      n = ∑ i : Fin k, lam i • gapIndicator a b (D i) := by
  classical
  let vals : Finset ℝ := (Finset.univ.image n).filter (0 < ·)
  let k : ℕ := vals.card
  let c : Fin k ↪o ℝ := vals.orderEmbOfFin rfl
  let lam : Fin k → ℝ := fun i ↦
    if i.1 = 0 then c i
    else c i - c ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩
  let D : Fin k → YoungDiagram := fun i ↦
    { cells := (gapDiagram a b).cells.filter fun g ↦ ∃ hg : g ∈ gapDiagram a b, c i ≤ n ⟨g, hg⟩
      isLowerSet := by
        intro g₁ g₂ hle hg₁
        simp only [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells] at hg₁ ⊢
        have hg₂G : g₂ ∈ gapDiagram a b := (gapDiagram a b).isLowerSet hle hg₁.1
        refine ⟨hg₂G, hg₂G, ?_⟩
        rcases hg₁.2 with ⟨hg₁G, hge⟩
        have hanti := ((mem_decreasingCone_iff_antitone ha hb hcop).mp hn).2
        have hsub : (⟨g₂, hg₂G⟩ : ↥(gapDiagram a b)) ≤ ⟨g₁, hg₁G⟩ := hle
        exact le_trans hge (hanti hsub) }
  have hc_mem : ∀ i : Fin k, c i ∈ vals := fun i ↦ vals.orderEmbOfFin_mem rfl i
  have hD_mem_iff : ∀ (i : Fin k) (g : ↥(gapDiagram a b)), g.1 ∈ D i ↔ c i ≤ n g := by
    intro i g
    change g.1 ∈ (gapDiagram a b).cells.filter _ ↔ c i ≤ n g
    rw [Finset.mem_filter, YoungDiagram.mem_cells]
    exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨g.2, g.2, h⟩⟩
  have hk_le : k ≤ (gapDiagram a b).cells.card := by
    calc k = vals.card := rfl
      _ ≤ (Finset.univ.image n).card := Finset.card_filter_le _ _
      _ ≤ (Finset.univ : Finset ↥(gapDiagram a b)).card := Finset.card_image_le
      _ = (gapDiagram a b).cells.card := Fintype.card_coe _
  have hD_strictAnti : StrictAnti D := by
    intro i j hij
    refine lt_of_le_of_ne ?_ ?_
    · intro g hg
      change g ∈ (gapDiagram a b).cells.filter _ at hg ⊢
      rw [Finset.mem_filter, YoungDiagram.mem_cells] at hg ⊢
      rcases hg with ⟨hgG, hgG', hge⟩
      exact ⟨hgG, hgG', le_trans (c.monotone hij.le) hge⟩
    · intro heq
      have hci_vals : c i ∈ vals := hc_mem i
      simp only [vals, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hci_vals
      rcases hci_vals with ⟨⟨g, hng⟩, _⟩
      have hmem_i : g.1 ∈ D i := (hD_mem_iff i g).mpr hng.ge
      have hmem_j : g.1 ∈ D j := heq ▸ hmem_i
      have hlt_c : c i < c j := c.strictMono hij
      have hle_j : c j ≤ n g := (hD_mem_iff j g).mp hmem_j
      linarith
  have hD_props : ∀ i : Fin k, D i ≠ ⊥ ∧ D i ≤ gapDiagram a b := by
    intro i
    refine ⟨?_, ?_⟩
    · have hci_vals : c i ∈ vals := hc_mem i
      simp only [vals, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hci_vals
      rcases hci_vals with ⟨⟨g, hng⟩, _⟩
      intro hbot
      have hmem : g.1 ∈ D i := (hD_mem_iff i g).mpr hng.ge
      rw [hbot] at hmem
      exact YoungDiagram.notMem_bot _ hmem
    · intro g hg
      change g ∈ (gapDiagram a b).cells.filter _ at hg
      exact (Finset.mem_filter.mp hg).1
  have hlam_pos : ∀ i : Fin k, 0 < lam i := by
    intro i
    dsimp only [lam]
    split_ifs with h0
    · exact (Finset.mem_filter.mp (hc_mem i)).2
    · have hlt_idx : (⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ : Fin k) < i := by
        rw [Fin.lt_def]; dsimp only; omega
      exact sub_pos.mpr (c.strictMono hlt_idx)
  refine ⟨k, D, lam, hk_le, hD_strictAnti, hD_props, hlam_pos, ?_⟩
  ext g
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, gapIndicator_apply]
  rcases eq_or_lt_of_le (hn.1 g) with hzero | hpos
  · rw [← hzero]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hnot : g.1 ∉ D i := by
      rw [hD_mem_iff i g, ← hzero]
      have hci_pos : 0 < c i := (Finset.mem_filter.mp (hc_mem i)).2
      linarith
    simp [hnot]
  · have hmem_vals : n g ∈ vals :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem n (Finset.mem_univ g), hpos⟩
    have hrange := vals.range_orderEmbOfFin rfl
    have hmem_range : n g ∈ Set.range c := by rw [hrange]; exact hmem_vals
    rcases hmem_range with ⟨j, hj⟩
    have hsum_eq :
        (∑ i : Fin k, lam i * if g.1 ∈ D i then (1 : ℝ) else 0) =
          ∑ i : Fin k, if i.1 ≤ j.1 then lam i else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hiff : g.1 ∈ D i ↔ i.1 ≤ j.1 := by
        rw [hD_mem_iff i g, ← hj, OrderEmbedding.le_iff_le]
        exact Fin.le_iff_val_le_val
      by_cases hi : i.1 ≤ j.1
      · have hmemD : g.1 ∈ D i := hiff.mpr hi
        simp [hi, hmemD]
      · have hnotD : g.1 ∉ D i := fun h ↦ hi (hiff.mp h)
        simp [hi, hnotD]
    have hlam_sum : (∑ i : Fin k, if i.1 ≤ j.1 then lam i else 0) = c j := by
      dsimp only [lam]
      exact sum_prefix_layer_diff c j.1 j.2
    rw [hsum_eq, hlam_sum, hj]

/-- Strictly nested monotone layer-cake decomposition of any `n ∈ decreasingCone a b`: produces
`0 ≤ k ≤ |G|`, a strictly monotone sequence of nonempty subdiagrams `D : Fin k → YoungDiagram`, and
positive scalars `lam : Fin k → ℝ` summing to `n`. -/
theorem lem_decompose_strictMono {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b)
    {n : ↥(gapDiagram a b) → ℝ} (hn : n ∈ decreasingCone a b) :
    ∃ (k : ℕ) (D : Fin k → YoungDiagram) (lam : Fin k → ℝ),
      k ≤ (gapDiagram a b).cells.card ∧
      StrictMono D ∧
      (∀ i, D i ≠ ⊥ ∧ D i ≤ gapDiagram a b) ∧
      (∀ i, 0 < lam i) ∧
      n = ∑ i : Fin k, lam i • gapIndicator a b (D i) := by
  obtain ⟨k, D, lam, hk_le, hanti, hprops, hpos, hsum⟩ :=
    lem_decompose_strictAnti ha hb hcop hn
  refine ⟨k, fun i ↦ D i.rev, fun i ↦ lam i.rev, hk_le, ?_,
    fun i ↦ hprops i.rev, fun i ↦ hpos i.rev, ?_⟩
  · intro i j hij
    exact hanti (Fin.rev_lt_rev.mpr hij)
  · rw [hsum]
    exact (Equiv.sum_comp Fin.revPerm fun i ↦ lam i • gapIndicator a b (D i)).symm

/-- Canonical conical decomposition of any `n ∈ decreasingCone a b` into `0 ≤ k ≤ |G|` nonempty
subdiagrams `D_i ≤ gapDiagram a b` with positive coefficients `λ_i > 0`. -/
theorem lem_decompose {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b)
    {n : ↥(gapDiagram a b) → ℝ} (hn : n ∈ decreasingCone a b) :
    ∃ (k : ℕ) (D : Fin k → YoungDiagram) (lam : Fin k → ℝ),
      k ≤ (gapDiagram a b).cells.card ∧
      (∀ i, D i ≠ ⊥ ∧ D i ≤ gapDiagram a b) ∧
      (∀ i, 0 < lam i) ∧
      n = ∑ i : Fin k, lam i • gapIndicator a b (D i) := by
  obtain ⟨k, D, lam, hk_le, _, hprops, hpos, hsum⟩ :=
    lem_decompose_strictMono ha hb hcop hn
  exact ⟨k, D, lam, hk_le, hprops, hpos, hsum⟩

/-! ### Bilinear semidefiniteness and effective positive definiteness (`thm:pos-def`) -/

private lemma gapBilinForm_sum_smul_indicator {a b : ℕ} (ha : 0 < a) (hab : a < b)
    {k l : ℕ} (D : Fin k → YoungDiagram) (E : Fin l → YoungDiagram)
    (hD : ∀ i, D i ≤ gapDiagram a b) (hE : ∀ j, E j ≤ gapDiagram a b)
    (lam : Fin k → ℝ) (mu : Fin l → ℝ) :
    gapBilinForm a b
        (∑ i : Fin k, lam i • gapIndicator a b (D i))
        (∑ j : Fin l, mu j • gapIndicator a b (E j)) =
      ∑ i : Fin k, ∑ j : Fin l, lam i * mu j * crossDinv a b (D i) (E j) := by
  rw [map_sum]
  simp only [LinearMap.sum_apply, map_sum, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [gapBilinForm_indicator_eq_crossDinv ha hab (hD i) (hE j)]
  ring

/-- Positive semidefiniteness of the symmetric bilinear form `gapBilinForm` on
`decreasingCone a b`. -/
theorem gapBilinForm_nonneg_of_mem_decreasingCone {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (hcop : a.Coprime b) {n n' : ↥(gapDiagram a b) → ℝ}
    (hn : n ∈ decreasingCone a b) (hn' : n' ∈ decreasingCone a b) :
    0 ≤ gapBilinForm a b n n' := by
  have hb : 0 < b := lt_trans ha hab
  obtain ⟨k, D, lam, _, hD, hlam, rfl⟩ := lem_decompose ha hb hcop hn
  obtain ⟨l, E, mu, _, hE, hmu, rfl⟩ := lem_decompose ha hb hcop hn'
  rw [gapBilinForm_sum_smul_indicator ha hab D E (fun i ↦ (hD i).2) (fun j ↦ (hE j).2) lam mu]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  exact mul_nonneg (mul_nonneg (hlam i).le (hmu j).le) (crossDinv_nonneg a b (D i) (E j))

/-- Nonnegativity of `gapQuadForm` on `decreasingCone a b`. -/
theorem gapQuadForm_nonneg_of_mem_decreasingCone {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (hcop : a.Coprime b) {n : ↥(gapDiagram a b) → ℝ} (hn : n ∈ decreasingCone a b) :
    0 ≤ gapQuadForm a b n := by
  rw [← gapBilinForm_self]
  exact gapBilinForm_nonneg_of_mem_decreasingCone ha hab hcop hn hn

/-- For `1 < a < b` coprime, the $L_\infty$-norm of any `n ∈ decreasingCone a b` equals its value
at the southwest corner `gapMaxCell a b ha hab`. -/
theorem norm_eq_apply_gapMaxCell {a b : ℕ} (ha : 1 < a) (hab : a < b) (hcop : a.Coprime b)
    {n : ↥(gapDiagram a b) → ℝ} (hn : n ∈ decreasingCone a b) :
    ‖n‖ = n (gapMaxCell a b ha hab) := by
  have hmax_nn : 0 ≤ n (gapMaxCell a b ha hab) := hn.1 _
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg hmax_nn]
    intro c
    rw [Real.norm_of_nonneg (hn.1 c)]
    exact hn.2 c (gapMaxCell a b ha hab) (gapLe_gapMaxCell ha hab hcop c)
  · have hle := norm_le_pi_norm n (gapMaxCell a b ha hab)
    rwa [Real.norm_of_nonneg hmax_nn] at hle

/-- Effective positive definiteness bound: for `1 < a < b` coprime and `n ∈ decreasingCone a b`,
$\frac{1}{|G|} \|\mathbf{n}\|_\infty^2 \le Q(\mathbf{n})$. -/
theorem gapQuadForm_ge_norm_sq_div_card {a b : ℕ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) {n : ↥(gapDiagram a b) → ℝ} (hn : n ∈ decreasingCone a b) :
    (1 / ((gapDiagram a b).cells.card : ℝ)) * ‖n‖ ^ 2 ≤ gapQuadForm a b n := by
  have ha0 : 0 < a := lt_trans Nat.zero_lt_one ha
  have hb0 : 0 < b := lt_trans ha0 hab
  obtain ⟨k, D, lam, hk_le, hD, hlam, hn_eq⟩ := lem_decompose ha0 hb0 hcop hn
  have hQ_ge_sum_sq : ∑ i : Fin k, lam i ^ 2 ≤ gapQuadForm a b n := by
    rw [← gapBilinForm_self, hn_eq,
      gapBilinForm_sum_smul_indicator ha0 hab D D (fun i ↦ (hD i).2) (fun i ↦ (hD i).2) lam lam]
    have hdiag :
        (∑ i : Fin k, lam i * lam i * crossDinv a b (D i) (D i)) ≤
          ∑ i : Fin k, ∑ j : Fin k, lam i * lam j * crossDinv a b (D i) (D j) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact Finset.single_le_sum
        (fun j _ ↦ mul_nonneg (mul_nonneg (hlam i).le (hlam j).le)
          (crossDinv_nonneg a b (D i) (D j)))
        (Finset.mem_univ i)
    have hsq : ∑ i : Fin k, lam i ^ 2 ≤ ∑ i : Fin k, lam i * lam i * crossDinv a b (D i) (D i) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hdinv : (1 : ℝ) ≤ crossDinv a b (D i) (D i) := by
        rw [crossDinv_self]
        exact_mod_cast one_le_dinv_of_ne_bot ha0 hab (hD i).1
      have hsq_nn : 0 ≤ lam i ^ 2 := sq_nonneg (lam i)
      nlinarith
    exact le_trans hsq hdiag
  have hnorm_sum : ‖n‖ = ∑ i : Fin k, lam i := by
    rw [norm_eq_apply_gapMaxCell ha hab hcop hn, hn_eq, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h00 : (0, 0) ∈ D i := zero_zero_mem_of_ne_bot (hD i).1
    simp only [Pi.smul_apply, smul_eq_mul, gapIndicator_apply, coe_gapMaxCell, h00, ↓reduceIte,
      mul_one]
  have hcs : ‖n‖ ^ 2 ≤ (k : ℝ) * ∑ i : Fin k, lam i ^ 2 := by
    rw [hnorm_sum]
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin k))) (f := lam)
    simpa only [Finset.card_univ, Fintype.card_fin] using h
  have hk_real : (k : ℝ) ≤ ((gapDiagram a b).cells.card : ℝ) := by exact_mod_cast hk_le
  have hcard_pos : (0 : ℝ) < ((gapDiagram a b).cells.card : ℝ) := by
    exact_mod_cast gapDiagram_card_pos ha hab
  have hsum_nn : 0 ≤ ∑ i : Fin k, lam i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (lam i)
  have hmul : ‖n‖ ^ 2 ≤ ((gapDiagram a b).cells.card : ℝ) * gapQuadForm a b n := by
    calc ‖n‖ ^ 2 ≤ (k : ℝ) * ∑ i : Fin k, lam i ^ 2 := hcs
      _ ≤ ((gapDiagram a b).cells.card : ℝ) * ∑ i : Fin k, lam i ^ 2 :=
        mul_le_mul_of_nonneg_right hk_real hsum_nn
      _ ≤ ((gapDiagram a b).cells.card : ℝ) * gapQuadForm a b n :=
        mul_le_mul_of_nonneg_left hQ_ge_sum_sq hcard_pos.le
  rw [one_div, inv_mul_le_iff₀ hcard_pos]
  exact hmul

/-- Strict positive definiteness of `gapQuadForm` on `decreasingCone a b`: for `1 < a < b` coprime,
nonzero vectors `n ∈ decreasingCone a b` satisfy `0 < gapQuadForm a b n`. -/
theorem gapQuadForm_pos_of_mem_decreasingCone_ne_zero {a b : ℕ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) {n : ↥(gapDiagram a b) → ℝ} (hn : n ∈ decreasingCone a b) (hne : n ≠ 0) :
    0 < gapQuadForm a b n := by
  have hcard_pos : (0 : ℝ) < ((gapDiagram a b).cells.card : ℝ) := by
    exact_mod_cast gapDiagram_card_pos ha hab
  have hnorm_pos : 0 < ‖n‖ := norm_pos_iff.mpr hne
  have hlb : 0 < (1 / ((gapDiagram a b).cells.card : ℝ)) * ‖n‖ ^ 2 := by positivity
  exact lt_of_lt_of_le hlb (gapQuadForm_ge_norm_sq_div_card ha hab hcop hn)

/-- Combined effective positive definiteness package on `decreasingCone a b`: for `1 < a < b`
coprime, `gapBilinForm` is nonnegative on pairs in `decreasingCone a b`, `gapQuadForm` is
nonnegative on `decreasingCone a b`, and $\frac{1}{|G|} \|\mathbf{n}\|_\infty^2 \le Q(\mathbf{n})$.
-/
theorem thm_pos_def {a b : ℕ} (ha : 1 < a) (hab : a < b) (hcop : a.Coprime b) :
    (∀ n ∈ decreasingCone a b, ∀ n' ∈ decreasingCone a b, 0 ≤ gapBilinForm a b n n') ∧
      (∀ n ∈ decreasingCone a b,
        0 ≤ gapQuadForm a b n ∧
          (1 / ((gapDiagram a b).cells.card : ℝ)) * ‖n‖ ^ 2 ≤ gapQuadForm a b n) := by
  have ha0 : 0 < a := lt_trans Nat.zero_lt_one ha
  exact ⟨fun n hn n' hn' ↦ gapBilinForm_nonneg_of_mem_decreasingCone ha0 hab hcop hn hn',
    fun n hn ↦ ⟨gapQuadForm_nonneg_of_mem_decreasingCone ha0 hab hcop hn,
      gapQuadForm_ge_norm_sq_div_card ha hab hcop hn⟩⟩

/-! ### Lattice-point norm bound and coefficient finiteness -/

/-- For `1 < a < b` coprime, `n ∈ decreasingCone a b`, and `gapQuadForm a b n ≤ N`, the $L_\infty$
norm satisfies $\|\mathbf{n}\|_\infty \le \sqrt{N |G|}$. -/
theorem norm_le_sqrt_mul_card_of_gapQuadForm_le {a b : ℕ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) {n : ↥(gapDiagram a b) → ℝ} (hn : n ∈ decreasingCone a b) {N : ℝ}
    (hQ : gapQuadForm a b n ≤ N) :
    ‖n‖ ≤ Real.sqrt (N * ((gapDiagram a b).cells.card : ℝ)) := by
  have hcard_pos : (0 : ℝ) < ((gapDiagram a b).cells.card : ℝ) := by
    exact_mod_cast gapDiagram_card_pos ha hab
  have hbound := gapQuadForm_ge_norm_sq_div_card ha hab hcop hn
  rw [one_div, inv_mul_le_iff₀ hcard_pos] at hbound
  have hsq_le : ‖n‖ ^ 2 ≤ N * ((gapDiagram a b).cells.card : ℝ) := by
    calc ‖n‖ ^ 2 ≤ ((gapDiagram a b).cells.card : ℝ) * gapQuadForm a b n := hbound
      _ ≤ ((gapDiagram a b).cells.card : ℝ) * N :=
        mul_le_mul_of_nonneg_left hQ hcard_pos.le
      _ = N * ((gapDiagram a b).cells.card : ℝ) := mul_comm _ _
  exact Real.le_sqrt_of_sq_le hsq_le

/-- For any parameters `(a, b)` and cutoff `B : ℝ`, only finitely many integer lattice vectors in
`decreasingCone a b` satisfy `‖n‖ ≤ B`. -/
theorem finite_int_decreasingCone_norm_le (a b : ℕ) (B : ℝ) :
    {n : ↥(gapDiagram a b) → ℤ |
      (fun c ↦ (n c : ℝ)) ∈ decreasingCone a b ∧ ‖fun c ↦ (n c : ℝ)‖ ≤ B}.Finite := by
  let M : ℤ := ↑(Nat.floor (max B 0))
  let box : Finset (↥(gapDiagram a b) → ℤ) :=
    Fintype.piFinset fun _ ↦ Finset.Icc (0 : ℤ) M
  refine box.finite_toSet.subset ?_
  intro n ⟨hn_cone, hn_norm⟩
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro c
  rw [Finset.mem_Icc]
  have hnc_nn_real : (0 : ℝ) ≤ (n c : ℝ) := hn_cone.1 c
  have hnc_nn : 0 ≤ n c := by exact_mod_cast hnc_nn_real
  have hnc_le_max : (n c : ℝ) ≤ max B 0 := by
    have h1 := norm_le_pi_norm (fun c ↦ (n c : ℝ)) c
    rw [Real.norm_of_nonneg hnc_nn_real] at h1
    exact le_trans h1 (le_trans hn_norm (le_max_left B 0))
  have hnc_lt_succ : n c < M + 1 := by
    have hlt := Nat.lt_floor_add_one (max B 0)
    have hlt_real : (n c : ℝ) < ((Nat.floor (max B 0) + 1 : ℕ) : ℝ) :=
      lt_of_le_of_lt hnc_le_max (by simpa [Nat.cast_add, Nat.cast_one] using hlt)
    have hcast : ((Nat.floor (max B 0) + 1 : ℕ) : ℝ) = ((M + 1 : ℤ) : ℝ) := by
      dsimp only [M]
      push_cast
      ring
    rw [hcast] at hlt_real
    exact_mod_cast hlt_real
  exact ⟨hnc_nn, by omega⟩

/-- For `1 < a < b` coprime and any real bound `N`, the set of integer lattice vectors in
`decreasingCone a b` with `gapQuadForm ≤ N` is finite. -/
theorem finite_int_decreasingCone_gapQuadForm_le {a b : ℕ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) (N : ℝ) :
    {n : ↥(gapDiagram a b) → ℤ |
      (fun c ↦ (n c : ℝ)) ∈ decreasingCone a b ∧
        gapQuadForm a b (fun c ↦ (n c : ℝ)) ≤ N}.Finite :=
  (finite_int_decreasingCone_norm_le a b
      (Real.sqrt (N * ((gapDiagram a b).cells.card : ℝ)))).subset
    fun _ ⟨hc, hQ⟩ ↦ ⟨hc, norm_le_sqrt_mul_card_of_gapQuadForm_le ha hab hcop hc hQ⟩

/-- For `1 < a < b` coprime and any real value `N`, only finitely many integer vectors in
`decreasingCone a b` satisfy `gapQuadForm a b n = N`. -/
theorem finite_int_decreasingCone_gapQuadForm_eq {a b : ℕ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) (N : ℝ) :
    {n : ↥(gapDiagram a b) → ℤ |
      (fun c ↦ (n c : ℝ)) ∈ decreasingCone a b ∧
        gapQuadForm a b (fun c ↦ (n c : ℝ)) = N}.Finite :=
  (finite_int_decreasingCone_gapQuadForm_le ha hab hcop N).subset
    fun _ ⟨hc, hQ⟩ ↦ ⟨hc, hQ.le⟩

/-! ### Concrete benchmarks: `(5, 7)` maximum hook and `(4, 5)` non-indicator joint witness -/

private lemma rowLen_eq_of_mem_notMem {D : YoungDiagram} {i m : ℕ}
    (hm : (i, m - 1) ∈ D) (hnot : (i, m) ∉ D) : D.rowLen i = m := by
  rw [YoungDiagram.mem_iff_lt_rowLen] at hm hnot
  omega

private lemma colLen_eq_of_mem_notMem {D : YoungDiagram} {j m : ℕ}
    (hm : (m - 1, j) ∈ D) (hnot : (m, j) ∉ D) : D.colLen j = m := by
  rw [YoungDiagram.mem_iff_lt_colLen] at hm hnot
  omega

/-- Concrete benchmark for the `(5, 7)` maximum hook `D` of row lengths `[5, 1, 1, 1]`:
`D ≤ gapDiagram 5 7`, the blue cells are `{(0, 1), (0, 2)}` (gap values `18, 13`), the red cells
are `{(1, 0), (2, 0)}` (gap values `16, 9`), and `Q(1_D) = dinv 5 7 D = 4`. -/
theorem figure3_main_bijection_five_seven :
    let D : YoungDiagram := YoungDiagram.ofRowLens [5, 1, 1, 1] (by decide)
    D ≤ gapDiagram 5 7 ∧
      blueCrossCells 5 7 D D = {(0, 1), (0, 2)} ∧
      redCrossCells 5 7 D D = {(1, 0), (2, 0)} ∧
      gapQuadForm 5 7 (gapIndicator 5 7 D) = 4 ∧
      dinv 5 7 D = 4 := by
  intro D
  have hcells : D.cells =
      {(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (2, 0), (3, 0)} := by
    ext ⟨i, j⟩
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_ofRowLens]
    simp only [List.length_cons, List.length_nil, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hi, hj⟩
      have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hi_cases with rfl | rfl | rfl | rfl
      · have hj_lt : j < 5 := by simpa using hj
        omega
      · have hj_lt : j < 1 := by simpa using hj
        omega
      · have hj_lt : j < 1 := by simpa using hj
        omega
      · have hj_lt : j < 1 := by simpa using hj
        omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨by decide, by decide⟩
  have hmem_iff : ∀ c, c ∈ D ↔
      c ∈ ({(0, 0), (0, 1), (0, 2), (0, 3), (0, 4),
        (1, 0), (2, 0), (3, 0)} : Finset (ℕ × ℕ)) := fun c ↦ by
    change c ∈ D.cells ↔ _; rw [hcells]
  have hsub : D ≤ gapDiagram 5 7 := by
    intro c hc
    rw [hmem_iff] at hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [mem_gapDiagram_iff, gridGapValue_def, cellToGrid_def]; decide)
  have hr0 : D.rowLen 0 = 5 :=
    rowLen_eq_of_mem_notMem (by rw [hmem_iff]; decide) (by rw [hmem_iff]; decide)
  have hr1 : D.rowLen 1 = 1 :=
    rowLen_eq_of_mem_notMem (by rw [hmem_iff]; decide) (by rw [hmem_iff]; decide)
  have hr2 : D.rowLen 2 = 1 :=
    rowLen_eq_of_mem_notMem (by rw [hmem_iff]; decide) (by rw [hmem_iff]; decide)
  have hr3 : D.rowLen 3 = 1 :=
    rowLen_eq_of_mem_notMem (by rw [hmem_iff]; decide) (by rw [hmem_iff]; decide)
  have hc0 : D.colLen 0 = 4 :=
    colLen_eq_of_mem_notMem (by rw [hmem_iff]; decide) (by rw [hmem_iff]; decide)
  have hc1 : D.colLen 1 = 1 :=
    colLen_eq_of_mem_notMem (by rw [hmem_iff]; decide) (by rw [hmem_iff]; decide)
  have hc2 : D.colLen 2 = 1 :=
    colLen_eq_of_mem_notMem (by rw [hmem_iff]; decide) (by rw [hmem_iff]; decide)
  have hc3 : D.colLen 3 = 1 :=
    colLen_eq_of_mem_notMem (by rw [hmem_iff]; decide) (by rw [hmem_iff]; decide)
  have hc4 : D.colLen 4 = 1 :=
    colLen_eq_of_mem_notMem (by rw [hmem_iff]; decide) (by rw [hmem_iff]; decide)
  have hb_eq : blueCrossCells 5 7 D D = {(0, 1), (0, 2)} := by
    ext c
    rw [mem_blueCrossCells_iff, Finset.mem_insert, Finset.mem_singleton,
      largeCrossHookSlope_le_div_iff (by decide)]
    constructor
    · rintro ⟨hcD, _, hle⟩
      have hc' : c ∈ D.cells := hcD
      rw [hcells] at hc'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
      rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [YoungDiagram.armLength_def, YoungDiagram.legLength_def,
          hr0, hr1, hr2, hr3, hc0, hc1, hc2, hc3, hc4] at hle
      · omega
      · exact Or.inl rfl
      · exact Or.inr rfl
      all_goals omega
    · rintro (rfl | rfl)
      · refine ⟨by rw [hmem_iff]; decide, by rw [hmem_iff]; decide, ?_⟩
        simp only [YoungDiagram.armLength_def, YoungDiagram.legLength_def, hr0, hc1]; decide
      · refine ⟨by rw [hmem_iff]; decide, by rw [hmem_iff]; decide, ?_⟩
        simp only [YoungDiagram.armLength_def, YoungDiagram.legLength_def, hr0, hc2]; decide
  have hr_eq : redCrossCells 5 7 D D = {(1, 0), (2, 0)} := by
    ext c
    rw [mem_redCrossCells_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hcD, hnot | hle⟩
      · exact absurd hcD hnot
      · rw [div_le_smallCrossHookSlope_iff (by decide)] at hle
        have hc' : c ∈ D.cells := hcD
        rw [hcells] at hc'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
        rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [YoungDiagram.armLength_def, YoungDiagram.legLength_def,
            hr0, hr1, hr2, hr3, hc0, hc1, hc2, hc3, hc4] at hle
        · omega
        · omega
        · omega
        · omega
        · omega
        · exact Or.inl rfl
        · exact Or.inr rfl
        · omega
    · rintro (rfl | rfl)
      · refine ⟨by rw [hmem_iff]; decide, Or.inr ?_⟩
        rw [div_le_smallCrossHookSlope_iff (by decide)]
        simp only [YoungDiagram.armLength_def, YoungDiagram.legLength_def, hr1, hc0]; decide
      · refine ⟨by rw [hmem_iff]; decide, Or.inr ?_⟩
        rw [div_le_smallCrossHookSlope_iff (by decide)]
        simp only [YoungDiagram.armLength_def, YoungDiagram.legLength_def, hr2, hc0]; decide
  have hcard8 : D.cells.card = 8 := by rw [hcells]; decide
  have hcard_b : (blueCrossCells 5 7 D D).card = 2 := by rw [hb_eq]; decide
  have hcard_r : (redCrossCells 5 7 D D).card = 2 := by rw [hr_eq]; decide
  have hdinv : dinv 5 7 D = 4 := by
    rw [dinv_eq_card_sub, hcard8, hcard_b, hcard_r]
  refine ⟨hsub, hb_eq, hr_eq, ?_, hdinv⟩
  rw [gapQuadForm_indicator_eq_dinv (by decide) (by decide) hsub, hdinv]
  norm_num

/-- Non-degenerate intended-domain joint witness at `(a, b) = (4, 5)` (`|G| = 6`): the strictly
positive non-indicator antitone vectors `n c := cellGapValue 4 5 c + 1 / 2` and
`n' c := 2 * cellGapValue 4 5 c + 1 / 3` satisfy all hypotheses and conclusions of
`lem_decompose`, `thm_pos_def`, and `norm_le_sqrt_mul_card_of_gapQuadForm_le`. -/
theorem joint_witness_four_five :
    let n : ↥(gapDiagram 4 5) → ℝ := fun c ↦ (cellGapValue 4 5 c.1 : ℝ) + (1 / 2 : ℝ)
    let n' : ↥(gapDiagram 4 5) → ℝ := fun c ↦ 2 * (cellGapValue 4 5 c.1 : ℝ) + (1 / 3 : ℝ)
    n ∈ decreasingCone 4 5 ∧
      n' ∈ decreasingCone 4 5 ∧
      (gapDiagram 4 5).cells.card = 6 ∧
      ‖n‖ = (23 / 2 : ℝ) ∧
      (∃ (k : ℕ) (D : Fin k → YoungDiagram) (lam : Fin k → ℝ),
        k ≤ 6 ∧
        (∀ i, D i ≠ ⊥ ∧ D i ≤ gapDiagram 4 5) ∧
        (∀ i, 0 < lam i) ∧
        n = ∑ i : Fin k, lam i • gapIndicator 4 5 (D i)) ∧
      0 ≤ gapBilinForm 4 5 n n' ∧
      (1 / 6 : ℝ) * ‖n‖ ^ 2 ≤ gapQuadForm 4 5 n ∧
      0 < gapQuadForm 4 5 n ∧
      ‖n‖ ≤ Real.sqrt (gapQuadForm 4 5 n * 6) := by
  intro n n'
  have ha : 1 < 4 := by decide
  have hab : (4 : ℕ) < 5 := by decide
  have hcop : Nat.Coprime 4 5 := by decide
  have hn_cone : n ∈ decreasingCone 4 5 := by
    refine ⟨fun c ↦ by positivity, fun c₁ c₂ hle ↦ ?_⟩
    have hval : cellGapValue 4 5 c₁.1 ≤ cellGapValue 4 5 c₂.1 := hle.1
    have hreal : (cellGapValue 4 5 c₁.1 : ℝ) ≤ (cellGapValue 4 5 c₂.1 : ℝ) := by exact_mod_cast hval
    dsimp only [n]
    linarith
  have hn'_cone : n' ∈ decreasingCone 4 5 := by
    refine ⟨fun c ↦ by positivity, fun c₁ c₂ hle ↦ ?_⟩
    have hval : cellGapValue 4 5 c₁.1 ≤ cellGapValue 4 5 c₂.1 := hle.1
    have hreal : (cellGapValue 4 5 c₁.1 : ℝ) ≤ (cellGapValue 4 5 c₂.1 : ℝ) := by exact_mod_cast hval
    dsimp only [n']
    linarith
  have hcard6 : (gapDiagram 4 5).cells.card = 6 := by
    rw [card_gapDiagram (by decide) (by decide) hcop]
  have hnorm : ‖n‖ = (23 / 2 : ℝ) := by
    rw [norm_eq_apply_gapMaxCell ha hab hcop hn_cone]
    dsimp only [n]
    rw [coe_gapMaxCell, cellGapValue_def, gridGapValue_def, cellToGrid_def]
    norm_num
  have hne : n ≠ 0 := by
    intro h0
    have hval := norm_eq_zero.mpr h0
    rw [hnorm] at hval
    norm_num at hval
  obtain ⟨k, D, lam, hk, hD, hlam, hsum⟩ := lem_decompose (by decide) (by decide) hcop hn_cone
  rw [hcard6] at hk
  have hthm := thm_pos_def ha hab hcop
  have hbilin := hthm.1 n hn_cone n' hn'_cone
  have hQ_bound : (1 / 6 : ℝ) * ‖n‖ ^ 2 ≤ gapQuadForm 4 5 n := by
    have h := (hthm.2 n hn_cone).2
    rwa [hcard6] at h
  have hQ_pos : 0 < gapQuadForm 4 5 n :=
    gapQuadForm_pos_of_mem_decreasingCone_ne_zero ha hab hcop hn_cone hne
  have hsqrt : ‖n‖ ≤ Real.sqrt (gapQuadForm 4 5 n * 6) := by
    have h := norm_le_sqrt_mul_card_of_gapQuadForm_le ha hab hcop hn_cone le_rfl
    rwa [hcard6] at h
  exact ⟨hn_cone, hn'_cone, hcard6, hnorm, ⟨k, D, lam, hk, hD, hlam, hsum⟩,
    hbilin, hQ_bound, hQ_pos, hsqrt⟩

end Papers.arxiv_2604_13238
