module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Ghazi, Jawad Nasser, Flavio Calmon,
   and Ibrahim Issa, "Sort, Partition, Randomize: Optimal Binary Hypothesis Testing under Local
   Differential Privacy", arXiv:2606.07443 (v1), https://arxiv.org/abs/2606.07443v1. Original
   paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2606_07443.Defs
public import Papers.arxiv_2606_07443.Reduction

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convex Hull Decomposition of LR-Contiguous Staircase Channels

This module proves that every staircase $\varepsilon$-locally differentially private
($\varepsilon$-LDP) channel $Q : \mathrm{Fin}\,k \to \mathrm{Fin}\,m \to \mathbb{R}$
($\varepsilon > 0$) whose active columns have likelihood-ratio-contiguous high sets lies in the
convex hull of relabeled and zero-padded sort--partition--randomize (SPR) mechanisms:

1. **Constant-coverage interval layer decomposition**:
   `Papers.arxiv_2606_07443.exists_interval_layer_decomposition` peels any weighted family of
   nonempty closed intervals $I_y \subseteq \mathrm{Fin}\,k$ with positive weights $\theta_y > 0$
   and constant row coverage $\sum_{y : i \in I_y} \theta_y = c$ into partition layers
   $\Pi_0, \dots, \Pi_{N-1}$ with positive thicknesses $\lambda_0, \dots, \lambda_{N-1} > 0$.
2. **Convex hull representation of LR-contiguous staircase channels**:
   `Papers.arxiv_2606_07443.exists_spr_convex_combination` and its entrywise form
   `Papers.arxiv_2606_07443.exists_spr_convex_combination_apply` express any LR-contiguous
   staircase channel $Q \in \mathcal{Q}_{\varepsilon, m}$ as a convex combination
   $Q = \sum_{t=0}^{N-1} \beta_t \widehat{Q}^{(t)}$ of relabeled and zero-padded SPR channels
   $\widehat{Q}^{(t)} \in \mathcal{Q}_{\varepsilon, m}$.
3. **Concrete $5 \times 5$ convex decomposition example at $\varepsilon = 1$**:
   `Papers.arxiv_2606_07443.exampleConvexDecompChannel`,
   `Papers.arxiv_2606_07443.exampleConvexDecompPart1`,
   `Papers.arxiv_2606_07443.exampleConvexDecompPart2`,
   `Papers.arxiv_2606_07443.exampleConvexDecompPart3`,
   `Papers.arxiv_2606_07443.exampleConvexDecompHat1`,
   `Papers.arxiv_2606_07443.exampleConvexDecompHat2`,
   `Papers.arxiv_2606_07443.exampleConvexDecompHat3`,
   `Papers.arxiv_2606_07443.exampleConvexDecompWeights`, and
   `Papers.arxiv_2606_07443.exampleConvexDecomp_eq`.

## Main declarations

- `Papers.arxiv_2606_07443.exists_interval_layer_decomposition`: layer decomposition of
  constant-coverage interval families into partitions of $\mathrm{Fin}\,k$.
- `Papers.arxiv_2606_07443.exists_spr_convex_combination`: convex combination decomposition of
  LR-contiguous staircase channels into relabeled and zero-padded SPR channels.
- `Papers.arxiv_2606_07443.exists_spr_convex_combination_apply`: entrywise form of
  `exists_spr_convex_combination`.
- `Papers.arxiv_2606_07443.exampleConvexDecompDenom`,
  `Papers.arxiv_2606_07443.exampleConvexDecompHighFinset`,
  `Papers.arxiv_2606_07443.exampleConvexDecompHighSet`,
  `Papers.arxiv_2606_07443.exampleConvexDecompScale`,
  `Papers.arxiv_2606_07443.exampleConvexDecompChannel`,
  `Papers.arxiv_2606_07443.exampleConvexDecompPart1`,
  `Papers.arxiv_2606_07443.exampleConvexDecompPart2`,
  `Papers.arxiv_2606_07443.exampleConvexDecompPart3`,
  `Papers.arxiv_2606_07443.exampleConvexDecompEmb1`,
  `Papers.arxiv_2606_07443.exampleConvexDecompEmb2`,
  `Papers.arxiv_2606_07443.exampleConvexDecompEmb3`,
  `Papers.arxiv_2606_07443.exampleConvexDecompHat1`,
  `Papers.arxiv_2606_07443.exampleConvexDecompHat2`,
  `Papers.arxiv_2606_07443.exampleConvexDecompHat3`,
  `Papers.arxiv_2606_07443.exampleConvexDecompWeights`,
  `Papers.arxiv_2606_07443.exampleConvexDecomp_hats_mem_ldpChannelSet`,
  `Papers.arxiv_2606_07443.exampleConvexDecomp_eq`: explicit $5 \times 5$ staircase channel at
  $\varepsilon = 1$ decomposed into three relabeled SPR channels.

## Source correspondence

From `arXiv:2606.07443v1`
(`sections/04_geometry_of_spr_optimality.tex` and
`appendix/B_convex_hull_spr.tex`), proved under standard Lean
axioms:
- Appendix B, Layer decomposition:
  `exists_interval_layer_decomposition`.
- Section 4 and Appendix B, Convex hull of SPR channels: `exists_spr_convex_combination`,
  `exists_spr_convex_combination_apply`.
- Appendix B, Convex decomposition of a one-run staircase mechanism: `exampleConvexDecompDenom`,
  `exampleConvexDecompHighFinset`, `exampleConvexDecompHighSet`, `exampleConvexDecompScale`,
  `exampleConvexDecompChannel`, `exampleConvexDecompPart1`, `exampleConvexDecompPart2`,
  `exampleConvexDecompPart3`, `exampleConvexDecompEmb1`, `exampleConvexDecompEmb2`,
  `exampleConvexDecompEmb3`, `exampleConvexDecompHat1`, `exampleConvexDecompHat2`,
  `exampleConvexDecompHat3`, `exampleConvexDecompWeights`,
  `exampleConvexDecomp_hats_mem_ldpChannelSet`, `exampleConvexDecomp_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_07443

open scoped BigOperators
open InformationTheory Set

section IntervalLayerDecomposition

private lemma interval_eq_Iic_of_zero_mem {k : ℕ} (hk : 0 < k) {s : Finset (Fin k)}
    (hs : ∃ a b : Fin k, a ≤ b ∧ s = Finset.Icc a b) (h0 : ⟨0, hk⟩ ∈ s) :
    ∃ b : Fin k, s = Finset.Iic b := by
  obtain ⟨a, b, _, rfl⟩ := hs
  refine ⟨b, ?_⟩
  have ha0 : a = ⟨0, hk⟩ := by
    rw [Finset.mem_Icc] at h0
    exact Fin.ext (Nat.le_zero.mp h0.1)
  subst ha0
  ext x
  simp only [Finset.mem_Icc, Finset.mem_Iic, Fin.le_iff_val_le_val, Nat.zero_le, true_and]

private lemma interval_eq_Icc_succ_of_notMem_mem {k : ℕ} {s : Finset (Fin k)}
    (hs : ∃ a b : Fin k, a ≤ b ∧ s = Finset.Icc a b) {b : Fin k} (hnext : b.1 + 1 < k)
    (hb : b ∉ s) (hb₁ : ⟨b.1 + 1, hnext⟩ ∈ s) :
    ∃ b' : Fin k, ⟨b.1 + 1, hnext⟩ ≤ b' ∧ s = Finset.Icc ⟨b.1 + 1, hnext⟩ b' ∧
      s ⊆ Finset.Ioi b := by
  obtain ⟨a, b', _, rfl⟩ := hs
  rw [Finset.mem_Icc] at hb hb₁
  have ha_eq : a = ⟨b.1 + 1, hnext⟩ := by
    have hlt : b < a := by
      by_contra! hle
      exact hb ⟨hle, le_trans (Fin.mk_le_mk.mpr (Nat.le_succ b.1)) hb₁.2⟩
    have hlt_val : b.1 < a.1 := hlt
    have ha_le_val : a.1 ≤ b.1 + 1 := hb₁.1
    exact Fin.ext (by change a.1 = b.1 + 1; omega)
  subst ha_eq
  refine ⟨b', hb₁.2, rfl, fun x hx ↦ ?_⟩
  rw [Finset.mem_Icc] at hx
  rw [Finset.mem_Ioi]
  exact lt_of_lt_of_le (Fin.mk_lt_mk.mpr (Nat.lt_succ_self b.1)) hx.1

private lemma flow_balance_of_const_coverage {k : ℕ} {A : Type*} [Fintype A]
    (I : A → Finset (Fin k)) (w : A → ℝ) (c : ℝ)
    (hc : ∀ i : Fin k, ∑ y ∈ Finset.univ.filter (fun y ↦ i ∈ I y), w y = c)
    (b b₁ : Fin k) :
    ∑ y ∈ Finset.univ.filter (fun y ↦ b ∈ I y ∧ b₁ ∉ I y), w y =
      ∑ y ∈ Finset.univ.filter (fun y ↦ b ∉ I y ∧ b₁ ∈ I y), w y := by
  classical
  have h1 := hc b
  have h2 := hc b₁
  simp only [Finset.sum_filter] at h1 h2 ⊢
  have hpt : ∀ y : A,
      (if b ∈ I y then w y else 0) - (if b₁ ∈ I y then w y else 0) =
        (if b ∈ I y ∧ b₁ ∉ I y then w y else 0) -
          (if b ∉ I y ∧ b₁ ∈ I y then w y else 0) := by
    intro y
    by_cases hb : b ∈ I y <;> by_cases hb₁ : b₁ ∈ I y <;> simp [hb, hb₁]
  have hsum := Finset.sum_congr rfl (fun y (_ : y ∈ Finset.univ) ↦ hpt y)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h1, h2, sub_self] at hsum
  linarith

private lemma exists_layer_prefix {k : ℕ} {A : Type*} [Fintype A]
    (I : A → Finset (Fin k)) (hI_int : ∀ y : A, ∃ a b : Fin k, a ≤ b ∧ I y = Finset.Icc a b)
    (w : A → ℝ) (hw : ∀ y : A, 0 ≤ w y) (c : ℝ)
    (hc : ∀ i : Fin k, ∑ y ∈ Finset.univ.filter (fun y ↦ i ∈ I y), w y = c) :
    ∀ (rem : ℕ) (b : Fin k) (S₀ : Finset A),
      k - 1 - b.1 = rem →
      (∀ y ∈ S₀, 0 < w y) →
      (∀ y ∈ S₀, I y ⊆ Finset.Iic b) →
      (∀ x ≤ b, ∃ y ∈ S₀, x ∈ I y) →
      (∀ y₁ ∈ S₀, ∀ y₂ ∈ S₀, y₁ ≠ y₂ → Disjoint (I y₁) (I y₂)) →
      ∃ S : Finset A,
        (∀ y ∈ S, 0 < w y) ∧
        (∀ x : Fin k, ∃ y ∈ S, x ∈ I y) ∧
        (∀ y₁ ∈ S, ∀ y₂ ∈ S, y₁ ≠ y₂ → Disjoint (I y₁) (I y₂)) := by
  classical
  intro rem
  induction rem using Nat.strong_induction_on with
  | ind rem ih =>
    intro b S₀ hrem hpos hsub hcov hdisj
    by_cases hnext : b.1 + 1 < k
    · let b₁ : Fin k := ⟨b.1 + 1, hnext⟩
      obtain ⟨y_b, hy_bS, hy_bI⟩ := hcov b le_rfl
      have hy_b_not : b₁ ∉ I y_b := by
        intro hmem
        have hle := Finset.mem_Iic.mp (hsub y_b hy_bS hmem)
        exact (Fin.mk_lt_mk.mpr (Nat.lt_succ_self b.1)).not_ge hle
      have hy_b_filt : y_b ∈ Finset.univ.filter (fun y ↦ b ∈ I y ∧ b₁ ∉ I y) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ y_b, hy_bI, hy_b_not⟩
      have hlhs_pos : 0 < ∑ y ∈ Finset.univ.filter (fun y ↦ b ∈ I y ∧ b₁ ∉ I y), w y :=
        lt_of_lt_of_le (hpos y_b hy_bS) (Finset.single_le_sum (fun y _ ↦ hw y) hy_b_filt)
      rw [flow_balance_of_const_coverage I w c hc b b₁] at hlhs_pos
      have hex_next : ∃ y ∈ Finset.univ.filter (fun y ↦ b ∉ I y ∧ b₁ ∈ I y), 0 < w y := by
        by_contra! hall
        have hle0 : ∑ y ∈ Finset.univ.filter (fun y ↦ b ∉ I y ∧ b₁ ∈ I y), w y ≤ 0 :=
          Finset.sum_nonpos hall
        linarith
      obtain ⟨y_next, hy_next_filt, hw_next⟩ := hex_next
      obtain ⟨_, hb_not, hb₁_in⟩ := Finset.mem_filter.mp hy_next_filt
      obtain ⟨b', hb₁_le, hI_next, hI_gt⟩ :=
        interval_eq_Icc_succ_of_notMem_mem (hI_int y_next) hnext hb_not hb₁_in
      have hb_lt_b' : b < b' :=
        lt_of_lt_of_le (Fin.mk_lt_mk.mpr (Nat.lt_succ_self b.1)) hb₁_le
      have hrem' : k - 1 - b'.1 < rem := by
        have hb_val : b.1 < b'.1 := hb_lt_b'
        have hb'_lt : b'.1 < k := b'.2
        omega
      let S₁ := insert y_next S₀
      have hpos₁ : ∀ y ∈ S₁, 0 < w y := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy₀
        · exact hw_next
        · exact hpos y hy₀
      have hsub₁ : ∀ y ∈ S₁, I y ⊆ Finset.Iic b' := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy₀
        · intro x hx
          rw [hI_next, Finset.mem_Icc] at hx
          exact Finset.mem_Iic.mpr hx.2
        · exact Finset.Subset.trans (hsub y hy₀)
            (fun x hx ↦ Finset.mem_Iic.mpr (le_trans (Finset.mem_Iic.mp hx) hb_lt_b'.le))
      have hcov₁ : ∀ x ≤ b', ∃ y ∈ S₁, x ∈ I y := by
        intro x hx
        by_cases hxb : x ≤ b
        · obtain ⟨y, hy₀, hxy⟩ := hcov x hxb
          exact ⟨y, Finset.mem_insert_of_mem hy₀, hxy⟩
        · refine ⟨y_next, Finset.mem_insert_self y_next S₀, ?_⟩
          rw [hI_next, Finset.mem_Icc]
          refine ⟨Fin.mk_le_mk.mpr ?_, hx⟩
          have hbx : b < x := lt_of_not_ge hxb
          exact Nat.succ_le_of_lt hbx
      have hdisj₁ : ∀ y₁ ∈ S₁, ∀ y₂ ∈ S₁, y₁ ≠ y₂ → Disjoint (I y₁) (I y₂) := by
        have hdisj_next : ∀ y ∈ S₀, Disjoint (I y_next) (I y) := by
          intro y hy
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          have hgt := Finset.mem_Ioi.mp (hI_gt hx₁)
          have hle := Finset.mem_Iic.mp (hsub y hy hx₂)
          exact hgt.not_ge hle
        intro y₁ hy₁ y₂ hy₂ hne
        rcases Finset.mem_insert.mp hy₁ with rfl | hy₁₀ <;>
          rcases Finset.mem_insert.mp hy₂ with rfl | hy₂₀
        · exact absurd rfl hne
        · exact hdisj_next y₂ hy₂₀
        · exact (hdisj_next y₁ hy₁₀).symm
        · exact hdisj y₁ hy₁₀ y₂ hy₂₀ hne
      exact ih (k - 1 - b'.1) hrem' b' S₁ rfl hpos₁ hsub₁ hcov₁ hdisj₁
    · refine ⟨S₀, hpos, fun x ↦ hcov x ?_, hdisj⟩
      have hx_lt : x.1 < k := x.2
      exact Fin.le_iff_val_le_val.mpr (by omega)

private lemma exists_layer_of_pos_const_coverage {k : ℕ} (hk : 0 < k) {A : Type*}
    [Fintype A] (I : A → Finset (Fin k))
    (hI_int : ∀ y : A, ∃ a b : Fin k, a ≤ b ∧ I y = Finset.Icc a b)
    (w : A → ℝ) (hw : ∀ y : A, 0 ≤ w y) {c : ℝ} (hc_pos : 0 < c)
    (hc : ∀ i : Fin k, ∑ y ∈ Finset.univ.filter (fun y ↦ i ∈ I y), w y = c) :
    ∃ S : Finset A,
      (∀ y ∈ S, 0 < w y) ∧
      (∀ x : Fin k, ∃ y ∈ S, x ∈ I y) ∧
      (∀ y₁ ∈ S, ∀ y₂ ∈ S, y₁ ≠ y₂ → Disjoint (I y₁) (I y₂)) := by
  classical
  let z : Fin k := ⟨0, hk⟩
  have hex0 : ∃ y ∈ Finset.univ.filter (fun y ↦ z ∈ I y), 0 < w y := by
    by_contra! hall
    have hle0 : ∑ y ∈ Finset.univ.filter (fun y ↦ z ∈ I y), w y ≤ 0 :=
      Finset.sum_nonpos hall
    linarith [hc z]
  obtain ⟨y₀, hy₀_filt, hw₀⟩ := hex0
  have hz_in : z ∈ I y₀ := (Finset.mem_filter.mp hy₀_filt).2
  obtain ⟨b₀, hI₀⟩ := interval_eq_Iic_of_zero_mem hk (hI_int y₀) hz_in
  refine exists_layer_prefix I hI_int w hw c hc (k - 1 - b₀.1) b₀ {y₀} rfl
    (fun y hy ↦ by rw [Finset.mem_singleton.mp hy]; exact hw₀)
    (fun y hy ↦ by rw [Finset.mem_singleton.mp hy, hI₀])
    (fun x hx ↦ ⟨y₀, Finset.mem_singleton_self y₀, by rw [hI₀]; exact Finset.mem_Iic.mpr hx⟩)
    (fun y₁ hy₁ y₂ hy₂ hne ↦ absurd ((Finset.mem_singleton.mp hy₁).trans
      (Finset.mem_singleton.mp hy₂).symm) hne)

private lemma exists_interval_layer_decomposition_aux {k : ℕ} (hk : 0 < k) {A : Type*}
    [Fintype A] [DecidableEq A] (I : A → Finset (Fin k))
    (hI_ne : ∀ y : A, (I y).Nonempty)
    (hI_int : ∀ y : A, ∃ a b : Fin k, a ≤ b ∧ I y = Finset.Icc a b) :
    ∀ (n : ℕ) (w : A → ℝ),
      (Finset.univ.filter (fun y : A ↦ 0 < w y)).card = n →
      (∀ y : A, 0 ≤ w y) →
      (∃ c : ℝ, ∀ i : Fin k, ∑ y ∈ Finset.univ.filter (fun y ↦ i ∈ I y), w y = c) →
      ∃ (N : ℕ) (layers : Fin N → Finset A) (lam : Fin N → ℝ),
        (∀ t : Fin N, 0 < lam t) ∧
        (∀ t : Fin N, ∀ x : Fin k, ∃ y ∈ layers t, x ∈ I y) ∧
        (∀ t : Fin N, ∀ y₁ ∈ layers t, ∀ y₂ ∈ layers t, y₁ ≠ y₂ → Disjoint (I y₁) (I y₂)) ∧
        (∀ y : A, w y = ∑ t ∈ Finset.univ.filter (fun t ↦ y ∈ layers t), lam t) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hcard hw ⟨c, hc⟩
    let supp := Finset.univ.filter (fun y : A ↦ 0 < w y)
    rcases supp.eq_empty_or_nonempty with hemp | ⟨y_pos, hy_pos⟩
    · refine ⟨0, Fin.elim0, Fin.elim0, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t,
        fun t ↦ Fin.elim0 t, fun y ↦ ?_⟩
      have hy0 : w y = 0 := by
        by_contra hne
        have hpos : 0 < w y := lt_of_le_of_ne (hw y) (Ne.symm hne)
        have hmem : y ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hpos⟩
        rw [hemp] at hmem
        simp at hmem
      simp [hy0]
    · have hw_ypos : 0 < w y_pos := (Finset.mem_filter.mp hy_pos).2
      obtain ⟨x_pos, hx_pos⟩ := hI_ne y_pos
      have hc_pos : 0 < c := by
        have hy_filt : y_pos ∈ Finset.univ.filter (fun y ↦ x_pos ∈ I y) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ y_pos, hx_pos⟩
        exact lt_of_lt_of_le hw_ypos
          (le_trans (Finset.single_le_sum (fun y _ ↦ hw y) hy_filt) (hc x_pos).le)
      obtain ⟨S, hS_pos, hS_cov, hS_disj⟩ :=
        exists_layer_of_pos_const_coverage hk I hI_int w hw hc_pos hc
      have hS_ne : S.Nonempty := by
        obtain ⟨y₀, hy₀, _⟩ := hS_cov ⟨0, hk⟩
        exact ⟨y₀, hy₀⟩
      let lam₀ := S.inf' hS_ne w
      have hlam₀_pos : 0 < lam₀ := (Finset.lt_inf'_iff hS_ne).mpr hS_pos
      obtain ⟨y_min, hy_minS, hlam₀_eq⟩ := Finset.exists_mem_eq_inf' hS_ne w
      let w' : A → ℝ := fun y ↦ if y ∈ S then w y - lam₀ else w y
      have hw' : ∀ y : A, 0 ≤ w' y := by
        intro y
        dsimp [w']
        by_cases hy : y ∈ S
        · rw [ite_eq_left hy]
          exact sub_nonneg.mpr (Finset.inf'_le w hy)
        · rw [ite_eq_right hy]
          exact hw y
      let supp' := Finset.univ.filter (fun y : A ↦ 0 < w' y)
      have hsupp'_sub : supp' ⊆ supp.erase y_min := by
        intro y hy
        have hw'y : 0 < w' y := (Finset.mem_filter.mp hy).2
        have hwy_le : w' y ≤ w y := by
          dsimp [w']
          by_cases hyS : y ∈ S
          · rw [ite_eq_left hyS]
            linarith
          · rw [ite_eq_right hyS]
        have hwy_pos : 0 < w y := lt_of_lt_of_le hw'y hwy_le
        have hy_ne : y ≠ y_min := by
          rintro rfl
          dsimp [w'] at hw'y
          rw [ite_eq_left hy_minS] at hw'y
          dsimp [lam₀] at hw'y
          rw [hlam₀_eq, sub_self] at hw'y
          exact lt_irrefl 0 hw'y
        exact Finset.mem_erase.mpr ⟨hy_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hwy_pos⟩⟩
      have hy_min_supp : y_min ∈ supp :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ y_min, hS_pos y_min hy_minS⟩
      have hcard' : supp'.card < n := by
        rw [← hcard]
        calc
          supp'.card ≤ (supp.erase y_min).card := Finset.card_le_card hsupp'_sub
          _ = supp.card - 1 := Finset.card_erase_of_mem hy_min_supp
          _ < supp.card := Nat.sub_lt (Finset.card_pos.mpr ⟨y_min, hy_min_supp⟩) zero_lt_one
      have hc' : ∀ i : Fin k, ∑ y ∈ Finset.univ.filter (fun y ↦ i ∈ I y), w' y = c - lam₀ := by
        intro i
        obtain ⟨y_i, hy_iS, hy_iI⟩ := hS_cov i
        have hsub_pt : ∀ y : A,
            (if i ∈ I y then w' y else 0) =
              (if i ∈ I y then w y else 0) - (if y ∈ S ∧ i ∈ I y then lam₀ else 0) := by
          intro y
          dsimp [w']
          by_cases hyS : y ∈ S <;> by_cases hiI : i ∈ I y <;> simp [hyS, hiI]
        have hsum_lam : ∑ y : A, (if y ∈ S ∧ i ∈ I y then lam₀ else 0) = lam₀ := by
          refine (Finset.sum_eq_single y_i ?_ ?_).trans (ite_eq_left ⟨hy_iS, hy_iI⟩)
          · intro y _ hne
            refine ite_eq_right fun ⟨hyS, hiI⟩ ↦ ?_
            exact Finset.disjoint_left.mp (hS_disj y hyS y_i hy_iS hne) hiI hy_iI
          · intro hmem
            exact absurd (Finset.mem_univ y_i) hmem
        simp only [Finset.sum_filter] at hc ⊢
        simp_rw [hsub_pt]
        rw [Finset.sum_sub_distrib, hc i, hsum_lam]
      obtain ⟨N', layers', lam', hlam', hcov', hdisj', hdecomp'⟩ :=
        ih supp'.card hcard' w' rfl hw' ⟨c - lam₀, hc'⟩
      refine ⟨N' + 1, Fin.cons S layers', Fin.cons lam₀ lam', ?_, ?_, ?_, ?_⟩
      · intro t
        refine Fin.cases ?_ ?_ t
        · simpa using hlam₀_pos
        · intro t'
          simpa using hlam' t'
      · intro t x
        refine Fin.cases ?_ ?_ t
        · simpa using hS_cov x
        · intro t'
          simpa using hcov' t' x
      · intro t
        refine Fin.cases ?_ ?_ t
        · simpa using hS_disj
        · intro t'
          simpa using hdisj' t'
      · intro y
        simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        rw [← Finset.sum_filter, ← hdecomp' y]
        dsimp [w']
        by_cases hyS : y ∈ S <;> simp [hyS]

/-- **Layer decomposition of constant-coverage interval families**: given finitely many nonempty
closed intervals $I_y \subseteq \mathrm{Fin}\,k$ ($k > 0$) with positive weights $\theta_y > 0$
whose row-coverage $\sum_{y : i \in I_y} \theta_y$ equals the same constant $c$ for all
$i \in \mathrm{Fin}\,k$, there exist subsets $\Pi_0, \dots, \Pi_{N-1} \subseteq A$ and positive
weights $\lambda_0, \dots, \lambda_{N-1} > 0$ such that for each $t$, the family
$\{I_y : y \in \Pi_t\}$ partitions $\mathrm{Fin}\,k$, and
$\theta_y = \sum_{t : y \in \Pi_t} \lambda_t$ for all $y \in A$. -/
theorem exists_interval_layer_decomposition {k : ℕ} (hk : 0 < k) {A : Type*}
    [Fintype A] [DecidableEq A] (I : A → Finset (Fin k))
    (hI_ne : ∀ y : A, (I y).Nonempty)
    (hI_int : ∀ y : A, ∃ a b : Fin k, a ≤ b ∧ I y = Finset.Icc a b)
    (θ : A → ℝ) (hθ : ∀ y : A, 0 < θ y)
    (c : ℝ) (hc : ∀ i : Fin k, ∑ y ∈ Finset.univ.filter (fun y ↦ i ∈ I y), θ y = c) :
    ∃ (N : ℕ) (layers : Fin N → Finset A) (lam : Fin N → ℝ),
      (∀ t : Fin N, 0 < lam t) ∧
      (∀ t : Fin N, ∀ x : Fin k, ∃ y ∈ layers t, x ∈ I y) ∧
      (∀ t : Fin N, ∀ y₁ ∈ layers t, ∀ y₂ ∈ layers t, y₁ ≠ y₂ → Disjoint (I y₁) (I y₂)) ∧
      (∀ y : A, θ y = ∑ t ∈ Finset.univ.filter (fun t ↦ y ∈ layers t), lam t) :=
  exists_interval_layer_decomposition_aux hk I hI_ne hI_int _ θ rfl
    (fun y ↦ (hθ y).le) ⟨c, hc⟩

end IntervalLayerDecomposition

section ConvexHullSPR

private lemma layer_to_lrPartition {k : ℕ} {A : Type*}
    (I : A → Finset (Fin k)) (hI_ne : ∀ y : A, (I y).Nonempty)
    (hI_int : ∀ y : A, ∃ a b : Fin k, a ≤ b ∧ I y = Finset.Icc a b)
    (S : Finset A)
    (hS_cov : ∀ x : Fin k, ∃ y ∈ S, x ∈ I y)
    (hS_disj : ∀ y₁ ∈ S, ∀ y₂ ∈ S, y₁ ≠ y₂ → Disjoint (I y₁) (I y₂)) :
    ∃ (s : ℕ) (π : LRPartition k s) (g : Fin s ↪ A),
      (∀ y : A, y ∈ Set.range g ↔ y ∈ S) ∧
      (∀ j : Fin s, π.block j = I (g j)) := by
  classical
  let s : ℕ := S.card
  let eS : Fin s ≃ {y : A // y ∈ S} := S.equivFin.symm
  let leftEnd : A → Fin k := fun y ↦ (I y).min' (hI_ne y)
  let perm : Fin s ≃ Fin s := Tuple.sort (fun r : Fin s ↦ leftEnd (eS r).1)
  let gFun : Fin s → A := fun j ↦ (eS (perm j)).1
  have hg_inj : Function.Injective gFun := fun j₁ j₂ heq ↦
    perm.injective (eS.injective (Subtype.ext heq))
  let g : Fin s ↪ A := ⟨gFun, hg_inj⟩
  have hg_range : ∀ y : A, y ∈ Set.range g ↔ y ∈ S := by
    intro y
    refine ⟨?_, ?_⟩
    · rintro ⟨j, rfl⟩
      exact (eS (perm j)).2
    · intro hy
      refine ⟨perm.symm (eS.symm ⟨y, hy⟩), ?_⟩
      simp [g, gFun]
  have hleft_Icc : ∀ {y : A} {a b : Fin k}, a ≤ b → I y = Finset.Icc a b → leftEnd y = a := by
    intro y a b hab hI
    have ha : a ∈ I y := by
      rw [hI, Finset.mem_Icc]
      exact ⟨le_rfl, hab⟩
    refine le_antisymm (Finset.min'_le (I y) a ha) ?_
    have hmin_mem : leftEnd y ∈ I y := Finset.min'_mem (I y) (hI_ne y)
    rw [hI, Finset.mem_Icc] at hmin_mem
    exact hmin_mem.1
  have hmono : Monotone (fun j : Fin s ↦ leftEnd (g j)) :=
    Tuple.monotone_sort (fun r : Fin s ↦ leftEnd (eS r).1)
  have hstrict : StrictMono (fun j : Fin s ↦ leftEnd (g j)) := by
    intro j₁ j₂ hlt
    have hle : leftEnd (g j₁) ≤ leftEnd (g j₂) := hmono hlt.le
    have hne : leftEnd (g j₁) ≠ leftEnd (g j₂) := by
      intro heq
      have hgne : g j₁ ≠ g j₂ := fun h ↦ hlt.ne (g.injective h)
      have hdisj := hS_disj (g j₁) ((eS (perm j₁)).2) (g j₂) ((eS (perm j₂)).2) hgne
      have hm₁ : leftEnd (g j₁) ∈ I (g j₁) := Finset.min'_mem _ (hI_ne (g j₁))
      have hm₂ : leftEnd (g j₂) ∈ I (g j₂) := Finset.min'_mem _ (hI_ne (g j₂))
      rw [← heq] at hm₂
      exact Finset.disjoint_left.mp hdisj hm₁ hm₂
    exact lt_of_le_of_ne hle hne
  have hord : ∀ j₁ j₂ : Fin s, j₁ < j₂ → ∀ x₁ ∈ I (g j₁), ∀ x₂ ∈ I (g j₂), x₁ < x₂ := by
    intro j₁ j₂ hlt x₁ hx₁ x₂ hx₂
    obtain ⟨a₁, b₁, hab₁, hI₁⟩ := hI_int (g j₁)
    obtain ⟨a₂, b₂, hab₂, hI₂⟩ := hI_int (g j₂)
    have ha_lt : a₁ < a₂ := by
      rw [← hleft_Icc hab₁ hI₁, ← hleft_Icc hab₂ hI₂]
      exact hstrict hlt
    rw [hI₁, Finset.mem_Icc] at hx₁
    rw [hI₂, Finset.mem_Icc] at hx₂
    by_contra! hx_le
    have ha₂_in₁ : a₂ ∈ I (g j₁) := by
      rw [hI₁, Finset.mem_Icc]
      exact ⟨ha_lt.le, hx₂.1.trans (hx_le.trans hx₁.2)⟩
    have ha₂_in₂ : a₂ ∈ I (g j₂) := by
      rw [hI₂, Finset.mem_Icc]
      exact ⟨le_rfl, hab₂⟩
    have hgne : g j₁ ≠ g j₂ := fun h ↦ hlt.ne (g.injective h)
    exact Finset.disjoint_left.mp
      (hS_disj (g j₁) ((eS (perm j₁)).2) (g j₂) ((eS (perm j₂)).2) hgne) ha₂_in₁ ha₂_in₂
  refine ⟨s, {
    block := fun j ↦ I (g j)
    nonempty := fun j ↦ hI_ne (g j)
    interval := fun j ↦ hI_int (g j)
    ordered := hord
    cover := fun x ↦ by
      obtain ⟨y, hyS, hxy⟩ := hS_cov x
      obtain ⟨j, rfl⟩ := (hg_range y).mpr hyS
      exact ⟨j, hxy⟩
  }, g, hg_range, fun _ ↦ rfl⟩

private lemma indicator_filter_eq_ite {k : ℕ} (H : Set (Fin k))
    (I : Finset (Fin k)) (hI : ∀ x : Fin k, x ∈ I ↔ x ∈ H) (x : Fin k) :
    H.indicator (1 : Fin k → ℝ) x = if x ∈ I then 1 else 0 := by
  by_cases hx : x ∈ I
  · rw [Set.indicator_of_mem ((hI x).mp hx), Pi.one_apply, ite_eq_left hx]
  · rw [Set.indicator_of_notMem (fun h ↦ hx ((hI x).mpr h)), ite_eq_right hx]

/-- **Convex hull of SPR mechanisms**: every staircase channel $Q \in \mathcal{Q}_{\varepsilon, m}$
($k, m > 0$, $\varepsilon > 0$) whose active columns have LR-contiguous high sets is a convex
combination $Q = \sum_{t=0}^{N-1} \beta_t \widehat{Q}^{(t)}$ ($N > 0$, $\beta_t > 0$,
$\sum_t \beta_t = 1$) of relabeled and zero-padded SPR mechanisms $\widehat{Q}^{(t)} \in
\mathcal{Q}_{\varepsilon, m}$. -/
theorem exists_spr_convex_combination {k m : ℕ} (hk : 0 < k) (hm : 0 < m) {ε : ℝ} (hε : 0 < ε)
    {Q : Fin k → Fin m → ℝ} (hQ : Q ∈ ldpChannelSet (Fin k) (Fin m) ε)
    (hS : IsStaircase ε Q)
    (hcontig : ∀ y : Fin m, IsActiveCol Q y →
      IsLRContiguous (@highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q y)) :
    ∃ (N : ℕ) (_ : 0 < N) (π : Fin N → Σ s : ℕ, LRPartition k s)
      (Q_hat : Fin N → Fin k → Fin m → ℝ) (β : Fin N → ℝ),
      (∀ t : Fin N, 0 < β t) ∧
      (∑ t : Fin N, β t = 1) ∧
      (∀ t : Fin N, Q_hat t ∈ ldpChannelSet (Fin k) (Fin m) ε) ∧
      (∀ t : Fin N, IsRelabeledZeroPadded (sprChannel ε (π t).2) (Q_hat t)) ∧
      Q = ∑ t : Fin N, β t • Q_hat t := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hm_ne : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [mem_ldpChannelSet_iff] at hQ
  obtain ⟨hM, hLDP⟩ := hQ
  let A := {y : Fin m // IsActiveCol Q y}
  let H : A → Set (Fin k) := fun y ↦ @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q y.1
  let I : A → Finset (Fin k) := fun y ↦ Finset.univ.filter (fun x : Fin k ↦ x ∈ H y)
  have hI_mem : ∀ (y : A) (x : Fin k), x ∈ I y ↔ x ∈ H y := fun y x ↦ by
    simp [I]
  have hI_ne : ∀ y : A, (I y).Nonempty := by
    intro y
    obtain ⟨x, hx⟩ := highSet_nonempty Q y.1
    exact ⟨x, (hI_mem y x).mpr hx⟩
  have hI_int : ∀ y : A, ∃ a b : Fin k, a ≤ b ∧ I y = Finset.Icc a b := by
    intro y
    obtain ⟨a, b, hab, hH⟩ :=
      (isLRContiguous_iff_exists_Icc (highSet_nonempty Q y.1)).mp (hcontig y.1 y.2)
    refine ⟨a, b, hab, ?_⟩
    ext x
    rw [hI_mem y x]
    have hx := Set.ext_iff.mp hH x
    change x ∈ H y ↔ a ≤ x ∧ x ≤ b at hx
    simpa only [Finset.mem_Icc] using hx
  let θ : A → ℝ := fun y ↦ colScale ε Q y.1
  have hθ_pos : ∀ y : A, 0 < θ y := fun y ↦ colScale_pos_of_isActiveCol hM hLDP y.2
  have hQ_stair : ∀ (i : Fin k) (y : A),
      Q i y.1 = θ y * (1 + (Real.exp ε - 1) * (if i ∈ I y then 1 else 0)) := by
    intro i y
    rw [IsStaircase.eq_colScale_highSet hε hM hS y.2 i]
    have hind : (H y).indicator (1 : Fin k → ℝ) i = if i ∈ I y then 1 else 0 :=
      indicator_filter_eq_ite (H y) (I y) (hI_mem y) i
    change colScale ε Q y.1 * (1 + (Real.exp ε - 1) * (H y).indicator (1 : Fin k → ℝ) i) = _
    rw [hind]
  have hexp_gt : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  have hexp_sub_ne : Real.exp ε - 1 ≠ 0 := (sub_pos.mpr hexp_gt).ne'
  let c : ℝ := (1 - ∑ y : A, θ y) / (Real.exp ε - 1)
  have hc : ∀ i : Fin k, ∑ y ∈ Finset.univ.filter (fun y : A ↦ i ∈ I y), θ y = c := by
    intro i
    have hrow : ∑ y : Fin m, Q i y = 1 := hM.sum_eq_one i
    have hact_sum : ∑ y : Fin m, Q i y = ∑ y : A, Q i y.1 := by
      have hfilt : ∑ y : Fin m, Q i y =
          ∑ y ∈ Finset.univ.filter (fun y : Fin m ↦ IsActiveCol Q y), Q i y := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hy : IsActiveCol Q y
        · exact (ite_eq_left hy).symm
        · rw [ite_eq_right hy, eq_zero_of_not_isActiveCol hy i]
      refine hfilt.trans ?_
      refine Finset.sum_bij (fun y hy ↦ ⟨y, (Finset.mem_filter.mp hy).2⟩)
        (fun y _ ↦ Finset.mem_univ _)
        (fun y₁ _ y₂ _ h ↦ congrArg Subtype.val h)
        (fun y _ ↦ ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ y.1, y.2⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hact_sum] at hrow
    have hexpand : ∑ y : A, Q i y.1 =
        (∑ y : A, θ y) + (Real.exp ε - 1) *
          ∑ y ∈ Finset.univ.filter (fun y : A ↦ i ∈ I y), θ y := by
      simp_rw [hQ_stair i]
      have hterm : ∀ y : A,
          θ y * (1 + (Real.exp ε - 1) * (if i ∈ I y then 1 else 0)) =
            θ y + (Real.exp ε - 1) * (if i ∈ I y then θ y else 0) := by
        intro y
        by_cases hi : i ∈ I y
        · rw [ite_eq_left hi, ite_eq_left hi]
          ring
        · rw [ite_eq_right hi, ite_eq_right hi]
          ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_filter]
    rw [hexpand] at hrow
    dsimp [c]
    rw [eq_div_iff hexp_sub_ne]
    linarith
  obtain ⟨N, layers, lam, hlam_pos, hlayers_cov, hlayers_disj, hθ_decomp⟩ :=
    exists_interval_layer_decomposition hk I hI_ne hI_int θ hθ_pos c hc
  have hN_pos : 0 < N := by
    by_contra! hN0
    have hN_eq : N = 0 := Nat.le_zero.mp hN0
    subst hN_eq
    obtain ⟨y₀, hy₀⟩ := @exists_isActiveCol (Fin k) (Fin m) ⟨⟨0, hk⟩⟩ _ Q hM
    have hpos₀ : 0 < θ ⟨y₀, hy₀⟩ := hθ_pos ⟨y₀, hy₀⟩
    have hsum₀ := hθ_decomp ⟨y₀, hy₀⟩
    simp at hsum₀
    linarith
  have hlayer : ∀ t : Fin N, ∃ (s : ℕ) (part : LRPartition k s) (f : Fin s ↪ Fin m),
      (∀ y : A, y.1 ∈ Set.range f ↔ y ∈ layers t) ∧
      (∀ y : Fin m, ¬ IsActiveCol Q y → y ∉ Set.range f) ∧
      (∀ (j : Fin s) (y : A), f j = y.1 → part.block j = I y) := by
    intro t
    obtain ⟨s, part, g, hg_range, hg_block⟩ :=
      layer_to_lrPartition I hI_ne hI_int (layers t) (hlayers_cov t) (hlayers_disj t)
    let f : Fin s ↪ Fin m := g.trans (Function.Embedding.subtype _)
    refine ⟨s, part, f, fun y ↦ ?_, fun y hy hmem ↦ ?_, fun j y hj ↦ ?_⟩
    · rw [← hg_range y]
      refine ⟨?_, ?_⟩
      · rintro ⟨j, hj⟩
        exact ⟨j, Subtype.ext hj⟩
      · rintro ⟨j, rfl⟩
        exact ⟨j, rfl⟩
    · obtain ⟨j, rfl⟩ := hmem
      exact hy (g j).2
    · have hgj : g j = y := Subtype.ext hj
      rw [hg_block j, hgj]
  let s_of : Fin N → ℕ := fun t ↦ (hlayer t).choose
  let π_of : ∀ t : Fin N, LRPartition k (s_of t) := fun t ↦ (hlayer t).choose_spec.choose
  let f_of : ∀ t : Fin N, Fin (s_of t) ↪ Fin m :=
    fun t ↦ (hlayer t).choose_spec.choose_spec.choose
  have hf_act_range : ∀ (t : Fin N) (y : A), y.1 ∈ Set.range (f_of t) ↔ y ∈ layers t :=
    fun t ↦ (hlayer t).choose_spec.choose_spec.choose_spec.1
  have hf_inact : ∀ (t : Fin N) (y : Fin m), ¬ IsActiveCol Q y → y ∉ Set.range (f_of t) :=
    fun t ↦ (hlayer t).choose_spec.choose_spec.choose_spec.2.1
  have hπ_block : ∀ (t : Fin N) (j : Fin (s_of t)) (y : A),
      f_of t j = y.1 → (π_of t).block j = I y :=
    fun t ↦ (hlayer t).choose_spec.choose_spec.choose_spec.2.2
  let π : Fin N → Σ s : ℕ, LRPartition k s := fun t ↦ ⟨s_of t, π_of t⟩
  let Q_hat : Fin N → Fin k → Fin m → ℝ := fun t ↦ relabelPad (f_of t) (sprChannel ε (π_of t))
  let β : Fin N → ℝ := fun t ↦ lam t * (Real.exp ε + (s_of t : ℝ) - 1)
  have hden_pos : ∀ t : Fin N, 0 < Real.exp ε + (s_of t : ℝ) - 1 := by
    intro t
    have hs_nonneg : (0 : ℝ) ≤ (s_of t : ℝ) := Nat.cast_nonneg (s_of t)
    linarith
  have hβ_pos : ∀ t : Fin N, 0 < β t := fun t ↦ mul_pos (hlam_pos t) (hden_pos t)
  have hQ_hat_mem : ∀ t : Fin N, Q_hat t ∈ ldpChannelSet (Fin k) (Fin m) ε := fun t ↦
    relabelPad_mem_ldpChannelSet (f_of t) (sprChannel_mem_ldpChannelSet hk hε.le (π_of t))
  have hQ_hat_pad : ∀ t : Fin N, IsRelabeledZeroPadded (sprChannel ε (π t).2) (Q_hat t) :=
    fun t ↦ relabelPad_isRelabeledZeroPadded (f_of t) (sprChannel ε (π_of t))
  have hlayer_entry : ∀ (t : Fin N) (i : Fin k) (y : A),
      β t * Q_hat t i y.1 =
        (if y ∈ layers t then lam t else 0) *
          (1 + (Real.exp ε - 1) * (if i ∈ I y then 1 else 0)) := by
    intro t i y
    by_cases hy : y ∈ layers t
    · rw [ite_eq_left hy]
      obtain ⟨j, hj⟩ := (hf_act_range t y).mpr hy
      have hblock_eq : (π_of t).block j = I y := hπ_block t j y hj
      dsimp [Q_hat, β]
      rw [← hj, relabelPad_apply_emb, sprChannel_apply, hblock_eq, mul_assoc,
        mul_div_cancel₀ _ (hden_pos t).ne']
      by_cases hi : i ∈ I y <;> simp [hi]
    · rw [ite_eq_right hy, zero_mul]
      have hnot_range : y.1 ∉ Set.range (f_of t) := fun hmem ↦ hy ((hf_act_range t y).mp hmem)
      dsimp [Q_hat]
      rw [relabelPad_apply_of_notMem_range (f_of t) _ i hnot_range, mul_zero]
  have hQ_eq : Q = ∑ t : Fin N, β t • Q_hat t := by
    ext i y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hy : IsActiveCol Q y
    · let yA : A := ⟨y, hy⟩
      have hterm : ∀ t : Fin N,
          β t * Q_hat t i y =
            (if yA ∈ layers t then lam t else 0) *
              (1 + (Real.exp ε - 1) * (if i ∈ I yA then 1 else 0)) :=
        fun t ↦ hlayer_entry t i yA
      simp_rw [hterm]
      rw [← Finset.sum_mul, ← Finset.sum_filter, ← hθ_decomp yA]
      exact hQ_stair i yA
    · rw [eq_zero_of_not_isActiveCol hy i]
      symm
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      dsimp [Q_hat]
      rw [relabelPad_apply_of_notMem_range (f_of t) _ i (hf_inact t y hy), mul_zero]
  have hβ_sum : ∑ t : Fin N, β t = 1 := by
    have hrow0 : ∑ y : Fin m, Q ⟨0, hk⟩ y = 1 := hM.sum_eq_one ⟨0, hk⟩
    have hcongr : ∑ y : Fin m, Q ⟨0, hk⟩ y =
        ∑ y : Fin m, ∑ t : Fin N, β t * Q_hat t ⟨0, hk⟩ y := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have he := congr_fun (congr_fun hQ_eq ⟨0, hk⟩) y
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using he
    rw [hcongr, Finset.sum_comm] at hrow0
    have hinner : ∀ t : Fin N, ∑ y : Fin m, β t * Q_hat t ⟨0, hk⟩ y = β t := by
      intro t
      rw [← Finset.mul_sum, (mem_ldpChannelSet_iff.mp (hQ_hat_mem t)).1.sum_eq_one ⟨0, hk⟩,
        mul_one]
    simp_rw [hinner] at hrow0
    exact hrow0
  exact ⟨N, hN_pos, π, Q_hat, β, hβ_pos, hβ_sum, hQ_hat_mem, hQ_hat_pad, hQ_eq⟩

/-- Entrywise form of `exists_spr_convex_combination`: expresses each entry $Q(i, y)$ as a convex
combination $\sum_{t=0}^{N-1} \beta_t \widehat{Q}^{(t)}(i, y)$ of relabeled and zero-padded SPR
mechanisms. -/
theorem exists_spr_convex_combination_apply {k m : ℕ} (hk : 0 < k) (hm : 0 < m) {ε : ℝ}
    (hε : 0 < ε) {Q : Fin k → Fin m → ℝ} (hQ : Q ∈ ldpChannelSet (Fin k) (Fin m) ε)
    (hS : IsStaircase ε Q)
    (hcontig : ∀ y : Fin m, IsActiveCol Q y →
      IsLRContiguous (@highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q y)) :
    ∃ (N : ℕ) (_ : 0 < N) (π : Fin N → Σ s : ℕ, LRPartition k s)
      (Q_hat : Fin N → Fin k → Fin m → ℝ) (β : Fin N → ℝ),
      (∀ t : Fin N, 0 < β t) ∧
      (∑ t : Fin N, β t = 1) ∧
      (∀ t : Fin N, Q_hat t ∈ ldpChannelSet (Fin k) (Fin m) ε) ∧
      (∀ t : Fin N, IsRelabeledZeroPadded (sprChannel ε (π t).2) (Q_hat t)) ∧
      (∀ (i : Fin k) (y : Fin m), Q i y = ∑ t : Fin N, β t * Q_hat t i y) := by
  obtain ⟨N, hN, π, Q_hat, β, hβ, hsum, hmem, hpad, hQ_eq⟩ :=
    exists_spr_convex_combination hk hm hε hQ hS hcontig
  refine ⟨N, hN, π, Q_hat, β, hβ, hsum, hmem, hpad, fun i y ↦ ?_⟩
  have h := congr_fun (congr_fun hQ_eq i) y
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h

end ConvexHullSPR

section ExampleConvexDecomposition

/-- Exact constant denominator $D = 17 + 14 e$ in the $5 \times 5$ convex decomposition
example at $\varepsilon = 1$. -/
noncomputable def exampleConvexDecompDenom : ℝ :=
  17 + 14 * Real.exp 1

/-- Unfolding formula for `Papers.arxiv_2606_07443.exampleConvexDecompDenom`. -/
lemma exampleConvexDecompDenom_def :
    exampleConvexDecompDenom = 17 + 14 * Real.exp 1 := by rfl

/-- Positivity of `exampleConvexDecompDenom`. -/
lemma exampleConvexDecompDenom_pos : 0 < exampleConvexDecompDenom := by
  rw [exampleConvexDecompDenom_def]
  positivity

/-- High-set finsets $I_y \subseteq \mathrm{Fin}\,5$ ($y \in \mathrm{Fin}\,5$) for the $5 \times 5$
convex decomposition example:
$[0, 0], [0, 1], [1, 1], [1, 4], [2, 4]$ (corresponding to 1-indexed $[1,1], [1,2], [2,2],
[2,5], [3,5]$). -/
def exampleConvexDecompHighFinset : Fin 5 → Finset (Fin 5)
  | 0 => Finset.Icc 0 0
  | 1 => Finset.Icc 0 1
  | 2 => Finset.Icc 1 1
  | 3 => Finset.Icc 1 4
  | 4 => Finset.Icc 2 4

/-- Unfolding formula for `Papers.arxiv_2606_07443.exampleConvexDecompHighFinset`. -/
lemma exampleConvexDecompHighFinset_def (y : Fin 5) :
    exampleConvexDecompHighFinset y =
      match y with
      | 0 => Finset.Icc 0 0
      | 1 => Finset.Icc 0 1
      | 2 => Finset.Icc 1 1
      | 3 => Finset.Icc 1 4
      | 4 => Finset.Icc 2 4 := by
  fin_cases y <;> rfl

/-- High sets $H_y \subseteq \mathrm{Fin}\,5$ ($y \in \mathrm{Fin}\,5$) as `Set (Fin 5)`. -/
def exampleConvexDecompHighSet (y : Fin 5) : Set (Fin 5) :=
  (exampleConvexDecompHighFinset y : Set (Fin 5))

/-- Unfolding formula for `Papers.arxiv_2606_07443.exampleConvexDecompHighSet`. -/
lemma exampleConvexDecompHighSet_def (y : Fin 5) :
    exampleConvexDecompHighSet y = (exampleConvexDecompHighFinset y : Set (Fin 5)) := by rfl

/-- Membership characterization for `Papers.arxiv_2606_07443.exampleConvexDecompHighSet`. -/
@[simp, grind =]
lemma mem_exampleConvexDecompHighSet_iff {i y : Fin 5} :
    i ∈ exampleConvexDecompHighSet y ↔ i ∈ exampleConvexDecompHighFinset y := by rfl

/-- Column weights $\theta_0, \dots, \theta_4$ in the $5 \times 5$ convex decomposition example,
normalized by $D = 17 + 14 e$. -/
noncomputable def exampleConvexDecompScale : Fin 5 → ℝ
  | 0 => 10 / exampleConvexDecompDenom
  | 1 => 4 / exampleConvexDecompDenom
  | 2 => 3 / exampleConvexDecompDenom
  | 3 => 7 / exampleConvexDecompDenom
  | 4 => 7 / exampleConvexDecompDenom

/-- Unfolding formula for `Papers.arxiv_2606_07443.exampleConvexDecompScale`. -/
lemma exampleConvexDecompScale_def (y : Fin 5) :
    exampleConvexDecompScale y =
      match y with
      | 0 => 10 / exampleConvexDecompDenom
      | 1 => 4 / exampleConvexDecompDenom
      | 2 => 3 / exampleConvexDecompDenom
      | 3 => 7 / exampleConvexDecompDenom
      | 4 => 7 / exampleConvexDecompDenom := by
  fin_cases y <;> rfl

/-- Positivity of every column scale in `exampleConvexDecompScale`. -/
lemma exampleConvexDecompScale_pos (y : Fin 5) : 0 < exampleConvexDecompScale y := by
  have hD : 0 < exampleConvexDecompDenom := exampleConvexDecompDenom_pos
  fin_cases y <;> dsimp [exampleConvexDecompScale] <;> positivity

/-- The $5 \times 5$ staircase channel $Q(i, y) = \theta_y (1 + (e - 1) \mathbf{1}\{i \in I_y\})$
at $\varepsilon = 1$. -/
noncomputable def exampleConvexDecompChannel (i y : Fin 5) : ℝ :=
  exampleConvexDecompScale y *
    (1 + (Real.exp 1 - 1) * (exampleConvexDecompHighSet y).indicator 1 i)

/-- Unfolding formula for `Papers.arxiv_2606_07443.exampleConvexDecompChannel`. -/
lemma exampleConvexDecompChannel_def :
    exampleConvexDecompChannel = fun i y ↦
      exampleConvexDecompScale y *
        (1 + (Real.exp 1 - 1) * (exampleConvexDecompHighSet y).indicator 1 i) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2606_07443.exampleConvexDecompChannel`. -/
@[simp, grind =]
lemma exampleConvexDecompChannel_apply (i y : Fin 5) :
    exampleConvexDecompChannel i y =
      exampleConvexDecompScale y *
        (1 + (Real.exp 1 - 1) * (exampleConvexDecompHighSet y).indicator 1 i) := by rfl

/-- First layer LR-contiguous partition $\pi_1 = ([0, 0], [1, 4])$ (1-indexed $[1, 1], [2, 5]$)
corresponding to columns $\{0, 3\}$. -/
def exampleConvexDecompPart1 : LRPartition 5 2 where
  block j := match j with
    | ⟨0, _⟩ => Finset.Icc 0 0
    | ⟨1, _⟩ => Finset.Icc 1 4
  nonempty j := by
    fin_cases j <;> decide
  interval j := by
    fin_cases j
    · exact ⟨0, 0, by decide, rfl⟩
    · exact ⟨1, 4, by decide, rfl⟩
  ordered j₁ j₂ hlt x hx y hy := by
    fin_cases j₁ <;> fin_cases j₂ <;> simp_all [Finset.mem_Icc]; omega
  cover x := by
    fin_cases x <;> decide

/-- Second layer LR-contiguous partition $\pi_2 = ([0, 1], [2, 4])$ (1-indexed $[1, 2], [3, 5]$)
corresponding to columns $\{1, 4\}$. -/
def exampleConvexDecompPart2 : LRPartition 5 2 where
  block j := match j with
    | ⟨0, _⟩ => Finset.Icc 0 1
    | ⟨1, _⟩ => Finset.Icc 2 4
  nonempty j := by
    fin_cases j <;> decide
  interval j := by
    fin_cases j
    · exact ⟨0, 1, by decide, rfl⟩
    · exact ⟨2, 4, by decide, rfl⟩
  ordered j₁ j₂ hlt x hx y hy := by
    fin_cases j₁ <;> fin_cases j₂ <;> simp_all [Finset.mem_Icc]; omega
  cover x := by
    fin_cases x <;> decide

/-- Third layer LR-contiguous partition $\pi_3 = ([0, 0], [1, 1], [2, 4])$
(1-indexed $[1, 1], [2, 2], [3, 5]$) corresponding to columns $\{0, 2, 4\}$. -/
def exampleConvexDecompPart3 : LRPartition 5 3 where
  block j := match j with
    | ⟨0, _⟩ => Finset.Icc 0 0
    | ⟨1, _⟩ => Finset.Icc 1 1
    | ⟨2, _⟩ => Finset.Icc 2 4
  nonempty j := by
    fin_cases j <;> decide
  interval j := by
    fin_cases j
    · exact ⟨0, 0, by decide, rfl⟩
    · exact ⟨1, 1, by decide, rfl⟩
    · exact ⟨2, 4, by decide, rfl⟩
  ordered j₁ j₂ hlt x hx y hy := by
    fin_cases j₁ <;> fin_cases j₂ <;> simp_all [Finset.mem_Icc] <;> omega
  cover x := by
    fin_cases x <;> decide

/-- Output relabeling embedding `Fin 2 ↪ Fin 5` mapping $(0, 1) \mapsto (0, 3)$ for layer 1. -/
def exampleConvexDecompEmb1 : Fin 2 ↪ Fin 5 where
  toFun j := match j with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 3
  inj' j₁ j₂ h := by
    fin_cases j₁ <;> fin_cases j₂ <;> simp_all

/-- Output relabeling embedding `Fin 2 ↪ Fin 5` mapping $(0, 1) \mapsto (1, 4)$ for layer 2. -/
def exampleConvexDecompEmb2 : Fin 2 ↪ Fin 5 where
  toFun j := match j with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 4
  inj' j₁ j₂ h := by
    fin_cases j₁ <;> fin_cases j₂ <;> simp_all

/-- Output relabeling embedding `Fin 3 ↪ Fin 5` mapping $(0, 1, 2) \mapsto (0, 2, 4)$ for
layer 3. -/
def exampleConvexDecompEmb3 : Fin 3 ↪ Fin 5 where
  toFun j := match j with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 4
  inj' j₁ j₂ h := by
    fin_cases j₁ <;> fin_cases j₂ <;> simp_all

/-- Relabeled and zero-padded SPR mechanism $\widehat{Q}^{(1)}$ for layer 1. -/
noncomputable def exampleConvexDecompHat1 : Fin 5 → Fin 5 → ℝ :=
  relabelPad exampleConvexDecompEmb1 (sprChannel 1 exampleConvexDecompPart1)

/-- Unfolding formula for `Papers.arxiv_2606_07443.exampleConvexDecompHat1`. -/
lemma exampleConvexDecompHat1_def :
    exampleConvexDecompHat1 =
      relabelPad exampleConvexDecompEmb1 (sprChannel 1 exampleConvexDecompPart1) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2606_07443.exampleConvexDecompHat1`. -/
@[simp, grind =]
lemma exampleConvexDecompHat1_apply (i y : Fin 5) :
    exampleConvexDecompHat1 i y =
      relabelPad exampleConvexDecompEmb1 (sprChannel 1 exampleConvexDecompPart1) i y := by rfl

/-- Relabeled and zero-padded SPR mechanism $\widehat{Q}^{(2)}$ for layer 2. -/
noncomputable def exampleConvexDecompHat2 : Fin 5 → Fin 5 → ℝ :=
  relabelPad exampleConvexDecompEmb2 (sprChannel 1 exampleConvexDecompPart2)

/-- Unfolding formula for `Papers.arxiv_2606_07443.exampleConvexDecompHat2`. -/
lemma exampleConvexDecompHat2_def :
    exampleConvexDecompHat2 =
      relabelPad exampleConvexDecompEmb2 (sprChannel 1 exampleConvexDecompPart2) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2606_07443.exampleConvexDecompHat2`. -/
@[simp, grind =]
lemma exampleConvexDecompHat2_apply (i y : Fin 5) :
    exampleConvexDecompHat2 i y =
      relabelPad exampleConvexDecompEmb2 (sprChannel 1 exampleConvexDecompPart2) i y := by rfl

/-- Relabeled and zero-padded SPR mechanism $\widehat{Q}^{(3)}$ for layer 3. -/
noncomputable def exampleConvexDecompHat3 : Fin 5 → Fin 5 → ℝ :=
  relabelPad exampleConvexDecompEmb3 (sprChannel 1 exampleConvexDecompPart3)

/-- Unfolding formula for `Papers.arxiv_2606_07443.exampleConvexDecompHat3`. -/
lemma exampleConvexDecompHat3_def :
    exampleConvexDecompHat3 =
      relabelPad exampleConvexDecompEmb3 (sprChannel 1 exampleConvexDecompPart3) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2606_07443.exampleConvexDecompHat3`. -/
@[simp, grind =]
lemma exampleConvexDecompHat3_apply (i y : Fin 5) :
    exampleConvexDecompHat3 i y =
      relabelPad exampleConvexDecompEmb3 (sprChannel 1 exampleConvexDecompPart3) i y := by rfl

/-- Convex combination coefficients $(\beta_1, \beta_2, \beta_3)$ in the $5 \times 5$ example:
$\beta_1 = 7(e+1)/D$, $\beta_2 = 4(e+1)/D$, $\beta_3 = 3(e+2)/D$. -/
noncomputable def exampleConvexDecompWeights : ℝ × ℝ × ℝ :=
  (7 * (Real.exp 1 + 1) / exampleConvexDecompDenom,
   4 * (Real.exp 1 + 1) / exampleConvexDecompDenom,
   3 * (Real.exp 1 + 2) / exampleConvexDecompDenom)

/-- Unfolding formula for `Papers.arxiv_2606_07443.exampleConvexDecompWeights`. -/
lemma exampleConvexDecompWeights_def :
    exampleConvexDecompWeights =
      (7 * (Real.exp 1 + 1) / exampleConvexDecompDenom,
       4 * (Real.exp 1 + 1) / exampleConvexDecompDenom,
       3 * (Real.exp 1 + 2) / exampleConvexDecompDenom) := by rfl

/-- The three relabeled SPR mechanisms $\widehat{Q}^{(1)}, \widehat{Q}^{(2)}, \widehat{Q}^{(3)}$
belong to `ldpChannelSet (Fin 5) (Fin 5) 1` and are relabeled/zero-padded SPR channels. -/
theorem exampleConvexDecomp_hats_mem_ldpChannelSet :
    exampleConvexDecompHat1 ∈ ldpChannelSet (Fin 5) (Fin 5) 1 ∧
    exampleConvexDecompHat2 ∈ ldpChannelSet (Fin 5) (Fin 5) 1 ∧
    exampleConvexDecompHat3 ∈ ldpChannelSet (Fin 5) (Fin 5) 1 ∧
    IsRelabeledZeroPadded (sprChannel 1 exampleConvexDecompPart1) exampleConvexDecompHat1 ∧
    IsRelabeledZeroPadded (sprChannel 1 exampleConvexDecompPart2) exampleConvexDecompHat2 ∧
    IsRelabeledZeroPadded (sprChannel 1 exampleConvexDecompPart3) exampleConvexDecompHat3 := by
  have hk : (0 : ℕ) < 5 := by decide
  have h1 : (0 : ℝ) ≤ 1 := zero_le_one
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact relabelPad_mem_ldpChannelSet _ (sprChannel_mem_ldpChannelSet hk h1 _)
  · exact relabelPad_mem_ldpChannelSet _ (sprChannel_mem_ldpChannelSet hk h1 _)
  · exact relabelPad_mem_ldpChannelSet _ (sprChannel_mem_ldpChannelSet hk h1 _)
  · exact relabelPad_isRelabeledZeroPadded _ _
  · exact relabelPad_isRelabeledZeroPadded _ _
  · exact relabelPad_isRelabeledZeroPadded _ _

private lemma channel_eq_ite_example (i y : Fin 5) :
    exampleConvexDecompChannel i y =
      exampleConvexDecompScale y *
        (if i ∈ exampleConvexDecompHighFinset y then Real.exp 1 else 1) := by
  rw [exampleConvexDecompChannel_apply, exampleConvexDecompHighSet_def]
  by_cases hi : i ∈ exampleConvexDecompHighFinset y
  · rw [Set.indicator_of_mem (Finset.mem_coe.mpr hi), Pi.one_apply, ite_eq_left hi]
    ring
  · rw [Set.indicator_of_notMem (Finset.mem_coe.not.mpr hi), ite_eq_right hi]
    ring

private lemma sum_fin5 (f : Fin 5 → ℝ) :
    ∑ y : Fin 5, f y = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [Fin.sum_univ_five]

private lemma hat1_eval (i y : Fin 5) :
    exampleConvexDecompHat1 i y =
      if y = 0 then (if i ∈ Finset.Icc 0 0 then Real.exp 1 else 1) / (Real.exp 1 + 1)
      else if y = 3 then (if i ∈ Finset.Icc 1 4 then Real.exp 1 else 1) / (Real.exp 1 + 1)
      else 0 := by
  rw [exampleConvexDecompHat1_def]
  have hcast : Real.exp 1 + ((2 : ℕ) : ℝ) - 1 = Real.exp 1 + 1 := by
    push_cast
    ring
  fin_cases y
  · change relabelPad exampleConvexDecompEmb1 (sprChannel 1 exampleConvexDecompPart1) i
        (exampleConvexDecompEmb1 0) = _
    rw [relabelPad_apply_emb, sprChannel_apply, hcast]
    simp [exampleConvexDecompPart1]
  · have hnot : (1 : Fin 5) ∉ Set.range exampleConvexDecompEmb1 := by
      rintro ⟨j, hj⟩
      fin_cases j
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
    change relabelPad exampleConvexDecompEmb1 (sprChannel 1 exampleConvexDecompPart1) i
        (1 : Fin 5) = _
    rw [relabelPad_apply_of_notMem_range _ _ i hnot]
    simp
  · have hnot : (2 : Fin 5) ∉ Set.range exampleConvexDecompEmb1 := by
      rintro ⟨j, hj⟩
      fin_cases j
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
    change relabelPad exampleConvexDecompEmb1 (sprChannel 1 exampleConvexDecompPart1) i
        (2 : Fin 5) = _
    rw [relabelPad_apply_of_notMem_range _ _ i hnot]
    simp
  · change relabelPad exampleConvexDecompEmb1 (sprChannel 1 exampleConvexDecompPart1) i
        (exampleConvexDecompEmb1 1) = _
    rw [relabelPad_apply_emb, sprChannel_apply, hcast]
    simp [exampleConvexDecompPart1]
  · have hnot : (4 : Fin 5) ∉ Set.range exampleConvexDecompEmb1 := by
      rintro ⟨j, hj⟩
      fin_cases j
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
    change relabelPad exampleConvexDecompEmb1 (sprChannel 1 exampleConvexDecompPart1) i
        (4 : Fin 5) = _
    rw [relabelPad_apply_of_notMem_range _ _ i hnot]
    simp

private lemma hat2_eval (i y : Fin 5) :
    exampleConvexDecompHat2 i y =
      if y = 1 then (if i ∈ Finset.Icc 0 1 then Real.exp 1 else 1) / (Real.exp 1 + 1)
      else if y = 4 then (if i ∈ Finset.Icc 2 4 then Real.exp 1 else 1) / (Real.exp 1 + 1)
      else 0 := by
  rw [exampleConvexDecompHat2_def]
  have hcast : Real.exp 1 + ((2 : ℕ) : ℝ) - 1 = Real.exp 1 + 1 := by
    push_cast
    ring
  fin_cases y
  · have hnot : (0 : Fin 5) ∉ Set.range exampleConvexDecompEmb2 := by
      rintro ⟨j, hj⟩
      fin_cases j
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
    change relabelPad exampleConvexDecompEmb2 (sprChannel 1 exampleConvexDecompPart2) i
        (0 : Fin 5) = _
    rw [relabelPad_apply_of_notMem_range _ _ i hnot]
    simp
  · change relabelPad exampleConvexDecompEmb2 (sprChannel 1 exampleConvexDecompPart2) i
        (exampleConvexDecompEmb2 0) = _
    rw [relabelPad_apply_emb, sprChannel_apply, hcast]
    simp [exampleConvexDecompPart2]
  · have hnot : (2 : Fin 5) ∉ Set.range exampleConvexDecompEmb2 := by
      rintro ⟨j, hj⟩
      fin_cases j
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
    change relabelPad exampleConvexDecompEmb2 (sprChannel 1 exampleConvexDecompPart2) i
        (2 : Fin 5) = _
    rw [relabelPad_apply_of_notMem_range _ _ i hnot]
    simp
  · have hnot : (3 : Fin 5) ∉ Set.range exampleConvexDecompEmb2 := by
      rintro ⟨j, hj⟩
      fin_cases j
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
    change relabelPad exampleConvexDecompEmb2 (sprChannel 1 exampleConvexDecompPart2) i
        (3 : Fin 5) = _
    rw [relabelPad_apply_of_notMem_range _ _ i hnot]
    simp
  · change relabelPad exampleConvexDecompEmb2 (sprChannel 1 exampleConvexDecompPart2) i
        (exampleConvexDecompEmb2 1) = _
    rw [relabelPad_apply_emb, sprChannel_apply, hcast]
    simp [exampleConvexDecompPart2]

private lemma hat3_eval (i y : Fin 5) :
    exampleConvexDecompHat3 i y =
      if y = 0 then (if i ∈ Finset.Icc 0 0 then Real.exp 1 else 1) / (Real.exp 1 + 2)
      else if y = 2 then (if i ∈ Finset.Icc 1 1 then Real.exp 1 else 1) / (Real.exp 1 + 2)
      else if y = 4 then (if i ∈ Finset.Icc 2 4 then Real.exp 1 else 1) / (Real.exp 1 + 2)
      else 0 := by
  rw [exampleConvexDecompHat3_def]
  have hcast : Real.exp 1 + ((3 : ℕ) : ℝ) - 1 = Real.exp 1 + 2 := by
    push_cast
    ring
  fin_cases y
  · change relabelPad exampleConvexDecompEmb3 (sprChannel 1 exampleConvexDecompPart3) i
        (exampleConvexDecompEmb3 0) = _
    rw [relabelPad_apply_emb, sprChannel_apply, hcast]
    simp [exampleConvexDecompPart3]
  · have hnot : (1 : Fin 5) ∉ Set.range exampleConvexDecompEmb3 := by
      rintro ⟨j, hj⟩
      fin_cases j
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
    change relabelPad exampleConvexDecompEmb3 (sprChannel 1 exampleConvexDecompPart3) i
        (1 : Fin 5) = _
    rw [relabelPad_apply_of_notMem_range _ _ i hnot]
    simp
  · change relabelPad exampleConvexDecompEmb3 (sprChannel 1 exampleConvexDecompPart3) i
        (exampleConvexDecompEmb3 1) = _
    rw [relabelPad_apply_emb, sprChannel_apply, hcast]
    simp [exampleConvexDecompPart3]
  · have hnot : (3 : Fin 5) ∉ Set.range exampleConvexDecompEmb3 := by
      rintro ⟨j, hj⟩
      fin_cases j
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
    change relabelPad exampleConvexDecompEmb3 (sprChannel 1 exampleConvexDecompPart3) i
        (3 : Fin 5) = _
    rw [relabelPad_apply_of_notMem_range _ _ i hnot]
    simp
  · change relabelPad exampleConvexDecompEmb3 (sprChannel 1 exampleConvexDecompPart3) i
        (exampleConvexDecompEmb3 2) = _
    rw [relabelPad_apply_emb, sprChannel_apply, hcast]
    simp [exampleConvexDecompPart3]

/-- Verification of the $5 \times 5$ convex decomposition example at $\varepsilon = 1$:
$Q$ is a staircase channel in `ldpChannelSet (Fin 5) (Fin 5) 1`, all weights $\beta_1, \beta_2,
\beta_3$ are strictly positive with $\beta_1 + \beta_2 + \beta_3 = 1$, and
$Q = \beta_1 \widehat{Q}^{(1)} + \beta_2 \widehat{Q}^{(2)} + \beta_3 \widehat{Q}^{(3)}$. -/
theorem exampleConvexDecomp_eq :
    let β₁ := exampleConvexDecompWeights.1
    let β₂ := exampleConvexDecompWeights.2.1
    let β₃ := exampleConvexDecompWeights.2.2
    IsStaircase 1 exampleConvexDecompChannel ∧
    exampleConvexDecompChannel ∈ ldpChannelSet (Fin 5) (Fin 5) 1 ∧
    0 < β₁ ∧ 0 < β₂ ∧ 0 < β₃ ∧
    β₁ + β₂ + β₃ = 1 ∧
    exampleConvexDecompChannel =
      β₁ • exampleConvexDecompHat1 +
        β₂ • exampleConvexDecompHat2 +
        β₃ • exampleConvexDecompHat3 := by
  dsimp only
  have hD_pos : 0 < exampleConvexDecompDenom := exampleConvexDecompDenom_pos
  have hD_ne : exampleConvexDecompDenom ≠ 0 := hD_pos.ne'
  have he1_ne : Real.exp 1 + 1 ≠ 0 := by positivity
  have he2_ne : Real.exp 1 + 2 ≠ 0 := by positivity
  have hst : IsStaircase 1 exampleConvexDecompChannel :=
    isStaircase_of_staircase_form zero_lt_one fun y ↦
      Or.inr ⟨exampleConvexDecompScale y, exampleConvexDecompHighSet y,
        exampleConvexDecompScale_pos y, fun _ ↦ rfl⟩
  have hmem : exampleConvexDecompChannel ∈ ldpChannelSet (Fin 5) (Fin 5) 1 := by
    rw [mem_ldpChannelSet_iff]
    refine ⟨?_, (isStaircase_iff.mp hst).1⟩
    rw [InformationTheory.isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun i y ↦ ?_, fun i ↦ ?_⟩
    · rw [channel_eq_ite_example]
      have hs := (exampleConvexDecompScale_pos y).le
      have hexp := Real.exp_nonneg 1
      by_cases hi : i ∈ exampleConvexDecompHighFinset y <;> simp [hi, hs, hexp, mul_nonneg]
    · rw [sum_fin5]
      fin_cases i <;>
        simp only [channel_eq_ite_example, exampleConvexDecompScale_def,
          exampleConvexDecompHighFinset_def, exampleConvexDecompDenom_def] <;>
        norm_num <;>
        field_simp <;>
        ring
  refine ⟨hst, hmem, ?_, ?_, ?_, ?_, ?_⟩
  · rw [exampleConvexDecompWeights_def]
    positivity
  · rw [exampleConvexDecompWeights_def]
    positivity
  · rw [exampleConvexDecompWeights_def]
    positivity
  · rw [exampleConvexDecompWeights_def, exampleConvexDecompDenom_def]
    field_simp
    ring
  · ext i y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, exampleConvexDecompWeights_def]
    fin_cases i <;> fin_cases y <;>
      simp only [channel_eq_ite_example, exampleConvexDecompScale_def,
        exampleConvexDecompHighFinset_def, hat1_eval, hat2_eval, hat3_eval] <;>
      norm_num <;>
      field_simp [hD_ne, he1_ne, he2_ne] <;>
      ring

end ExampleConvexDecomposition

end Papers.arxiv_2606_07443
