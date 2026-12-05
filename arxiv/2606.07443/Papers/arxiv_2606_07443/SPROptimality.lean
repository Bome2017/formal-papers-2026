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

public import PaperLib.Geometry.Convex.MinkowskiCaratheodory
public import Papers.arxiv_2606_07443.Coarsening
public import Papers.arxiv_2606_07443.ConvexHullSPR
public import Papers.arxiv_2606_07443.Defs
public import Papers.arxiv_2606_07443.Reduction

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Geometry of SPR Optimality and $f$-Divergence Maximization

This module completes the geometric characterization of the fixed-output joint range
$\mathcal{R}_Y(p, q)$ under pure $\varepsilon$-local differential privacy ($\varepsilon > 0$) and
derives the sort--partition--randomize (SPR) optimality theorem for Csiszár $f$-divergences, both
without and with an output-alphabet constraint:

1. **Extreme-point characterization and convex-hull polytope structure**:
   `Papers.arxiv_2606_07443.extremePoints_jointRange_isSPRInduced_of_strict`,
   `Papers.arxiv_2606_07443.extremePoints_jointRange_subset_isSPRInduced_of_strict`,
   `Papers.arxiv_2606_07443.extremePoints_jointRange_isSPRInduced`,
   `Papers.arxiv_2606_07443.extremePoints_jointRange_subset_isSPRInduced`, and
   `Papers.arxiv_2606_07443.jointRange_eq_convexHull_isSPRInduced`.
2. **SPR optimality for Csiszár $f$-divergences (unconstrained and output-constrained)**:
   `Papers.arxiv_2606_07443.discreteFDiv_pushforwardDist_relabelPad`,
   `Papers.arxiv_2606_07443.exists_spr_optimal_unconstrained`,
   `Papers.arxiv_2606_07443.exists_spr_optimal_unconstrained_fDiv`,
   `Papers.arxiv_2606_07443.exists_spr_optimal_unconstrained_general`,
   `Papers.arxiv_2606_07443.exists_spr_optimal_constrained`, and
   `Papers.arxiv_2606_07443.exists_spr_optimal_constrained_fDiv`.
3. **Intended-domain $k = 5, \ell = 2, \varepsilon = 2$ polytope non-vacuity check**:
   `Papers.arxiv_2606_07443.exampleFig2P`,
   `Papers.arxiv_2606_07443.exampleFig2Q`, and
   `Papers.arxiv_2606_07443.exampleFig2_joint_nonvacuity`.

## Main declarations

- `Papers.arxiv_2606_07443.extremePoints_jointRange_isSPRInduced_of_strict`,
  `Papers.arxiv_2606_07443.extremePoints_jointRange_subset_isSPRInduced_of_strict`,
  `Papers.arxiv_2606_07443.extremePoints_jointRange_isSPRInduced`,
  `Papers.arxiv_2606_07443.extremePoints_jointRange_subset_isSPRInduced`,
  `Papers.arxiv_2606_07443.jointRange_eq_convexHull_isSPRInduced`:
  every extreme point of $\mathcal{R}_Y(p, q)$ for LR-sorted $(p, q)$ is induced by an SPR
  mechanism with $s \le \min(|Y|, k)$ active outputs up to relabeling and zero-padding, and
  $\mathcal{R}_Y(p, q)$ is the convex hull of its SPR-induced points.
- `Papers.arxiv_2606_07443.discreteFDiv_pushforwardDist_relabelPad`,
  `Papers.arxiv_2606_07443.exists_spr_optimal_unconstrained`,
  `Papers.arxiv_2606_07443.exists_spr_optimal_unconstrained_fDiv`,
  `Papers.arxiv_2606_07443.exists_spr_optimal_unconstrained_general`,
  `Papers.arxiv_2606_07443.exists_spr_optimal_constrained`,
  `Papers.arxiv_2606_07443.exists_spr_optimal_constrained_fDiv`:
  attainment of the maximum $f$-divergence by an SPR mechanism with at most $k$ active outputs
  across all finite-output $\varepsilon$-LDP channels, and with at most $\ell$ active outputs
  across $\ell$-output $\varepsilon$-LDP channels ($1 \le \ell \le k$).
- `Papers.arxiv_2606_07443.exampleFig2P`,
  `Papers.arxiv_2606_07443.exampleFig2P_def`,
  `Papers.arxiv_2606_07443.exampleFig2Q`,
  `Papers.arxiv_2606_07443.exampleFig2Q_def`,
  `Papers.arxiv_2606_07443.exampleFig2_joint_nonvacuity`:
  representative $k = 5, \ell = 2, \varepsilon = 2$ hypothesis pair and verification of joint
  hypotheses, extreme-point nonemptiness, and the $2(k - 1) + 2 = 10$ SPR candidate bound.

## Source correspondence

From `arXiv:2606.07443v1` (`sections/03_main_results.tex` and
`sections/04_geometry_of_spr_optimality.tex`), proved under
standard Lean axioms:
- Section 3 and Section 4:
  `extremePoints_jointRange_isSPRInduced_of_strict`,
  `extremePoints_jointRange_subset_isSPRInduced_of_strict`,
  `extremePoints_jointRange_isSPRInduced`,
  `extremePoints_jointRange_subset_isSPRInduced`,
  `jointRange_eq_convexHull_isSPRInduced`.
- Section 3 and Section 4:
  `discreteFDiv_pushforwardDist_relabelPad`,
  `exists_spr_optimal_unconstrained`,
  `exists_spr_optimal_unconstrained_fDiv`,
  `exists_spr_optimal_unconstrained_general`,
  `exists_spr_optimal_constrained`,
  `exists_spr_optimal_constrained_fDiv`.
- Section 4:
  `exampleFig2P`, `exampleFig2P_def`, `exampleFig2Q`, `exampleFig2Q_def`,
  `exampleFig2_joint_nonvacuity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_07443

open scoped BigOperators ENNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

section ExtremePointsAreSPR

private lemma eq_of_mem_extremePoints_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} (hK : Convex ℝ K) {x : E} (hext : x ∈ extremePoints ℝ K)
    {N : ℕ} {β : Fin N → ℝ} {z : Fin N → E}
    (hβ_pos : ∀ r : Fin N, 0 < β r) (hβ_sum : ∑ r : Fin N, β r = 1)
    (hz_mem : ∀ r : Fin N, z r ∈ K) (hx_eq : x = ∑ r : Fin N, β r • z r)
    (r₀ : Fin N) : z r₀ = x := by
  have hsplit := (Finset.add_sum_erase Finset.univ (fun r ↦ β r) (Finset.mem_univ r₀)).symm
  rw [hβ_sum] at hsplit
  have hrem_nn : 0 ≤ ∑ r ∈ Finset.univ.erase r₀, β r :=
    Finset.sum_nonneg fun r _ ↦ (hβ_pos r).le
  rcases eq_or_lt_of_le hrem_nn with hrem_zero | hrem_pos
  · have herase_empty : Finset.univ.erase r₀ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro r hr
      have hle : β r ≤ ∑ r' ∈ Finset.univ.erase r₀, β r' :=
        Finset.single_le_sum (fun r' _ ↦ (hβ_pos r').le) hr
      linarith [hβ_pos r]
    have hβ₀_one : β r₀ = 1 := by
      rw [herase_empty, Finset.sum_empty, add_zero] at hsplit
      exact hsplit.symm
    have hsum_z := (Finset.add_sum_erase Finset.univ (fun r ↦ β r • z r)
      (Finset.mem_univ r₀)).symm
    rw [herase_empty, Finset.sum_empty, add_zero, hβ₀_one, one_smul] at hsum_z
    exact (hx_eq.trans hsum_z).symm
  · set c := ∑ r ∈ Finset.univ.erase r₀, β r
    let w : E := ∑ r ∈ Finset.univ.erase r₀, (β r / c) • z r
    have hw_mem : w ∈ K := by
      refine hK.sum_mem (fun r _ ↦ div_nonneg (hβ_pos r).le hrem_pos.le) ?_
        (fun r _ ↦ hz_mem r)
      rw [← Finset.sum_div, div_self hrem_pos.ne']
    have hsum_z := (Finset.add_sum_erase Finset.univ (fun r ↦ β r • z r)
      (Finset.mem_univ r₀)).symm
    have hcw : c • w = ∑ r ∈ Finset.univ.erase r₀, β r • z r := by
      dsimp [w]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [smul_smul, mul_div_cancel₀ _ hrem_pos.ne']
    have hseg : x ∈ openSegment ℝ (z r₀) w :=
      ⟨β r₀, c, hβ_pos r₀, hrem_pos, hsplit.symm, by rw [hx_eq, hsum_z, hcw]⟩
    exact (mem_extremePoints.mp hext).2 (z r₀) (hz_mem r₀) w hw_mem hseg |>.1

private lemma postProcess_const_eq_relabelPad_trivial {k s : ℕ} (hk : 0 < k) {Y : Type*}
    [DecidableEq Y] {ε : ℝ} (hε : 0 ≤ ε) (π : LRPartition k s) (τ : Fin s → Y) (y₀ : Y)
    (hτ : ∀ j : Fin s, τ j = y₀) :
    postProcess τ (sprChannel ε π) =
      relabelPad ⟨fun _ : Fin 1 ↦ y₀, fun a b _ ↦ Subsingleton.elim a b⟩
        (sprChannel ε (LRPartition.trivial hk)) := by
  have hM := (mem_ldpChannelSet_iff.mp (sprChannel_mem_ldpChannelSet hk hε π)).1
  have htriv : ∀ x : Fin k, sprChannel ε (LRPartition.trivial hk) x 0 = 1 := by
    intro x
    have hrow := (mem_ldpChannelSet_iff.mp
      (sprChannel_mem_ldpChannelSet hk hε (LRPartition.trivial hk))).1.sum_eq_one x
    simpa [Fin.sum_univ_one] using hrow
  ext x y
  by_cases hy : y = y₀
  · rw [hy]
    have hfilt : Finset.univ.filter (fun j : Fin s ↦ τ j = y₀) = Finset.univ := by
      ext j; simp [hτ j]
    have hemb :
        relabelPad ⟨fun _ : Fin 1 ↦ y₀, fun a b _ ↦ Subsingleton.elim a b⟩
          (sprChannel ε (LRPartition.trivial hk)) x y₀ =
        sprChannel ε (LRPartition.trivial hk) x 0 :=
      relabelPad_apply_emb ⟨fun _ : Fin 1 ↦ y₀, fun a b _ ↦ Subsingleton.elim a b⟩ _ x 0
    rw [postProcess_apply, hfilt, hM.sum_eq_one x, hemb, htriv x]
  · have hfilt : Finset.univ.filter (fun j : Fin s ↦ τ j = y) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j _ hj
      exact hy (hj.symm.trans (hτ j))
    have hnot : y ∉ Set.range (⟨fun _ : Fin 1 ↦ y₀, fun a b _ ↦ Subsingleton.elim a b⟩ :
        Fin 1 ↪ Y) := by
      rintro ⟨_, h⟩
      exact hy h.symm
    rw [postProcess_apply, hfilt, Finset.sum_empty,
      relabelPad_apply_of_notMem_range _ _ x hnot]

/-- **Extreme points are sort--partition--randomize (strict LR order)**: if $(p, q)$ on
$\mathrm{Fin}\,k$ ($k > 0$) is in strict extended likelihood-ratio order and $\varepsilon > 0$,
then every extreme point $(u, v)$ of $\mathcal{R}_Y(p, q)$ is induced by an SPR mechanism $Q^\pi$
with $s \le |Y|$ and $s \le k$ active outputs, up to relabeling active outputs into $Y$ and
padding remaining columns with zeros. -/
theorem extremePoints_jointRange_isSPRInduced_of_strict {k : ℕ} (hk : 0 < k)
    {Y : Type*} [Fintype Y] {ε : ℝ} (hε : 0 < ε)
    {p q : Fin k → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) (hlr : IsStrictLROrdered p q)
    {u v : Y → ℝ} (hext : (u, v) ∈ extremePoints ℝ (jointRange ε p q Y)) :
    ∃ (s : ℕ) (π : LRPartition k s) (Q : Fin k → Y → ℝ),
      s ≤ Fintype.card Y ∧ s ≤ k ∧
      IsRelabeledZeroPadded (sprChannel ε π) Q ∧
      u = pushforwardDist Q p ∧ v = pushforwardDist Q q := by
  classical
  obtain ⟨m, hm, Q_tilde, τ, hQ_tilde, hStair, huv, hcontig⟩ :=
    extremePoints_admit_lrContiguous_staircase_refinement hk hε hp hq hlr hext
  obtain ⟨N, hN, π_fam, Q_hat, β, hβ_pos, hβ_sum, hQ_hat_mem, hQ_hat_pad, hQ_eq⟩ :=
    exists_spr_convex_combination hk hm hε hQ_tilde hStair hcontig
  let z : Fin N → (Y → ℝ) × (Y → ℝ) := fun r ↦
    (pushforwardDist (postProcess τ (Q_hat r)) p,
     pushforwardDist (postProcess τ (Q_hat r)) q)
  have hz_mem : ∀ r : Fin N, z r ∈ jointRange ε p q Y := fun r ↦
    mem_jointRange_iff.mpr ⟨postProcess τ (Q_hat r),
      postProcess_mem_ldpChannelSet τ (hQ_hat_mem r), rfl, rfl⟩
  have huv_sum : (u, v) = ∑ r : Fin N, β r • z r := by
    rw [huv, hQ_eq, postProcess_sum, pushforwardDist_sum, pushforwardDist_sum]
    simp_rw [postProcess_smul, pushforwardDist_smul]
    refine Prod.ext ?_ ?_ <;> ext y <;> simp [z, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
  let r₀ : Fin N := ⟨0, hN⟩
  have hz₀_eq : z r₀ = (u, v) :=
    eq_of_mem_extremePoints_sum (convex_jointRange (Y := Y) ε p q) hext hβ_pos hβ_sum hz_mem
      huv_sum r₀
  set s₀ := (π_fam r₀).1
  set π₀ := (π_fam r₀).2
  obtain ⟨f, hf_eq⟩ := (isRelabeledZeroPadded_iff_eq_relabelPad _ _).mp (hQ_hat_pad r₀)
  have hpost_eq : postProcess τ (Q_hat r₀) = postProcess (τ ∘ f) (sprChannel ε π₀) := by
    rw [hf_eq, postProcess_relabelPad]
  let τ' : Fin s₀ → Y := τ ∘ f
  have hs₀_ge1 : 1 ≤ s₀ := π₀.one_le_of_pos hk
  have hs₀_pos : 0 < s₀ := hs₀_ge1
  set A := Finset.univ.image τ'
  have hA_ne : A.Nonempty := ⟨τ' ⟨0, hs₀_pos⟩, Finset.mem_image_of_mem τ' (Finset.mem_univ _)⟩
  have ht_ge1 : 1 ≤ A.card := Finset.card_pos.mpr hA_ne
  have huv_τ' :
      (pushforwardDist (postProcess τ' (sprChannel ε π₀)) p,
       pushforwardDist (postProcess τ' (sprChannel ε π₀)) q) = (u, v) := by
    simpa only [z, hpost_eq] using hz₀_eq
  rcases eq_or_lt_of_le ht_ge1 with ht_eq1 | ht_gt1
  · obtain ⟨y₀, hy₀⟩ := Finset.card_eq_one.mp ht_eq1.symm
    have hτ'_const : ∀ j : Fin s₀, τ' j = y₀ := fun j ↦
      Finset.mem_singleton.mp (hy₀ ▸ Finset.mem_image_of_mem τ' (Finset.mem_univ j))
    let emb1 : Fin 1 ↪ Y := ⟨fun _ ↦ y₀, fun a b _ ↦ Subsingleton.elim a b⟩
    have hconst_eq := postProcess_const_eq_relabelPad_trivial hk hε.le π₀ τ' y₀ hτ'_const
    have hcard_Y : 1 ≤ Fintype.card Y := by
      simpa using Fintype.card_le_of_embedding emb1
    refine ⟨1, LRPartition.trivial hk, relabelPad emb1 (sprChannel ε (LRPartition.trivial hk)),
      hcard_Y, hk, relabelPad_isRelabeledZeroPadded emb1 _, ?_, ?_⟩
    · rw [← (Prod.mk.injEq _ _ _ _).mp huv_τ' |>.1, hconst_eq]
    · rw [← (Prod.mk.injEq _ _ _ _).mp huv_τ' |>.2, hconst_eq]
  · have ht_le_s₀ : A.card ≤ s₀ := by
      simpa using Finset.card_image_le (f := τ') (s := Finset.univ)
    have ht_eq_s₀ : A.card = s₀ := by
      rcases lt_or_eq_of_le ht_le_s₀ with ht_lt | heq
      · exfalso
        have hnot := not_mem_extremePoints_of_nontrivial_coarsening hε.le hp hq π₀ τ' ht_gt1 ht_lt
        rw [huv_τ'] at hnot
        exact hnot hext
      · exact heq
    have hinj : Function.Injective τ' := by
      have hcard : (Finset.univ.image τ').card = (Finset.univ : Finset (Fin s₀)).card := by
        simpa using ht_eq_s₀
      have hinjOn := Finset.card_image_iff.mp hcard
      intro j₁ j₂ hτ
      exact hinjOn (Finset.mem_univ j₁) (Finset.mem_univ j₂) hτ
    let g : Fin s₀ ↪ Y := ⟨τ', hinj⟩
    have hpost_pad : postProcess τ' (sprChannel ε π₀) = relabelPad g (sprChannel ε π₀) := by
      ext x y
      simp only [postProcess_apply, relabelPad_apply, Finset.sum_filter]
      rfl
    have hs₀_le_Y : s₀ ≤ Fintype.card Y := by
      simpa using Fintype.card_le_of_embedding g
    refine ⟨s₀, π₀, relabelPad g (sprChannel ε π₀), hs₀_le_Y, π₀.card_le,
      relabelPad_isRelabeledZeroPadded g _, ?_, ?_⟩
    · rw [← (Prod.mk.injEq _ _ _ _).mp huv_τ' |>.1, hpost_pad]
    · rw [← (Prod.mk.injEq _ _ _ _).mp huv_τ' |>.2, hpost_pad]

/-- Subset form of `extremePoints_jointRange_isSPRInduced_of_strict` under strict extended
likelihood-ratio order. -/
theorem extremePoints_jointRange_subset_isSPRInduced_of_strict {k : ℕ} (hk : 0 < k)
    {Y : Type*} [Fintype Y] {ε : ℝ} (hε : 0 < ε)
    {p q : Fin k → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) (hlr : IsStrictLROrdered p q) :
    extremePoints ℝ (jointRange ε p q Y) ⊆
      {uv : (Y → ℝ) × (Y → ℝ) | IsSPRInduced ε p q Y uv.1 uv.2} := by
  rintro ⟨u, v⟩ hext
  obtain ⟨s, π, Q, _, _, hpad, hu, hv⟩ :=
    extremePoints_jointRange_isSPRInduced_of_strict hk hε hp hq hlr hext
  exact isSPRInduced_iff.mpr ⟨s, π, Q, hpad, hu, hv⟩

private lemma exists_lrSorted_quotient.{u} {n : ℕ} {P₀ P₁ : Fin n → ℝ}
    (hP₀ : IsProbDist P₀) (hP₁ : IsProbDist P₁) (hsrt : IsLRSorted P₀ P₁) :
    ∃ (k : ℕ) (_ : 0 < k) (p q : Fin k → ℝ) (_ : Fin n → Fin k),
      k ≤ n ∧
      IsProbDist p ∧ IsProbDist q ∧ IsStrictLROrdered p q ∧
      (∀ (Y : Type u) [Fintype Y] (ε : ℝ),
        jointRange ε P₀ P₁ Y = jointRange ε p q Y) ∧
      (∀ (s : ℕ) (π' : LRPartition k s), ∃ π : LRPartition n s,
        ∀ ε : ℝ,
          pushforwardDist (sprChannel ε π) P₀ = pushforwardDist (sprChannel ε π') p ∧
          pushforwardDist (sprChannel ε π) P₁ = pushforwardDist (sprChannel ε π') q) ∧
      (∀ (s : ℕ) (π' : LRPartition k s) (Y : Type u) [Fintype Y] [DecidableEq Y]
          (Q' : Fin k → Y → ℝ) (ε : ℝ),
        IsRelabeledZeroPadded (sprChannel ε π') Q' →
        ∃ (π : LRPartition n s) (Q : Fin n → Y → ℝ),
          IsRelabeledZeroPadded (sprChannel ε π) Q ∧
          pushforwardDist Q P₀ = pushforwardDist Q' p ∧
          pushforwardDist Q P₁ = pushforwardDist Q' q) := by
  classical
  obtain ⟨x_pos, hx_pos⟩ := hP₀.exists_pos
  have hn : 0 < n := Nat.zero_lt_of_lt x_pos.2
  let S : Finset (Fin n) := Finset.univ.filter (fun x ↦ P₀ x ≠ 0 ∨ P₁ x ≠ 0)
  have hS_ne : S.Nonempty := ⟨x_pos, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hx_pos.ne'⟩⟩
  have hzero_of_notMem : ∀ {x : Fin n}, x ∉ S → P₀ x = 0 ∧ P₁ x = 0 := by
    intro x hx
    have hnot : ¬ (P₀ x ≠ 0 ∨ P₁ x ≠ 0) :=
      fun h ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
    push Not at hnot
    exact hnot
  have hsum_pos : ∀ x ∈ S, 0 < P₀ x + P₁ x := by
    intro x hx
    rcases (Finset.mem_filter.mp hx).2 with h0 | h1
    · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (hP₀.nonneg x) h0.symm) (hP₁.nonneg x)
    · exact add_pos_of_nonneg_of_pos (hP₀.nonneg x) (lt_of_le_of_ne (hP₁.nonneg x) h1.symm)
  let score : Fin n → ℝ := fun x ↦ P₀ x / (P₀ x + P₁ x)
  have hscore_mono : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → score x ≤ score y := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · dsimp [score]
      rw [div_le_div_iff₀ (hsum_pos x hx) (hsum_pos y hy)]
      have hord := isLRSorted_iff.mp hsrt x y hlt
      linarith
  let scores : Finset ℝ := S.image score
  have hscores_ne : scores.Nonempty := hS_ne.image score
  let vals : List ℝ := scores.sort (· ≤ ·)
  let k : ℕ := vals.length
  have hk_eq_card : k = scores.card := Finset.length_sort (· ≤ ·)
  have hk : 0 < k := by
    rw [hk_eq_card]
    exact Finset.card_pos.mpr hscores_ne
  have hk_le_n : k ≤ n := by
    calc k = (S.image score).card := hk_eq_card
      _ ≤ S.card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ S)
      _ = n := by simp
  let valAt : Fin k → ℝ := fun r ↦ vals[r.1]
  have hvals_strict : ∀ r₁ r₂ : Fin k, r₁ < r₂ → valAt r₁ < valAt r₂ := by
    intro r₁ r₂ hlt
    have hle : valAt r₁ ≤ valAt r₂ :=
      List.pairwise_iff_getElem.mp (scores.pairwise_sort (· ≤ ·)) r₁.1 r₂.1 r₁.2 r₂.2 hlt
    have hne : valAt r₁ ≠ valAt r₂ := fun heq ↦
      hlt.ne (Fin.ext ((List.Nodup.getElem_inj_iff (scores.sort_nodup (· ≤ ·))).mp heq))
    exact lt_of_le_of_ne hle hne
  have hvals_inj : Function.Injective valAt := by
    intro r₁ r₂ heq
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · exact absurd heq (hvals_strict r₁ r₂ hlt).ne
    · rfl
    · exact absurd heq.symm (hvals_strict r₂ r₁ hgt).ne
  have hmem_vals : ∀ x ∈ S, ∃ r : Fin k, valAt r = score x := by
    intro x hx
    have hm : score x ∈ vals := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem score hx)
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hm
    exact ⟨⟨idx, hidx⟩, hget⟩
  let φ : Fin n → Fin k := fun x ↦ if hx : x ∈ S then (hmem_vals x hx).choose else ⟨0, hk⟩
  have hφ_spec : ∀ x ∈ S, valAt (φ x) = score x := by
    intro x hx
    simp only [φ, hx, ↓reduceDIte]
    exact (hmem_vals x hx).choose_spec
  have hφ_mono_S : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → φ x ≤ φ y := by
    intro x hx y hy hxy
    by_contra! hgt
    have hlt := hvals_strict (φ y) (φ x) hgt
    rw [hφ_spec y hy, hφ_spec x hx] at hlt
    exact not_le_of_gt hlt (hscore_mono x hx y hy hxy)
  have hφ_surj_S : ∀ r : Fin k, ∃ x ∈ S, φ x = r := by
    intro r
    have hm : valAt r ∈ scores := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem r.2)
    obtain ⟨x, hxS, hxsc⟩ := Finset.mem_image.mp hm
    exact ⟨x, hxS, hvals_inj (by rw [hφ_spec x hxS, hxsc])⟩
  let p : Fin k → ℝ := fun r ↦ ∑ x ∈ Finset.univ.filter (fun x ↦ φ x = r), P₀ x
  let q : Fin k → ℝ := fun r ↦ ∑ x ∈ Finset.univ.filter (fun x ↦ φ x = r), P₁ x
  have hp_dist : IsProbDist p := by
    rw [isProbDist_iff]
    refine ⟨fun r ↦ Finset.sum_nonneg fun x _ ↦ hP₀.nonneg x, ?_⟩
    simpa [p, hP₀.sum_eq_one] using Finset.sum_fiberwise Finset.univ φ P₀
  have hq_dist : IsProbDist q := by
    rw [isProbDist_iff]
    refine ⟨fun r ↦ Finset.sum_nonneg fun x _ ↦ hP₁.nonneg x, ?_⟩
    simpa [q, hP₁.sum_eq_one] using Finset.sum_fiberwise Finset.univ φ P₁
  have hpq_score : ∀ r : Fin k, 0 < p r + q r ∧ p r / (p r + q r) = valAt r := by
    intro r
    obtain ⟨x₁, hx₁S, hx₁φ⟩ := hφ_surj_S r
    have hx₁_fib : x₁ ∈ Finset.univ.filter (fun x ↦ φ x = r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x₁, hx₁φ⟩
    have hp_ge : P₀ x₁ ≤ p r := Finset.single_le_sum (fun x _ ↦ hP₀.nonneg x) hx₁_fib
    have hq_ge : P₁ x₁ ≤ q r := Finset.single_le_sum (fun x _ ↦ hP₁.nonneg x) hx₁_fib
    have hpq_pos : 0 < p r + q r := lt_of_lt_of_le (hsum_pos x₁ hx₁S) (add_le_add hp_ge hq_ge)
    refine ⟨hpq_pos, (div_eq_iff hpq_pos.ne').mpr ?_⟩
    simp only [p, q, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxφ : φ x = r := (Finset.mem_filter.mp hx).2
    by_cases hxS : x ∈ S
    · have hsc : P₀ x / (P₀ x + P₁ x) = valAt r := by
        change score x = valAt r
        rw [← hφ_spec x hxS, hxφ]
      exact (div_eq_iff (hsum_pos x hxS).ne').mp hsc
    · obtain ⟨h0, h1⟩ := hzero_of_notMem hxS
      simp [h0, h1]
  have hlr : IsStrictLROrdered p q := by
    rw [isStrictLROrdered_iff]
    refine ⟨fun r ↦ ?_, fun r₁ r₂ hlt ↦ ?_⟩
    · by_contra! hzero
      linarith [(hpq_score r).1, hzero.1, hzero.2]
    · have h1 := hpq_score r₁
      have h2 := hpq_score r₂
      have hsc_lt : p r₁ / (p r₁ + q r₁) < p r₂ / (p r₂ + q r₂) := by
        rw [h1.2, h2.2]; exact hvals_strict r₁ r₂ hlt
      rw [div_lt_div_iff₀ h1.1 h2.1] at hsc_lt
      linarith
  have hrange : ∀ (Y : Type u) [Fintype Y] (ε : ℝ),
      jointRange ε P₀ P₁ Y = jointRange ε p q Y := by
    intro Y _ ε
    ext ⟨u, v⟩
    simp only [mem_jointRange_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨Q, hQ, rfl, rfl⟩
      rw [mem_ldpChannelSet_iff, isLDPChannel_iff] at hQ
      let Q' : Fin k → Y → ℝ := fun r y ↦
        (∑ x ∈ Finset.univ.filter (fun x ↦ φ x = r), (P₀ x + P₁ x) * Q x y) / (p r + q r)
      have hden_pos : ∀ r : Fin k, 0 < p r + q r := fun r ↦ (hpq_score r).1
      have hsum_pq : ∀ r : Fin k,
          ∑ x ∈ Finset.univ.filter (fun x ↦ φ x = r), (P₀ x + P₁ x) = p r + q r := by
        intro r; simp [p, q, Finset.sum_add_distrib]
      have hQ'_mem : Q' ∈ ldpChannelSet (Fin k) Y ε := by
        rw [mem_ldpChannelSet_iff, isLDPChannel_iff]
        refine ⟨?_, ?_⟩
        · rw [InformationTheory.isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
          refine ⟨fun r y ↦ div_nonneg (Finset.sum_nonneg fun x _ ↦
            mul_nonneg (add_nonneg (hP₀.nonneg x) (hP₁.nonneg x)) (hQ.1.nonneg x y))
            (hden_pos r).le, fun r ↦ ?_⟩
          simp only [Q', ← Finset.sum_div]
          rw [div_eq_one_iff_eq (hden_pos r).ne', Finset.sum_comm]
          simp_rw [← Finset.mul_sum, hQ.1.sum_eq_one, mul_one]
          exact hsum_pq r
        · intro r₁ r₂ y
          dsimp [Q']
          rw [div_le_iff₀ (hden_pos r₁), mul_comm _ (p r₁ + q r₁), ← mul_assoc,
            ← mul_div_assoc, le_div_iff₀ (hden_pos r₂)]
          calc
            (∑ x ∈ Finset.univ.filter (fun x ↦ φ x = r₁), (P₀ x + P₁ x) * Q x y) *
                (p r₂ + q r₂) =
                ∑ x ∈ Finset.univ.filter (fun x ↦ φ x = r₁),
                  ∑ x' ∈ Finset.univ.filter (fun x' ↦ φ x' = r₂),
                    (P₀ x + P₁ x) * (P₀ x' + P₁ x') * Q x y := by
              rw [← hsum_pq r₂, Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun x' _ ↦ by ring
            _ ≤ ∑ x ∈ Finset.univ.filter (fun x ↦ φ x = r₁),
                  ∑ x' ∈ Finset.univ.filter (fun x' ↦ φ x' = r₂),
                    (P₀ x + P₁ x) * (P₀ x' + P₁ x') * (Real.exp ε * Q x' y) :=
              Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun x' _ ↦
                mul_le_mul_of_nonneg_left (hQ.2 x x' y)
                  (mul_nonneg (add_nonneg (hP₀.nonneg x) (hP₁.nonneg x))
                    (add_nonneg (hP₀.nonneg x') (hP₁.nonneg x')))
            _ = ((p r₁ + q r₁) * Real.exp ε) *
                  ∑ x' ∈ Finset.univ.filter (fun x' ↦ φ x' = r₂), (P₀ x' + P₁ x') * Q x' y := by
              rw [← hsum_pq r₁, Finset.sum_comm]
              simp only [Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun x' _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
      have hmatch : ∀ r : Fin k, ∀ x ∈ Finset.univ.filter (fun x ↦ φ x = r),
          p r * (P₀ x + P₁ x) = (p r + q r) * P₀ x ∧
          q r * (P₀ x + P₁ x) = (p r + q r) * P₁ x := by
        intro r x hx
        have hxφ : φ x = r := (Finset.mem_filter.mp hx).2
        by_cases hxS : x ∈ S
        · have hsc : P₀ x / (P₀ x + P₁ x) = p r / (p r + q r) := by
            change score x = p r / (p r + q r)
            rw [← hφ_spec x hxS, hxφ, (hpq_score r).2]
          have hcross := (div_eq_div_iff (hsum_pos x hxS).ne' (hden_pos r).ne').mp hsc
          exact ⟨by linarith, by linarith⟩
        · obtain ⟨h0, h1⟩ := hzero_of_notMem hxS
          simp [h0, h1]
      refine ⟨Q', hQ'_mem, ?_, ?_⟩
      · ext y
        simp only [pushforwardDist_apply, Q']
        rw [← Finset.sum_fiberwise Finset.univ φ (fun x ↦ P₀ x * Q x y)]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [mul_div_assoc', div_eq_iff (hden_pos r).ne', Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have h1 := (hmatch r x hx).1
        calc p r * ((P₀ x + P₁ x) * Q x y) = (p r * (P₀ x + P₁ x)) * Q x y := by ring
          _ = ((p r + q r) * P₀ x) * Q x y := by rw [h1]
          _ = P₀ x * Q x y * (p r + q r) := by ring
      · ext y
        simp only [pushforwardDist_apply, Q']
        rw [← Finset.sum_fiberwise Finset.univ φ (fun x ↦ P₁ x * Q x y)]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [mul_div_assoc', div_eq_iff (hden_pos r).ne', Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have h2 := (hmatch r x hx).2
        calc q r * ((P₀ x + P₁ x) * Q x y) = (q r * (P₀ x + P₁ x)) * Q x y := by ring
          _ = ((p r + q r) * P₁ x) * Q x y := by rw [h2]
          _ = P₁ x * Q x y * (p r + q r) := by ring
    · rintro ⟨Q', hQ', rfl, rfl⟩
      rw [mem_ldpChannelSet_iff, isLDPChannel_iff] at hQ'
      refine ⟨fun x y ↦ Q' (φ x) y, mem_ldpChannelSet_iff.mpr ⟨fun x ↦ hQ'.1 (φ x),
        isLDPChannel_iff.mpr fun x x' y ↦ hQ'.2 (φ x) (φ x') y⟩, ?_, ?_⟩
      · ext y
        simp only [pushforwardDist_apply, p, Finset.sum_mul]
        rw [← Finset.sum_fiberwise Finset.univ φ (fun x ↦ P₀ x * Q' (φ x) y)]
        exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun x hx ↦
          by rw [(Finset.mem_filter.mp hx).2]
      · ext y
        simp only [pushforwardDist_apply, q, Finset.sum_mul]
        rw [← Finset.sum_fiberwise Finset.univ φ (fun x ↦ P₁ x * Q' (φ x) y)]
        exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun x hx ↦
          by rw [(Finset.mem_filter.mp hx).2]
  have hpart_lift : ∀ (s : ℕ) (π' : LRPartition k s), ∃ π : LRPartition n s,
      ∀ x ∈ S, ∀ j : Fin s, x ∈ π.block j ↔ φ x ∈ π'.block j := by
    intro s π'
    have hs_ge1 : 1 ≤ s := π'.one_le_of_pos hk
    let Sj : Fin s → Finset (Fin n) := fun j ↦ S.filter (fun x ↦ φ x ∈ π'.block j)
    have hSj_ne : ∀ j : Fin s, (Sj j).Nonempty := by
      intro j
      obtain ⟨r, hr⟩ := π'.nonempty j
      obtain ⟨x, hxS, hxφ⟩ := hφ_surj_S r
      exact ⟨x, Finset.mem_filter.mpr ⟨hxS, hxφ ▸ hr⟩⟩
    have hSj_ord : ∀ j₁ j₂ : Fin s, j₁ < j₂ → ∀ x ∈ Sj j₁, ∀ y ∈ Sj j₂, x < y := by
      intro j₁ j₂ hlt x hx y hy
      obtain ⟨hxS, hxB⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyS, hyB⟩ := Finset.mem_filter.mp hy
      have hφ_lt : φ x < φ y := π'.ordered j₁ j₂ hlt _ hxB _ hyB
      by_contra! hyx
      exact not_le_of_gt hφ_lt (hφ_mono_S y hyS x hxS hyx)
    let m : Fin s → Fin n := fun j ↦ (Sj j).max' (hSj_ne j)
    have hm_strict : ∀ j₁ j₂ : Fin s, j₁ < j₂ → m j₁ < m j₂ := by
      intro j₁ j₂ hlt
      exact hSj_ord j₁ j₂ hlt (m j₁) (Finset.max'_mem _ _) (m j₂) (Finset.max'_mem _ _)
    have hm_succ_lt : ∀ (j : Fin s), j.1 + 1 < s → (m j).1 + 1 < n := by
      intro j hj_lt
      have hlt : m j < m ⟨j.1 + 1, hj_lt⟩ := hm_strict j ⟨j.1 + 1, hj_lt⟩ (Nat.lt_succ_self j.1)
      exact lt_of_le_of_lt (Nat.succ_le_of_lt hlt) (m ⟨j.1 + 1, hj_lt⟩).2
    let lo : Fin s → Fin n := fun j ↦
      if hj0 : j.1 = 0 then ⟨0, hn⟩
      else ⟨(m ⟨j.1 - 1, by omega⟩).1 + 1,
        hm_succ_lt ⟨j.1 - 1, by omega⟩ (by have := j.2; change (j.1 - 1) + 1 < s; omega)⟩
    let hi : Fin s → Fin n := fun j ↦
      if j.1 + 1 = s then ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ else m j
    have hlo_le_hi : ∀ j : Fin s, lo j ≤ hi j := by
      intro j
      dsimp [lo, hi]
      split_ifs with hj0 hjl
      · exact Fin.mk_le_mk.mpr (Nat.zero_le _)
      · exact Fin.mk_le_mk.mpr (Nat.zero_le _)
      · have hprev_lt : m ⟨j.1 - 1, by omega⟩ < m j :=
          hm_strict ⟨j.1 - 1, by omega⟩ j (by change j.1 - 1 < j.1; omega)
        have hmj_lt : (m j).1 < n := (m j).2
        exact Fin.mk_le_mk.mpr (by have : (m ⟨j.1 - 1, by omega⟩).1 < (m j).1 := hprev_lt; omega)
      · have hprev_lt : m ⟨j.1 - 1, by omega⟩ < m j :=
          hm_strict ⟨j.1 - 1, by omega⟩ j (by change j.1 - 1 < j.1; omega)
        exact Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hprev_lt)
    let B : Fin s → Finset (Fin n) := fun j ↦ Finset.Icc (lo j) (hi j)
    have hB_ord : ∀ j₁ j₂ : Fin s, j₁ < j₂ → ∀ x ∈ B j₁, ∀ y ∈ B j₂, x < y := by
      intro j₁ j₂ hlt x hx y hy
      rw [Finset.mem_Icc] at hx hy
      have hj₁_not_last : j₁.1 + 1 ≠ s := by have := j₂.2; have : j₁.1 < j₂.1 := hlt; omega
      have hj₂_not_zero : j₂.1 ≠ 0 := by have : j₁.1 < j₂.1 := hlt; omega
      have hhi₁ : hi j₁ = m j₁ := by simp [hi, hj₁_not_last]
      have hlo₂ : (lo j₂).1 = (m ⟨j₂.1 - 1, by omega⟩).1 + 1 := by simp [lo, hj₂_not_zero]
      have hm_le : m j₁ ≤ m ⟨j₂.1 - 1, by omega⟩ := by
        rcases eq_or_lt_of_le (show j₁.1 ≤ j₂.1 - 1 by have : j₁.1 < j₂.1 := hlt; omega) with
          heq | hlt'
        · exact le_of_eq (congrArg m (Fin.ext heq))
        · exact (hm_strict j₁ ⟨j₂.1 - 1, by omega⟩ hlt').le
      have hx_le : x.1 ≤ (m j₁).1 := hhi₁ ▸ hx.2
      have hy_ge : (m ⟨j₂.1 - 1, by omega⟩).1 + 1 ≤ y.1 := hlo₂ ▸ hy.1
      have hm_le_val : (m j₁).1 ≤ (m ⟨j₂.1 - 1, by omega⟩).1 := hm_le
      exact Fin.mk_lt_mk.mpr (by omega)
    have hB_cov : ∀ x : Fin n, ∃ j : Fin s, x ∈ B j := by
      intro x
      let cand : Finset (Fin s) := Finset.univ.filter (fun j ↦ x ≤ hi j)
      have hcand_ne : cand.Nonempty := by
        let j_last : Fin s := ⟨s - 1, Nat.sub_lt hs_ge1 zero_lt_one⟩
        refine ⟨j_last, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have hlast : j_last.1 + 1 = s := by dsimp [j_last]; omega
        simp only [hi, hlast]
        exact Fin.mk_le_mk.mpr (Nat.le_pred_of_lt x.2)
      let j₀ := cand.min' hcand_ne
      refine ⟨j₀, Finset.mem_Icc.mpr ⟨?_, (Finset.mem_filter.mp (Finset.min'_mem _ hcand_ne)).2⟩⟩
      by_cases hj0 : j₀.1 = 0
      · simp only [lo, hj0, ↓reduceDIte]
        exact Fin.mk_le_mk.mpr (Nat.zero_le _)
      · simp only [lo, hj0, ↓reduceDIte]
        let j_prev : Fin s := ⟨j₀.1 - 1, by omega⟩
        have hprev_lt : j_prev < j₀ := by change j₀.1 - 1 < j₀.1; omega
        have hnot_cand : j_prev ∉ cand := fun hm_c ↦
          not_le_of_gt hprev_lt (Finset.min'_le cand j_prev hm_c)
        have hx_gt : hi j_prev < x := by
          by_contra! hle
          exact hnot_cand (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
        have hprev_not_last : j_prev.1 + 1 ≠ s := by have := j₀.2; dsimp [j_prev]; omega
        have hhi_prev : hi j_prev = m j_prev := by simp [hi, hprev_not_last]
        rw [hhi_prev] at hx_gt
        exact Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hx_gt)
    let π : LRPartition n s :=
      ⟨B, fun j ↦ ⟨lo j, Finset.mem_Icc.mpr ⟨le_rfl, hlo_le_hi j⟩⟩,
       fun j ↦ ⟨lo j, hi j, hlo_le_hi j, rfl⟩, hB_ord, hB_cov⟩
    have hSj_sub : ∀ j : Fin s, Sj j ⊆ π.block j := by
      intro j x hx
      change x ∈ Finset.Icc (lo j) (hi j)
      rw [Finset.mem_Icc]
      refine ⟨?_, ?_⟩
      · by_cases hj0 : j.1 = 0
        · simp only [lo, hj0, ↓reduceDIte]; exact Fin.mk_le_mk.mpr (Nat.zero_le _)
        · simp only [lo, hj0, ↓reduceDIte]
          let j_prev : Fin s := ⟨j.1 - 1, by omega⟩
          have hlt_x : m j_prev < x :=
            hSj_ord j_prev j (by change j.1 - 1 < j.1; omega) (m j_prev)
              (Finset.max'_mem _ _) x hx
          exact Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hlt_x)
      · by_cases hjl : j.1 + 1 = s
        · simp only [hi, hjl]; exact Fin.mk_le_mk.mpr (Nat.le_pred_of_lt x.2)
        · simp only [hi, hjl]; exact Finset.le_max' (Sj j) x hx
    refine ⟨π, fun x hxS j ↦ ?_⟩
    obtain ⟨j_x, hj_x⟩ := π'.cover (φ x)
    have hx_in_jx : x ∈ π.block j_x := hSj_sub j_x (Finset.mem_filter.mpr ⟨hxS, hj_x⟩)
    refine ⟨fun hxj ↦ ?_, fun hφj ↦ ?_⟩
    · have heq : j = j_x := by
        by_contra hne
        exact Finset.disjoint_left.mp (π.disjoint hne) hxj hx_in_jx
      rwa [heq]
    · have heq : j = j_x := by
        by_contra hne
        exact Finset.disjoint_left.mp (π'.disjoint hne) hφj hj_x
      rwa [heq]
  have hpush_eq : ∀ (s : ℕ) (π' : LRPartition k s) (π : LRPartition n s),
      (∀ x ∈ S, ∀ j : Fin s, x ∈ π.block j ↔ φ x ∈ π'.block j) →
      ∀ ε : ℝ,
        pushforwardDist (sprChannel ε π) P₀ = pushforwardDist (sprChannel ε π') p ∧
        pushforwardDist (sprChannel ε π) P₁ = pushforwardDist (sprChannel ε π') q := by
    intro s π' π hiff ε
    have hchan_S : ∀ x ∈ S, ∀ j : Fin s, sprChannel ε π x j = sprChannel ε π' (φ x) j := by
      intro x hxS j
      simp only [sprChannel_apply, hiff x hxS j]
    refine ⟨?_, ?_⟩
    · ext j
      simp only [pushforwardDist_apply, p, Finset.sum_mul]
      rw [← Finset.sum_fiberwise Finset.univ φ (fun x ↦ P₀ x * sprChannel ε π x j)]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun x hx ↦ ?_
      have hxφ : φ x = r := (Finset.mem_filter.mp hx).2
      by_cases hxS : x ∈ S
      · rw [hchan_S x hxS j, hxφ]
      · simp [(hzero_of_notMem hxS).1]
    · ext j
      simp only [pushforwardDist_apply, q, Finset.sum_mul]
      rw [← Finset.sum_fiberwise Finset.univ φ (fun x ↦ P₁ x * sprChannel ε π x j)]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun x hx ↦ ?_
      have hxφ : φ x = r := (Finset.mem_filter.mp hx).2
      by_cases hxS : x ∈ S
      · rw [hchan_S x hxS j, hxφ]
      · simp [(hzero_of_notMem hxS).2]
  refine ⟨k, hk, p, q, φ, hk_le_n, hp_dist, hq_dist, hlr, hrange, fun s π' ↦ ?_,
    fun s π' Y _ _ Q' ε hpad ↦ ?_⟩
  · obtain ⟨π, hiff⟩ := hpart_lift s π'
    exact ⟨π, hpush_eq s π' π hiff⟩
  · obtain ⟨π, hiff⟩ := hpart_lift s π'
    obtain ⟨g, rfl⟩ := (isRelabeledZeroPadded_iff_eq_relabelPad _ _).mp hpad
    refine ⟨π, relabelPad g (sprChannel ε π), relabelPad_isRelabeledZeroPadded g _, ?_, ?_⟩
    · ext y
      by_cases hy : y ∈ Set.range g
      · obtain ⟨j, rfl⟩ := hy
        rw [pushforwardDist_relabelPad_emb, pushforwardDist_relabelPad_emb,
          (hpush_eq s π' π hiff ε).1]
      · rw [pushforwardDist_relabelPad_of_notMem_range g _ P₀ hy,
          pushforwardDist_relabelPad_of_notMem_range g _ p hy]
    · ext y
      by_cases hy : y ∈ Set.range g
      · obtain ⟨j, rfl⟩ := hy
        rw [pushforwardDist_relabelPad_emb, pushforwardDist_relabelPad_emb,
          (hpush_eq s π' π hiff ε).2]
      · rw [pushforwardDist_relabelPad_of_notMem_range g _ P₁ hy,
          pushforwardDist_relabelPad_of_notMem_range g _ q hy]

/-- **Extreme points are sort--partition--randomize**: for any LR-sorted probability distributions
$p, q$ on $\mathrm{Fin}\,k$ (allowing likelihood-ratio ties and zero-mass symbols) and any
$\varepsilon > 0$, every extreme point $(u, v)$ of $\mathcal{R}_Y(p, q)$ is induced by an SPR
mechanism $Q^\pi$ with $1 \le s \le |Y|$ and $s \le k$ active outputs, up to relabeling active
outputs into $Y$ and padding remaining columns with zeros. -/
theorem extremePoints_jointRange_isSPRInduced {k : ℕ}
    {Y : Type*} [Fintype Y] {ε : ℝ} (hε : 0 < ε)
    {p q : Fin k → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) (hsrt : IsLRSorted p q)
    {u v : Y → ℝ} (hext : (u, v) ∈ extremePoints ℝ (jointRange ε p q Y)) :
    ∃ (s : ℕ) (π : LRPartition k s) (Q : Fin k → Y → ℝ),
      1 ≤ s ∧ s ≤ Fintype.card Y ∧ s ≤ k ∧
      IsRelabeledZeroPadded (sprChannel ε π) Q ∧
      u = pushforwardDist Q p ∧ v = pushforwardDist Q q := by
  classical
  obtain ⟨x₀, _⟩ := hp.exists_pos
  have hk : 0 < k := Nat.zero_lt_of_lt x₀.2
  obtain ⟨k', hk', p', q', _, hk'_le, hp', hq', hlr', hrange, _, hpad_lift⟩ :=
    exists_lrSorted_quotient hp hq hsrt
  rw [hrange Y ε] at hext
  obtain ⟨s, π', Q', hs_Y, hs_k', hpad', hu', hv'⟩ :=
    extremePoints_jointRange_isSPRInduced_of_strict hk' hε hp' hq' hlr' hext
  obtain ⟨π, Q, hpad, hp_eq, hq_eq⟩ := hpad_lift s π' Y Q' ε hpad'
  exact ⟨s, π, Q, π.one_le_of_pos hk, hs_Y, hs_k'.trans hk'_le, hpad,
    hu'.trans hp_eq.symm, hv'.trans hq_eq.symm⟩

/-- Subset form of `extremePoints_jointRange_isSPRInduced` for any finite output type $Y$. -/
theorem extremePoints_jointRange_subset_isSPRInduced {k : ℕ}
    {Y : Type*} [Fintype Y] {ε : ℝ} (hε : 0 < ε)
    {p q : Fin k → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) (hsrt : IsLRSorted p q) :
    extremePoints ℝ (jointRange ε p q Y) ⊆
      {uv : (Y → ℝ) × (Y → ℝ) | IsSPRInduced ε p q Y uv.1 uv.2} := by
  rintro ⟨u, v⟩ hext
  obtain ⟨s, π, Q, _, _, _, hpad, hu, hv⟩ :=
    extremePoints_jointRange_isSPRInduced hε hp hq hsrt hext
  exact isSPRInduced_iff.mpr ⟨s, π, Q, hpad, hu, hv⟩

/-- **Polytope convex-hull characterization of the joint range**: for any LR-sorted probability
distributions $p, q$ on $\mathrm{Fin}\,k$ and $\varepsilon > 0$, the joint range
$\mathcal{R}_Y(p, q)$ equals the convex hull of its finite set of SPR-induced candidate points. -/
theorem jointRange_eq_convexHull_isSPRInduced {k : ℕ}
    {Y : Type*} [Fintype Y] {ε : ℝ} (hε : 0 < ε)
    {p q : Fin k → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) (hsrt : IsLRSorted p q) :
    jointRange ε p q Y =
      convexHull ℝ {uv : (Y → ℝ) × (Y → ℝ) | IsSPRInduced ε p q Y uv.1 uv.2} := by
  obtain ⟨x₀, _⟩ := hp.exists_pos
  have hk : 0 < k := Nat.zero_lt_of_lt x₀.2
  refine Subset.antisymm ?_ ?_
  · rw [← (isCompact_jointRange (Y := Y) ε p q).convexHull_extremePoints
      (convex_jointRange (Y := Y) ε p q)]
    exact convexHull_mono (extremePoints_jointRange_subset_isSPRInduced hε hp hq hsrt)
  · exact convexHull_min (isSPRInduced_subset_jointRange hk hε.le p q Y)
      (convex_jointRange (Y := Y) ε p q)

end ExtremePointsAreSPR

section FDivergenceOptimality

/-- Relabeling active outputs along an embedding $g : S \hookrightarrow Y$ and padding remaining
columns with zeros leaves the discrete $f$-divergence $D_f(Q^\top p \| Q^\top q)$ invariant. -/
theorem discreteFDiv_pushforwardDist_relabelPad {X S Y : Type*} [Fintype X] [Fintype S]
    [Fintype Y] [DecidableEq Y] (f : ℝ → ℝ) (g : S ↪ Y) (Q₀ : X → S → ℝ) (p q : X → ℝ) :
    discreteFDiv f (pushforwardDist (relabelPad g Q₀) p) (pushforwardDist (relabelPad g Q₀) q) =
      discreteFDiv f (pushforwardDist Q₀ p) (pushforwardDist Q₀ q) := by
  let term : Y → ℝ := fun y ↦
    if pushforwardDist (relabelPad g Q₀) q y = 0 then 0
    else pushforwardDist (relabelPad g Q₀) q y *
      f (pushforwardDist (relabelPad g Q₀) p y / pushforwardDist (relabelPad g Q₀) q y)
  have hsub : ∑ y : Y, term y = ∑ y ∈ Finset.univ.image g, term y := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_).symm
    have hnot : y ∉ Set.range g := fun ⟨j, hj⟩ ↦
      hy (hj ▸ Finset.mem_image_of_mem g (Finset.mem_univ j))
    have hq0 := pushforwardDist_relabelPad_of_notMem_range g Q₀ q hnot
    dsimp [term]
    rw [hq0, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  rw [discreteFDiv_apply, discreteFDiv_apply]
  change ∑ y : Y, term y = _
  rw [hsub, Finset.sum_image (fun j₁ _ j₂ _ h ↦ g.injective h)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp [term]
  rw [pushforwardDist_relabelPad_emb, pushforwardDist_relabelPad_emb]

private lemma exists_mem_finset_discreteFDiv_ge {X Y : Type*} [Fintype X] [Fintype Y]
    {ε : ℝ} {p q : X → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) :
    ∀ (T : Finset ((Y → ℝ) × (Y → ℝ))),
      (T : Set ((Y → ℝ) × (Y → ℝ))) ⊆ jointRange ε p q Y →
      ∀ {w : ((Y → ℝ) × (Y → ℝ)) → ℝ},
        (∀ z ∈ T, 0 ≤ w z) → ∑ z ∈ T, w z = 1 →
        ∃ z ∈ T,
          discreteFDiv f (∑ z' ∈ T, w z' • z'.1) (∑ z' ∈ T, w z' • z'.2) ≤
            discreteFDiv f z.1 z.2 := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ _ _ hsum
    simp at hsum
  | @insert z₀ T₀ hnot ih =>
    intro hT_sub w hw_nn hw_sum
    have hT₀_sub : (T₀ : Set ((Y → ℝ) × (Y → ℝ))) ⊆ jointRange ε p q Y :=
      fun z hz ↦ hT_sub (Finset.mem_insert_of_mem hz)
    have hz₀_mem : z₀ ∈ jointRange ε p q Y := hT_sub (Finset.mem_insert_self z₀ T₀)
    rw [Finset.sum_insert hnot] at hw_sum
    set c := ∑ z ∈ T₀, w z
    have hc_nn : 0 ≤ c := Finset.sum_nonneg fun z hz ↦ hw_nn z (Finset.mem_insert_of_mem hz)
    rcases eq_or_lt_of_le hc_nn with hc0 | hc_pos
    · have hw_zero : ∀ z ∈ T₀, w z = 0 := fun z hz ↦
        le_antisymm
          ((Finset.single_le_sum (fun z' hz' ↦ hw_nn z' (Finset.mem_insert_of_mem hz')) hz).trans
            hc0.symm.le)
          (hw_nn z (Finset.mem_insert_of_mem hz))
      have hw₀ : w z₀ = 1 := by linarith
      have hsum1 : ∑ z' ∈ insert z₀ T₀, w z' • z'.1 = z₀.1 := by
        rw [Finset.sum_insert hnot, hw₀, one_smul,
          Finset.sum_eq_zero fun z hz ↦ by rw [hw_zero z hz, zero_smul], add_zero]
      have hsum2 : ∑ z' ∈ insert z₀ T₀, w z' • z'.2 = z₀.2 := by
        rw [Finset.sum_insert hnot, hw₀, one_smul,
          Finset.sum_eq_zero fun z hz ↦ by rw [hw_zero z hz, zero_smul], add_zero]
      exact ⟨z₀, Finset.mem_insert_self z₀ T₀, by rw [hsum1, hsum2]⟩
    · let w' : ((Y → ℝ) × (Y → ℝ)) → ℝ := fun z ↦ w z / c
      have hw'_nn : ∀ z ∈ T₀, 0 ≤ w' z := fun z hz ↦
        div_nonneg (hw_nn z (Finset.mem_insert_of_mem hz)) hc_pos.le
      have hw'_sum : ∑ z ∈ T₀, w' z = 1 := by
        dsimp [w']
        rw [← Finset.sum_div, div_self hc_pos.ne']
      obtain ⟨z₁, hz₁_T₀, hz₁_ge⟩ := ih hT₀_sub hw'_nn hw'_sum
      let u₁ : Y → ℝ := ∑ z' ∈ T₀, w' z' • z'.1
      let v₁ : Y → ℝ := ∑ z' ∈ T₀, w' z' • z'.2
      have huv₁_eq : (u₁, v₁) = ∑ z' ∈ T₀, w' z' • z' := by
        refine Prod.ext ?_ ?_ <;> ext y <;>
          simp [u₁, v₁, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
      have huv₁_mem : (u₁, v₁) ∈ jointRange ε p q Y := by
        rw [huv₁_eq]
        exact (convex_jointRange (Y := Y) ε p q).sum_mem hw'_nn hw'_sum fun z hz ↦ hT₀_sub hz
      have hsplit1 : ∑ z' ∈ insert z₀ T₀, w z' • z'.1 = w z₀ • z₀.1 + c • u₁ := by
        rw [Finset.sum_insert hnot]
        congr 1
        dsimp [u₁, w']
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [smul_smul, mul_div_cancel₀ _ hc_pos.ne']
      have hsplit2 : ∑ z' ∈ insert z₀ T₀, w z' • z'.2 = w z₀ • z₀.2 + c • v₁ := by
        rw [Finset.sum_insert hnot]
        congr 1
        dsimp [v₁, w']
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [smul_smul, mul_div_cancel₀ _ hc_pos.ne']
      have hcvx := discreteFDiv_convex_on_jointRange hp hq hf hz₀_mem huv₁_mem
        (hw_nn z₀ (Finset.mem_insert_self z₀ T₀)) hc_pos.le hw_sum
      rw [← hsplit1, ← hsplit2] at hcvx
      have hstep : w z₀ * discreteFDiv f z₀.1 z₀.2 + c * discreteFDiv f u₁ v₁ ≤
          w z₀ * discreteFDiv f z₀.1 z₀.2 + c * discreteFDiv f z₁.1 z₁.2 :=
        add_le_add_right (mul_le_mul_of_nonneg_left hz₁_ge hc_pos.le) _
      rcases le_total (discreteFDiv f z₀.1 z₀.2) (discreteFDiv f z₁.1 z₁.2) with hle | hle
      · refine ⟨z₁, Finset.mem_insert_of_mem hz₁_T₀, hcvx.trans (hstep.trans ?_)⟩
        have hm := mul_le_mul_of_nonneg_left hle (hw_nn z₀ (Finset.mem_insert_self z₀ T₀))
        have h1 : w z₀ * discreteFDiv f z₁.1 z₁.2 + c * discreteFDiv f z₁.1 z₁.2 =
            discreteFDiv f z₁.1 z₁.2 := by rw [← add_mul, hw_sum, one_mul]
        linarith
      · refine ⟨z₀, Finset.mem_insert_self z₀ T₀, hcvx.trans (hstep.trans ?_)⟩
        have hm := mul_le_mul_of_nonneg_left hle hc_pos.le
        have h1 : w z₀ * discreteFDiv f z₀.1 z₀.2 + c * discreteFDiv f z₀.1 z₀.2 =
            discreteFDiv f z₀.1 z₀.2 := by rw [← add_mul, hw_sum, one_mul]
        linarith

private lemma exists_extremePoint_discreteFDiv_ge {X Y : Type*} [Fintype X] [Fintype Y]
    {ε : ℝ} {p q : X → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    {u v : Y → ℝ} (huv : (u, v) ∈ jointRange ε p q Y) :
    ∃ uv' ∈ extremePoints ℝ (jointRange ε p q Y),
      discreteFDiv f u v ≤ discreteFDiv f uv'.1 uv'.2 := by
  obtain ⟨T, hT_ext, _, huv_conv⟩ :=
    (isCompact_jointRange (Y := Y) ε p q).exists_finset_subset_extremePoints_mem_convexHull
      (convex_jointRange (Y := Y) ε p q) huv
  obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := Finset.mem_convexHull'.mp huv_conv
  have hT_jr : (T : Set ((Y → ℝ) × (Y → ℝ))) ⊆ jointRange ε p q Y :=
    hT_ext.trans extremePoints_subset
  obtain ⟨z, hzT, hz_ge⟩ := exists_mem_finset_discreteFDiv_ge hp hq hf T hT_jr hw_nn hw_sum
  have hu_eq : u = ∑ z' ∈ T, w z' • z'.1 := by
    have h1 := congrArg Prod.fst hw_eq.symm
    simpa [Prod.fst_sum] using h1
  have hv_eq : v = ∑ z' ∈ T, w z' • z'.2 := by
    have h2 := congrArg Prod.snd hw_eq.symm
    simpa [Prod.snd_sum] using h2
  rw [← hu_eq, ← hv_eq] at hz_ge
  exact ⟨z, hT_ext hzT, hz_ge⟩

private lemma exists_max_spr_partition {k : ℕ} (hk : 0 < k) (B : ℕ) (hB : 1 ≤ B)
    (ε : ℝ) (p q : Fin k → ℝ) (f : ℝ → ℝ) :
    ∃ (s : ℕ) (π : LRPartition k s),
      1 ≤ s ∧ s ≤ B ∧ s ≤ k ∧
      ∀ (s' : ℕ), s' ≤ B → ∀ (π' : LRPartition k s'),
        discreteFDiv f (pushforwardDist (sprChannel ε π') p)
          (pushforwardDist (sprChannel ε π') q) ≤
        discreteFDiv f (pushforwardDist (sprChannel ε π) p)
          (pushforwardDist (sprChannel ε π) q) := by
  classical
  let M : ℕ := min B k
  have hM_ge1 : 1 ≤ M := le_min hB hk
  let Idx := Σ s : Fin (M + 1), LRPartition k s.1
  have : Finite Idx := inferInstance
  let _ : Fintype Idx := Fintype.ofFinite Idx
  let idx₀ : Idx := ⟨⟨1, Nat.lt_succ_of_le hM_ge1⟩, LRPartition.trivial hk⟩
  let score : Idx → ℝ := fun idx ↦
    discreteFDiv f (pushforwardDist (sprChannel ε idx.2) p)
      (pushforwardDist (sprChannel ε idx.2) q)
  obtain ⟨best, _, hbest⟩ :=
    Finset.exists_max_image (Finset.univ : Finset Idx) score ⟨idx₀, Finset.mem_univ idx₀⟩
  have hs_le_M : best.1.1 ≤ M := Nat.le_of_lt_succ best.1.2
  refine ⟨best.1.1, best.2, best.2.one_le_of_pos hk,
    hs_le_M.trans (min_le_left B k), best.2.card_le, fun s' hs' π' ↦ ?_⟩
  have hs'_le_M : s' ≤ M := le_min hs' π'.card_le
  exact hbest ⟨⟨s', Nat.lt_succ_of_le hs'_le_M⟩, π'⟩ (Finset.mem_univ _)

/-- **Unconstrained finite-output SPR optimality for $f$-divergences**: for any LR-sorted
probability distributions $p, q$ on $\mathrm{Fin}\,k$, any $\varepsilon > 0$, and any convex
$f : (0, \infty) \to \mathbb{R}$, there exist $1 \le s \le k$ and an LR-contiguous partition
$\pi$ of $[k]$ into $s$ blocks such that `sprChannel ε π` belongs to
`ldpChannelSet (Fin k) (Fin s) ε` and maximizes $D_f(Q^\top p \| Q^\top q)$ simultaneously over
all finite output alphabets $Y$ and all $Q \in \mathcal{Q}_\varepsilon(\mathrm{Fin}\,k, Y)$. -/
theorem exists_spr_optimal_unconstrained {k : ℕ} {ε : ℝ} (hε : 0 < ε)
    {p q : Fin k → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) (hsrt : IsLRSorted p q)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) :
    ∃ (s : ℕ) (π : LRPartition k s),
      1 ≤ s ∧ s ≤ k ∧
      sprChannel ε π ∈ ldpChannelSet (Fin k) (Fin s) ε ∧
      ∀ (Y : Type*) [Fintype Y] (Q : Fin k → Y → ℝ),
        Q ∈ ldpChannelSet (Fin k) Y ε →
        discreteFDiv f (pushforwardDist Q p) (pushforwardDist Q q) ≤
          discreteFDiv f (pushforwardDist (sprChannel ε π) p)
            (pushforwardDist (sprChannel ε π) q) := by
  classical
  obtain ⟨x₀, _⟩ := hp.exists_pos
  have hk : 0 < k := Nat.zero_lt_of_lt x₀.2
  obtain ⟨s, π, hs1, _, hsk, hmax⟩ := exists_max_spr_partition hk k hk ε p q f
  refine ⟨s, π, hs1, hsk, sprChannel_mem_ldpChannelSet hk hε.le π, fun Y _ Q hQ ↦ ?_⟩
  have huv : (pushforwardDist Q p, pushforwardDist Q q) ∈ jointRange ε p q Y :=
    mem_jointRange_iff.mpr ⟨Q, hQ, rfl, rfl⟩
  obtain ⟨⟨u', v'⟩, hext, hge⟩ := exists_extremePoint_discreteFDiv_ge hp hq hf huv
  obtain ⟨s', π', Q', _, _, hsk', hpad', rfl, rfl⟩ :=
    extremePoints_jointRange_isSPRInduced hε hp hq hsrt hext
  obtain ⟨g, rfl⟩ := (isRelabeledZeroPadded_iff_eq_relabelPad _ _).mp hpad'
  rw [discreteFDiv_pushforwardDist_relabelPad] at hge
  exact hge.trans (hmax s' hsk' π')

/-- Measure-theoretic `InformationTheory.fDiv` companion to `exists_spr_optimal_unconstrained`
when $f(1) = 0$. -/
theorem exists_spr_optimal_unconstrained_fDiv {k : ℕ} {ε : ℝ} (hε : 0 < ε)
    {p q : Fin k → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) (hsrt : IsLRSorted p q)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) :
    ∃ (s : ℕ) (π : LRPartition k s)
      (hspr : sprChannel ε π ∈ ldpChannelSet (Fin k) (Fin s) ε),
      1 ≤ s ∧ s ≤ k ∧
      ∀ (Y : Type*) [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
        (Q : Fin k → Y → ℝ) (hQ : Q ∈ ldpChannelSet (Fin k) Y ε),
        InformationTheory.fDiv f
          (isProbDist_pushforwardDist hp (mem_ldpChannelSet_iff.mp hQ).1).toPMF.toMeasure
          (isProbDist_pushforwardDist hq (mem_ldpChannelSet_iff.mp hQ).1).toPMF.toMeasure ≤
        InformationTheory.fDiv f
          (isProbDist_pushforwardDist hp (mem_ldpChannelSet_iff.mp hspr).1).toPMF.toMeasure
          (isProbDist_pushforwardDist hq (mem_ldpChannelSet_iff.mp hspr).1).toPMF.toMeasure := by
  obtain ⟨s, π, hs1, hsk, hspr, hopt⟩ := exists_spr_optimal_unconstrained hε hp hq hsrt hf
  refine ⟨s, π, hspr, hs1, hsk, fun Y _ _ _ Q hQ ↦ ?_⟩
  have huv_Q : (pushforwardDist Q p, pushforwardDist Q q) ∈ jointRange ε p q Y :=
    mem_jointRange_iff.mpr ⟨Q, hQ, rfl, rfl⟩
  have huv_spr :
      (pushforwardDist (sprChannel ε π) p, pushforwardDist (sprChannel ε π) q) ∈
        jointRange ε p q (Fin s) :=
    mem_jointRange_iff.mpr ⟨sprChannel ε π, hspr, rfl, rfl⟩
  have hle := ENNReal.ofReal_le_ofReal (hopt Y Q hQ)
  convert hle using 1
  · exact fDiv_toPMF_eq_ofReal_discreteFDiv_on_jointRange hp hq hf hf1 huv_Q
  · exact fDiv_toPMF_eq_ofReal_discreteFDiv_on_jointRange hp hq hf hf1 huv_spr

/-- **Unconstrained SPR optimality on an arbitrary finite input alphabet**: for any finite input
alphabet $X$, probability distributions $P_0, P_1$ on $X$, $\varepsilon > 0$, and convex
$f : (0, \infty) \to \mathbb{R}$, sorting $X$ by likelihood ratio via $\sigma : \mathrm{Fin}\,|X|
\simeq X$ yields an SPR mechanism $Q^\pi \circ \sigma^{-1}$ with $1 \le s \le |X|$ active outputs
maximizing $D_f(Q^\top P_0 \| Q^\top P_1)$ over all finite-output $\varepsilon$-LDP channels. -/
theorem exists_spr_optimal_unconstrained_general {X : Type*} [Fintype X] {ε : ℝ} (hε : 0 < ε)
    {P₀ P₁ : X → ℝ} (hP₀ : IsProbDist P₀) (hP₁ : IsProbDist P₁)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) :
    ∃ (σ : Fin (Fintype.card X) ≃ X) (s : ℕ) (π : LRPartition (Fintype.card X) s),
      1 ≤ s ∧ s ≤ Fintype.card X ∧
      IsLRSorted (P₀ ∘ σ) (P₁ ∘ σ) ∧
      (fun x j ↦ sprChannel ε π (σ.symm x) j) ∈ ldpChannelSet X (Fin s) ε ∧
      ∀ (Y : Type*) [Fintype Y] (Q : X → Y → ℝ),
        Q ∈ ldpChannelSet X Y ε →
        discreteFDiv f (pushforwardDist Q P₀) (pushforwardDist Q P₁) ≤
          discreteFDiv f (pushforwardDist (fun x j ↦ sprChannel ε π (σ.symm x) j) P₀)
            (pushforwardDist (fun x j ↦ sprChannel ε π (σ.symm x) j) P₁) := by
  obtain ⟨k, hk, p, q, _, σ, hp, hq, hlr, _, hσ_srt, _, _, hred, hlift⟩ :=
    exists_strictLROrdered_reduction hP₀ hP₁
  obtain ⟨s, π', hs1, _, _, hopt⟩ := exists_spr_optimal_unconstrained hε hp hq hlr.isLRSorted hf
  obtain ⟨π, _, hpush⟩ := hlift s π'
  obtain ⟨x₀, _⟩ := hP₀.exists_pos
  have hn : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨x₀⟩
  obtain ⟨hspr_M, hspr_LDP⟩ := mem_ldpChannelSet_iff.mp (sprChannel_mem_ldpChannelSet hn hε.le π)
  have hQ_mem : (fun x j ↦ sprChannel ε π (σ.symm x) j) ∈ ldpChannelSet X (Fin s) ε :=
    mem_ldpChannelSet_iff.mpr ⟨fun x ↦ hspr_M (σ.symm x),
      isLDPChannel_iff.mpr fun x x' j ↦ isLDPChannel_iff.mp hspr_LDP (σ.symm x) (σ.symm x') j⟩
  have hp_eq : pushforwardDist (fun x j ↦ sprChannel ε π (σ.symm x) j) P₀ =
      pushforwardDist (sprChannel ε π') p := by
    rw [← (hpush ε).1]
    ext j
    simp only [pushforwardDist_apply, Function.comp_apply]
    rw [← Equiv.sum_comp σ (fun x ↦ P₀ x * sprChannel ε π (σ.symm x) j)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [σ.symm_apply_apply]
  have hq_eq : pushforwardDist (fun x j ↦ sprChannel ε π (σ.symm x) j) P₁ =
      pushforwardDist (sprChannel ε π') q := by
    rw [← (hpush ε).2]
    ext j
    simp only [pushforwardDist_apply, Function.comp_apply]
    rw [← Equiv.sum_comp σ (fun x ↦ P₁ x * sprChannel ε π (σ.symm x) j)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [σ.symm_apply_apply]
  refine ⟨σ, s, π, hs1, π.card_le, hσ_srt, hQ_mem, fun Y _ Q hQ ↦ ?_⟩
  obtain ⟨Q', hQ', hp', hq'⟩ := (hred Y ε).1 Q hQ
  rw [hp_eq, hq_eq, ← hp', ← hq']
  exact hopt Y Q' hQ'

/-- **Output-constrained SPR optimality for $f$-divergences**: for any output budget
$1 \le \ell \le k$, any LR-sorted probability distributions $p, q$ on $\mathrm{Fin}\,k$, any
$\varepsilon > 0$, and any convex $f : (0, \infty) \to \mathbb{R}$, there exist
$1 \le s \le \ell$, an LR-contiguous partition $\pi$ of $[k]$ into $s$ blocks, and a
relabeled/zero-padded SPR channel $Q_{\mathrm{opt}} \in \mathcal{Q}_{\varepsilon, \ell}$
maximizing $D_f(Q^\top p \| Q^\top q)$ over all $Q \in \mathcal{Q}_{\varepsilon, \ell}$. -/
theorem exists_spr_optimal_constrained {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    {ε : ℝ} (hε : 0 < ε) {p q : Fin k → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hsrt : IsLRSorted p q) {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) :
    ∃ (s : ℕ) (π : LRPartition k s) (Q_opt : Fin k → Fin ℓ → ℝ),
      1 ≤ s ∧ s ≤ ℓ ∧
      Q_opt ∈ ldpChannelSet (Fin k) (Fin ℓ) ε ∧
      IsRelabeledZeroPadded (sprChannel ε π) Q_opt ∧
      discreteFDiv f (pushforwardDist Q_opt p) (pushforwardDist Q_opt q) =
        discreteFDiv f (pushforwardDist (sprChannel ε π) p)
          (pushforwardDist (sprChannel ε π) q) ∧
      ∀ Q ∈ ldpChannelSet (Fin k) (Fin ℓ) ε,
        discreteFDiv f (pushforwardDist Q p) (pushforwardDist Q q) ≤
          discreteFDiv f (pushforwardDist Q_opt p) (pushforwardDist Q_opt q) := by
  have hk : 0 < k := lt_of_lt_of_le hℓ hℓk
  obtain ⟨s, π, hs1, hsℓ, _, hmax⟩ := exists_max_spr_partition hk ℓ hℓ ε p q f
  let emb : Fin s ↪ Fin ℓ := Fin.castLEEmb hsℓ
  let Q_opt : Fin k → Fin ℓ → ℝ := relabelPad emb (sprChannel ε π)
  have hQ_opt_mem : Q_opt ∈ ldpChannelSet (Fin k) (Fin ℓ) ε :=
    relabelPad_mem_ldpChannelSet emb (sprChannel_mem_ldpChannelSet hk hε.le π)
  have hQ_opt_eq :
      discreteFDiv f (pushforwardDist Q_opt p) (pushforwardDist Q_opt q) =
        discreteFDiv f (pushforwardDist (sprChannel ε π) p)
          (pushforwardDist (sprChannel ε π) q) :=
    discreteFDiv_pushforwardDist_relabelPad f emb (sprChannel ε π) p q
  refine ⟨s, π, Q_opt, hs1, hsℓ, hQ_opt_mem, relabelPad_isRelabeledZeroPadded emb _,
    hQ_opt_eq, fun Q hQ ↦ ?_⟩
  have huv : (pushforwardDist Q p, pushforwardDist Q q) ∈ jointRange ε p q (Fin ℓ) :=
    mem_jointRange_iff.mpr ⟨Q, hQ, rfl, rfl⟩
  obtain ⟨⟨u', v'⟩, hext, hge⟩ := exists_extremePoint_discreteFDiv_ge hp hq hf huv
  obtain ⟨s', π', Q', _, hs'_card, _, hpad', rfl, rfl⟩ :=
    extremePoints_jointRange_isSPRInduced hε hp hq hsrt hext
  have hs'ℓ : s' ≤ ℓ := by simpa using hs'_card
  obtain ⟨g, rfl⟩ := (isRelabeledZeroPadded_iff_eq_relabelPad _ _).mp hpad'
  rw [discreteFDiv_pushforwardDist_relabelPad] at hge
  rw [hQ_opt_eq]
  exact hge.trans (hmax s' hs'ℓ π')

/-- Measure-theoretic `InformationTheory.fDiv` companion to `exists_spr_optimal_constrained`
when $f(1) = 0$. -/
theorem exists_spr_optimal_constrained_fDiv {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    {ε : ℝ} (hε : 0 < ε) {p q : Fin k → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hsrt : IsLRSorted p q) {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) :
    ∃ (s : ℕ) (π : LRPartition k s) (Q_opt : Fin k → Fin ℓ → ℝ)
      (hQ_opt : Q_opt ∈ ldpChannelSet (Fin k) (Fin ℓ) ε),
      1 ≤ s ∧ s ≤ ℓ ∧
      IsRelabeledZeroPadded (sprChannel ε π) Q_opt ∧
      ∀ (Q : Fin k → Fin ℓ → ℝ) (hQ : Q ∈ ldpChannelSet (Fin k) (Fin ℓ) ε),
        InformationTheory.fDiv f
          (isProbDist_pushforwardDist hp (mem_ldpChannelSet_iff.mp hQ).1).toPMF.toMeasure
          (isProbDist_pushforwardDist hq (mem_ldpChannelSet_iff.mp hQ).1).toPMF.toMeasure ≤
        InformationTheory.fDiv f
          (isProbDist_pushforwardDist hp (mem_ldpChannelSet_iff.mp hQ_opt).1).toPMF.toMeasure
          (isProbDist_pushforwardDist hq
            (mem_ldpChannelSet_iff.mp hQ_opt).1).toPMF.toMeasure := by
  obtain ⟨s, π, Q_opt, hs1, hsℓ, hQ_opt, hpad, _, hopt⟩ :=
    exists_spr_optimal_constrained hℓ hℓk hε hp hq hsrt hf
  refine ⟨s, π, Q_opt, hQ_opt, hs1, hsℓ, hpad, fun Q hQ ↦ ?_⟩
  have huv_Q : (pushforwardDist Q p, pushforwardDist Q q) ∈ jointRange ε p q (Fin ℓ) :=
    mem_jointRange_iff.mpr ⟨Q, hQ, rfl, rfl⟩
  have huv_opt : (pushforwardDist Q_opt p, pushforwardDist Q_opt q) ∈ jointRange ε p q (Fin ℓ) :=
    mem_jointRange_iff.mpr ⟨Q_opt, hQ_opt, rfl, rfl⟩
  have hle := ENNReal.ofReal_le_ofReal (hopt Q hQ)
  convert hle using 1
  · exact fDiv_toPMF_eq_ofReal_discreteFDiv_on_jointRange hp hq hf hf1 huv_Q
  · exact fDiv_toPMF_eq_ofReal_discreteFDiv_on_jointRange hp hq hf hf1 huv_opt

end FDivergenceOptimality

section ExampleFig2Polytope

/-- Representative hypothesis distribution $p = (0.04, 0.09, 0.22, 0.47, 0.18)$ on
$\mathrm{Fin}\,5$ from the $k = 5, \ell = 2, \varepsilon = 2$ joint-range polytope example. -/
def exampleFig2P : Fin 5 → ℝ
  | 0 => 0.04
  | 1 => 0.09
  | 2 => 0.22
  | 3 => 0.47
  | 4 => 0.18

/-- Unfolding formula for `Papers.arxiv_2606_07443.exampleFig2P`. -/
lemma exampleFig2P_def (i : Fin 5) :
    exampleFig2P i =
      match i with
      | 0 => 0.04
      | 1 => 0.09
      | 2 => 0.22
      | 3 => 0.47
      | 4 => 0.18 := by
  fin_cases i <;> rfl

/-- Representative hypothesis distribution $q = (0.25, 0.49, 0.13, 0.10, 0.03)$ on
$\mathrm{Fin}\,5$ from the $k = 5, \ell = 2, \varepsilon = 2$ joint-range polytope example. -/
def exampleFig2Q : Fin 5 → ℝ
  | 0 => 0.25
  | 1 => 0.49
  | 2 => 0.13
  | 3 => 0.10
  | 4 => 0.03

/-- Unfolding formula for `Papers.arxiv_2606_07443.exampleFig2Q`. -/
lemma exampleFig2Q_def (i : Fin 5) :
    exampleFig2Q i =
      match i with
      | 0 => 0.25
      | 1 => 0.49
      | 2 => 0.13
      | 3 => 0.10
      | 4 => 0.03 := by
  fin_cases i <;> rfl

private lemma lrPartition_two_eq_of_split {k : ℕ} {π₁ π₂ : LRPartition k 2}
    (h0 : π₁.block 0 = π₂.block 0) : π₁ = π₂ := by
  refine LRPartition.ext ?_
  ext j x
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · exact Finset.ext_iff.mp h0 x
  · have hj'0 : j' = 0 := Subsingleton.elim j' 0
    subst hj'0
    change x ∈ π₁.block 1 ↔ x ∈ π₂.block 1
    refine ⟨fun hx₁ ↦ ?_, fun hx₂ ↦ ?_⟩
    · obtain ⟨j₂, hj₂⟩ := π₂.cover x
      rcases Fin.eq_zero_or_eq_succ j₂ with rfl | ⟨j₃, rfl⟩
      · exfalso
        rw [← h0] at hj₂
        exact Finset.disjoint_left.mp (π₁.disjoint (by decide : (0 : Fin 2) ≠ 1)) hj₂ hx₁
      · have hj₃0 : j₃ = 0 := Subsingleton.elim j₃ 0
        subst hj₃0
        exact hj₂
    · obtain ⟨j₁, hj₁⟩ := π₁.cover x
      rcases Fin.eq_zero_or_eq_succ j₁ with rfl | ⟨j₃, rfl⟩
      · exfalso
        rw [h0] at hj₁
        exact Finset.disjoint_left.mp (π₂.disjoint (by decide : (0 : Fin 2) ≠ 1)) hj₁ hx₂
      · have hj₃0 : j₃ = 0 := Subsingleton.elim j₃ 0
        subst hj₃0
        exact hj₁

private lemma card_lrPartition_five_two_le :
    Nat.card (LRPartition 5 2) ≤ 4 := by
  let splitIdx : LRPartition 5 2 → Fin 4 := fun π ↦
    ⟨((π.block 0).max' (π.nonempty 0)).1, by
      have hm_in : (π.block 0).max' (π.nonempty 0) ∈ π.block 0 :=
        Finset.max'_mem _ (π.nonempty 0)
      obtain ⟨y, hy⟩ := π.nonempty 1
      have hlt : (π.block 0).max' (π.nonempty 0) < y :=
        π.ordered 0 1 (by decide) _ hm_in y hy
      have hy_lt : y.1 < 5 := y.2
      have hlt_val : ((π.block 0).max' (π.nonempty 0)).1 < y.1 := hlt
      omega⟩
  have hinj : Function.Injective splitIdx := by
    intro π₁ π₂ heq
    have hval : (splitIdx π₁).1 = (splitIdx π₂).1 := congrArg Fin.val heq
    have hm_eq : (π₁.block 0).max' (π₁.nonempty 0) = (π₂.block 0).max' (π₂.nonempty 0) :=
      Fin.ext hval
    have h0_eq : ∀ π : LRPartition 5 2,
        π.block 0 = Finset.Icc 0 ((π.block 0).max' (π.nonempty 0)) := by
      intro π
      set m₀ := (π.block 0).max' (π.nonempty 0)
      obtain ⟨a, b, _, hIcc⟩ := π.interval 0
      have ha0 : a = 0 := by
        by_contra ha_ne
        have ha_pos : (0 : Fin 5) < a := Fin.pos_iff_ne_zero.mpr ha_ne
        obtain ⟨j, hj⟩ := π.cover 0
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · rw [hIcc, Finset.mem_Icc] at hj
          exact not_le_of_gt ha_pos hj.1
        · obtain ⟨x₀, hx₀⟩ := π.nonempty 0
          have hj'0 : j' = 0 := Subsingleton.elim j' 0
          subst hj'0
          have hx₀_lt : x₀ < 0 := π.ordered 0 1 (by decide) x₀ hx₀ 0 hj
          exact Nat.not_lt_zero x₀.1 hx₀_lt
      have hb_max : b = m₀ := by
        apply le_antisymm
        · refine Finset.le_max' _ b ?_
          rw [hIcc, Finset.mem_Icc]
          exact ⟨ha0 ▸ Fin.zero_le b, le_rfl⟩
        · have hm_mem : m₀ ∈ π.block 0 := Finset.max'_mem (π.block 0) (π.nonempty 0)
          rw [hIcc, Finset.mem_Icc] at hm_mem
          exact hm_mem.2
      rw [hIcc, ha0, hb_max]
    exact lrPartition_two_eq_of_split (by rw [h0_eq π₁, h0_eq π₂, hm_eq])
  calc Nat.card (LRPartition 5 2)
      ≤ Nat.card (Fin 4) := Nat.card_le_card_of_injective splitIdx hinj
    _ = 4 := Nat.card_fin 4

/-- **Intended-domain joint non-vacuity and candidate bound for
$(k, \ell, \varepsilon) = (5, 2, 2)$**: the distributions `exampleFig2P` and `exampleFig2Q` are
probability distributions on $\mathrm{Fin}\,5$ in strict extended likelihood-ratio order, the
extreme-point set of `jointRange 2 exampleFig2P exampleFig2Q (Fin 2)` is nonempty, every extreme
point is SPR-induced, and the number of SPR-induced candidate points in $\mathcal{R}_2(p, q)$ is
at most $2(5 - 1) + 2 = 10$. -/
theorem exampleFig2_joint_nonvacuity :
    IsProbDist exampleFig2P ∧
    IsProbDist exampleFig2Q ∧
    IsStrictLROrdered exampleFig2P exampleFig2Q ∧
    (extremePoints ℝ (jointRange 2 exampleFig2P exampleFig2Q (Fin 2))).Nonempty ∧
    extremePoints ℝ (jointRange 2 exampleFig2P exampleFig2Q (Fin 2)) ⊆
      {uv : (Fin 2 → ℝ) × (Fin 2 → ℝ) |
        IsSPRInduced 2 exampleFig2P exampleFig2Q (Fin 2) uv.1 uv.2} ∧
    {uv : (Fin 2 → ℝ) × (Fin 2 → ℝ) |
      IsSPRInduced 2 exampleFig2P exampleFig2Q (Fin 2) uv.1 uv.2}.ncard ≤ 10 := by
  have hp : IsProbDist exampleFig2P := by
    rw [isProbDist_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [exampleFig2P], ?_⟩
    rw [Fin.sum_univ_five]
    norm_num [exampleFig2P]
  have hq : IsProbDist exampleFig2Q := by
    rw [isProbDist_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [exampleFig2Q], ?_⟩
    rw [Fin.sum_univ_five]
    norm_num [exampleFig2Q]
  have hlr : IsStrictLROrdered exampleFig2P exampleFig2Q := by
    rw [isStrictLROrdered_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [exampleFig2P, exampleFig2Q],
      fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp_all <;> norm_num [exampleFig2P, exampleFig2Q]
  have hjr_ne : (jointRange 2 exampleFig2P exampleFig2Q (Fin 2)).Nonempty :=
    nonempty_jointRange (by norm_num : (0 : ℝ) ≤ 2) exampleFig2P exampleFig2Q
  have hext_ne : (extremePoints ℝ (jointRange 2 exampleFig2P exampleFig2Q (Fin 2))).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hcvx_eq :=
      (isCompact_jointRange (Y := Fin 2) 2 exampleFig2P exampleFig2Q).convexHull_extremePoints
        (convex_jointRange (Y := Fin 2) 2 exampleFig2P exampleFig2Q)
    rw [hempty, convexHull_empty] at hcvx_eq
    exact hjr_ne.ne_empty hcvx_eq.symm
  have hsub : extremePoints ℝ (jointRange 2 exampleFig2P exampleFig2Q (Fin 2)) ⊆
      {uv : (Fin 2 → ℝ) × (Fin 2 → ℝ) |
        IsSPRInduced 2 exampleFig2P exampleFig2Q (Fin 2) uv.1 uv.2} :=
    extremePoints_jointRange_subset_isSPRInduced_of_strict (by decide) (by norm_num) hp hq hlr
  have hncard : {uv : (Fin 2 → ℝ) × (Fin 2 → ℝ) |
      IsSPRInduced 2 exampleFig2P exampleFig2Q (Fin 2) uv.1 uv.2}.ncard ≤ 10 := by
    classical
    let Cand := (Fin 1 ↪ Fin 2) ⊕ (LRPartition 5 2 × (Fin 2 ↪ Fin 2))
    have : Finite Cand := inferInstance
    let evalCand : Cand → (Fin 2 → ℝ) × (Fin 2 → ℝ) := Sum.elim
      (fun g ↦
        let Q := relabelPad g (sprChannel 2 (LRPartition.trivial (by decide : 0 < 5)))
        (pushforwardDist Q exampleFig2P, pushforwardDist Q exampleFig2Q))
      (fun pf ↦
        let Q := relabelPad pf.2 (sprChannel 2 pf.1)
        (pushforwardDist Q exampleFig2P, pushforwardDist Q exampleFig2Q))
    have hcand_sub : {uv : (Fin 2 → ℝ) × (Fin 2 → ℝ) |
        IsSPRInduced 2 exampleFig2P exampleFig2Q (Fin 2) uv.1 uv.2} ⊆ Set.range evalCand := by
      rintro ⟨u, v⟩ huv_mem
      obtain ⟨s, π, Q, hpad, rfl, rfl⟩ := isSPRInduced_iff.mp huv_mem
      obtain ⟨g, rfl⟩ := (isRelabeledZeroPadded_iff_eq_relabelPad _ _).mp hpad
      have hs_ge1 : 1 ≤ s := π.one_le_of_pos (by decide)
      have hs_le2 : s ≤ 2 := by simpa using Fintype.card_le_of_embedding g
      have hs_cases : s = 1 ∨ s = 2 := by omega
      rcases hs_cases with rfl | rfl
      · have hπ_eq : π = LRPartition.trivial (by decide : 0 < 5) := by
          refine LRPartition.ext ?_
          ext j x
          have hj0 : j = 0 := Subsingleton.elim j 0
          subst hj0
          have hcov_triv :
              ∀ x' : Fin 5, x' ∈ (LRPartition.trivial (by decide : 0 < 5)).block 0 := by
            intro x'
            obtain ⟨j', hj'⟩ := (LRPartition.trivial (by decide : 0 < 5)).cover x'
            exact Subsingleton.elim j' 0 ▸ hj'
          have hcov_π : ∀ x' : Fin 5, x' ∈ π.block 0 := by
            intro x'
            obtain ⟨j', hj'⟩ := π.cover x'
            exact Subsingleton.elim j' 0 ▸ hj'
          exact iff_of_true (hcov_π x) (hcov_triv x)
        subst hπ_eq
        exact ⟨Sum.inl g, rfl⟩
      · exact ⟨Sum.inr (π, g), rfl⟩
    have hcard_emb1 : Nat.card (Fin 1 ↪ Fin 2) ≤ 2 := by
      let ev1 : (Fin 1 ↪ Fin 2) → Fin 2 := fun g ↦ g 0
      have hinj1 : Function.Injective ev1 := fun g₁ g₂ h ↦ by
        ext j
        have hj0 : j = 0 := Subsingleton.elim j 0
        subst hj0
        exact congrArg Fin.val h
      exact (Nat.card_le_card_of_injective ev1 hinj1).trans_eq (Nat.card_fin 2)
    have hcard_emb2 : Nat.card (Fin 2 ↪ Fin 2) ≤ 2 := by
      let ev2 : (Fin 2 ↪ Fin 2) → Fin 2 := fun g ↦ g 0
      have hinj2 : Function.Injective ev2 := fun g₁ g₂ h0 ↦ by
        have h0' : (g₁ 0).1 = (g₂ 0).1 := congrArg Fin.val h0
        ext j
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact h0'
        · have hj'0 : j' = 0 := Subsingleton.elim j' 0
          subst hj'0
          have hne₁ : (g₁ 1).1 ≠ (g₁ 0).1 := fun h ↦
            (by decide : (1 : Fin 2) ≠ 0) (g₁.injective (Fin.ext h))
          have hne₂ : (g₂ 1).1 ≠ (g₂ 0).1 := fun h ↦
            (by decide : (1 : Fin 2) ≠ 0) (g₂.injective (Fin.ext h))
          have hlt₁0 : (g₁ 0).1 < 2 := (g₁ 0).2
          have hlt₁1 : (g₁ 1).1 < 2 := (g₁ 1).2
          have hlt₂0 : (g₂ 0).1 < 2 := (g₂ 0).2
          have hlt₂1 : (g₂ 1).1 < 2 := (g₂ 1).2
          change (g₁ 1).1 = (g₂ 1).1
          omega
      exact (Nat.card_le_card_of_injective ev2 hinj2).trans_eq (Nat.card_fin 2)
    have hcard_cand : Nat.card Cand ≤ 10 := by
      rw [Nat.card_sum, Nat.card_prod]
      have hmul : Nat.card (LRPartition 5 2) * Nat.card (Fin 2 ↪ Fin 2) ≤ 4 * 2 :=
        Nat.mul_le_mul card_lrPartition_five_two_le hcard_emb2
      omega
    calc {uv : (Fin 2 → ℝ) × (Fin 2 → ℝ) |
          IsSPRInduced 2 exampleFig2P exampleFig2Q (Fin 2) uv.1 uv.2}.ncard
        ≤ (Set.range evalCand).ncard := Set.ncard_le_ncard hcand_sub (Set.finite_range evalCand)
      _ = (evalCand '' Set.univ).ncard := by rw [Set.image_univ]
      _ ≤ (Set.univ : Set Cand).ncard := Set.ncard_image_le Set.finite_univ
      _ = Nat.card Cand := Set.ncard_univ Cand
      _ ≤ 10 := hcard_cand
  exact ⟨hp, hq, hlr, hext_ne, hsub, hncard⟩

end ExampleFig2Polytope

end Papers.arxiv_2606_07443
