module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony R. Cappello, "An approximate inner
   ball condition characterizing $C^{1,\alpha}$ convex bodies", arXiv:2610.36238,
   https://arxiv.org/abs/2610.36238. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36238.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.Sequences

/-!
# Carathéodory Representation and Epigraph Approximate Inner Ball Transfer for Convex Envelopes

Finite-dimensional $(n+1)$-point convex combination representation of the convex envelope
$\mathrm{conv}(f)$ under an affine minorant, continuity and closedness of the convex envelope
epigraph, vertical translation invariance of the global epigraph approximate inner ball condition,
and coercivity-based transfer of local epigraph approximate inner balls from $f$ to
$\mathrm{conv}(f)$ under standard Lean axioms.

## Main declarations

- `convexEnvelope_fin_sum_set_nonempty`, `convexEnvelope_fin_sum_set_bddBelow`: nonemptiness and
  lower boundedness of the $(n+1)$-point convex combination value set at $x \in \mathbb{R}^n$.
- `convexEnvelope_le_fin_sum`, `convexEnvelope_eq_sInf_fin_sum`: $(n+1)$-point convex combination
  upper bound and exact Carathéodory–Fenchel representation of $\mathrm{conv}(f)(x)$ as an infimum
  over $(n+1)$-point convex combinations.
- `convexEnvelope_eq_self_of_convexOn`, `continuous_convexEnvelope`,
  `isClosed_epigraph_convexEnvelope`, `epigraph_subset_epigraph_convexEnvelope`: fixed-point,
  continuity, and epigraph properties of $\mathrm{conv}(f)$.
- `epigraphSatisfiesAIB_univ_add_const_iff`: invariance of $\mathrm{AIB}_V(R, \varepsilon)$ on
  $\mathbb{R}^n$ under vertical constant shifts.
- `exists_radius_epigraphSatisfiesAIB_convexEnvelope`: transfer of
  $\mathrm{AIB}_{\overline{B}(0, M)}(R, \varepsilon)$ for $\mathrm{epi}(f)$ to
  $\mathrm{AIB}_V(R / (n + 1), \varepsilon)$ for $\mathrm{epi}(\mathrm{conv}(f))$ when $f$ is
  continuous and coercive and $V \subseteq \mathbb{R}^n$ is nonempty and compact.
- `doubleWell_coercive_and_convexEnvelope_zero`: non-convex smooth coercive double-well witness
  $f(x) = (\|x\|^2 - 1)^2$ on $\mathbb{R}^1$ satisfying $\mathrm{conv}(f)(0) = 0 < 1 = f(0)$.

## Source correspondence

- Section 6 (`\label{thm4}`, lines 721–727): `convexEnvelope_fin_sum_set_nonempty`,
  `convexEnvelope_fin_sum_set_bddBelow`, `convexEnvelope_le_fin_sum`,
  `convexEnvelope_eq_sInf_fin_sum`.
- Section 6 (`\label{lem8}`, lines 730–775): `continuous_convexEnvelope`,
  `isClosed_epigraph_convexEnvelope`, `epigraph_subset_epigraph_convexEnvelope`,
  `epigraphSatisfiesAIB_univ_add_const_iff`, `exists_radius_epigraphSatisfiesAIB_convexEnvelope`.
-/

public section
open scoped InnerProductSpace
namespace Papers.arxiv_2610_36238

/-! ### 1. Carathéodory–Fenchel $(n+1)$-Point Convex Envelope Representation -/

private theorem fin_pad_one {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {w : Fin m → ℝ} {z : Fin m → EuclideanSpace ℝ (Fin n)}
    (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) (hwx : ∑ i, w i • z i = x) :
    ∃ (w' : Fin (m + 1) → ℝ) (z' : Fin (m + 1) → EuclideanSpace ℝ (Fin n)),
      (∀ i, 0 ≤ w' i) ∧ (∑ i, w' i = 1) ∧ (∑ i, w' i • z' i = x) ∧
        ∑ i, w' i * f (z' i) = ∑ i, w i * f (z i) := by
  refine ⟨Fin.cons 0 w, Fin.cons x z, fun i ↦ Fin.cases le_rfl hw₀ i, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_succ, Fin.cons_zero, zero_add]; exact hw₁
  · rw [Fin.sum_univ_succ, Fin.cons_zero, zero_smul, zero_add]; exact hwx
  · rw [Fin.sum_univ_succ, Fin.cons_zero, zero_mul, zero_add]; rfl

private theorem fin_pad_le {n m k : ℕ} (hmk : m ≤ k) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {w : Fin m → ℝ} {z : Fin m → EuclideanSpace ℝ (Fin n)}
    (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) (hwx : ∑ i, w i • z i = x) :
    ∃ (w' : Fin k → ℝ) (z' : Fin k → EuclideanSpace ℝ (Fin n)),
      (∀ i, 0 ≤ w' i) ∧ (∑ i, w' i = 1) ∧ (∑ i, w' i • z' i = x) ∧
        ∑ i, w' i * f (z' i) = ∑ i, w i * f (z i) := by
  induction k, hmk using Nat.le_induction with
  | base => exact ⟨w, z, hw₀, hw₁, hwx, rfl⟩
  | succ d _ ih =>
    obtain ⟨w₁, z₁, hw₁_nonneg, hw₁_sum, hw₁_pt, hw₁_val⟩ := ih
    obtain ⟨w₂, z₂, hw₂_nonneg, hw₂_sum, hw₂_pt, hw₂_val⟩ :=
      fin_pad_one (f := f) hw₁_nonneg hw₁_sum hw₁_pt
    exact ⟨w₂, z₂, hw₂_nonneg, hw₂_sum, hw₂_pt, hw₂_val.trans hw₁_val⟩

private theorem fin_reduce_succ {n k : ℕ} (hnk : n + 1 < k + 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {w : Fin (k + 1) → ℝ} {z : Fin (k + 1) → EuclideanSpace ℝ (Fin n)}
    (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) (hwx : ∑ i, w i • z i = x) :
    ∃ (w' : Fin k → ℝ) (z' : Fin k → EuclideanSpace ℝ (Fin n)),
      (∀ i, 0 ≤ w' i) ∧ (∑ i, w' i = 1) ∧ (∑ i, w' i • z' i = x) ∧
        ∑ i, w' i * f (z' i) ≤ ∑ i, w i * f (z i) := by
  have hnot_ind : ¬ AffineIndependent ℝ z := by
    intro hind
    have hcard := hind.card_le_finrank_succ
    have hle : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤
        Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.finrank_le _
    rw [Fintype.card_fin] at hcard
    rw [finrank_euclideanSpace_fin] at hle
    omega
  rw [affineIndependent_iff] at hnot_ind
  push Not at hnot_ind
  obtain ⟨s, g₀, hg₀_sum, hg₀_vec, i₁, hi₁s, hgi₁⟩ := hnot_ind
  let g : Fin (k + 1) → ℝ := fun i ↦ if i ∈ s then g₀ i else 0
  have hg_sum : ∑ i, g i = 0 := by
    have heq : ∑ i, g i = ∑ i ∈ s, g₀ i := by
      simp only [g, Finset.sum_ite_mem, Finset.univ_inter]
    exact heq.trans hg₀_sum
  have hg_vec : ∑ i, g i • z i = 0 := by
    have heq : (∑ i, g i • z i) = ∑ i ∈ s, g₀ i • z i := by
      have hfun : (fun i ↦ g i • z i) = fun i ↦ if i ∈ s then g₀ i • z i else 0 := by
        ext i; simp only [g]; split_ifs <;> simp
      rw [hfun, Finset.sum_ite_mem, Finset.univ_inter]
    exact heq.trans hg₀_vec
  have hgi₁_ne : g i₁ ≠ 0 := by simp [g, hi₁s, hgi₁]
  let g' : Fin (k + 1) → ℝ := if 0 ≤ ∑ i, g i * f (z i) then g else -g
  have hg'_f : 0 ≤ ∑ i, g' i * f (z i) := by
    simp only [g']
    split_ifs with hsign
    · exact hsign
    · simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]; linarith
  have hg'_sum : ∑ i, g' i = 0 := by
    simp only [g']
    split_ifs
    · exact hg_sum
    · simp [hg_sum]
  have hg'_vec : ∑ i, g' i • z i = 0 := by
    simp only [g']
    split_ifs
    · exact hg_vec
    · simp [neg_smul, Finset.sum_neg_distrib, hg_vec]
  have hg'_ne : g' i₁ ≠ 0 := by
    simp only [g']
    split_ifs
    · exact hgi₁_ne
    · exact neg_ne_zero.mpr hgi₁_ne
  have hg'_exists_pos : ∃ i, 0 < g' i := by
    by_contra! hnonpos
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin (k + 1))), 0 ≤ -g' i :=
      fun i _ ↦ neg_nonneg.mpr (hnonpos i)
    have hsum_neg : ∑ i, -g' i = 0 := by rw [Finset.sum_neg_distrib, hg'_sum, neg_zero]
    have hzero : -g' i₁ = 0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_neg i₁
      (Finset.mem_univ i₁)
    exact hg'_ne (neg_eq_zero.mp hzero)
  let S : Finset (Fin (k + 1)) := Finset.univ.filter (fun i ↦ 0 < g' i)
  have hS_ne : S.Nonempty := by
    rcases hg'_exists_pos with ⟨i, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨i₀, hi₀S, hi₀_min⟩ := S.exists_min_image (fun i ↦ w i / g' i) hS_ne
  have hgi₀_pos : 0 < g' i₀ := (Finset.mem_filter.mp hi₀S).2
  let t : ℝ := w i₀ / g' i₀
  have ht_nonneg : 0 ≤ t := div_nonneg (hw₀ i₀) hgi₀_pos.le
  let w_new : Fin (k + 1) → ℝ := fun i ↦ w i - t * g' i
  have hw_new_i₀ : w_new i₀ = 0 := by
    simp only [w_new, t, div_mul_cancel₀ _ hgi₀_pos.ne', sub_self]
  have hw_new_nonneg : ∀ i, 0 ≤ w_new i := fun i ↦ by
    simp only [w_new, sub_nonneg]
    by_cases hgi : 0 < g' i
    · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgi⟩
      exact (le_div_iff₀ hgi).mp (hi₀_min i hiS)
    · exact (mul_nonpos_of_nonneg_of_nonpos ht_nonneg (not_lt.mp hgi)).trans (hw₀ i)
  have hw_new_sum : ∑ i, w_new i = 1 := by
    simp only [w_new, Finset.sum_sub_distrib, ← Finset.mul_sum, hg'_sum, mul_zero, sub_zero, hw₁]
  have hw_new_vec : ∑ i, w_new i • z i = x := by
    simp only [w_new, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
      hg'_vec, smul_zero, sub_zero, hwx]
  have hw_new_val : ∑ i, w_new i * f (z i) ≤ ∑ i, w i * f (z i) := by
    have heq : (∑ i, w_new i * f (z i)) =
        (∑ i, w i * f (z i)) - t * ∑ i, g' i * f (z i) := by
      simp only [w_new, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith [mul_nonneg ht_nonneg hg'_f]
  refine ⟨fun j ↦ w_new (i₀.succAbove j), fun j ↦ z (i₀.succAbove j),
    fun j ↦ hw_new_nonneg _, ?_, ?_, ?_⟩
  · have hsplit := Fin.sum_univ_succAbove w_new i₀
    rw [hw_new_sum, hw_new_i₀, zero_add] at hsplit
    exact hsplit.symm
  · have hsplit := Fin.sum_univ_succAbove (fun i ↦ w_new i • z i) i₀
    rw [hw_new_vec, hw_new_i₀, zero_smul, zero_add] at hsplit
    exact hsplit.symm
  · have hsplit := Fin.sum_univ_succAbove (fun i ↦ w_new i * f (z i)) i₀
    rw [hw_new_i₀, zero_mul, zero_add] at hsplit
    exact hsplit ▸ hw_new_val

private theorem exists_fin_succ_convex_comb_le {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {w : Fin m → ℝ} {z : Fin m → EuclideanSpace ℝ (Fin n)}
    (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) (hwx : ∑ i, w i • z i = x) :
    ∃ (w' : Fin (n + 1) → ℝ) (z' : Fin (n + 1) → EuclideanSpace ℝ (Fin n)),
      (∀ i, 0 ≤ w' i) ∧ (∑ i, w' i = 1) ∧ (∑ i, w' i • z' i = x) ∧
        ∑ i, w' i * f (z' i) ≤ ∑ i, w i * f (z i) := by
  induction m with
  | zero =>
    simp at hw₁
  | succ k ih =>
    by_cases hle : k + 1 ≤ n + 1
    · obtain ⟨w', z', hw'₀, hw'₁, hw'x, hw'v⟩ := fin_pad_le hle (f := f) hw₀ hw₁ hwx
      exact ⟨w', z', hw'₀, hw'₁, hw'x, hw'v.le⟩
    · obtain ⟨w₁, z₁, hw₁₀, hw₁₁, hw₁x, hw₁v⟩ :=
        fin_reduce_succ (not_le.mp hle) (f := f) hw₀ hw₁ hwx
      obtain ⟨w', z', hw'₀, hw'₁, hw'x, hw'v⟩ := ih hw₁₀ hw₁₁ hw₁x
      exact ⟨w', z', hw'₀, hw'₁, hw'x, hw'v.trans hw₁v⟩

/-- Nonemptiness of the $(n+1)$-point convex combination value set of $f$ at any
$x \in \mathbb{R}^n$. -/
theorem convexEnvelope_fin_sum_set_nonempty {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    {v : ℝ | ∃ (w : Fin (n + 1) → ℝ) (z : Fin (n + 1) → EuclideanSpace ℝ (Fin n)),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∑ i, w i • z i = x) ∧
        v = ∑ i, w i * f (z i)}.Nonempty := by
  refine ⟨f x, fun i ↦ if i = 0 then 1 else 0, fun _ ↦ x, fun i ↦ ?_, ?_, ?_, ?_⟩
  · dsimp only; split_ifs <;> norm_num
  · simp
  · simp
  · simp

private theorem convexOn_le_fin_sum {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_le : ∀ u, g u ≤ f u)
    {w : Fin (n + 1) → ℝ} {z : Fin (n + 1) → EuclideanSpace ℝ (Fin n)}
    (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) :
    g (∑ i, w i • z i) ≤ ∑ i, w i * f (z i) := by
  calc g (∑ i, w i • z i)
      ≤ ∑ i, w i • g (z i) :=
        hg_conv.map_sum_le (t := Finset.univ) (fun i _ ↦ hw₀ i) hw₁ (fun _ _ ↦ trivial)
    _ = ∑ i, w i * g (z i) := by simp [smul_eq_mul]
    _ ≤ ∑ i, w i * f (z i) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hg_le (z i)) (hw₀ i)

/-- Under an affine minorant, the $(n+1)$-point convex combination value set of $f$ at $x$ is
bounded below. -/
theorem convexEnvelope_fin_sum_set_bddBelow {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasAffineMinorant f) (x : EuclideanSpace ℝ (Fin n)) :
    BddBelow {v : ℝ | ∃ (w : Fin (n + 1) → ℝ) (z : Fin (n + 1) → EuclideanSpace ℝ (Fin n)),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∑ i, w i • z i = x) ∧
        v = ∑ i, w i * f (z i)} := by
  obtain ⟨g, hg_conv, hg_le⟩ := hf.exists_convexOn_le
  refine ⟨g x, ?_⟩
  rintro v ⟨w, z, hw₀, hw₁, rfl, rfl⟩
  exact convexOn_le_fin_sum hg_conv hg_le hw₀ hw₁

/-- Under an affine minorant, $\mathrm{conv}(f)\bigl(\sum_{i=1}^{n+1} w_i z_i\bigr) \le
\sum_{i=1}^{n+1} w_i f(z_i)$ for every $(n+1)$-point convex combination. -/
theorem convexEnvelope_le_fin_sum {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasAffineMinorant f) {w : Fin (n + 1) → ℝ} {z : Fin (n + 1) → EuclideanSpace ℝ (Fin n)}
    (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) :
    convexEnvelope f (∑ i, w i • z i) ≤ ∑ i, w i * f (z i) :=
  convexOn_le_fin_sum (convexOn_convexEnvelope hf) (convexEnvelope_le_self hf) hw₀ hw₁

/-- Carathéodory–Fenchel representation of the convex envelope: for any $f : \mathbb{R}^n \to
\mathbb{R}$ bounded below by an affine function, $\mathrm{conv}(f)(x)$ equals the infimum of
$\sum_{i=1}^{n+1} w_i f(z_i)$ over all $(n+1)$-point convex combinations of $x$. -/
theorem convexEnvelope_eq_sInf_fin_sum {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasAffineMinorant f) (x : EuclideanSpace ℝ (Fin n)) :
    convexEnvelope f x = sInf {v : ℝ |
      ∃ (w : Fin (n + 1) → ℝ) (z : Fin (n + 1) → EuclideanSpace ℝ (Fin n)),
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∑ i, w i • z i = x) ∧
          v = ∑ i, w i * f (z i)} := by
  let S : EuclideanSpace ℝ (Fin n) → Set ℝ := fun u ↦
    {v : ℝ | ∃ (w : Fin (n + 1) → ℝ) (z : Fin (n + 1) → EuclideanSpace ℝ (Fin n)),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∑ i, w i • z i = u) ∧ v = ∑ i, w i * f (z i)}
  let h : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦ sInf (S u)
  change convexEnvelope f x = h x
  refine le_antisymm ?_ ?_
  · rw [convexEnvelope_def]
    obtain ⟨g₀, hg₀_conv, hg₀_le⟩ := hf.exists_convexOn_le
    refine csSup_le ⟨g₀ x, g₀, hg₀_conv, hg₀_le, rfl⟩ ?_
    rintro _ ⟨g, hg_conv, hg_le, rfl⟩
    refine le_csInf (convexEnvelope_fin_sum_set_nonempty f x) ?_
    rintro v ⟨w, z, hw₀, hw₁, rfl, rfl⟩
    exact convexOn_le_fin_sum hg_conv hg_le hw₀ hw₁
  · have hh_le : ∀ u, h u ≤ f u := fun u ↦ by
      refine csInf_le (convexEnvelope_fin_sum_set_bddBelow hf u) ?_
      refine ⟨fun i ↦ if i = 0 then 1 else 0, fun _ ↦ u, fun i ↦ ?_, by simp, by simp, by simp⟩
      dsimp only; split_ifs <;> norm_num
    have hh_conv : ConvexOn ℝ Set.univ h := by
      refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      obtain ⟨v₁, ⟨w₁, z₁, hw₁₀, hw₁₁, hw₁u, rfl⟩, hv₁_lt⟩ :=
        exists_lt_of_csInf_lt (convexEnvelope_fin_sum_set_nonempty f u₁)
          (lt_add_of_pos_right (h u₁) hδ)
      obtain ⟨v₂, ⟨w₂, z₂, hw₂₀, hw₂₁, hw₂u, rfl⟩, hv₂_lt⟩ :=
        exists_lt_of_csInf_lt (convexEnvelope_fin_sum_set_nonempty f u₂)
          (lt_add_of_pos_right (h u₂) hδ)
      let w_cat : Fin ((n + 1) + (n + 1)) → ℝ :=
        Fin.addCases (fun i ↦ a * w₁ i) (fun j ↦ b * w₂ j)
      let z_cat : Fin ((n + 1) + (n + 1)) → EuclideanSpace ℝ (Fin n) := Fin.addCases z₁ z₂
      have hw_cat₀ : ∀ k, 0 ≤ w_cat k := fun k ↦ by
        rcases finSumFinEquiv.surjective k with ⟨i | j, rfl⟩
        · simp only [finSumFinEquiv_apply_left, w_cat, Fin.addCases_left]
          exact mul_nonneg ha (hw₁₀ i)
        · simp only [finSumFinEquiv_apply_right, w_cat, Fin.addCases_right]
          exact mul_nonneg hb (hw₂₀ j)
      have hw_cat₁ : ∑ k, w_cat k = 1 := by
        rw [Fin.sum_univ_add]
        simp only [w_cat, Fin.addCases_left, Fin.addCases_right, ← Finset.mul_sum, hw₁₁, hw₂₁,
          mul_one, hab]
      have hw_cat_pt : ∑ k, w_cat k • z_cat k = a • u₁ + b • u₂ := by
        rw [Fin.sum_univ_add]
        simp only [w_cat, z_cat, Fin.addCases_left, Fin.addCases_right, mul_smul,
          ← Finset.smul_sum, hw₁u, hw₂u]
      have hw_cat_val : ∑ k, w_cat k * f (z_cat k) =
          a * (∑ i, w₁ i * f (z₁ i)) + b * (∑ j, w₂ j * f (z₂ j)) := by
        rw [Fin.sum_univ_add]
        simp only [w_cat, z_cat, Fin.addCases_left, Fin.addCases_right, mul_assoc,
          ← Finset.mul_sum]
      obtain ⟨w', z', hw'₀, hw'₁, hw'pt, hw'val⟩ :=
        exists_fin_succ_convex_comb_le (f := f) hw_cat₀ hw_cat₁ hw_cat_pt
      have h_inf_le : h (a • u₁ + b • u₂) ≤ ∑ i, w' i * f (z' i) :=
        csInf_le (convexEnvelope_fin_sum_set_bddBelow hf _) ⟨w', z', hw'₀, hw'₁, hw'pt, rfl⟩
      calc h (a • u₁ + b • u₂)
          ≤ ∑ i, w' i * f (z' i) := h_inf_le
        _ ≤ a * (∑ i, w₁ i * f (z₁ i)) + b * (∑ j, w₂ j * f (z₂ j)) := hw'val.trans_eq hw_cat_val
        _ ≤ a * (h u₁ + δ) + b * (h u₂ + δ) :=
            add_le_add (mul_le_mul_of_nonneg_left hv₁_lt.le ha)
              (mul_le_mul_of_nonneg_left hv₂_lt.le hb)
        _ = a * h u₁ + b * h u₂ + (a + b) * δ := by ring
        _ = a * h u₁ + b * h u₂ + δ := by rw [hab, one_mul]
    exact le_convexEnvelope_of_convexOn hh_conv hh_le x

/-- Every globally convex function $f : \mathbb{R}^n \to \mathbb{R}$ coincides with its convex
envelope. -/
theorem convexEnvelope_eq_self_of_convexOn {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (x : EuclideanSpace ℝ (Fin n)) :
    convexEnvelope f x = f x := by
  refine le_antisymm ?_ (le_convexEnvelope_of_convexOn hf (fun _ ↦ le_rfl) x)
  rw [convexEnvelope_def]
  exact csSup_le ⟨f x, f, hf, fun _ ↦ le_rfl, rfl⟩ (by rintro _ ⟨g, -, hg_le, rfl⟩; exact hg_le x)

/-- Under an affine minorant, the convex envelope $\mathrm{conv}(f) : \mathbb{R}^n \to \mathbb{R}$
is continuous on $\mathbb{R}^n$. -/
theorem continuous_convexEnvelope {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasAffineMinorant f) : Continuous (convexEnvelope f) :=
  ((convexOn_convexEnvelope hf).locallyLipschitz).continuous

/-- Under an affine minorant, the epigraph $\mathrm{epi}(\mathrm{conv}(f))$ is closed in
$\mathbb{R}^n \times_2 \mathbb{R}$. -/
theorem isClosed_epigraph_convexEnvelope {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasAffineMinorant f) : IsClosed (epigraph Set.univ (convexEnvelope f)) :=
  isClosed_epigraph_univ (continuous_convexEnvelope hf)

/-- Under an affine minorant, $\mathrm{epi}(f) \subseteq \mathrm{epi}(\mathrm{conv}(f))$ on any
domain $U \subseteq \mathbb{R}^n$. -/
theorem epigraph_subset_epigraph_convexEnvelope {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : HasAffineMinorant f) :
    epigraph U f ⊆ epigraph U (convexEnvelope f) := fun p hp ↦ by
  rw [mem_epigraph_iff] at hp ⊢
  exact ⟨hp.1, (convexEnvelope_le_self hf p.fst).trans hp.2⟩

/-! ### 2. Coercivity Transfer of Epigraph Approximate Inner Balls to the Convex Envelope -/

private theorem epigraphSatisfiesAIB_univ_add_const {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {V : Set (EuclideanSpace ℝ (Fin n))} {R ε : ℝ}
    (h : EpigraphSatisfiesAIB Set.univ f V R ε) (c : ℝ) :
    EpigraphSatisfiesAIB Set.univ (fun x ↦ f x + c) V R ε := by
  rw [epigraphSatisfiesAIB_iff] at h ⊢
  let vc : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) := WithLp.toLp 2 (0, c)
  let τ : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) :=
    { toFun := fun p ↦ p + vc
      invFun := fun p ↦ p - vc
      left_inv := fun p ↦ add_sub_cancel_right p vc
      right_inv := fun p ↦ sub_add_cancel p vc
      isometry_toFun := fun p q ↦ by simp [edist_dist, dist_eq_norm] }
  intro y hy
  obtain ⟨h₀, hh₀_sub, hh₀_dist⟩ := h y hy
  refine ⟨τ h₀, ?_, ?_⟩
  · rw [← τ.image_closedBall]
    rintro _ ⟨p, hp, rfl⟩
    have hp_epi := hh₀_sub hp
    rw [mem_epigraph_iff] at hp_epi ⊢
    refine ⟨trivial, ?_⟩
    have hfst : (τ p).fst = p.fst := by
      change p.fst + vc.fst = p.fst
      exact add_zero p.fst
    have hsnd : (τ p).snd = p.snd + c := rfl
    rw [hfst, hsnd]
    linarith [hp_epi.2]
  · have hgp : graphPoint (fun x ↦ f x + c) y = τ (graphPoint f y) := by
      rw [graphPoint_def, graphPoint_def]
      exact WithLp.ofLp_injective 2 (Prod.ext (add_zero y).symm rfl)
    rw [hgp, ← τ.image_closedBall, Metric.infDist_image τ.isometry]
    exact hh₀_dist

/-- Vertical translation invariance of the global epigraph approximate inner ball condition:
shifting $f : \mathbb{R}^n \to \mathbb{R}$ by a constant $c \in \mathbb{R}$ preserves
$\mathrm{AIB}_V(R, \varepsilon)$. -/
theorem epigraphSatisfiesAIB_univ_add_const_iff {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (V : Set (EuclideanSpace ℝ (Fin n))) (c R ε : ℝ) :
    EpigraphSatisfiesAIB Set.univ (fun x ↦ f x + c) V R ε ↔
      EpigraphSatisfiesAIB Set.univ f V R ε := by
  refine ⟨fun h ↦ ?_, fun h ↦ epigraphSatisfiesAIB_univ_add_const h c⟩
  have hback := epigraphSatisfiesAIB_univ_add_const h (-c)
  simpa only [add_neg_cancel_right] using hback

private theorem exists_ordered_fin_succ_approx {n : ℕ} {f₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₀_aff : HasAffineMinorant f₀) (y : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ∃ (w : Fin (n + 1) → ℝ) (z : Fin (n + 1) → EuclideanSpace ℝ (Fin n)),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∑ i, w i • z i = y) ∧
        1 / (n + 1 : ℝ) ≤ w 0 ∧
        ∑ i, w i * f₀ (z i) < convexEnvelope f₀ y + 1 / (k + 1 : ℝ) := by
  have hk_pos : 0 < 1 / (k + 1 : ℝ) := by positivity
  have hlt : convexEnvelope f₀ y < convexEnvelope f₀ y + 1 / (k + 1 : ℝ) :=
    lt_add_of_pos_right _ hk_pos
  rw [convexEnvelope_eq_sInf_fin_sum hf₀_aff y] at hlt
  obtain ⟨v, ⟨w, z, hw₀, hw₁, hwy, rfl⟩, hv_lt⟩ :=
    exists_lt_of_csInf_lt (convexEnvelope_fin_sum_set_nonempty f₀ y) hlt
  rw [← convexEnvelope_eq_sInf_fin_sum hf₀_aff y] at hv_lt
  obtain ⟨i_max, -, hi_max⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hw_max : 1 / (n + 1 : ℝ) ≤ w i_max := by
    rw [div_le_iff₀ hn_pos]
    calc (1 : ℝ) = ∑ i : Fin (n + 1), w i := hw₁.symm
      _ ≤ ∑ _i : Fin (n + 1), w i_max := Finset.sum_le_sum fun i _ ↦ hi_max i (Finset.mem_univ i)
      _ = w i_max * (n + 1 : ℝ) := by simp [mul_comm]
  let σ : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap 0 i_max
  refine ⟨w ∘ σ, z ∘ σ, fun i ↦ hw₀ (σ i), ?_, ?_, ?_, ?_⟩
  · simpa [Function.comp_def] using (Equiv.sum_comp σ w).trans hw₁
  · simpa [Function.comp_def] using (Equiv.sum_comp σ fun i ↦ w i • z i).trans hwy
  · simpa [σ] using hw_max
  · have hsum_eq : (∑ i, w (σ i) * f₀ (z (σ i))) = ∑ i, w i * f₀ (z i) :=
      Equiv.sum_comp σ fun i ↦ w i * f₀ (z i)
    exact hsum_eq.trans_lt hv_lt

/-- Coercivity transfer of epigraph approximate inner balls to the convex envelope: if
$f : \mathbb{R}^n \to \mathbb{R}$ is continuous and coercive and $V \subseteq \mathbb{R}^n$ is
nonempty and compact, there exists $M > 0$ (depending only on $f$ and $V$) such that for every
$R \ge 0$ and $\varepsilon \in \mathbb{R}$, whenever $\mathrm{epi}(f)$ satisfies
$\mathrm{AIB}_{\overline{B}(0, M)}(R, \varepsilon)$, $\mathrm{epi}(\mathrm{conv}(f))$ satisfies
$\mathrm{AIB}_V(R / (n + 1), \varepsilon)$. -/
theorem exists_radius_epigraphSatisfiesAIB_convexEnvelope {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hcont : Continuous f) (hcoer : IsCoercive f)
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV_ne : V.Nonempty) (hV_comp : IsCompact V) :
    ∃ M > 0, ∀ R ≥ 0, ∀ ε : ℝ,
      EpigraphSatisfiesAIB Set.univ f (Metric.closedBall 0 M) R ε →
        EpigraphSatisfiesAIB Set.univ (convexEnvelope f) V (R / (n + 1)) ε := by
  obtain ⟨x_min, hx_min⟩ := hcoer.exists_forall_le_of_continuous hcont
  let f₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ f z + (-f x_min)
  have hf₀_nonneg : ∀ z, 0 ≤ f₀ z := fun z ↦ by dsimp [f₀]; linarith [hx_min z]
  have hf₀_cont : Continuous f₀ := hcont.add continuous_const
  have hf₀_coer : IsCoercive f₀ := hcoer.add_const (-f x_min)
  have hf_aff : HasAffineMinorant f := hcoer.hasAffineMinorant_of_continuous hcont
  have hf₀_aff : HasAffineMinorant f₀ := hf₀_coer.hasAffineMinorant_of_continuous hf₀_cont
  obtain ⟨y_max, hy_max_mem, hy_max⟩ := hV_comp.exists_isMaxOn hV_ne hf₀_cont.continuousOn
  let A : ℝ := f₀ y_max
  obtain ⟨M, hM_pos, hM_coer⟩ := isCoercive_iff_norm.mp hf₀_coer ((n + 1 : ℝ) * (A + 1))
  refine ⟨M, hM_pos, fun R hR ε hAIB_f ↦ ?_⟩
  rcases lt_or_ge ε 0 with hε_neg | hε
  · exfalso
    obtain ⟨h₀, -, hh₀_dist⟩ :=
      epigraphSatisfiesAIB_iff.mp hAIB_f 0 (Metric.mem_closedBall_self hM_pos.le)
    linarith [Metric.infDist_nonneg (x := graphPoint f 0) (s := Metric.closedBall h₀ R)]
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · rw [zero_div, epigraphSatisfiesAIB_iff]
    intro y _
    refine ⟨graphPoint (convexEnvelope f) y, ?_, ?_⟩
    · rw [Metric.closedBall_zero, Set.singleton_subset_iff]
      exact graphPoint_mem_epigraph trivial
    · rw [Metric.infDist_zero_of_mem (Metric.mem_closedBall_self le_rfl)]
      exact hε
  have hAIB₀ : EpigraphSatisfiesAIB Set.univ f₀ (Metric.closedBall 0 M) R ε :=
    (epigraphSatisfiesAIB_univ_add_const_iff f (Metric.closedBall 0 M) (-f x_min) R ε).mpr hAIB_f
  suffices hgoal₀ : EpigraphSatisfiesAIB Set.univ (convexEnvelope f₀) V (R / (n + 1)) ε by
    have hconv_eq : convexEnvelope f₀ = fun z ↦ convexEnvelope f z + (-f x_min) :=
      funext (convexEnvelope_add_const hf_aff (-f x_min))
    rw [hconv_eq] at hgoal₀
    exact (epigraphSatisfiesAIB_univ_add_const_iff (convexEnvelope f) V (-f x_min)
      (R / (n + 1)) ε).mp hgoal₀
  rw [epigraphSatisfiesAIB_iff]
  intro y hyV
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hconv_y_le_A : convexEnvelope f₀ y ≤ A :=
    (convexEnvelope_le_self hf₀_aff y).trans (hy_max hyV)
  have hex_seq := fun k ↦ exists_ordered_fin_succ_approx hf₀_aff y k
  choose w z hw₀ hw₁ hwy hw_0_ge hw_val_lt using hex_seq
  have hz0_mem : ∀ k, z k 0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) M := fun k ↦ by
    have hk_le_one : 1 / (k + 1 : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    have hsum_le : ∑ i, w k i * f₀ (z k i) ≤ A + 1 := by
      linarith [hw_val_lt k, hconv_y_le_A]
    have hterm_le : w k 0 * f₀ (z k 0) ≤ ∑ i, w k i * f₀ (z k i) :=
      Finset.single_le_sum (fun i _ ↦ mul_nonneg (hw₀ k i) (hf₀_nonneg (z k i)))
        (Finset.mem_univ 0)
    have hf₀_le : f₀ (z k 0) ≤ (n + 1 : ℝ) * (A + 1) := by
      have hmul : (1 / (n + 1 : ℝ)) * f₀ (z k 0) ≤ A + 1 :=
        (mul_le_mul_of_nonneg_right (hw_0_ge k) (hf₀_nonneg (z k 0))).trans
          (hterm_le.trans hsum_le)
      rwa [one_div, inv_mul_le_iff₀ hn_pos] at hmul
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! hnorm_gt
    linarith [hM_coer (z k 0) hnorm_gt.le]
  have hex_ball : ∀ k, ∃ (h₁ a₁ : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)),
      Metric.closedBall h₁ R ⊆ epigraph Set.univ f₀ ∧
        a₁ ∈ Metric.closedBall h₁ R ∧ ‖a₁ - graphPoint f₀ (z k 0)‖ ≤ ε := fun k ↦ by
    obtain ⟨h₁, hh₁_sub, hh₁_dist⟩ := epigraphSatisfiesAIB_iff.mp hAIB₀ (z k 0) (hz0_mem k)
    obtain ⟨a₁, ha₁_mem, ha₁_dist⟩ :=
      Metric.isClosed_closedBall.exists_infDist_eq_dist (Metric.nonempty_closedBall.mpr hR)
        (graphPoint f₀ (z k 0))
    refine ⟨h₁, a₁, hh₁_sub, ha₁_mem, ?_⟩
    rw [dist_comm, dist_eq_norm] at ha₁_dist
    exact ha₁_dist.symm.trans_le hh₁_dist
  choose h₁ a₁ hh₁_sub ha₁_mem ha₁_dist using hex_ball
  let rest : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) :=
    fun k ↦ ∑ i ∈ Finset.univ.erase 0, w k i • graphPoint f₀ (z k i)
  let pSeq : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) :=
    fun k ↦ w k 0 • graphPoint f₀ (z k 0) + rest k
  let hSeq : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) := fun k ↦ w k 0 • h₁ k + rest k
  let aSeq : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) := fun k ↦ w k 0 • a₁ k + rest k
  let gy : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) := graphPoint (convexEnvelope f₀) y
  have hepi_conv : Convex ℝ (epigraph Set.univ (convexEnvelope f₀)) :=
    (convexOn_iff_convex_epigraph convex_univ).mp (convexOn_convexEnvelope hf₀_aff)
  have hepi_sub : epigraph Set.univ f₀ ⊆ epigraph Set.univ (convexEnvelope f₀) :=
    epigraph_subset_epigraph_convexEnvelope hf₀_aff
  have hw0_pos : ∀ k, 0 < w k 0 := fun k ↦ (div_pos zero_lt_one hn_pos).trans_le (hw_0_ge k)
  have hw0_le_one : ∀ k, w k 0 ≤ 1 := fun k ↦ by
    rw [← hw₁ k]
    exact Finset.single_le_sum (fun i _ ↦ hw₀ k i) (Finset.mem_univ 0)
  have hB_sub : ∀ k,
      Metric.closedBall (hSeq k) (w k 0 * R) ⊆ epigraph Set.univ (convexEnvelope f₀) :=
    fun k u hu ↦ by
    have hw0_ne : w k 0 ≠ 0 := (hw0_pos k).ne'
    let u₁ : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) := h₁ k + (w k 0)⁻¹ • (u - hSeq k)
    have hu₁_ball : u₁ ∈ Metric.closedBall (h₁ k) R := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
      have hsub : u₁ - h₁ k = (w k 0)⁻¹ • (u - hSeq k) := add_sub_cancel_left _ _
      rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hw0_pos k).le)]
      exact (inv_mul_le_iff₀ (hw0_pos k)).mpr hu
    have hu₁_epi : u₁ ∈ epigraph Set.univ (convexEnvelope f₀) := hepi_sub (hh₁_sub k hu₁_ball)
    let q : Fin (n + 1) → WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) :=
      fun i ↦ if i = 0 then u₁ else graphPoint f₀ (z k i)
    have hq_mem : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))),
        q i ∈ epigraph Set.univ (convexEnvelope f₀) := fun i _ ↦ by
      simp only [q]
      split_ifs
      · exact hu₁_epi
      · exact hepi_sub (graphPoint_mem_epigraph trivial)
    have hu_eq : ∑ i, w k i • q i = u := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))]
      have herase : (∑ i ∈ Finset.univ.erase (0 : Fin (n + 1)), w k i • q i) = rest k :=
        Finset.sum_congr rfl fun i hi ↦ by simp [q, Finset.ne_of_mem_erase hi]
      rw [herase]
      simp only [q, ↓reduceIte, u₁, smul_add, smul_inv_smul₀ hw0_ne, hSeq]
      abel
    exact hu_eq ▸ hepi_conv.sum_mem (fun i _ ↦ hw₀ k i) (hw₁ k) hq_mem
  have haSeq_in_B : ∀ k, ‖aSeq k - hSeq k‖ ≤ w k 0 * R := fun k ↦ by
    have hdiff : aSeq k - hSeq k = w k 0 • (a₁ k - h₁ k) := by
      simp only [aSeq, hSeq, smul_sub]; abel
    have ha₁_norm : ‖a₁ k - h₁ k‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using ha₁_mem k
    rw [hdiff, norm_smul, Real.norm_of_nonneg (hw₀ k 0)]
    exact mul_le_mul_of_nonneg_left ha₁_norm (hw₀ k 0)
  have hpSeq_eq : ∀ k, pSeq k = ∑ i, w k i • graphPoint f₀ (z k i) := fun k ↦
    Finset.add_sum_erase Finset.univ (fun i ↦ w k i • graphPoint f₀ (z k i))
      (Finset.mem_univ (0 : Fin (n + 1)))
  have hpSeq_dist : ∀ k, ‖pSeq k - gy‖ ≤ 1 / (k + 1 : ℝ) := fun k ↦ by
    have hfst : (pSeq k).fst = y := by
      have hsum_fst : ∀ s : Finset (Fin (n + 1)),
          (∑ i ∈ s, w k i • graphPoint f₀ (z k i)).fst = ∑ i ∈ s, w k i • z k i := fun s ↦ by
        induction s using Finset.induction with
        | empty => rfl
        | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      rw [hpSeq_eq k, hsum_fst Finset.univ, hwy k]
    have hsnd : (pSeq k).snd = ∑ i, w k i * f₀ (z k i) := by
      have hsum_snd : ∀ s : Finset (Fin (n + 1)),
          (∑ i ∈ s, w k i • graphPoint f₀ (z k i)).snd = ∑ i ∈ s, w k i * f₀ (z k i) := fun s ↦ by
        induction s using Finset.induction with
        | empty => rfl
        | insert a s ha ih => simp [Finset.sum_insert ha, ih, smul_eq_mul]
      rw [hpSeq_eq k, hsum_snd Finset.univ]
    have hge : convexEnvelope f₀ y ≤ (pSeq k).snd :=
      hsnd ▸ (hwy k ▸ convexEnvelope_le_fin_sum hf₀_aff (hw₀ k) (hw₁ k))
    have hsub_nonneg : 0 ≤ (pSeq k).snd - convexEnvelope f₀ y := sub_nonneg.mpr hge
    have hnorm_eq : ‖pSeq k - gy‖ = (pSeq k).snd - convexEnvelope f₀ y := by
      rw [← sq_eq_sq₀ (norm_nonneg _) hsub_nonneg, WithLp.prod_norm_sq_eq_of_L2]
      simp [gy, hfst, Real.norm_eq_abs, sq_abs]
    rw [hnorm_eq, hsnd]
    linarith [hw_val_lt k]
  have haSeq_dist : ∀ k, ‖aSeq k - gy‖ ≤ ε + 1 / (k + 1 : ℝ) := fun k ↦ by
    have hap : aSeq k - pSeq k = w k 0 • (a₁ k - graphPoint f₀ (z k 0)) := by
      simp only [aSeq, pSeq, smul_sub]; abel
    have hap_le : ‖aSeq k - pSeq k‖ ≤ ε := by
      rw [hap, norm_smul, Real.norm_of_nonneg (hw₀ k 0)]
      exact (mul_le_mul_of_nonneg_left (ha₁_dist k) (hw₀ k 0)).trans
        (mul_le_of_le_one_left hε (hw0_le_one k))
    calc ‖aSeq k - gy‖ = ‖(aSeq k - pSeq k) + (pSeq k - gy)‖ := by abel_nf
      _ ≤ ‖aSeq k - pSeq k‖ + ‖pSeq k - gy‖ := norm_add_le _ _
      _ ≤ ε + 1 / (k + 1 : ℝ) := add_le_add hap_le (hpSeq_dist k)
  let Kset := Set.Icc (1 / (n + 1 : ℝ)) 1 ×ˢ
    (Metric.closedBall gy (R + ε + 1) ×ˢ Metric.closedBall gy (ε + 1))
  have hK_comp : IsCompact Kset :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hseq_in_K : ∀ k, (w k 0, hSeq k, aSeq k) ∈ Kset := fun k ↦ by
    have hk_le_one : 1 / (k + 1 : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    have ha_le : ‖aSeq k - gy‖ ≤ ε + 1 := (haSeq_dist k).trans (by linarith)
    have hha_le : ‖hSeq k - aSeq k‖ ≤ R := by
      rw [norm_sub_rev]
      exact (haSeq_in_B k).trans (mul_le_of_le_one_left hR (hw0_le_one k))
    have hh_le : ‖hSeq k - gy‖ ≤ R + ε + 1 := by
      calc ‖hSeq k - gy‖ = ‖(hSeq k - aSeq k) + (aSeq k - gy)‖ := by abel_nf
        _ ≤ ‖hSeq k - aSeq k‖ + ‖aSeq k - gy‖ := norm_add_le _ _
        _ ≤ R + (ε + 1) := add_le_add hha_le ha_le
        _ = R + ε + 1 := by ring
    exact ⟨⟨hw_0_ge k, hw0_le_one k⟩,
      by simpa [Metric.mem_closedBall, dist_eq_norm] using hh_le,
      by simpa [Metric.mem_closedBall, dist_eq_norm] using ha_le⟩
  obtain ⟨⟨lam, hLim, aLim⟩, ⟨hlam_mem, -⟩, φ, hφ_mono, hφ_tendsto⟩ :=
    hK_comp.tendsto_subseq hseq_in_K
  have hw_tendsto : Filter.Tendsto (fun k ↦ w (φ k) 0) Filter.atTop (nhds lam) :=
    (continuous_fst.tendsto _).comp hφ_tendsto
  have hh_tendsto : Filter.Tendsto (fun k ↦ hSeq (φ k)) Filter.atTop (nhds hLim) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hφ_tendsto
  have ha_tendsto : Filter.Tendsto (fun k ↦ aSeq (φ k)) Filter.atTop (nhds aLim) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hφ_tendsto
  have hlam_ge : 1 / (n + 1 : ℝ) ≤ lam := hlam_mem.1
  have hlam_pos : 0 < lam := (div_pos zero_lt_one hn_pos).trans_le hlam_ge
  have hepi_closed : IsClosed (epigraph Set.univ (convexEnvelope f₀)) :=
    isClosed_epigraph_convexEnvelope hf₀_aff
  have hBall_lim_sub :
      Metric.closedBall hLim (lam * R) ⊆ epigraph Set.univ (convexEnvelope f₀) := fun u hu ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    let uSeq : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) :=
      fun k ↦ hSeq (φ k) + (w (φ k) 0 / lam) • (u - hLim)
    have huSeq_mem : ∀ k, uSeq k ∈ epigraph Set.univ (convexEnvelope f₀) := fun k ↦ by
      refine hB_sub (φ k) ?_
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : uSeq k - hSeq (φ k) = (w (φ k) 0 / lam) • (u - hLim) :=
        add_sub_cancel_left _ _
      have hdiv_nonneg : 0 ≤ w (φ k) 0 / lam := div_nonneg (hw₀ (φ k) 0) hlam_pos.le
      rw [hsub, norm_smul, Real.norm_of_nonneg hdiv_nonneg]
      calc (w (φ k) 0 / lam) * ‖u - hLim‖
          ≤ (w (φ k) 0 / lam) * (lam * R) := mul_le_mul_of_nonneg_left hu hdiv_nonneg
        _ = w (φ k) 0 * R := by field_simp [hlam_pos.ne']
    have huSeq_tendsto : Filter.Tendsto uSeq Filter.atTop (nhds u) := by
      have hdiv_tendsto : Filter.Tendsto (fun k ↦ w (φ k) 0 / lam) Filter.atTop (nhds 1) := by
        simpa [div_self hlam_pos.ne'] using hw_tendsto.div_const lam
      have hlim := hh_tendsto.add (hdiv_tendsto.smul_const (u - hLim))
      simpa [uSeq] using hlim
    exact hepi_closed.mem_of_tendsto huSeq_tendsto (Filter.Eventually.of_forall huSeq_mem)
  have haLim_in_Ball : ‖aLim - hLim‖ ≤ lam * R :=
    le_of_tendsto_of_tendsto ((ha_tendsto.sub hh_tendsto).norm)
      (hw_tendsto.mul_const R) (Filter.Eventually.of_forall fun k ↦ haSeq_in_B (φ k))
  have haLim_dist : ‖aLim - gy‖ ≤ ε := by
    have hinv_tendsto : Filter.Tendsto (fun k ↦ 1 / ((φ k : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
    have hrhs_tendsto : Filter.Tendsto (fun k ↦ ε + 1 / ((φ k : ℝ) + 1)) Filter.atTop (nhds ε) :=
      by simpa using tendsto_const_nhds.add hinv_tendsto
    exact le_of_tendsto_of_tendsto ((ha_tendsto.sub tendsto_const_nhds).norm)
      hrhs_tendsto (Filter.Eventually.of_forall fun k ↦ haSeq_dist (φ k))
  let r₁ : ℝ := R / (n + 1 : ℝ)
  let r₂ : ℝ := lam * R
  have hr₁_pos : 0 < r₁ := div_pos hR_pos hn_pos
  have hr₁_le_r₂ : r₁ ≤ r₂ := by
    change R / (n + 1 : ℝ) ≤ lam * R
    rw [div_eq_inv_mul, ← one_div]
    exact mul_le_mul_of_nonneg_right hlam_ge hR
  have hr₂_pos : 0 < r₂ := hr₁_pos.trans_le hr₁_le_r₂
  let h' : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) := hLim + (1 - r₁ / r₂) • (aLim - hLim)
  have hsub_nonneg : 0 ≤ 1 - r₁ / r₂ := sub_nonneg.mpr ((div_le_one hr₂_pos).mpr hr₁_le_r₂)
  have hh'_sub_ball : Metric.closedBall h' r₁ ⊆ Metric.closedBall hLim r₂ := fun u hu ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
    have hu_eq : u - hLim = (u - h') + (1 - r₁ / r₂) • (aLim - hLim) := by simp only [h']; abel
    calc ‖u - hLim‖ ≤ ‖u - h'‖ + ‖(1 - r₁ / r₂) • (aLim - hLim)‖ := hu_eq ▸ norm_add_le _ _
      _ = ‖u - h'‖ + (1 - r₁ / r₂) * ‖aLim - hLim‖ := by
          rw [norm_smul, Real.norm_of_nonneg hsub_nonneg]
      _ ≤ r₁ + (1 - r₁ / r₂) * r₂ :=
          add_le_add hu (mul_le_mul_of_nonneg_left haLim_in_Ball hsub_nonneg)
      _ = r₂ := by field_simp [hr₂_pos.ne']; ring
  have haLim_in_h' : aLim ∈ Metric.closedBall h' r₁ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have ha_eq : aLim - h' = (r₁ / r₂) • (aLim - hLim) := by
      calc aLim - h' = (1 : ℝ) • (aLim - hLim) - (1 - r₁ / r₂) • (aLim - hLim) := by
            simp only [h', one_smul]; abel
        _ = (r₁ / r₂) • (aLim - hLim) := by rw [← sub_smul]; ring_nf
    have hdiv_nonneg : 0 ≤ r₁ / r₂ := div_nonneg hr₁_pos.le hr₂_pos.le
    calc ‖aLim - h'‖ = (r₁ / r₂) * ‖aLim - hLim‖ := by
          rw [ha_eq, norm_smul, Real.norm_of_nonneg hdiv_nonneg]
      _ ≤ (r₁ / r₂) * r₂ := mul_le_mul_of_nonneg_left haLim_in_Ball hdiv_nonneg
      _ = r₁ := div_mul_cancel₀ r₁ hr₂_pos.ne'
  refine ⟨h', hh'_sub_ball.trans hBall_lim_sub, ?_⟩
  calc Metric.infDist gy (Metric.closedBall h' r₁)
      ≤ dist gy aLim := Metric.infDist_le_dist_of_mem haLim_in_h'
    _ = ‖aLim - gy‖ := by rw [dist_comm, dist_eq_norm]
    _ ≤ ε := haLim_dist

/-- Concrete non-convex coercive witness on $\mathbb{R}^1$: the smooth double-well potential
$f(x) = (\|x\|^2 - 1)^2$ is continuous and coercive with $\mathrm{conv}(f)(0) = 0 < 1 = f(0)$. -/
theorem doubleWell_coercive_and_convexEnvelope_zero :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (‖x‖ ^ 2 - 1) ^ 2
    Continuous f ∧ IsCoercive f ∧ convexEnvelope f 0 = 0 ∧ f 0 = 1 := by
  intro f
  have hcont : Continuous f := by dsimp [f]; fun_prop
  have hcoer : IsCoercive f := by
    rw [isCoercive_iff_norm]
    intro A
    refine ⟨max |A| 0 + 2, by positivity, fun x hx ↦ ?_⟩
    have h1 : |A| + 2 ≤ ‖x‖ := by linarith [le_max_left |A| 0]
    have h2 : 0 ≤ |A| := abs_nonneg A
    have hA : A ≤ |A| := le_abs_self A
    have hsq : |A| + 2 ≤ ‖x‖ ^ 2 - 1 := by nlinarith
    dsimp [f]
    nlinarith
  have haff : HasAffineMinorant f := hcoer.hasAffineMinorant_of_continuous hcont
  have hge : 0 ≤ convexEnvelope f 0 :=
    le_convexEnvelope_of_convexOn (convexOn_const 0 convex_univ) (fun _ ↦ sq_nonneg _) 0
  have hle : convexEnvelope f 0 ≤ 0 := by
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let z : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun i ↦ if i = 0 then e₀ else -e₀
    have hw₀ : ∀ i, 0 ≤ w i := fun _ ↦ by norm_num [w]
    have hw₁ : ∑ i, w i = 1 := by simp [w]
    have hwz : ∑ i, w i • z i = 0 := by
      simp only [Fin.sum_univ_two, w, z, Fin.isValue, ↓reduceIte, one_ne_zero, smul_neg]
      abel
    have hval : ∑ i, w i * f (z i) = 0 := by
      simp [Fin.sum_univ_two, w, z, f, he₀]
    exact hwz ▸ hval ▸ convexEnvelope_le_fin_sum haff hw₀ hw₁
  exact ⟨hcont, hcoer, le_antisymm hle hge, by simp [f]⟩

end Papers.arxiv_2610_36238
