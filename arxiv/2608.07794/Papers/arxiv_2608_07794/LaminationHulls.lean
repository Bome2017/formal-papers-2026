module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Saugata Basu, Hamidreza Amini Khorasgani,
Hemanta K. Maji, and Hai H. Nguyen, "Solving polynomial inequalities over spaces of convex sets and
applications", arXiv:2608.07794 (v1), https://arxiv.org/abs/2608.07794v1. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Projection

import Mathlib.Data.Nat.Log

/-!
# Lamination Hulls, Direct-Sum Projections, and Truncated Lamination Iterates

This module formalizes the foundational $\Lambda$-lamination hull operators and direct-sum fiber
projections in `arXiv:2608.07794v1` (Section 1.8 and Subsection 3.1):

1. **$\Lambda$-lamination hulls**: the single-step lamination operator `Lamination.step`, its
   iterates `Lamination.iter`, and the lamination hull `Lamination.hull`, including monotonicity for
   $0 \in \Lambda$, closure under convex combinations whose pairwise differences lie in a subspace
   $H \subseteq \Lambda$, and the finite Carathéodory iteration bound when $\Lambda = V$.
2. **Direct-sum lamination decomposition**: `Lamination.Decomp` for
   $V = U \oplus \bigoplus_{i=1}^k W_i$ (together with the concrete coordinate instantiation
   `Lamination.Decomp.coord`), canonical projections `projW`, `projTotal`, `projU`, admissible
   directions `admissibleDirs`, fibers `fiberAt` / `fiberGrid`, the finite-dimensional truncated
   hull `tildeIter` / `tildeHull`, and its equality with `hull`
   (`Lamination.Decomp.tildeHull_eq_hull`).

## Main declarations

- `Lamination.step`, `Lamination.iter`, `Lamination.hull`,
  `Lamination.convexComb_mem_hull_of_sub_mem_submodule`,
  `Lamination.hull_univ_eq_convexHull`, `Lamination.iter_clog_univ_eq_convexHull`
- `Lamination.Decomp`, `Lamination.Decomp.coord`, `Lamination.Decomp.projW`,
  `Lamination.Decomp.projTotal`, `Lamination.Decomp.projU`,
  `Lamination.Decomp.admissibleDirs`, `Lamination.Decomp.fiberAt`,
  `Lamination.Decomp.fiberGrid`, `Lamination.Decomp.tildeStep`,
  `Lamination.Decomp.tildeIter`, `Lamination.Decomp.tildeHull`,
  `Lamination.Decomp.tildeHull_eq_hull`

## Source correspondence

- `arxiv-intro.tex` (`arXiv:2608.07794v1`):
  - `\label{def:G}`, `\label{eqn:G}`: `Lamination.step`, `Lamination.iter`, `Lamination.hull`.
  - `\label{rem:monotonicity}`: `Lamination.subset_step_of_zero_mem`,
    `Lamination.iter_le_succ_of_zero_mem`, `Lamination.iter_monotone_of_zero_mem`,
    `Lamination.convexComb_mem_hull_of_sub_mem_submodule`.
  - Unlabelled remark: `Lamination.hull_univ_eq_convexHull`,
    `Lamination.iter_clog_univ_eq_convexHull`.
- `arxiv-laminar.tex` (`arXiv:2608.07794v1`):
  - Subsection `\label{subsec:grid}`: `Lamination.Decomp`, `Lamination.Decomp.projW`,
    `Lamination.Decomp.projTotal`, `Lamination.Decomp.projU`,
    `Lamination.Decomp.admissibleDirs`.
  - `\label{not:fibers}`: `Lamination.Decomp.fiberAt`, `Lamination.Decomp.fiberGrid`.
  - `\label{def:T}`: `Lamination.Decomp.tildeStep`, `Lamination.Decomp.tildeIter`,
    `Lamination.Decomp.tildeHull`.
  - `\label{lem:S-T-same}`: `Lamination.Decomp.tildeHull_eq_hull`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_07794
open Set Finset

namespace Lamination

/-! ### 1. $\Lambda$-Lamination Hulls -/

section LaminationHull

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- One step of the $\Lambda$-lamination operator: $G_\Lambda(S)$ consists of strict convex
combinations $\alpha x + (1 - \alpha) y$ of pairs $x, y \in S$ satisfying $x - y \in \Lambda$. -/
def step (Λ S : Set V) : Set V :=
  {z | ∃ x ∈ S, ∃ y ∈ S, x - y ∈ Λ ∧ ∃ α : ℝ, 0 < α ∧ α < 1 ∧ α • x + (1 - α) • y = z}

/-- Definitional unfolding of `Lamination.step`. -/
theorem step_def (Λ S : Set V) :
    step Λ S =
      {z | ∃ x ∈ S, ∃ y ∈ S, x - y ∈ Λ ∧ ∃ α : ℝ, 0 < α ∧ α < 1 ∧ α • x + (1 - α) • y = z} :=
  rfl

/-- Membership characterization for `Lamination.step`. -/
@[simp, grind =]
theorem mem_step_iff {Λ S : Set V} {z : V} :
    z ∈ step Λ S ↔
      ∃ x ∈ S, ∃ y ∈ S, x - y ∈ Λ ∧ ∃ α : ℝ, 0 < α ∧ α < 1 ∧ α • x + (1 - α) • y = z :=
  Iff.rfl

/-- The lamination operator `Lamination.step` is monotone in the set argument. -/
theorem step_mono {Λ S T : Set V} (hST : S ⊆ T) : step Λ S ⊆ step Λ T := by
  rintro z ⟨x, hx, y, hy, hxy, α, hα0, hα1, rfl⟩
  exact ⟨x, hST hx, y, hST hy, hxy, α, hα0, hα1, rfl⟩

/-- The $t$-fold iterate $G_\Lambda^{(t)}(S)$ of the lamination operator `Lamination.step`. -/
def iter (Λ : Set V) : ℕ → Set V → Set V
  | 0, S => S
  | t + 1, S => step Λ (iter Λ t S)

/-- At step $0$, `Lamination.iter` returns the initial set $S$. -/
@[simp, grind =]
theorem iter_zero (Λ S : Set V) : iter Λ 0 S = S := rfl

/-- At step $t + 1$, `Lamination.iter` applies `Lamination.step` to the $t$-th iterate. -/
@[simp, grind =]
theorem iter_succ (Λ : Set V) (t : ℕ) (S : Set V) :
    iter Λ (t + 1) S = step Λ (iter Λ t S) := rfl

/-- Each iterate `Lamination.iter` is monotone in the initial set $S$. -/
theorem iter_mono_set (Λ : Set V) (t : ℕ) {S T : Set V} (hST : S ⊆ T) :
    iter Λ t S ⊆ iter Λ t T := by
  induction t with
  | zero => exact hST
  | succ t ih => exact step_mono ih

/-- The $\Lambda$-lamination hull
$G_\Lambda^{(\infty)}(S) = \bigcup_{t \in \mathbb{N}} G_\Lambda^{(t)}(S)$. -/
def hull (Λ S : Set V) : Set V :=
  ⋃ t : ℕ, iter Λ t S

/-- Definitional unfolding of `Lamination.hull`. -/
theorem hull_def (Λ S : Set V) : hull Λ S = ⋃ t : ℕ, iter Λ t S := rfl

/-- Membership characterization for `Lamination.hull`. -/
@[simp, grind =]
theorem mem_hull_iff {Λ S : Set V} {z : V} : z ∈ hull Λ S ↔ ∃ t : ℕ, z ∈ iter Λ t S :=
  mem_iUnion

/-- Every iterate $G_\Lambda^{(t)}(S)$ is contained in `Lamination.hull`. -/
theorem iter_subset_hull (Λ : Set V) (t : ℕ) (S : Set V) : iter Λ t S ⊆ hull Λ S :=
  subset_iUnion (fun k ↦ iter Λ k S) t

/-- The initial set $S$ is contained in `Lamination.hull`. -/
theorem subset_hull (Λ S : Set V) : S ⊆ hull Λ S :=
  iter_subset_hull Λ 0 S

/-- `Lamination.hull` is monotone in the initial set $S$. -/
theorem hull_mono {Λ S T : Set V} (hST : S ⊆ T) : hull Λ S ⊆ hull Λ T :=
  iUnion_mono fun t ↦ iter_mono_set Λ t hST

/-- When $0 \in \Lambda$, $S \subseteq G_\Lambda(S)$. -/
theorem subset_step_of_zero_mem {Λ S : Set V} (h0 : (0 : V) ∈ Λ) : S ⊆ step Λ S := by
  intro x hx
  refine ⟨x, hx, x, hx, ?_, 2⁻¹, by norm_num, by norm_num, ?_⟩
  · simpa using h0
  · rw [← add_smul]
    norm_num

/-- When $0 \in \Lambda$, $G_\Lambda^{(t)}(S) \subseteq G_\Lambda^{(t+1)}(S)$ for every $t$. -/
theorem iter_le_succ_of_zero_mem {Λ : Set V} (h0 : (0 : V) ∈ Λ) (t : ℕ) (S : Set V) :
    iter Λ t S ⊆ iter Λ (t + 1) S :=
  subset_step_of_zero_mem h0

/-- When $0 \in \Lambda$, the sequence $t \mapsto G_\Lambda^{(t)}(S)$ is monotone. -/
theorem iter_monotone_of_zero_mem {Λ : Set V} (h0 : (0 : V) ∈ Λ) (S : Set V) :
    Monotone (fun t ↦ iter Λ t S) :=
  monotone_nat_of_le_succ fun t ↦ iter_le_succ_of_zero_mem h0 t S

/-- When $0 \in \Lambda$, `Lamination.hull` is closed under `Lamination.step`. -/
theorem step_hull_subset_hull {Λ : Set V} (h0 : (0 : V) ∈ Λ) (S : Set V) :
    step Λ (hull Λ S) ⊆ hull Λ S := by
  rintro z ⟨x, hx, y, hy, hxy, α, hα0, hα1, rfl⟩
  rw [mem_hull_iff] at hx hy ⊢
  obtain ⟨tx, htx⟩ := hx
  obtain ⟨ty, hty⟩ := hy
  let t := max tx ty
  refine ⟨t + 1, x, iter_monotone_of_zero_mem h0 S (le_max_left tx ty) htx,
    y, iter_monotone_of_zero_mem h0 S (le_max_right tx ty) hty, hxy, α, hα0, hα1, rfl⟩

/-- Every $\Lambda$-lamination step remains inside the convex hull of the input set. -/
theorem step_subset_convexHull (Λ S : Set V) : step Λ S ⊆ convexHull ℝ S := by
  rintro z ⟨x, hx, y, hy, -, α, hα0, hα1, rfl⟩
  exact (convex_convexHull ℝ S) (subset_convexHull ℝ S hx) (subset_convexHull ℝ S hy)
    hα0.le (sub_nonneg.mpr hα1.le) (by ring)

/-- Every iterate $G_\Lambda^{(t)}(S)$ lies inside the convex hull of $S$. -/
theorem iter_subset_convexHull (Λ : Set V) (t : ℕ) (S : Set V) :
    iter Λ t S ⊆ convexHull ℝ S := by
  induction t with
  | zero => exact subset_convexHull ℝ S
  | succ t ih =>
    exact (step_subset_convexHull Λ _).trans (convexHull_min ih (convex_convexHull ℝ S))

/-- The $\Lambda$-lamination hull `Lamination.hull` is contained in the convex hull of $S$. -/
theorem hull_subset_convexHull (Λ S : Set V) : hull Λ S ⊆ convexHull ℝ S :=
  iUnion_subset fun t ↦ iter_subset_convexHull Λ t S

private lemma convexComb_mem_iter_of_sub_mem_submodule {Λ : Set V} {H : Submodule ℝ V}
    (hH : (H : Set V) ⊆ Λ) {S : Set V} {ι : Type*} :
    ∀ k : ℕ, ∀ (s : Finset ι) (v : ι → V) (w : ι → ℝ) (t : ℕ),
      s.Nonempty → s.card ≤ 2 ^ k →
      (∀ j ∈ s, v j ∈ iter Λ t S) →
      (∀ j ∈ s, ∀ l ∈ s, v j - v l ∈ H) →
      (∀ j ∈ s, 0 < w j) →
      ∑ j ∈ s, w j = 1 →
      ∑ j ∈ s, w j • v j ∈ iter Λ (t + k) S := by
  classical
  intro k
  induction k with
  | zero =>
    intro s v w t hs hcard hv _ _ hw1
    have hcard1 : s.card = 1 := le_antisymm (by simpa using hcard) hs.card_pos
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hcard1
    simp only [Finset.sum_singleton] at hw1 ⊢
    simpa [hw1] using hv j (Finset.mem_singleton_self j)
  | succ k ih =>
    intro s v w t hs hcard hv hdiff hwpos hw1
    have h0 : (0 : V) ∈ Λ := hH H.zero_mem
    by_cases hle : s.card ≤ 2 ^ k
    · exact iter_monotone_of_zero_mem h0 S (by omega) (ih s v w t hs hle hv hdiff hwpos hw1)
    · have hgt : 2 ^ k < s.card := Nat.lt_of_not_ge hle
      obtain ⟨s₁, hs₁_sub, hs₁_card⟩ := Finset.exists_subset_card_eq (Nat.le_of_lt hgt)
      let s₂ := s \ s₁
      have hdisj : Disjoint s₁ s₂ := Finset.disjoint_sdiff
      have hunion : s₁ ∪ s₂ = s := Finset.union_sdiff_of_subset hs₁_sub
      have hs₁_le : s₁.card ≤ 2 ^ k := hs₁_card.le
      have hs₂_le : s₂.card ≤ 2 ^ k := by
        dsimp [s₂]
        rw [Finset.card_sdiff_of_subset hs₁_sub, hs₁_card]
        have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
        omega
      have hs₁_ne : s₁.Nonempty := by
        by_contra h1
        rw [Finset.not_nonempty_iff_eq_empty] at h1
        rw [h1, Finset.empty_union] at hunion
        rw [← hunion] at hgt
        omega
      have hs₂_ne : s₂.Nonempty := by
        by_contra h2
        rw [Finset.not_nonempty_iff_eq_empty] at h2
        rw [h2, Finset.union_empty] at hunion
        rw [← hunion] at hgt
        omega
      have hs₂_sub : s₂ ⊆ s := hunion ▸ Finset.subset_union_right
      let α : ℝ := ∑ j ∈ s₁, w j
      let β : ℝ := ∑ j ∈ s₂, w j
      have hα_pos : 0 < α := Finset.sum_pos (fun j hj ↦ hwpos j (hs₁_sub hj)) hs₁_ne
      have hβ_pos : 0 < β := Finset.sum_pos (fun j hj ↦ hwpos j (hs₂_sub hj)) hs₂_ne
      have hαβ : α + β = 1 := by
        dsimp [α, β]
        rw [← Finset.sum_union hdisj, hunion, hw1]
      have hα_lt : α < 1 := by linarith
      let x : V := ∑ j ∈ s₁, (w j / α) • v j
      let y : V := ∑ j ∈ s₂, (w j / β) • v j
      have hx_mem : x ∈ iter Λ (t + k) S :=
        ih s₁ v (fun j ↦ w j / α) t hs₁_ne hs₁_le (fun j hj ↦ hv j (hs₁_sub hj))
          (fun j hj l hl ↦ hdiff j (hs₁_sub hj) l (hs₁_sub hl))
          (fun j hj ↦ div_pos (hwpos j (hs₁_sub hj)) hα_pos)
          (by simp_rw [div_eq_mul_inv, ← Finset.sum_mul]; exact mul_inv_cancel₀ hα_pos.ne')
      have hy_mem : y ∈ iter Λ (t + k) S :=
        ih s₂ v (fun j ↦ w j / β) t hs₂_ne hs₂_le (fun j hj ↦ hv j (hs₂_sub hj))
          (fun j hj l hl ↦ hdiff j (hs₂_sub hj) l (hs₂_sub hl))
          (fun j hj ↦ div_pos (hwpos j (hs₂_sub hj)) hβ_pos)
          (by simp_rw [div_eq_mul_inv, ← Finset.sum_mul]; exact mul_inv_cancel₀ hβ_pos.ne')
      have hxy_H : x - y ∈ H := by
        obtain ⟨j₀, hj₀⟩ := hs₂_ne
        have sub_mem_of : ∀ (r : Finset ι) (hrs : r ⊆ s) (c : ℝ) (hc : 0 < c)
            (hc1 : ∑ j ∈ r, w j = c), (∑ j ∈ r, (w j / c) • v j) - v j₀ ∈ H := by
          intro r hrs c hc hc1
          have h1 : ∑ j ∈ r, w j / c = 1 := by
            simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hc1]
            exact mul_inv_cancel₀ hc.ne'
          have hcalc : (∑ j ∈ r, (w j / c) • v j) - v j₀ =
              ∑ j ∈ r, (w j / c) • (v j - v j₀) := by
            calc (∑ j ∈ r, (w j / c) • v j) - v j₀
                = ∑ j ∈ r, (w j / c) • v j - (∑ j ∈ r, w j / c) • v j₀ := by rw [h1, one_smul]
              _ = ∑ j ∈ r, (w j / c) • (v j - v j₀) := by
                  rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_sub]
          rw [hcalc]
          exact H.sum_mem fun j hj ↦ H.smul_mem _ (hdiff j (hrs hj) j₀ (hs₂_sub hj₀))
        simpa [sub_sub_sub_cancel_right] using
          H.sub_mem (sub_mem_of s₁ hs₁_sub α hα_pos rfl) (sub_mem_of s₂ hs₂_sub β hβ_pos rfl)
      have hcombo : α • x + (1 - α) • y = ∑ j ∈ s, w j • v j := by
        have hx_eq : α • x = ∑ j ∈ s₁, w j • v j := by
          dsimp [x]
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_div_cancel₀ _ hα_pos.ne']
        have hy_eq : (1 - α) • y = ∑ j ∈ s₂, w j • v j := by
          have hβ_eq : 1 - α = β := by linarith
          dsimp [y]
          rw [hβ_eq, Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_div_cancel₀ _ hβ_pos.ne']
        rw [hx_eq, hy_eq, ← Finset.sum_union hdisj, hunion]
      rw [show t + (k + 1) = (t + k) + 1 by omega, iter_succ]
      exact ⟨x, hx_mem, y, hy_mem, hH hxy_H, α, hα_pos, hα_lt, hcombo⟩

/-- **Submodule convex-combination closure of `Lamination.hull`**: if $H \le V$ is a subspace
contained in $\Lambda$ and $v_j \in G_\Lambda^{(\infty)}(S)$ satisfy $v_j - v_l \in H$ for all
$j, l \in s$, then every convex combination $\sum_{j \in s} w_j v_j$ lies in
$G_\Lambda^{(\infty)}(S)$. -/
theorem convexComb_mem_hull_of_sub_mem_submodule {Λ : Set V} {H : Submodule ℝ V}
    (hH : (H : Set V) ⊆ Λ) {S : Set V} {ι : Type*} (s : Finset ι) (v : ι → V) (w : ι → ℝ)
    (hv : ∀ j ∈ s, v j ∈ hull Λ S)
    (hdiff : ∀ j ∈ s, ∀ l ∈ s, v j - v l ∈ H)
    (hw : ∀ j ∈ s, 0 ≤ w j) (hw1 : ∑ j ∈ s, w j = 1) :
    ∑ j ∈ s, w j • v j ∈ hull Λ S := by
  classical
  let s' := {j ∈ s | w j ≠ 0}
  have hs'_sub : s' ⊆ s := Finset.filter_subset _ s
  have hs'_ne : s'.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hzero : ∑ j ∈ s, w j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      by_contra hne
      have hmem : j ∈ s' := Finset.mem_filter.mpr ⟨hj, hne⟩
      rw [h] at hmem
      exact Finset.notMem_empty j hmem
    linarith
  have hwpos : ∀ j ∈ s', 0 < w j := fun j hj ↦
    (hw j (hs'_sub hj)).lt_of_ne' (Finset.mem_filter.mp hj).2
  have hw1' : ∑ j ∈ s', w j = 1 := by
    rw [← hw1]
    exact Finset.sum_filter_ne_zero s
  have hv_iter : ∀ j ∈ s', ∃ t : ℕ, v j ∈ iter Λ t S := fun j hj ↦
    mem_hull_iff.mp (hv j (hs'_sub hj))
  choose t ht using hv_iter
  let T : ℕ := s'.sup (fun j ↦ if hj : j ∈ s' then t j hj else 0)
  have h0 : (0 : V) ∈ Λ := hH H.zero_mem
  have hvT : ∀ j ∈ s', v j ∈ iter Λ T S := fun j hj ↦ by
    have hle : t j hj ≤ T := by
      have := Finset.le_sup (f := fun j ↦ if hj : j ∈ s' then t j hj else 0) hj
      simpa [hj] using this
    exact iter_monotone_of_zero_mem h0 S hle (ht j hj)
  have hmem := convexComb_mem_iter_of_sub_mem_submodule hH (Nat.clog 2 s'.card) s' v w T hs'_ne
    (Nat.le_pow_clog (by decide) s'.card) hvT
    (fun j hj l hl ↦ hdiff j (hs'_sub hj) l (hs'_sub hl)) hwpos hw1'
  have hsum_eq : ∑ j ∈ s, w j • v j = ∑ j ∈ s', w j • v j := by
    refine (Finset.sum_subset hs'_sub fun j hj hjn ↦ ?_).symm
    have hw0 : w j = 0 := by
      by_contra hne
      exact hjn (Finset.mem_filter.mpr ⟨hj, hne⟩)
    simp [hw0]
  rw [hsum_eq]
  exact iter_subset_hull Λ _ S hmem

/-- When $\Lambda = V$, the lamination hull coincides with the ordinary convex hull. -/
theorem hull_univ_eq_convexHull (S : Set V) : hull Set.univ S = convexHull ℝ S := by
  refine Subset.antisymm (hull_subset_convexHull Set.univ S) ?_
  intro x hx
  obtain ⟨ι, _, z, w, hz, -, hwpos, hw1, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hx
  exact convexComb_mem_hull_of_sub_mem_submodule (H := ⊤) (fun _ _ ↦ trivial)
    Finset.univ z w (fun j _ ↦ subset_hull Set.univ S (hz (mem_range_self j)))
    (fun _ _ _ _ ↦ trivial) (fun j _ ↦ (hwpos j).le) hw1

/-- When $\Lambda = V$ and $V$ is finite-dimensional, for every subset $S \subseteq V$ with
$r = \dim_{\mathbb{R}} \mathrm{vectorSpan}_{\mathbb{R}}(S)$ (equal to $\dim \mathrm{aff}(S)$ when
$S$ is nonempty), $G_V^{(\lceil \log_2(r + 1) \rceil)}(S) = \mathrm{conv}(S)$. -/
theorem iter_clog_univ_eq_convexHull [FiniteDimensional ℝ V] (S : Set V) :
    iter Set.univ (Nat.clog 2 (Module.finrank ℝ (vectorSpan ℝ S) + 1)) S = convexHull ℝ S := by
  refine Subset.antisymm (iter_subset_convexHull Set.univ _ S) ?_
  intro x hx
  obtain ⟨ι, _, z, w, hz, hz_aff, hwpos, hw1, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hw1
  have hcard : Fintype.card ι ≤ Module.finrank ℝ (vectorSpan ℝ S) + 1 := by
    have h1 := hz_aff.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤
        Module.finrank ℝ (vectorSpan ℝ S) :=
      Submodule.finrank_mono (vectorSpan_mono ℝ hz)
    omega
  have hpow : Fintype.card ι ≤ 2 ^ Nat.clog 2 (Module.finrank ℝ (vectorSpan ℝ S) + 1) :=
    hcard.trans (Nat.le_pow_clog (by decide) _)
  simpa using convexComb_mem_iter_of_sub_mem_submodule (Λ := (Set.univ : Set V)) (H := ⊤)
    (fun _ _ ↦ trivial) (Nat.clog 2 (Module.finrank ℝ (vectorSpan ℝ S) + 1))
    Finset.univ z w 0 hne hpow (fun j _ ↦ hz (mem_range_self j))
    (fun _ _ _ _ ↦ trivial) (fun j _ ↦ hwpos j) hw1

end LaminationHull

/-! ### 2. Direct-Sum Lamination Decomposition, Projections, Fibers, and $\widetilde{G}_\Lambda$ -/

section DirectSumDecomposition

/-- A direct-sum lamination decomposition $V = U \oplus \bigoplus_{i=1}^k W_i$ of a real vector
space $V$. -/
@[ext]
structure Decomp (V : Type*) [AddCommGroup V] [Module ℝ V] (k : ℕ) where
  /-- The complementary subspace $U$. -/
  U : Submodule ℝ V
  /-- The $k$ independent coordinate subspaces $W_1, \dots, W_k$. -/
  W : Fin k → Submodule ℝ V
  /-- $U$ and $W = \bigoplus_{i=1}^k W_i$ are complementary in $V$. -/
  isCompl_U_iSup : IsCompl U (⨆ i, W i)
  /-- The subspaces $W_1, \dots, W_k$ are independent. -/
  indep_W : iSupIndep W

/-- Concrete coordinate decomposition of $\mathbb{R}^{m + k} = U \oplus \bigoplus_{i=1}^k W_i$,
where $U$ is supported on the first $m$ coordinates and $W_i$ is the line spanned by the
$(m + i)$-th standard basis vector. -/
def Decomp.coord (m k : ℕ) : Decomp (Fin (m + k) → ℝ) k where
  U := Submodule.span ℝ (Set.range fun j : Fin m ↦ Pi.single (Fin.castAdd k j) (1 : ℝ))
  W i := Submodule.span ℝ {Pi.single (Fin.natAdd m i) (1 : ℝ)}
  isCompl_U_iSup := by
    have hU_mem : ∀ v : Fin (m + k) → ℝ,
        v ∈ Submodule.span ℝ (Set.range fun j : Fin m ↦ Pi.single (Fin.castAdd k j) (1 : ℝ)) ↔
          ∀ i : Fin k, v (Fin.natAdd m i) = 0 := by
      intro v
      constructor
      · intro hv i
        induction hv using Submodule.span_induction with
        | mem _ h =>
          obtain ⟨j, rfl⟩ := h
          have hne : Fin.natAdd m i ≠ Fin.castAdd k j := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          simp [hne]
        | zero => simp
        | add _ _ _ _ ha hb => simp [ha, hb]
        | smul _ _ _ ha => simp [ha]
      · intro hv
        have hdecomp : v =
            ∑ j : Fin m, v (Fin.castAdd k j) • Pi.single (Fin.castAdd k j) (1 : ℝ) := by
          ext r
          by_cases hr : r.1 < m
          · let j₀ : Fin m := ⟨r.1, hr⟩
            have hr_eq : r = Fin.castAdd k j₀ := Fin.ext rfl
            rw [hr_eq, Finset.sum_apply, Finset.sum_eq_single j₀]
            · simp
            · intro j _ hj
              have hne : Fin.castAdd k j₀ ≠ Fin.castAdd k j := fun h ↦
                hj (Fin.ext (Fin.val_eq_of_eq h).symm)
              simp [hne]
            · simp
          · let i₀ : Fin k := ⟨r.1 - m, by omega⟩
            have hr_eq : r = Fin.natAdd m i₀ := Fin.ext (by dsimp [i₀]; omega)
            rw [hr_eq, hv i₀, Finset.sum_apply]
            refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
            have hne : Fin.natAdd m i₀ ≠ Fin.castAdd k j := fun h ↦ by
              have := congrArg Fin.val h; simp at this; omega
            simp [hne]
        rw [hdecomp]
        exact Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
    have hW_mem : ∀ v : Fin (m + k) → ℝ,
        v ∈ (⨆ i : Fin k, Submodule.span ℝ {Pi.single (Fin.natAdd m i) (1 : ℝ)}) ↔
          ∀ j : Fin m, v (Fin.castAdd k j) = 0 := by
      intro v
      constructor
      · intro hv j
        have hsub : (⨆ i : Fin k, Submodule.span ℝ {Pi.single (Fin.natAdd m i) (1 : ℝ)}) ≤
            LinearMap.ker (LinearMap.proj (Fin.castAdd k j) : (Fin (m + k) → ℝ) →ₗ[ℝ] ℝ) := by
          refine iSup_le fun i ↦ ?_
          rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, LinearMap.proj_apply]
          have hne : Fin.castAdd k j ≠ Fin.natAdd m i := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          exact Pi.single_eq_of_ne hne 1
        exact hsub hv
      · intro hv
        have hdecomp : v =
            ∑ i : Fin k, v (Fin.natAdd m i) • Pi.single (Fin.natAdd m i) (1 : ℝ) := by
          ext r
          by_cases hr : r.1 < m
          · let j₀ : Fin m := ⟨r.1, hr⟩
            have hr_eq : r = Fin.castAdd k j₀ := Fin.ext rfl
            rw [hr_eq, hv j₀, Finset.sum_apply]
            refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
            have hne : Fin.castAdd k j₀ ≠ Fin.natAdd m i := fun h ↦ by
              have := congrArg Fin.val h; simp at this; omega
            simp [hne]
          · let i₀ : Fin k := ⟨r.1 - m, by omega⟩
            have hr_eq : r = Fin.natAdd m i₀ := Fin.ext (by dsimp [i₀]; omega)
            rw [hr_eq, Finset.sum_apply, Finset.sum_eq_single i₀]
            · simp
            · intro i _ hi
              have hne : Fin.natAdd m i₀ ≠ Fin.natAdd m i := fun h ↦ by
                have hv_eq := congrArg Fin.val h
                simp only [Fin.val_natAdd, Nat.add_left_cancel_iff] at hv_eq
                exact hi (Fin.ext hv_eq.symm)
              simp [hne]
            · simp
        rw [hdecomp]
        refine Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i ?_
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    refine IsCompl.of_eq ?_ ?_
    · rw [eq_bot_iff]
      rintro v ⟨hvU, hvW⟩
      rw [Submodule.mem_bot]
      ext r
      by_cases hr : r.1 < m
      · exact (hW_mem v).mp hvW ⟨r.1, hr⟩
      · have hr_eq : r = Fin.natAdd m ⟨r.1 - m, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hr_eq]
        exact (hU_mem v).mp hvU ⟨r.1 - m, by omega⟩
    · rw [eq_top_iff]
      intro v _
      let vU : Fin (m + k) → ℝ := fun r ↦ if r.1 < m then v r else 0
      let vW : Fin (m + k) → ℝ := fun r ↦ if r.1 < m then 0 else v r
      have hvU : vU ∈ Submodule.span ℝ
          (Set.range fun j : Fin m ↦ Pi.single (Fin.castAdd k j) (1 : ℝ)) := by
        rw [hU_mem]
        intro i
        dsimp [vU]
        split_ifs with h
        · omega
        · rfl
      have hvW : vW ∈ ⨆ i : Fin k, Submodule.span ℝ {Pi.single (Fin.natAdd m i) (1 : ℝ)} := by
        rw [hW_mem]
        intro j
        dsimp [vW]
        split_ifs with h
        · rfl
        · omega
      have hsum : vU + vW = v := by
        ext r
        dsimp [vU, vW]
        split_ifs <;> ring
      rw [← hsum]
      exact Submodule.add_mem_sup hvU hvW
  indep_W := by
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv hsum i hi
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hv i hi)
    have hval := congrArg (fun f : Fin (m + k) → ℝ ↦ f (Fin.natAdd m i)) hsum
    rw [Finset.sum_apply, Finset.sum_eq_single i] at hval
    · simp only [Pi.zero_apply] at hval
      rw [← hc, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hval
      rw [← hc, hval, zero_smul]
    · intro j hj hji
      obtain ⟨cj, hcj⟩ := Submodule.mem_span_singleton.mp (hv j hj)
      have hne : Fin.natAdd m i ≠ Fin.natAdd m j := fun h ↦ by
        have hv_eq := congrArg Fin.val h
        simp only [Fin.val_natAdd, Nat.add_left_cancel_iff] at hv_eq
        exact hji (Fin.ext hv_eq.symm)
      rw [← hcj, Pi.smul_apply, Pi.single_eq_of_ne hne, smul_zero]
    · intro hni
      exact (hni hi).elim

@[simp]
theorem Decomp.coord_U (m k : ℕ) :
    (Decomp.coord m k).U =
      Submodule.span ℝ (Set.range fun j : Fin m ↦ Pi.single (Fin.castAdd k j) (1 : ℝ)) := rfl

@[simp]
theorem Decomp.coord_W (m k : ℕ) (i : Fin k) :
    (Decomp.coord m k).W i = Submodule.span ℝ {Pi.single (Fin.natAdd m i) (1 : ℝ)} := rfl

namespace Decomp

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}

/-- Internal direct-sum equivalence $\bigoplus_{i=1}^k W_i \simeq \bigvee_{i=1}^k W_i$. -/
noncomputable def directSumWEquiv (D : Decomp V k) :
    (Π₀ i : Fin k, ((D.W i).comap (⨆ j, D.W j).subtype)) ≃ₗ[ℝ]
      (⨆ i, D.W i : Submodule ℝ V) := by
  let B : Fin k → Submodule ℝ (⨆ j, D.W j : Submodule ℝ V) :=
    fun i ↦ (D.W i).comap (⨆ j, D.W j).subtype
  have hSup : (⨆ i : Fin k, B i) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    refine Submodule.iSup_induction' D.W
      (motive := fun y hy ↦ (⟨y, hy⟩ : (⨆ j, D.W j : Submodule ℝ V)) ∈ ⨆ i, B i)
      (fun i y hy ↦ Submodule.mem_iSup_of_mem i (by simpa [B] using hy))
      (Submodule.zero_mem _)
      (fun _ _ _ _ hx' hy' ↦ Submodule.add_mem _ hx' hy')
      hx
  have hInd : iSupIndep B := by
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv hsum i hi
    have hsumV : ∑ j ∈ s, (v j : V) = 0 := by
      have h1 := congrArg Subtype.val hsum
      simpa using h1
    have hind := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero D.W).mp D.indep_W
      s (fun j ↦ (v j : V)) (fun j hj ↦ hv j hj) hsumV i hi
    exact Subtype.ext hind
  exact hInd.linearEquiv hSup

private lemma directSumWEquiv_single (D : Decomp V k) (i : Fin k)
    (x : (D.W i).comap (⨆ j, D.W j).subtype) :
    ((D.directSumWEquiv (DFinsupp.single i x) : (⨆ j, D.W j : Submodule ℝ V)) : V) =
      (x.1 : V) := by
  classical
  dsimp [directSumWEquiv]
  simp only [iSupIndep.linearEquiv_apply, DFinsupp.sumAddHom_single,
    LinearMap.toAddMonoidHom_coe, Submodule.coe_subtype]

/-- The canonical projection $\pi_i : V \to V$ onto $W_i$ along
$U \oplus \bigoplus_{j \ne i} W_j$. -/
noncomputable def projW (D : Decomp V k) (i : Fin k) : V →ₗ[ℝ] V :=
  let projTotalSub : V →ₗ[ℝ] (⨆ j, D.W j : Submodule ℝ V) :=
    (LinearMap.snd ℝ D.U (⨆ j, D.W j : Submodule ℝ V)).comp
      (Submodule.prodEquivOfIsCompl D.U (⨆ j, D.W j) D.isCompl_U_iSup).symm.toLinearMap
  let compI : (⨆ j, D.W j : Submodule ℝ V) →ₗ[ℝ] (D.W i).comap (⨆ j, D.W j).subtype :=
    { toFun := fun w ↦ (D.directSumWEquiv.symm w) i
      map_add' := fun w₁ w₂ ↦ by simp
      map_smul' := fun r w ↦ by simp }
  (⨆ j, D.W j).subtype.comp (((D.W i).comap (⨆ j, D.W j).subtype).subtype.comp
    (compI.comp projTotalSub))

variable (D : Decomp V k)

/-- The total projection $\pi = \sum_{i=1}^k \pi_i : V \to V$ onto $W = \bigoplus_{i=1}^k W_i$
along $U$. -/
noncomputable def projTotal : V →ₗ[ℝ] V :=
  ∑ i : Fin k, D.projW i

/-- Definitional unfolding of `Lamination.Decomp.projTotal`. -/
theorem projTotal_def : D.projTotal = ∑ i : Fin k, D.projW i := rfl

/-- Evaluation of `Lamination.Decomp.projTotal` as the sum of coordinate projections. -/
theorem projTotal_apply (x : V) : D.projTotal x = ∑ i : Fin k, D.projW i x :=
  LinearMap.sum_apply _ _ x

/-- The complementary projection $\mathrm{id} - \pi : V \to V$ onto $U$ along $W$. -/
noncomputable def projU : V →ₗ[ℝ] V :=
  LinearMap.id - D.projTotal

/-- Definitional unfolding of `Lamination.Decomp.projU`. -/
theorem projU_def : D.projU = LinearMap.id - D.projTotal := rfl

/-- Evaluation of `Lamination.Decomp.projU`. -/
theorem projU_apply (x : V) : D.projU x = x - D.projTotal x := rfl

/-- Every value of `projW` lies in the subspace $W_i$. -/
theorem projW_mem_W (i : Fin k) (x : V) : D.projW i x ∈ D.W i :=
  ((D.directSumWEquiv.symm ((Submodule.prodEquivOfIsCompl D.U (⨆ j, D.W j)
    D.isCompl_U_iSup).symm x).2) i).2

/-- On elements of $W_i$, `projW i` acts as the identity. -/
@[simp]
theorem projW_of_mem_W {i : Fin k} {x : V} (hx : x ∈ D.W i) : D.projW i x = x := by
  have hx_sup : x ∈ ⨆ j, D.W j := Submodule.mem_iSup_of_mem i hx
  let xW : (⨆ j, D.W j : Submodule ℝ V) := ⟨x, hx_sup⟩
  have hsplit : (Submodule.prodEquivOfIsCompl D.U (⨆ j, D.W j) D.isCompl_U_iSup).symm x =
      ((0 : D.U), xW) :=
    Submodule.prodEquivOfIsCompl_symm_apply_right (p := D.U) (q := ⨆ j, D.W j)
      D.isCompl_U_iSup xW
  let xWi : (D.W i).comap (⨆ l, D.W l).subtype := ⟨xW, by simpa using hx⟩
  have hdir : D.directSumWEquiv (DFinsupp.single i xWi) = xW :=
    Subtype.ext (D.directSumWEquiv_single i xWi)
  have hsymm : D.directSumWEquiv.symm xW = DFinsupp.single i xWi :=
    D.directSumWEquiv.symm_apply_eq.mpr hdir.symm
  change (((D.directSumWEquiv.symm ((Submodule.prodEquivOfIsCompl D.U (⨆ j, D.W j)
    D.isCompl_U_iSup).symm x).2) i : (⨆ j, D.W j : Submodule ℝ V)) : V) = x
  rw [hsplit]
  dsimp only
  rw [hsymm, DFinsupp.single_eq_same]

/-- On elements of $W_j$ for $j \ne i$, `projW i` vanishes. -/
theorem projW_of_mem_W_ne {i j : Fin k} (hij : j ≠ i) {x : V} (hx : x ∈ D.W j) :
    D.projW i x = 0 := by
  have hx_sup : x ∈ ⨆ l, D.W l := Submodule.mem_iSup_of_mem j hx
  let xW : (⨆ l, D.W l : Submodule ℝ V) := ⟨x, hx_sup⟩
  have hsplit : (Submodule.prodEquivOfIsCompl D.U (⨆ l, D.W l) D.isCompl_U_iSup).symm x =
      ((0 : D.U), xW) :=
    Submodule.prodEquivOfIsCompl_symm_apply_right (p := D.U) (q := ⨆ l, D.W l)
      D.isCompl_U_iSup xW
  let xWj : (D.W j).comap (⨆ l, D.W l).subtype := ⟨xW, by simpa using hx⟩
  have hdir : D.directSumWEquiv (DFinsupp.single j xWj) = xW :=
    Subtype.ext (D.directSumWEquiv_single j xWj)
  have hsymm : D.directSumWEquiv.symm xW = DFinsupp.single j xWj :=
    D.directSumWEquiv.symm_apply_eq.mpr hdir.symm
  change (((D.directSumWEquiv.symm ((Submodule.prodEquivOfIsCompl D.U (⨆ l, D.W l)
    D.isCompl_U_iSup).symm x).2) i : (⨆ l, D.W l : Submodule ℝ V)) : V) = 0
  rw [hsplit]
  dsimp only
  rw [hsymm, DFinsupp.single_eq_of_ne hij.symm]
  rfl

/-- On elements of $U$, every `projW i` vanishes. -/
@[simp]
theorem projW_of_mem_U (i : Fin k) {x : V} (hx : x ∈ D.U) : D.projW i x = 0 := by
  let xU : D.U := ⟨x, hx⟩
  have hsplit : (Submodule.prodEquivOfIsCompl D.U (⨆ j, D.W j) D.isCompl_U_iSup).symm x =
      (xU, (0 : (⨆ j, D.W j : Submodule ℝ V))) :=
    Submodule.prodEquivOfIsCompl_symm_apply_left (p := D.U) (q := ⨆ j, D.W j)
      D.isCompl_U_iSup xU
  change (((D.directSumWEquiv.symm ((Submodule.prodEquivOfIsCompl D.U (⨆ j, D.W j)
    D.isCompl_U_iSup).symm x).2) i : (⨆ j, D.W j : Submodule ℝ V)) : V) = 0
  rw [hsplit]
  simp

/-- Every `projW i` is idempotent. -/
@[simp, grind =]
theorem projW_idem (i : Fin k) (x : V) : D.projW i (D.projW i x) = D.projW i x :=
  D.projW_of_mem_W (D.projW_mem_W i x)

/-- Distinct coordinate projections compose to $0$. -/
@[simp, grind =]
theorem projW_comp_ne {i j : Fin k} (hij : i ≠ j) (x : V) :
    D.projW i (D.projW j x) = 0 :=
  D.projW_of_mem_W_ne hij.symm (D.projW_mem_W j x)

/-- Every value of `projTotal` lies in $W = \bigoplus_{i=1}^k W_i$. -/
theorem projTotal_mem_W (x : V) : D.projTotal x ∈ ⨆ i, D.W i := by
  rw [projTotal, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i (D.projW_mem_W i x)

/-- `projW i` commutes with `projTotal` (projects out the $i$-th summand). -/
@[simp, grind =]
theorem projW_projTotal (i : Fin k) (x : V) : D.projW i (D.projTotal x) = D.projW i x := by
  rw [projTotal, LinearMap.sum_apply, map_sum, Finset.sum_eq_single i]
  · exact D.projW_idem i x
  · intro j _ hji
    exact D.projW_comp_ne hji.symm x
  · intro hni
    exact (hni (Finset.mem_univ i)).elim

/-- On elements of $W = \bigoplus_{i=1}^k W_i$, `projTotal` acts as the identity. -/
@[simp]
theorem projTotal_of_mem_W {x : V} (hx : x ∈ ⨆ i, D.W i) : D.projTotal x = x := by
  refine Submodule.iSup_induction D.W (motive := fun y ↦ D.projTotal y = y) hx
    (fun i y hy ↦ ?_) (by simp) (fun _ _ hx' hy' ↦ by rw [map_add, hx', hy'])
  rw [projTotal, LinearMap.sum_apply, Finset.sum_eq_single i]
  · exact D.projW_of_mem_W hy
  · intro j _ hji
    exact D.projW_of_mem_W_ne hji.symm hy
  · intro hni
    exact (hni (Finset.mem_univ i)).elim

/-- On elements of $U$, `projTotal` vanishes. -/
@[simp]
theorem projTotal_of_mem_U {x : V} (hx : x ∈ D.U) : D.projTotal x = 0 := by
  rw [projTotal, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun i _ ↦ D.projW_of_mem_U i hx

/-- For every $x \in V$, $x - \pi(x) \in U$. -/
theorem sub_projTotal_mem_U (x : V) : x - D.projTotal x ∈ D.U := by
  have hmem : x ∈ D.U ⊔ ⨆ i, D.W i := by
    rw [D.isCompl_U_iSup.sup_eq_top]
    trivial
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hmem
  rw [map_add, D.projTotal_of_mem_U hu, D.projTotal_of_mem_W hw, zero_add]
  simpa using hu

/-- `projU x` always lies in $U$. -/
theorem projU_mem_U (x : V) : D.projU x ∈ D.U :=
  D.sub_projTotal_mem_U x

/-- On elements of $U$, `projU` acts as the identity. -/
@[simp]
theorem projU_of_mem_U {x : V} (hx : x ∈ D.U) : D.projU x = x := by
  simp [projU, D.projTotal_of_mem_U hx]

/-- On elements of $W = \bigoplus_{i=1}^k W_i$, `projU` vanishes. -/
@[simp]
theorem projU_of_mem_W {x : V} (hx : x ∈ ⨆ i, D.W i) : D.projU x = 0 := by
  simp [projU, D.projTotal_of_mem_W hx]

/-- Two points $x, y \in V$ have the same total $W$-projection iff $x - y \in U$. -/
theorem sub_mem_U_iff (x y : V) : x - y ∈ D.U ↔ D.projTotal x = D.projTotal y := by
  constructor
  · intro h
    have h0 := D.projTotal_of_mem_U h
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  · intro h
    have hu := D.sub_projTotal_mem_U (x - y)
    have h0 : D.projTotal (x - y) = 0 := by
      rw [map_sub, h, sub_self]
    simpa [h0] using hu

/-- `x - y ∈ U ⊔ W i` if and only if `x` and `y` have the same `projW j` for all `j ≠ i`. -/
theorem sub_mem_U_sup_W_iff (i : Fin k) (x y : V) :
    x - y ∈ (D.U ⊔ D.W i : Submodule ℝ V) ↔ ∀ j ≠ i, D.projW j x = D.projW j y := by
  constructor
  · intro h j hj
    obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp h
    have h0 : D.projW j (x - y) = 0 := by
      rw [← huw, map_add, D.projW_of_mem_U j hu, D.projW_of_mem_W_ne hj.symm hw, add_zero]
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  · intro h
    have hsum : x - y =
        (x - y - D.projTotal (x - y)) + ∑ j : Fin k, D.projW j (x - y) := by
      simp [projTotal]
    have hproj : ∑ j : Fin k, D.projW j (x - y) = D.projW i (x - y) := by
      refine Finset.sum_eq_single i (fun j _ hj ↦ ?_) (fun hni ↦ (hni (Finset.mem_univ i)).elim)
      rw [map_sub, h j hj, sub_self]
    rw [hsum, hproj]
    exact Submodule.add_mem_sup (D.sub_projTotal_mem_U (x - y)) (D.projW_mem_W i (x - y))

/-- Two points $x, y \in W$ coincide if and only if all of their `projW i` projections agree. -/
theorem eq_of_projW_eq_of_mem_W {x y : V} (hx : x ∈ ⨆ i, D.W i) (hy : y ∈ ⨆ i, D.W i)
    (h : ∀ i, D.projW i x = D.projW i y) : x = y := by
  rw [← D.projTotal_of_mem_W hx, ← D.projTotal_of_mem_W hy]
  simp only [projTotal, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ h i

/-- The admissible direction set $\Lambda = \bigcup_{i=1}^k (U + W_i)$ associated to a
decomposition `Lamination.Decomp`. -/
def admissibleDirs : Set V :=
  ⋃ i : Fin k, ((D.U ⊔ D.W i : Submodule ℝ V) : Set V)

/-- Definitional unfolding of `Lamination.Decomp.admissibleDirs`. -/
theorem admissibleDirs_def :
    D.admissibleDirs = ⋃ i : Fin k, ((D.U ⊔ D.W i : Submodule ℝ V) : Set V) := rfl

/-- Membership characterization for `Lamination.Decomp.admissibleDirs`. -/
@[simp, grind =]
theorem mem_admissibleDirs_iff {x : V} :
    x ∈ D.admissibleDirs ↔ ∃ i : Fin k, x ∈ (D.U ⊔ D.W i : Submodule ℝ V) :=
  mem_iUnion

/-- `admissibleDirs` expressed using pointwise set addition
$(U : \mathrm{Set}\,V) + (W_i : \mathrm{Set}\,V)$. -/
theorem admissibleDirs_eq_iUnion_add :
    D.admissibleDirs = ⋃ i : Fin k, {z | ∃ u ∈ D.U, ∃ w ∈ D.W i, u + w = z} := by
  ext x
  simp only [admissibleDirs, mem_iUnion, SetLike.mem_coe, Submodule.mem_sup, Set.mem_ofPred_eq]

/-- When $0 < k$, $0$ belongs to `admissibleDirs`. -/
theorem zero_mem_admissibleDirs (hk : 0 < k) : (0 : V) ∈ D.admissibleDirs := by
  rw [mem_admissibleDirs_iff]
  exact ⟨⟨0, hk⟩, Submodule.zero_mem _⟩

/-- When $0 < k$, the subspace $U$ is contained in `admissibleDirs`. -/
theorem U_subset_admissibleDirs (hk : 0 < k) : (D.U : Set V) ⊆ D.admissibleDirs := by
  intro u hu
  rw [mem_admissibleDirs_iff]
  exact ⟨⟨0, hk⟩, Submodule.mem_sup_left hu⟩

/-- The fiber $S_w = \pi^{-1}(w) \cap S$ over a point $w \in V$. -/
noncomputable def fiberAt (S : Set V) (w : V) : Set V :=
  D.projTotal ⁻¹' {w} ∩ S

/-- Definitional unfolding of `Lamination.Decomp.fiberAt`. -/
theorem fiberAt_def (S : Set V) (w : V) :
    D.fiberAt S w = D.projTotal ⁻¹' {w} ∩ S := rfl

/-- Membership characterization for `Lamination.Decomp.fiberAt`. -/
@[simp, grind =]
theorem mem_fiberAt_iff {S : Set V} {w v : V} :
    v ∈ D.fiberAt S w ↔ D.projTotal v = w ∧ v ∈ S :=
  Iff.rfl

/-- The union of fibers $S_{\mathcal{G}} = S \cap \pi^{-1}(\mathcal{G})$ over a subset
$\mathcal{G} \subseteq V$. -/
noncomputable def fiberGrid (S G : Set V) : Set V :=
  S ∩ D.projTotal ⁻¹' G

/-- Definitional unfolding of `Lamination.Decomp.fiberGrid`. -/
theorem fiberGrid_def (S G : Set V) : D.fiberGrid S G = S ∩ D.projTotal ⁻¹' G := rfl

/-- Membership characterization for `Lamination.Decomp.fiberGrid`. -/
@[simp, grind =]
theorem mem_fiberGrid_iff {S G : Set V} {v : V} :
    v ∈ D.fiberGrid S G ↔ v ∈ S ∧ D.projTotal v ∈ G :=
  Iff.rfl

section TildeHull

/-- Single step of the finite-dimensional truncated lamination operator $\widetilde{G}_\Lambda$. -/
noncomputable def tildeStep [FiniteDimensional ℝ V] (S : Set V) : Set V :=
  {z | ∃ (i : Fin k) (p : ℕ) (v : Fin p → V) (l : Fin p → ℝ),
    1 ≤ p ∧ p ≤ Fintype.card (Module.Free.ChooseBasisIndex ℝ D.U) +
      Fintype.card (Module.Free.ChooseBasisIndex ℝ (D.W i)) + 1 ∧
    (∀ r, 0 < l r) ∧ ∑ r, l r = 1 ∧ (∀ r, v r ∈ S) ∧
    (∀ h ≠ i, ∀ r s, D.projW h (v r) = D.projW h (v s)) ∧
    ∑ r, l r • v r = z}

variable [FiniteDimensional ℝ V]

/-- Membership characterization for `Lamination.Decomp.tildeStep`. -/
@[simp, grind =]
theorem mem_tildeStep_iff {S : Set V} {z : V} :
    z ∈ D.tildeStep S ↔ ∃ (i : Fin k) (p : ℕ) (v : Fin p → V) (l : Fin p → ℝ),
      1 ≤ p ∧ p ≤ Module.finrank ℝ D.U + Module.finrank ℝ (D.W i) + 1 ∧
      (∀ r, 0 < l r) ∧ ∑ r, l r = 1 ∧ (∀ r, v r ∈ S) ∧
      (∀ h ≠ i, ∀ r s, D.projW h (v r) = D.projW h (v s)) ∧
      ∑ r, l r • v r = z := by
  simp only [tildeStep, mem_ofPred_eq, ← Module.finrank_eq_card_chooseBasisIndex]

/-- The $t$-th iterate $\widetilde{G}_\Lambda^{(t)}(S)$ of `Lamination.Decomp.tildeStep`. -/
noncomputable def tildeIter (D : Decomp V k) : ℕ → Set V → Set V
  | 0, S => S
  | t + 1, S => D.tildeStep (D.tildeIter t S)

/-- At step $0$, `tildeIter` returns $S$. -/
@[simp, grind =]
theorem tildeIter_zero (S : Set V) : D.tildeIter 0 S = S := rfl

/-- At step $t + 1$, `tildeIter` applies `tildeStep` to `tildeIter t S`. -/
@[simp, grind =]
theorem tildeIter_succ (t : ℕ) (S : Set V) :
    D.tildeIter (t + 1) S = D.tildeStep (D.tildeIter t S) := rfl

/-- The truncated lamination hull
$\widetilde{G}_\Lambda^{(\infty)}(S) = \bigcup_{t \ge 0} \widetilde{G}_\Lambda^{(t)}(S)$. -/
noncomputable def tildeHull (S : Set V) : Set V :=
  ⋃ t : ℕ, D.tildeIter t S

/-- Definitional unfolding of `Lamination.Decomp.tildeHull`. -/
theorem tildeHull_def (S : Set V) :
    D.tildeHull S = ⋃ t : ℕ, D.tildeIter t S := rfl

/-- Membership characterization for `Lamination.Decomp.tildeHull`. -/
@[simp, grind =]
theorem mem_tildeHull_iff {S : Set V} {z : V} :
    z ∈ D.tildeHull S ↔ ∃ t : ℕ, z ∈ D.tildeIter t S :=
  mem_iUnion

private theorem mem_tildeStep_of_convexComb {S : Set V} {i : Fin k}
    {ι : Type*} [Fintype ι] {v : ι → V} {w : ι → ℝ} (hw : ∀ j, 0 < w j) (hw1 : ∑ j, w j = 1)
    (hv : ∀ j, v j ∈ S) (hproj : ∀ h ≠ i, ∀ r s, D.projW h (v r) = D.projW h (v s)) :
    ∑ j, w j • v j ∈ D.tildeStep S := by
  classical
  set z : V := ∑ j, w j • v j
  have hz_conv : z ∈ convexHull ℝ (Set.range v) :=
    mem_convexHull_of_exists_fintype w v (fun j ↦ (hw j).le) hw1 (fun j ↦ mem_range_self j) rfl
  obtain ⟨κ, _, q, μ, hq_sub, hq_aff, hμ_pos, hμ_sum, hqz⟩ :=
    eq_pos_convex_span_of_mem_convexHull hz_conv
  have hq_mem : ∀ r, ∃ j, v j = q r := fun r ↦ hq_sub (mem_range_self r)
  choose idx hidx using hq_mem
  have hκ_pos : 1 ≤ Fintype.card κ := by
    by_contra h
    have h0 : Fintype.card κ = 0 := by omega
    have _hemp := Fintype.card_eq_zero_iff.mp h0
    simp [Finset.univ_eq_empty] at hμ_sum
  have hspan_le : vectorSpan ℝ (Set.range q) ≤ (D.U ⊔ D.W i : Submodule ℝ V) := by
    obtain ⟨r₀⟩ : Nonempty κ := Fintype.card_pos_iff.mp hκ_pos
    rw [vectorSpan_range_eq_span_range_vsub_right_ne ℝ q r₀, Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    change q r.1 - q r₀ ∈ (D.U ⊔ D.W i : Submodule ℝ V)
    rw [D.sub_mem_U_sup_W_iff]
    intro h hh
    rw [← hidx r.1, ← hidx r₀]
    exact hproj h hh (idx r.1) (idx r₀)
  have hfin_le : Module.finrank ℝ (vectorSpan ℝ (Set.range q)) ≤
      Module.finrank ℝ D.U + Module.finrank ℝ (D.W i) :=
    (Submodule.finrank_mono hspan_le).trans
      (Submodule.finrank_add_le_finrank_add_finrank D.U (D.W i))
  have hcard_le : Fintype.card κ ≤ Module.finrank ℝ D.U + Module.finrank ℝ (D.W i) + 1 :=
    hq_aff.card_le_finrank_succ.trans (Nat.add_le_add_right hfin_le 1)
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  rw [D.mem_tildeStep_iff]
  refine ⟨i, Fintype.card κ, fun a ↦ q (e.symm a), fun a ↦ μ (e.symm a), hκ_pos, hcard_le,
    fun a ↦ hμ_pos _, ?_, fun a ↦ ?_, ?_, ?_⟩
  · simpa [Equiv.sum_comp e.symm] using hμ_sum
  · dsimp only
    rw [← hidx (e.symm a)]
    exact hv (idx (e.symm a))
  · intro h hh r s
    dsimp only
    rw [← hidx (e.symm r), ← hidx (e.symm s)]
    exact hproj h hh _ _
  · simpa [← Equiv.sum_comp e.symm] using hqz

/-- Over any finite-dimensional real vector space, the truncated lamination hull
$\widetilde{G}_\Lambda^{(\infty)}(S)$ equals the full lamination hull $G_\Lambda^{(\infty)}(S)$. -/
theorem tildeHull_eq_hull (S : Set V) :
    D.tildeHull S = hull D.admissibleDirs S := by
  refine Subset.antisymm ?_ ?_
  · rw [tildeHull_def]
    refine iUnion_subset fun t ↦ ?_
    induction t with
    | zero => exact subset_hull D.admissibleDirs S
    | succ t ih =>
      intro z hz
      rw [tildeIter_succ, D.mem_tildeStep_iff] at hz
      rcases hz with ⟨i, p, v, l, _, -, hlpos, hl1, hv, hproj, rfl⟩
      refine convexComb_mem_hull_of_sub_mem_submodule (Λ := D.admissibleDirs)
        (H := D.U ⊔ D.W i) (fun x hx ↦ D.mem_admissibleDirs_iff.mpr ⟨i, hx⟩)
        Finset.univ v l (fun r _ ↦ ih (hv r))
        (fun r _ s _ ↦ (D.sub_mem_U_sup_W_iff i (v r) (v s)).mpr fun h hh ↦ hproj h hh r s)
        (fun r _ ↦ (hlpos r).le) hl1
  · rw [hull_def]
    refine iUnion_subset fun t ↦ ?_
    induction t with
    | zero => exact subset_iUnion (fun k ↦ D.tildeIter k S) 0
    | succ t ih =>
      rintro z ⟨x, hx, y, hy, hxy, α, hα0, hα1, rfl⟩
      obtain ⟨tx, htx⟩ := D.mem_tildeHull_iff.mp (ih hx)
      obtain ⟨ty, hty⟩ := D.mem_tildeHull_iff.mp (ih hy)
      obtain ⟨i, hi⟩ := D.mem_admissibleDirs_iff.mp hxy
      have hsub_iter : ∀ m n : ℕ, m ≤ n → D.tildeIter m S ⊆ D.tildeIter n S := by
        intro m n hmn
        induction hmn with
        | refl => exact Subset.rfl
        | @step k _ ihk =>
          intro u hu
          have hu' := ihk hu
          rw [tildeIter_succ, D.mem_tildeStep_iff]
          refine ⟨i, 1, fun _ ↦ u, fun _ ↦ 1, le_rfl, by omega,
            fun _ ↦ zero_lt_one, by simp, fun _ ↦ hu',
            fun _ _ _ _ ↦ rfl, by simp⟩
      let m := max tx ty
      have hxm : x ∈ D.tildeIter m S := hsub_iter tx m (le_max_left tx ty) htx
      have hym : y ∈ D.tildeIter m S := hsub_iter ty m (le_max_right tx ty) hty
      have hproj : ∀ h ≠ i, D.projW h x = D.projW h y :=
        (D.sub_mem_U_sup_W_iff i x y).mp hi
      have hmem : α • x + (1 - α) • y ∈ D.tildeIter (m + 1) S := by
        rw [tildeIter_succ]
        have hsum : α • x + (1 - α) • y =
            ∑ r : Fin 2, ![α, 1 - α] r • ![x, y] r := by
          rw [Fin.sum_univ_two]
          simp
        rw [hsum]
        refine D.mem_tildeStep_of_convexComb (v := ![x, y]) (w := ![α, 1 - α])
          (fun r ↦ by fin_cases r <;> [exact hα0; exact sub_pos.mpr hα1])
          (by rw [Fin.sum_univ_two]; simp)
          (fun r ↦ by fin_cases r <;> [exact hxm; exact hym])
          (fun h hh r s ↦ by
            fin_cases r <;> fin_cases s <;>
              [rfl; exact hproj h hh; exact (hproj h hh).symm; rfl])
      exact D.mem_tildeHull_iff.mpr ⟨m + 1, hmem⟩

end TildeHull

end Decomp

end DirectSumDecomposition

end Lamination
end Papers.arxiv_2608_07794
