module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Bai, Yantao Li, Jian Yu, and
   Jingwei Liang, "Formalization of Two Fixed-Point Algorithms in Hilbert Spaces",
   arXiv:2602.17064 (v1, 2026-02-19), https://arxiv.org/abs/2602.17064v1. Original paper
   copyright (c) 2026 Yifan Bai, Yantao Li, Jian Yu, and Jingwei Liang, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs formalized and generalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Optimization.QuasiFejer.QuasiFejer
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.l2Space

import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Weak Topology and Sequential Convergence in Real Hilbert Spaces

This module formalizes the weak-topological preliminaries for real inner product and Hilbert spaces
from Section 2 of Bai–Li–Yu–Liang (`arXiv:2602.17064v1`), stated in natural generality without
imposing separability hypotheses:

- Weak sequential convergence (`TendstoWeakly`), weak closedness (`IsWeaklyClosed`), weak
  sequential closedness (`IsWeaklySeqClosed`), weak compactness (`IsWeaklyCompact`), Hausdorffness
  of `WeakSpace ℝ H` (`weakSpace_t2Space`), and the sequential characterization of
  `Optimization.weakSeqClusterSet` via `TendstoWeakly`.
- Inner-product characterization of weak convergence, norm boundedness of weakly convergent
  sequences, weak sequential lower semicontinuity of the norm in both `EReal` and `ℝ`, mixed
  weak-strong inner-product convergence, equivalence of weak and strong convergence in finite
  dimensions, and the Radon–Riesz characterization of strong convergence via weak convergence plus
  norm convergence.
- Equivalence of weak sequential closedness, sequential closedness, closedness, and weak closedness
  for convex subsets (`convex_isWeaklySeqClosed_tfae`).
- The canonical Riesz homeomorphism `weakDualHomeomorph : WeakSpace ℝ H ≃ₜ WeakDual ℝ H`, weak
  compactness of closed balls via Banach–Alaoglu (`isWeaklyCompact_closedBall`), nonemptiness of
  weak sequential cluster sets for bounded sequences in general real Hilbert spaces, and weak
  convergence of bounded sequences having at most one weak sequential cluster point.
- Infinite-dimensional separation benchmark on `lp (fun _ : ℕ ↦ ℝ) 2`: the standard unit basis
  vectors `lp.single 2 n 1` have unit norm and converge weakly to `0` without converging strongly
  to `0`.

## Main declarations

- `TendstoWeakly`, `tendstoWeakly_def`, `tendstoWeakly_iff`.
- `IsWeaklyClosed`, `isWeaklyClosed_def`, `isWeaklyClosed_iff`.
- `IsWeaklySeqClosed`, `isWeaklySeqClosed_def`, `isWeaklySeqClosed_iff`,
  `isWeaklySeqClosed_iff_tendstoWeakly`, `IsWeaklySeqClosed.mem_of_tendstoWeakly`.
- `IsWeaklyCompact`, `isWeaklyCompact_def`, `isWeaklyCompact_iff`,
  `weakSpace_t2Space`, `IsWeaklyCompact.isWeaklyClosed`.
- `mem_weakSeqClusterSet_iff_tendstoWeakly`.
- `TendstoWeakly.tendsto_inner_left`, `TendstoWeakly.tendsto_inner_right`,
  `tendstoWeakly_iff_forall_inner_tendsto`.
- `TendstoWeakly.isBounded_range`, `TendstoWeakly.exists_norm_le`,
  `TendstoWeakly.isBoundedUnder_le_norm`, `TendstoWeakly.isCoboundedUnder_ge_norm`,
  `TendstoWeakly.coe_norm_le_liminf`, `TendstoWeakly.norm_le_liminf`.
- `TendstoWeakly.tendsto_inner`, `TendstoWeakly.of_tendsto`,
  `TendstoWeakly.tendsto_of_finiteDimensional`,
  `tendstoWeakly_iff_tendsto_of_finiteDimensional`,
  `tendsto_iff_tendstoWeakly_and_tendsto_norm`.
- `convex_isWeaklySeqClosed_tfae`, `convex_isWeaklySeqClosed_of_isClosed`.
- `weakDualHomeomorph`, `weakDualHomeomorph_def`, `weakDualHomeomorph_apply`,
  `weakDualHomeomorph_symm_apply`, `isWeaklyCompact_closedBall`.
- `exists_mem_weakSeqClusterSet_of_isBounded_norm`,
  `exists_mem_weakSeqClusterSet_of_exists_norm_le`,
  `exists_tendstoWeakly_of_exists_norm_le_of_subsingleton_weakSeqClusterSet`.
- `norm_lp_single_one`, `tendstoWeakly_lp_single_zero`, `not_tendsto_lp_single_zero`.

## Source correspondence

Anchored to `main.tex`, Section 2:
- `\label{sec:pre}`, `\label{sec:weak}`: `TendstoWeakly`, `IsWeaklyClosed`,
  `IsWeaklySeqClosed`, `IsWeaklyCompact`, `mem_weakSeqClusterSet_iff_tendstoWeakly`.
- `\label{thm:equiv_weak_conv}`: `TendstoWeakly.tendsto_inner_left`,
  `TendstoWeakly.tendsto_inner_right`, `tendstoWeakly_iff_forall_inner_tendsto`.
- `\label{thm:bdd_weak_converge}`: `TendstoWeakly.isBounded_range`, `TendstoWeakly.exists_norm_le`.
- `\label{thm:2.42}`: `TendstoWeakly.coe_norm_le_liminf`, `TendstoWeakly.norm_le_liminf`,
  `TendstoWeakly.isBoundedUnder_le_norm`, `TendstoWeakly.isCoboundedUnder_ge_norm`.
- `\label{thm:2.51}`: `TendstoWeakly.tendsto_inner`.
- `\label{thm:strong_conv}`: `TendstoWeakly.of_tendsto`,
  `TendstoWeakly.tendsto_of_finiteDimensional`,
  `tendstoWeakly_iff_tendsto_of_finiteDimensional`,
  `tendsto_iff_tendstoWeakly_and_tendsto_norm`, alongside the infinite-dimensional separation
  benchmark `norm_lp_single_one`, `tendstoWeakly_lp_single_zero`, `not_tendsto_lp_single_zero`.
- `\label{thm:3.34}`: `convex_isWeaklySeqClosed_tfae`, `convex_isWeaklySeqClosed_of_isClosed`.
- `\label{thm:Banach}`: `weakSpace_t2Space`, `IsWeaklyCompact.isWeaklyClosed`,
  `weakDualHomeomorph`, `isWeaklyCompact_closedBall`.
- `\label{Lemma 2.45}`: `exists_mem_weakSeqClusterSet_of_isBounded_norm`,
  `exists_mem_weakSeqClusterSet_of_exists_norm_le` (proved for arbitrary real Hilbert spaces
  without separability).
- `\label{thm:2.47}`:
  `exists_tendstoWeakly_of_exists_norm_le_of_subsingleton_weakSeqClusterSet`
  (proved for arbitrary real Hilbert spaces without separability).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_17064

open Bornology Filter InnerProductSpace Metric Set Topology
open scoped ENNReal InnerProductSpace

/-! ### Weak Topological Predicates and APIs -/

section WeakTopology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Weak sequential convergence in a real inner product space `H`: a sequence `x : ℕ → H`
converges weakly to `p : H` when its image under `toWeakSpace ℝ H` tends to `toWeakSpace ℝ H p` in
`WeakSpace ℝ H`. -/
@[expose]
def TendstoWeakly (x : ℕ → H) (p : H) : Prop :=
  Filter.Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) Filter.atTop (nhds (toWeakSpace ℝ H p))

/-- Definitional equality for `TendstoWeakly`. -/
theorem tendstoWeakly_def (x : ℕ → H) (p : H) :
    TendstoWeakly x p =
      Filter.Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) Filter.atTop (nhds (toWeakSpace ℝ H p)) :=
  rfl

/-- Characterization of `TendstoWeakly` via `toWeakSpace ℝ H`. -/
@[simp, grind =]
theorem tendstoWeakly_iff {x : ℕ → H} {p : H} :
    TendstoWeakly x p ↔
      Filter.Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) Filter.atTop (nhds (toWeakSpace ℝ H p)) :=
  Iff.rfl

/-- A subset `s` of a real inner product space `H` is weakly closed if its image in
`WeakSpace ℝ H` is closed. -/
@[expose]
def IsWeaklyClosed (s : Set H) : Prop :=
  IsClosed (toWeakSpace ℝ H '' s)

/-- Definitional equality for `IsWeaklyClosed`. -/
theorem isWeaklyClosed_def (s : Set H) :
    IsWeaklyClosed s = IsClosed (toWeakSpace ℝ H '' s) :=
  rfl

/-- Characterization of `IsWeaklyClosed`. -/
@[simp, grind =]
theorem isWeaklyClosed_iff {s : Set H} :
    IsWeaklyClosed s ↔ IsClosed (toWeakSpace ℝ H '' s) :=
  Iff.rfl

/-- A subset `s` of a real inner product space `H` is weakly sequentially closed if its image in
`WeakSpace ℝ H` is sequentially closed. -/
@[expose]
def IsWeaklySeqClosed (s : Set H) : Prop :=
  IsSeqClosed (toWeakSpace ℝ H '' s)

/-- Definitional equality for `IsWeaklySeqClosed`. -/
theorem isWeaklySeqClosed_def (s : Set H) :
    IsWeaklySeqClosed s = IsSeqClosed (toWeakSpace ℝ H '' s) :=
  rfl

/-- Characterization of `IsWeaklySeqClosed`. -/
@[simp, grind =]
theorem isWeaklySeqClosed_iff {s : Set H} :
    IsWeaklySeqClosed s ↔ IsSeqClosed (toWeakSpace ℝ H '' s) :=
  Iff.rfl

/-- A subset `s` of a real inner product space is weakly sequentially closed if and only if every
sequence in `s` that converges weakly to `p` has `p ∈ s`. -/
theorem isWeaklySeqClosed_iff_tendstoWeakly {s : Set H} :
    IsWeaklySeqClosed s ↔
      ∀ ⦃x : ℕ → H⦄, (∀ n, x n ∈ s) → ∀ ⦃p : H⦄, TendstoWeakly x p → p ∈ s := by
  rw [isWeaklySeqClosed_iff]
  constructor
  · intro hs x hx p hp
    have hmem : toWeakSpace ℝ H p ∈ toWeakSpace ℝ H '' s :=
      hs (fun n ↦ mem_image_of_mem _ (hx n)) hp
    exact (toWeakSpace ℝ H).injective.mem_set_image.mp hmem
  · intro hs u y hu hy
    let x : ℕ → H := fun n ↦ (toWeakSpace ℝ H).symm (u n)
    let p : H := (toWeakSpace ℝ H).symm y
    have hx : ∀ n, x n ∈ s := fun n ↦ by
      apply (toWeakSpace ℝ H).injective.mem_set_image.mp
      simpa [x] using hu n
    have hp : TendstoWeakly x p := by
      simpa [TendstoWeakly, x, p] using hy
    have hps : p ∈ s := hs hx hp
    simpa [p] using mem_image_of_mem (toWeakSpace ℝ H) hps

/-- Weak sequential closedness transfers set membership to weak sequential limits. -/
theorem IsWeaklySeqClosed.mem_of_tendstoWeakly {s : Set H} (hs : IsWeaklySeqClosed s)
    {x : ℕ → H} (hx : ∀ n, x n ∈ s) {p : H} (hp : TendstoWeakly x p) : p ∈ s :=
  isWeaklySeqClosed_iff_tendstoWeakly.mp hs hx hp

/-- A subset `s` of a real inner product space `H` is weakly compact if its image in
`WeakSpace ℝ H` is compact. -/
@[expose]
def IsWeaklyCompact (s : Set H) : Prop :=
  IsCompact (toWeakSpace ℝ H '' s)

/-- Definitional equality for `IsWeaklyCompact`. -/
theorem isWeaklyCompact_def (s : Set H) :
    IsWeaklyCompact s = IsCompact (toWeakSpace ℝ H '' s) :=
  rfl

/-- Characterization of `IsWeaklyCompact`. -/
@[simp, grind =]
theorem isWeaklyCompact_iff {s : Set H} :
    IsWeaklyCompact s ↔ IsCompact (toWeakSpace ℝ H '' s) :=
  Iff.rfl

/-- Characterization of `Optimization.weakSeqClusterSet` in terms of `TendstoWeakly`. -/
@[grind =]
theorem mem_weakSeqClusterSet_iff_tendstoWeakly {x : ℕ → H} {p : H} :
    p ∈ Optimization.weakSeqClusterSet x ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ TendstoWeakly (x ∘ φ) p :=
  Optimization.mem_weakSeqClusterSet_iff

/-! ### Properties of Weak Sequential Convergence -/

/-- If `x` converges weakly to `p` in a real inner product space, then `⟪y, x n⟫_ℝ → ⟪y, p⟫_ℝ` for
every `y : H`. -/
theorem TendstoWeakly.tendsto_inner_right {x : ℕ → H} {p : H} (h : TendstoWeakly x p) (y : H) :
    Tendsto (fun n ↦ ⟪y, x n⟫_ℝ) atTop (𝓝 ⟪y, p⟫_ℝ) :=
  (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp h) (innerSL ℝ y)

/-- If `x` converges weakly to `p` in a real inner product space, then `⟪x n, y⟫_ℝ → ⟪p, y⟫_ℝ` for
every `y : H`. -/
theorem TendstoWeakly.tendsto_inner_left {x : ℕ → H} {p : H} (h : TendstoWeakly x p) (y : H) :
    Tendsto (fun n ↦ ⟪x n, y⟫_ℝ) atTop (𝓝 ⟪p, y⟫_ℝ) := by
  simpa only [real_inner_comm y] using h.tendsto_inner_right y

/-- In a real Hilbert space, a sequence `x` converges weakly to `p` if and only if
`⟪x n, y⟫_ℝ → ⟪p, y⟫_ℝ` for every `y : H`. -/
theorem tendstoWeakly_iff_forall_inner_tendsto [CompleteSpace H] {x : ℕ → H} {p : H} :
    TendstoWeakly x p ↔ ∀ y : H, Tendsto (fun n ↦ ⟪x n, y⟫_ℝ) atTop (𝓝 ⟪p, y⟫_ℝ) := by
  refine ⟨fun h y ↦ h.tendsto_inner_left y, fun h ↦ ?_⟩
  rw [tendstoWeakly_iff, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro f
  let y : H := (toDual ℝ H).symm f
  have heval (z : H) : f z = ⟪z, y⟫_ℝ := by
    rw [real_inner_comm]
    exact (toDual_symm_apply (x := z) (y := f)).symm
  simpa only [heval] using h y

/-- Every weakly convergent sequence in a real inner product space has norm-bounded range. -/
theorem TendstoWeakly.isBounded_range {x : ℕ → H} {p : H} (h : TendstoWeakly x p) :
    Bornology.IsBounded (Set.range x) :=
  Filter.Tendsto.isBounded_range_of_toWeakSpace h

/-- Every weakly convergent sequence in a real inner product space is uniformly bounded in norm. -/
theorem TendstoWeakly.exists_norm_le {x : ℕ → H} {p : H} (h : TendstoWeakly x p) :
    ∃ M : ℝ, ∀ n, ‖x n‖ ≤ M := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp h.isBounded_range
  exact ⟨M, fun n ↦ hM (x n) (mem_range_self n)⟩

/-- For any weakly convergent sequence `x` in a real inner product space, `n ↦ ‖x n‖` is bounded
above along `atTop`. -/
theorem TendstoWeakly.isBoundedUnder_le_norm {x : ℕ → H} {p : H} (h : TendstoWeakly x p) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖x n‖) := by
  obtain ⟨M, hM⟩ := h.exists_norm_le
  exact ⟨M, eventually_map.mpr (Eventually.of_forall hM)⟩

/-- For any weakly convergent sequence `x` in a real inner product space, `n ↦ ‖x n‖` is cobounded
below along `atTop`, guarding real `Filter.liminf` against unboundedness defaults. -/
theorem TendstoWeakly.isCoboundedUnder_ge_norm {x : ℕ → H} {p : H} (h : TendstoWeakly x p) :
    IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ‖x n‖) :=
  h.isBoundedUnder_le_norm.isCobounded_flip

/-- Weak sequential lower semicontinuity of the norm in `EReal`: if `x` converges weakly to `p` in
a real inner product space, then `(‖p‖ : EReal) ≤ liminf (fun n ↦ (‖x n‖ : EReal)) atTop`. -/
theorem TendstoWeakly.coe_norm_le_liminf {x : ℕ → H} {p : H} (h : TendstoWeakly x p) :
    (‖p‖ : EReal) ≤ Filter.liminf (fun n ↦ (‖x n‖ : EReal)) Filter.atTop := by
  by_cases hp : p = 0
  · subst hp
    rw [norm_zero, EReal.coe_zero]
    exact le_liminf_of_le
      (h := Eventually.of_forall fun n ↦ EReal.coe_nonneg.mpr (norm_nonneg (x n)))
  · have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
    have hle (n : ℕ) : (⟪p, x n⟫_ℝ / ‖p‖ : EReal) ≤ (‖x n‖ : EReal) :=
      EReal.coe_le_coe_iff.mpr
        ((div_le_iff₀ hp_pos).mpr (mul_comm ‖p‖ ‖x n‖ ▸ real_inner_le_norm p (x n)))
    have hlim_real : Tendsto (fun n ↦ ⟪p, x n⟫_ℝ / ‖p‖) atTop (𝓝 ‖p‖) := by
      have hdiv := (h.tendsto_inner_right p).div_const ‖p‖
      have hself : ⟪p, p⟫_ℝ / ‖p‖ = ‖p‖ := by
        rw [real_inner_self_eq_norm_sq, sq, mul_div_cancel_right₀ _ hp_pos.ne']
      rwa [hself] at hdiv
    have hlim_ereal :
        Tendsto (fun n ↦ (⟪p, x n⟫_ℝ / ‖p‖ : EReal)) atTop (𝓝 (‖p‖ : EReal)) :=
      EReal.tendsto_coe.mpr hlim_real
    rw [← hlim_ereal.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall hle)

/-- Weak sequential lower semicontinuity of the real norm: if `x` converges weakly to `p` in a real
inner product space, then `‖p‖ ≤ liminf (fun n ↦ ‖x n‖) atTop`. -/
theorem TendstoWeakly.norm_le_liminf {x : ℕ → H} {p : H} (h : TendstoWeakly x p) :
    ‖p‖ ≤ Filter.liminf (fun n ↦ ‖x n‖) Filter.atTop := by
  by_cases hp : p = 0
  · subst hp
    rw [norm_zero]
    exact le_liminf_of_le h.isCoboundedUnder_ge_norm (Eventually.of_forall fun n ↦ norm_nonneg _)
  · have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
    have hle (n : ℕ) : ⟪p, x n⟫_ℝ / ‖p‖ ≤ ‖x n‖ :=
      (div_le_iff₀ hp_pos).mpr (mul_comm ‖p‖ ‖x n‖ ▸ real_inner_le_norm p (x n))
    have hlim : Tendsto (fun n ↦ ⟪p, x n⟫_ℝ / ‖p‖) atTop (𝓝 ‖p‖) := by
      have hdiv := (h.tendsto_inner_right p).div_const ‖p‖
      have hself : ⟪p, p⟫_ℝ / ‖p‖ = ‖p‖ := by
        rw [real_inner_self_eq_norm_sq, sq, mul_div_cancel_right₀ _ hp_pos.ne']
      rwa [hself] at hdiv
    rw [← hlim.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall hle) hlim.isBoundedUnder_ge
      h.isCoboundedUnder_ge_norm

/-- Mixed weak-strong convergence of inner products: in a real inner product space, if `x`
converges weakly to `p` and `u` converges strongly to `q`, then `⟪x n, u n⟫_ℝ → ⟪p, q⟫_ℝ`. -/
theorem TendstoWeakly.tendsto_inner {x u : ℕ → H} {p q : H} (hx : TendstoWeakly x p)
    (hu : Tendsto u atTop (𝓝 q)) :
    Tendsto (fun n ↦ ⟪x n, u n⟫_ℝ) atTop (𝓝 ⟪p, q⟫_ℝ) := by
  obtain ⟨M, hM⟩ := hx.exists_norm_le
  let C : ℝ := max M 0
  have hxC (n : ℕ) : ‖x n‖ ≤ C := (hM n).trans (le_max_left M 0)
  have hdiff_zero : Tendsto (fun n ↦ ⟪x n, u n - q⟫_ℝ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n ↦ C * ‖u n - q‖) (fun n ↦ ?_) ?_
    · calc ‖⟪x n, u n - q⟫_ℝ‖ ≤ ‖x n‖ * ‖u n - q‖ := norm_inner_le_norm (x n) (u n - q)
        _ ≤ C * ‖u n - q‖ := mul_le_mul_of_nonneg_right (hxC n) (norm_nonneg _)
    · simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hu).const_mul C
  have hadd := hdiff_zero.add (hx.tendsto_inner_left q)
  rw [zero_add] at hadd
  refine hadd.congr fun n ↦ ?_
  rw [inner_sub_right, sub_add_cancel]

/-- Strong sequential convergence implies weak sequential convergence in any real inner product
space. -/
theorem TendstoWeakly.of_tendsto {x : ℕ → H} {p : H} (h : Tendsto x atTop (𝓝 p)) :
    TendstoWeakly x p :=
  ((toWeakSpaceCLM ℝ H).continuous.tendsto p).comp h

/-- In a finite-dimensional real inner product space, weak sequential convergence implies strong
sequential convergence. -/
theorem TendstoWeakly.tendsto_of_finiteDimensional [FiniteDimensional ℝ H] {x : ℕ → H} {p : H}
    (h : TendstoWeakly x p) : Tendsto x atTop (𝓝 p) := by
  obtain ⟨M, hM⟩ := h.exists_norm_le
  exact TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact (isCompact_closedBall (0 : H) M)
    (Eventually.of_forall fun n ↦ mem_closedBall_zero_iff.mpr (hM n)) h

/-- In a finite-dimensional real inner product space, weak sequential convergence is equivalent to
strong sequential convergence. -/
theorem tendstoWeakly_iff_tendsto_of_finiteDimensional [FiniteDimensional ℝ H] {x : ℕ → H}
    {p : H} : TendstoWeakly x p ↔ Tendsto x atTop (𝓝 p) :=
  ⟨TendstoWeakly.tendsto_of_finiteDimensional, TendstoWeakly.of_tendsto⟩

/-- Radon–Riesz characterization in a real inner product space: a sequence `x` converges strongly
to `p` if and only if `x` converges weakly to `p` and `‖x n‖ → ‖p‖`. -/
theorem tendsto_iff_tendstoWeakly_and_tendsto_norm {x : ℕ → H} {p : H} :
    Tendsto x atTop (𝓝 p) ↔ TendstoWeakly x p ∧ Tendsto (fun n ↦ ‖x n‖) atTop (𝓝 ‖p‖) := by
  refine ⟨fun h ↦ ⟨TendstoWeakly.of_tendsto h, h.norm⟩, ?_⟩
  rintro ⟨hw, hnorm⟩
  have hsq : Tendsto (fun n ↦ ‖x n - p‖ ^ 2) atTop (𝓝 0) := by
    have hlim :
        Tendsto (fun n ↦ ‖x n‖ ^ 2 - 2 * ⟪x n, p⟫_ℝ + ‖p‖ ^ 2) atTop
          (𝓝 (‖p‖ ^ 2 - 2 * ⟪p, p⟫_ℝ + ‖p‖ ^ 2)) :=
      ((hnorm.pow 2).sub ((hw.tendsto_inner_left p).const_mul 2)).add tendsto_const_nhds
    have hzero : ‖p‖ ^ 2 - 2 * ⟪p, p⟫_ℝ + ‖p‖ ^ 2 = 0 := by
      rw [real_inner_self_eq_norm_sq]
      ring
    rw [hzero] at hlim
    exact hlim.congr fun n ↦ (norm_sub_sq_real (x n) p).symm
  have hsub : Tendsto (fun n ↦ ‖x n - p‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hsub

/-! ### Convexity and Weak Closedness -/

/-- For a convex subset `s` of a real inner product space, weak sequential closedness, sequential
closedness, closedness, and weak closedness are all equivalent. -/
theorem convex_isWeaklySeqClosed_tfae {s : Set H} (hs : Convex ℝ s) :
    [IsWeaklySeqClosed s, IsSeqClosed s, IsClosed s, IsWeaklyClosed s].TFAE := by
  tfae_have 1 → 2 := fun h u p hu hp ↦
    h.mem_of_tendstoWeakly hu (TendstoWeakly.of_tendsto hp)
  tfae_have 2 → 3 := fun h ↦ h.isClosed
  tfae_have 3 → 4 := fun h ↦ by
    rw [isWeaklyClosed_iff, ← closure_eq_iff_isClosed, ← hs.toWeakSpace_closure ℝ, h.closure_eq]
  tfae_have 4 → 1 := fun h ↦ h.isSeqClosed
  tfae_finish

/-- Every closed convex subset of a real inner product space is weakly sequentially closed. -/
theorem convex_isWeaklySeqClosed_of_isClosed {s : Set H} (hs : Convex ℝ s)
    (hcl : IsClosed s) : IsWeaklySeqClosed s :=
  ((convex_isWeaklySeqClosed_tfae hs).out 3 1).mp hcl

end WeakTopology

/-- `WeakSpace ℝ H` is Hausdorff (`T2Space`) for every real inner product space `H`. -/
theorem weakSpace_t2Space (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    T2Space (WeakSpace ℝ H) :=
  inferInstance

section WeakTopology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every weakly compact subset of a real inner product space is weakly closed, since
`WeakSpace ℝ H` is Hausdorff. -/
theorem IsWeaklyCompact.isWeaklyClosed {s : Set H} (hs : IsWeaklyCompact s) :
    IsWeaklyClosed s :=
  hs.isClosed

/-- The canonical Riesz homeomorphism `WeakSpace ℝ H ≃ₜ WeakDual ℝ H` between a real Hilbert space
equipped with its weak topology and its continuous dual equipped with the weak-star topology. -/
@[expose]
noncomputable def weakDualHomeomorph [CompleteSpace H] : WeakSpace ℝ H ≃ₜ WeakDual ℝ H where
  toFun w := StrongDual.toWeakDual (toDual ℝ H ((toWeakSpace ℝ H).symm w))
  invFun φ := toWeakSpace ℝ H ((toDual ℝ H).symm (WeakDual.toStrongDual φ))
  left_inv w := by
    simp
  right_inv φ := by
    simp
  continuous_toFun := by
    refine WeakDual.continuous_of_continuous_eval fun y ↦ ?_
    have hcont : Continuous fun w : WeakSpace ℝ H ↦
        (topDualPairing ℝ H).flip w (innerSL ℝ y) :=
      WeakBilin.eval_continuous (topDualPairing ℝ H).flip (innerSL ℝ y)
    refine hcont.congr fun w ↦ ?_
    change ⟪y, (toWeakSpace ℝ H).symm w⟫_ℝ = ⟪(toWeakSpace ℝ H).symm w, y⟫_ℝ
    exact real_inner_comm ((toWeakSpace ℝ H).symm w) y
  continuous_invFun := by
    refine WeakBilin.continuous_of_continuous_eval (topDualPairing ℝ H).flip fun f ↦ ?_
    let z : H := (toDual ℝ H).symm f
    have hcont : Continuous fun φ : WeakDual ℝ H ↦ φ z := WeakDual.eval_continuous z
    refine hcont.congr fun φ ↦ ?_
    change φ z = f ((toDual ℝ H).symm (WeakDual.toStrongDual φ))
    have hf : f = toDual ℝ H z := ((toDual ℝ H).apply_symm_apply f).symm
    rw [hf, toDual_apply_apply, real_inner_comm, toDual_symm_apply, WeakDual.toStrongDual_apply]

/-- Definitional equality for `weakDualHomeomorph`. -/
theorem weakDualHomeomorph_def [CompleteSpace H] :
    (weakDualHomeomorph : WeakSpace ℝ H → WeakDual ℝ H) =
      fun w ↦ StrongDual.toWeakDual (toDual ℝ H ((toWeakSpace ℝ H).symm w)) :=
  rfl

/-- Forward application of `weakDualHomeomorph`. -/
@[simp, grind =]
theorem weakDualHomeomorph_apply [CompleteSpace H] (w : WeakSpace ℝ H) :
    weakDualHomeomorph w = StrongDual.toWeakDual (toDual ℝ H ((toWeakSpace ℝ H).symm w)) :=
  rfl

/-- Inverse application of `weakDualHomeomorph`. -/
@[simp, grind =]
theorem weakDualHomeomorph_symm_apply [CompleteSpace H] (φ : WeakDual ℝ H) :
    weakDualHomeomorph.symm φ = toWeakSpace ℝ H ((toDual ℝ H).symm (WeakDual.toStrongDual φ)) :=
  rfl

/-- Banach–Alaoglu theorem in a real Hilbert space: every closed ball `Metric.closedBall x r` is
weakly compact. -/
theorem isWeaklyCompact_closedBall [CompleteSpace H] (x : H) (r : ℝ) :
    IsWeaklyCompact (Metric.closedBall x r) := by
  rw [isWeaklyCompact_iff, ← weakDualHomeomorph.isCompact_image]
  have himg :
      weakDualHomeomorph '' (toWeakSpace ℝ H '' Metric.closedBall x r) =
        WeakDual.toStrongDual ⁻¹' Metric.closedBall (toDual ℝ H x) r := by
    ext φ
    simp only [mem_image, mem_preimage, mem_closedBall]
    constructor
    · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩
      simpa [LinearIsometryEquiv.dist_map] using hy
    · intro hφ
      refine ⟨toWeakSpace ℝ H ((toDual ℝ H).symm (WeakDual.toStrongDual φ)), ?_, by simp⟩
      refine ⟨(toDual ℝ H).symm (WeakDual.toStrongDual φ), ?_, rfl⟩
      have hdist :
          dist ((toDual ℝ H).symm (WeakDual.toStrongDual φ)) x =
            dist (WeakDual.toStrongDual φ) (toDual ℝ H x) := by
        simpa using (toDual ℝ H).symm.dist_map (WeakDual.toStrongDual φ) (toDual ℝ H x)
      exact hdist.le.trans hφ
  rw [himg]
  exact WeakDual.isCompact_closedBall (toDual ℝ H x) r

/-- Every sequence with bounded norms in a real Hilbert space admits a weak sequential cluster
point, without any separability assumption on `H`. -/
theorem exists_mem_weakSeqClusterSet_of_isBounded_norm [CompleteSpace H] {x : ℕ → H}
    (hx : Bornology.IsBounded (Set.range fun n ↦ ‖x n‖)) :
    ∃ a : H, a ∈ Optimization.weakSeqClusterSet x := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hx
  have hbdd : Bornology.IsBounded (Set.range x) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hn := hM ‖x n‖ (mem_range_self n)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hn
    exact hn
  exact Optimization.weakSeqClusterSet_nonempty_of_isBounded hbdd

/-- Every norm-bounded sequence in a real Hilbert space admits a weak sequential cluster point,
without any separability assumption on `H`. -/
theorem exists_mem_weakSeqClusterSet_of_exists_norm_le [CompleteSpace H] {x : ℕ → H}
    (hb : ∃ M : ℝ, ∀ n, ‖x n‖ ≤ M) :
    ∃ a : H, a ∈ Optimization.weakSeqClusterSet x := by
  obtain ⟨M, hM⟩ := hb
  have hbdd : Bornology.IsBounded (Set.range x) :=
    isBounded_iff_forall_norm_le.mpr ⟨M, by rintro _ ⟨n, rfl⟩; exact hM n⟩
  exact Optimization.weakSeqClusterSet_nonempty_of_isBounded hbdd

/-- In a real Hilbert space, if a sequence `x` is bounded in norm and possesses at most one weak
sequential cluster point, then `x` converges weakly to some point `p₀ : H`. -/
theorem exists_tendstoWeakly_of_exists_norm_le_of_subsingleton_weakSeqClusterSet [CompleteSpace H]
    {x : ℕ → H} (hb : ∃ M : ℝ, ∀ n, ‖x n‖ ≤ M)
    (hc : ∀ p q : H,
      p ∈ Optimization.weakSeqClusterSet x → q ∈ Optimization.weakSeqClusterSet x → p = q) :
    ∃ p₀ : H, TendstoWeakly x p₀ := by
  obtain ⟨p₀, hp₀⟩ := exists_mem_weakSeqClusterSet_of_exists_norm_le hb
  refine ⟨p₀, ?_⟩
  rw [tendstoWeakly_iff]
  refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
  obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
  obtain ⟨M, hM⟩ := hb
  obtain ⟨q, hq_sub⟩ :=
    exists_mem_weakSeqClusterSet_of_exists_norm_le (x := fun k ↦ x (ν (σ k)))
      ⟨M, fun k ↦ hM (ν (σ k))⟩
  obtain ⟨τ, hτ, hq_lim⟩ := Optimization.mem_weakSeqClusterSet_iff.mp hq_sub
  have hq : q ∈ Optimization.weakSeqClusterSet x :=
    ⟨fun k ↦ ν (σ (τ k)), hνσ.comp hτ, hq_lim⟩
  have hqp : q = p₀ := hc q p₀ hq hp₀
  exact ⟨fun k ↦ σ (τ k), hqp ▸ hq_lim⟩

end WeakTopology

/-! ### Infinite-Dimensional Separation Benchmark on `ℓ²(ℕ, ℝ)` -/

section LpBenchmark

/-- Each standard basis vector `lp.single 2 n 1` in `lp (fun _ : ℕ ↦ ℝ) 2` has unit norm. -/
theorem norm_lp_single_one (n : ℕ) :
    ‖(lp.single 2 n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)‖ = 1 := by
  simp [lp.norm_single]

/-- In `lp (fun _ : ℕ ↦ ℝ) 2`, the standard orthonormal sequence `n ↦ lp.single 2 n 1` converges
weakly to `0`. -/
theorem tendstoWeakly_lp_single_zero :
    TendstoWeakly (fun n : ℕ ↦ (lp.single 2 n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)) 0 := by
  rw [tendstoWeakly_iff_forall_inner_tendsto]
  intro y
  have hsum : Summable fun n : ℕ ↦ ⟪y n, y n⟫_ℝ := lp.summable_inner (𝕜 := ℝ) y y
  have hsq : Tendsto (fun n : ℕ ↦ ‖y n‖ ^ 2) atTop (𝓝 0) := by
    simpa only [real_inner_self_eq_norm_sq] using hsum.tendsto_atTop_zero
  have hnorm : Tendsto (fun n : ℕ ↦ ‖y n‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hy : Tendsto (fun n : ℕ ↦ y n) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  simpa [lp.inner_single_left] using hy

/-- In `lp (fun _ : ℕ ↦ ℝ) 2`, the standard orthonormal sequence `n ↦ lp.single 2 n 1` does not
converge strongly to `0`, separating weak convergence from strong convergence in infinite
dimensions. -/
theorem not_tendsto_lp_single_zero :
    ¬ Tendsto (fun n : ℕ ↦ (lp.single 2 n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)) atTop (𝓝 0) := by
  intro h
  have hnorm := h.norm
  simp only [norm_lp_single_one, norm_zero] at hnorm
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hnorm)

end LpBenchmark

end Papers.arxiv_2602_17064
