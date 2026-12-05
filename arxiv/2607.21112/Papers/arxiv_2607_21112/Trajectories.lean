module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Gugat, "Exact ensemble
   controllability for neural differential equations via neural interpolation",
   arXiv:2607.21112, https://arxiv.org/abs/2607.21112. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Papers.arxiv_2607_21112.Interpolation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Desired Trajectories, Matrix-Inverse Smoothness, and Neural ODE Uniqueness (`arXiv:2607.21112`)

Trajectory-level foundations for Section 4 of Martin Gugat, *"Exact ensemble controllability for
neural differential equations via neural interpolation"* (`arXiv:2607.21112`).

We introduce the $C^1([0, T])$ trajectory norm `c1NormOn` and ensemble maximum `ensembleC1Norm`,
prove uniform positive pairwise separation $2 \Delta > 0$ on compact $[0, T]$ for pairwise disjoint
continuous trajectories, construct explicit smooth ($C^\infty$) pairwise-disjoint quadratic
trajectories connecting arbitrary $N$-tuples of distinct initial and target states in $\mathbb{R}^d$
for $d \ge 3$ (and trajectories disjoint on $[0, T)$ when targets may coincide), establish $C^m$
regularity of nonsingular matrix inversion via determinants and adjugates, and prove global
Lipschitz estimates for `g0`, `kernelG0`, and `neuralInterpolant` yielding uniqueness of neural ODE
initial-value solutions on $[0, T]$.

## Main declarations

- `Papers.arxiv_2607_21112.c1NormOn` and `Papers.arxiv_2607_21112.ensembleC1Norm`: $C^1([0, T])$
  norm $\sup_{t \in [0, T]} \|y(t)\|_\infty + \sup_{t \in [0, T]} \|y'(t)\|_\infty$ and its maximum
  across an $N$-element trajectory ensemble.
- `Papers.arxiv_2607_21112.exists_uniform_separation_of_pairwise_disjoint`: uniform positive
  separation $\|y^j(t) - y^k(t)\|_\infty \ge 2\Delta$ on $[0, T]$ for pairwise disjoint continuous
  trajectories.
- `Papers.arxiv_2607_21112.parabolaTraj` and
  `Papers.arxiv_2607_21112.exists_pairwise_disjoint_trajectories_of_three_le`: explicit quadratic
  $C^\infty$ pairwise-disjoint trajectories connecting arbitrary distinct initial and target
  configurations in $\mathbb{R}^d$ ($d \ge 3$).
- `Papers.arxiv_2607_21112.contDiffOn_matrix_inv_apply`: $C^m$ regularity of entries of
  $P(t)^{-1}$ for a $C^m$ matrix family with nonvanishing determinant on $s \subseteq \mathbb{R}$.
- `Papers.arxiv_2607_21112.lipschitzWith_g0`,
  `Papers.arxiv_2607_21112.lipschitzWith_kernelG0`,
  `Papers.arxiv_2607_21112.lipschitzWith_neuralInterpolant`, and
  `Papers.arxiv_2607_21112.eqOn_of_isNeuralODESolution_neuralInterpolant`: global Lipschitz bounds
  and initial-value uniqueness for the neural ODE $y'(t) = L y(t) + F(t, y(t))$ on $[0, T]$.

## Source correspondence

- Section 4:
  `Papers.arxiv_2607_21112.c1NormOn`,
  `Papers.arxiv_2607_21112.ensembleC1Norm`,
  `Papers.arxiv_2607_21112.exists_uniform_separation_of_pairwise_disjoint`,
  `Papers.arxiv_2607_21112.parabolaTraj`,
  `Papers.arxiv_2607_21112.exists_pairwise_disjoint_trajectories_of_three_le`,
  `Papers.arxiv_2607_21112.exists_interior_disjoint_trajectories_of_three_le`,
  `Papers.arxiv_2607_21112.contDiffOn_matrix_inv_apply`,
  `Papers.arxiv_2607_21112.eqOn_of_isNeuralODESolution_neuralInterpolant`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_21112

/-! ### Part 1: $C^1([0, T])$ norm on trajectories and ensemble maximum -/

/-- The $C^1([0, T])$ norm of a trajectory $y : \mathbb{R} \to (\mathrm{Fin}\, d \to \mathbb{R})$
on $[0, T]$, defined as
$\sup_{t \in [0, T]} \|y(t)\|_\infty + \sup_{t \in [0, T]} \|y'(t)\|_\infty$. -/
noncomputable def c1NormOn {d : ℕ} (T : ℝ) (y : ℝ → Fin d → ℝ) : ℝ :=
  sSup ((fun t ↦ ‖y t‖) '' Set.Icc 0 T) + sSup ((fun t ↦ ‖deriv y t‖) '' Set.Icc 0 T)

/-- Definitional unfolding of `c1NormOn`. -/
theorem c1NormOn_def {d : ℕ} (T : ℝ) (y : ℝ → Fin d → ℝ) :
    c1NormOn T y =
      sSup ((fun t ↦ ‖y t‖) '' Set.Icc 0 T) + sSup ((fun t ↦ ‖deriv y t‖) '' Set.Icc 0 T) := by
  rfl

/-- For a trajectory continuous on $[0, T]$, the set of state norms $\{ \|y(t)\|_\infty : t \in
[0, T] \}$ is bounded above. -/
theorem bddAbove_image_norm_Icc {d : ℕ} {T : ℝ} {y : ℝ → Fin d → ℝ}
    (hy : ContinuousOn y (Set.Icc 0 T)) :
    BddAbove ((fun t ↦ ‖y t‖) '' Set.Icc 0 T) :=
  (isCompact_Icc.image_of_continuousOn hy.norm).bddAbove

/-- For a trajectory with derivative continuous on $[0, T]$, the set of velocity norms
$\{ \|y'(t)\|_\infty : t \in [0, T] \}$ is bounded above. -/
theorem bddAbove_image_norm_deriv_Icc {d : ℕ} {T : ℝ} {y : ℝ → Fin d → ℝ}
    (hy' : ContinuousOn (deriv y) (Set.Icc 0 T)) :
    BddAbove ((fun t ↦ ‖deriv y t‖) '' Set.Icc 0 T) :=
  (isCompact_Icc.image_of_continuousOn hy'.norm).bddAbove

/-- Nonnegativity of the supremum of state norms on $[0, T]$ when $0 \le T$. -/
private lemma sSup_image_norm_nonneg {d : ℕ} {T : ℝ} (hT : 0 ≤ T) {f : ℝ → Fin d → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T)) :
    0 ≤ sSup ((fun t ↦ ‖f t‖) '' Set.Icc 0 T) :=
  (norm_nonneg (f 0)).trans
    (le_csSup (bddAbove_image_norm_Icc hf) ⟨0, ⟨le_refl 0, hT⟩, rfl⟩)

/-- Pointwise state bound $\|y(t)\|_\infty \le \|y\|_{C^1([0, T])}$ for $t \in [0, T]$. -/
theorem norm_le_c1NormOn {d : ℕ} {T : ℝ} (hT : 0 ≤ T) {y : ℝ → Fin d → ℝ}
    (hy : ContinuousOn y (Set.Icc 0 T)) (hy' : ContinuousOn (deriv y) (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖y t‖ ≤ c1NormOn T y := by
  rw [c1NormOn_def]
  have h1 : ‖y t‖ ≤ sSup ((fun s ↦ ‖y s‖) '' Set.Icc 0 T) :=
    le_csSup (bddAbove_image_norm_Icc hy) ⟨t, ht, rfl⟩
  have h2 : 0 ≤ sSup ((fun s ↦ ‖deriv y s‖) '' Set.Icc 0 T) :=
    sSup_image_norm_nonneg hT hy'
  linarith

/-- Pointwise derivative bound $\|y'(t)\|_\infty \le \|y\|_{C^1([0, T])}$ for $t \in [0, T]$. -/
theorem norm_deriv_le_c1NormOn {d : ℕ} {T : ℝ} (hT : 0 ≤ T) {y : ℝ → Fin d → ℝ}
    (hy : ContinuousOn y (Set.Icc 0 T)) (hy' : ContinuousOn (deriv y) (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖deriv y t‖ ≤ c1NormOn T y := by
  rw [c1NormOn_def]
  have h1 : 0 ≤ sSup ((fun s ↦ ‖y s‖) '' Set.Icc 0 T) :=
    sSup_image_norm_nonneg hT hy
  have h2 : ‖deriv y t‖ ≤ sSup ((fun s ↦ ‖deriv y s‖) '' Set.Icc 0 T) :=
    le_csSup (bddAbove_image_norm_deriv_Icc hy') ⟨t, ht, rfl⟩
  linarith

/-- Nonnegativity of `c1NormOn T y` when $0 \le T$ and both $y$ and $y'$ are continuous on
$[0, T]$. -/
theorem c1NormOn_nonneg {d : ℕ} {T : ℝ} (hT : 0 ≤ T) {y : ℝ → Fin d → ℝ}
    (hy : ContinuousOn y (Set.Icc 0 T)) (hy' : ContinuousOn (deriv y) (Set.Icc 0 T)) :
    0 ≤ c1NormOn T y :=
  (norm_nonneg (y 0)).trans (norm_le_c1NormOn hT hy hy' ⟨le_refl 0, hT⟩)

/-- Pointwise bound on the ODE forcing defect $\|y'(t) - L(y(t))\|_\infty \le
(1 + \|L\|_{\mathrm{op}}) \|y\|_{C^1([0, T])}$ for any linear operator $L$ on
$\mathrm{Fin}\, d \to \mathbb{R}$. -/
theorem norm_deriv_sub_linearMap_le {d : ℕ} (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    {T : ℝ} (hT : 0 ≤ T) {y : ℝ → Fin d → ℝ}
    (hy : ContinuousOn y (Set.Icc 0 T)) (hy' : ContinuousOn (deriv y) (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖deriv y t - L (y t)‖ ≤ (1 + ‖LinearMap.toContinuousLinearMap L‖) * c1NormOn T y := by
  have hL : ‖L (y t)‖ ≤ ‖LinearMap.toContinuousLinearMap L‖ * ‖y t‖ := by
    simpa [LinearMap.coe_toContinuousLinearMap'] using
      (LinearMap.toContinuousLinearMap L).le_opNorm (y t)
  have hy_le := norm_le_c1NormOn hT hy hy' ht
  have hy'_le := norm_deriv_le_c1NormOn hT hy hy' ht
  have hL_nn : 0 ≤ ‖LinearMap.toContinuousLinearMap L‖ := norm_nonneg _
  calc
    ‖deriv y t - L (y t)‖ ≤ ‖deriv y t‖ + ‖L (y t)‖ := norm_sub_le _ _
    _ ≤ c1NormOn T y + ‖LinearMap.toContinuousLinearMap L‖ * c1NormOn T y := by
      have hmul : ‖LinearMap.toContinuousLinearMap L‖ * ‖y t‖ ≤
          ‖LinearMap.toContinuousLinearMap L‖ * c1NormOn T y :=
        mul_le_mul_of_nonneg_left hy_le hL_nn
      linarith
    _ = (1 + ‖LinearMap.toContinuousLinearMap L‖) * c1NormOn T y := by ring

/-- Maximum $C^1([0, T])$ norm across an $N$-tuple of desired trajectories, defined as the
$\ell_\infty$ norm of $j \mapsto \|y^j\|_{C^1([0, T])}$. -/
noncomputable def ensembleC1Norm {N d : ℕ} (T : ℝ) (y : Fin N → ℝ → Fin d → ℝ) : ℝ :=
  ‖fun j : Fin N ↦ c1NormOn T (y j)‖

/-- Definitional unfolding of `ensembleC1Norm`. -/
theorem ensembleC1Norm_def {N d : ℕ} (T : ℝ) (y : Fin N → ℝ → Fin d → ℝ) :
    ensembleC1Norm T y = ‖fun j : Fin N ↦ c1NormOn T (y j)‖ := by
  rfl

/-- `ensembleC1Norm T y` is always nonnegative. -/
theorem ensembleC1Norm_nonneg {N d : ℕ} (T : ℝ) (y : Fin N → ℝ → Fin d → ℝ) :
    0 ≤ ensembleC1Norm T y :=
  norm_nonneg _

/-- Each individual trajectory norm `c1NormOn T (y j)` is bounded above by `ensembleC1Norm T y`. -/
theorem c1NormOn_le_ensembleC1Norm {N d : ℕ} {T : ℝ} (y : Fin N → ℝ → Fin d → ℝ) (j : Fin N) :
    c1NormOn T (y j) ≤ ensembleC1Norm T y := by
  rw [ensembleC1Norm_def]
  have hpi := norm_le_pi_norm (fun k : Fin N ↦ c1NormOn T (y k)) j
  rw [Real.norm_eq_abs] at hpi
  exact (le_abs_self _).trans hpi

/-- For any $N \ge 1$ and trajectories with nonnegative `c1NormOn`, the maximum `ensembleC1Norm T y`
is attained at some ensemble index $j \in \mathrm{Fin}\, N$. -/
theorem exists_c1NormOn_eq_ensembleC1Norm {N d : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 ≤ T)
    {y : Fin N → ℝ → Fin d → ℝ}
    (hy : ∀ j, ContinuousOn (y j) (Set.Icc 0 T))
    (hy' : ∀ j, ContinuousOn (deriv (y j)) (Set.Icc 0 T)) :
    ∃ j : Fin N, c1NormOn T (y j) = ensembleC1Norm T y := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ hne fun k ↦ ‖c1NormOn T (y k)‖₊
  refine ⟨j, ?_⟩
  rw [ensembleC1Norm_def, Pi.norm_def, hj, coe_nnNorm, Real.norm_eq_abs,
    abs_of_nonneg (c1NormOn_nonneg hT (hy j) (hy' j))]

/-! ### Part 2: Uniform positive separation on `[0, T]` for pairwise disjoint trajectories -/

private lemma continuousOn_min_real {S : Set ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    ContinuousOn (fun t ↦ min (f t) (g t)) S := by
  have heq : (fun t ↦ min (f t) (g t)) = fun t ↦ (f t + g t - |f t - g t|) / 2 := by
    ext t
    rcases le_total (f t) (g t) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  rw [heq]
  exact ((hf.add hg).sub (hf.sub hg).abs).div_const 2

private lemma continuousOn_finset_inf' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {S : Set ℝ} {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun t ↦ s.inf' hs (fun i ↦ f i t)) S := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    simp_rw [Finset.inf'_cons ht]
    exact continuousOn_min_real (hf a (Finset.mem_cons_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma le_finset_inf'_real {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {g : ι → ℝ} {c : ℝ} (h : ∀ i ∈ s, c ≤ g i) : c ≤ s.inf' hs g := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using h a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    rw [Finset.inf'_cons ht]
    exact le_min (h a (Finset.mem_cons_self a t)) (ih fun i hi ↦ h i (Finset.mem_cons_of_mem hi))

private lemma finset_inf'_le_real {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (g : ι → ℝ) {i : ι} (hi : i ∈ s) : s.inf' hs g ≤ g i := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    rw [Finset.mem_singleton.mp hi]
    simp
  | cons a t ha ht ih =>
    rw [Finset.inf'_cons ht]
    rcases Finset.mem_cons.mp hi with rfl | hit
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hit)

/-- Continuity of `t ↦ minPairwiseDist hN (fun j ↦ y j t)` on `[0, T]` for continuous
trajectories `y`. -/
theorem continuousOn_minPairwiseDist {N d : ℕ} (hN : 2 ≤ N) {T : ℝ}
    {y : Fin N → ℝ → Fin d → ℝ} (hy : ∀ j, ContinuousOn (y j) (Set.Icc 0 T)) :
    ContinuousOn (fun t ↦ minPairwiseDist hN (fun j ↦ y j t)) (Set.Icc 0 T) := by
  have hne : ((Finset.univ : Finset (Fin N)).offDiag).Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
        Fin.ne_of_val_ne (by norm_num)⟩⟩
  have hcont_inf : ContinuousOn
      (fun t ↦ ((Finset.univ : Finset (Fin N)).offDiag).inf' hne
        (fun p ↦ ‖y p.1 t - y p.2 t‖)) (Set.Icc 0 T) :=
    continuousOn_finset_inf' hne fun p _ ↦ ((hy p.1).sub (hy p.2)).norm
  refine hcont_inf.congr fun t _ ↦ ?_
  apply le_antisymm
  · exact le_finset_inf'_real hne fun p hp ↦
      minPairwiseDist_le_norm_sub hN (fun j ↦ y j t) (Finset.mem_offDiag.mp hp).2.2
  · exact (le_minPairwiseDist_iff hN).mpr fun j k hjk ↦
      finset_inf'_le_real hne (fun p ↦ ‖y p.1 t - y p.2 t‖) (i := (j, k))
        (Finset.mem_offDiag.mpr ⟨Finset.mem_univ j, Finset.mem_univ k, hjk⟩)

/-- Uniform positive pairwise separation on $[0, T]$: if $N$ continuous trajectories
$y^1, \ldots, y^N$ on $[0, T]$ are pairwise disjoint at every $t \in [0, T]$, then there exists
$\Delta > 0$ such that $\|y^j(t) - y^k(t)\|_\infty \ge 2 \Delta$ for all $t \in [0, T]$ and all
$j \neq k$. -/
theorem exists_uniform_separation_of_pairwise_disjoint {N d : ℕ} {T : ℝ}
    {y : Fin N → ℝ → Fin d → ℝ}
    (hy : ∀ j, ContinuousOn (y j) (Set.Icc 0 T))
    (hdisj : ∀ t ∈ Set.Icc 0 T, ∀ j k : Fin N, j ≠ k → y j t ≠ y k t) :
    ∃ Δ > 0, ∀ t ∈ Set.Icc 0 T, ∀ j k : Fin N, j ≠ k → 2 * Δ ≤ ‖y j t - y k t‖ := by
  by_cases hN : 2 ≤ N
  · by_cases hT : 0 ≤ T
    · have hne : (Set.Icc (0 : ℝ) T).Nonempty := ⟨0, le_refl 0, hT⟩
      have hcont := continuousOn_minPairwiseDist hN hy
      obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont
      have hinj₀ : Function.Injective (fun j ↦ y j t₀) := by
        intro j k hjk
        by_contra hne_jk
        exact hdisj t₀ ht₀ j k hne_jk hjk
      have hm_pos : 0 < minPairwiseDist hN (fun j ↦ y j t₀) :=
        (minPairwiseDist_pos_iff hN).mpr hinj₀
      refine ⟨minPairwiseDist hN (fun j ↦ y j t₀) / 2, half_pos hm_pos, fun t ht j k hjk ↦ ?_⟩
      have hle1 : minPairwiseDist hN (fun l ↦ y l t₀) ≤ minPairwiseDist hN (fun l ↦ y l t) :=
        hmin ht
      have hle2 : minPairwiseDist hN (fun l ↦ y l t) ≤ ‖y j t - y k t‖ :=
        minPairwiseDist_le_norm_sub hN (fun l ↦ y l t) hjk
      linarith
    · refine ⟨1, zero_lt_one, fun t ht _ _ _ ↦ ?_⟩
      exact absurd (ht.1.trans ht.2) hT
  · refine ⟨1, zero_lt_one, fun _ _ j k hjk ↦ ?_⟩
    exact absurd (Fin.ext (by omega)) hjk

/-! ### Part 3: Smooth pairwise-disjoint trajectories in $\mathbb{R}^d$ ($d \ge 3$) -/

/-- A finite collection of proper linear subspaces of a real vector space cannot cover the whole
space: there exists a vector outside every subspace in the collection. -/
private lemma exists_notMem_finset_submodules {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (s : Finset ι) (S : ι → Submodule ℝ V) (hS : ∀ i ∈ s, S i ≠ ⊤) :
    ∃ u : V, ∀ i ∈ s, u ∉ S i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | @insert a s ha ih =>
    obtain ⟨u₀, hu₀⟩ := ih (fun i hi ↦ hS i (Finset.mem_insert_of_mem hi))
    by_cases hmem : u₀ ∈ S a
    · have hex_v : ∃ v : V, v ∉ S a := by
        by_contra hall
        push Not at hall
        exact hS a (Finset.mem_insert_self a s) (Submodule.eq_top_iff'.mpr hall)
      obtain ⟨v, hv⟩ := hex_v
      have hfin_i : ∀ i ∈ s, {t : ℝ | u₀ + t • v ∈ S i}.Finite := by
        intro i hi
        refine Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ ↦ ?_
        by_contra hne
        have hsub : (t₁ - t₂) • v ∈ S i := by
          have := (S i).sub_mem ht₁ ht₂
          rwa [add_sub_add_left_eq_sub, ← sub_smul] at this
        have hv_mem : v ∈ S i := by
          have := (S i).smul_mem (t₁ - t₂)⁻¹ hsub
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
        have hu₀_mem : u₀ ∈ S i := by
          have := (S i).sub_mem ht₁ ((S i).smul_mem t₁ hv_mem)
          rwa [add_sub_cancel_right] at this
        exact hu₀ i hi hu₀_mem
      have hbad : ({(0 : ℝ)} ∪ ⋃ i ∈ s, {t : ℝ | u₀ + t • v ∈ S i}).Finite :=
        (Set.finite_singleton 0).union (s.finite_toSet.biUnion hfin_i)
      obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff hbad).nonempty
      have ht_ne : t ≠ 0 := fun h0 ↦ ht.2 (Or.inl (Set.mem_singleton_iff.mpr h0))
      refine ⟨u₀ + t • v, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · intro hcomb
        have htv : t • v ∈ S i := by
          have := (S i).sub_mem hcomb hmem
          rwa [add_sub_cancel_left] at this
        have hv_mem : v ∈ S i := by
          have := (S i).smul_mem t⁻¹ htv
          rwa [smul_smul, inv_mul_cancel₀ ht_ne, one_smul] at this
        exact hv hv_mem
      · intro hcomb
        exact ht.2 (Or.inr (Set.mem_iUnion₂.mpr ⟨i, his, hcomb⟩))
    · refine ⟨u₀, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hmem
      · exact hu₀ i his

/-- Explicit quadratic trajectory connecting $y_0^j$ at $t = 0$ to $y_T^j$ at $t = T$ with
transverse separation vector $j \cdot u$:
$$y^j(t) = \left(1 - \frac{t}{T}\right) y_0^j + \frac{t}{T} y_T^j
+ \frac{t}{T}\left(1 - \frac{t}{T}\right) j \, u.$$ -/
noncomputable def parabolaTraj {N d : ℕ} (T : ℝ) (y₀ yT : Fin N → Fin d → ℝ)
    (u : Fin d → ℝ) (j : Fin N) (t : ℝ) : Fin d → ℝ :=
  (1 - t / T) • y₀ j + (t / T) • yT j + ((t / T) * (1 - t / T) * (j : ℝ)) • u

/-- Definitional unfolding of `parabolaTraj`. -/
theorem parabolaTraj_def {N d : ℕ} (T : ℝ) (y₀ yT : Fin N → Fin d → ℝ)
    (u : Fin d → ℝ) (j : Fin N) (t : ℝ) :
    parabolaTraj T y₀ yT u j t =
      (1 - t / T) • y₀ j + (t / T) • yT j + ((t / T) * (1 - t / T) * (j : ℝ)) • u := by
  rfl

/-- Initial value of `parabolaTraj`: $y^j(0) = y_0^j$. -/
@[simp]
theorem parabolaTraj_zero {N d : ℕ} (T : ℝ) (y₀ yT : Fin N → Fin d → ℝ)
    (u : Fin d → ℝ) (j : Fin N) :
    parabolaTraj T y₀ yT u j 0 = y₀ j := by
  simp [parabolaTraj_def]

/-- Terminal value of `parabolaTraj`: $y^j(T) = y_T^j$ whenever $T \neq 0$. -/
@[simp]
theorem parabolaTraj_T {N d : ℕ} {T : ℝ} (hT : T ≠ 0) (y₀ yT : Fin N → Fin d → ℝ)
    (u : Fin d → ℝ) (j : Fin N) :
    parabolaTraj T y₀ yT u j T = yT j := by
  simp [parabolaTraj_def, div_self hT]

/-- Smoothness ($C^\infty$) of `parabolaTraj T y₀ yT u j` on $\mathbb{R}$. -/
theorem contDiff_parabolaTraj {N d : ℕ} (T : ℝ) (y₀ yT : Fin N → Fin d → ℝ)
    (u : Fin d → ℝ) (j : Fin N) {m : WithTop ℕ∞} :
    ContDiff ℝ m (parabolaTraj T y₀ yT u j) := by
  have heq : parabolaTraj T y₀ yT u j = fun t ↦
      (1 - t / T) • y₀ j + (t / T) • yT j + ((t / T) * (1 - t / T) * (j : ℝ)) • u :=
    funext (parabolaTraj_def T y₀ yT u j)
  rw [heq]
  have hs : ContDiff ℝ m (fun t : ℝ ↦ t / T) := contDiff_id.div_const T
  have h1s : ContDiff ℝ m (fun t : ℝ ↦ 1 - t / T) := contDiff_const.sub hs
  exact ((h1s.smul contDiff_const).add (hs.smul contDiff_const)).add
    (((hs.mul h1s).mul contDiff_const).smul contDiff_const)

/-- For $d \ge 3$ and $T > 0$, any $N$ pairwise distinct initial states $y_0^1, \ldots, y_0^N \in
\mathbb{R}^d$ and any $N$ target states $y_T^1, \ldots, y_T^N \in \mathbb{R}^d$ (not necessarily
distinct) can be joined by $C^\infty$ trajectories that are pairwise disjoint on $[0, T)$. -/
theorem exists_interior_disjoint_trajectories_of_three_le {N d : ℕ} (hd : 3 ≤ d) {T : ℝ}
    (hT : 0 < T) {y₀ : Fin N → Fin d → ℝ} (hy₀ : Function.Injective y₀)
    (yT : Fin N → Fin d → ℝ) :
    ∃ y : Fin N → ℝ → Fin d → ℝ,
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (y j)) ∧
      (∀ j, y j 0 = y₀ j) ∧
      (∀ j, y j T = yT j) ∧
      (∀ t ∈ Set.Ico 0 T, ∀ j k : Fin N, j ≠ k → y j t ≠ y k t) := by
  let S : Fin N × Fin N → Submodule ℝ (Fin d → ℝ) := fun p ↦
    Submodule.span ℝ ({y₀ p.1 - y₀ p.2, yT p.1 - yT p.2} : Set (Fin d → ℝ))
  have hproper : ∀ p ∈ (Finset.univ : Finset (Fin N)).offDiag, S p ≠ ⊤ := by
    intro p _ htop
    have hfin_top : Module.finrank ℝ (S p) = d := by
      rw [htop, finrank_top, Module.finrank_fin_fun]
    let fs : Finset (Fin d → ℝ) := {y₀ p.1 - y₀ p.2, yT p.1 - yT p.2}
    have hcard : fs.card ≤ 2 := Finset.card_le_two
    have hle2 : Module.finrank ℝ (S p) ≤ 2 := by
      have hspan : S p = Submodule.span ℝ (fs : Set (Fin d → ℝ)) := by
        simp [S, fs]
      rw [hspan]
      have hle : Module.finrank ℝ (Submodule.span ℝ (fs : Set (Fin d → ℝ))) ≤ fs.card := by
        simpa using finrank_span_le_card (R := ℝ) (fs : Set (Fin d → ℝ))
      exact hle.trans hcard
    omega
  obtain ⟨u, hu⟩ := exists_notMem_finset_submodules (Finset.univ : Finset (Fin N)).offDiag S hproper
  refine ⟨parabolaTraj T y₀ yT u, fun j ↦ contDiff_parabolaTraj T y₀ yT u j,
    fun j ↦ parabolaTraj_zero T y₀ yT u j, fun j ↦ parabolaTraj_T hT.ne' y₀ yT u j, ?_⟩
  intro t ht j k hjk heq
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp only [parabolaTraj_zero] at heq
    exact hjk (hy₀ heq)
  · set s : ℝ := t / T
    have hs_pos : 0 < s := div_pos ht_pos hT
    have hs_lt : s < 1 := (div_lt_one hT).mpr ht.2
    have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_lt
    have hjk_real : ((j : ℝ) - (k : ℝ)) ≠ 0 := by
      intro h0
      have hval : (j : ℕ) = (k : ℕ) := by exact_mod_cast sub_eq_zero.mp h0
      exact hjk (Fin.ext hval)
    have hcoeff_ne : s * (1 - s) * ((j : ℝ) - (k : ℝ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hs_pos.ne' h1s_pos.ne') hjk_real
    have hdiff : parabolaTraj T y₀ yT u j t - parabolaTraj T y₀ yT u k t = 0 :=
      sub_eq_zero.mpr heq
    have hcomb : (s * (1 - s) * ((j : ℝ) - (k : ℝ))) • u =
        (-(1 - s)) • (y₀ j - y₀ k) + (-s) • (yT j - yT k) := by
      ext i
      have hi := congr_fun hdiff i
      simp only [parabolaTraj_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hi ⊢
      change (s * (1 - s) * ((j : ℝ) - (k : ℝ))) * u i =
        -(1 - s) * (y₀ j i - y₀ k i) + -s * (yT j i - yT k i)
      dsimp only [s] at hi ⊢
      linarith
    have hmem_span : (s * (1 - s) * ((j : ℝ) - (k : ℝ))) • u ∈ S (j, k) := by
      rw [hcomb]
      refine (S (j, k)).add_mem ?_ ?_
      · exact (S (j, k)).smul_mem _ (Submodule.subset_span (Set.mem_insert _ _))
      · exact (S (j, k)).smul_mem _
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hu_mem : u ∈ S (j, k) := by
      have := (S (j, k)).smul_mem (s * (1 - s) * ((j : ℝ) - (k : ℝ)))⁻¹ hmem_span
      rwa [smul_smul, inv_mul_cancel₀ hcoeff_ne, one_smul] at this
    exact hu (j, k) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ j, Finset.mem_univ k, hjk⟩) hu_mem

/-- For $d \ge 3$ and $T > 0$, any $N$ pairwise distinct initial states $y_0^1, \ldots, y_0^N \in
\mathbb{R}^d$ and any $N$ pairwise distinct target states $y_T^1, \ldots, y_T^N \in \mathbb{R}^d$
can be joined by $C^\infty$ trajectories that are pairwise disjoint at every $t \in [0, T]$. -/
theorem exists_pairwise_disjoint_trajectories_of_three_le {N d : ℕ} (hd : 3 ≤ d) {T : ℝ}
    (hT : 0 < T) {y₀ yT : Fin N → Fin d → ℝ}
    (hy₀ : Function.Injective y₀) (hyT : Function.Injective yT) :
    ∃ y : Fin N → ℝ → Fin d → ℝ,
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (y j)) ∧
      (∀ j, y j 0 = y₀ j) ∧
      (∀ j, y j T = yT j) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ j k : Fin N, j ≠ k → y j t ≠ y k t) := by
  obtain ⟨y, hsmooth, h0, hT_eq, hdisj⟩ :=
    exists_interior_disjoint_trajectories_of_three_le hd hT hy₀ yT
  refine ⟨y, hsmooth, h0, hT_eq, fun t ht j k hjk ↦ ?_⟩
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
  · rw [hT_eq j, hT_eq k]
    exact hyT.ne hjk
  · exact hdisj t ⟨ht.1, ht_lt⟩ j k hjk

/-! ### Part 4: $C^m$ regularity of matrix determinant, adjugate, and inverse -/

private lemma contDiffOn_finset_prod {ι : Type*} {s : Set ℝ} {m : WithTop ℕ∞}
    (t : Finset ι) {f : ι → ℝ → ℝ} (hf : ∀ i ∈ t, ContDiffOn ℝ m (f i) s) :
    ContDiffOn ℝ m (fun x ↦ ∏ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (contDiffOn_const (c := (1 : ℝ)))
  | @insert a t ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- If every entry $t \mapsto P(t)_{k j}$ of an $N \times N$ real matrix family is $C^m$ on $s$,
then $t \mapsto \det P(t)$ is $C^m$ on $s$. -/
theorem contDiffOn_matrix_det {N : ℕ} {s : Set ℝ} {m : WithTop ℕ∞}
    {P : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hP : ∀ k j : Fin N, ContDiffOn ℝ m (fun t ↦ P t k j) s) :
    ContDiffOn ℝ m (fun t ↦ (P t).det) s := by
  have heq : (fun t ↦ (P t).det) =
      fun t ↦ ∑ σ : Equiv.Perm (Fin N),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : Fin N, P t (σ j) j := by
    ext t
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul ?_
  exact contDiffOn_finset_prod Finset.univ fun j _ ↦ hP (σ j) j

/-- If every entry $t \mapsto P(t)_{k j}$ of an $N \times N$ real matrix family is $C^m$ on $s$,
then every entry $t \mapsto (\mathrm{adjugate}\, P(t))_{i j}$ is $C^m$ on $s$. -/
theorem contDiffOn_matrix_adjugate_apply {N : ℕ} {s : Set ℝ} {m : WithTop ℕ∞}
    {P : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hP : ∀ k j : Fin N, ContDiffOn ℝ m (fun t ↦ P t k j) s) (i j : Fin N) :
    ContDiffOn ℝ m (fun t ↦ (P t).adjugate i j) s := by
  have heq : (fun t ↦ (P t).adjugate i j) =
      fun t ↦ ((P t).updateRow j (Pi.single i (1 : ℝ))).det := by
    ext t
    exact Matrix.adjugate_apply (P t) i j
  rw [heq]
  refine contDiffOn_matrix_det fun r c ↦ ?_
  by_cases hr : r = j
  · subst hr
    have hconst : (fun t ↦ ((P t).updateRow r (Pi.single i (1 : ℝ))) r c) =
        fun _ ↦ (Pi.single (M := fun _ : Fin N ↦ ℝ) i (1 : ℝ)) c := by
      ext t
      simp
    rw [hconst]
    exact contDiffOn_const
  · have hentry : (fun t ↦ ((P t).updateRow j (Pi.single i (1 : ℝ))) r c) =
        fun t ↦ P t r c := by
      ext t
      simp [Matrix.updateRow_apply, hr]
    rw [hentry]
    exact hP r c

/-- If every entry $t \mapsto P(t)_{k j}$ of an $N \times N$ real matrix family is $C^m$ on $s$ and
$\det P(t) \neq 0$ for all $t \in s$, then every entry $t \mapsto (P(t)^{-1})_{i j}$ is $C^m$ on
$s$. -/
theorem contDiffOn_matrix_inv_apply {N : ℕ} {s : Set ℝ} {m : WithTop ℕ∞}
    {P : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hP : ∀ k j : Fin N, ContDiffOn ℝ m (fun t ↦ P t k j) s)
    (hdet : ∀ t ∈ s, (P t).det ≠ 0) (i j : Fin N) :
    ContDiffOn ℝ m (fun t ↦ (P t)⁻¹ i j) s := by
  have heq : (fun t ↦ (P t)⁻¹ i j) =
      fun t ↦ ((P t).det)⁻¹ * (P t).adjugate i j := by
    ext t
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [heq]
  exact ((contDiffOn_matrix_det hP).inv hdet).mul (contDiffOn_matrix_adjugate_apply hP i j)

/-! ### Part 5: Global Lipschitz bounds and neural ODE uniqueness -/

/-- For every $h > 0$, $x \mapsto g_0(x, h)$ is globally $2$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_g0 {h : ℝ} (hh : 0 < h) :
    LipschitzWith 2 (fun x ↦ g0 x h) := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hasDerivAt_g0 hh.ne' x).differentiableAt) ?_
  intro x
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_ofNat]
  have h1 := abs_deriv_g0_le hh x
  have h2 : g0 x h ≤ 1 := g0_le_one hh x
  have h3 : 0 ≤ g0 x h := g0_nonneg hh x
  have h4 : |Real.tanh (2 * x)| ≤ 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos (2 * x)),
      div_le_one (Real.cosh_pos (2 * x))]
    have hsq := Real.cosh_sq_sub_sinh_sq (2 * x)
    have hch : 0 < Real.cosh (2 * x) := Real.cosh_pos (2 * x)
    nlinarith [sq_abs (Real.sinh (2 * x))]
  have h5 : 0 ≤ |Real.tanh (2 * x)| := abs_nonneg _
  nlinarith

/-- For $h_1 > 0$ and $h_2 > 0$, the localized kernel $y \mapsto G_0(y, z)$ is globally Lipschitz on
$\mathrm{Fin}\, d \to \mathbb{R}$ (with respect to the $\ell_\infty$ norm) with Lipschitz constant
$4 d |\gamma_1| |\gamma_2|$, independent of the center $z$. -/
theorem lipschitzWith_kernelG0 {d : ℕ} {γ₁ h₁ γ₂ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (z : Fin d → ℝ) :
    LipschitzWith (Real.toNNReal (4 * (d : ℝ) * |γ₁| * |γ₂|))
      (fun y ↦ kernelG0 γ₁ h₁ γ₂ h₂ y z) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro y₁ y₂
  rw [Real.coe_toNNReal _ (by positivity)]
  have hg2 := (lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_g0 hh₂))
    (γ₂ * (innerSum γ₁ h₁ y₁ z - (d : ℝ))) (γ₂ * (innerSum γ₁ h₁ y₂ z - (d : ℝ)))
  have hinner_diff : |innerSum γ₁ h₁ y₁ z - innerSum γ₁ h₁ y₂ z| ≤
      2 * (d : ℝ) * |γ₁| * ‖y₁ - y₂‖ := by
    rw [innerSum_def, innerSum_def, ← Finset.sum_sub_distrib]
    calc
      |∑ j : Fin d, (g0 (γ₁ * (y₁ j - z j)) h₁ - g0 (γ₁ * (y₂ j - z j)) h₁)|
        ≤ ∑ j : Fin d, |g0 (γ₁ * (y₁ j - z j)) h₁ - g0 (γ₁ * (y₂ j - z j)) h₁| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin d, (2 * |γ₁| * ‖y₁ - y₂‖) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hg1 := (lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_g0 hh₁))
            (γ₁ * (y₁ j - z j)) (γ₁ * (y₂ j - z j))
          rw [Real.dist_eq, Real.dist_eq] at hg1
          have hsub : γ₁ * (y₁ j - z j) - γ₁ * (y₂ j - z j) = γ₁ * (y₁ j - y₂ j) := by ring
          rw [hsub, abs_mul] at hg1
          have hcoord : |y₁ j - y₂ j| ≤ ‖y₁ - y₂‖ := by
            simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (y₁ - y₂) j
          have hmul : |γ₁| * |y₁ j - y₂ j| ≤ |γ₁| * ‖y₁ - y₂‖ :=
            mul_le_mul_of_nonneg_left hcoord (abs_nonneg γ₁)
          norm_num at hg1 ⊢
          linarith
      _ = 2 * (d : ℝ) * |γ₁| * ‖y₁ - y₂‖ := by
          simp [Finset.sum_const]
          ring
  rw [kernelG0_def, kernelG0_def]
  rw [Real.dist_eq, Real.dist_eq] at hg2
  have harg : γ₂ * (innerSum γ₁ h₁ y₁ z - (d : ℝ)) - γ₂ * (innerSum γ₁ h₁ y₂ z - (d : ℝ)) =
      γ₂ * (innerSum γ₁ h₁ y₁ z - innerSum γ₁ h₁ y₂ z) := by ring
  rw [harg, abs_mul] at hg2
  have hmul2 : |γ₂| * |innerSum γ₁ h₁ y₁ z - innerSum γ₁ h₁ y₂ z| ≤
      |γ₂| * (2 * (d : ℝ) * |γ₁| * ‖y₁ - y₂‖) :=
    mul_le_mul_of_nonneg_left hinner_diff (abs_nonneg γ₂)
  rw [Real.dist_eq, dist_eq_norm]
  calc
    |g0 (γ₂ * (innerSum γ₁ h₁ y₁ z - (d : ℝ))) h₂ -
        g0 (γ₂ * (innerSum γ₁ h₁ y₂ z - (d : ℝ))) h₂|
      ≤ (2 : ℝ) * (|γ₂| * |innerSum γ₁ h₁ y₁ z - innerSum γ₁ h₁ y₂ z|) := by
        simpa using hg2
    _ ≤ (2 : ℝ) * (|γ₂| * (2 * (d : ℝ) * |γ₁| * ‖y₁ - y₂‖)) := by linarith
    _ = (4 * (d : ℝ) * |γ₁| * |γ₂|) * ‖y₁ - y₂‖ := by ring

/-- For $h_1 > 0$ and $h_2 > 0$, `neuralInterpolant γ₁ h₁ γ₂ h₂ z w` is globally Lipschitz on
$\mathrm{Fin}\, d \to \mathbb{R}$ with Lipschitz constant
$4 d |\gamma_1| |\gamma_2| N \|w\|_\infty$. -/
theorem lipschitzWith_neuralInterpolant {N d : ℕ} {γ₁ h₁ γ₂ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (z w : Fin N → Fin d → ℝ) :
    LipschitzWith (Real.toNNReal (4 * (d : ℝ) * |γ₁| * |γ₂| * (N : ℝ) * ‖w‖))
      (neuralInterpolant γ₁ h₁ γ₂ h₂ z w) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro y₁ y₂
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
  have hnonneg : 0 ≤ (4 * (d : ℝ) * |γ₁| * |γ₂| * (N : ℝ) * ‖w‖) * ‖y₁ - y₂‖ := by positivity
  refine (pi_norm_le_iff_of_nonneg hnonneg).mpr fun i ↦ ?_
  rw [Pi.sub_apply, neuralInterpolant_apply, neuralInterpolant_apply, ← Finset.sum_sub_distrib,
    Real.norm_eq_abs]
  calc
    |∑ j : Fin N, (kernelG0 γ₁ h₁ γ₂ h₂ y₁ (z j) * w j i -
        kernelG0 γ₁ h₁ γ₂ h₂ y₂ (z j) * w j i)|
      ≤ ∑ j : Fin N, |kernelG0 γ₁ h₁ γ₂ h₂ y₁ (z j) * w j i -
          kernelG0 γ₁ h₁ γ₂ h₂ y₂ (z j) * w j i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin N, (4 * (d : ℝ) * |γ₁| * |γ₂| * ‖w‖ * ‖y₁ - y₂‖) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hfac : kernelG0 γ₁ h₁ γ₂ h₂ y₁ (z j) * w j i -
            kernelG0 γ₁ h₁ γ₂ h₂ y₂ (z j) * w j i =
            (kernelG0 γ₁ h₁ γ₂ h₂ y₁ (z j) - kernelG0 γ₁ h₁ γ₂ h₂ y₂ (z j)) * w j i := by ring
        rw [hfac, abs_mul]
        have hk := (lipschitzWith_iff_dist_le_mul.mp
          (lipschitzWith_kernelG0 (γ₁ := γ₁) (γ₂ := γ₂) hh₁ hh₂ (z j))) y₁ y₂
        rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm] at hk
        have hwj : |w j i| ≤ ‖w‖ := by
          have h1 : ‖w j i‖ ≤ ‖w j‖ := norm_le_pi_norm (w j) i
          have h2 : ‖w j‖ ≤ ‖w‖ := norm_le_pi_norm w j
          simpa [Real.norm_eq_abs] using h1.trans h2
        have hmul := mul_le_mul hk hwj (abs_nonneg _) (by positivity)
        calc
          |kernelG0 γ₁ h₁ γ₂ h₂ y₁ (z j) - kernelG0 γ₁ h₁ γ₂ h₂ y₂ (z j)| * |w j i|
            ≤ (4 * (d : ℝ) * |γ₁| * |γ₂| * ‖y₁ - y₂‖) * ‖w‖ := hmul
          _ = 4 * (d : ℝ) * |γ₁| * |γ₂| * ‖w‖ * ‖y₁ - y₂‖ := by ring
    _ = (4 * (d : ℝ) * |γ₁| * |γ₂| * (N : ℝ) * ‖w‖) * ‖y₁ - y₂‖ := by
        simp [Finset.sum_const]
        ring

/-- Uniqueness of solutions of the neural ODE $y'(t) = L(y(t)) + F(t, y(t))$ on $[0, T]$ when
$F(t, \cdot)$ is uniformly Lipschitz on $[0, T)$. -/
theorem eqOn_of_isNeuralODESolution_of_lipschitz {d : ℕ}
    {L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)} {F : ℝ → (Fin d → ℝ) → (Fin d → ℝ)} {T : ℝ} {K : NNReal}
    (hF : ∀ t ∈ Set.Ico 0 T, LipschitzWith K (F t))
    {y₁ y₂ : ℝ → Fin d → ℝ}
    (hy₁ : IsNeuralODESolution L F T y₁) (hy₂ : IsNeuralODESolution L F T y₂)
    (h0 : y₁ 0 = y₂ 0) :
    Set.EqOn y₁ y₂ (Set.Icc 0 T) := by
  let Lc := LinearMap.toContinuousLinearMap L
  have hLip : ∀ t ∈ Set.Ico 0 T, LipschitzOnWith (‖Lc‖₊ + K) (fun y ↦ L y + F t y) Set.univ := by
    intro t ht
    have hL_lip : LipschitzWith ‖Lc‖₊ (fun y ↦ L y) := by
      simpa [Lc, LinearMap.coe_toContinuousLinearMap'] using Lc.lipschitzWith
    exact (hL_lip.add (hF t ht)).lipschitzOnWith
  have hmem : ∀ t ∈ Set.Ico (0 : ℝ) T, Set.Icc (0 : ℝ) T ∈ nhdsWithin t (Set.Ici t) := by
    intro t ht
    exact Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (fun s hs ↦ ⟨ht.1.trans hs.1, hs.2⟩)
  refine ODE_solution_unique_of_mem_Icc_right hLip
    (fun t ht ↦ (hy₁ t ht).continuousWithinAt)
    (fun t ht ↦ (hy₁ t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (hmem t ht))
    (fun _ _ ↦ Set.mem_univ _)
    (fun t ht ↦ (hy₂ t ht).continuousWithinAt)
    (fun t ht ↦ (hy₂ t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (hmem t ht))
    (fun _ _ ↦ Set.mem_univ _) h0

/-- Uniqueness of solutions of the neural ODE driven by a time-varying `neuralInterpolant` with
uniformly bounded weights $\|w(t)\|_\infty \le M_w$ on $[0, T)$. -/
theorem eqOn_of_isNeuralODESolution_neuralInterpolant {N d : ℕ}
    {L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)} {γ₁ h₁ γ₂ h₂ T M_w : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    {z w : ℝ → Fin N → Fin d → ℝ} (hw : ∀ t ∈ Set.Ico 0 T, ‖w t‖ ≤ M_w)
    {y₁ y₂ : ℝ → Fin d → ℝ}
    (hy₁ : IsNeuralODESolution L
      (fun t y ↦ neuralInterpolant γ₁ h₁ γ₂ h₂ (z t) (w t) y) T y₁)
    (hy₂ : IsNeuralODESolution L
      (fun t y ↦ neuralInterpolant γ₁ h₁ γ₂ h₂ (z t) (w t) y) T y₂)
    (h0 : y₁ 0 = y₂ 0) :
    Set.EqOn y₁ y₂ (Set.Icc 0 T) := by
  let K : NNReal := Real.toNNReal (4 * (d : ℝ) * |γ₁| * |γ₂| * (N : ℝ) * M_w)
  refine eqOn_of_isNeuralODESolution_of_lipschitz (K := K) (fun t ht ↦ ?_) hy₁ hy₂ h0
  refine (lipschitzWith_neuralInterpolant hh₁ hh₂ (z t) (w t)).weaken ?_
  exact Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_left (hw t ht) (by positivity))

end Papers.arxiv_2607_21112
